/-
A triangulated closed surface with an action of the cyclic group of order `N`.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic

/-!
# The triangulated Fermat surface

The vertices have three colours, `N` of each, numbered by `ℤ/N`; there is a triangle for each
triple `(a, b, c)` with one vertex of each colour and `a + b + c` equal to `0` or to `1`.  For
`1 < N` this is a closed surface, the Fermat curve of degree `N` triangulated by the preimages
of the two half planes.  Turning the colours round is a symmetry, and so is adding to the
numbers three constants with sum zero; the shift `(-1, 1, 0)` fixes the vertices of the last
colour.

## Main definitions

* `Knot.CassonGordon.Triangle`, `Knot.CassonGordon.CyclicSurface`: triangles and surface.
* `Knot.CassonGordon.CyclicSurface.point`: the parametrisation of a triangle.
* `Knot.CassonGordon.CyclicSurface.star`: the open star of a vertex.
* `Knot.CassonGordon.CyclicSurface.turn`, `Knot.CassonGordon.CyclicSurface.translate`: symmetries.
-/

open Set Function

noncomputable section

namespace Knot.CassonGordon

variable (N : ℕ)

/-- A triangle: the numbers of its vertices of the first two colours and whether the three
numbers add up to `1` (`true`) or to `0`. -/
abbrev Triangle : Type := (ZMod N × ZMod N) × Bool

namespace Triangle

variable {N}

/-- The sum of the numbers of the vertices. -/
def level (t : Triangle N) : ZMod N := bif t.2 then 1 else 0

/-- The number of the vertex of each colour. -/
def vertex (t : Triangle N) : Fin 3 → ZMod N := ![t.1.1, t.1.2, t.level - t.1.1 - t.1.2]

/-- The numbers of the vertices add up to the level. -/
theorem sum_vertex (t : Triangle N) : ∑ k, t.vertex k = t.level := by
  simp only [Fin.sum_univ_three, vertex, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  abel

/-- The triangle with given numbers at the first two colours and a given level. -/
theorem ext_vertex {t t' : Triangle N} (h0 : t.vertex 0 = t'.vertex 0)
    (h1 : t.vertex 1 = t'.vertex 1) (h2 : t.2 = t'.2) : t = t' :=
  Prod.ext (Prod.ext h0 h1) h2

/-- A triangle is determined by its level and two of its vertices. -/
theorem eq_of_two_vertices {t t' : Triangle N} {i j : Fin 3} (hij : i ≠ j)
    (hi : t.vertex i = t'.vertex i) (hj : t.vertex j = t'.vertex j) (h : t.2 = t'.2) :
    t = t' := by
  obtain ⟨k, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} :=
    (Finset.eq_univ_of_card _ (by
      rw [Finset.card_eq_three.2 ⟨i, j, k, hij, hk.1.symm, hk.2.symm, rfl⟩, Fintype.card_fin])).symm
  have hl : t.level = t'.level := by rw [level, level, h]
  have hs := hl
  rw [← sum_vertex, ← sum_vertex, huniv, Finset.sum_insert (by simp [hij, hk.1.symm]),
    Finset.sum_insert (by simp [hk.2.symm]), Finset.sum_singleton,
    Finset.sum_insert (by simp [hij, hk.1.symm]), Finset.sum_insert (by simp [hk.2.symm]),
    Finset.sum_singleton, hi, hj, add_right_inj, add_right_inj] at hs
  have hall : ∀ l, t.vertex l = t'.vertex l := fun l => by
    have hl' : l ∈ ({i, j, k} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ l
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
    rcases hl' with rfl | rfl | rfl <;> assumption
  exact ext_vertex (hall 0) (hall 1) h

/-- Turning the colours round: the vertex of colour `k + 1` becomes that of colour `k`. -/
def turn : Triangle N ≃ Triangle N where
  toFun t := ((t.vertex 1, t.vertex 2), t.2)
  invFun t := ((t.vertex 2, t.vertex 0), t.2)
  left_inv t := ext_vertex (by simp [vertex, level]) (by simp [vertex, level]) rfl
  right_inv t := ext_vertex (by simp [vertex, level]) (by simp [vertex, level]; ring) rfl

/-- The vertices of the turned triangle. -/
theorem vertex_turn (t : Triangle N) (k : Fin 3) : (turn t).vertex k = t.vertex (k + 1) := by
  fin_cases k <;> simp [turn, vertex, level]

/-- Adding the constants `(u, w, -u - w)` to the numbers of the vertices. -/
def translate (u w : ZMod N) : Triangle N ≃ Triangle N :=
  ((Equiv.addRight u).prodCongr (Equiv.addRight w)).prodCongr (Equiv.refl _)

/-- The vertices of the translated triangle. -/
theorem vertex_translate (u w : ZMod N) (t : Triangle N) (k : Fin 3) :
    (translate u w t).vertex k = t.vertex k + ![u, w, -u - w] k := by
  fin_cases k <;> simp [translate, vertex, level]
  ring

end Triangle

/-- The surface: the points of the triangles, as weights on the vertices. -/
def CyclicSurface : Type :=
  {p : Fin 3 → ZMod N → ℝ // ∃ (t : Triangle N) (l : stdSimplex ℝ (Fin 3)),
    p = fun k x => if x = t.vertex k then l.1 k else 0}

namespace CyclicSurface

variable {N}

instance : TopologicalSpace (CyclicSurface N) := instTopologicalSpaceSubtype

instance : T2Space (CyclicSurface N) :=
  inferInstanceAs (T2Space {_p : Fin 3 → ZMod N → ℝ // _})

/-- The point of a triangle with given weights. -/
def point (t : Triangle N) (l : stdSimplex ℝ (Fin 3)) : CyclicSurface N :=
  ⟨fun k x => if x = t.vertex k then l.1 k else 0, t, l, rfl⟩

/-- The parametrisation of all triangles is surjective. -/
theorem surjective_point : Surjective fun q : Σ _ : Triangle N, stdSimplex ℝ (Fin 3) =>
    point q.1 q.2 := by
  rintro ⟨p, t, l, rfl⟩
  exact ⟨⟨t, l⟩, rfl⟩

variable [NeZero N]

omit [NeZero N] in
/-- The parametrisation of all triangles is continuous. -/
theorem continuous_point : Continuous fun q : Σ _ : Triangle N, stdSimplex ℝ (Fin 3) =>
    point q.1 q.2 := by
  refine Continuous.subtype_mk (continuous_pi fun k => continuous_pi fun x => ?_) _
  refine continuous_sigma fun t => ?_
  by_cases h : x = t.vertex k
  · simp only [if_pos h]
    exact (continuous_apply k).comp continuous_subtype_val
  · simp only [if_neg h]
    exact continuous_const

instance : CompactSpace (CyclicSurface N) :=
  haveI : CompactSpace (stdSimplex ℝ (Fin 3)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 3))
  surjective_point.compactSpace continuous_point

/-- The weights of a point by colour. -/
def weight (p : CyclicSurface N) (k : Fin 3) : ℝ := ∑ x, p.1 k x

/-- The weights depend continuously on the point. -/
theorem continuous_weight (k : Fin 3) : Continuous fun p : CyclicSurface N => p.weight k :=
  continuous_finsetSum _ fun x _ =>
    (continuous_apply x).comp ((continuous_apply k).comp continuous_subtype_val)

/-- The weights of a point of a triangle. -/
@[simp]
theorem weight_point (t : Triangle N) (l : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    (point t l).weight k = l.1 k := by
  simp [weight, point]

omit [NeZero N] in
/-- The weight of a vertex at a point of a triangle. -/
theorem point_apply (t : Triangle N) (l : stdSimplex ℝ (Fin 3)) (k : Fin 3) (x : ZMod N) :
    (point t l).1 k x = if x = t.vertex k then l.1 k else 0 :=
  rfl

/-- Two parameters give the same point exactly when the weights agree and so do the vertices
with non-zero weight. -/
theorem point_eq_point_iff {t t' : Triangle N} {l l' : stdSimplex ℝ (Fin 3)} :
    point t l = point t' l' ↔ l = l' ∧ ∀ k, l.1 k ≠ 0 → t.vertex k = t'.vertex k := by
  constructor
  · intro h
    have hl : l = l' := Subtype.ext <| funext fun k => by
      rw [← weight_point t l k, h, weight_point]
    refine ⟨hl, fun k hk => ?_⟩
    have h1 := congrArg (fun p : CyclicSurface N => p.1 k (t.vertex k)) h
    simp only [point_apply, if_true] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact hk h1
  · rintro ⟨rfl, h⟩
    refine Subtype.ext (funext fun k => funext fun x => ?_)
    simp only [point_apply]
    by_cases hk : l.1 k = 0
    · simp [hk]
    · rw [h k hk]

/-- The open star of a vertex. -/
def star (k : Fin 3) (x : ZMod N) : Set (CyclicSurface N) := {p | 0 < p.1 k x}

omit [NeZero N] in
/-- The open stars are open. -/
theorem isOpen_star (k : Fin 3) (x : ZMod N) : IsOpen (star k x) :=
  isOpen_lt continuous_const
    ((continuous_apply x).comp ((continuous_apply k).comp continuous_subtype_val))

omit [NeZero N] in
/-- Membership of a star, in parameters. -/
theorem point_mem_star {t : Triangle N} {l : stdSimplex ℝ (Fin 3)} {k : Fin 3} {x : ZMod N} :
    point t l ∈ star k x ↔ x = t.vertex k ∧ 0 < l.1 k := by
  show 0 < (point t l).1 k x ↔ _
  rw [point_apply]
  by_cases h : x = t.vertex k <;> simp [h]

omit [NeZero N] in
/-- Open stars of two vertices of one colour are disjoint. -/
theorem disjoint_star (k : Fin 3) {x y : ZMod N} (h : x ≠ y) :
    Disjoint (star k x : Set (CyclicSurface N)) (star k y) := by
  refine Set.disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
  exact h ((point_mem_star.1 hp).1.trans (point_mem_star.1 hp').1.symm)

omit [NeZero N] in
/-- Every point is in some open star. -/
theorem exists_mem_star (p : CyclicSurface N) : ∃ k x, p ∈ star k x := by
  obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
  obtain ⟨k, hk⟩ : ∃ k, 0 < l.1 k := by
    by_contra h
    push Not at h
    have h1 := l.2.2
    rw [Finset.sum_eq_zero fun k _ => le_antisymm (h k) (l.2.1 k)] at h1
    exact zero_ne_one h1
  exact ⟨k, _, point_mem_star.2 ⟨rfl, hk⟩⟩

/-- Turning the colours of the weights. -/
def turnWeights (l : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨fun k => l.1 (k + 1), fun _ => l.2.1 _,
    (Equiv.sum_comp (Equiv.addRight 1) l.1).trans l.2.2⟩

omit [NeZero N] in
/-- The turned point of a point of a triangle. -/
theorem point_turn (t : Triangle N) (l : stdSimplex ℝ (Fin 3)) :
    (point (Triangle.turn t) (turnWeights l)).1 = fun k x => (point t l).1 (k + 1) x := by
  funext k x
  simp only [point_apply, Triangle.vertex_turn, turnWeights]

/-- **Turning the colours round**, as a symmetry of the surface. -/
def turn : CyclicSurface N ≃ₜ CyclicSurface N where
  toFun p := ⟨fun k x => p.1 (k + 1) x, by
    obtain ⟨q, t, l, rfl⟩ := p
    exact ⟨_, _, (point_turn t l).symm⟩⟩
  invFun p := ⟨fun k x => p.1 (k + 1 + 1) x, by
    obtain ⟨q, t, l, rfl⟩ := p
    refine ⟨Triangle.turn (Triangle.turn t), turnWeights (turnWeights l), ?_⟩
    funext k x
    simp only [Triangle.vertex_turn, turnWeights]⟩
  left_inv p := Subtype.ext <| funext fun k => funext fun x => by
    simp only [add_assoc]
    fin_cases k <;> rfl
  right_inv p := Subtype.ext <| funext fun k => funext fun x => by
    simp only [add_assoc]
    fin_cases k <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => continuous_pi fun x => ?_) _
    exact (continuous_apply x).comp ((continuous_apply (k + 1)).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => continuous_pi fun x => ?_) _
    exact (continuous_apply x).comp ((continuous_apply (k + 1 + 1)).comp continuous_subtype_val)

omit [NeZero N] in
/-- Turning the colours on parameters. -/
theorem turn_point (t : Triangle N) (l : stdSimplex ℝ (Fin 3)) :
    turn (point t l) = point (Triangle.turn t) (turnWeights l) :=
  Subtype.ext (point_turn t l).symm

omit [NeZero N] in
/-- The translated point of a point of a triangle. -/
theorem point_translate (u w : ZMod N) (t : Triangle N) (l : stdSimplex ℝ (Fin 3)) :
    (point (Triangle.translate u w t) l).1 =
      fun k x => (point t l).1 k (x - ![u, w, -u - w] k) := by
  funext k x
  simp only [point_apply, Triangle.vertex_translate, sub_eq_iff_eq_add]

/-- **Translating the numbers of the vertices**, as a symmetry of the surface. -/
def translate (u w : ZMod N) : CyclicSurface N ≃ₜ CyclicSurface N where
  toFun p := ⟨fun k x => p.1 k (x - ![u, w, -u - w] k), by
    obtain ⟨q, t, l, rfl⟩ := p
    exact ⟨_, _, (point_translate u w t l).symm⟩⟩
  invFun p := ⟨fun k x => p.1 k (x + ![u, w, -u - w] k), by
    obtain ⟨q, t, l, rfl⟩ := p
    refine ⟨(Triangle.translate u w).symm t, l, ?_⟩
    funext k x
    have h := Triangle.vertex_translate u w ((Triangle.translate u w).symm t) k
    rw [Equiv.apply_symm_apply] at h
    simp only [h, add_left_inj]⟩
  left_inv p := Subtype.ext <| funext fun k => funext fun x => by simp
  right_inv p := Subtype.ext <| funext fun k => funext fun x => by simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => continuous_pi fun x => ?_) _
    exact (continuous_apply (x - ![u, w, -u - w] k)).comp
      ((continuous_apply k).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => continuous_pi fun x => ?_) _
    exact (continuous_apply (x + ![u, w, -u - w] k)).comp
      ((continuous_apply k).comp continuous_subtype_val)

omit [NeZero N] in
/-- Translation on parameters. -/
theorem translate_point (u w : ZMod N) (t : Triangle N) (l : stdSimplex ℝ (Fin 3)) :
    translate u w (point t l) = point (Triangle.translate u w t) l :=
  Subtype.ext (point_translate u w t l).symm

omit [NeZero N] in
/-- The translation by zero is the identity. -/
theorem translate_zero : translate (0 : ZMod N) 0 = Homeomorph.refl _ := by
  refine Homeomorph.ext fun p => Subtype.ext (funext fun k => funext fun x => ?_)
  show p.1 k (x - ![0, 0, -0 - 0] k) = p.1 k x
  fin_cases k <;> simp

omit [NeZero N] in
/-- Translations compose by addition. -/
theorem translate_add (u w u' w' : ZMod N) :
    translate (u + u') (w + w') = (translate u w).trans (translate u' w') := by
  refine Homeomorph.ext fun p => Subtype.ext (funext fun k => funext fun x => ?_)
  show p.1 k _ = p.1 k _
  fin_cases k <;> simp <;> ring_nf

/-- **The action of `ℤ/N`**: the generator lowers the numbers of the first colour by one and
raises those of the second, fixing the vertices of the last colour. -/
def rotate (j : ZMod N) : CyclicSurface N ≃ₜ CyclicSurface N := translate (-j) j

omit [NeZero N] in
/-- The action is additive. -/
theorem rotate_add (j j' : ZMod N) : rotate (j + j') = (rotate j).trans (rotate j') := by
  rw [rotate, neg_add]
  exact translate_add _ _ _ _

omit [NeZero N] in
/-- **Away from the last vertices the action is free**: a nonzero element fixes a point only
if all its weight is on a vertex of the last colour. -/
theorem eq_zero_of_rotate_eq {j : ZMod N} (hj : j ≠ 0) {p : CyclicSurface N}
    (h : rotate j p = p) (k : Fin 3) (hk : k ≠ 2) (x : ZMod N) : p.1 k x = 0 := by
  obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
  by_contra hne
  rw [point_apply] at hne
  obtain ⟨rfl, hlk⟩ := ite_ne_right_iff.1 hne
  have h1 := congrArg (fun q : CyclicSurface N => q.1 k (t.vertex k)) h
  simp only [rotate, translate_point, point_apply, if_true, Triangle.vertex_translate] at h1
  refine hlk (h1.symm.trans (if_neg fun hv => ?_))
  fin_cases k <;> simp_all

end CyclicSurface

end Knot.CassonGordon
