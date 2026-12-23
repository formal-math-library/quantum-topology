/-
Glued systems with degrees of paths.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Labelling
import Canon.Lemmas.AlgebraicTopology.KanRealization.LiftSimplex
import Canon.Triangulation.TwistedBoundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.CompletePartialOrder

/-!
# Glued systems and degrees of paths

A system is glued when points of its tetrahedra are one point of the space only through a chain of
glued faces.  A degree of paths, multiplicative and invariant under homotopy, labels the edges of
every system in the space, and the colours of the edges of a glued system give a product over the
middles of the edges, that is, over the classes of edges.

## Main definitions

* `DefectTQFT.TetraSystem.IsGlued`: glued systems.
* `DefectTQFT.TetraSystem.edge`: the path of an edge of a tetrahedron.
* `DefectTQFT.SurgeryHQFT.PathDegree`: degrees of paths.
* `DefectTQFT.SurgeryHQFT.PathDegree.labelling`, `DefectTQFT.SurgeryHQFT.PathDegree.onEdges`: its
  degrees on the edges of a system and of a triangulation.
* `DefectTQFT.SurgeryHQFT.PathDegree.classProduct`: the product over the classes of edges.

## Main results

* `DefectTQFT.SurgeryHQFT.PathDegree.centreValue_eq`: the colour at the middle of an edge.
-/

open Function Set
open scoped unitInterval

universe w' w

noncomputable section

namespace DefectTQFT

namespace TetraSystem

/-- The straight path between two vertices of a standard simplex. -/
def edgeCurve {n : ℕ} (a b : Fin n) :
    Path (stdSimplex.vertex (S := ℝ) a) (stdSimplex.vertex b) where
  toFun t := stdSimplex.map ![a, b] (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun :=
    (stdSimplex.continuous_map _).comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    rw [show stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex 0 from
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 stdSimplexHomeomorphUnitInterval_zero.symm,
      stdSimplex.map_vertex]
    rfl
  target' := by
    rw [show stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex 1 from
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 stdSimplexHomeomorphUnitInterval_one.symm,
      stdSimplex.map_vertex]
    rfl

theorem map_edgeCurve {n m : ℕ} (f : Fin n → Fin m) (a b : Fin n) (t : I) :
    stdSimplex.map f (edgeCurve a b t) = edgeCurve (f a) (f b) t := by
  show stdSimplex.map f (stdSimplex.map _ _) = stdSimplex.map _ _
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun g => stdSimplex.map g _) (funext fun i => by fin_cases i <;> rfl)

/-- The middle of an edge of a standard simplex. -/
def edgeMiddle {n : ℕ} (a b : Fin n) : stdSimplex ℝ (Fin n) :=
  stdSimplex.map ![a, b] stdSimplex.barycenter

theorem map_edgeMiddle {n m : ℕ} (f : Fin n → Fin m) (a b : Fin n) :
    stdSimplex.map f (edgeMiddle a b) = edgeMiddle (f a) (f b) := by
  rw [edgeMiddle, edgeMiddle, stdSimplex.map_comp_apply]
  exact congrArg (fun g => stdSimplex.map g _) (funext fun i => by fin_cases i <;> rfl)

theorem edgeMiddle_apply {n : ℕ} {a b : Fin n} (h : a ≠ b) (i : Fin n) :
    edgeMiddle a b i = if i = a ∨ i = b then 1 / 2 else 0 := by
  change (stdSimplex.map ![a, b] stdSimplex.barycenter : Fin n → ℝ) i = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_two]
  have hb' : ∀ l, (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) l = 1 / 2 := fun l => by
    show (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)).1 l = _
    simp [stdSimplex.barycenter_apply]
  rcases eq_or_ne i a with rfl | ha
  · simp [h.symm, hb']
  rcases eq_or_ne i b with rfl | hb
  · simp [h, hb']
  simp [ha.symm, hb.symm, ha, hb]

theorem edgeMiddle_injective {n : ℕ} {a b a' b' : Fin n} (h : a < b) (h' : a' < b')
    (e : edgeMiddle a b = edgeMiddle a' b') : a = a' ∧ b = b' := by
  have key : ∀ i, (i = a ∨ i = b) ↔ (i = a' ∨ i = b') := fun i => by
    have := DFunLike.congr_fun e i
    rw [edgeMiddle_apply h.ne, edgeMiddle_apply h'.ne] at this
    constructor <;> intro hi <;> by_contra hn <;> simp [hi, hn] at this
  have h₁ := (key a).1 (Or.inl rfl)
  have h₂ := (key b).1 (Or.inr rfl)
  simp only [Fin.ext_iff, Fin.lt_def] at *
  omega

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- The path of an edge of a tetrahedron. -/
def edge (t : Fin T.card) (a b : Fin 4) :
    Path (T.cell t (stdSimplex.vertex a)) (T.cell t (stdSimplex.vertex b)) :=
  (edgeCurve a b).map (T.cell t).continuous

theorem edge_apply (t : Fin T.card) (a b : Fin 4) (s : I) :
    T.edge t a b s = T.cell t (edgeCurve a b s) :=
  rfl

/-- Two edges of a tetrahedron run homotopic to the third. -/
theorem edge_trans_homotopic (t : Fin T.card) (a b c : Fin 4) :
    ((T.edge t a b).trans (T.edge t b c)).Homotopic (T.edge t a c) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h := (SimplyConnectedSpace.paths_homotopic ((edgeCurve a b).trans (edgeCurve b c))
    (edgeCurve a c)).map ⟨T.cell t, (T.cell t).continuous⟩
  rw [Path.map_trans] at h
  exact h

/-- The middle of an edge of a tetrahedron in the space. -/
def edgeCentre (t : Fin T.card) (a b : Fin 4) : W :=
  T.cell t (edgeMiddle a b)

open scoped Classical in
/-- The middles of the edges in the space: one for each class of edges when the system is
glued. -/
def edgeCentres : Finset W :=
  (Finset.univ.filter fun x : Fin T.card × Fin 4 × Fin 4 => x.2.1 < x.2.2).image
    fun x => T.edgeCentre x.1 x.2.1 x.2.2

theorem mem_edgeCentres {p : W} :
    p ∈ T.edgeCentres ↔ ∃ t a b, a < b ∧ T.edgeCentre t a b = p := by
  classical
  simp [edgeCentres, Prod.exists]

/-- Points of two tetrahedra on glued faces with the same coordinates there. -/
def Glue (x x' : Fin T.card × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ j j' q, T.mate (x.1, j) = some (x'.1, j') ∧ x.2 = stdSimplex.map j.succAbove q ∧
    x'.2 = stdSimplex.map j'.succAbove q

theorem cell_eq_of_glue {x x' : Fin T.card × stdSimplex ℝ (Fin 4)} (h : T.Glue x x') :
    T.cell x.1 x.2 = T.cell x'.1 x'.2 := by
  obtain ⟨j, j', q, hm, hx, hx'⟩ := h
  rw [hx, hx']
  exact T.cell_face _ _ hm q

/-- A system is **glued** when points of the tetrahedra are one point of the space only by
gluing. -/
def IsGlued : Prop :=
  ∀ x x' : Fin T.card × stdSimplex ℝ (Fin 4),
    T.cell x.1 x.2 = T.cell x'.1 x'.2 → Relation.EqvGen T.Glue x x'

end TetraSystem

namespace SurgeryHQFT

open TetraSystem

/-- **A degree of paths**: one for each class of paths, multiplicative under composition. -/
structure PathDegree (W : Type) [TopologicalSpace W] (G : Type w') [Group G] where
  /-- The degree of a path. -/
  deg : ∀ {x y : W}, Path x y → G
  deg_congr : ∀ {x y : W} {p q : Path x y}, p.Homotopic q → deg p = deg q
  deg_trans : ∀ {x y z : W} (p : Path x y) (q : Path y z), deg (p.trans q) = deg p * deg q

namespace PathDegree

variable {W : Type} [TopologicalSpace W] {G : Type w'} [Group G] (ρ : PathDegree W G)
  {B : Set W} (T : TetraSystem W B)

/-- Paths with the same points have the same degree. -/
theorem deg_eq_of_apply_eq {x y x' y' : W} (p : Path x y) (q : Path x' y') (h : ∀ t, p t = q t) :
    ρ.deg p = ρ.deg q := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  exact congrArg ρ.deg (Path.ext (funext h))

/-- The degree of an edge is the product along the other two of a triangle. -/
theorem deg_edge_trans (t : Fin T.card) (a b c : Fin 4) :
    ρ.deg (T.edge t a c) = ρ.deg (T.edge t a b) * ρ.deg (T.edge t b c) := by
  rw [← ρ.deg_trans, ρ.deg_congr (T.edge_trans_homotopic t a b c)]

theorem deg_edge_mate {a b : Fin T.card × Fin 4} (h : T.mate a = some b) (i l : Fin 3) :
    ρ.deg (T.edge a.1 (a.2.succAbove i) (a.2.succAbove l)) =
      ρ.deg (T.edge b.1 (b.2.succAbove i) (b.2.succAbove l)) := by
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  simp only [edge_apply, ← map_edgeCurve]
  exact T.cell_face a b h _

/-- **The labelling of a system by a degree of paths.** -/
def labelling : Labelling G T where
  deg t a b := ρ.deg (T.edge t a b)
  trans t a b c _ _ := ρ.deg_edge_trans T t a b c
  agree _ _ h i l _ := ρ.deg_edge_mate T h i l

/-- The degrees on the edges of a triangulation: the inverse of the degree of the edge. -/
def onEdges (S : TriangulationB W) (u v : Fin S.numVertices) : G :=
  open scoped Classical in
  if h : ({u, v} : Finset (Fin S.numVertices)) ∈ S.complex.faces then
    (ρ.deg (S.edgePath h))⁻¹ else 1

section Product

variable {k : Type w} (d : G → k)

open scoped Classical in
/-- The value of `d` at the degree of an edge through the point. -/
def centreValue [One k] (p : W) : k :=
  if h : ∃ t a b, a < b ∧ T.edgeCentre t a b = p then
    d (ρ.deg (T.edge h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose))
  else 1

/-- **The product over the classes of edges.** -/
def classProduct [CommMonoid k] : k :=
  ∏ p ∈ T.edgeCentres, ρ.centreValue T d p

variable {T} [One k]

/-- The degrees of the edges through a point of a tetrahedron. -/
def degreesAt (T : TetraSystem W B) (x : Fin T.card × stdSimplex ℝ (Fin 4)) : Set G :=
  {g | ∃ a b, a < b ∧ x.2 = edgeMiddle a b ∧ g = ρ.deg (T.edge x.1 a b)}

theorem degreesAt_glue {x x' : Fin T.card × stdSimplex ℝ (Fin 4)} (h : T.Glue x x') :
    ρ.degreesAt T x ⊆ ρ.degreesAt T x' := by
  obtain ⟨j, j', q, hm, hx, hx'⟩ := h
  rintro g ⟨a, b, hab, he, rfl⟩
  have hj : ∀ l, edgeMiddle a b l ≠ 0 → l ≠ j := by
    rintro l hl rfl
    exact hl (by rw [← he, hx]; exact stdSimplex.map_succAbove_apply_self _ q)
  obtain ⟨a₀, rfl⟩ := Fin.exists_succAbove_eq (hj a (by simp [edgeMiddle_apply hab.ne]))
  obtain ⟨b₀, rfl⟩ := Fin.exists_succAbove_eq (hj b (by simp [edgeMiddle_apply hab.ne]))
  have hlt : a₀ < b₀ := (Fin.strictMono_succAbove j).lt_iff_lt.1 hab
  have hq : q = edgeMiddle a₀ b₀ := by
    ext l
    have := DFunLike.congr_fun (hx.symm.trans (he.trans (map_edgeMiddle _ a₀ b₀).symm))
      (j.succAbove l)
    exact (stdSimplex.map_succAbove_apply _ _ l).symm.trans
      (this.trans (stdSimplex.map_succAbove_apply _ _ l))
  refine ⟨j'.succAbove a₀, j'.succAbove b₀, Fin.strictMono_succAbove j' hlt, ?_, ?_⟩
  · rw [hx', hq, map_edgeMiddle]
  · exact ρ.deg_edge_mate T hm a₀ b₀

theorem degreesAt_eqvGen {x x' : Fin T.card × stdSimplex ℝ (Fin 4)}
    (h : Relation.EqvGen T.Glue x x') : ρ.degreesAt T x = ρ.degreesAt T x' := by
  induction h with
  | rel x x' hxx' =>
    refine (ρ.degreesAt_glue hxx').antisymm (ρ.degreesAt_glue ?_)
    obtain ⟨j, j', q, hm, hx, hx'⟩ := hxx'
    exact ⟨j', j, q, T.mate_symm _ _ hm, hx', hx⟩
  | refl x => rfl
  | symm x x' _ ih => exact ih.symm
  | trans x x' x'' _ _ ih ih' => exact ih.trans ih'

/-- **In a glued system each class of edges has one degree.** -/
theorem centreValue_eq (hT : T.IsGlued) {t : Fin T.card} {a b : Fin 4} (hab : a < b) :
    ρ.centreValue T d (T.edgeCentre t a b) = d (ρ.deg (T.edge t a b)) := by
  have h : ∃ t' a' b', a' < b' ∧ T.edgeCentre t' a' b' = T.edgeCentre t a b :=
    ⟨t, a, b, hab, rfl⟩
  rw [centreValue, dif_pos h]
  set t' := h.choose
  set a' := h.choose_spec.choose
  set b' := h.choose_spec.choose_spec.choose
  obtain ⟨hab', he⟩ := h.choose_spec.choose_spec.choose_spec
  have hdeg := ρ.degreesAt_eqvGen (hT (t', edgeMiddle a' b') (t, edgeMiddle a b) he)
  obtain ⟨a'', b'', h'', he'', hg⟩ :=
    (hdeg ▸ ⟨a', b', hab', rfl, rfl⟩ :
      ρ.deg (T.edge t' a' b') ∈ ρ.degreesAt T (t, edgeMiddle a b))
  obtain ⟨rfl, rfl⟩ := edgeMiddle_injective hab h'' he''
  rw [hg]

end Product

end PathDegree

end SurgeryHQFT

end DefectTQFT

end
