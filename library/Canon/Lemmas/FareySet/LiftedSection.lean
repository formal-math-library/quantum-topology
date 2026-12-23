/-
A lift of every face of the surface under a lifted triangulation.
-/
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.FareySet.UniversalCover

/-!
# Lifts of the faces of the surface under a lifted triangulation

A labelling of pairs of cusps is the lift of an ideal triangulation of a surface when the
corners of the lifted faces map onto the corners of the faces of the surface, two corners having
the same image exactly when they are translates of each other
(`FareySet.IdealTriangulation.IsLiftOfSurface`).  This file turns such a map of corners into a
choice of one lift `c0 f` of every face `f`: a corner of the labelling whose three sides are
lifts of the three sides of `f`, such that every corner of the labelling is the corner at the
vertex `k` of the translate `g • c0 f` for exactly one `(g, f, k)`.  The lifted faces are
therefore the translates of the chosen lifts, each once, which is the form in which the space
glued from them is built in `Canon/Lemmas/FareySet/UniversalCover.lean`.

## Main definitions and statements

* `FareySet.cornerAt p k`: the corner at the vertex `k` of a triangle of cusps.
* `FareySet.IdealTriangulation.exists_section_of_corner_map`: a map of corners with the four
  properties of a lift gives a lift of every face.
-/

namespace FareySet

variable {G C ι : Type*}

/-- The corner at the vertex `k` of a triangle of cusps: the triple of its vertices `k`, `k + 1`,
`k + 2`.  The corners of `(v, x, y)` at `0, 1, 2` are `(v, x, y)`, `(x, y, v)`, `(y, v, x)`. -/
def cornerAt (p : C × C × C) (k : Fin 3) : C × C × C :=
  (cornerVertex p k, cornerVertex p (k + 1), cornerVertex p (k + 2))

/-- The corner at the vertex `0` of a triangle of cusps is the triple itself. -/
@[simp]
theorem cornerAt_zero (p : C × C × C) : cornerAt p 0 = p :=
  rfl

/-- The corner after the corner at the vertex `k` is the corner at the vertex `k + 1`. -/
theorem cornerAt_add_one (p : C × C × C) (k : Fin 3) :
    cornerAt p (k + 1) = ((cornerAt p k).2.1, (cornerAt p k).2.2, (cornerAt p k).1) := by
  fin_cases k <;> rfl

/-- The first side of the corner at the vertex `k` is the side `k` of the triangle. -/
theorem cornerSide_eq_cornerAt (p : C × C × C) (k : Fin 3) :
    cornerSide p k = s((cornerAt p k).1, (cornerAt p k).2.1) :=
  rfl

/-- The corners of a translate of a triangle of cusps are the translates of its corners. -/
theorem cornerAt_smul [Group G] [MulAction G C] (g : G) (p : C × C × C) (k : Fin 3) :
    cornerAt (g • p) k = g • cornerAt p k := by
  fin_cases k <;> rfl

namespace IdealTriangulation

variable [CircularOrder C] {label : Sym2 C → Option ι}

/-- The corner after a corner of a labelling is a corner of it. -/
theorem isCorner_next {v x y : C} (h : IsCorner label v x y) : IsCorner label x y v :=
  ⟨h.1.cyclic_left, h.2.2.1, h.2.2.2, h.2.1⟩

/-- The three corners of a face of a labelling are corners of it. -/
theorem isCorner_cornerAt {p : C × C × C} (h : IsCorner label p.1 p.2.1 p.2.2) (k : Fin 3) :
    IsCorner label (cornerAt p k).1 (cornerAt p k).2.1 (cornerAt p k).2.2 := by
  fin_cases k
  · exact h
  · exact isCorner_next h
  · exact isCorner_next (isCorner_next h)

variable [Group G] [MulAction G C] [IsFareyAction G C]

/-- **A lift of every face.**  Let `π` map the corners of a labelling onto the corners `(f, k)`
of a family of `n` triangles with sides labelled by `side`, so that the first side of a corner
has the index of the side `k` of `f`, the next corner goes to `(f, k + 1)`, and two corners have
the same image exactly when they are translates of each other.  Then every triangle `f` has a
lift `c0 f`: a corner of the labelling whose corner at the vertex `k` goes to `(f, k)` and whose
side `k` has the index `side f k`; and every corner of the labelling is the corner at the vertex
`k` of the translate `g • c0 f` for exactly one `(g, f, k)`. -/
theorem exists_section_of_corner_map {n : ℕ} {side : Fin n → Fin 3 → ι}
    (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) :
    ∃ c0 : Fin n → C × C × C,
      (∀ f, IsCorner label (c0 f).1 (c0 f).2.1 (c0 f).2.2) ∧
      (∀ f k, π (cornerAt (c0 f) k) = (f, k)) ∧
      (∀ f k, label (cornerSide (c0 f) k) = some (side f k)) ∧
      ∀ v x y : C, IsCorner label v x y →
        ∃! q : G × Fin n × Fin 3, cornerAt (q.1 • c0 q.2.1) q.2.2 = (v, x, y) := by
  choose cv cx cy hc hπ using fun f : Fin n => h3 (f, 0)
  let c0 : Fin n → C × C × C := fun f => (cv f, cx f, cy f)
  have hcorner : ∀ f, IsCorner label (c0 f).1 (c0 f).2.1 (c0 f).2.2 := hc
  have hat : ∀ f k, π (cornerAt (c0 f) k) = (f, k) := by
    intro f
    have step : ∀ k, π (cornerAt (c0 f) k) = (f, k) → π (cornerAt (c0 f) (k + 1)) = (f, k + 1) := by
      intro k hk
      have hk' : π ((cornerAt (c0 f) k).1, (cornerAt (c0 f) k).2.1, (cornerAt (c0 f) k).2.2) =
          (f, k) := hk
      rw [cornerAt_add_one, h2 _ _ _ (isCorner_cornerAt (hcorner f) k), hk']
    have h0 : π (cornerAt (c0 f) 0) = (f, 0) := hπ f
    have h1' : π (cornerAt (c0 f) 1) = (f, 1) := step 0 h0
    have h2' : π (cornerAt (c0 f) 2) = (f, 2) := step 1 h1'
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · exact h0
    · exact h1'
    · exact h2'
  refine ⟨c0, hcorner, hat, fun f k => ?_, fun v x y hvxy => ?_⟩
  · rw [cornerSide_eq_cornerAt, h1 _ _ _ (isCorner_cornerAt (hcorner f) k)]
    have := hat f k
    rw [show cornerAt (c0 f) k = ((cornerAt (c0 f) k).1, (cornerAt (c0 f) k).2.1,
      (cornerAt (c0 f) k).2.2) from rfl] at this
    rw [this]
  · obtain ⟨g, hg⟩ := (h4 _ _ _ v x y
      (isCorner_cornerAt (hcorner (π (v, x, y)).1) (π (v, x, y)).2) hvxy).1
      (hat (π (v, x, y)).1 (π (v, x, y)).2)
    have hg' : cornerAt (g • c0 (π (v, x, y)).1) (π (v, x, y)).2 = (v, x, y) := by
      rw [cornerAt_smul]
      exact hg
    refine ⟨(g, (π (v, x, y)).1, (π (v, x, y)).2), hg', ?_⟩
    rintro ⟨g', f', k'⟩ hq
    have hq' : g' • cornerAt (c0 f') k' = (v, x, y) := by
      rw [← cornerAt_smul]
      exact hq
    have hfk : (f', k') = π (v, x, y) := by
      rw [← hat f' k']
      exact (h4 _ _ _ v x y (isCorner_cornerAt (hcorner f') k') hvxy).2 ⟨g', hq'⟩
    obtain ⟨rfl, rfl⟩ : f' = (π (v, x, y)).1 ∧ k' = (π (v, x, y)).2 :=
      ⟨congrArg Prod.fst hfk, congrArg Prod.snd hfk⟩
    have hcor := isCorner_cornerAt (hcorner (π (v, x, y)).1) (π (v, x, y)).2
    have hne : (cornerAt (c0 (π (v, x, y)).1) (π (v, x, y)).2).1 ≠
        (cornerAt (c0 (π (v, x, y)).1) (π (v, x, y)).2).2.1 := by
      intro e
      have h' := hcor.1
      rw [e] at h'
      exact sbtw_irrefl_left h'
    have e : g' • cornerAt (c0 (π (v, x, y)).1) (π (v, x, y)).2 =
        g • cornerAt (c0 (π (v, x, y)).1) (π (v, x, y)).2 := hq'.trans hg.symm
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun p : C × C × C => p.2.1) e
    have hone : g⁻¹ * g' = 1 :=
      IsFareyAction.eq_one_of_smul_eq (g⁻¹ * g') _ _ hne
        (by rw [mul_smul]; exact inv_smul_eq_iff.2 e1)
        (by rw [mul_smul]; exact inv_smul_eq_iff.2 e2)
    rw [inv_mul_eq_one.1 hone]

end IdealTriangulation

end FareySet
