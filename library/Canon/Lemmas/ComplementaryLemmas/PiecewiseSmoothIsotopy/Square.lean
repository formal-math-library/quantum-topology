/-
The unit square cut into two triangles.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The unit square as a polyhedron

The simplicial complex in the plane whose facets are the two triangles into which the diagonal cuts
the unit square.

* `ComplementaryLemmas.PiecewiseSmoothIsotopy.square`: the complex; it is finite, and
  `ComplementaryLemmas.PiecewiseSmoothIsotopy.mem_space_square` says that its polyhedron is the square.
-/

open Set Geometry

noncomputable section

namespace ComplementaryLemmas.PiecewiseSmoothIsotopy

/-- A point of a convex hull at which a linear function vanishes that is not negative at the
vertices lies in the convex hull of the vertices at which the function vanishes. -/
theorem mem_convexHull_filter {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset E}
    (l : E →ₗ[ℝ] ℝ) (hl : ∀ x ∈ s, 0 ≤ l x) {p : E} (hp : p ∈ convexHull ℝ (s : Set E))
    (h : l p = 0) : p ∈ convexHull ℝ {x ∈ (s : Set E) | l x = 0} := by
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hp
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (hw x hx) (hl x hx)).1 h
  classical
  have hs : ∀ x ∈ s, x ∉ s.filter (fun x => l x = 0) → w x = 0 := fun x hx hx' =>
    (mul_eq_zero.1 (h0 x hx)).resolve_right fun h' => hx' (Finset.mem_filter.2 ⟨hx, h'⟩)
  have he : {x ∈ (s : Set E) | l x = 0} = (s.filter (fun x => l x = 0) : Finset E) := by
    ext x; simp
  rw [he]
  refine Finset.mem_convexHull'.2 ⟨w, fun x hx => hw x (Finset.mem_filter.1 hx).1, ?_, ?_⟩
  · rw [← hw1]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' => hs x hx hx'
  · exact Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' => by
      rw [hs x hx hx', zero_smul]

/-- The corners of the lower triangle of the unit square. -/
def lower : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 0], !₂[1, 0], !₂[1, 1]}

/-- The corners of the upper triangle of the unit square. -/
def upper : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 0], !₂[0, 1], !₂[1, 1]}

/-- Three points of the plane are affinely independent if no combination of them with coefficients
of sum zero vanishes but the trivial one. -/
theorem affineIndependent_triple {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ u v w : ℝ, u + v + w = 0 → u • a + v • b + w • c = 0 → u = 0 ∧ v = 0 ∧ w = 0) :
    AffineIndependent ℝ ((↑) : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) →
      EuclideanSpace ℝ (Fin 2)) := by
  have h3 : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hs
    rw [Finset.univ.weightedVSub_eq_linear_combination hw] at hs
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at hw hs
    obtain ⟨h0, h1, h2⟩ := h _ _ _ hw hs
    intro i
    fin_cases i
    exacts [h0, h1, h2]
  have hr := h3.range
  have he : range ![a, b, c] = (({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    ext x
    simp [Matrix.range_cons, or_comm, or_left_comm]
  rw [he] at hr
  exact hr

/-- The corners of the lower triangle are affinely independent. -/
theorem affineIndependent_lower :
    AffineIndependent ℝ ((↑) : lower → EuclideanSpace ℝ (Fin 2)) := by
  refine affineIndependent_triple fun u v w h hs => ?_
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hs
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hs
  simp at h0 h1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The corners of the upper triangle are affinely independent. -/
theorem affineIndependent_upper :
    AffineIndependent ℝ ((↑) : upper → EuclideanSpace ℝ (Fin 2)) := by
  refine affineIndependent_triple fun u v w h hs => ?_
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hs
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hs
  simp at h0 h1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The function that is non-negative on the lower triangle and vanishes on the diagonal. -/
def height : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun p := p 0 - p 1
  map_add' p q := by simp only [PiLp.add_apply]; ring
  map_smul' c p := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The value of `height` in coordinates. -/
theorem height_apply (p : EuclideanSpace ℝ (Fin 2)) : height p = p 0 - p 1 := rfl

/-- The function `height` is not negative at the corners of the lower triangle. -/
theorem height_lower {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ lower) : 0 ≤ height p := by
  simp only [lower, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [height_apply]

/-- The function `height` is not positive at the corners of the upper triangle. -/
theorem height_upper {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ upper) : 0 ≤ (-height) p := by
  simp only [upper, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [height_apply]

/-- The corners of the lower triangle on the diagonal are corners of the upper triangle. -/
theorem mem_upper_of_height {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ lower) (h : height p = 0) :
    p ∈ upper := by
  simp only [lower, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · simp [upper]
  · simp [height_apply] at h
  · simp [upper]

/-- A point of two faces, one in each triangle, lies in the convex hull of the common corners. -/
theorem mem_convexHull_inter {s t : Finset (EuclideanSpace ℝ (Fin 2))} (hs : s ⊆ lower)
    (ht : t ⊆ upper) {p : EuclideanSpace ℝ (Fin 2)} (hps : p ∈ convexHull ℝ (s : Set _))
    (hpt : p ∈ convexHull ℝ (t : Set _)) : p ∈ convexHull ℝ ((s : Set _) ∩ t) := by
  have h1 : 0 ≤ height p := by
    have : convexHull ℝ (s : Set _) ⊆ {x | 0 ≤ height x} :=
      convexHull_min (fun x hx => height_lower (hs hx)) (convex_halfSpace_ge height.isLinear 0)
    exact this hps
  have h2 : 0 ≤ (-height) p := by
    have : convexHull ℝ (t : Set _) ⊆ {x | 0 ≤ (-height) x} :=
      convexHull_min (fun x hx => height_upper (ht hx)) (convex_halfSpace_ge (-height).isLinear 0)
    exact this hpt
  have h0 : height p = 0 := le_antisymm (by simpa using h2) h1
  have hs' := mem_convexHull_filter height (fun x hx => height_lower (hs hx)) hps h0
  have hsub : {x ∈ (s : Set (EuclideanSpace ℝ (Fin 2))) | height x = 0} ⊆ (upper : Set _) :=
    fun x hx => mem_upper_of_height (hs hx.1) hx.2
  classical
  have he : {x ∈ (s : Set (EuclideanSpace ℝ (Fin 2))) | height x = 0} =
      (s.filter fun x => height x = 0 : Finset (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp
  rw [he] at hs' hsub
  have h := affineIndependent_upper.convexHull_inter (R := ℝ) (Finset.coe_subset.1 hsub) ht
  have hmem : p ∈ convexHull ℝ (((s.filter fun x => height x = 0 :
      Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∩ t) := by
    rw [h]; exact ⟨hs', hpt⟩
  exact convexHull_mono (inter_subset_inter_left _ fun x hx => (Finset.mem_filter.1 hx).1) hmem

/-- The unit square cut into two triangles along its diagonal. -/
def square : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)) where
  faces := {s | s.Nonempty ∧ (s ⊆ lower ∨ s ⊆ upper)}
  isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts ht =>
    ⟨ht, hs.2.imp (fun h => hts.trans h) fun h => hts.trans h⟩⟩
  indep := by
    rintro s ⟨-, hs | hs⟩
    · exact affineIndependent_lower.mono hs
    · exact affineIndependent_upper.mono hs
  inter_subset_convexHull := by
    rintro s t ⟨-, hs | hs⟩ ⟨-, ht | ht⟩ p ⟨hps, hpt⟩
    · rw [affineIndependent_lower.convexHull_inter (R := ℝ) hs ht]
      exact ⟨hps, hpt⟩
    · exact mem_convexHull_inter hs ht hps hpt
    · rw [inter_comm]
      exact mem_convexHull_inter ht hs hpt hps
    · rw [affineIndependent_upper.convexHull_inter (R := ℝ) hs ht]
      exact ⟨hps, hpt⟩

/-- The complex is finite. -/
theorem finite_faces_square : square.faces.Finite :=
  ((lower.finite_toSet.union upper.finite_toSet).finite_subsets.preimage
    Finset.coe_injective.injOn).subset fun _ hs => hs.2.elim
      (fun h => (Finset.coe_subset.2 h).trans subset_union_left)
      fun h => (Finset.coe_subset.2 h).trans subset_union_right

/-- A convex set contains the convex combinations of three of its points. -/
theorem combination_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} (hS : Convex ℝ S)
    {a b c : E} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (h : u + v + w = 1) : u • a + v • b + w • c ∈ S := by
  have key := hS.sum_mem (t := Finset.univ) (w := ![u, v, w]) (z := ![a, b, c])
    (fun i _ => by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using h)
    fun i _ => by fin_cases i <;> assumption
  simpa [Fin.sum_univ_three] using key

/-- The polyhedron of the two triangles is the unit square. -/
theorem mem_space_square {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ square.space ↔ p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro hp
    obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
    have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 1 ∧
        p 1 ∈ Icc (0 : ℝ) 1} :=
      ((convex_Icc (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
        ((convex_Icc (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)
    refine convexHull_min (fun x hx => ?_) hconv hps
    have : x ∈ lower ∨ x ∈ upper := hs.2.imp (fun h => h hx) fun h => h hx
    simp only [lower, upper, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp
  · rintro ⟨⟨h0, h0'⟩, h1, h1'⟩
    have hmem : ∀ T ∈ ({lower, upper} : Set (Finset (EuclideanSpace ℝ (Fin 2)))),
        T ∈ square.faces := by
      rintro T (rfl | rfl)
      · exact ⟨⟨!₂[0, 0], by simp [lower]⟩, .inl subset_rfl⟩
      · exact ⟨⟨!₂[0, 0], by simp [upper]⟩, .inr subset_rfl⟩
    rcases le_total (p 1) (p 0) with h | h
    · refine SimplicialComplex.mem_space_iff.2 ⟨lower, hmem _ (.inl rfl), ?_⟩
      have hp : p = (1 - p 0) • !₂[0, 0] + (p 0 - p 1) • !₂[1, 0] + p 1 • !₂[1, 1] := by
        ext i; fin_cases i <;> simp
      rw [hp]
      exact combination_mem (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [lower]))
        (subset_convexHull ℝ _ (by simp [lower])) (subset_convexHull ℝ _ (by simp [lower]))
        (by linarith) (by linarith) h1 (by ring)
    · refine SimplicialComplex.mem_space_iff.2 ⟨upper, hmem _ (.inr rfl), ?_⟩
      have hp : p = (1 - p 1) • !₂[0, 0] + (p 1 - p 0) • !₂[0, 1] + p 0 • !₂[1, 1] := by
        ext i; fin_cases i <;> simp
      rw [hp]
      exact combination_mem (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [upper]))
        (subset_convexHull ℝ _ (by simp [upper])) (subset_convexHull ℝ _ (by simp [upper]))
        (by linarith) (by linarith) h0 (by ring)

end ComplementaryLemmas.PiecewiseSmoothIsotopy
