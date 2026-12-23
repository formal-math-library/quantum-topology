/-
Numbers of the vertices of two triangulations.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.ConeOfStar
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.LinearSubdivision
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Unsmoothed
import Canon.Lemmas.Triangulation.CoordinateCurves

/-!
# Numbers of the vertices of two triangulations

The vertices of a linear subdivision get numbers that extend those of the divided triangulation. Two
triangulations with equal coordinates outside a set have the same simplices there.

## Main results

* `TriangulationB.exists_numbers`: the numbers of the vertices of a subdivision.
* `TriangulationB.IsLinearSubdivision.closure_star_subset`: where the stars of the new vertices lie.
* `TriangulationB.exists_image_eq`: common simplices of two triangulations.
-/

open AbstractSimplicialComplex Function Set
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (mem_simplex_iff)

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {T T' S : TriangulationB M} {N : ℕ}

/-- Numbers for finitely many points that extend those of the vertices of a simplex. -/
theorem exists_numbers {m : ℕ} [NeZero m] {e : Fin m → Fin N} (he : Injective e)
    (W : Finset (Fin m → ℝ)) : ∃ q : Fin (N + W.card) → Fin m → ℝ, Injective q ∧
      (∀ v, q (Fin.castAdd W.card (e v)) = Pi.single v 1) ∧ (W : Set (Fin m → ℝ)) ⊆ range q := by
  classical
  have he' := (Fin.castAdd_injective N W.card).comp he
  have hf : InjOn (extend (Fin.castAdd W.card ∘ e) (fun v => (Pi.single v 1 : Fin m → ℝ)) 0)
      (Finset.univ.image (Fin.castAdd W.card ∘ e)) := by
    simp only [Finset.coe_image, Finset.coe_univ, image_univ]
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h
    rw [he'.extend_apply, he'.extend_apply] at h
    by_contra hne
    simpa [show v ≠ w from fun h => hne (h ▸ rfl)] using congrFun h v
  obtain ⟨q, hq, hqe, hqW⟩ := hf.exists_injective (W := W) (by
    rw [Finset.card_image_of_injective _ he', Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    exact Nat.add_le_add_right (by simpa using Fintype.card_le_of_injective e he) _)
  exact ⟨q, hq, fun v => (hqe _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))).trans
    (he'.extend_apply _ _ v), hqW⟩

/-- The points of a simplex that is not divided keep their coordinates. -/
theorem IsLinearSubdivision.exists_coordinates_eq_sum
    {p : Fin S.numVertices → Fin T.numVertices → ℝ} (h : T.IsLinearSubdivision S p)
    {c : Finset (Fin T.numVertices)}
    (hc : ∃ s ∈ S.faces, s.image p = c.image fun v => Pi.single v 1) {y : M}
    (hy : y ∈ T.simplex c) :
    ∃ q : Fin T.numVertices → Fin S.numVertices, (∀ v ∈ c, p (q v) = Pi.single v 1) ∧
      coordinates S y = ∑ v ∈ c, coordinates T y v • Pi.single (q v) 1 := by
  classical
  obtain ⟨s, hs, hsc⟩ := hc
  have hq : ∀ v ∈ c, ∃ j ∈ s, p j = Pi.single v 1 := fun v hv =>
    Finset.mem_image.1 (hsc ▸ Finset.mem_image_of_mem (fun v => Pi.single v (1 : ℝ)) hv)
  have : Nonempty (Fin S.numVertices) := by
    obtain ⟨i, -⟩ := S.nonempty_of_mem s hs
    exact ⟨i⟩
  choose! q hqs hq using hq
  have hy' := mem_simplex_iff.1 hy
  obtain ⟨z, hz⟩ := exists_coordinates_eq hs ((convex_closedFace s).sum_mem
    (fun v _ => hy'.1.1 v) ((Finset.sum_subset (Finset.subset_univ c) fun v _ hv =>
      hy'.2 v hv).trans hy'.1.2) fun v hv => single_mem_closedFace (hqs v hv))
  refine ⟨q, hq, ?_⟩
  rw [← hz]
  refine congrArg _ (injective_coordinates (T := T) ?_)
  rw [h z, hz, ← Fintype.linearCombination_apply, map_sum]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun v hv => by
    rw [map_smul, Fintype.linearCombination_apply_single, one_smul, hq v hv]).symm
  funext u
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq]
  split_ifs with hu
  · rfl
  · exact hy'.2 u hu

/-- The star of a vertex of a linear subdivision lies in the simplices that are divided, unless it
is a vertex of one that is not. -/
theorem IsLinearSubdivision.closure_star_subset {p : Fin S.numVertices → Fin T.numVertices → ℝ}
    (h : T.IsLinearSubdivision S p) {V : Set (Fin T.numVertices)}
    (hV : ∀ c ∈ T.faces, (c : Set (Fin T.numVertices)) ⊆ V →
      ∃ s ∈ S.faces, s.image p = c.image fun v => Pi.single v 1)
    {U : Set M} (hU : ∀ c ∈ T.faces, ¬(c : Set (Fin T.numVertices)) ⊆ V → T.simplex c ⊆ U)
    {i : Fin S.numVertices} (hi : ∀ v ∈ V, p i ≠ Pi.single v 1) :
    closure {y | 0 < coordinates S y i} ⊆ U := by
  classical
  refine (closure_minimal (fun y (hy : 0 < coordinates S y i) => ?_) (isClosed_biUnion_simplex
    {c ∈ T.faces | ¬(c : Set (Fin T.numVertices)) ⊆ V})).trans
      (iUnion₂_subset fun c hc => hU c hc.1 hc.2)
  obtain ⟨c, hc, hyc⟩ := exists_coordinates_mem (T := T) y
  refine mem_biUnion ⟨hc, fun hcV => ?_⟩ (mem_simplex_iff.2 hyc)
  obtain ⟨q, hq, hyq⟩ := h.exists_coordinates_eq_sum (hV c hc hcV) (mem_simplex_iff.2 hyc)
  rw [hyq, Finset.sum_apply] at hy
  obtain ⟨v, hv, hvi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.ne'
  obtain rfl : i = q v := by
    by_contra h
    simp [h] at hvi
  exact hi v (hcV hv) (hq v hv)

variable {e : Fin T.numVertices → Fin N} {e' : Fin T'.numVertices → Fin N} {R : Set M}

/-- A simplex at which two triangulations have the same coordinates belongs to both. -/
theorem exists_image_eq (he : Injective e) (he' : Injective e')
    (hR : ∀ y ∉ R, T.coordinatesIn e y = T'.coordinatesIn e' y) {c : Finset (Fin T.numVertices)}
    (hc : c ∈ T.faces) (hcR : Disjoint (T.simplex c) R) :
    ∃ c' ∈ T'.faces, c'.image e' = c.image e := by
  classical
  have hc₀ : 0 < (c.card : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 (T.nonempty_of_mem c hc)))
  have hb : (fun v => if v ∈ c then (c.card : ℝ)⁻¹ else 0) ∈ closedFace c :=
    ⟨⟨fun i => by dsimp only; split_ifs <;> positivity, by
      simp [mul_inv_cancel₀ (inv_pos.1 hc₀).ne']⟩, fun i hi => if_neg hi⟩
  obtain ⟨y, hy⟩ := exists_coordinates_eq hc hb
  have hyR : y ∉ R := disjoint_left.1 hcR (mem_simplex_iff.2 (hy ▸ hb))
  obtain ⟨c', hc', -, hyc'⟩ := exists_carrier (T := T') y
  refine ⟨c', hc', Finset.ext fun i => ?_⟩
  have h1 : i ∈ c.image e ↔ T.coordinatesIn e y i ≠ 0 := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [coordinatesIn, he.extend_apply, hy]
      simpa [hv] using hc₀.ne'
    · intro h
      obtain ⟨v, rfl⟩ : ∃ v, e v = i := by_contra fun h' => h (extend_apply' _ _ _ h')
      rw [coordinatesIn, he.extend_apply, hy] at h
      exact ⟨v, by_contra fun hv => h (if_neg hv), rfl⟩
  have h2 : i ∈ c'.image e' ↔ T'.coordinatesIn e' y i ≠ 0 := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [coordinatesIn, he'.extend_apply]
      exact (hyc' v).1 hv
    · intro h
      obtain ⟨v, rfl⟩ : ∃ v, e' v = i := by_contra fun h' => h (extend_apply' _ _ _ h')
      rw [coordinatesIn, he'.extend_apply] at h
      exact ⟨v, (hyc' v).2 h, rfl⟩
  rw [h1, h2, hR y hyR]

end TriangulationB
