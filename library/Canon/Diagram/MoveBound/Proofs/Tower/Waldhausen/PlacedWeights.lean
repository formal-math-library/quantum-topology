/-
Lists placed on one set and the linear map of their weights.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.FaceCorners
import Canon.Lemmas.LowDimensionalTopology.Tower.ListedComplex
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex

/-!
# Weights of placed lists

The image of a face of a placed list is the hull of its corners, a point of a simplex is off some
face opposite a corner, and two lists placed on one set, each member of the second inside one of
the first, differ by a linear map of weights.

## Main definitions

* `LowDimensionalTopology.Tower.placedPoints`: the points of the labels of a member.

## Main results

* `LowDimensionalTopology.Tower.exists_weightsMap`: the change of weights.
-/

open Set Function NormalSurfaces Manifold3
open NormalSurfaces.Conjugacy (faceSet mem_faceSet faceSet_subset convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d e : ℕ × List (List ℕ)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- The points of the labels in `m`. -/
def placedPoints (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] E) (m : List ℕ) : Finset E :=
  (Finset.univ.filter fun i : Fin (d.1 + 1) => (i : ℕ) ∈ m).image fun i => P (Pi.single i 1)

/-- The image of a face is the hull of its corners. -/
theorem image_faceSet_eq (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] E) (m : List ℕ) :
    P '' faceSet d.1 m = convexHull ℝ (placedPoints P m : Set E) := by
  classical
  refine subset_antisymm ?_ (convexHull_min ?_ ((convex_faceSet _ _).linear_image P))
  · rintro _ ⟨u, hu, rfl⟩
    rw [show P u = ∑ i, P (u i • Pi.single i 1) by rw [← map_sum, ← pi_eq_sum_univ' u],
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
      fun i : Fin (d.1 + 1) => (i : ℕ) ∈ m)) fun i _ hi => by
        rw [(mem_faceSet.1 hu).2 i (by simpa using hi), zero_smul, map_zero]]
    simp only [map_smul]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => (mem_faceSet.1 hu).1.1 i) ?_ fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
    rw [← (mem_faceSet.1 hu).1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      (mem_faceSet.1 hu).2 i (by simpa using hi)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact mem_image_of_mem _ (single_mem_faceSet (Finset.mem_filter.1 hi).2)

/-- A member gives at most as many points as labels. -/
theorem card_placedPoints_le (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] E) (m : List ℕ) :
    (placedPoints P m).card ≤ m.length := by
  classical
  exact Finset.card_image_le.trans ((Finset.card_le_card_of_injOn Fin.val (t := m.toFinset)
    (fun i hi => by simpa using hi) Fin.val_injective.injOn).trans (List.toFinset_card_le _))

/-- A point of a simplex is off some face opposite a corner. -/
theorem exists_notMem_convexHull_diff {t : Finset E} (ht : AffineIndependent ℝ ((↑) : t → E))
    {y : E} (hy : y ∈ convexHull ℝ (t : Set E)) :
    ∃ z ∈ t, y ∉ convexHull ℝ ((t : Set E) \ {z}) := by
  classical
  obtain ⟨w, -, hw1, hw2⟩ := Finset.mem_convexHull'.1 hy
  by_contra! hall
  refine one_ne_zero (hw1.symm.trans (Finset.sum_eq_zero fun z hz => ?_))
  have hz' := hall z hz
  rw [← Finset.coe_erase] at hz'
  obtain ⟨w', -, h1, h2⟩ := Finset.mem_convexHull'.1 hz'
  have h := weights_eq ht (w := w) (w' := fun v => if v ∈ t.erase z then w' v else 0)
    (hw1.trans (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (t.erase_subset z), h1]))
    (hw2.trans (by
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (t.erase_subset z), h2])) z hz
  simpa using h

/-- An affine function that is not negative on a simplex and positive at a corner is positive off
the face opposite. -/
theorem pos_of_notMem_convexHull_diff {t : Finset E} {y z : E}
    (hy : y ∈ convexHull ℝ (t : Set E)) (hz : z ∈ t) (hyz : y ∉ convexHull ℝ ((t : Set E) \ {z}))
    (φ : E →ᵃ[ℝ] ℝ) (hφ : ∀ v ∈ t, 0 ≤ φ v) (hφz : 0 < φ z) : 0 < φ y := by
  classical
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
  have hwz : 0 < w z := (hw0 z hz).lt_of_ne fun h0 => hyz (by
    rw [← Finset.coe_erase, Finset.mem_convexHull']
    exact ⟨w, fun v hv => hw0 v (Finset.mem_of_mem_erase hv),
      (Finset.sum_erase t h0.symm).trans hw1, Finset.sum_erase t (by rw [← h0, zero_smul])⟩)
  have e : φ (∑ v ∈ t, w v • v) = ∑ v ∈ t, w v * φ v := by
    have h0 : ∀ x, φ x = φ.linear x + φ 0 := fun x => congrFun φ.decomp x
    have e₃ : ∀ v, w v * φ v = w v * φ.linear v + w v * φ 0 := fun v => by rw [h0 v, mul_add]
    rw [h0, map_sum]
    simp only [map_smul, smul_eq_mul, e₃, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [e]
  exact Finset.sum_pos' (fun v hv => mul_nonneg (hw0 v hv) (hφ v hv)) ⟨z, hz, mul_pos hwz hφz⟩

/-- **The change of weights.**  Lists placed on one set, each member of the second inside one of
the first, differ by a linear map of weights, a homeomorphism of the spaces. -/
theorem exists_weightsMap
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] E} {Q : (Fin (e.1 + 1) → ℝ) →ₗ[ℝ] E}
    (hP : InjOn P (tetrahedraSpace d)) (hQ : InjOn Q (tetrahedraSpace e))
    (heq : Q '' tetrahedraSpace e = P '' tetrahedraSpace d)
    (hfit : ∀ l ∈ e.2, ∃ m ∈ d.2, ∀ u ∈ faceSet e.1 l, Q u ∈ P '' faceSet d.1 m) :
    ∃ (Φ : (Fin (e.1 + 1) → ℝ) →ₗ[ℝ] (Fin (d.1 + 1) → ℝ))
      (Ψ : tetrahedraSpace e ≃ₜ tetrahedraSpace d),
      (∀ u, (Ψ u).1 = Φ u.1) ∧ (∀ u ∈ tetrahedraSpace e, Φ u ∈ tetrahedraSpace d ∧ P (Φ u) = Q u) ∧
      ∀ l ∈ e.2, ∃ m ∈ d.2, ∀ u ∈ faceSet e.1 l, Φ u ∈ faceSet d.1 m := by
  classical
  let v : Fin (e.1 + 1) → Fin (d.1 + 1) → ℝ := fun i =>
    if h : ∃ y ∈ tetrahedraSpace d, P y = Q (Pi.single i 1) then h.choose else 0
  let Φ : (Fin (e.1 + 1) → ℝ) →ₗ[ℝ] (Fin (d.1 + 1) → ℝ) :=
    ∑ i, (LinearMap.proj i).smulRight (v i)
  have hΦ : ∀ u, Φ u = ∑ i, u i • v i := fun u => by simp [Φ]
  have hmem : ∀ l ∈ e.2, ∃ m ∈ d.2, ∀ u ∈ faceSet e.1 l,
      Φ u ∈ faceSet d.1 m ∧ P (Φ u) = Q u := by
    intro l hl
    obtain ⟨m, hm, hml⟩ := hfit l hl
    have hv : ∀ i : Fin (e.1 + 1), (i : ℕ) ∈ l →
        v i ∈ faceSet d.1 m ∧ P (v i) = Q (Pi.single i 1) :=
      fun i hi => by
        obtain ⟨y, hy, hyQ⟩ := hml _ (single_mem_faceSet hi)
        have hex : ∃ z ∈ tetrahedraSpace d, P z = Q (Pi.single i 1) :=
          ⟨y, faceSet_subset hm (List.Subset.refl m) hy, hyQ⟩
        have : v i = y := by
          simp only [v, dif_pos hex]
          exact hP hex.choose_spec.1 (faceSet_subset hm (List.Subset.refl m) hy)
            (hex.choose_spec.2.trans hyQ.symm)
        exact this ▸ ⟨hy, hyQ⟩
    refine ⟨m, hm, fun u hu => ?_⟩
    obtain ⟨hu1, hu2⟩ := mem_faceSet.1 hu
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (e.1 + 1))),
        i ∉ Finset.univ.filter (fun i : Fin (e.1 + 1) => (i : ℕ) ∈ l) → u i = 0 :=
      fun i _ hi => hu2 i (by simpa using hi)
    have hval : Φ u =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (e.1 + 1) => (i : ℕ) ∈ l), u i • v i := by
      rw [hΦ]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i hi hi' => by
        rw [hzero i hi hi', zero_smul]).symm
    rw [hval]
    refine ⟨(convex_faceSet _ _).sum_mem (fun i _ => hu1.1 i)
      ((Finset.sum_subset (Finset.subset_univ _) hzero).trans hu1.2)
      fun i hi => (hv i (Finset.mem_filter.1 hi).2).1, ?_⟩
    conv_rhs => rw [pi_eq_sum_univ' u, map_sum]
    rw [map_sum, ← Finset.sum_subset (Finset.subset_univ _) fun i hi hi' => by
      rw [hzero i hi hi', zero_smul, map_zero]]
    exact Finset.sum_congr rfl fun i hi => by
      rw [map_smul, map_smul, (hv i (Finset.mem_filter.1 hi).2).2]
  have hspace : ∀ u ∈ tetrahedraSpace e, Φ u ∈ tetrahedraSpace d ∧ P (Φ u) = Q u := fun u hu => by
    obtain ⟨l, hl, hu'⟩ := Conjugacy.mem_tetrahedraSpace.1 hu
    obtain ⟨m, hm, h⟩ := hmem l hl
    obtain ⟨h1, h2⟩ := h u (mem_faceSet.2 hu')
    exact ⟨faceSet_subset hm (List.Subset.refl m) h1, h2⟩
  let g : tetrahedraSpace e → tetrahedraSpace d := fun u => ⟨Φ u.1, (hspace _ u.2).1⟩
  have hg : Bijective g := by
    refine ⟨fun u u' h => Subtype.ext (hQ u.2 u'.2 ?_), fun y => ?_⟩
    · rw [← (hspace _ u.2).2, ← (hspace _ u'.2).2]
      exact congrArg (fun z => P z.1) h
    · obtain ⟨u, hu, he⟩ := heq.symm.subset (mem_image_of_mem P y.2)
      exact ⟨⟨u, hu⟩, Subtype.ext (hP (hspace u hu).1 y.2 ((hspace u hu).2.trans he))⟩
  have hcomp : CompactSpace (tetrahedraSpace e) := compactSpace_tetrahedraSpace
  have hcont : Continuous g :=
    (Φ.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  refine ⟨Φ, hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg), fun _ => rfl, hspace,
    fun l hl => (hmem l hl).imp fun m h => ⟨h.1, fun u hu => (h.2 u hu).1⟩⟩

end LowDimensionalTopology.Tower
