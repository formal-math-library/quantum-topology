import Canon.AlgebraicTopology.Manifold.Signature
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.BigOperators.Finprod

namespace HT.Witnesses.AlgebraicTopology.Manifold.Signature

open _root_.AlgebraicTopology ComplexConjugate

/-- The height of `z ∈ S¹` as a point of `Δ¹`. -/
noncomputable def heightPt (z : Circle) : stdSimplex ℝ (Fin 2) :=
  ⟨![(1 - (z : ℂ).re) / 2, (1 + (z : ℂ).re) / 2], by
    have h := abs_le.mp ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith [h.1, h.2]
    · simp [Fin.sum_univ_two]; ring⟩

lemma continuous_heightPt : Continuous heightPt := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  fin_cases i
  · exact (continuous_const.sub this).div_const _
  · exact (continuous_const.add this).div_const _

lemma heightPt_inv (z : Circle) : heightPt z⁻¹ = heightPt z := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [heightPt]

/-- The sign of the orientation induced at `z` on the fibre of the height map through `z`,
the sign of its derivative `-Im z` along the anticlockwise orientation of `S¹`. -/
noncomputable def orientationSign (z : Circle) : ℤ :=
  -(SignType.sign (z : ℂ).im : ℤ)

lemma orientationSign_inv (z : Circle) : orientationSign z⁻¹ = -orientationSign z := by
  simp [orientationSign, Left.sign_neg]

/-- The signature of a finite oriented `0`-manifold `A ⊆ S¹`, oriented by the height map:
the sum of the signs of its points. -/
noncomputable def pointSignature (A : Set Circle) : ℤ :=
  ∑ᶠ z ∈ A, orientationSign z

lemma pointSignature_eq_zero {A : Set Circle} (hA : ∀ z ∈ A, z⁻¹ ∈ A) : pointSignature A = 0 := by
  have hbij : Set.BijOn (fun z : Circle => z⁻¹) A A :=
    ⟨fun z hz => hA z hz, inv_injective.injOn, fun z hz => ⟨z⁻¹, hA z hz, inv_inv z⟩⟩
  have h := finsum_mem_eq_of_bijOn (f := fun z => orientationSign z⁻¹) (g := orientationSign)
    _ hbij (fun _ _ => rfl)
  simp only [orientationSign_inv, finsum_neg_distrib] at h
  unfold pointSignature
  omega

/-- For the height function of the circle, `S¹ → Δ¹`,
`z ↦ ((1 - Re z)/2, (1 + Re z)/2)`, every fibre `{z, z̄}` has signature `0` as an
oriented `0`-manifold (the orientation of `z` in its fibre is the sign of the derivative
`-Im z`). -/
theorem pointSignature_fibre (y : stdSimplex ℝ (Fin 2)) :
    pointSignature (heightPt ⁻¹' {y}) = 0 :=
  pointSignature_eq_zero fun z hz => by simpa [heightPt_inv] using hz

lemma finite_of_isLowerDimensional_one {S : Set (Fin 2 → ℝ)} (h : IsLowerDimensional 1 S) :
    S.Finite := by
  obtain ⟨T, hT, hS⟩ := h
  refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun t ht => ?_) hS
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp (hT t ht)
  refine (Set.finite_singleton x).subset ((convexHull_mono ?_).trans (convexHull_singleton x).le)
  exact_mod_cast hx

/-- The fibre of the height map over `(1/2, 1/2)` is `{i, -i}`, and its point `i` has
induced orientation `-1`. -/
theorem orientationSign_I : orientationSign (Circle.exp (Real.pi / 2)) = -1 := by
  simp [orientationSign, Circle.coe_exp]

/-- `σ(f) = 0` for the height function of the circle, stated by the characterization of
`σ(f)`: `0` is the only integer that is the signature of the fibres over all points of `Δ¹` outside
a lower-dimensional set. (This uses `IsLowerDimensional` and the local `pointSignature`; it does not
refer to a signature defined in the imported file.) -/
theorem signature_circle (s : ℤ) :
    IsLowerDimensional 1 (Subtype.val ''
      {y : stdSimplex ℝ (Fin 2) | pointSignature (heightPt ⁻¹' {y}) ≠ s} : Set (Fin 2 → ℝ)) ↔
      s = 0 := by
  constructor
  · intro hS
    by_contra h
    have : Infinite (Set.Ioo (0 : ℝ) 1) := (Set.Ioo_infinite zero_lt_one).to_subtype
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : Set.Ioo (0 : ℝ) 1 => (![1 - (t : ℝ), t] : Fin 2 → ℝ)) ?_ ?_
      (finite_of_isLowerDimensional_one hS)
    · intro a b hab
      exact Subtype.ext (by simpa using congrFun hab 1)
    · intro t
      refine ⟨⟨![1 - (t : ℝ), t], by simp [stdSimplex, Fin.forall_fin_two, t.2.1.le, t.2.2.le]⟩,
        ?_, rfl⟩
      show pointSignature _ ≠ s
      intro e
      exact h (e.symm.trans (pointSignature_fibre _))
  · rintro rfl
    refine ⟨∅, by simp, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact absurd (pointSignature_fibre y) hy

end HT.Witnesses.AlgebraicTopology.Manifold.Signature
