import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable

open CliffordAlgebra Matrix

noncomputable section

namespace SymmetryType.WideningSpecialSpinCover

/-- `2` is invertible in `ℝ` (for `equivExterior`). -/
abbrev invTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

attribute [local instance] invTwo

/-- The form `∑ xᵢ²` of `Cliff⁺ₙ`. -/
abbrev Qn (n : ℕ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)

theorem ιInv_ι {n : ℕ} (w : Fin n → ℝ) :
    ExteriorAlgebra.ιInv (equivExterior (Qn n) (ι (Qn n) w)) = w := by
  show ExteriorAlgebra.ιInv (changeForm changeForm.associated_neg_proof (ι (Qn n) w)) = w
  rw [changeForm_ι]; exact ExteriorAlgebra.ι_leftInverse w

/-- `-1 ∈ Pin⁺ₙ` covers the identity of `Oₙ`. -/
theorem pinPlusCover_neg_one (n : ℕ) :
    pinPlusCover n ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩ = 1 := by
  refine Subtype.ext ?_
  ext i j
  change ExteriorAlgebra.ιInv (equivExterior (Qn n)
    (involute (-1 : CliffordAlgebra (Qn n)) * ι (Qn n) (Pi.single j 1) * -1)) i = _
  rw [map_neg, map_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg, ιInv_ι, Pi.single_apply,
    OneMemClass.coe_one, one_apply]

/-- The declarations at the instance: for `H = ℤ`, `n = 2` and `ρ` trivial, every `k ∈ ℤ` lies in
`SH₂`, and the generator `1 ∈ SH₂` with `-1 ∈ Spin₂` lies in `S̃H₂`.
Catalogue: qt-con-the-subgroup-shn-and-its-spin-double-cover-s-hn. -/
theorem specialSubgroup_eq_top_and_mem_specialSpinCover :
    (∀ k : Multiplicative ℤ,
      k ∈ specialSubgroup (1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ)) ∧
    ∃ (k : specialSubgroup (1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ))
      (z : spinOfPinPlus 2), Multiplicative.toAdd (k : Multiplicative ℤ) = 1 ∧
      (((z : pinPlus 2) : (CliffordAlgebra (Qn 2))ˣ) : CliffordAlgebra (Qn 2)) = -1 ∧
      (k, z) ∈ specialSpinCover (1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ) := by
  have hk (k : Multiplicative ℤ) :
      k ∈ specialSubgroup (1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ) := by
    show Matrix.det (((1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ) k :
      orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [MonoidHom.one_apply, OneMemClass.coe_one, det_one]
  have hs : (⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩ : pinPlus 2) ∈ spinOfPinPlus 2 :=
    Units.ext (show involute (-1 : CliffordAlgebra (Qn 2)) = -1 by rw [map_neg, map_one])
  exact ⟨hk, ⟨Multiplicative.ofAdd 1, hk _⟩, ⟨_, hs⟩, rfl, rfl,
    (pinPlusCover_neg_one 2).symm⟩

/-- The source's standing assumption `SOₙ ⊆ im ρ` fails at the instance: the rotation `-1 ∈ SO₂`
is not `ρ h` for any `h`.
Catalogue: qt-con-the-subgroup-shn-and-its-spin-double-cover-s-hn. -/
theorem not_specialOrthogonal_le_range :
    ¬ ∀ A ∈ specialOrthogonalGroup (Fin 2) ℝ, ∃ h : Multiplicative ℤ,
      (((1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ) h : orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = A := by
  intro hall
  have hA : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ specialOrthogonalGroup (Fin 2) ℝ := by
    refine mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_neg, star_one, mul_neg, mul_one, neg_neg]
    · rw [det_neg, det_one, Fintype.card_fin]; norm_num
  obtain ⟨h, hh⟩ := hall _ hA
  have := congrFun (congrFun hh 0) 0
  simp only [MonoidHom.one_apply, OneMemClass.coe_one, one_apply_eq, Matrix.neg_apply] at this
  norm_num at this

/-- The group of the instance is not compact (the source's `Hₙ` is a compact Lie group).
Catalogue: qt-con-the-subgroup-shn-and-its-spin-double-cover-s-hn. -/
theorem not_compactSpace : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  not_finite (Multiplicative ℤ)

end SymmetryType.WideningSpecialSpinCover
