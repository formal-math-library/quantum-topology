import Canon.AlgebraicTopology.TQFT.ModularFunctor.SliceValue.Boundary

open ExtendedSurface ModularFunctor.LabelSet TensorProduct
open scoped DirectSum

noncomputable section

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

open scoped Classical in
/-- B0 on a generator: `x_l ↦ [β_l ⊗ β₁] ⊗ x_l ⊗ β₁`, with no scalar.
Catalogue: qt-con-type-b0-e-slice-0-handle-meeting-the-vertical-boundary-and-t. -/
theorem bottomZeroSliceValue_lof (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) (l : Y.boundaryIndex → L) (x : V.space ⟨Y, l⟩) :
    bottomZeroSliceValue V A β D β₁ Y (DirectSum.lof ℂ _ _ l x) =
      DirectSum.lof ℂ _ _ l ((V.annulusStackElement A β l ⊗ₜ[ℂ] β₁) ⊗ₜ[ℂ] x ⊗ₜ[ℂ] β₁) := by
  simp [bottomZeroSliceValue]

open scoped Classical in
/-- B0 differs from I0 only in that one `β₁` has moved from `V(∂₁N)` to `V(∂_vN)`: moving it back
(`(w ⊗ v) ⊗ x ↦ (w ⊗ x) ⊗ v`) turns B0 into I0.
Catalogue: qt-con-type-b0-e-slice-0-handle-meeting-the-vertical-boundary-and-t. -/
theorem rightComm_bottomZeroSliceValue_lof (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) (l : Y.boundaryIndex → L) (x : V.space ⟨Y, l⟩) :
    DirectSum.lmap (fun l => LinearMap.rTensor ((V.space (D.labeled (fun _ => one))))
        (TensorProduct.rightComm ℂ (V.annulusStackSpace A l) ((V.space (D.labeled (fun _ => one))))
          (V.space ⟨Y, l⟩)).toLinearMap)
      (bottomZeroSliceValue V A β D β₁ Y (DirectSum.lof ℂ _ _ l x)) =
      zeroHandleSliceValue V A β D β₁ Y (DirectSum.lof ℂ _ _ l x) := by
  simp [bottomZeroSliceValue, zeroHandleSliceValue, TensorProduct.rightComm_tmul]

/-- A helper: `((m ⊗ -n) ⊗ p) ⊗ -n = ((m ⊗ n) ⊗ p) ⊗ n`. -/
theorem tmul_neg_tmul_tmul_neg {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module ℂ M] [Module ℂ N] [Module ℂ P] (m : M) (n : N) (p : P) :
    ((m ⊗ₜ[ℂ] (-n)) ⊗ₜ[ℂ] p) ⊗ₜ[ℂ] (-n) = ((m ⊗ₜ[ℂ] n) ⊗ₜ[ℂ] p) ⊗ₜ[ℂ] n := by
  simp only [TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  exact neg_neg (((m ⊗ₜ[ℂ] n) ⊗ₜ[ℂ] p) ⊗ₜ[ℂ] n)

/-- B0 does not see the sign ambiguity `β₁ ↦ -β₁` (two copies of `β₁`, as for I0 and B2).
Catalogue: qt-con-type-b0-e-slice-0-handle-meeting-the-vertical-boundary-and-t. -/
theorem bottomZeroSliceValue_neg (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) :
    bottomZeroSliceValue V A β D (-β₁) Y = bottomZeroSliceValue V A β D β₁ Y := by
  unfold bottomZeroSliceValue
  congr 1
  funext l
  exact LinearMap.ext fun x => tmul_neg_tmul_tmul_neg _ _ _

/-- Contracting `Σⱼ γʲ ⊗ δʲ` with `⟨γ, ψ_* δ⟩` gives `Σⱼ ⟨γʲ, δʲ⟩ = dim V(-P_abc)`.
Catalogue: qt-con-type-b1-e-slice-pair-of-pants-slice-meeting-the-vertical-bou. -/
theorem lift_pantsCoevaluation (V : ModularFunctor.WithDuality L) (P : StandardSurface 3) {a b c : L}
    (ψ : (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse) :
    TensorProduct.lift ((V.duality.pairing (P.labeled ![a, b, c])).compl₂ (V.map ψ).toLinearMap)
        (pantsCoevaluation V P ψ) =
      (Module.finrank ℂ (V.space (P.labeled ![a, b, c]).reverse) : ℂ) := by
  have := V.finiteDimensional (P.labeled ![a, b, c]).reverse
  have key : ∀ f, V.duality.pairing (P.labeled ![a, b, c])
      ((LinearEquiv.ofBijective _ (V.duality.pairing_bijective (P.labeled ![a, b, c]))).symm f) =
        f :=
    fun f => (LinearEquiv.ofBijective _ (V.duality.pairing_bijective _)).apply_symm_apply f
  rw [Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℂ _)]
  simp only [pantsCoevaluation, coevaluation_apply_one, map_sum, TensorProduct.comm_tmul,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lift.tmul,
    LinearMap.compl₂_apply, LinearEquiv.apply_symm_apply, key, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- `Σⱼ γʲ ⊗ δʲ ≠ 0` when `V_abc ≠ 0` (it is not the zero tensor).
Catalogue: qt-con-type-b1-e-slice-pair-of-pants-slice-meeting-the-vertical-bou. -/
theorem pantsCoevaluation_ne_zero (V : ModularFunctor.WithDuality L) (P : StandardSurface 3) {a b c : L}
    (ψ : (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    [Nontrivial (V.space (P.labeled ![a, b, c]).reverse)] : pantsCoevaluation V P ψ ≠ 0 := by
  have := V.finiteDimensional (P.labeled ![a, b, c]).reverse
  intro h0
  have h := lift_pantsCoevaluation V P ψ
  rw [h0, map_zero] at h
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ)
    (M := V.space (P.labeled ![a, b, c]).reverse)).ne') h.symm

def contractPants (V : ModularFunctor.WithDuality L) (P : StandardSurface 3) {a b c : L}
    (ψ : (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    (W : Type) [AddCommGroup W] [Module ℂ W] :
    (W ⊗[ℂ] (V.space (P.labeled ![a, b, c]))) ⊗[ℂ] (V.space (P.labeled ![(dual a), (dual c), (dual b)])) →ₗ[ℂ] W :=
  (TensorProduct.rid ℂ W).toLinearMap ∘ₗ LinearMap.lTensor W (TensorProduct.lift
    ((V.duality.pairing (P.labeled ![a, b, c])).compl₂ (V.map ψ).toLinearMap)) ∘ₗ
      (TensorProduct.assoc ℂ _ _ _).toLinearMap

/-- A helper: `contractPants ((w ⊗ γʲ) ⊗ δʲ) = dim V(-P_abc) • w`. -/
theorem contractPants_assoc_symm (V : ModularFunctor.WithDuality L) (P : StandardSurface 3) {a b c : L}
    (ψ : (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    (W : Type) [AddCommGroup W] [Module ℂ W] (w : W) :
    contractPants V P ψ W ((TensorProduct.assoc ℂ _ _ _).symm (w ⊗ₜ[ℂ] pantsCoevaluation V P ψ)) =
      (Module.finrank ℂ (V.space (P.labeled ![a, b, c]).reverse) : ℂ) • w := by
  simp only [contractPants, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul, lift_pantsCoevaluation,
    TensorProduct.rid_tmul]

open scoped Classical in
/-- B1 case 1 on a generator: component `(b, c)` is `S(a)⁻¹ [β_l ⊗ γʲ] ⊗ δʲ ⊗ x_{la}`.
Catalogue: qt-con-type-b1-e-slice-pair-of-pants-slice-meeting-the-vertical-bou. -/
theorem bottomOneSliceValueOneCircle_lof (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3)
    (ψ : ∀ a b c : L, (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L) (a : L)
    (x : V.space ⟨Y', Sum.elim l ![a] ∘ κ⟩) (bc : L × L) :
    DirectSum.component ℂ _ _ a (DirectSum.component ℂ _ _ l (bottomOneSliceValueOneCircle V A β
      P ψ Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ a x)))) bc =
      (↑(V.duality.S a)⁻¹ : ℂ) • ((TensorProduct.assoc ℂ _ _ _).symm
        (V.annulusStackElement A β l ⊗ₜ[ℂ] pantsCoevaluation V P (ψ a bc.1 bc.2)) ⊗ₜ[ℂ] x) := by
  simp [bottomOneSliceValueOneCircle]

open scoped Classical in
/-- B1 case 1: contracting the pants factors of component `(b, c)` leaves
`S(a)⁻¹ dim V_abc [β_l] ⊗ x_{la}` (the inverse of `S(a)`, and `Σⱼ γʲ ⊗ δʲ` the identity).
Catalogue: qt-con-type-b1-e-slice-pair-of-pants-slice-meeting-the-vertical-bou. -/
theorem contract_bottomOneSliceValueOneCircle (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3)
    (ψ : ∀ a b c : L, (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L) (a : L)
    (x : V.space ⟨Y', Sum.elim l ![a] ∘ κ⟩) (bc : L × L) :
    LinearMap.rTensor _ (contractPants V P (ψ a bc.1 bc.2) (V.annulusStackSpace A l))
      (DirectSum.component ℂ _ _ a (DirectSum.component ℂ _ _ l (bottomOneSliceValueOneCircle V A
        β P ψ Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ a x)))) bc) =
      ((↑(V.duality.S a)⁻¹ : ℂ) *
        (Module.finrank ℂ (V.space (P.labeled ![a, bc.1, bc.2]).reverse) : ℂ)) •
          (V.annulusStackElement A β l ⊗ₜ[ℂ] x) := by
  rw [bottomOneSliceValueOneCircle_lof, map_smul, LinearMap.rTensor_tmul,
    contractPants_assoc_symm, ← TensorProduct.smul_tmul', smul_smul]

open scoped Classical in
/-- B1 case 2 on a generator: component `a` is `S(b)⁻¹ S(c)⁻¹ [β_l ⊗ γʲ] ⊗ δʲ ⊗ x_{lbc}`.
Catalogue: qt-con-type-b1-e-slice-pair-of-pants-slice-meeting-the-vertical-bou. -/
theorem bottomOneSliceValueTwoCircles_lof (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3)
    (ψ : ∀ a b c : L, (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L)
    (bc : L × L) (x : V.space ⟨Y', Sum.elim l ![bc.1, bc.2] ∘ κ⟩) (a : L) :
    DirectSum.component ℂ _ _ bc (DirectSum.component ℂ _ _ l (bottomOneSliceValueTwoCircles V A
      β P ψ Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ bc x)))) a =
      (↑(V.duality.S bc.1)⁻¹ * ↑(V.duality.S bc.2)⁻¹ : ℂ) • ((TensorProduct.assoc ℂ _ _ _).symm
        (V.annulusStackElement A β l ⊗ₜ[ℂ] pantsCoevaluation V P (ψ a bc.1 bc.2)) ⊗ₜ[ℂ] x) := by
  simp [bottomOneSliceValueTwoCircles]

open scoped Classical in
/-- B1 case 2: contracting the pants factors of component `a` leaves
`S(b)⁻¹ S(c)⁻¹ dim V_abc [β_l] ⊗ x_{lbc}` (one inverse `S` for each of the two gluing circles).
Catalogue: qt-con-type-b1-e-slice-pair-of-pants-slice-meeting-the-vertical-bou. -/
theorem contract_bottomOneSliceValueTwoCircles (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3)
    (ψ : ∀ a b c : L, (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L)
    (bc : L × L) (x : V.space ⟨Y', Sum.elim l ![bc.1, bc.2] ∘ κ⟩) (a : L) :
    LinearMap.rTensor _ (contractPants V P (ψ a bc.1 bc.2) (V.annulusStackSpace A l))
      (DirectSum.component ℂ _ _ bc (DirectSum.component ℂ _ _ l (bottomOneSliceValueTwoCircles V
        A β P ψ Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ bc x)))) a) =
      ((↑(V.duality.S bc.1)⁻¹ * ↑(V.duality.S bc.2)⁻¹ : ℂ) *
        (Module.finrank ℂ (V.space (P.labeled ![a, bc.1, bc.2]).reverse) : ℂ)) •
          (V.annulusStackElement A β l ⊗ₜ[ℂ] x) := by
  rw [bottomOneSliceValueTwoCircles_lof, map_smul, LinearMap.rTensor_tmul,
    contractPants_assoc_symm, ← TensorProduct.smul_tmul', smul_smul]

open scoped Classical in
/-- B2 on a generator: `x_{l,1} ↦ S(1)⁻¹ [β_l ⊗ β₁] ⊗ x_{l,1} ⊗ β₁` (the inverse of `S(1)`).
Catalogue: qt-con-type-b2-e-slice-disk-meeting-the-vertical-boundary-and-the-v. -/
theorem bottomTwoSliceValue_lof (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y : ExtendedSurface) (κ : Y.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L)
    (x : V.space ⟨Y, Sum.elim l ![(one : L)] ∘ κ⟩) :
    bottomTwoSliceValue V A β D β₁ Y κ (DirectSum.lof ℂ _ _ l x) =
      DirectSum.lof ℂ _ _ l ((↑(V.duality.S one)⁻¹ : ℂ) •
        ((V.annulusStackElement A β l ⊗ₜ[ℂ] β₁) ⊗ₜ[ℂ] x ⊗ₜ[ℂ] β₁)) := by
  simp [bottomTwoSliceValue]

/-- B2 does not see the sign ambiguity `β₁ ↦ -β₁` (two copies of `β₁`).
Catalogue: qt-con-type-b2-e-slice-disk-meeting-the-vertical-boundary-and-the-v. -/
theorem bottomTwoSliceValue_neg (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y : ExtendedSurface) (κ : Y.boundaryIndex ≃ ι ⊕ Fin 1) :
    bottomTwoSliceValue V A β D (-β₁) Y κ = bottomTwoSliceValue V A β D β₁ Y κ := by
  unfold bottomTwoSliceValue
  congr 1
  funext l
  exact LinearMap.ext fun x =>
    congrArg ((↑(V.duality.S one)⁻¹ : ℂ) • ·) (tmul_neg_tmul_tmul_neg _ _ _)

open scoped Classical in
/-- T0 on a generator: `x_{l,1} ↦ [β_l ⊗ β₁] ⊗ x_{l,1}`, with no scalar.
Catalogue: qt-con-type-t0-e-slice-upside-down-type-b2-slice-and-the-value-of-z. -/
theorem topZeroSliceValue_lof (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y : ExtendedSurface) (κ : Y.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L)
    (x : V.space ⟨Y, Sum.elim l ![(one : L)] ∘ κ⟩) :
    topZeroSliceValue V A β D β₁ Y κ (DirectSum.lof ℂ _ _ l x) =
      DirectSum.lof ℂ _ _ l ((V.annulusStackElement A β l ⊗ₜ[ℂ] β₁) ⊗ₜ[ℂ] x) := by
  simp [topZeroSliceValue]

open scoped Classical in
/-- T0 followed by `⊗ β₁` is `S(1)` times B2: the two differ exactly by the factor `S(1)⁻¹`.
Catalogue: qt-con-type-t0-e-slice-upside-down-type-b2-slice-and-the-value-of-z. -/
theorem topZeroSliceValue_tmul_eq_bottomTwoSliceValue (V : ModularFunctor.WithDuality L)
    (A : StandardSurface 2) (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1)
    (β₁ : (V.space (D.labeled (fun _ => one)))) {ι : Type} (Y : ExtendedSurface) (κ : Y.boundaryIndex ≃ ι ⊕ Fin 1)
    (l : ι → L) (x : V.space ⟨Y, Sum.elim l ![(one : L)] ∘ κ⟩) :
    DirectSum.lmap (fun _ => (TensorProduct.mk ℂ _ _).flip β₁)
        (topZeroSliceValue V.toModularFunctor A β D β₁ Y κ (DirectSum.lof ℂ _ _ l x)) =
      (V.duality.S one : ℂ) • bottomTwoSliceValue V A β D β₁ Y κ (DirectSum.lof ℂ _ _ l x) := by
  simp [topZeroSliceValue, bottomTwoSliceValue, smul_smul]

open scoped Classical in
/-- T0 is the zero map when `β₁ = 0` (one copy of `β₁`, so T0 is linear in it).
Catalogue: qt-con-type-t0-e-slice-upside-down-type-b2-slice-and-the-value-of-z. -/
theorem topZeroSliceValue_zero (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) {ι : Type}
    (Y : ExtendedSurface) (κ : Y.boundaryIndex ≃ ι ⊕ Fin 1) :
    topZeroSliceValue V A β D 0 Y κ = 0 := by
  apply DirectSum.linearMap_ext
  intro l
  ext x : 1
  unfold topZeroSliceValue
  simp

open scoped Classical in
/-- T1 case 1 on a generator: `x_{lâ} ⊗ γ_abc ↦ [β_l ⊗ γ_abc] ⊗ x_{lâ}`, with no scalar.
Catalogue: qt-con-type-t1-e-slice-upside-down-type-b1-slice-and-the-value-of-z. -/
theorem topOneSliceValueOneCircle_lof (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3) {ι : Type}
    (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L) (p : L × L × L)
    (x : V.space ⟨Y', Sum.elim l ![dual p.1] ∘ κ⟩) (γ : (V.space (P.labeled ![p.1, p.2.1, p.2.2]))) :
    topOneSliceValueOneCircle V A β P Y' κ
        (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ p (x ⊗ₜ[ℂ] γ))) =
      DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ p
        ((V.annulusStackElement A β l ⊗ₜ[ℂ] γ) ⊗ₜ[ℂ] x)) := by
  simp [topOneSliceValueOneCircle]

open scoped Classical in
/-- T1 case 1 for closed `Y` (`n = 0`): under `W_∅ = ℂ` it is the swap `x ⊗ γ ↦ γ ⊗ x`.
Catalogue: qt-con-type-t1-e-slice-upside-down-type-b1-slice-and-the-value-of-z. -/
theorem topOneSliceValueOneCircle_of_isEmpty (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3) {ι : Type} [IsEmpty ι]
    (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L) (p : L × L × L)
    (x : V.space ⟨Y', Sum.elim l ![dual p.1] ∘ κ⟩) (γ : (V.space (P.labeled ![p.1, p.2.1, p.2.2]))) :
    LinearMap.rTensor _ ((TensorProduct.lid ℂ _).toLinearMap ∘ₗ
      LinearMap.rTensor _ (PiTensorProduct.isEmptyEquiv (R := ℂ) ι).toLinearMap)
        (DirectSum.component ℂ _ _ p (DirectSum.component ℂ _ _ l (topOneSliceValueOneCircle V A β
          P Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ p (x ⊗ₜ[ℂ] γ)))))) =
      γ ⊗ₜ[ℂ] x := by
  simp [topOneSliceValueOneCircle, PreModularFunctor.annulusStackElement]

open scoped Classical in
/-- T1 case 2 on a generator: `x_{lb̂ĉ} ⊗ γ_abc ↦ [β_l ⊗ γ_abc] ⊗ x_{lb̂ĉ}`, with no scalar.
Catalogue: qt-con-type-t1-e-slice-upside-down-type-b1-slice-and-the-value-of-z. -/
theorem topOneSliceValueTwoCircles_lof (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3) {ι : Type}
    (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L) (p : L × L × L)
    (x : V.space ⟨Y', Sum.elim l ![dual p.2.1, dual p.2.2] ∘ κ⟩)
    (γ : (V.space (P.labeled ![p.1, p.2.1, p.2.2]))) :
    topOneSliceValueTwoCircles V A β P Y' κ
        (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ p (x ⊗ₜ[ℂ] γ))) =
      DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ p
        ((V.annulusStackElement A β l ⊗ₜ[ℂ] γ) ⊗ₜ[ℂ] x)) := by
  simp [topOneSliceValueTwoCircles]

open scoped Classical in
/-- T1 case 2 for closed `Y` (`n = 0`): under `W_∅ = ℂ` it is the swap `x ⊗ γ ↦ γ ⊗ x`.
Catalogue: qt-con-type-t1-e-slice-upside-down-type-b1-slice-and-the-value-of-z. -/
theorem topOneSliceValueTwoCircles_of_isEmpty (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3) {ι : Type} [IsEmpty ι]
    (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L) (p : L × L × L)
    (x : V.space ⟨Y', Sum.elim l ![dual p.2.1, dual p.2.2] ∘ κ⟩)
    (γ : (V.space (P.labeled ![p.1, p.2.1, p.2.2]))) :
    LinearMap.rTensor _ ((TensorProduct.lid ℂ _).toLinearMap ∘ₗ
      LinearMap.rTensor _ (PiTensorProduct.isEmptyEquiv (R := ℂ) ι).toLinearMap)
        (DirectSum.component ℂ _ _ p (DirectSum.component ℂ _ _ l (topOneSliceValueTwoCircles V A
          β P Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ p (x ⊗ₜ[ℂ] γ)))))) =
      γ ⊗ₜ[ℂ] x := by
  simp [topOneSliceValueTwoCircles, PreModularFunctor.annulusStackElement]

open scoped Classical in
/-- T2 on a generator: `x_l ↦ [β_l ⊗ β₁] ⊗ x_l`, with no scalar.
Catalogue: qt-con-type-t2-e-slice-upside-down-type-b0-slice-and-the-value-of-z. -/
theorem topTwoSliceValue_lof (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) (l : Y.boundaryIndex → L) (x : V.space ⟨Y, l⟩) :
    topTwoSliceValue V A β D β₁ Y (DirectSum.lof ℂ _ _ l x) =
      DirectSum.lof ℂ _ _ l ((V.annulusStackElement A β l ⊗ₜ[ℂ] β₁) ⊗ₜ[ℂ] x) := by
  simp [topTwoSliceValue]

open scoped Classical in
/-- T2 followed by `⊗ β₁` is B0: T2 and B0 carry the same scalar (none).
Catalogue: qt-con-type-t2-e-slice-upside-down-type-b0-slice-and-the-value-of-z. -/
theorem topTwoSliceValue_tmul_eq_bottomZeroSliceValue (V : ModularFunctor L)
    (A : StandardSurface 2) (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1)
    (β₁ : (V.space (D.labeled (fun _ => one)))) (Y : ExtendedSurface) (l : Y.boundaryIndex → L)
    (x : V.space ⟨Y, l⟩) :
    DirectSum.lmap (fun _ => (TensorProduct.mk ℂ _ _).flip β₁)
        (topTwoSliceValue V A β D β₁ Y (DirectSum.lof ℂ _ _ l x)) =
      bottomZeroSliceValue V A β D β₁ Y (DirectSum.lof ℂ _ _ l x) := by
  simp [topTwoSliceValue, bottomZeroSliceValue]

open scoped Classical in
/-- T2 is the zero map when `β₁ = 0` (one copy of `β₁`, so T2 is linear in it).
Catalogue: qt-con-type-t2-e-slice-upside-down-type-b0-slice-and-the-value-of-z. -/
theorem topTwoSliceValue_zero (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (Y : ExtendedSurface) :
    topTwoSliceValue V A β D 0 Y = 0 := by
  apply DirectSum.linearMap_ext
  intro l
  ext x : 1
  unfold topTwoSliceValue
  simp

/-- A helper: over `ℂ`, a pure tensor of nonzero vectors is nonzero. -/
theorem tmul_ne_zero_of_ne_zero {M N : Type} [AddCommMonoid M] [AddCommMonoid N] [Module ℂ M]
    [Module ℂ N] {m : M} {n : N} (hm : m ≠ 0) (hn : n ≠ 0) : m ⊗ₜ[ℂ] n ≠ 0 := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hm
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  intro h
  have h' := congrArg (TensorProduct.lid ℂ ℂ ∘ TensorProduct.map φ ψ) h
  simp only [Function.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul, map_zero,
    smul_eq_mul] at h'
  exact mul_ne_zero hφ hψ h'

/-- A helper: the inclusion of a nonzero vector into one summand of a direct sum is nonzero. -/
theorem lof_ne_zero_of_ne_zero {ι : Type} [DecidableEq ι] {M : ι → Type}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] (i : ι) {y : M i} (hy : y ≠ 0) :
    DirectSum.lof ℂ ι M i y ≠ 0 :=
  fun h => hy (by simpa using congrArg (DirectSum.component ℂ ι M i) h)

open scoped Classical in
/-- B0 sends a nonzero generator `x_l` to a nonzero vector when `β_l ≠ 0` and `β₁ ≠ 0`: the value
`[β_l ⊗ β₁] ⊗ x_l ⊗ β₁` is not the zero map's `0`.
Catalogue: qt-con-type-b0-e-slice-0-handle-meeting-the-vertical-boundary-and-t. -/
theorem bottomZeroSliceValue_lof_ne_zero (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) (l : Y.boundaryIndex → L) (x : V.space ⟨Y, l⟩)
    (hβ : V.annulusStackElement A β l ≠ 0) (hβ₁ : β₁ ≠ 0) (hx : x ≠ 0) :
    bottomZeroSliceValue V A β D β₁ Y (DirectSum.lof ℂ _ _ l x) ≠ 0 := by
  rw [bottomZeroSliceValue_lof]
  exact lof_ne_zero_of_ne_zero _
    (tmul_ne_zero_of_ne_zero (tmul_ne_zero_of_ne_zero (tmul_ne_zero_of_ne_zero hβ hβ₁) hx) hβ₁)

open scoped Classical in
/-- B1 case 1: when `β_l ≠ 0`, `V_abc ≠ 0` and `x_{la} ≠ 0`, the `(b, c)` component of the value
on `x_{la}`, `S(a)⁻¹ [β_l ⊗ γʲ] ⊗ δʲ ⊗ x_{la}`, is nonzero (not the zero map's `0`).
Catalogue: qt-con-type-b1-e-slice-pair-of-pants-slice-meeting-the-vertical-bou. -/
theorem bottomOneSliceValueOneCircle_lof_ne_zero (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3)
    (ψ : ∀ a b c : L, (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L) (a : L)
    (x : V.space ⟨Y', Sum.elim l ![a] ∘ κ⟩) (bc : L × L)
    (hβ : V.annulusStackElement A β l ≠ 0)
    [Nontrivial (V.space (P.labeled ![a, bc.1, bc.2]).reverse)] (hx : x ≠ 0) :
    DirectSum.component ℂ _ _ a (DirectSum.component ℂ _ _ l (bottomOneSliceValueOneCircle V A β
      P ψ Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ a x)))) bc ≠ 0 := by
  rw [bottomOneSliceValueOneCircle_lof]
  refine smul_ne_zero (by simp) (tmul_ne_zero_of_ne_zero ?_ hx)
  rw [LinearEquiv.map_ne_zero_iff]
  exact tmul_ne_zero_of_ne_zero hβ (pantsCoevaluation_ne_zero V P (ψ a bc.1 bc.2))

open scoped Classical in
/-- B1 case 2: when `β_l ≠ 0`, `V_abc ≠ 0` and `x_{lbc} ≠ 0`, the `a` component of the value on
`x_{lbc}`, `S(b)⁻¹ S(c)⁻¹ [β_l ⊗ γʲ] ⊗ δʲ ⊗ x_{lbc}`, is nonzero (not the zero map's `0`).
Catalogue: qt-con-type-b1-e-slice-pair-of-pants-slice-meeting-the-vertical-bou. -/
theorem bottomOneSliceValueTwoCircles_lof_ne_zero (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3)
    (ψ : ∀ a b c : L, (P.labeled ![dual a, dual c, dual b]).Hom (P.labeled ![a, b, c]).reverse)
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L)
    (bc : L × L) (x : V.space ⟨Y', Sum.elim l ![bc.1, bc.2] ∘ κ⟩) (a : L)
    (hβ : V.annulusStackElement A β l ≠ 0)
    [Nontrivial (V.space (P.labeled ![a, bc.1, bc.2]).reverse)] (hx : x ≠ 0) :
    DirectSum.component ℂ _ _ bc (DirectSum.component ℂ _ _ l (bottomOneSliceValueTwoCircles V A
      β P ψ Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ bc x)))) a ≠ 0 := by
  rw [bottomOneSliceValueTwoCircles_lof]
  refine smul_ne_zero (by simp) (tmul_ne_zero_of_ne_zero ?_ hx)
  rw [LinearEquiv.map_ne_zero_iff]
  exact tmul_ne_zero_of_ne_zero hβ (pantsCoevaluation_ne_zero V P (ψ a bc.1 bc.2))

open scoped Classical in
/-- B2 sends a nonzero generator `x_{l,1}` to a nonzero vector when `β_l ≠ 0` and `β₁ ≠ 0`: the
value `S(1)⁻¹ [β_l ⊗ β₁] ⊗ x_{l,1} ⊗ β₁` is not the zero map's `0`.
Catalogue: qt-con-type-b2-e-slice-disk-meeting-the-vertical-boundary-and-the-v. -/
theorem bottomTwoSliceValue_lof_ne_zero (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y : ExtendedSurface) (κ : Y.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L)
    (x : V.space ⟨Y, Sum.elim l ![(one : L)] ∘ κ⟩)
    (hβ : V.annulusStackElement A β l ≠ 0) (hβ₁ : β₁ ≠ 0) (hx : x ≠ 0) :
    bottomTwoSliceValue V A β D β₁ Y κ (DirectSum.lof ℂ _ _ l x) ≠ 0 := by
  rw [bottomTwoSliceValue_lof]
  exact lof_ne_zero_of_ne_zero _ (smul_ne_zero (by simp)
    (tmul_ne_zero_of_ne_zero (tmul_ne_zero_of_ne_zero (tmul_ne_zero_of_ne_zero hβ hβ₁) hx) hβ₁))

open scoped Classical in
/-- T0 sends a nonzero generator `x_{l,1}` to a nonzero vector when `β_l ≠ 0` and `β₁ ≠ 0`: the
value `[β_l ⊗ β₁] ⊗ x_{l,1}` is not the zero map's `0`.
Catalogue: qt-con-type-t0-e-slice-upside-down-type-b2-slice-and-the-value-of-z. -/
theorem topZeroSliceValue_lof_ne_zero (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y : ExtendedSurface) (κ : Y.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L)
    (x : V.space ⟨Y, Sum.elim l ![(one : L)] ∘ κ⟩)
    (hβ : V.annulusStackElement A β l ≠ 0) (hβ₁ : β₁ ≠ 0) (hx : x ≠ 0) :
    topZeroSliceValue V A β D β₁ Y κ (DirectSum.lof ℂ _ _ l x) ≠ 0 := by
  rw [topZeroSliceValue_lof]
  exact lof_ne_zero_of_ne_zero _ (tmul_ne_zero_of_ne_zero (tmul_ne_zero_of_ne_zero hβ hβ₁) hx)

open scoped Classical in
/-- T1 case 1 sends a nonzero generator `x_{lâ} ⊗ γ_abc` to a nonzero vector when `β_l ≠ 0`: the
value `[β_l ⊗ γ_abc] ⊗ x_{lâ}` is not the zero map's `0`.
Catalogue: qt-con-type-t1-e-slice-upside-down-type-b1-slice-and-the-value-of-z. -/
theorem topOneSliceValueOneCircle_lof_ne_zero (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3) {ι : Type}
    (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 1) (l : ι → L) (p : L × L × L)
    (x : V.space ⟨Y', Sum.elim l ![dual p.1] ∘ κ⟩) (γ : (V.space (P.labeled ![p.1, p.2.1, p.2.2])))
    (hβ : V.annulusStackElement A β l ≠ 0) (hx : x ≠ 0) (hγ : γ ≠ 0) :
    topOneSliceValueOneCircle V A β P Y' κ
        (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ p (x ⊗ₜ[ℂ] γ))) ≠ 0 := by
  rw [topOneSliceValueOneCircle_lof]
  exact lof_ne_zero_of_ne_zero _ (lof_ne_zero_of_ne_zero _
    (tmul_ne_zero_of_ne_zero (tmul_ne_zero_of_ne_zero hβ hγ) hx))

open scoped Classical in
/-- T1 case 2 sends a nonzero generator `x_{lb̂ĉ} ⊗ γ_abc` to a nonzero vector when `β_l ≠ 0`:
the value `[β_l ⊗ γ_abc] ⊗ x_{lb̂ĉ}` is not the zero map's `0`.
Catalogue: qt-con-type-t1-e-slice-upside-down-type-b1-slice-and-the-value-of-z. -/
theorem topOneSliceValueTwoCircles_lof_ne_zero (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (P : StandardSurface 3) {ι : Type}
    (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L) (p : L × L × L)
    (x : V.space ⟨Y', Sum.elim l ![dual p.2.1, dual p.2.2] ∘ κ⟩)
    (γ : (V.space (P.labeled ![p.1, p.2.1, p.2.2])))
    (hβ : V.annulusStackElement A β l ≠ 0) (hx : x ≠ 0) (hγ : γ ≠ 0) :
    topOneSliceValueTwoCircles V A β P Y' κ
        (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ p (x ⊗ₜ[ℂ] γ))) ≠ 0 := by
  rw [topOneSliceValueTwoCircles_lof]
  exact lof_ne_zero_of_ne_zero _ (lof_ne_zero_of_ne_zero _
    (tmul_ne_zero_of_ne_zero (tmul_ne_zero_of_ne_zero hβ hγ) hx))

open scoped Classical in
/-- T2 sends a nonzero generator `x_l` to a nonzero vector when `β_l ≠ 0` and `β₁ ≠ 0`: the value
`[β_l ⊗ β₁] ⊗ x_l` is not the zero map's `0`.
Catalogue: qt-con-type-t2-e-slice-upside-down-type-b0-slice-and-the-value-of-z. -/
theorem topTwoSliceValue_lof_ne_zero (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) (l : Y.boundaryIndex → L) (x : V.space ⟨Y, l⟩)
    (hβ : V.annulusStackElement A β l ≠ 0) (hβ₁ : β₁ ≠ 0) (hx : x ≠ 0) :
    topTwoSliceValue V A β D β₁ Y (DirectSum.lof ℂ _ _ l x) ≠ 0 := by
  rw [topTwoSliceValue_lof]
  exact lof_ne_zero_of_ne_zero _ (tmul_ne_zero_of_ne_zero (tmul_ne_zero_of_ne_zero hβ hβ₁) hx)

end ModularFunctor
