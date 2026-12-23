import Canon.AlgebraicTopology.TQFT.ModularFunctor.SliceValue

open ExtendedSurface ModularFunctor.LabelSet TensorProduct
open scoped DirectSum

noncomputable section

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L]

variable [Finite L]

namespace PreModularFunctor

/-- `W_∅` is a line (`V(A⁰) = V(∅) ≅ ℂ`), not `0`.
Catalogue: qt-not-the-vector-space-w-l-attached-to-a-sequence-of-labels-l. -/
theorem finrank_annulusStackSpace_of_isEmpty (V : _root_.PreModularFunctor L)
    (A : StandardSurface 2) {ι : Type} [IsEmpty ι] (l : ι → L) :
    Module.finrank ℂ (V.annulusStackSpace A l) = 1 :=
  (PiTensorProduct.isEmptyEquiv ι).finrank_eq.trans (Module.finrank_self ℂ)

/-- For a single annulus, `W_{(a)} ≅ V_{aâ}`.
Catalogue: qt-not-the-vector-space-w-l-attached-to-a-sequence-of-labels-l. -/
theorem nonempty_annulusStackSpace_equiv_of_unique (V : _root_.PreModularFunctor L)
    (A : StandardSurface 2) {ι : Type} [Unique ι] (l : ι → L) :
    Nonempty (V.annulusStackSpace A l ≃ₗ[ℂ] (V.space (A.labeled ![(l default), (dual (l default))]))) :=
  ⟨PiTensorProduct.subsingletonEquiv default⟩

/-- `β_∅ = 1` under `W_∅ = ℂ`.
Catalogue: qt-not-the-canonical-element-l-of-w-l. -/
theorem isEmptyEquiv_annulusStackElement (V : _root_.PreModularFunctor L)
    (A : StandardSurface 2) (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) {ι : Type} [IsEmpty ι]
    (l : ι → L) : PiTensorProduct.isEmptyEquiv ι (V.annulusStackElement A β l) = 1 :=
  PiTensorProduct.isEmptyEquiv_apply_tprod ι _

/-- `β_{(a)} = β_{aâ}` under `W_{(a)} ≅ V_{aâ}`.
Catalogue: qt-not-the-canonical-element-l-of-w-l. -/
theorem subsingletonEquiv_annulusStackElement (V : _root_.PreModularFunctor L)
    (A : StandardSurface 2) (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) {ι : Type} [Unique ι]
    (l : ι → L) :
    PiTensorProduct.subsingletonEquiv default (V.annulusStackElement A β l) = β (l default) :=
  PiTensorProduct.subsingletonEquiv_apply_tprod _ _

end PreModularFunctor

/-- The identity le-morphism `(Y, l) → (Y, l)` over `(id, 0)`. -/
def idLift (Y : ExtendedSurface) (l : Y.boundaryIndex → L) :
    {F : LabeledExtendedSurface.Hom (⟨Y, l⟩ : LabeledExtendedSurface L)
      ⟨Y, l ∘ (Equiv.refl Y.boundaryIndex).symm⟩ // F.toExtendedMorphism = ExtendedMorphism.id Y} :=
  ⟨⟨ExtendedMorphism.id Y, ⟨Homeo.refl Y, rfl, fun i => ⟨i, fun _ => rfl, rfl⟩⟩⟩, rfl⟩

/-- A helper: `idLift` acts as the identity (the functor law `V(id) = id`). -/
theorem map_idLift (V : ModularFunctor L) (Y : ExtendedSurface) (l : Y.boundaryIndex → L)
    (x : V.space ⟨Y, l⟩) : V.map (idLift Y l).1 x = x :=
  LinearEquiv.congr_fun (V.map_id _ (idLift Y l).2) x

open scoped Classical in
/-- `Z⁰` of the mapping cylinder of `id_Y` is `x_l ↦ [β_l] ⊗ x_l`, with no scalar.
Catalogue: qt-con-trivial-e-slice-and-the-value-of-z-0-on-it. -/
theorem trivialSliceValue_id (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (Y : ExtendedSurface) (l : Y.boundaryIndex → L)
    (x : V.space ⟨Y, l⟩) :
    trivialSliceValue V A β (ExtendedMorphism.id Y) (Equiv.refl _) (idLift Y)
        (DirectSum.lof ℂ _ _ l x) =
      DirectSum.lof ℂ _ _ l (V.annulusStackElement A β l ⊗ₜ[ℂ] x) := by
  simp only [trivialSliceValue, DirectSum.lmap_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_idLift]
  rfl

open scoped Classical in
/-- For closed `Y₀` (`n = 0`): under `W_∅ = ℂ`, `Z⁰(I_f)` is `f_*` (so `β_∅ = 1`).
Catalogue: qt-con-trivial-e-slice-and-the-value-of-z-0-on-it. -/
theorem trivialSliceValue_of_isEmpty (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) {Y₀ Y₁ : ExtendedSurface}
    [IsEmpty Y₀.boundaryIndex] (f : ExtendedMorphism Y₀ Y₁)
    (σ : Y₀.boundaryIndex ≃ Y₁.boundaryIndex)
    (F : ∀ l : Y₀.boundaryIndex → L,
      {F : LabeledExtendedSurface.Hom (⟨Y₀, l⟩ : LabeledExtendedSurface L) ⟨Y₁, l ∘ σ.symm⟩ //
        F.toExtendedMorphism = f}) (l : Y₀.boundaryIndex → L) (x : V.space ⟨Y₀, l⟩) :
    TensorProduct.lid ℂ _ (LinearMap.rTensor _
      (PiTensorProduct.isEmptyEquiv (R := ℂ) Y₀.boundaryIndex).toLinearMap
        (DirectSum.component ℂ _ _ l (trivialSliceValue V A β f σ F (DirectSum.lof ℂ _ _ l x)))) =
      V.map (F l).1 x := by
  simp [trivialSliceValue, PreModularFunctor.annulusStackElement]

/-- A helper: `(m ⊗ -n) ⊗ -n = (m ⊗ n) ⊗ n`. -/
theorem tmul_neg_tmul_neg {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℂ M]
    [Module ℂ N] (m : M) (n : N) : (m ⊗ₜ[ℂ] (-n)) ⊗ₜ[ℂ] (-n) = (m ⊗ₜ[ℂ] n) ⊗ₜ[ℂ] n := by
  simp only [TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_neg]

open scoped Classical in
/-- I0 on a generator: `x_l ↦ [β_l] ⊗ x_l ⊗ β₁ ⊗ β₁`, with no scalar.
Catalogue: qt-con-type-i0-e-slice-attaching-a-0-handle-and-the-value-of-z-0-on. -/
theorem zeroHandleSliceValue_lof (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) (l : Y.boundaryIndex → L) (x : V.space ⟨Y, l⟩) :
    zeroHandleSliceValue V A β D β₁ Y (DirectSum.lof ℂ _ _ l x) =
      DirectSum.lof ℂ _ _ l (V.annulusStackElement A β l ⊗ₜ[ℂ] x ⊗ₜ[ℂ] β₁ ⊗ₜ[ℂ] β₁) := by
  simp [zeroHandleSliceValue]

/-- I0 does not see the sign ambiguity `β₁ ↦ -β₁` of the distinguished vector.
Catalogue: qt-con-type-i0-e-slice-attaching-a-0-handle-and-the-value-of-z-0-on. -/
theorem zeroHandleSliceValue_neg (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    (Y : ExtendedSurface) :
    zeroHandleSliceValue V A β D (-β₁) Y = zeroHandleSliceValue V A β D β₁ Y := by
  unfold zeroHandleSliceValue
  congr 1
  funext l
  exact LinearMap.ext fun x => tmul_neg_tmul_neg _ _

open scoped Classical in
/-- I1 on a generator: `x_l ↦ [β_l] ⊗ x_l ⊗ β₁₁`, with no scalar.
Catalogue: qt-con-type-i1-e-slice-attaching-a-1-handle-and-the-value-of-z-0-on. -/
theorem oneHandleSliceValue_lof (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) {ι : Type} (Y' : ExtendedSurface)
    (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L)
    (x : V.space ⟨Y', Sum.elim l ![(one : L), one] ∘ κ⟩) :
    oneHandleSliceValue V A β Y' κ (DirectSum.lof ℂ _ _ l x) =
      DirectSum.lof ℂ _ _ l (V.annulusStackElement A β l ⊗ₜ[ℂ] x ⊗ₜ[ℂ] β one) := by
  simp [oneHandleSliceValue]

open scoped Classical in
/-- I1 for closed `Y` (`n = 0`): under `W_∅ = ℂ` it is `x ↦ x ⊗ β₁₁`.
Catalogue: qt-con-type-i1-e-slice-attaching-a-1-handle-and-the-value-of-z-0-on. -/
theorem oneHandleSliceValue_of_isEmpty (V : ModularFunctor L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) {ι : Type} [IsEmpty ι] (Y' : ExtendedSurface)
    (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L)
    (x : V.space ⟨Y', Sum.elim l ![(one : L), one] ∘ κ⟩) :
    LinearMap.rTensor _ ((TensorProduct.lid ℂ _).toLinearMap ∘ₗ
      LinearMap.rTensor _ (PiTensorProduct.isEmptyEquiv (R := ℂ) ι).toLinearMap)
        (DirectSum.component ℂ _ _ l (oneHandleSliceValue V A β Y' κ (DirectSum.lof ℂ _ _ l x))) =
      x ⊗ₜ[ℂ] β one := by
  simp [oneHandleSliceValue, PreModularFunctor.annulusStackElement]

open scoped Classical in
/-- I2 on the summand `a = 1`: `x ↦ S(1)⁻¹ [β_l] ⊗ x ⊗ β₁ ⊗ β₁` (the inverse of `S(1)`).
Catalogue: qt-con-type-i2-e-slice-attaching-a-2-handle-and-the-value-of-z-0-on. -/
theorem twoHandleSliceValue_lof_one (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L)
    (x : V.space ⟨Y', Sum.elim l ![one, dual one] ∘ κ⟩) :
    twoHandleSliceValue V A β D β₁ Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ one x)) =
      DirectSum.lof ℂ _ _ l ((↑(V.duality.S one)⁻¹ : ℂ) •
        (V.annulusStackElement A β l ⊗ₜ[ℂ] x ⊗ₜ[ℂ] β₁ ⊗ₜ[ℂ] β₁)) := by
  simp [twoHandleSliceValue]

open scoped Classical in
/-- I2 vanishes on the summands `a ≠ 1`: only `a = 1` reaches `V(Y' ∪ D ⊔ D)`.
Catalogue: qt-con-type-i2-e-slice-attaching-a-2-handle-and-the-value-of-z-0-on. -/
theorem twoHandleSliceValue_lof_of_ne (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (D : StandardSurface 1) (β₁ : (V.space (D.labeled (fun _ => one))))
    {ι : Type} (Y' : ExtendedSurface) (κ : Y'.boundaryIndex ≃ ι ⊕ Fin 2) (l : ι → L) (a : L)
    (ha : a ≠ one) (x : V.space ⟨Y', Sum.elim l ![a, dual a] ∘ κ⟩) :
    twoHandleSliceValue V A β D β₁ Y' κ (DirectSum.lof ℂ _ _ l (DirectSum.lof ℂ _ _ a x)) = 0 := by
  simp [twoHandleSliceValue, DirectSum.component.of, ha]

open scoped Classical in
/-- I3 on a generator: `x_l ↦ S(1) [β_l] ⊗ x_l`, i.e. `S(1)` times `Z⁰` of the trivial e-slice
`I_id_{Y'}`.
Catalogue: qt-con-type-i3-e-slice-attaching-a-3-handle-and-the-value-of-z-0-on. -/
theorem threeHandleSliceValue_lof (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (Y' : ExtendedSurface)
    (l : Y'.boundaryIndex → L) (x : V.space ⟨Y', l⟩) :
    threeHandleSliceValue V A β Y' (DirectSum.lof ℂ _ _ l x) =
      (V.duality.S one : ℂ) • trivialSliceValue V.toModularFunctor A β (ExtendedMorphism.id Y') (Equiv.refl _)
        (idLift Y') (DirectSum.lof ℂ _ _ l x) := by
  rw [trivialSliceValue_id]
  simp only [threeHandleSliceValue, DirectSum.lmap_lof, LinearMap.smul_apply, map_smul,
    TensorProduct.mk_apply]
  rfl

open scoped Classical in
/-- I3 for closed `Y'` (`n = 0`): under `W_∅ = ℂ` it is `x ↦ S(1) x`.
Catalogue: qt-con-type-i3-e-slice-attaching-a-3-handle-and-the-value-of-z-0-on. -/
theorem threeHandleSliceValue_of_isEmpty (V : ModularFunctor.WithDuality L) (A : StandardSurface 2)
    (β : ∀ a : L, (V.space (A.labeled ![a, (dual a)]))) (Y' : ExtendedSurface)
    [IsEmpty Y'.boundaryIndex] (l : Y'.boundaryIndex → L) (x : V.space ⟨Y', l⟩) :
    TensorProduct.lid ℂ _ (LinearMap.rTensor _
      (PiTensorProduct.isEmptyEquiv (R := ℂ) Y'.boundaryIndex).toLinearMap
        (DirectSum.component ℂ _ _ l (threeHandleSliceValue V A β Y' (DirectSum.lof ℂ _ _ l x)))) =
      (V.duality.S one : ℂ) • x := by
  simp [threeHandleSliceValue, PreModularFunctor.annulusStackElement]

end ModularFunctor
