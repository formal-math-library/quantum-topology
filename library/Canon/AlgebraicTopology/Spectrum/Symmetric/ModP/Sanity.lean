import Canon.AlgebraicTopology.Spectrum.Symmetric.ModP
import Mathlib.CategoryTheory.Monoidal.Preadditive

universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Pretriangulated.Sanity

open MooreSpectrum

/-- The Adams period at `p = 2` is `8` (the map `v₁⁴ : Σ⁸ S/2 → S/2`), not `2p − 2 = 2`. -/
theorem adamsPeriod_two : adamsPeriod 2 = 8 := by decide

/-- The Adams period at `p = 3` is `2p − 2 = 4`. -/
theorem adamsPeriod_three : adamsPeriod 3 = 4 := by decide

/-- The Adams period at `p = 5` is `2p − 2 = 8`. -/
theorem adamsPeriod_five : adamsPeriod 5 = 8 := by decide

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {p : ℕ} [Fact p.Prime]

/-- The unit `X = 𝕊`: `π_k(𝕊; ℤ/p) ≅ π_k(S/p)` as groups, by the unitor `S/p ∧ 𝕊 ≅ S/p`. -/
theorem modPHomotopy_unit (M : MooreSpectrum C p 1) (k : ℤ) :
    Nonempty (M.modPHomotopy (𝟙_ C) k ≃+ ((𝟙_ C)⟦k⟧ ⟶ M.obj)) :=
  ⟨{ toFun := fun a => a ≫ (ρ_ M.obj).hom
     invFun := fun b => b ≫ (ρ_ M.obj).inv
     left_inv := fun a => by simp
     right_inv := fun b => by simp
     map_add' := fun a b => Preadditive.add_comp _ _ _ _ _ _ }⟩

/-- `p` kills the mod `p` reduction `π_k X → π_k(X; ℤ/p)`, `a ↦ (i ∧ X) ∘ a`, of every class. -/
theorem modPHomotopy_p_smul_reduction [MonoidalPreadditive C] (M : MooreSpectrum C p 1) {X : C}
    {k : ℤ} (a : (𝟙_ C)⟦k⟧ ⟶ X) :
    (p : ℤ) • (a ≫ (λ_ X).inv ≫ M.incl ▷ X : M.modPHomotopy X k) = 0 := by
  have h : (((p : ℤ) ^ 1) • 𝟙 (𝟙_ C)) ≫ M.incl = 0 :=
    comp_distTriang_mor_zero₁₂ _ M.distinguished
  rw [pow_one, Preadditive.zsmul_comp, Category.id_comp] at h
  have h' : (p : ℤ) • (M.incl ▷ X) = 0 :=
    calc (p : ℤ) • (M.incl ▷ X) = (tensorRight X).map ((p : ℤ) • M.incl) :=
          (Functor.map_zsmul (tensorRight X)).symm
      _ = 0 := by rw [h]; exact (tensorRight X).map_zero _ _
  rw [← Preadditive.comp_zsmul, ← Preadditive.comp_zsmul, h']
  simp

/-- Degenerate case: the mod `p` homotopy groups of a zero spectrum are trivial. -/
theorem modPHomotopy_subsingleton_of_isZero [MonoidalPreadditive C] (M : MooreSpectrum C p 1)
    {X : C} (hX : IsZero X) (k : ℤ) : Subsingleton (M.modPHomotopy X k) := by
  have : IsZero (M.obj ⊗ X) := by
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, (IsZero.iff_id_eq_zero X).1 hX,
      MonoidalPreadditive.whiskerLeft_zero]
  exact ⟨fun a b => this.eq_of_tgt a b⟩

/-- Multiplication by the degree-`0` map `Σ⁰ S/p ≅ S/p` is the identity of `π_k(X; ℤ/p)`. -/
theorem v1Mul_shiftFunctorZero (M : MooreSpectrum C p 1) (X : C) [(tensorRight X).CommShift ℤ]
    (k : ℤ) (a : M.modPHomotopy X k) :
    M.v1Mul X ((shiftFunctorZero C ℤ).hom.app M.obj) k k (add_zero k) a = a := by
  simp only [v1Mul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, shiftFunctorAdd'_add_zero_hom_app,
    Functor.commShiftIso_zero, Functor.CommShift.isoZero_inv_app]
  change _ ≫ _ ≫ ((shiftFunctorZero C ℤ).hom.app (M.obj ⊗ X) ≫
    (shiftFunctorZero C ℤ).inv.app M.obj ▷ X) ≫ (shiftFunctorZero C ℤ).hom.app M.obj ▷ X = a
  rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id_app,
    MonoidalCategory.id_whiskerRight]
  erw [Category.comp_id]
  rw [NatTrans.naturality, Iso.inv_hom_id_app_assoc, Functor.id_map]

/-- Multiplication by the zero self-map is the zero operator. -/
theorem v1Mul_zero [MonoidalPreadditive C] (M : MooreSpectrum C p 1) (X : C)
    [(tensorRight X).CommShift ℤ] {q : ℤ} (k l : ℤ) (h : k + q = l) :
    M.v1Mul X (0 : M.obj⟦q⟧ ⟶ M.obj) k l h = 0 := by
  ext a
  simp [v1Mul]

/-- Non-instance: if `E_n(S/p)` is nonzero for some `n`, the zero map is not an Adams map. -/
theorem adamsSelfMap_v_ne_zero [MonoidalPreadditive C] {E : C} (A : AdamsSelfMap C p E) (n : ℤ)
    [Nontrivial ((𝟙_ C)⟦n⟧ ⟶ E ⊗ A.moore.obj)] : A.v ≠ 0 := by
  intro hv
  obtain ⟨b, hb⟩ := exists_ne (0 : (𝟙_ C)⟦n⟧ ⟶ E ⊗ A.moore.obj)
  obtain ⟨a, ha⟩ := (A.homology_bijective n).2 b
  simp only [hv, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at ha
  exact hb ha.symm

/-- Degenerate case: for `E = 0` the homology condition is empty, so every self-map of the
right degree is an Adams map. -/
theorem adamsSelfMap_of_isZero [MonoidalPreadditive C] {E : C} (hE : IsZero E)
    (M : MooreSpectrum C p 1) (v : M.obj⟦(adamsPeriod p : ℤ)⟧ ⟶ M.obj) :
    ∃ A : AdamsSelfMap C p E, A.moore = M := by
  have hz (Y : C) : IsZero (E ⊗ Y) := by
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, (IsZero.iff_id_eq_zero E).1 hE,
      MonoidalPreadditive.zero_whiskerRight]
  exact ⟨⟨M, v, fun n => ⟨fun a b _ => (hz _).eq_of_tgt a b,
    fun b => ⟨0, (hz _).eq_of_tgt _ _⟩⟩⟩, rfl⟩

/-- Degenerate case: a zero spectrum is `v₁`-periodic. -/
theorem isV1Periodic_of_isZero [MonoidalPreadditive C] {E : C} (A : AdamsSelfMap C p E) {X : C}
    [(tensorRight X).CommShift ℤ] (hX : IsZero X) : A.IsV1Periodic X := by
  intro k
  have := modPHomotopy_subsingleton_of_isZero A.moore hX k
  have := modPHomotopy_subsingleton_of_isZero A.moore hX (k + adamsPeriod p)
  exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Under `v₁`-periodicity every class in degree `k + q` is `v₁` times a class in degree `k`. -/
theorem IsV1Periodic.exists_v1Mul_eq {E : C} {A : AdamsSelfMap C p E} {X : C}
    [(tensorRight X).CommShift ℤ] (hA : A.IsV1Periodic X) (k : ℤ)
    (b : A.moore.modPHomotopy X (k + adamsPeriod p)) :
    ∃ a : A.moore.modPHomotopy X k, A.moore.v1Mul X A.v k _ rfl a = b :=
  (hA k).2 b

/-- Non-instance: if `v₁ = 0` and some `π_k(X; ℤ/p)`, `k ∈ ℤ`, is nonzero, `X` is not
`v₁`-periodic. -/
theorem not_isV1Periodic_of_v_eq_zero [MonoidalPreadditive C] {E : C} (A : AdamsSelfMap C p E)
    {X : C} [(tensorRight X).CommShift ℤ] (hv : A.v = 0) (k : ℤ)
    [Nontrivial (A.moore.modPHomotopy X k)] : ¬A.IsV1Periodic X := by
  intro hA
  obtain ⟨a, ha⟩ := exists_ne (0 : A.moore.modPHomotopy X k)
  apply ha
  apply (hA k).1
  rw [hv, v1Mul_zero, map_zero]
  rfl

end CategoryTheory.Pretriangulated.Sanity
