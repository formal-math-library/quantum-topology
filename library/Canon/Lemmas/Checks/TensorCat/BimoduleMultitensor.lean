/-
The bimodules over a product of copies of the field form a multitensor category.
-/
import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.Bimod.TensorPi
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Matrices of vector spaces as a multitensor category

Etingof, Gelaki, Nikshych and Ostrik (*Tensor categories*, Example 4.1.3 on page 82) take a
semisimple algebra `A`: its bimodules, with the tensor product over `A`, form a multifusion
category.  If `A` has `n` blocks these are the `n` by `n` matrices of vector spaces, and one
multiplies them like matrices of numbers.  They form a tensor category only for `n = 1`, and for
`n ≥ 2` they have no braiding, so they are no product of copies of the category of vector spaces.

Here `A` is the algebra of functions on `n` points.

## Main results

* `Checks.BimoduleMultitensor.isMultifusion_bimodCatB`: the bimodules over a special Frobenius
  algebra of a fusion category form a multifusion category.
* `Checks.BimoduleMultitensor.isMultifusion_functions`,
  `Checks.BimoduleMultitensor.isTensor_functions_iff`: the matrices of vector spaces.
* `Checks.BimoduleMultitensor.nonempty_tensor_matrixUnit_iso`,
  `Checks.BimoduleMultitensor.isZero_tensor_matrixUnit`: the product of two matrix units.
* `Checks.BimoduleMultitensor.isEmpty_braidedCategory`: there is no braiding.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped MonObj ComonObj TensorProduct

noncomputable section

namespace Checks.BimoduleMultitensor

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A Frobenius algebra whose coproduct splits its product is a special Frobenius algebra. -/
theorem isSpecialFrobenius_of_comul_mul {A : C} [FrobeniusObj A] (h : Δ[A] ≫ μ[A] = 𝟙 A) :
    IsSpecialFrobenius A := by
  refine ⟨ε[A], η[A] ≫ Δ[A], ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, ComonObj.comul_counit]
  · rw [Category.assoc, ComonObj.counit_comul]
  · rw [comp_whiskerRight, Category.assoc, ← FrobeniusObj.mul_comul, MonObj.one_mul_assoc,
      Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← FrobeniusObj.mul_comul', MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, h, Category.comp_id]

omit [MonoidalCategory C] in
/-- If `r ≫ p = l ≫ p` and one morphism `s` is a section of `r` and vanishes on `l`, then `p` is
zero. -/
theorem eq_zero_of_comp_eq [HasZeroMorphisms C] {X Y Z : C} (s : X ⟶ Y) (r l : Y ⟶ X) (p : X ⟶ Z)
    (h : r ≫ p = l ≫ p) (hr : s ≫ r = 𝟙 X) (hl : s ≫ l = 0) : p = 0 := by
  rw [← Category.id_comp p, ← hr, Category.assoc, h, ← Category.assoc, hl, zero_comp]

omit [MonoidalCategory C] in
/-- There is one morphism at most out of the target of an epimorphism that vanishes. -/
theorem eq_of_epi_eq_zero [HasZeroMorphisms C] {X Y Z : C} (p : X ⟶ Y) [Epi p] (hp : p = 0)
    (f g : Y ⟶ Z) : f = g := by
  rw [← cancel_epi p, hp, zero_comp, zero_comp]

/-- An isomorphism from the tensor product of the underlying objects of two bimodules which respects
the three actions identifies their tensor product over the middle algebra. -/
def tensorBimodIso [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {R S T : Mon C} {M : Bimod R S}
    {N : Bimod S T} {Q : Bimod R T} (m : M.X ⊗ N.X ≅ Q.X)
    (h : M.actRight ▷ N.X ≫ m.hom = (α_ _ _ _).hom ≫ M.X ◁ N.actLeft ≫ m.hom)
    (hl : R.X ◁ m.hom ≫ Q.actLeft = (α_ _ _ _).inv ≫ M.actLeft ▷ N.X ≫ m.hom)
    (hr : m.hom ▷ T.X ≫ Q.actRight = (α_ _ _ _).hom ≫ M.X ◁ N.actRight ≫ m.hom) :
    M.tensorBimod N ≅ Q :=
  Bimod.isoOfIso
    { hom := Bimod.tensorDesc M N m.hom h
      inv := m.inv ≫ Bimod.tensorπ M N
      hom_inv_id := by
        rw [← cancel_epi (Bimod.tensorπ M N), Bimod.tensorπ_tensorDesc_assoc,
          Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by rw [Category.assoc, Bimod.tensorπ_tensorDesc, Iso.inv_hom_id] }
    (by
      dsimp only
      rw [← cancel_epi (R.X ◁ Bimod.tensorπ M N), Bimod.whiskerLeft_tensorπ_actLeft_assoc,
        Bimod.tensorπ_tensorDesc, ← whiskerLeft_comp_assoc, Bimod.tensorπ_tensorDesc, hl])
    (by
      dsimp only
      rw [← cancel_epi (Bimod.tensorπ M N ▷ T.X), Bimod.tensorπ_whiskerRight_actRight_assoc,
        Bimod.tensorπ_tensorDesc, ← comp_whiskerRight_assoc, Bimod.tensorπ_tensorDesc, hr])

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The bimodules over a special Frobenius algebra of a fusion category form a multifusion
category. -/
theorem isMultifusion_bimodCatB (A : Mon C) (hA : IsSpecialFrobenius A.X) :
    IsMultifusion k (BimodCatB A) := by
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let := IsLocallyFinite.toAbelian k C
    infer_instance
  have : HasFiniteBiproducts (BimodCatB A) := Bimod.hasFiniteBiproducts (A := A) (B := A)
  have : IsIdempotentComplete (BimodCatB A) := Bimod.isIdempotentComplete (A := A) (B := A)
  have hfin : ∀ M N : BimodCatB A, Module.Finite k (M ⟶ N) := fun M N =>
    haveI : Module.Finite k (M.X ⟶ N.X) := IsLocallyFinite.finite_hom _ _
    Bimod.finite_hom k (A := A) (B := A) M N
  obtain ⟨n, G, hG⟩ := Bimod.exists_generators k A A
  exact SemisimpleAbelian.isMultifusion_of_regular k
    (fun f => Bimod.exists_comp_comp_eq hA.isSeparableAlgebra hA.isSeparableAlgebra
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f)
    hfin G hG (BimodCatB.nonempty_rigidCategory k A hA) (BimodCatB.monoidalPreadditiveB A)
    (BimodCatB.monoidalLinear k A)

end General

section Diagonal

variable (k : Type) [Field k] (n : ℕ)

/-- The functions on `n` points, a semisimple algebra of vector spaces. -/
def functions : Mon (FGModuleCat.{0} k) :=
  letI := FGModuleCat.weightedFrobenius k fun _ : Fin n => 1
  Mon.mk (FGModuleCat.of k (Fin n → k))

/-- The line on which functions act from the left by their value at `i` and from the right by their
value at `j`. -/
def line (i j : Fin n) : Bimod (functions k n) (functions k n) where
  X := FGModuleCat.of k k
  actLeft := ObjectProperty.homMk (ModuleCat.ofHom
    (TensorProduct.lift ((LinearMap.mul k k).comp (LinearMap.proj i : (Fin n → k) →ₗ[k] k))))
  actRight := ObjectProperty.homMk (ModuleCat.ofHom
    (TensorProduct.lift ((LinearMap.mul k k).compl₂ (LinearMap.proj j : (Fin n → k) →ₗ[k] k))))
  one_actLeft := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  left_assoc := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold
    fun a b x => mul_assoc (a i) (b i) x))
  actRight_one := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun x c =>
    mul_comm x c))
  right_assoc := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold'
    fun x a b => (mul_assoc x (a j) (b j)).symm))
  middle_assoc := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold
    fun a x b => mul_assoc (a i) x (b j)))

/-- Tensoring vector spaces from the left preserves colimits. -/
theorem preservesColimits_tensorLeft (X : FGModuleCat.{0} k) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  have : IsFusion k (FGModuleCat.{0} k) := fgModuleCat_isFusion
  IsMultitensor.preservesColimits_tensorLeft k X

/-- Tensoring vector spaces from the right preserves colimits. -/
theorem preservesColimits_tensorRight (X : FGModuleCat.{0} k) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  have : IsFusion k (FGModuleCat.{0} k) := fgModuleCat_isFusion
  IsMultitensor.preservesColimits_tensorRight k X

attribute [local instance] preservesColimits_tensorLeft preservesColimits_tensorRight

/-- The functions form a special Frobenius algebra, with the sum of the values as form. -/
theorem isSpecialFrobenius_functions : IsSpecialFrobenius (functions k n).X := by
  let _ := FGModuleCat.weightedFrobenius k fun _ : Fin n => 1
  refine isSpecialFrobenius_of_comul_mul (A := FGModuleCat.of k (Fin n → k))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.pi_ext' fun i =>
      LinearMap.ext_ring ?_)))
  change LinearMap.mul' k (Fin n → k) ((Frobenius.weightedCoalgebra k fun _ => 1).comul
    (Pi.single i 1)) = Pi.single i 1
  rw [Frobenius.weightedCoalgebra_comul_single]
  simp [← Pi.single_mul]

/-- **Matrices of vector spaces.**  The bimodules over the functions on `n` points form a
multifusion category. -/
theorem isMultifusion_functions : IsMultifusion k (BimodCatB (functions k n)) :=
  have : IsFusion k (FGModuleCat.{0} k) := fgModuleCat_isFusion
  isMultifusion_bimodCatB k _ (isSpecialFrobenius_functions k n)

variable {k n}

/-- The products of matrix units with different inner indices vanish. -/
theorem tensorπ_line_eq_zero {i j j' l : Fin n} (h : j ≠ j') :
    Bimod.tensorπ (line k n i j) (line k n j' l) = 0 := by
  let s : (FGModuleCat.of k k ⊗ FGModuleCat.of k k : FGModuleCat k) ⟶
      (FGModuleCat.of k k ⊗ FGModuleCat.of k (Fin n → k)) ⊗ FGModuleCat.of k k :=
    ObjectProperty.homMk (ModuleCat.ofHom
      (LinearMap.rTensor k ((TensorProduct.mk k k (Fin n → k)).flip (Pi.single j 1))))
  refine eq_zero_of_comp_eq s _ _ _ (coequalizer.condition _ _) ?_ ?_
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_))
    change (x * (Pi.single j (1 : k) : Fin n → k) j) ⊗ₜ[k] y = x ⊗ₜ[k] y
    rw [Pi.single_eq_same, mul_one]
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_))
    change x ⊗ₜ[k] ((Pi.single j (1 : k) : Fin n → k) j' * y) = 0
    rw [Pi.single_eq_of_ne h.symm, zero_mul, TensorProduct.tmul_zero]

/-- The multiplication of two lines. -/
def mulLines (k : Type) [Field k] :
    (FGModuleCat.of k k ⊗ FGModuleCat.of k k : FGModuleCat k) ≅ FGModuleCat.of k k where
  hom := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mul' k k))
  inv := ObjectProperty.homMk (ModuleCat.ofHom ((TensorProduct.mk k k k).flip 1))
  hom_inv_id := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun x y => by
    change (x * y) ⊗ₜ[k] (1 : k) = x ⊗ₜ[k] y
    rw [mul_comm, ← smul_eq_mul, ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul,
      smul_eq_mul, mul_one]))
  inv_hom_id := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => mul_one x))

/-- **Matrix units multiply.** -/
def tensorLine (i j l : Fin n) :
    (line k n i j).tensorBimod (line k n j l) ≅ line k n i l :=
  tensorBimodIso (mulLines k)
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold
      fun (x : k) (a : Fin n → k) (y : k) => mul_assoc x (a j) y)))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold'
      fun (a : Fin n → k) (x : k) (y : k) => (mul_assoc (a i) x y).symm)))
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold
      fun (x : k) (y : k) (a : Fin n → k) => mul_assoc x y (a l))))

/-- The matrix unit with its entry, a line, in the row `i` and the column `j`. -/
def matrixUnit (i j : Fin n) : BimodCatB (functions k n) := line k n i j

/-- The product of two matrix units with one inner index is a matrix unit. -/
theorem nonempty_tensor_matrixUnit_iso (i j l : Fin n) :
    Nonempty ((matrixUnit i j ⊗ matrixUnit j l : BimodCatB (functions k n)) ≅ matrixUnit i l) :=
  ⟨tensorLine i j l⟩

/-- The product of two matrix units with different inner indices vanishes. -/
theorem isZero_tensor_matrixUnit {i j j' l : Fin n} (h : j ≠ j') :
    IsZero (matrixUnit i j ⊗ matrixUnit j' l : BimodCatB (functions k n)) := by
  exact (IsZero.iff_id_eq_zero _).2 (Bimod.hom_ext _ _ (eq_of_epi_eq_zero
    (Bimod.tensorπ (line k n i j) (line k n j' l)) (tensorπ_line_eq_zero h) _ _))

/-- A matrix unit does not vanish. -/
theorem not_isZero_matrixUnit (i j : Fin n) :
    ¬ IsZero (matrixUnit i j : BimodCatB (functions k n)) := fun h =>
  one_ne_zero (α := k) (congrArg (fun f : Bimod.Hom (line k n i j) (line k n i j) =>
    f.hom.hom.hom (1 : k)) ((IsZero.iff_id_eq_zero _).1 h))

variable (k) in
/-- Matrices of vector spaces have no braiding, as soon as they have two rows. -/
theorem isEmpty_braidedCategory {i j : Fin n} (h : i ≠ j) :
    IsEmpty (BraidedCategory (BimodCatB (functions k n))) :=
  ⟨fun _ => not_isZero_matrixUnit (k := k) i j
    (((isZero_tensor_matrixUnit h.symm).of_iso (β_ (matrixUnit i j) (matrixUnit j j))).of_iso
      (nonempty_tensor_matrixUnit_iso i j j).some.symm)⟩

variable (k n) in
/-- The endomorphisms of the unit object are the functions. -/
def endUnitEquiv : End (𝟙_ (BimodCatB (functions k n))) ≃ (Fin n → k) where
  toFun f := (show Bimod.Hom (Bimod.regular (functions k n)) (Bimod.regular (functions k n)) from
    f).hom.hom.hom (1 : Fin n → k)
  invFun g := show Bimod.Hom (Bimod.regular (functions k n)) (Bimod.regular (functions k n)) from
    { hom := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulLeft k g))
      left_act_hom := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
        fun (a b : Fin n → k) => mul_left_comm g a b))
      right_act_hom := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
        fun (a b : Fin n → k) => (mul_assoc g a b).symm)) }
  left_inv f := Bimod.hom_ext _ _ (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
    fun (a : Fin n → k) => by
      let f' : Bimod.Hom (Bimod.regular (functions k n)) (Bimod.regular (functions k n)) := f
      let φ : (Fin n → k) →ₗ[k] Fin n → k := f'.hom.hom.hom
      have h : φ (1 * a) = φ 1 * a :=
        congrArg (fun t => t.hom.hom ((1 : Fin n → k) ⊗ₜ[k] a)) f'.right_act_hom
      exact h.symm.trans (congrArg φ (one_mul a)))))
  right_inv g := mul_one g

variable (k n) in
/-- **The matrices of vector spaces form a tensor category only if there is one row.** -/
theorem isTensor_functions_iff : IsTensor k (BimodCatB (functions k n)) ↔ n = 1 := by
  have key : endUnitEquiv k n ∘ algebraMap k (End (𝟙_ (BimodCatB (functions k n)))) =
      Function.const (Fin n) := funext fun c => funext fun _ => mul_one c
  have hiff : Function.Bijective (algebraMap k (End (𝟙_ (BimodCatB (functions k n))))) ↔
      Function.Bijective (Function.const (Fin n) : k → Fin n → k) := by
    rw [← key, (endUnitEquiv k n).bijective.of_comp_iff']
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := hiff.1 h.unit_end
    rcases n with - | - | n
    · exact absurd (h1 (funext fun i => i.elim0)) (zero_ne_one (α := k))
    · rfl
    · obtain ⟨c, hc⟩ := h2 (Pi.single 0 1)
      have h0 : c = 1 := congrFun hc 0
      have h3 : c = 0 := congrFun hc 1
      exact absurd (h3.symm.trans h0) zero_ne_one
  · rintro rfl
    exact { toIsMultitensor := (isMultifusion_functions k 1).toIsMultitensor
            unit_end := hiff.2 ⟨fun a b hab => congrFun hab 0, fun f => ⟨f 0, funext fun i => by
              rw [Subsingleton.elim i 0]; rfl⟩⟩ }

end Diagonal

end Checks.BimoduleMultitensor
