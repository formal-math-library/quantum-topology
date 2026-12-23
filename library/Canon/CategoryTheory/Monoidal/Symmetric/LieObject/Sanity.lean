import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.FinCases
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Canon.LieSuper.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Limits

namespace LieObjectSanity

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [SymmetricCategory C]

open scoped MonObj in
/-- The commutator bracket of an algebra is skew: `[,] ∘ (id + c) = 0`. -/
theorem commutator_skew (A : C) [MonObj A] :
    (𝟙 (A ⊗ A) + (β_ A A).hom) ≫ MonObj.commutator A = 0 := by
  simp only [MonObj.commutator, Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp,
    SymmetricCategory.symmetry_assoc]
  abel

open scoped MonObj in
/-- The unit of an algebra is central for the commutator: `[1, a] = 0`. -/
theorem commutator_unit (A : C) [MonObj A] : η[A] ▷ A ≫ MonObj.commutator A = 0 := by
  rw [MonObj.commutator, Preadditive.comp_sub, MonObj.one_mul,
    BraidedCategory.braiding_naturality_left_assoc,
    MonObj.mul_one, braiding_rightUnitor, sub_self]

/-- The bracket of `gl(V)` is skew: `[,] ∘ (id + c) = 0`. -/
theorem glBracket_skew (V : C) [HasRightDual V] :
    (𝟙 _ + (β_ (V ⊗ Vᘁ) (V ⊗ Vᘁ)).hom) ≫ glBracket V = 0 := by
  simp only [glBracket, Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp,
    SymmetricCategory.symmetry_assoc]
  abel

/-- Antisymmetric tensors `(1 - c)(V ⊗ V)`, transported by `1 ⊗ B`, lie in `o(V)`. -/
theorem antisymmetric_factors_orthogonalLieAlgebra [HasKernels C] (V : C) [HasRightDual V]
    (B : V ≅ Vᘁ) (hB : (β_ V V).hom ≫ B.hom ▷ V ≫ ε_ V Vᘁ = B.hom ▷ V ≫ ε_ V Vᘁ) :
    (orthogonalLieAlgebra V B hB).Factors ((𝟙 (V ⊗ V) - (β_ V V).hom) ≫ V ◁ B.hom) :=
  kernelSubobject_factors _ _ (by
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Preadditive.sub_comp,
      Preadditive.comp_add, Category.id_comp, Category.comp_id, SymmetricCategory.symmetry]
    simp)

/-- Symmetric tensors `(1 + c)(V ⊗ V)`, transported by `1 ⊗ B`, lie in `sp(V)`. -/
theorem symmetric_factors_symplecticLieAlgebra [HasKernels C] (V : C) [HasRightDual V]
    (B : V ≅ Vᘁ) (hB : (β_ V V).hom ≫ B.hom ▷ V ≫ ε_ V Vᘁ = -(B.hom ▷ V ≫ ε_ V Vᘁ)) :
    (symplecticLieAlgebra V B hB).Factors ((𝟙 (V ⊗ V) + (β_ V V).hom) ≫ V ◁ B.hom) :=
  kernelSubobject_factors _ _ (by
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Preadditive.add_comp,
      Preadditive.comp_sub, Category.id_comp, Category.comp_id, SymmetricCategory.symmetry]
    simp
    abel1)

/-- `sp(𝟙) = gl(𝟙)`: on `𝟙 ⊗ 𝟙` the braiding is the identity, so every tensor is symmetric. -/
theorem symplecticLieAlgebra_unit [HasKernels C] (B : 𝟙_ C ≅ (𝟙_ C)ᘁ)
    (hB : (β_ (𝟙_ C) (𝟙_ C)).hom ≫ B.hom ▷ 𝟙_ C ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ =
      -(B.hom ▷ 𝟙_ C ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ)) :
    symplecticLieAlgebra (𝟙_ C) B hB = ⊤ := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  simp only [symplecticLieAlgebra, hβ, sub_self, Limits.comp_zero, kernelSubobject_zero]

/-- `o(𝟙) = 0` over `ℚ` (`o(1) = 0`): on `𝟙 ⊗ 𝟙` the braiding is the identity, so no nonzero
tensor is antisymmetric once `2` is invertible. -/
theorem orthogonalLieAlgebra_unit [HasKernels C] [HasZeroObject C] [Linear ℚ C]
    (B : 𝟙_ C ≅ (𝟙_ C)ᘁ)
    (hB : (β_ (𝟙_ C) (𝟙_ C)).hom ≫ B.hom ▷ 𝟙_ C ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ =
      B.hom ▷ 𝟙_ C ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ) :
    orthogonalLieAlgebra (𝟙_ C) B hB = ⊥ := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have : IsIso (𝟙 (𝟙_ C ⊗ 𝟙_ C) + 𝟙 _) :=
    ⟨⟨(1 / 2 : ℚ) • 𝟙 _, by
      rw [Preadditive.add_comp, Linear.comp_smul, Category.id_comp, ← add_smul]; norm_num,
      by rw [Preadditive.comp_add, Linear.smul_comp, Category.id_comp, ← add_smul]; norm_num⟩⟩
  have : Mono (𝟙_ C ◁ B.inv ≫ (𝟙 (𝟙_ C ⊗ 𝟙_ C) + (β_ (𝟙_ C) (𝟙_ C)).hom)) := by
    rw [hβ]; infer_instance
  exact Subobject.mk_eq_bot_iff_zero.2 ((cancel_mono (𝟙_ C ◁ B.inv ≫
    (𝟙 (𝟙_ C ⊗ 𝟙_ C) + (β_ (𝟙_ C) (𝟙_ C)).hom))).1 (by rw [kernel.condition, zero_comp]))

variable [HasFiniteCoproducts C] [HasCokernels C]

/-- `∧⁰V ≅ 𝟙`. -/
theorem exteriorPower_zero (V : C) : Nonempty (exteriorPower V 0 ≅ 𝟙_ C) :=
  ⟨(cokernelIsoOfEq (Sigma.hom_ext _ 0 fun i => Fin.elim0 i)).trans cokernelZeroIsoTarget⟩

/-- `∧¹V ≅ V`. -/
theorem exteriorPower_one (V : C) : Nonempty (exteriorPower V 1 ≅ V) :=
  ⟨((cokernelIsoOfEq (Sigma.hom_ext _ 0 fun i => Fin.elim0 i)).trans cokernelZeroIsoTarget).trans
    (ρ_ V)⟩

/-- Universal property of `∧ⁿV`: there is an antisymmetric map from `V^{⊗n}` onto it (composing
with an adjacent transposition negates it) through which every antisymmetric map from `V^{⊗n}`
factors uniquely. -/
theorem exists_exteriorPower_universal (V : C) (n : ℕ) :
    ∃ p : tensorPow V n ⟶ exteriorPower V n,
      (∀ i : Fin (n - 1), tensorPowSwap V n i ≫ p = -p) ∧
      ∀ (W : C) (f : tensorPow V n ⟶ W), (∀ i : Fin (n - 1), tensorPowSwap V n i ≫ f = -f) →
        ∃! g : exteriorPower V n ⟶ W, p ≫ g = f := by
  refine ⟨cokernel.π _, fun i => ?_, fun W f hf => ?_⟩
  · have h := Sigma.ι (fun _ : Fin (n - 1) => tensorPow V n) i ≫=
      cokernel.condition (Sigma.desc fun i : Fin (n - 1) => 𝟙 (tensorPow V n) + tensorPowSwap V n i)
    rw [Sigma.ι_desc_assoc, comp_zero, Preadditive.add_comp, Category.id_comp] at h
    exact eq_neg_of_add_eq_zero_right h
  · have h0 : (Sigma.desc fun i : Fin (n - 1) => 𝟙 (tensorPow V n) + tensorPowSwap V n i) ≫ f =
        0 := Sigma.hom_ext _ _ fun i => by
      rw [Sigma.ι_desc_assoc, comp_zero, Preadditive.add_comp, Category.id_comp, hf i,
        add_neg_cancel]
    exact ⟨cokernel.desc _ f h0, cokernel.π_desc _ f h0, fun g hg =>
      (cancel_epi (cokernel.π _)).1 (hg.trans (cokernel.π_desc _ f h0).symm)⟩

end General

section ModuleCat

variable {R : Type} [CommRing R]

/-- A Lie algebra over `R` is a Lie algebra object in `R`-modules, with bracket `x ⊗ y ↦ ⁅x, y⁆`. -/
theorem lieObj_of_lieAlgebra (L : Type) [LieRing L] [LieAlgebra R L] :
    ∃ h : LieObj (ModuleCat.of R L), ∀ x y : L, h.bracket.hom (x ⊗ₜ[R] y) = ⁅x, y⁆ := by
  refine ⟨{ bracket := ModuleCat.ofHom (TensorProduct.lift
      (LinearMap.mk₂ R (fun x y : L => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul))
            skew := ?_
            jacobi := ?_ }, fun x y => rfl⟩
  · rw [Preadditive.add_comp, Category.id_comp]
    refine ModuleCat.MonoidalCategory.tensor_ext fun (x y : L) => ?_
    change ⁅x, y⁆ + ⁅y, x⁆ = 0
    rw [← lie_skew x y, neg_add_cancel]
  · rw [Preadditive.add_comp, Preadditive.add_comp, Category.id_comp]
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (x y z : L) => ?_
    change ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
    calc _ = -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by abel
      _ = 0 := by rw [lie_jacobi, neg_zero]

/-- Multiplication on `ℚ` is not a Lie bracket in `ℚ`-modules (`1·1 + 1·1 ≠ 0`). -/
theorem not_lieObj_mul : ¬ ∃ h : LieObj (ModuleCat.of ℚ ℚ), ∀ x y : ℚ,
    h.bracket.hom (x ⊗ₜ[ℚ] y) = x * y := by
  rintro ⟨h, hb⟩
  have hs := h.skew
  rw [Preadditive.add_comp, Category.id_comp] at hs
  have := congrArg (fun f : _ ⟶ ModuleCat.of ℚ ℚ => f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) hs
  change h.bracket.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) + h.bracket.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 0 at this
  rw [hb] at this
  norm_num at this

/-- The transposition `s₀` on `V^{⊗2} = V ⊗ (V ⊗ 𝟙)` swaps the first two factors. -/
theorem tensorPowSwap_apply (V : ModuleCat.{0} R) (x y : V)
    (t : (𝟙_ (ModuleCat.{0} R) : ModuleCat.{0} R)) :
    (tensorPowSwap V 2 0 : V ⊗ (V ⊗ 𝟙_ (ModuleCat.{0} R)) ⟶ V ⊗ (V ⊗ 𝟙_ (ModuleCat.{0} R))).hom
      (x ⊗ₜ[R] (y ⊗ₜ[R] t)) = y ⊗ₜ[R] (x ⊗ₜ[R] t) :=
  rfl

/-- `ℚ ⊗ ℚ` is commutative on pure tensors. -/
lemma rat_tmul_comm (x y : ℚ) : x ⊗ₜ[ℚ] y = y ⊗ₜ[ℚ] x :=
  (TensorProduct.lid ℚ ℚ).injective (by simp [mul_comm])

/-- For the line `V = ℚ`, `∧²V = 0` (while `S²V = ℚ`). -/
theorem exteriorPower_rat_two : IsZero (exteriorPower (ModuleCat.of ℚ ℚ) 2) := by
  set V := ModuleCat.of ℚ ℚ
  have hβ : (β_ V V).hom = 𝟙 _ := ModuleCat.MonoidalCategory.tensor_ext fun x y => by
    simp [ModuleCat.MonoidalCategory.braiding_hom_apply, rat_tmul_comm y x]
  have hs : tensorPowSwap V 2 0 = 𝟙 _ := by
    change (α_ V V (tensorPow V 0)).inv ≫ (β_ V V).hom ▷ tensorPow V 0 ≫ (α_ V V _).hom = 𝟙 _
    rw [hβ]
    simp
  have key : ∀ {X : ModuleCat ℚ} (f : X ⟶ tensorPow V 2) [HasCokernel f], Epi f →
      IsZero (cokernel f) := fun f _ _ => isZero_cokernel_of_epi f
  apply key
  refine @epi_of_epi _ _ _ _ _ (Sigma.ι _ (0 : Fin (2 - 1))) _ ?_
  rw [Sigma.ι_desc]
  change Epi (𝟙 _ + tensorPowSwap V 2 0)
  rw [hs, ModuleCat.epi_iff_surjective]
  intro w
  refine ⟨(1 / 2 : ℚ) • w, ?_⟩
  simp only [ModuleCat.hom_add, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.id_apply]
  rw [← add_smul]
  norm_num

/-- In `∧ℚ`, the degree-2 summand is zero. -/
theorem exteriorAlgebra_rat_deg_two :
    (Sigma.ι _ 2 : _ ⟶ exteriorAlgebra (ModuleCat.of ℚ ℚ)) = 0 :=
  exteriorPower_rat_two.eq_of_src _ _

/-- In `∧ℚ`, the degree-1 summand `∧¹ℚ ≅ ℚ` is nonzero. -/
theorem exteriorAlgebra_rat_deg_one :
    (Sigma.ι _ 1 : _ ⟶ exteriorAlgebra (ModuleCat.of ℚ ℚ)) ≠ 0 := by
  intro h
  obtain ⟨e⟩ := exteriorPower_one (ModuleCat.of ℚ ℚ)
  have hm : Mono (Sigma.ι (fun n => exteriorPower (ModuleCat.of ℚ ℚ) n) 1) := inferInstance
  rw [h] at hm
  have hz : IsZero ((fun n => exteriorPower (ModuleCat.of ℚ ℚ) n) 1) :=
    @IsZero.of_mono_zero _ _ _ _ _ hm
  have hq := hz.of_iso e.symm
  rw [ModuleCat.isZero_of_iff_subsingleton] at hq
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

end ModuleCat

section Plane

open scoped TensorProduct

/-- The standard basis `eᵢ ⊗ (eⱼ ⊗ 1)` of the second tensor power of the plane `ℚ²`. -/
def planeBasis₂ :
    Module.Basis (Fin 2 × (Fin 2 × Unit)) ℚ ((ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ℚ)) :=
  (Module.Basis.finTwoProd ℚ).tensorProduct
    ((Module.Basis.finTwoProd ℚ).tensorProduct (Module.Basis.singleton Unit ℚ))

/-- The standard basis `eᵢ ⊗ (eⱼ ⊗ (eₖ ⊗ 1))` of the third tensor power of the plane. -/
def planeBasis₃ : Module.Basis (Fin 2 × (Fin 2 × (Fin 2 × Unit))) ℚ
    ((ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ℚ))) :=
  (Module.Basis.finTwoProd ℚ).tensorProduct planeBasis₂

/-- The transposition `s₀` of the second tensor power of the plane, as a linear map of the
underlying tensor product. -/
def planeSwap : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ℚ) →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ℚ) :=
  (tensorPowSwap (ModuleCat.of ℚ (ℚ × ℚ)) 2 0).hom

lemma planeSwap_basis (i j : Fin 2) :
    planeSwap (planeBasis₂ (i, j, ())) = planeBasis₂ (j, i, ()) := by
  simp only [planeBasis₂, Module.Basis.tensorProduct_apply]
  rfl

lemma swap_zero_planeBasis₃ (i j l : Fin 2) :
    (tensorPowSwap (ModuleCat.of ℚ (ℚ × ℚ)) 3 0).hom (planeBasis₃ (i, j, l, ())) =
      planeBasis₃ (j, i, l, ()) := by
  simp only [planeBasis₃, planeBasis₂, Module.Basis.tensorProduct_apply]
  rfl

lemma swap_one_planeBasis₃ (i j l : Fin 2) :
    (tensorPowSwap (ModuleCat.of ℚ (ℚ × ℚ)) 3 1).hom (planeBasis₃ (i, j, l, ())) =
      planeBasis₃ (i, l, j, ()) := by
  simp only [planeBasis₃, planeBasis₂, Module.Basis.tensorProduct_apply]
  rfl

/-- The projection onto `∧ⁿV` kills `w + sᵢ w`. -/
lemma π_add_swap (V : ModuleCat.{0} ℚ) (n : ℕ) (i : Fin (n - 1))
    (w : (tensorPow V n : ModuleCat.{0} ℚ)) :
    (cokernel.π (Sigma.desc fun i : Fin (n - 1) => 𝟙 (tensorPow V n) + tensorPowSwap V n i)).hom
      (w + (tensorPowSwap V n i).hom w) = 0 := by
  have h := Sigma.ι (fun _ : Fin (n - 1) => tensorPow V n) i ≫=
    cokernel.condition (Sigma.desc fun i : Fin (n - 1) => 𝟙 (tensorPow V n) + tensorPowSwap V n i)
  rw [Sigma.ι_desc_assoc, comp_zero] at h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) w

/-- The cube of the plane vanishes: `∧³(ℚ²) = 0`. With the first transposition alone the
quotient would be `∧²(ℚ²) ⊗ ℚ²`, a plane. -/
theorem exteriorPower_plane_three : IsZero (exteriorPower (ModuleCat.of ℚ (ℚ × ℚ)) 3) := by
  set V : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ) with hV
  set π := cokernel.π (Sigma.desc fun i : Fin (3 - 1) => 𝟙 (tensorPow V 3) +
    tensorPowSwap V 3 i) with hπ
  have h0 : ∀ i j l : Fin 2, π.hom (planeBasis₃ (i, j, l, ())) +
      π.hom (planeBasis₃ (j, i, l, ())) = 0 := fun i j l => by
    rw [← swap_zero_planeBasis₃ i j l]
    exact (map_add π.hom _ _).symm.trans
      (π_add_swap V 3 (0 : Fin (3 - 1)) (planeBasis₃ (i, j, l, ())))
  have h1 : ∀ i j l : Fin 2, π.hom (planeBasis₃ (i, j, l, ())) +
      π.hom (planeBasis₃ (i, l, j, ())) = 0 := fun i j l => by
    rw [← swap_one_planeBasis₃ i j l]
    exact (map_add π.hom _ _).symm.trans
      (π_add_swap V 3 (1 : Fin (3 - 1)) (planeBasis₃ (i, j, l, ())))
  have two : ∀ x : (exteriorPower V 3 : ModuleCat.{0} ℚ), x + x = 0 → x = 0 := fun x hx => by
    rw [← two_smul ℚ x] at hx
    exact (smul_eq_zero.1 hx).resolve_left two_ne_zero
  have hA : ∀ i l : Fin 2, π.hom (planeBasis₃ (i, i, l, ())) = 0 := fun i l => two _ (h0 i i l)
  have hB : ∀ i j : Fin 2, π.hom (planeBasis₃ (i, j, j, ())) = 0 := fun i j => two _ (h1 i j j)
  have hπ0 : π = 0 := by
    refine ModuleCat.hom_ext (planeBasis₃.ext fun ⟨i, j, l, _⟩ => ?_)
    change π.hom (planeBasis₃ (i, j, l, ())) = 0
    have hcase : i = j ∨ j = l ∨ i = l := by revert i j l; decide
    rcases hcase with rfl | rfl | rfl
    · exact hA i l
    · exact hB i j
    · have h := h0 i j i
      rw [hB j i, add_zero] at h
      exact h
  have hid : 𝟙 (cokernel (Sigma.desc fun i : Fin (3 - 1) => 𝟙 (tensorPow V 3) +
      tensorPowSwap V 3 i)) = 0 := (cancel_epi π).1 (by rw [hπ0, zero_comp, zero_comp])
  exact (IsZero.iff_id_eq_zero _).2 hid

/-- The determinant functional `x ⊗ (y ⊗ t) ↦ t (x₁ y₂ - x₂ y₁)` on the second tensor power of
the plane, in the standard coordinates. -/
def planeDet : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ℚ) →ₗ[ℚ] ℚ :=
  planeBasis₂.coord (0, 1, ()) - planeBasis₂.coord (1, 0, ())

lemma planeDet_basis (i j : Fin 2) :
    planeDet (planeBasis₂ (i, j, ())) = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1
      else 0 := by
  simp only [planeDet, LinearMap.sub_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Prod.mk.injEq, and_true]
  fin_cases i <;> fin_cases j <;> simp

lemma planeDet_swap (w : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ℚ)) :
    planeDet (planeSwap w) = -planeDet w := by
  have h : planeDet ∘ₗ planeSwap = -planeDet :=
    planeBasis₂.ext fun ⟨i, j, _⟩ => by
      rw [LinearMap.comp_apply, planeSwap_basis, LinearMap.neg_apply, planeDet_basis,
        planeDet_basis]
      fin_cases i <;> fin_cases j <;> simp
  exact LinearMap.congr_fun h w

/-- A tensor of the square of the plane is its determinant times `e₀ ⊗ e₁` up to a symmetric
tensor `u + s₀ u`. -/
lemma exists_plane_decomp (w : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ℚ)) :
    ∃ u, w = planeDet w • planeBasis₂ (0, 1, ()) + (u + planeSwap u) := by
  refine ⟨(planeBasis₂.repr w (0, 0, ()) / 2) • planeBasis₂ (0, 0, ()) +
    (planeBasis₂.repr w (1, 1, ()) / 2) • planeBasis₂ (1, 1, ()) +
    planeBasis₂.repr w (1, 0, ()) • planeBasis₂ (1, 0, ()), ?_⟩
  have hw := planeBasis₂.sum_repr w
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_unique] at hw
  simp only [map_add, map_smul, planeSwap_basis, planeDet, LinearMap.sub_apply,
    Module.Basis.coord_apply]
  conv_lhs => rw [← hw]
  module

/-- The square of the plane is a line: `∧²(ℚ²) ≅ ℚ`, by the determinant. -/
theorem exteriorPower_plane_two :
    Nonempty (exteriorPower (ModuleCat.of ℚ (ℚ × ℚ)) 2 ≅ ModuleCat.of ℚ ℚ) := by
  set V : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ) with hV
  set φ := Sigma.desc fun i : Fin (2 - 1) => 𝟙 (tensorPow V 2) + tensorPowSwap V 2 i with hφ
  let d : tensorPow V 2 ⟶ ModuleCat.of ℚ ℚ := ModuleCat.ofHom planeDet
  have hd : φ ≫ d = 0 := Sigma.hom_ext _ _ fun i => by
    rw [Sigma.ι_desc_assoc, comp_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by omega
    have key : ∀ w : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ℚ), planeDet (w + planeSwap w) = 0 :=
      fun w => by rw [map_add, planeDet_swap, add_neg_cancel]
    exact key w
  have hπd : cokernel.π φ ≫ cokernel.desc φ d hd = d := cokernel.π_desc φ d hd
  have hdepi : Epi d := (ModuleCat.epi_iff_surjective d).2 fun t =>
    ⟨t • planeBasis₂ (0, 1, ()), by
      change planeDet (t • planeBasis₂ (0, 1, ())) = t
      rw [map_smul, planeDet_basis]
      simp⟩
  have hepi : Epi (cokernel.desc φ d hd) := by
    rw [← hπd] at hdepi
    exact epi_of_epi (cokernel.π φ) _
  have hmono : Mono (cokernel.desc φ d hd) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (cokernel.π φ)).1 inferInstance z
    have hw : planeDet w = 0 :=
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hπd) w).symm.trans hz
    obtain ⟨u, hu⟩ := exists_plane_decomp w
    rw [hw, zero_smul, zero_add] at hu
    rw [hu]
    exact π_add_swap V 2 (0 : Fin (2 - 1)) u
  have hiso : IsIso (cokernel.desc φ d hd) := isIso_of_mono_of_epi _
  exact ⟨(asIso (cokernel.desc φ d hd) : cokernel φ ≅ ModuleCat.of ℚ ℚ)⟩

end Plane

section FGModuleCat

/-- The bracket of `gl(V)` on pure tensors of `V ⊗ V*`, `V` a finite-dimensional `ℚ`-space:
`[a ⊗ φ, b ⊗ ψ] = φ(b) · a ⊗ ψ - ψ(a) · b ⊗ φ`. -/
theorem glBracket_tmul (V : FGModuleCat ℚ) (a b : V) (φ ψ : Module.Dual ℚ V) :
    (glBracket V).hom.hom ((a ⊗ₜ[ℚ] φ) ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] ψ)) =
      φ b • (a ⊗ₜ[ℚ] ψ) - ψ a • (b ⊗ₜ[ℚ] φ) := by
  have key : (glBracket V).hom.hom ((a ⊗ₜ[ℚ] φ) ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] ψ)) =
      a ⊗ₜ[ℚ] (φ b • ψ) - b ⊗ₜ[ℚ] (ψ a • φ) := rfl
  rw [key, TensorProduct.tmul_smul, TensorProduct.tmul_smul]

/-- The coevaluation `η(1) = Σᵢ eᵢ ⊗ eⁱ`, the identity of `End V`, is central in `gl(V)`. -/
theorem glBracket_coevaluation (V : FGModuleCat ℚ) (b : V) (ψ : Module.Dual ℚ V) :
    (glBracket V).hom.hom ((η_ V Vᘁ).hom.hom (1 : ℚ) ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] ψ)) = 0 := by
  have hη : (η_ V Vᘁ).hom.hom (1 : ℚ) = ∑ i : Module.Basis.ofVectorSpaceIndex ℚ V,
      (Module.Basis.ofVectorSpace ℚ V) i ⊗ₜ[ℚ] (Module.Basis.ofVectorSpace ℚ V).coord i :=
    FGModuleCat.FGModuleCatCoevaluation_apply_one ℚ V
  erw [hη, TensorProduct.sum_tmul, map_sum]
  refine (Finset.sum_congr rfl fun i _ => glBracket_tmul V _ _ _ _).trans ?_
  have aux : (∑ i, ((Module.Basis.ofVectorSpace ℚ V).coord i b •
      ((Module.Basis.ofVectorSpace ℚ V) i ⊗ₜ[ℚ] ψ) - ψ ((Module.Basis.ofVectorSpace ℚ V) i) •
        (b ⊗ₜ[ℚ] (Module.Basis.ofVectorSpace ℚ V).coord i)) :
      TensorProduct ℚ V (Module.Dual ℚ V)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, Module.Basis.coord_apply,
      Module.Basis.sum_repr]
    simp only [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum,
      Module.Basis.sum_dual_apply_smul_coord]
  exact aux

end FGModuleCat

section Super

variable {k : Type*} [Field k] {L : Type*} [AddCommGroup L] [Module k L]
  {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛]

/-- The bracket of two odd elements is symmetric. -/
theorem LieSuperalgebra.bracket_comm_of_odd (S : LieSuperalgebra 𝓛) {x y : L} (hx : x ∈ 𝓛 1)
    (hy : y ∈ 𝓛 1) : S.bracket x y = S.bracket y x := by
  rw [S.skew 1 1 x y hx hy, show (1 : ZMod 2).val * (1 : ZMod 2).val = 1 from rfl, pow_one,
    neg_one_smul, neg_neg]

/-- The bracket of two even elements is antisymmetric. -/
theorem LieSuperalgebra.bracket_anticomm_of_even (S : LieSuperalgebra 𝓛) {x y : L}
    (hx : x ∈ 𝓛 0) (hy : y ∈ 𝓛 0) : S.bracket x y = -S.bracket y x := by
  rw [S.skew 0 0 x y hx hy, show (0 : ZMod 2).val * (0 : ZMod 2).val = 0 from rfl, pow_zero,
    one_smul]

variable {m n : ℕ}

/-- Off-diagonal block matrices are odd in `gl(m|n)`. -/
theorem offDiagonal_mem_superGrading_one (B : Matrix (Fin m) (Fin n) k)
    (D : Matrix (Fin n) (Fin m) k) : Matrix.fromBlocks 0 B D 0 ∈ Matrix.superGrading k m n 1 := by
  rintro (a | a) (b | b) h
  · simp
  · exact absurd (by simp only [Sum.elim_inl, Sum.elim_inr]; decide) h
  · exact absurd (by simp only [Sum.elim_inl, Sum.elim_inr]; decide) h
  · simp

/-- The identity of `gl(m|n)` is even. -/
theorem one_mem_superGrading_zero :
    (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) ∈ Matrix.superGrading k m n 0 := by
  rintro (a | a) (b | b) h
  · exact absurd (by simp only [Sum.elim_inl]; decide) h
  · simp
  · simp
  · exact absurd (by simp only [Sum.elim_inr]; decide) h

/-- On odd matrices the super bracket is the anticommutator `XY + YX`. -/
theorem superBracket_of_odd {X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k}
    (hX : X ∈ Matrix.superGrading k m n 1) (hY : Y ∈ Matrix.superGrading k m n 1) :
    Matrix.superBracket X Y = X * Y + Y * X := by
  have odd : ∀ Z ∈ Matrix.superGrading k m n 1,
      Matrix.fromBlocks 0 Z.toBlocks₁₂ Z.toBlocks₂₁ 0 = Z :=
    fun Z hZ => by
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks Z]
      congr 1 <;> ext i j
      · exact (hZ (.inl i) (.inl j) (by simp only [Sum.elim_inl]; decide)).symm
      · exact (hZ (.inr i) (.inr j) (by simp only [Sum.elim_inr]; decide)).symm
  simp only [Matrix.superBracket, odd X hX, odd Y hY, two_smul]
  abel

/-- On even matrices the super bracket is Mathlib's commutator `⁅X, Y⁆`. -/
theorem superBracket_of_even {X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k}
    (hX : X ∈ Matrix.superGrading k m n 0) (hY : Y ∈ Matrix.superGrading k m n 0) :
    Matrix.superBracket X Y = ⁅X, Y⁆ := by
  have even : ∀ Z ∈ Matrix.superGrading k m n 0,
      Matrix.fromBlocks 0 Z.toBlocks₁₂ Z.toBlocks₂₁ 0 = 0 :=
    fun Z hZ => by
      rw [← Matrix.fromBlocks_zero]
      congr 1 <;> ext i j
      · exact hZ (.inl i) (.inr j) (by simp only [Sum.elim_inl, Sum.elim_inr]; decide)
      · exact hZ (.inr i) (.inl j) (by simp only [Sum.elim_inl, Sum.elim_inr]; decide)
  simp [Matrix.superBracket, even X hX, even Y hY, Ring.lie_def]

/-- With no odd part, `osp(m|0)` is the orthogonal algebra `{X | Xᵀ J₀ + J₀ X = 0}`. -/
theorem mem_orthosymplectic_zero_iff (J₀ : Matrix (Fin m) (Fin m) k) (J₁ : Matrix (Fin 0) (Fin 0) k)
    (h) (X : Matrix (Fin m ⊕ Fin 0) (Fin m ⊕ Fin 0) k) :
    X ∈ Matrix.orthosymplecticLieSuperalgebra J₀ J₁ h ↔
      X.transpose * Matrix.fromBlocks J₀ 0 0 J₁ + Matrix.fromBlocks J₀ 0 0 J₁ * X = 0 := by
  have : Matrix.superTranspose X = X.transpose := by
    ext (a | a) (b | b)
    · simp [Matrix.superTranspose, Matrix.toBlocks₁₁]
    all_goals exact Fin.elim0 (by assumption)
  change Matrix.superTranspose X * _ + _ = 0 ↔ _
  rw [this]

/-- `osp(1|2)` has the nonzero odd element `[[0, (1 0)], [(0 1)ᵀ, 0]]` (not so for the plain
transpose). -/
theorem osp_one_two_odd_mem :
    Matrix.fromBlocks 0 !![(1 : ℚ), 0] !![0; 1] 0 ∈ Matrix.orthosymplecticLieSuperalgebra
      !![(1 : ℚ)] !![0, 1; -1, 0]
      ⟨Or.inl ⟨Matrix.IsSymm.ext fun i j => by fin_cases i; fin_cases j; rfl,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
        by norm_num [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one_of,
          Matrix.det_fin_two_of]⟩ := by
  change Matrix.superTranspose _ * _ + _ = 0
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.superTranspose, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

end Super

section EvenGrading

variable (k : Type*) [Field k] (L : Type*) [AddCommGroup L] [Module k L]

/-- The purely even grading `L₀ = L`, `L₁ = 0` of a vector space. -/
def evenGrading : ZMod 2 → Submodule k L := fun i => if i = 0 then ⊤ else ⊥

lemma mem_evenGrading {i : ZMod 2} {x : L} : x ∈ evenGrading k L i ↔ i = 0 ∨ x = 0 := by
  unfold evenGrading
  split_ifs with h <;> simp [h]

lemma evenGrading_isInternal : DirectSum.IsInternal (evenGrading k L) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 le_rfl)⟩
  fin_cases i
  · refine (disjoint_bot_right).mono_right (iSup₂_le fun j hj => ?_)
    fin_cases j
    · exact absurd rfl hj
    · exact le_rfl
  · exact disjoint_bot_left

instance : DirectSum.Decomposition (evenGrading k L) :=
  (evenGrading_isInternal k L).chooseDecomposition

/-- A Lie algebra, graded as purely even, is a Lie superalgebra with the same bracket. -/
theorem lieSuperalgebra_of_lieAlgebra (L : Type*) [LieRing L] [LieAlgebra k L] :
    ∃ S : LieSuperalgebra (evenGrading k L), ∀ x y : L, S.bracket x y = ⁅x, y⁆ := by
  refine ⟨{ bracket := LinearMap.mk₂ k (fun x y : L => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
            bracket_mem := fun i j x y hx hy => ?_
            skew := fun i j x y hx hy => ?_
            jacobi := fun i j l x y z hx hy hz => ?_ }, fun x y => rfl⟩
  · rw [mem_evenGrading] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · rw [mem_evenGrading] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [lie_skew]
  · rw [mem_evenGrading] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · simp only [LinearMap.mk₂_apply, ZMod.val_zero, mul_zero, pow_zero, one_smul]
      rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
      calc _ = -(⁅z, ⁅x, y⁆⁆ + ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆) := by abel
        _ = 0 := by rw [lie_jacobi, neg_zero]
    all_goals simp

/-- Multiplication on the purely even line `ℚ` is not a Lie superalgebra bracket (it is
symmetric, not skew, on even elements). -/
theorem not_lieSuperalgebra_mul :
    ¬ ∃ S : LieSuperalgebra (evenGrading ℚ ℚ), ∀ x y : ℚ, S.bracket x y = x * y := by
  rintro ⟨S, hS⟩
  have := S.skew 0 0 1 1 trivial trivial
  rw [hS] at this
  norm_num at this

end EvenGrading

section Inhabitants

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie algebra over `R` as a Lie algebra object in `R`-modules (the term behind
`lieObj_of_lieAlgebra`), bracket `x ⊗ y ↦ ⁅x, y⁆`. -/
@[instance_reducible]
def lieObjOfLieAlgebra {R : Type} [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L] :
    LieObj (ModuleCat.of R L) where
  bracket := ModuleCat.ofHom (TensorProduct.lift
    (LinearMap.mk₂ R (fun x y : L => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul))
  skew := by
    rw [Preadditive.add_comp, Category.id_comp]
    refine ModuleCat.MonoidalCategory.tensor_ext fun (x y : L) => ?_
    change ⁅x, y⁆ + ⁅y, x⁆ = 0
    rw [← lie_skew x y, neg_add_cancel]
  jacobi := by
    rw [Preadditive.add_comp, Preadditive.add_comp, Category.id_comp]
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (x y z : L) => ?_
    change ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
    calc _ = -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by abel
      _ = 0 := by rw [lie_jacobi, neg_zero]

/-- `gl₂(ℚ) = gl(ℚ²) = End(ℚ²)` with the commutator bracket, as a Lie algebra object of
`Vec_ℚ = ModuleCat ℚ` (EGNO, Exercise 9.9.7(i): `gl(V) = V ⊗ V*` for `V = ℚ²`); a non-abelian
Lie algebra of dimension 4. -/
instance glTwoLieObj : LieObj (ModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  lieObjOfLieAlgebra (R := ℚ) (Matrix (Fin 2) (Fin 2) ℚ)

/-- The bracket of `glTwoLieObj` is Mathlib's bracket `⁅X, Y⁆` of the matrix algebra. -/
theorem glTwoLieObj_bracket_tmul (X Y : Matrix (Fin 2) (Fin 2) ℚ) :
    glTwoLieObj.bracket.hom (X ⊗ₜ[ℚ] Y) = ⁅X, Y⁆ :=
  rfl

/-- The bracket of `glTwoLieObj` is the commutator `XY - YX` (the source's bracket on `gl(V)`). -/
theorem glTwoLieObj_bracket_eq_commutator (X Y : Matrix (Fin 2) (Fin 2) ℚ) :
    glTwoLieObj.bracket.hom (X ⊗ₜ[ℚ] Y) = X * Y - Y * X :=
  (glTwoLieObj_bracket_tmul X Y).trans (Ring.lie_def X Y)

/-- `[E, F] = H ≠ 0` in `gl₂(ℚ)`: the model is a non-abelian Lie algebra. -/
theorem glTwoLieObj_bracket_ne_zero :
    glTwoLieObj.bracket.hom (!![(0 : ℚ), 1; 0, 0] ⊗ₜ[ℚ] !![(0 : ℚ), 0; 1, 0]) ≠ 0 := by
  rw [glTwoLieObj_bracket_eq_commutator]
  intro h
  have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A 0 0) h
  change _ = (0 : ℚ) at this
  simp at this

/-- The grading of the super line `ℚ^{1|1} = ℚ e ⊕ ℚ θ` on the carrier `ℚ × ℚ`: `e = (1, 0)`
even, `θ = (0, 1)` odd. -/
def superLine : ZMod 2 → Submodule ℚ (ℚ × ℚ) := fun i =>
  if i = 0 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)

lemma zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma superLine_zero : superLine 0 = LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := if_pos rfl

lemma superLine_one : superLine 1 = LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) := if_neg (by decide)

lemma mem_superLine_zero (x : ℚ × ℚ) : x ∈ superLine 0 ↔ x.2 = 0 := by
  rw [superLine_zero, LinearMap.mem_ker, LinearMap.snd_apply]

lemma mem_superLine_one (x : ℚ × ℚ) : x ∈ superLine 1 ↔ x.1 = 0 := by
  rw [superLine_one, LinearMap.mem_ker, LinearMap.fst_apply]

lemma superLine_isInternal : DirectSum.IsInternal superLine := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · have h01 : Disjoint (superLine 0) (superLine 1) :=
      Submodule.disjoint_def.2 fun x h0 h1 =>
        Prod.ext ((mem_superLine_one x).1 h1) ((mem_superLine_zero x).1 h0)
    rcases zmod_two_cases i with rfl | rfl
    · refine h01.mono_right (iSup₂_le fun j hj => ?_)
      rcases zmod_two_cases j with rfl | rfl
      · exact absurd rfl hj
      · exact le_rfl
    · refine h01.symm.mono_right (iSup₂_le fun j hj => ?_)
      rcases zmod_two_cases j with rfl | rfl
      · exact le_rfl
      · exact absurd rfl hj
  · have hx : x = (x.1, 0) + (0, x.2) := Prod.ext (by simp) (by simp)
    rw [hx]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 ((mem_superLine_zero _).2 rfl))
      (Submodule.mem_iSup_of_mem 1 ((mem_superLine_one _).2 rfl))

instance : DirectSum.Decomposition superLine := superLine_isInternal.chooseDecomposition

/-- The bracket of the super line, `(a, b), (c, d) ↦ (b d, 0)`: `[θ, θ] = e`, `e` central. -/
def superLineBracket : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  LinearMap.mk₂ ℚ (fun x y => (x.2 * y.2, 0))
    (fun x y z => Prod.ext (by simp [add_mul]) (by simp))
    (fun c x y => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (by simp))
    (fun x y z => Prod.ext (by simp [mul_add]) (by simp))
    (fun c x y => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (by simp))

lemma superLineBracket_apply (x y : ℚ × ℚ) : superLineBracket x y = (x.2 * y.2, 0) := rfl

/-- The super line `ℚ^{1|1}` with `[θ, θ] = e`, `[e, ·] = 0` (the supersymmetry algebra in
`0 + 1` dimensions; inside `gl(1|1)` it is spanned by the identity and `E₁₂ + E₂₁`): the smallest
Lie superalgebra whose bracket is not a Lie bracket. -/
def superLineLie : LieSuperalgebra superLine where
  bracket := superLineBracket
  bracket_mem i j x y hx hy := by
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · rw [add_zero]
      exact (mem_superLine_zero _).2 (by simp [superLineBracket_apply])
    · rw [mem_superLine_zero] at hx
      rw [zero_add]
      exact (mem_superLine_one _).2 (by simp [superLineBracket_apply, hx])
    · rw [mem_superLine_zero] at hy
      rw [add_zero]
      exact (mem_superLine_one _).2 (by simp [superLineBracket_apply, hy])
    · rw [zmod_two_one_add_one]
      exact (mem_superLine_zero _).2 (by simp [superLineBracket_apply])
  skew i j x y hx hy := by
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · rw [mem_superLine_zero] at hx
      simp [superLineBracket_apply, hx]
    · rw [mem_superLine_zero] at hx
      simp [superLineBracket_apply, hx]
    · rw [mem_superLine_zero] at hy
      simp [superLineBracket_apply, hy]
    · simp [superLineBracket_apply, show (1 : ZMod 2).val * (1 : ZMod 2).val = 1 from rfl,
        mul_comm]
  jacobi _ _ _ x y z _ _ _ := by simp [superLineBracket_apply]

theorem superLineLie_bracket (x y : ℚ × ℚ) : superLineLie.bracket x y = (x.2 * y.2, 0) := rfl

/-- `θ = (0, 1)` is odd. -/
theorem theta_mem_superLine_one : ((0 : ℚ), (1 : ℚ)) ∈ superLine 1 := (mem_superLine_one _).2 rfl

/-- `e = (1, 0)` is even. -/
theorem e_mem_superLine_zero : ((1 : ℚ), (0 : ℚ)) ∈ superLine 0 := (mem_superLine_zero _).2 rfl

/-- `[θ, θ] = e`. -/
theorem superLineLie_bracket_odd : superLineLie.bracket (0, 1) (0, 1) = ((1 : ℚ), (0 : ℚ)) := by
  simp [superLineLie_bracket]

/-- `[θ, θ] = e ≠ 0`: the bracket is non-zero on the odd part. -/
theorem superLineLie_bracket_odd_ne_zero : superLineLie.bracket (0, 1) (0, 1) ≠ 0 := by
  rw [superLineLie_bracket_odd]
  intro h
  have := congrArg Prod.fst h
  norm_num at this

/-- `[θ, θ] ≠ -[θ, θ]`: the super bracket is NOT skew on odd elements, so `ℚ^{1|1}` is not an
ordinary Lie algebra (Exercise 9.9.7(iii): the Koszul sign). -/
theorem superLineLie_not_skew :
    superLineLie.bracket (0, 1) (0, 1) ≠ -superLineLie.bracket (0, 1) (0, 1) := by
  rw [superLineLie_bracket_odd]
  intro h
  have := congrArg Prod.fst h
  norm_num at this

end Inhabitants

section Agreement

open scoped MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Mathlib's `BimonObj` is the source's bialgebra in a symmetric category: on an object `M`
with given algebra (monoid) and coalgebra (comonoid) structures, a `BimonObj` structure extending
both exists iff they are compatible in the classical sense, i.e. the comultiplication
`Δ : M → M ⊗ M` and the counit `ε : M → 𝟙` are algebra morphisms (for the tensor-product algebra
`M ⊗ M`, multiplied through the symmetry, and the unit algebra `𝟙`).
Catalogue: qt-def-bialgebra-object. -/
theorem bimonObj_agreement (M : C) [hm : MonObj M] [hc : ComonObj M] :
    (∃ b : BimonObj M, b.toMonObj = hm ∧ b.toComonObj = hc) ↔
      IsMonHom Δ[M] ∧ IsMonHom ε[M] := by
  constructor
  · rintro ⟨b, rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact BimonObj.one_comul M
    · rw [MonObj.tensorObj.mul_def]
      exact BimonObj.mul_comul M
    · exact BimonObj.one_counit M
    · exact BimonObj.mul_counit M
  · rintro ⟨hΔ, hε⟩
    have hmc : μ[M] ≫ Δ[M] = (Δ[M] ⊗ₘ Δ[M]) ≫ tensorμ M M M M ≫ (μ[M] ⊗ₘ μ[M]) := by
      have h := IsMonHom.mul_hom Δ[M]
      rwa [MonObj.tensorObj.mul_def] at h
    exact ⟨{ mul_comul := hmc
             one_comul := IsMonHom.one_hom Δ[M]
             mul_counit := IsMonHom.mul_hom ε[M]
             one_counit := IsMonHom.one_hom ε[M] }, rfl, rfl⟩

/-- Mathlib's `HopfObj` is the source's Hopf algebra in a symmetric category: a bialgebra `M`
extends to a `HopfObj` iff it admits an antipode, a morphism `S : M → M` with
`μ ∘ (S ⊗ id) ∘ Δ = η ∘ ε = μ ∘ (id ⊗ S) ∘ Δ`.
Catalogue: qt-def-hopf-algebra-object. -/
theorem hopfObj_agreement (M : C) [hb : BimonObj M] :
    (∃ h : HopfObj M, h.toBimonObj = hb) ↔
      ∃ S : M ⟶ M, Δ[M] ≫ S ▷ M ≫ μ[M] = ε[M] ≫ η[M] ∧
        Δ[M] ≫ M ◁ S ≫ μ[M] = ε[M] ≫ η[M] := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.antipode, h.antipode_left, h.antipode_right⟩
  · rintro ⟨S, hl, hr⟩
    exact ⟨{ antipode := S, antipode_left := hl, antipode_right := hr }, rfl⟩

end Agreement

section Bridge

variable {k : Type*} [Field k] {L : Type*} [AddCommGroup L] [Module k L]
  {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛]

/-- The even and the odd part of a decomposition indexed by `ℤ/2` are complementary. -/
theorem isCompl_part (𝓛 : ZMod 2 → Submodule k L) [DirectSum.Decomposition 𝓛] :
    IsCompl (𝓛 0) (𝓛 1) := by
  refine (DirectSum.isInternal_submodule_iff_isCompl 𝓛 (i := 0) (j := 1) (by decide) ?_).1
    (DirectSum.Decomposition.isInternal 𝓛)
  ext i
  rcases zmod_two_cases i with rfl | rfl <;> simp

/-- The structure `LieSuperalgebraB`, which records the two parts as complementary submodules,
with the same even and odd parts and the same bracket as a `LieSuperalgebra`. -/
def toLieSuperalgebraB (S : LieSuperalgebra 𝓛) : LieSuperalgebraB k L where
  part := 𝓛
  isCompl := isCompl_part 𝓛
  bracket := S.bracket
  bracket_mem := S.bracket_mem
  bracket_skew := S.skew
  jacobi := by
    intro i j l x y z hx hy hz
    have hJ := S.jacobi i j l x y z hx hy hz
    have h1 := S.skew i (j + l) x (S.bracket y z) hx (S.bracket_mem j l y z hy hz)
    have h2 := S.skew l (i + j) z (S.bracket x y) hz (S.bracket_mem i j x y hx hy)
    have h3 := S.skew j (l + i) y (S.bracket z x) hy (S.bracket_mem l i z x hz hx)
    rw [h1, h2, h3]
    rcases zmod_two_cases i with rfl | rfl <;>
      rcases zmod_two_cases j with rfl | rfl <;>
      rcases zmod_two_cases l with rfl | rfl <;>
      simp [ZMod.val_one, zmod_two_one_add_one] at hJ ⊢ <;>
      first
      | linear_combination (norm := module) hJ
      | linear_combination (norm := module) -hJ

/-- The associated `LieSuperalgebraB` has the parts of the decomposition and the given
bracket. -/
theorem toLieSuperalgebraB_part_bracket (S : LieSuperalgebra 𝓛) :
    (toLieSuperalgebraB S).part = 𝓛 ∧ (toLieSuperalgebraB S).bracket = S.bracket :=
  ⟨rfl, rfl⟩

/-- Two `LieSuperalgebra` structures with the same associated `LieSuperalgebraB` are equal. -/
theorem toLieSuperalgebraB_injective :
    Function.Injective (toLieSuperalgebraB : LieSuperalgebra 𝓛 → LieSuperalgebraB k L) := by
  intro S S' h
  have hb : S.bracket = S'.bracket := congrArg LieSuperalgebraB.bracket h
  cases S
  cases S'
  cases hb
  rfl

/-- The `LieSuperalgebra` structure with the same parts and the same bracket as a
`LieSuperalgebraB` over a field, for a decomposition of its parts. -/
def ofLieSuperalgebraB (g : LieSuperalgebraB k L) [DirectSum.Decomposition g.part] :
    LieSuperalgebra g.part where
  bracket := g.bracket
  bracket_mem := g.bracket_mem
  skew := g.bracket_skew
  jacobi := by
    intro i j l x y z hx hy hz
    have hJ := g.jacobi i j l x y z hx hy hz
    have h1 := g.bracket_skew (i + j) l (g.bracket x y) z (g.bracket_mem i j x y hx hy) hz
    have h2 := g.bracket_skew (j + l) i (g.bracket y z) x (g.bracket_mem j l y z hy hz) hx
    have h3 := g.bracket_skew (l + i) j (g.bracket z x) y (g.bracket_mem l i z x hz hx) hy
    rw [h1, h2, h3]
    rcases zmod_two_cases i with rfl | rfl <;>
      rcases zmod_two_cases j with rfl | rfl <;>
      rcases zmod_two_cases l with rfl | rfl <;>
      simp [ZMod.val_one, zmod_two_one_add_one] at hJ ⊢ <;>
      first
      | linear_combination (norm := module) hJ
      | linear_combination (norm := module) -hJ

/-- Every `LieSuperalgebraB` over a field is associated with a `LieSuperalgebra` on its parts:
the two structures of the library carry the same data. -/
theorem exists_toLieSuperalgebraB_eq (g : LieSuperalgebraB k L) :
    ∃ (_ : DirectSum.Decomposition g.part) (S : LieSuperalgebra g.part),
      toLieSuperalgebraB S = g := by
  have hint : DirectSum.IsInternal g.part := by
    refine (DirectSum.isInternal_submodule_iff_isCompl g.part (i := 0) (j := 1) (by decide) ?_).2
      g.isCompl
    ext i
    rcases zmod_two_cases i with rfl | rfl <;> simp
  refine ⟨hint.chooseDecomposition, @ofLieSuperalgebraB k _ L _ _ g hint.chooseDecomposition, ?_⟩
  cases g
  rfl

/-- The super line as a `LieSuperalgebraB`: `θ` is odd and `[θ, θ] = e`. -/
theorem toLieSuperalgebraB_superLineLie :
    ((0 : ℚ), (1 : ℚ)) ∈ (toLieSuperalgebraB superLineLie).part 1 ∧
      (toLieSuperalgebraB superLineLie).bracket (0, 1) (0, 1) = ((1 : ℚ), (0 : ℚ)) :=
  ⟨theta_mem_superLine_one, superLineLie_bracket_odd⟩

end Bridge

section JacobiSigns

variable {k : Type*} [Field k] {L : Type*} [AddCommGroup L] [Module k L]
  {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛]

/-- The Jacobi identity in the cyclic form `[[x, y], z] + (-1)^{|x|(|y|+|z|)} [[y, z], x] +
(-1)^{|z|(|x|+|y|)} [[z, x], y] = 0` for homogeneous `x, y, z`: the structure's identity
multiplied by `(-1)^{|x||z|}`. -/
theorem LieSuperalgebra.jacobi_cyclic (S : LieSuperalgebra 𝓛) {i j l : ZMod 2} {x y z : L}
    (hx : x ∈ 𝓛 i) (hy : y ∈ 𝓛 j) (hz : z ∈ 𝓛 l) :
    S.bracket (S.bracket x y) z +
      (-1 : k) ^ (i.val * (j.val + l.val)) • S.bracket (S.bracket y z) x +
        (-1 : k) ^ (l.val * (i.val + j.val)) • S.bracket (S.bracket z x) y = 0 := by
  have h := S.jacobi i j l x y z hx hy hz
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
    rcases zmod_two_cases l with rfl | rfl <;>
    simp only [ZMod.val_zero, v1, mul_zero, zero_mul, mul_one, add_zero, zero_add, pow_zero,
      pow_one, one_smul, Nat.reduceAdd] at h ⊢ <;>
    first
    | exact h
    | linear_combination (norm := module) h
    | linear_combination (norm := module) -h

/-- The Jacobi identity says that `[x, -]` is a derivation of the bracket in the super sense:
`[x, [y, z]] = [[x, y], z] + (-1)^{|x||y|} [y, [x, z]]` for homogeneous `x, y, z`. -/
theorem LieSuperalgebra.bracket_bracket (S : LieSuperalgebra 𝓛) {i j l : ZMod 2} {x y z : L}
    (hx : x ∈ 𝓛 i) (hy : y ∈ 𝓛 j) (hz : z ∈ 𝓛 l) :
    S.bracket x (S.bracket y z) =
      S.bracket (S.bracket x y) z + (-1 : k) ^ (i.val * j.val) • S.bracket y (S.bracket x z) := by
  have h := S.jacobi i j l x y z hx hy hz
  rw [S.skew (j + l) i _ x (S.bracket_mem j l y z hy hz) hx,
    S.skew (l + i) j _ y (S.bracket_mem l i z x hz hx) hy, S.skew l i z x hz hx] at h
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have e11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
    rcases zmod_two_cases l with rfl | rfl <;>
    simp only [ZMod.val_zero, v1, e11, mul_zero, mul_one, add_zero, zero_add, pow_zero,
      pow_one, one_smul, map_neg, map_smul] at h ⊢ <;>
    first
    | linear_combination (norm := module) h
    | linear_combination (norm := module) -h

/-- The cube of an odd element vanishes up to the factor `3`: `3 [[x, x], x] = 0`. -/
theorem LieSuperalgebra.three_smul_bracket_bracket_self (S : LieSuperalgebra 𝓛) {x : L}
    (hx : x ∈ 𝓛 1) : (3 : k) • S.bracket (S.bracket x x) x = 0 := by
  have h := S.jacobi 1 1 1 x x x hx hx hx
  rw [show (1 : ZMod 2).val * (1 : ZMod 2).val = 1 from rfl, pow_one] at h
  linear_combination (norm := module) -h

/-- A graded bracket with the right symmetry need not satisfy the Jacobi identity: no Lie
superalgebra on the super line has `[θ, θ] = e` and `[e, θ] = θ`, since then
`[[θ, θ], θ] = θ ≠ 0`. -/
theorem not_lieSuperalgebra_superLine :
    ¬ ∃ S : LieSuperalgebra superLine,
      S.bracket (0, 1) (0, 1) = ((1 : ℚ), (0 : ℚ)) ∧
        S.bracket (1, 0) (0, 1) = ((0 : ℚ), (1 : ℚ)) := by
  rintro ⟨S, h1, h2⟩
  have h := LieSuperalgebra.three_smul_bracket_bracket_self S theta_mem_superLine_one
  rw [h1, h2] at h
  have := congrArg Prod.snd h
  norm_num at this

variable {m n : ℕ}

/-- Every matrix of `gl(m|n)` is in exactly one way the sum of an even matrix (its diagonal
blocks) and an odd one (its off-diagonal blocks). -/
theorem isCompl_superGrading :
    IsCompl (Matrix.superGrading k m n 0) (Matrix.superGrading k m n 1) := by
  refine ⟨Submodule.disjoint_def.2 fun X h0 h1 => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun X _ => ?_)⟩
  · ext a b
    by_cases h : Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) a +
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) b = 0
    · exact h1 a b (by rw [h]; decide)
    · exact h0 a b h
  · have e : X = Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ +
        Matrix.fromBlocks 0 X.toBlocks₁₂ X.toBlocks₂₁ 0 := by
      rw [Matrix.fromBlocks_add, add_zero, zero_add, zero_add, add_zero,
        Matrix.fromBlocks_toBlocks]
    rw [e]
    refine Submodule.add_mem_sup ?_ (offDiagonal_mem_superGrading_one _ _)
    rintro (a | a) (b | b) h
    · exact absurd (by simp only [Sum.elim_inl]; decide) h
    · simp
    · simp
    · exact absurd (by simp only [Sum.elim_inr]; decide) h

/-- The grading of `gl(m|n)` is a decomposition, so there are Lie superalgebra structures on it
to speak of. -/
theorem nonempty_decomposition_superGrading :
    Nonempty (DirectSum.Decomposition (Matrix.superGrading k m n)) :=
  ⟨((DirectSum.isInternal_submodule_iff_isCompl _ (by decide : (0 : ZMod 2) ≠ 1)
    (Set.ext fun i => by
      simpa only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff] using
        zmod_two_cases i)).2 isCompl_superGrading).chooseDecomposition⟩

/-- The product of homogeneous matrices is homogeneous, of the sum of the parities. -/
theorem mul_mem_superGrading {i j : ZMod 2} {X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k}
    (hX : X ∈ Matrix.superGrading k m n i) (hY : Y ∈ Matrix.superGrading k m n j) :
    X * Y ∈ Matrix.superGrading k m n (i + j) := by
  intro a b hab
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) a +
      Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) c = i
  · by_cases h2 : Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) c +
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) b = j
    · exact absurd ((by decide : ∀ p q r i j : ZMod 2, p + r = i → r + q = j → p + q = i + j)
        _ _ _ _ _ h1 h2) hab
    · rw [hY c b h2, mul_zero]
  · rw [hX a c h1, zero_mul]

/-- On homogeneous matrices the super bracket is the supercommutator
`[X, Y] = XY - (-1)^{|X||Y|} YX`. -/
theorem superBracket_of_mem {i j : ZMod 2} {X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k}
    (hX : X ∈ Matrix.superGrading k m n i) (hY : Y ∈ Matrix.superGrading k m n j) :
    Matrix.superBracket X Y = X * Y - (-1 : k) ^ (i.val * j.val) • (Y * X) := by
  have even : ∀ Z ∈ Matrix.superGrading k m n 0,
      Matrix.fromBlocks 0 Z.toBlocks₁₂ Z.toBlocks₂₁ 0 = 0 :=
    fun Z hZ => by
      rw [← Matrix.fromBlocks_zero]
      congr 1 <;> ext i j
      · exact hZ (.inl i) (.inr j) (by simp only [Sum.elim_inl, Sum.elim_inr]; decide)
      · exact hZ (.inr i) (.inl j) (by simp only [Sum.elim_inl, Sum.elim_inr]; decide)
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
  · simp [Matrix.superBracket, even X hX]
  · simp [Matrix.superBracket, even X hX]
  · simp [Matrix.superBracket, even Y hY]
  · rw [superBracket_of_odd hX hY, show (1 : ZMod 2).val * (1 : ZMod 2).val = 1 from rfl, pow_one,
      neg_one_smul, sub_neg_eq_add]

/-- `gl(m|n)`: the supercommutator of matrices is a Lie superalgebra bracket, for any `m`, `n`. -/
theorem exists_lieSuperalgebra_superBracket
    [DirectSum.Decomposition (Matrix.superGrading k m n)] :
    ∃ S : LieSuperalgebra (Matrix.superGrading k m n),
      ∀ X Y, S.bracket X Y = Matrix.superBracket X Y := by
  have hadd : ∀ X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k,
      Matrix.fromBlocks 0 (X + Y).toBlocks₁₂ (X + Y).toBlocks₂₁ 0 =
        Matrix.fromBlocks 0 X.toBlocks₁₂ X.toBlocks₂₁ 0 +
          Matrix.fromBlocks 0 Y.toBlocks₁₂ Y.toBlocks₂₁ 0 := fun X Y => by
    ext (a | a) (b | b) <;> simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
  have hsmul : ∀ (c : k) (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k),
      Matrix.fromBlocks 0 (c • X).toBlocks₁₂ (c • X).toBlocks₂₁ 0 =
        c • Matrix.fromBlocks 0 X.toBlocks₁₂ X.toBlocks₂₁ 0 := fun c X => by
    ext (a | a) (b | b) <;> simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
  have hmem : ∀ (i j : ZMod 2) (X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k),
      X ∈ Matrix.superGrading k m n i → Y ∈ Matrix.superGrading k m n j →
        Matrix.superBracket X Y ∈ Matrix.superGrading k m n (i + j) := fun i j X Y hX hY => by
    rw [superBracket_of_mem hX hY]
    exact Submodule.sub_mem _ (mul_mem_superGrading hX hY)
      (Submodule.smul_mem _ _ (add_comm j i ▸ mul_mem_superGrading hY hX))
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have e11 : (1 : ZMod 2) + 1 = 0 := rfl
  refine ⟨{ bracket := LinearMap.mk₂ k Matrix.superBracket ?_ ?_ ?_ ?_
            bracket_mem := hmem
            skew := fun i j X Y hX hY => ?_
            jacobi := fun i j l X Y Z hX hY hZ => ?_ }, fun _ _ => rfl⟩
  · intro X X' Y
    simp only [Matrix.superBracket, hadd, add_mul, mul_add, smul_add]
    abel
  · intro c X Y
    simp only [Matrix.superBracket, hsmul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add,
      smul_comm c (2 : k)]
  · intro X Y Y'
    simp only [Matrix.superBracket, hadd, add_mul, mul_add, smul_add]
    abel
  · intro c X Y
    simp only [Matrix.superBracket, hsmul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add,
      smul_comm c (2 : k)]
  · simp only [LinearMap.mk₂_apply]
    rw [superBracket_of_mem hX hY, superBracket_of_mem hY hX]
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
      simp only [ZMod.val_zero, v1, mul_zero, mul_one, pow_zero, pow_one, one_smul, neg_smul] <;>
      abel
  · simp only [LinearMap.mk₂_apply]
    rw [superBracket_of_mem (hmem i j X Y hX hY) hZ, superBracket_of_mem (hmem j l Y Z hY hZ) hX,
      superBracket_of_mem (hmem l i Z X hZ hX) hY, superBracket_of_mem hX hY,
      superBracket_of_mem hY hZ, superBracket_of_mem hZ hX]
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
      rcases zmod_two_cases l with rfl | rfl <;>
      simp only [e11, zero_add, add_zero, ZMod.val_zero, v1, mul_zero, mul_one, pow_zero,
        pow_one, one_smul, neg_smul] <;>
      noncomm_ring

/-- In `gl(1|1)` the double brackets do not vanish. For the odd `ψ⁺ = E₁₂`, `ψ⁻ = E₂₁` and the
even `E = E₁₁`: `[[ψ⁺, ψ⁻], E] = 0`, `[[ψ⁻, E], ψ⁺] = 1` and `[[E, ψ⁺], ψ⁻] = 1`, so the Jacobi
identity holds at `(ψ⁺, ψ⁻, E)` only with the sign `(-1)^{|ψ⁻||ψ⁺|} = -1` on its middle term. -/
theorem bracket_bracket_glOneOne [DirectSum.Decomposition (Matrix.superGrading ℚ 1 1)]
    (S : LieSuperalgebra (Matrix.superGrading ℚ 1 1))
    (hS : ∀ X Y, S.bracket X Y = Matrix.superBracket X Y) :
    S.bracket (S.bracket (Matrix.fromBlocks 0 1 0 0) (Matrix.fromBlocks 0 0 1 0))
        (Matrix.fromBlocks 1 0 0 0) = 0 ∧
      S.bracket (S.bracket (Matrix.fromBlocks 0 0 1 0) (Matrix.fromBlocks 1 0 0 0))
        (Matrix.fromBlocks 0 1 0 0) = 1 ∧
      S.bracket (S.bracket (Matrix.fromBlocks 1 0 0 0) (Matrix.fromBlocks 0 1 0 0))
        (Matrix.fromBlocks 0 0 1 0) = 1 := by
  simp only [hS]
  refine ⟨?_, ?_, ?_⟩ <;> ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.superBracket, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.fromBlocks_multiply] <;>
    norm_num

end JacobiSigns

section Characteristic

variable {k : Type*} [Field k] {L : Type*} [AddCommGroup L] [Module k L]
  {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛]

/-- In the source's setting, characteristic different from 2, the bracket of an even element with
itself vanishes: `[x, x] = 0`. -/
theorem LieSuperalgebra.bracket_self_of_even (S : LieSuperalgebra 𝓛) (h2 : (2 : k) ≠ 0) {x : L}
    (hx : x ∈ 𝓛 0) : S.bracket x x = 0 := by
  have h := LieSuperalgebra.bracket_anticomm_of_even S hx hx
  have h' : (2 : k) • S.bracket x x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h').resolve_left h2

/-- In the source's setting, characteristic different from 2, the even part of a Lie superalgebra
is a Lie algebra in Mathlib's sense, with the restricted bracket. -/
theorem LieSuperalgebra.exists_lieAlgebra_even (S : LieSuperalgebra 𝓛) (h2 : (2 : k) ≠ 0) :
    ∃ (_ : LieRing (𝓛 0)) (_ : LieAlgebra k (𝓛 0)),
      ∀ x y : 𝓛 0, ((⁅x, y⁆ : 𝓛 0) : L) = S.bracket x y := by
  let br : 𝓛 0 → 𝓛 0 → 𝓛 0 := fun x y =>
    ⟨S.bracket x y, by simpa using S.bracket_mem 0 0 x y x.2 y.2⟩
  let R : LieRing (𝓛 0) :=
    { bracket := br
      add_lie := fun x y z => Subtype.ext (by simp [br])
      lie_add := fun x y z => Subtype.ext (by simp [br])
      lie_self := fun x => Subtype.ext (LieSuperalgebra.bracket_self_of_even S h2 x.2)
      leibniz_lie := fun x y z => Subtype.ext (by
        have h := LieSuperalgebra.bracket_bracket S x.2 y.2 z.2
        simpa [br] using h) }
  exact ⟨R, { lie_smul := fun c x y => Subtype.ext (by simp [R, br, Bracket.bracket]) },
    fun x y => rfl⟩

/-- In characteristic 2, outside the source's setting, the same laws admit a purely even bracket
with `[e, e] ≠ 0`: on `𝔽₂²`, graded as purely even, the bracket `[x, y] = (0, x₁ y₁)`, for which
`[e, e] = f` with `e = (1, 0)`, `f = (0, 1)`. -/
theorem exists_lieSuperalgebra_bracket_self_ne_zero :
    ∃ S : LieSuperalgebra (evenGrading (ZMod 2) (ZMod 2 × ZMod 2)),
      S.bracket (1, 0) (1, 0) = ((0 : ZMod 2), (1 : ZMod 2)) := by
  refine ⟨{ bracket := LinearMap.mk₂ (ZMod 2)
              (fun x y : ZMod 2 × ZMod 2 => ((0 : ZMod 2), x.1 * y.1))
              (fun x x' y => by ext <;> simp [add_mul])
              (fun c x y => by ext <;> simp [mul_assoc])
              (fun x y y' => by ext <;> simp [mul_add])
              (fun c x y => by ext <;> simp [mul_left_comm])
            bracket_mem := fun i j x y hx hy => ?_
            skew := fun i j x y hx hy => ?_
            jacobi := fun i j l x y z hx hy hz => ?_ }, by simp⟩
  · rw [mem_evenGrading] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · rw [mem_evenGrading] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [CharTwo.neg_eq, mul_comm, Prod.ext_iff]
  · simp

end Characteristic

end LieObjectSanity
