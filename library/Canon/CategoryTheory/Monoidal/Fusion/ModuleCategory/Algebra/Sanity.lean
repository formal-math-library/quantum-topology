import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

universe v₁ u₁

open TensorProduct

namespace Bialgebra

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]

/-- The trivial bialgebra `R` acting on `A` by scalars, `r·a = r a`, is an `R`-module algebra:
`r·(ab) = a (r b)` and `r·1 = ε(r) 1`. -/
theorem ModuleAlgebra.exists_scalar (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    ∃ M : ModuleAlgebra R R A, ∀ (r : R) (a : A), M.act r a = r • a :=
  ⟨{ act := Algebra.ofId R (Module.End R A)
     act_mul := fun r a b => by
       simp [_root_.TensorProduct.tensorTensorTensorComm_tmul]
     act_one := fun r => by simp }, fun r a => by simp⟩

/-- A group-like element `g` (`Δ g = g ⊗ g`) acts on a module algebra by an algebra endomorphism:
`g·(ab) = (g·a)(g·b)`. -/
theorem ModuleAlgebra.act_mul_of_grouplike (M : ModuleAlgebra R H A) {g : H}
    (hg : Coalgebra.comul (R := R) g = g ⊗ₜ g) (a b : A) :
    M.act g (a * b) = M.act g a * M.act g b := by
  rw [M.act_mul, hg]
  simp [_root_.TensorProduct.tensorTensorTensorComm_tmul]

/-- `(a # 1)(a' # h') = a a' # h'` in the smash product. -/
theorem SmashProduct.mk_one_mul (M : ModuleAlgebra R H A) (a a' : A) (h' : H) :
    SmashProduct.mk M a 1 * SmashProduct.mk M a' h' = SmashProduct.mk M (a * a') h' := by
  rw [SmashProduct.mul_def]
  simp [SmashProduct.mk, SmashProduct.mulMap, Algebra.TensorProduct.one_def,
    _root_.TensorProduct.tensorTensorTensorComm_tmul]
  rfl

/-- `1 # 1` is a two-sided unit of the smash product `A # H`: `(1 # 1) x = x = x (1 # 1)`. -/
theorem SmashProduct.mk_one_one_mul_and_mul_mk_one_one (M : ModuleAlgebra R H A)
    (x : SmashProduct M) :
    SmashProduct.mk M 1 1 * x = x ∧ x * SmashProduct.mk M 1 1 = x :=
  ⟨SmashProduct.mulMap_one_tmul M x, SmashProduct.mulMap_tmul_one M x⟩

/-- For a group-like `g`, `(1 # g)(a # 1) = (g·a) # g` in the smash product. -/
theorem SmashProduct.mk_grouplike_mul (M : ModuleAlgebra R H A) {g : H}
    (hg : Coalgebra.comul (R := R) g = g ⊗ₜ g) (a : A) :
    SmashProduct.mk M 1 g * SmashProduct.mk M a 1 = SmashProduct.mk M (M.act g a) g := by
  rw [SmashProduct.mul_def]
  simp [SmashProduct.mk, SmashProduct.mulMap, hg, _root_.TensorProduct.tensorTensorTensorComm_tmul]
  rfl

/-- A bialgebra is a comodule algebra over itself with coaction `Δ`. -/
theorem ComoduleAlgebra.exists_regular (R H : Type*) [CommSemiring R] [Semiring H]
    [Bialgebra R H] : ∃ M : ComoduleAlgebra R H H, M.coact = comulAlgHom R H :=
  ⟨{ coact := comulAlgHom R H
     coassoc := by simp only [toLinearMap_comulAlgHom]; exact Coalgebra.coassoc
     counit_coact := by
       simp only [toLinearMap_comulAlgHom]
       rw [Coalgebra.rTensor_counit_comp_comul]
       ext x; simp }, rfl⟩

/-- The trivial coaction `a ↦ 1 ⊗ a` makes every algebra an `H`-comodule algebra. -/
theorem ComoduleAlgebra.exists_trivial : ∃ M : ComoduleAlgebra R H A, ∀ a, M.coact a = 1 ⊗ₜ a :=
  ⟨{ coact := Algebra.TensorProduct.includeRight
     coassoc := by ext a; simp [Algebra.TensorProduct.one_def]
     counit_coact := by ext a; simp }, fun _ => rfl⟩

/-- Coassociativity at work: when `ρ(a) = h ⊗ a` for a single element `h` of `H`, the
comultiplication of `h` is group-like against `a`, that is `Δ(h) ⊗ a = h ⊗ h ⊗ a`. -/
theorem ComoduleAlgebra.assoc_comul_tmul_of_coact_eq (M : ComoduleAlgebra R H A) (a : A) (h : H)
    (ha : M.coact a = h ⊗ₜ[R] a) :
    _root_.TensorProduct.assoc R H H A (Coalgebra.comul (R := R) h ⊗ₜ[R] a) =
      h ⊗ₜ[R] (h ⊗ₜ[R] a) := by
  have h1 := LinearMap.congr_fun M.coassoc a
  simpa [ha] using h1

end Bialgebra

namespace Subalgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The scalars `R·1 = ⊥` form a coideal subalgebra: `Δ(r 1) = r (1 ⊗ 1) ∈ H ⊗ ⊥`. -/
theorem isCoidealSubalgebra_bot : (⊥ : Subalgebra R H).IsCoidealSubalgebra := by
  intro x hx
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx
  refine ⟨r • ((1 : H) ⊗ₜ (1 : (⊥ : Subalgebra R H))), ?_⟩
  simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]

/-- The whole bialgebra is a coideal subalgebra of itself. -/
theorem isCoidealSubalgebra_top : (⊤ : Subalgebra R H).IsCoidealSubalgebra :=
  fun x _ => LinearMap.lTensor_surjective H (fun y => ⟨⟨y, Algebra.mem_top⟩, rfl⟩)
    (Coalgebra.comul (R := R) x)

/-- In `ℚ[ℤ/3]` with `g = δ_1`, the subalgebra `ℚ[g + g²] = span{1, g + g²}` is not a coideal
subalgebra: `Δ(g + g²) = g ⊗ g + g² ⊗ g²` is not in `H ⊗ K`. -/
theorem not_isCoidealSubalgebra_adjoin_zmod_three :
    let H := MonoidAlgebra ℚ (Multiplicative (ZMod 3))
    let g : H := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
    ¬ (Algebra.adjoin ℚ {g + g ^ 2}).IsCoidealSubalgebra := by
  intro H g hK
  set K := Algebra.adjoin ℚ {g + g ^ 2}
  set a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have hg2 : g ^ 2 = MonoidAlgebra.single a⁻¹ 1 := by
    rw [MonoidAlgebra.single_pow, one_pow]; rfl
  let σ : H →ₐ[ℚ] H := MonoidAlgebra.mapDomainAlgHom ℚ ℚ (invMonoidHom)
  have hfix : K ≤ AlgHom.equalizer σ (AlgHom.id ℚ H) := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    show σ (g + g ^ 2) = g + g ^ 2
    rw [hg2, map_add]
    show MonoidAlgebra.mapDomain Inv.inv (MonoidAlgebra.single a 1) +
      MonoidAlgebra.mapDomain Inv.inv (MonoidAlgebra.single a⁻¹ 1) = _
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, inv_inv]
    exact add_comm _ _
  let ψ : H →ₗ[ℚ] ℚ := (Finsupp.lapply a - Finsupp.lapply a⁻¹) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have hψ : ∀ k ∈ K, ψ k = 0 := by
    intro k hk
    have hσ : σ k = k := hfix hk
    have : k.coeff a⁻¹ = k.coeff a := by
      conv_lhs => rw [← hσ]
      exact Finsupp.mapDomain_apply inv_injective k.coeff a
    show k.coeff a - k.coeff a⁻¹ = 0
    rw [this, sub_self]
  let ev : H →ₗ[ℚ] ℚ := Finsupp.lapply a ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  let Φ : H ⊗[ℚ] H →ₗ[ℚ] ℚ := TensorProduct.lift (ev.smulRight ψ)
  have h0 : ∀ y, Φ (K.val.toLinearMap.lTensor H y) = 0 := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', add_zero]
    | tmul h k => simp [Φ, hψ k k.2]
  have hΔ : ∀ x : Multiplicative (ZMod 3),
      Coalgebra.comul (R := ℚ) (MonoidAlgebra.single x 1 : H) =
        MonoidAlgebra.single x 1 ⊗ₜ MonoidAlgebra.single x 1 := by
    intro x
    rw [MonoidAlgebra.comul_single]
    simp
  have hc : ∀ x y : Multiplicative (ZMod 3), (MonoidAlgebra.single x (1 : ℚ) : H).coeff y =
      if x = y then 1 else 0 := by
    intro x y
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have ha : a⁻¹ ≠ a := by decide
  have h1 : Φ (Coalgebra.comul (R := ℚ) (g + g ^ 2)) = 1 := by
    rw [hg2, map_add, hΔ, hΔ, map_add]
    simp only [Φ, TensorProduct.lift.tmul, LinearMap.smulRight_apply]
    show (MonoidAlgebra.single a (1 : ℚ) : H).coeff a *
        ((MonoidAlgebra.single a (1 : ℚ) : H).coeff a -
          (MonoidAlgebra.single a (1 : ℚ) : H).coeff a⁻¹) +
      (MonoidAlgebra.single a⁻¹ (1 : ℚ) : H).coeff a *
        ((MonoidAlgebra.single a⁻¹ (1 : ℚ) : H).coeff a -
          (MonoidAlgebra.single a⁻¹ (1 : ℚ) : H).coeff a⁻¹) = 1
    simp only [hc, if_neg ha, if_neg ha.symm]
    norm_num
  obtain ⟨y, hy⟩ := hK (g + g ^ 2) (Algebra.subset_adjoin rfl)
  rw [← hy, h0] at h1
  exact zero_ne_one h1

end Subalgebra

namespace TwistedGroupAlgebraObject

variable {k : Type*} [Field k] {G : Type*} [Group G] {ω : G × G × G → kˣ}
  (T : TwistedGroupAlgebraObject k ω)

/-- The product of `(kH)_ψ` on basis vectors: `(r δ_a)(s δ_b) = r s ψ(a,b) δ_{ab}`. -/
theorem mul_single (a b : T.H) (r s : k) :
    T.mul (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a * b) (r * (s * T.ψ (a, b))) := by
  simp [mul, Finsupp.smul_single]

/-- `(kH)_ψ` is associative only up to the associator of `Vec_G^ω`:
`(δ_a δ_b) δ_c = ω(a,b,c) δ_a (δ_b δ_c)`. -/
theorem mul_mul_single (a b c : T.H) :
    T.mul (T.mul (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1) =
      (ω (a, b, c) : k) • T.mul (Finsupp.single a 1)
        (T.mul (Finsupp.single b 1) (Finsupp.single c 1)) := by
  have h := congrArg Units.val (T.mul_assoc' a b c)
  simp only [Units.val_mul] at h
  simp only [mul_single]
  rw [Finsupp.smul_single, smul_eq_mul, mul_assoc a b c]
  congr 1
  linear_combination h

/-- `one = ψ(1,1)⁻¹ δ_1` is the unit of `(kH)_ψ` against the unitors of `Vec_G^ω`
(EGNO, Exercise 2.3.9: `l_{δ_a} = ω(1,1,a)⁻¹`, `r_{δ_a} = ω(a,1,1)`), for every `ω`:
`1 · δ_a = ω(1,1,a)⁻¹ δ_a` and `δ_a · 1 = ω(a,1,1) δ_a`. -/
theorem mul_one_single_and_mul_single_one (a : T.H) :
    T.mul T.one (Finsupp.single a 1) = (((ω (1, 1, (a : G)))⁻¹ : kˣ) : k) • Finsupp.single a 1 ∧
      T.mul (Finsupp.single a 1) T.one = ((ω ((a : G), 1, 1) : kˣ) : k) • Finsupp.single a 1 := by
  have hl := congrArg Units.val (T.mul_assoc' 1 1 a)
  have hr := congrArg Units.val (T.mul_assoc' a 1 1)
  simp only [Units.val_mul, one_mul, mul_one, OneMemClass.coe_one] at hl hr
  have h1a := (T.ψ (1, a)).ne_zero
  have ha1 := (T.ψ (a, 1)).ne_zero
  have hl' : (T.ψ (1, 1) : k) = ω (1, 1, (a : G)) * T.ψ (1, a) :=
    mul_right_cancel₀ h1a (by linear_combination hl)
  have hr' : (T.ψ (a, 1) : k) = ω ((a : G), 1, 1) * T.ψ (1, 1) :=
    mul_right_cancel₀ ha1 (by linear_combination hr)
  refine ⟨?_, ?_⟩
  · rw [one, mul_single, Finsupp.smul_single, smul_eq_mul, one_mul, mul_one, one_mul]
    congr 1
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, hl', mul_inv, mul_assoc,
      inv_mul_cancel₀ h1a, mul_one]
  · rw [one, mul_single, Finsupp.smul_single, smul_eq_mul, one_mul, mul_one, mul_one]
    congr 1
    rw [Units.val_inv_eq_inv_val, hr', mul_comm, mul_assoc, mul_inv_cancel₀ (T.ψ (1, 1)).ne_zero,
      mul_one]

/-- For `ω = 1`, `(kH)_ψ` is associative in the usual sense (the twisted group algebra
`kH_ψ` of an ordinary 2-cocycle). -/
theorem mul_assoc_of_trivial (T : TwistedGroupAlgebraObject k (1 : G × G × G → kˣ))
    (a b c : T.H) :
    T.mul (T.mul (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1) =
      T.mul (Finsupp.single a 1) (T.mul (Finsupp.single b 1) (Finsupp.single c 1)) := by
  simpa using T.mul_mul_single a b c

end TwistedGroupAlgebraObject

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction _root_.CategoryTheory.MonObj Limits

open scoped RightMod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- `M ⊗_A A ≅ M` for the regular left module `A`. -/
theorem RightMod.relTensor_regular [HasCoequalizers C] (M : RightMod C A) :
    Nonempty (M.relTensor (Mod.regular A) ≅ M.X) := by
  show Nonempty (coequalizer (M.act ▷ A) ((α_ M.X A A).hom ≫ M.X ◁ μ) ≅ M.X)
  have w : M.act ▷ A ≫ M.act = ((α_ M.X A A).hom ≫ M.X ◁ μ) ≫ M.act := by simp
  refine ⟨{ hom := coequalizer.desc M.act w
            inv := (ρ_ M.X).inv ≫ M.X ◁ η ≫ coequalizer.π _ _
            hom_inv_id := ?_
            inv_hom_id := by simp }⟩
  apply coequalizer.hom_ext
  rw [coequalizer.π_desc_assoc, Category.comp_id, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, coequalizer.condition]
  calc _ = ((ρ_ _).inv ≫ (α_ M.X A (𝟙_ C)).hom ≫ M.X ◁ (A ◁ η ≫ μ)) ≫ coequalizer.π _ _ := by
        monoidal
    _ = _ := by rw [MonObj.mul_one]; monoidal

/-- `A ⊗_A N ≅ N` for the regular right module `(A, μ)` and any left module `N`. -/
theorem RightMod.regular_relTensor [HasCoequalizers C] (N : Mod C A) :
    Nonempty (RightMod.relTensor (A := A)
      { X := A
        mod := { smul := μ, one_smul := MonObj.mul_one A, mul_smul := MonObj.mul_assoc_flip A } }
      N ≅ N.X) := by
  show Nonempty (coequalizer (μ ▷ N.X) ((α_ A A N.X).hom ≫ A ◁ ModObj.smul (M := A) (X := N.X))
    ≅ N.X)
  have w : μ ▷ N.X ≫ ModObj.smul (M := A) (X := N.X) =
      ((α_ A A N.X).hom ≫ A ◁ ModObj.smul (M := A) (X := N.X)) ≫ ModObj.smul (M := A) := by
    simp
  refine ⟨{ hom := coequalizer.desc (ModObj.smul (M := A) (X := N.X)) w
            inv := (λ_ N.X).inv ≫ η ▷ N.X ≫ coequalizer.π _ _
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · apply coequalizer.hom_ext
    rw [coequalizer.π_desc_assoc, Category.comp_id, leftUnitor_inv_naturality_assoc,
      whisker_exchange_assoc]
    calc _ = ((λ_ _).inv ≫ (α_ (𝟙_ C) A N.X).inv ≫ (η ▷ A) ▷ N.X) ≫
          ((α_ A A N.X).hom ≫ A ◁ ModObj.smul (M := A) (X := N.X)) ≫ coequalizer.π _ _ := by
          monoidal
      _ = ((λ_ _).inv ≫ (α_ (𝟙_ C) A N.X).inv ≫ (η ▷ A ≫ μ) ▷ N.X) ≫ coequalizer.π _ _ := by
          rw [← coequalizer.condition, comp_whiskerRight]; simp only [Category.assoc]
      _ = _ := by rw [MonObj.one_mul]; monoidal
  · simp

/-- If `𝟙` is projective (e.g. `C` semisimple), every module over an exact algebra is projective. -/
theorem MonObj.IsExact.projective_of_projective_unit (hA : MonObj.IsExact A)
    [Projective (𝟙_ C)] (M : RightMod C A) : Projective M :=
  Projective.of_iso (λₗ M) (hA (𝟙_ C) M)

/-- A right module over the unit algebra `𝟙` acts by the right unitor. -/
theorem RightMod.act_eq_rightUnitor (M : RightMod C (𝟙_ C)) : M.act = (ρ_ M.X).hom := by
  simpa using RightMod.one_act M

/-- An epimorphism of right `𝟙`-modules is an epimorphism of `C`. -/
theorem RightMod.epi_hom_of_unit {E X : RightMod C (𝟙_ C)} (e : E ⟶ X) [Epi e] : Epi e.hom := by
  constructor
  intro Z u v h
  let Zm : RightMod C (𝟙_ C) :=
    { X := Z
      mod :=
        { smul := (ρ_ Z).hom
          one_smul := show Z ◁ η[𝟙_ C] ≫ (ρ_ Z).hom = (ρ_ Z).hom by simp
          mul_smul := show Z ◁ μ[𝟙_ C] ≫ (ρ_ Z).hom =
              (α_ Z (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ Z).hom ▷ 𝟙_ C ≫ (ρ_ Z).hom by
            simp; monoidal } }
  let u' : X ⟶ Zm := RightMod.homMk (N := Zm) u (by
      rw [RightMod.act_eq_rightUnitor, RightMod.act_eq_rightUnitor]
      exact (rightUnitor_naturality u).symm)
  let v' : X ⟶ Zm := RightMod.homMk (N := Zm) v (by
      rw [RightMod.act_eq_rightUnitor, RightMod.act_eq_rightUnitor]
      exact (rightUnitor_naturality v).symm)
  have key : u' = v' := (cancel_epi e).1 (Mod.hom_ext _ _ (by simpa [u', v'] using h))
  simpa [u', v'] using congrArg Mod.Hom.hom key

/-- The unit algebra is exact when `P ⊗ X` is projective for every projective `P`. -/
theorem MonObj.isExact_unit_of_projective_tensor
    (h : ∀ (P X : C) [Projective P], Projective (P ⊗ X)) : MonObj.IsExact (𝟙_ C) := by
  intro P _ M
  have : Projective (P ⊗ M.X) := h P M.X
  refine ⟨fun {E X} f e _ => ?_⟩
  have := RightMod.epi_hom_of_unit e
  refine ⟨RightMod.homMk (Projective.factorThru (f.hom : P ⊗ M.X ⟶ X.X) e.hom) ?_,
    Mod.hom_ext _ _ ?_⟩
  · rw [RightMod.act_eq_rightUnitor, RightMod.act_eq_rightUnitor]
    exact (rightUnitor_naturality _).symm
  · simp

/-- The unit algebra `k` of `Vec_k = ModuleCat k` is exact: `Mod_{Vec_k}(k) ≃ Vec_k` and every
`k`-module is projective. -/
theorem MonObj.isExact_unit_moduleCat (k : Type u₁) [Field k] :
    MonObj.IsExact (𝟙_ (ModuleCat.{u₁} k)) :=
  MonObj.isExact_unit_of_projective_tensor fun _ _ _ => inferInstance

/-- Exactness is a Morita invariant (EGNO, after Definition 7.8.20): a `C`-module equivalence
`F : Mod_C(A) ≌ Mod_C(B)` carries `P ⊙ₗ M` to `P ⊙ₗ F(M)` and preserves projectives. -/
theorem MonObj.IsMoritaEquivalent.isExact {B : C} [MonObj B]
    (h : MonObj.IsMoritaEquivalent A B) (hA : MonObj.IsExact A) : MonObj.IsExact B := by
  obtain ⟨F, hF, ⟨L⟩⟩ := h
  intro P _ N
  have hM : Projective (F.obj (P ⊙ₗ F.objPreimage N)) :=
    (F.asEquivalence.map_projective_iff _).2 (hA P _)
  exact Projective.of_iso ((Functor.LeftLinear.μₗIso F P (F.objPreimage N)).symm ≪≫
    (MonoidalLeftAction.actionLeft (RightMod C B) P).mapIso (F.objObjPreimageIso N)) hM

/-- The identity functor of a left `C`-module category is a module functor. -/
abbrev MonObj.moritaIdLeftLinear (D : Type*) [Category D] [MonoidalLeftAction C D] : (𝟭 D).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.comp_id _
  δₗ_comp_μₗ _ _ := Category.comp_id _

/-- Morita equivalence is reflexive. -/
theorem MonObj.isMoritaEquivalent_refl : MonObj.IsMoritaEquivalent A A :=
  ⟨𝟭 _, inferInstance, ⟨MonObj.moritaIdLeftLinear _⟩⟩

end CategoryTheory

namespace Bialgebra

namespace ModuleAlgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The group `A ≃ₐ[R] A` acting on `A` as `R`-linear endomorphisms. -/
def autToEnd : (A ≃ₐ[R] A) →* Module.End R A where
  toFun σ := σ.toAlgHom.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `A` with the action of the group bialgebra `R[Aut_R(A)]` by automorphisms, an
`R[Aut_R(A)]`-module algebra (an algebra in `Rep(Aut_R(A))`). -/
noncomputable def ofAut : ModuleAlgebra R (MonoidAlgebra R (A ≃ₐ[R] A)) A where
  act := MonoidAlgebra.lift R (Module.End R A) (A ≃ₐ[R] A) (autToEnd R A)
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, LinearMap.add_apply, hf, hg, map_add, _root_.TensorProduct.add_tmul, map_add,
        map_add, map_add]
    | single σ r =>
      simp [MonoidAlgebra.lift_single, _root_.TensorProduct.tensorTensorTensorComm_tmul, autToEnd]
  act_one h := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, map_add, add_smul]
    | single σ r => simp [MonoidAlgebra.lift_single, autToEnd]

/-- The Galois group `Gal(ℂ/ℝ) = {id, conj}` acting on `ℂ` by automorphisms: `ℂ` is a module
algebra over the group bialgebra `ℝ[Gal(ℂ/ℝ)]`, an algebra in `Rep(Gal(ℂ/ℝ))`
(EGNO, Example 7.8.3(6)). -/
noncomputable def galoisComplex : ModuleAlgebra ℝ (MonoidAlgebra ℝ (ℂ ≃ₐ[ℝ] ℂ)) ℂ :=
  ofAut ℝ ℂ

/-- The action of `galoisComplex` is not trivial: complex conjugation sends `i` to `-i`. -/
theorem galoisComplex_conj_I :
    galoisComplex.act (MonoidAlgebra.single Complex.conjAe 1) Complex.I = -Complex.I := by
  simp [galoisComplex, ofAut, MonoidAlgebra.lift_single, autToEnd]

section MoreTests

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]

/-- A primitive element `x` (`Δ x = x ⊗ 1 + 1 ⊗ x`) acts on a module algebra by a derivation:
`x·(ab) = (x·a) b + a (x·b)`. -/
theorem act_mul_of_primitive (M : ModuleAlgebra R H A) {x : H}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ 1 + 1 ⊗ₜ x) (a b : A) :
    M.act x (a * b) = M.act x a * b + a * M.act x b := by
  rw [M.act_mul, hx]
  simp [_root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.add_tmul]

/-- A group-like element with `ε(g) = 1` fixes the unit of a module algebra. -/
theorem act_one_of_counit_eq_one (M : ModuleAlgebra R H A) {g : H}
    (hg : Coalgebra.counit (R := R) g = 1) : M.act g 1 = 1 := by
  rw [M.act_one, hg, one_smul]

/-- Not every module structure is a module algebra: over the group algebra of the group of order
two, no module algebra structure on `ℚ × ℚ` lets the generator act by `(a, b) ↦ (a, -b)`, because
that map moves the unit. -/
theorem not_exists_act_single_eq_neg_snd :
    ¬ ∃ M : ModuleAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (ℚ × ℚ),
      ∀ p : ℚ × ℚ, M.act (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) p = (p.1, -p.2) := by
  rintro ⟨M, hM⟩
  have h1 := M.act_one (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
  rw [hM] at h1
  simp [Prod.ext_iff] at h1
  norm_num at h1

/-- Fixing the unit is not enough either: the involution `(a, b) ↦ (2 b - a, b)` of `ℚ × ℚ` fixes
`(1, 1)` but is not multiplicative, so it is not the action of the generator in any module algebra
structure over the group algebra of the group of order two. -/
theorem not_exists_act_single_eq_reflection :
    ¬ ∃ M : ModuleAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (ℚ × ℚ),
      ∀ p : ℚ × ℚ,
        M.act (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) p = (2 * p.2 - p.1, p.2) := by
  rintro ⟨M, hM⟩
  have h1 := M.act_mul_of_grouplike
    (g := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ)) (by simp) (1, 0) (1, 0)
  rw [hM, hM] at h1
  simp [Prod.ext_iff] at h1
  norm_num at h1

/-- In the Galois example complex conjugation is multiplicative and fixes `1`, as the laws for a
group-like element demand, and the element `id + conj` of the group algebra sends `z` to twice
its real part. -/
theorem galoisComplex_one_add_conj (z : ℂ) :
    galoisComplex.act (MonoidAlgebra.single 1 1 + MonoidAlgebra.single Complex.conjAe 1) z =
      2 * (z.re : ℂ) := by
  simp [galoisComplex, ofAut, MonoidAlgebra.lift_single, autToEnd, Complex.ext_iff]
  ring

end MoreTests

section SkewTests

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]

/-- The order of the two legs of `Δ` matters: a skew-primitive element `x`, with
`Δ x = x ⊗ 1 + g ⊗ x`, acts by `x·(ab) = (x·a) b + (g·a)(x·b)`; the first leg acts on the first
factor. With the legs exchanged the second summand would read `(x·a)(g·b)` instead. -/
theorem act_mul_of_skewPrimitive (M : ModuleAlgebra R H A) {x g : H}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ 1 + g ⊗ₜ x) (a b : A) :
    M.act x (a * b) = M.act x a * b + M.act g a * M.act x b := by
  rw [M.act_mul, hx]
  simp [_root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.add_tmul]

/-- In general, for `Δ h = Σᵢ lᵢ ⊗ rᵢ`, the left legs act on the left factor:
`h·(ab) = Σᵢ (lᵢ·a)(rᵢ·b)`. -/
theorem act_mul_of_comul_eq_sum (M : ModuleAlgebra R H A) {ι : Type*} (s : Finset ι)
    (l r : ι → H) {h : H} (hΔ : Coalgebra.comul (R := R) h = ∑ i ∈ s, l i ⊗ₜ r i) (a b : A) :
    M.act h (a * b) = ∑ i ∈ s, M.act (l i) a * M.act (r i) b := by
  rw [M.act_mul, hΔ]
  simp [_root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.sum_tmul]

end SkewTests

end ModuleAlgebra

namespace ComoduleAlgebra

/-- The group bialgebra `ℚ[ℤ/2]` coacting on itself by its comultiplication `Δ`, the regular
`ℚ[ℤ/2]`-comodule algebra (EGNO, Example 7.8.3(5)). -/
noncomputable def regularZModTwo :
    ComoduleAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
      (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) where
  coact := comulAlgHom ℚ _
  coassoc := by simp only [toLinearMap_comulAlgHom]; exact Coalgebra.coassoc
  counit_coact := by
    simp only [toLinearMap_comulAlgHom]
    rw [Coalgebra.rTensor_counit_comp_comul]
    ext x; simp

/-- The coaction of `regularZModTwo` is not trivial: `ρ(δ_g) = δ_g ⊗ δ_g`. -/
theorem regularZModTwo_coact_single (g : Multiplicative (ZMod 2)) :
    regularZModTwo.coact (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g 1 := by
  simp [regularZModTwo]

/-- The element `(1 + g) / 2` of the group algebra `ℚ[ℤ/2]`: its counit is `1`, and it is not
group-like. -/
noncomputable def halfSum : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  MonoidAlgebra.single 1 (1 / 2) + MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 / 2)

/-- The coefficient of the unit element, a linear form on the group algebra `ℚ[ℤ/2]`. -/
noncomputable def coeffOne : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ :=
  Finsupp.lapply (1 : Multiplicative (ZMod 2)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

lemma coeffOne_single_one (a : ℚ) : coeffOne (MonoidAlgebra.single 1 a) = a := by
  simp [coeffOne]

lemma coeffOne_single_ofAdd_one (a : ℚ) :
    coeffOne (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) a) = 0 := by
  simp [coeffOne]

lemma coeffOne_halfSum : coeffOne halfSum = 1 / 2 := by
  rw [halfSum, map_add, coeffOne_single_one, coeffOne_single_ofAdd_one, add_zero]

lemma comul_halfSum : Coalgebra.comul (R := ℚ) halfSum =
    MonoidAlgebra.single 1 1 ⊗ₜ[ℚ] MonoidAlgebra.single 1 (1 / 2) +
      MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 ⊗ₜ[ℚ]
        MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 / 2) := by
  simp [halfSum]

/-- The linear form on `ℚ[ℤ/2] ⊗ (ℚ[ℤ/2] ⊗ ℚ[X])` that reads off the coefficient of
`1 ⊗ 1 ⊗ X`. -/
noncomputable def coeffOneOneX : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ⊗[ℚ]
    (MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ⊗[ℚ] Polynomial ℚ) →ₗ[ℚ] ℚ :=
  (_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    _root_.TensorProduct.map coeffOne
      ((_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
        _root_.TensorProduct.map coeffOne (Polynomial.lcoeff ℚ 1))

lemma coeffOneOneX_tmul (a b : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (p : Polynomial ℚ) :
    coeffOneOneX (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] p)) = coeffOne a * (coeffOne b * p.coeff 1) := by
  simp [coeffOneOneX]

/-- A coaction that is not coassociative gives no comodule algebra: no `ℚ[ℤ/2]`-comodule algebra
structure on `ℚ[X]` has `ρ(X) = (1 + g) / 2 ⊗ X`, although `X ↦ (1 + g) / 2 ⊗ X` extends to a
counital algebra map, because `(1 + g) / 2` is not group-like. -/
theorem not_exists_coact_X_eq_halfSum_tmul_X :
    ¬ ∃ M : ComoduleAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (Polynomial ℚ),
      M.coact Polynomial.X = halfSum ⊗ₜ[ℚ] Polynomial.X := by
  rintro ⟨M, hM⟩
  have h3 := congrArg coeffOneOneX (M.assoc_comul_tmul_of_coact_eq Polynomial.X halfSum hM)
  rw [comul_halfSum, _root_.TensorProduct.add_tmul, map_add, _root_.TensorProduct.assoc_tmul,
    _root_.TensorProduct.assoc_tmul, map_add, coeffOneOneX_tmul, coeffOneOneX_tmul,
    coeffOneOneX_tmul, coeffOne_halfSum, coeffOne_single_one, coeffOne_single_one,
    coeffOne_single_ofAdd_one, Polynomial.coeff_X_one] at h3
  norm_num at h3

section Laws

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]

/-- The coaction respects products: if `ρ(a) = g ⊗ a` and `ρ(b) = h ⊗ b`, then
`ρ(a b) = g h ⊗ a b`. -/
theorem coact_mul_of_coact_eq (M : ComoduleAlgebra R H A) {a b : A} {g h : H}
    (ha : M.coact a = g ⊗ₜ[R] a) (hb : M.coact b = h ⊗ₜ[R] b) :
    M.coact (a * b) = (g * h) ⊗ₜ[R] (a * b) := by
  rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul]

/-- The coaction respects the unit: `ρ(1) = 1 ⊗ 1`. -/
theorem coact_one (M : ComoduleAlgebra R H A) : M.coact 1 = (1 : H) ⊗ₜ[R] (1 : A) := by
  rw [map_one, Algebra.TensorProduct.one_def]

/-- The counit law at work: if `ρ(a) = h ⊗ a`, then `ε(h) a = a`. -/
theorem counit_smul_of_coact_eq (M : ComoduleAlgebra R H A) {a : A} {h : H}
    (ha : M.coact a = h ⊗ₜ[R] a) : Coalgebra.counit (R := R) h • a = a := by
  have h1 := LinearMap.congr_fun M.counit_coact a
  simpa [ha] using h1

/-- The unit map `R → A` is a map of comodules, for the trivial coaction `r ↦ 1 ⊗ r` on `R`:
`ρ(r 1) = 1 ⊗ r 1`. -/
theorem coact_algebraMap (M : ComoduleAlgebra R H A) (r : R) :
    M.coact (algebraMap R A r) = (1 : H) ⊗ₜ[R] algebraMap R A r := by
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply']

/-- The multiplication `A ⊗ A → A` is a map of comodules, where `H` coacts on `A ⊗ A` through its
product: `ρ ∘ m = (m_H ⊗ m) ∘ (id ⊗ flip ⊗ id) ∘ (ρ ⊗ ρ)`.  With `coact_algebraMap` this is the
definition of a comodule algebra as an algebra among the `H`-comodules. -/
theorem coact_comp_mul' (M : ComoduleAlgebra R H A) :
    M.coact.toLinearMap ∘ₗ LinearMap.mul' R A =
      _root_.TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R A) ∘ₗ
        (_root_.TensorProduct.tensorTensorTensorComm R H A H A).toLinearMap ∘ₗ
          _root_.TensorProduct.map M.coact.toLinearMap M.coact.toLinearMap := by
  have key : ∀ x y : H ⊗[R] A, x * y =
      _root_.TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R A)
        (_root_.TensorProduct.tensorTensorTensorComm R H A H A (x ⊗ₜ[R] y)) := by
    intro x y
    induction x using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul h a =>
      induction y using _root_.TensorProduct.induction_on with
      | zero => simp
      | tmul h' a' => simp
      | add y y' hy hy' => simp [mul_add, tmul_add, hy, hy']
    | add x x' hx hx' => simp [add_mul, add_tmul, hx, hx']
  apply _root_.TensorProduct.ext'
  intro a b
  simp [key]

end Laws

/-- The linear form on `ℚ[ℤ/2] ⊗ ℚ[X]` that reads off the coefficient of `1 ⊗ X ^ 2`. -/
noncomputable def coeffOneXSq :
    MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ⊗[ℚ] Polynomial ℚ →ₗ[ℚ] ℚ :=
  (_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    _root_.TensorProduct.map coeffOne (Polynomial.lcoeff ℚ 2)

lemma coeffOneXSq_tmul (a : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (p : Polynomial ℚ) :
    coeffOneXSq (a ⊗ₜ[ℚ] p) = coeffOne a * p.coeff 2 := by
  simp [coeffOneXSq]

/-- A coaction that is not multiplicative gives no comodule algebra.  Let `g` generate `ℤ/2`.
The linear map `ℚ[X] → ℚ[ℤ/2] ⊗ ℚ[X]` with `1 ↦ 1 ⊗ 1` and `X ^ n ↦ g ⊗ X ^ n` for `n ≥ 1` is
coassociative and counital, since `g` is group-like with `ε(g) = 1`: it is the comodule in which
every positive power of `X` is odd.  No comodule algebra has these values on `X` and `X ^ 2`,
because `ρ(X ^ 2) = ρ(X) ^ 2 = g ^ 2 ⊗ X ^ 2 = 1 ⊗ X ^ 2`. -/
theorem not_exists_coact_X_and_X_sq_eq_single_tmul :
    ¬ ∃ M : ComoduleAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (Polynomial ℚ),
      M.coact Polynomial.X = MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 ⊗ₜ[ℚ] Polynomial.X ∧
        M.coact (Polynomial.X ^ 2) =
          MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 ⊗ₜ[ℚ] (Polynomial.X ^ 2) := by
  rintro ⟨M, hX, hX2⟩
  have h1 := M.coact_mul_of_coact_eq hX hX
  rw [← pow_two, hX2] at h1
  have h2 := congrArg coeffOneXSq h1
  rw [coeffOneXSq_tmul, coeffOneXSq_tmul, coeffOne_single_ofAdd_one, MonoidAlgebra.single_mul_single,
    ← ofAdd_add] at h2
  have h3 : ((1 : ZMod 2) + 1) = 0 := by decide
  rw [h3, ofAdd_zero, coeffOne_single_one] at h2
  simp at h2

/-- The unit is coinvariant, so the algebra `ℚ` has only one structure of `ℚ[ℤ/2]`-comodule
algebra, the trivial coaction.  As a comodule it has a second structure, the odd line
`r ↦ g ⊗ r`, which respects neither the unit nor products. -/
theorem subsingleton_rat :
    Subsingleton (ComoduleAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ℚ) := by
  refine ⟨fun M M' => ?_⟩
  have h : M.coact = M'.coact :=
    AlgHom.ext fun r => by
      have h1 := M.coact.commutes r
      have h2 := M'.coact.commutes r
      rw [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
      rw [h1, h2]
  cases M
  cases M'
  cases h
  rfl

/-- A coaction that is not counital gives no comodule algebra: `p ↦ p(0) (1 ⊗ 1)` is an algebra
map `ℚ[X] → ℚ[ℤ/2] ⊗ ℚ[X]` and it is coassociative, but it sends `X` to `0`, whereas
`(ε ⊗ id)(ρ(X)) = X`. -/
theorem not_exists_coact_X_eq_zero :
    ¬ ∃ M : ComoduleAlgebra ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (Polynomial ℚ),
      M.coact Polynomial.X = 0 := by
  rintro ⟨M, hM⟩
  have h1 := LinearMap.congr_fun M.counit_coact Polynomial.X
  simp [hM] at h1
  exact Polynomial.X_ne_zero h1.symm

open Hopf in
/-- The coaction is on the left.  Sweedler's four-dimensional Hopf algebra `H₄` over `ℚ`, which is
not cocommutative, coacts on itself by its comultiplication, and this regular coaction has
`ρ(x) = x ⊗ g + 1 ⊗ x` and `ρ(g) = g ⊗ g`, with the coacting copy of `H₄` in the first factor. -/
theorem exists_coact_sweedler :
    ∃ M : ComoduleAlgebra ℚ (Sweedler ℚ) (Sweedler ℚ),
      M.coact Sweedler.x = Sweedler.x ⊗ₜ[ℚ] Sweedler.g + (1 : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.x ∧
        M.coact Sweedler.g = Sweedler.g ⊗ₜ[ℚ] Sweedler.g := by
  obtain ⟨M, hM⟩ := ComoduleAlgebra.exists_regular ℚ (Sweedler ℚ)
  exact ⟨M, by simp [hM], by simp [hM]⟩

open Hopf in
/-- The linear form on `H₄ ⊗ (H₄ ⊗ H₄)` that sends `a ⊗ (b ⊗ c)` to the product of the
coordinates of `a` along `x`, of `b` along `g` and of `c` along `1`. -/
noncomputable def coeffXGOne : Sweedler ℚ ⊗[ℚ] (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) →ₗ[ℚ] ℚ :=
  (_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    _root_.TensorProduct.map Sweedler.coeffXLin
      (Sweedler.tensorCoeff Sweedler.coeffGLin Sweedler.coeffOneLin)

open Hopf in
lemma coeffXGOne_tmul (a b c : Sweedler ℚ) :
    coeffXGOne (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c)) = a.coeffX * (b.coeffG * c.coeffOne) := by
  simp [coeffXGOne]

open Hopf in
/-- The side matters: the flipped comultiplication `x ↦ g ⊗ x + x ⊗ 1`, `g ↦ g ⊗ g` of `H₄`, a
right coaction written on the left, is the coaction of no `H₄`-comodule algebra on `H₄`:
`(Δ ⊗ id)(ρ(x))` contains `x ⊗ g ⊗ 1`, and `(id ⊗ ρ)(ρ(x))` does not. -/
theorem not_exists_coact_x_eq_flip :
    ¬ ∃ M : ComoduleAlgebra ℚ (Sweedler ℚ) (Sweedler ℚ),
      M.coact Sweedler.x = Sweedler.g ⊗ₜ[ℚ] Sweedler.x + Sweedler.x ⊗ₜ[ℚ] (1 : Sweedler ℚ) ∧
        M.coact Sweedler.g = Sweedler.g ⊗ₜ[ℚ] Sweedler.g := by
  rintro ⟨M, hx, hg⟩
  have h1 := LinearMap.congr_fun M.coassoc Sweedler.x
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    AlgHom.toLinearMap_apply, hx, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    Sweedler.comul_g, Sweedler.comul_x, _root_.TensorProduct.add_tmul,
    _root_.TensorProduct.assoc_tmul, M.coact_one, _root_.TensorProduct.tmul_add] at h1
  have h2 := congrArg coeffXGOne h1
  simp [coeffXGOne_tmul] at h2

end ComoduleAlgebra

end Bialgebra

namespace TwistedGroupAlgebraObject

/-- The Klein four-group `ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

/-- The bicharacter `ψ(a, b) = (-1)^{a₁ b₂}` on `ℤ/2 × ℤ/2`, with values in `ℤˣ`. -/
def kleinSign (a b : Klein) : ℤˣ :=
  if (Multiplicative.toAdd a).1 * (Multiplicative.toAdd b).2 = 1 then -1 else 1

/-- `kleinSign` is a 2-cocycle. -/
theorem kleinSign_cocycle (a b c : Klein) :
    kleinSign a b * kleinSign (a * b) c = kleinSign b c * kleinSign a (b * c) := by
  revert a b c; decide

/-- The twisted group algebra `ℚ[ℤ/2 × ℤ/2]_ψ` in `Vec_G^ω` for `G = ℤ/2 × ℤ/2`, `ω = 1`,
`H = G` and `ψ(a, b) = (-1)^{a₁ b₂}`: generators `x, y` with `x² = y² = 1`, `xy = -yx`, the
matrix algebra `M₂(ℚ)` (EGNO, Example 7.8.3(4); Example 7.4.9). -/
def klein : TwistedGroupAlgebraObject ℚ (1 : Klein × Klein × Klein → ℚˣ) where
  H := ⊤
  ψ p := Units.map (Int.castRingHom ℚ).toMonoidHom (kleinSign p.1 p.2)
  mul_assoc' a b c := by
    simp only [Pi.one_apply, one_mul, ← map_mul, Subgroup.coe_mul]
    rw [kleinSign_cocycle]

/-- `klein` is not commutative: `ψ(x, y) = -ψ(y, x)`, so `δ_x δ_y = -δ_y δ_x` for
`x = (1, 0)`, `y = (0, 1)`. -/
theorem klein_anticommute :
    klein.ψ (⟨Multiplicative.ofAdd (1, 0), trivial⟩, ⟨Multiplicative.ofAdd (0, 1), trivial⟩) =
      -klein.ψ (⟨Multiplicative.ofAdd (0, 1), trivial⟩, ⟨Multiplicative.ofAdd (1, 0), trivial⟩) :=
  by ext; simp [klein, kleinSign]

end TwistedGroupAlgebraObject

