import Canon.AlgebraicGeometry.DModule.DeRhamStack
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Circle
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Components
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.FatPoint
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.FiniteGroup
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Generated
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.LocallyConstant
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.SignModule
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.StructureModule
import Canon.Lemmas.ComplementaryLemmas.HolonomicParts.Parts
import Canon.Lemmas.ComplementaryLemmas.HolonomicParts.PointAndLine
import Canon.Lemmas.ComplementaryLemmas.RegularLisse.Exponential
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct
open ZeroObject

namespace AlgebraicGeometry.DeRhamStackSanity

/-- `S_red` is a reduced scheme. -/
theorem isReduced_reduction (S : AffineScheme.{u}) :
    IsReduced (AffineScheme.reduction.obj S).obj := by
  have : _root_.IsReduced (CommRingCat.of
      ((AffineScheme.equivCommRingCat.functor.obj S).unop ⧸
        nilradical (AffineScheme.equivCommRingCat.functor.obj S).unop)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  exact (inferInstance : IsReduced (Spec (CommRingCat.of
    ((AffineScheme.equivCommRingCat.functor.obj S).unop ⧸
      nilradical (AffineScheme.equivCommRingCat.functor.obj S).unop))))

/-- `Prestack.deRham` with values in types is the library's `AffineScheme.deRham`. -/
theorem deRham_type_obj_eq (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    (Prestack.deRham (Type u)).obj Y = AffineScheme.deRham Y :=
  rfl

/-- `Prestack.toDeRham` with values in types is the library's `AffineScheme.toDeRham`. -/
theorem toDeRham_type_app_eq (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    (Prestack.toDeRham (Type u)).app Y = AffineScheme.toDeRham Y := by
  ext S y
  exact Functor.map_comp_apply Y _ _ y

/-- For a reduced affine `S`, `Y(S) → Y_dR(S)` is a bijection (`S_red = S`). -/
theorem toDeRham_bijective_of_isReduced (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) (S : AffineScheme.{u})
    [_root_.IsReduced (AffineScheme.Γ.obj (op S))] :
    Function.Bijective (((Prestack.toDeRham (Type u)).app Y).app (op S)) := by
  have : _root_.IsReduced (AffineScheme.equivCommRingCat.functor.obj S).unop :=
    ‹_root_.IsReduced (AffineScheme.Γ.obj (op S))›
  have hb : Function.Bijective
      (Ideal.Quotient.mk (nilradical (AffineScheme.equivCommRingCat.functor.obj S).unop)) := by
    refine ⟨fun x y hxy => ?_, Ideal.Quotient.mk_surjective⟩
    rw [Ideal.Quotient.eq, mem_nilradical] at hxy
    exact sub_eq_zero.1 (IsReduced.eq_zero _ hxy)
  have : IsIso (CommRingCat.toReduction.app (AffineScheme.equivCommRingCat.functor.obj S).unop) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have : IsIso (AffineScheme.fromReduction.app S) := by
    change IsIso (AffineScheme.equivCommRingCat.inverse.map (CommRingCat.toReduction.app
      (AffineScheme.equivCommRingCat.functor.obj S).unop).op ≫
        AffineScheme.equivCommRingCat.unitIso.inv.app S)
    infer_instance
  exact (isIso_iff_bijective _).1
    (inferInstanceAs (IsIso (Y.map (AffineScheme.fromReduction.app S).op)))

/-- The affine line `𝔸¹ : S ↦ Γ(S)`. -/
abbrev affineLine : AffineScheme.{0}ᵒᵖ ⥤ Type := AffineScheme.Γ ⋙ forget CommRingCat

/-- `Spec ℤ/4`, a non-reduced affine scheme. -/
abbrev specZModFour : AffineScheme.{0} := AffineScheme.of (Spec (CommRingCat.of (ZMod 4)))

/-- `𝔸¹(Spec ℤ/4) → 𝔸¹_dR(Spec ℤ/4)` is not injective: the nilpotent `2` dies in `𝔸¹_dR`. -/
theorem toDeRham_affineLine_not_injective :
    ¬ Function.Injective (((Prestack.toDeRham Type).app affineLine).app (op specZModFour)) := by
  intro hinj
  let e := Scheme.ΓSpecIso (CommRingCat.of (ZMod 4))
  let p := (AffineScheme.Γ.map (AffineScheme.fromReduction.app specZModFour).op).hom
  let ε : Γ(Spec (CommRingCat.of (ZMod 4)), ⊤) := e.inv.hom (2 : ZMod 4)
  have hp : ∀ x : Γ(Spec (CommRingCat.of (ZMod 4)), ⊤),
      ((Prestack.toDeRham Type).app affineLine).app (op specZModFour) x = p x := fun _ => rfl
  have hε : ε ≠ 0 := by
    intro h
    have h2 := congrArg (fun g : CommRingCat.of (ZMod 4) ⟶ CommRingCat.of (ZMod 4) =>
      g.hom (2 : ZMod 4)) e.inv_hom_id
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
      RingHom.id_apply] at h2
    rw [show e.inv.hom (2 : ZMod 4) = 0 from h, map_zero] at h2
    exact absurd h2 (by decide)
  have hred : _root_.IsReduced
      (AffineScheme.Γ.obj (op (AffineScheme.reduction.obj specZModFour))) :=
    @IsReduced.component_reduced (AffineScheme.reduction.obj specZModFour).obj
      (isReduced_reduction _) ⊤
  have hnil : IsNilpotent ε :=
    ⟨2, by rw [← map_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, map_zero]⟩
  have hpε : p ε = 0 := IsReduced.eq_zero _ (hnil.map p)
  exact hε (hinj ((hp ε).trans (hpε.trans ((map_zero p).symm.trans (hp 0).symm))))

section CartesianDModule

variable {k : Type u} [CommRing k] {𝒞 : Type u} [Category.{u} 𝒞] {O : 𝒞ᵒᵖ ⥤ CommAlgCat.{u} k}

/-- Cartesian: if `M_S = 0` then `M_{S'} = 0` for every `S' → S` (`M_{S'} ≅ φ^* M_S`). -/
theorem subsingleton_obj_of_subsingleton (M : CartesianDModule O) {c c' : 𝒞} (f : c' ⟶ c)
    [Subsingleton (M.obj c)] : Subsingleton (M.obj c') := by
  have := M.isIso_transition f
  have h0 : ∀ z : (ModuleCat.balancedTensor (D := Algebra.diffOp k (O.obj (op c)))
      (E := Algebra.diffOp k (O.obj (op c'))) (Algebra.diffOpAlong (O.map f.op).hom)).obj (M.obj c),
        z = 0 := by
    intro z
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (ModuleCat.balancedRel
      (D := Algebra.diffOp k (O.obj (op c))) (E := Algebra.diffOp k (O.obj (op c')))
      (Algebra.diffOpAlong (O.map f.op).hom) (M.obj c)) z
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.Quotient.mk_zero _
    | tmul t m =>
      rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      exact Submodule.Quotient.mk_zero _
    | add x y hx hy =>
      rw [Submodule.Quotient.mk_add, hx, hy]
      exact add_zero _
  have : Subsingleton ((ModuleCat.balancedTensor (D := Algebra.diffOp k (O.obj (op c)))
      (E := Algebra.diffOp k (O.obj (op c'))) (Algebra.diffOpAlong (O.map f.op).hom)).obj
        (M.obj c)) :=
    ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  exact (asIso (M.transition f)).toLinearEquiv.symm.injective.subsingleton

/-- Restriction along an isomorphism of charts `S' ≅ S` is bijective, inverse to restriction
along the inverse. -/
theorem bijective_restrict_of_iso (M : CartesianDModule O) {c c' : 𝒞} (e : c' ≅ c) :
    Function.Bijective (M.restrict e.hom) := by
  have key : ∀ {a b : 𝒞} (i : b ≅ a) (m : M.obj a), M.restrict i.inv (M.restrict i.hom m) = m := by
    intro a b i m
    have h1 : M.restrict (i.inv ≫ i.hom) m = M.restrict i.inv (M.restrict i.hom m) :=
      M.transition_comp i.hom i.inv m
    have h2 : ∀ g : a ⟶ a, g = 𝟙 a → M.restrict g m = m := by
      rintro g rfl
      exact M.transition_id a m
    rw [← h1]
    exact h2 _ i.inv_hom_id
  exact Function.bijective_iff_has_inverse.2 ⟨M.restrict e.inv, key e, fun y => key e.symm y⟩

/-- A holonomic D-module on `Y` is coherent (sectionwise, holonomic `D_S`-modules are finitely
generated). -/
theorem isCoherent_of_isHolonomic (M : CartesianDModule O) (h : M.IsHolonomic) : M.IsCoherent :=
  h.1

/-- For an endomorphism `φ` of a D-module `M` on `Y`, `End_M` restricts `φ_S` to `φ_{S'}`:
`T ∘ φ^*(φ_S) ∘ T⁻¹ = φ_{S'}` (naturality of `φ`). -/
theorem endRestrict_app (M : CartesianDModule O) (φ : M ⟶ M) {c c' : 𝒞} (f : c' ⟶ c) :
    M.endRestrict f (CartesianDModule.Hom.app φ c).hom = (CartesianDModule.Hom.app φ c').hom := by
  have := M.isIso_transition f
  change (inv (M.transition f) ≫ (Algebra.inverseImage (O.map f.op).hom).map
    (CartesianDModule.Hom.app φ c) ≫ M.transition f).hom = _
  rw [CartesianDModule.Hom.naturality φ f, IsIso.inv_hom_id_assoc]

end CartesianDModule

section ConstChart

variable {k : Type u} [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
  (N : ModuleCat.{u} (Algebra.diffOp k A))

section Eval

variable {D E T N : Type u} [Ring D] [Ring E] [AddCommGroup T] [Module E T] [Module Dᵐᵒᵖ T]
  [SMulCommClass E Dᵐᵒᵖ T] [AddCommGroup N] [Module D N] [Module E N]
  (ev : T →+ N →+ N) (hE : ∀ (Q : E) t n, ev (Q • t) n = Q • ev t n)
  (hD : ∀ (R : D) t n, ev (MulOpposite.op R • t) n = ev t (R • n))

/-- `t ⊗ n ↦ ev t n` on `T ⊗_ℤ N`. -/
def evalAux : T ⊗[ℤ] N →ₗ[E] N :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun t => (ev t).toIntLinearMap
      map_add' := fun t t' => LinearMap.ext fun n => by
        change ev (t + t') n = ev t n + ev t' n
        rw [map_add, AddMonoidHom.add_apply]
      map_smul' := fun Q t => LinearMap.ext fun n => hE Q t n }

include hD in
/-- `t ⊗ n ↦ ev t n` on `T ⊗_D N`. -/
def evalQ : (T ⊗[ℤ] N ⧸ ModuleCat.balancedRel (D := D) (E := E) T N) →ₗ[E] N :=
  Submodule.liftQ _ (evalAux ev hE) <| Submodule.span_le.2 <| by
    rintro _ ⟨⟨R, t, n⟩, rfl⟩
    change evalAux ev hE _ = 0
    rw [map_sub]
    change ev (MulOpposite.op R • t) n - ev t (R • n) = 0
    rw [hD, sub_self]

end Eval

/-- `P ↦ (n ↦ P · n)` for `P ∈ D_{A → A} = D_A`. -/
def actAdd : Algebra.diffOpAlong (AlgHom.id k A) →+ N →+ N where
  toFun t := DistribSMul.toAddMonoidHom N (⟨t.1, t.2⟩ : Algebra.diffOp k A)
  map_zero' := AddMonoidHom.ext fun n => zero_smul (Algebra.diffOp k A) n
  map_add' t t' := AddMonoidHom.ext fun n =>
    add_smul (⟨t.1, t.2⟩ : Algebra.diffOp k A) ⟨t'.1, t'.2⟩ n

/-- `actAdd` is `D_A`-linear in the operator. -/
theorem actAdd_smul (Q : Algebra.diffOp k A) (t : Algebra.diffOpAlong (AlgHom.id k A)) (n : N) :
    actAdd A N (Q • t) n = Q • actAdd A N t n :=
  mul_smul Q (⟨t.1, t.2⟩ : Algebra.diffOp k A) n

/-- `P ⊗ n ↦ P · n`, the transition `id^* N → N`. -/
def actHom : (Algebra.inverseImage (AlgHom.id k A)).obj N ⟶ N :=
  ModuleCat.ofHom (evalQ (D := Algebra.diffOp k A) (actAdd A N) (actAdd_smul A N)
    (fun R t n => mul_smul (⟨t.1, t.2⟩ : Algebra.diffOp k A) R n))

/-- The class of `z` in `id^* N = D_A ⊗_{D_A} N`. -/
abbrev mkT (z : Algebra.diffOpAlong (AlgHom.id k A) ⊗[ℤ] N) :
    (Algebra.inverseImage (AlgHom.id k A)).obj N :=
  Submodule.Quotient.mk (p := ModuleCat.balancedRel (D := Algebra.diffOp k A)
    (E := Algebra.diffOp k A) (Algebra.diffOpAlong (AlgHom.id k A)) N) z

/-- `actHom` sends `1 ⊗ n` to `n`. -/
theorem actHom_pullbackUnit (n : N) :
    (actHom A N).hom (DModule.pullbackUnit (AlgHom.id k A) N n) = n := by
  change (⟨(Algebra.diffOpAlongUnit (AlgHom.id k A)).1, _⟩ : Algebra.diffOp k A) • n = n
  rw [show (⟨(Algebra.diffOpAlongUnit (AlgHom.id k A)).1, (Algebra.diffOpAlongUnit
    (AlgHom.id k A)).2⟩ : Algebra.diffOp k A) = 1 from Subtype.ext (LinearMap.ext fun _ => rfl),
    one_smul]

/-- `mkT` is additive. -/
theorem mkT_add (z z' : Algebra.diffOpAlong (AlgHom.id k A) ⊗[ℤ] N) :
    mkT A N (z + z') = mkT A N z + mkT A N z' :=
  Submodule.Quotient.mk_add _

/-- Every class in `id^* N` is `1 ⊗ (P · n)`. -/
theorem pullbackUnit_actHom_mkT (z : Algebra.diffOpAlong (AlgHom.id k A) ⊗[ℤ] N) :
    DModule.pullbackUnit (AlgHom.id k A) N ((actHom A N).hom (mkT A N z)) = mkT A N z := by
  induction z using TensorProduct.induction_on with
  | zero =>
    have h0 : mkT A N 0 = 0 := Submodule.Quotient.mk_zero _
    rw [h0, map_zero]
    show mkT A N (_ ⊗ₜ[ℤ] (0 : N)) = 0
    rw [TensorProduct.tmul_zero, h0]
  | tmul t n =>
    have h1 : (actHom A N).hom (mkT A N (t ⊗ₜ[ℤ] n)) = (⟨t.1, t.2⟩ : Algebra.diffOp k A) • n := rfl
    rw [h1]
    show mkT A N (Algebra.diffOpAlongUnit (AlgHom.id k A) ⊗ₜ[ℤ]
      ((⟨t.1, t.2⟩ : Algebra.diffOp k A) • n)) = mkT A N (t ⊗ₜ[ℤ] n)
    have ht : (MulOpposite.op (⟨t.1, t.2⟩ : Algebra.diffOp k A) •
        Algebra.diffOpAlongUnit (AlgHom.id k A)) = t := Subtype.ext (LinearMap.ext fun _ => rfl)
    have hb : mkT A N ((MulOpposite.op (⟨t.1, t.2⟩ : Algebra.diffOp k A) •
          Algebra.diffOpAlongUnit (AlgHom.id k A)) ⊗ₜ[ℤ] n) =
        mkT A N (Algebra.diffOpAlongUnit (AlgHom.id k A) ⊗ₜ[ℤ]
          ((⟨t.1, t.2⟩ : Algebra.diffOp k A) • n)) :=
      (Submodule.Quotient.eq _).2 (Submodule.subset_span
        ⟨(⟨t.1, t.2⟩, Algebra.diffOpAlongUnit (AlgHom.id k A), n), rfl⟩)
    rw [← hb, ht]
  | add x y hx hy =>
    rw [mkT_add, map_add]
    show mkT A N (_ ⊗ₜ[ℤ] (_ + _)) = _
    rw [TensorProduct.tmul_add, mkT_add]
    exact congrArg₂ (· + ·) hx hy

/-- Every class in `id^* N` is `1 ⊗ (P · n)`. -/
theorem pullbackUnit_actHom (x : (Algebra.inverseImage (AlgHom.id k A)).obj N) :
    DModule.pullbackUnit (AlgHom.id k A) N ((actHom A N).hom x) = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact pullbackUnit_actHom_mkT A N z

/-- The D-module `N` on any chart category whose charts are all `Spec A` with identity chart maps:
`M_S = N`, transitions `P ⊗ n ↦ P · n`. -/
def constChartModule (𝒞 : Type u) [Category.{u} 𝒞] :
    CartesianDModule ((Functor.const 𝒞ᵒᵖ).obj (CommAlgCat.of k A)) where
  obj _ := N
  transition _ := actHom A N
  isIso_transition _ := (ConcreteCategory.isIso_iff_bijective _).2
    ⟨fun x y h => (pullbackUnit_actHom A N x).symm.trans
      ((congrArg _ h).trans (pullbackUnit_actHom A N y)),
     fun n => ⟨_, actHom_pullbackUnit A N n⟩⟩
  transition_id _ m := actHom_pullbackUnit A N m
  transition_comp _ _ m := by
    change (actHom A N).hom (DModule.pullbackUnit (AlgHom.id k A) N m) =
      (actHom A N).hom (DModule.pullbackUnit (AlgHom.id k A) N
        ((actHom A N).hom (DModule.pullbackUnit (AlgHom.id k A) N m)))
    rw [actHom_pullbackUnit, actHom_pullbackUnit]

end ConstChart

/-- `D_ℚ` on the one-chart site `Spec ℚ` is a non-zero D-module: `1 ≠ 0` in `D_ℚ`. -/
theorem nontrivial_constChartModule_obj :
    Nontrivial ((constChartModule (k := ℚ) ℚ
      (ModuleCat.of (Algebra.diffOp ℚ ℚ) (Algebra.diffOp ℚ ℚ)) (Discrete PUnit.{1})).obj
        ⟨PUnit.unit⟩) :=
  inferInstanceAs (Nontrivial (Algebra.diffOp ℚ ℚ))

/-- A non-zero Cartesian D-module on the one-chart site `Spec ℚ`, built as a structure literal
inside the proposition: `D_ℚ` with transitions `P ⊗ n ↦ P · n`. -/
theorem exists_nontrivial_cartesianDModule :
    ∃ M : CartesianDModule ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj (CommAlgCat.of ℚ ℚ)),
      Nontrivial (M.obj ⟨PUnit.unit⟩) :=
  ⟨{ obj _ := ModuleCat.of (Algebra.diffOp ℚ ℚ) (Algebra.diffOp ℚ ℚ)
     transition _ := actHom ℚ _
     isIso_transition _ := (ConcreteCategory.isIso_iff_bijective _).2
       ⟨fun x y h => (pullbackUnit_actHom ℚ _ x).symm.trans
         ((congrArg _ h).trans (pullbackUnit_actHom ℚ _ y)),
        fun n => ⟨_, actHom_pullbackUnit ℚ _ n⟩⟩
     transition_id _ m := actHom_pullbackUnit ℚ _ m
     transition_comp _ _ m := by
       change (actHom ℚ _).hom (DModule.pullbackUnit (AlgHom.id ℚ ℚ) _ m) =
         (actHom ℚ _).hom (DModule.pullbackUnit (AlgHom.id ℚ ℚ) _
           ((actHom ℚ _).hom (DModule.pullbackUnit (AlgHom.id ℚ ℚ) _ m)))
       rw [actHom_pullbackUnit, actHom_pullbackUnit] },
   (inferInstance : Nontrivial (Algebra.diffOp ℚ ℚ))⟩

/-- The free `D_ℚ`-module of countable rank on the one-chart site `Spec ℚ` is not coherent. -/
theorem not_isCoherent_constChartModule_free :
    ¬ (constChartModule (k := ℚ) ℚ (ModuleCat.of (Algebra.diffOp ℚ ℚ) (ℕ →₀ Algebra.diffOp ℚ ℚ))
      (Discrete PUnit.{1})).IsCoherent := fun h =>
  have : Module.Finite (Algebra.diffOp ℚ ℚ) (ℕ →₀ Algebra.diffOp ℚ ℚ) := h ⟨PUnit.unit⟩
  Module.not_finite_of_infinite_basis Finsupp.basisSingleOne this

section OneChart

variable {k : Type u} [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- The one-chart site `Spec A` with identity chart maps. -/
abbrev constOneChart : (Discrete PUnit.{u + 1})ᵒᵖ ⥤ CommAlgCat.{u} k :=
  (Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj (CommAlgCat.of k A)

/-- The chart `Spec A` of the one-chart site. -/
abbrev oneChartPt : Discrete PUnit.{u + 1} := ⟨PUnit.unit⟩

/-- `actHom` is natural in the `D_A`-module. -/
theorem actHom_naturality {N N' : ModuleCat.{u} (Algebra.diffOp k A)} (g : N ⟶ N') :
    (Algebra.inverseImage (AlgHom.id k A)).map g ≫ actHom A N' = actHom A N ≫ g := by
  ext x
  rw [← pullbackUnit_actHom A N x]
  change (actHom A N').hom (DModule.pullbackUnit (AlgHom.id k A) N' (g.hom _)) =
    g.hom ((actHom A N).hom (DModule.pullbackUnit (AlgHom.id k A) N _))
  rw [actHom_pullbackUnit, actHom_pullbackUnit]

/-- `id^*(𝟙) ≫ actHom = actHom ≫ 𝟙`. -/
theorem actHom_map_id (N : ModuleCat.{u} (Algebra.diffOp k A)) :
    (Algebra.inverseImage (AlgHom.id k A)).map (𝟙 N) ≫ actHom A N = actHom A N ≫ 𝟙 N :=
  (congrArg (· ≫ actHom A N) ((Algebra.inverseImage (AlgHom.id k A)).map_id N)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- On the one-chart site every transition is `P ⊗ m ↦ P · m` (by `transition_id`). -/
theorem transition_eq_actHom (M : CartesianDModule (constOneChart (k := k) A))
    (f : oneChartPt ⟶ oneChartPt) : M.transition f = actHom A (M.obj oneChartPt) := by
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  ext x
  conv_lhs => rw [← pullbackUnit_actHom A (M.obj oneChartPt) x]
  exact M.transition_id oneChartPt _

/-- `N ↦ constChartModule N`, the Cartesian D-module `N` on the one-chart site. -/
def constPtFunctor :
    ModuleCat.{u} (Algebra.diffOp k A) ⥤ CartesianDModule (constOneChart (k := k) A) where
  obj N := constChartModule A N (Discrete PUnit.{u + 1})
  map g := ⟨fun _ => g, fun _ => actHom_naturality A g⟩

/-- `M ↦ M_pt`. -/
def evalPtFunctor :
    CartesianDModule (constOneChart (k := k) A) ⥤ ModuleCat.{u} (Algebra.diffOp k A) where
  obj M := M.obj oneChartPt
  map f := CartesianDModule.Hom.app f oneChartPt

/-- `M ≅ constChartModule M_pt`, the identity on the one chart. -/
def isoConstPt (M : CartesianDModule (constOneChart (k := k) A)) :
    M ≅ (constPtFunctor A).obj (M.obj oneChartPt) where
  hom := ⟨fun _ => 𝟙 _, by
    rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
    rw [transition_eq_actHom A M f]
    exact actHom_map_id A _⟩
  inv := ⟨fun _ => 𝟙 _, by
    rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
    rw [transition_eq_actHom A M f]
    exact actHom_map_id A _⟩
  hom_inv_id := CartesianDModule.Hom.ext (funext fun ⟨⟨⟩⟩ => Category.id_comp _)
  inv_hom_id := CartesianDModule.Hom.ext (funext fun ⟨⟨⟩⟩ => Category.id_comp _)

/-- Example on the one-chart site `Spec A` with identity chart maps
(`O = const (CommAlgCat.of k A)`): `CartesianDModule O ≌ D_A-mod`, `M ↦ M_pt`, with inverse
`N ↦ constChartModule N`; every transition is `P ⊗ m ↦ P · m` by `transition_id`.
Catalogue: rt-def-d-module-stack-2. -/
theorem nonempty_equivalence_constOneChart :
    Nonempty (CartesianDModule (constOneChart (k := k) A) ≌
      ModuleCat.{u} (Algebra.diffOp k A)) :=
  ⟨{ functor := evalPtFunctor A
     inverse := constPtFunctor A
     unitIso := NatIso.ofComponents (isoConstPt A) fun _ =>
       CartesianDModule.Hom.ext (funext fun ⟨⟨⟩⟩ =>
         (Category.comp_id _).trans (Category.id_comp _).symm)
     counitIso := NatIso.ofComponents (fun N => Iso.refl N) fun _ =>
       (Category.comp_id _).trans (Category.id_comp _).symm
     functor_unitIso_comp _ := Category.id_comp _ }⟩

end OneChart

section StructureSheaf

open Polynomial

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

section EvalAlong

variable {D E T M P : Type} [Ring D] [Ring E] [AddCommGroup T] [Module E T] [Module Dᵐᵒᵖ T]
  [SMulCommClass E Dᵐᵒᵖ T] [AddCommGroup M] [Module D M] [AddCommGroup P] [Module E P]
  (ev : T →+ M →+ P) (hE : ∀ (Q : E) t m, ev (Q • t) m = Q • ev t m)
  (hD : ∀ (R : D) t m, ev (MulOpposite.op R • t) m = ev t (R • m))

/-- `t ⊗ m ↦ ev t m` on `T ⊗_ℤ M`. -/
def evalTensorAux : T ⊗[ℤ] M →ₗ[E] P :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun t => (ev t).toIntLinearMap
      map_add' := fun t t' => LinearMap.ext fun m => by
        change ev (t + t') m = ev t m + ev t' m
        rw [map_add, AddMonoidHom.add_apply]
      map_smul' := fun Q t => LinearMap.ext fun m => hE Q t m }

include hD in
/-- `t ⊗ m ↦ ev t m` on `T ⊗_D M`. -/
def evalTensor : (T ⊗[ℤ] M ⧸ ModuleCat.balancedRel (D := D) (E := E) T M) →ₗ[E] P :=
  Submodule.liftQ _ (evalTensorAux ev hE) <| Submodule.span_le.2 <| by
    rintro _ ⟨⟨R, t, m⟩, rfl⟩
    change evalTensorAux ev hE _ = 0
    rw [map_sub]
    change ev (MulOpposite.op R • t) m - ev t (R • m) = 0
    rw [hD, sub_self]

omit [SMulCommClass E Dᵐᵒᵖ T] in
/-- `t ⊗ (m + m') = t ⊗ m + t ⊗ m'` in `T ⊗_D M`. -/
theorem mk_tmul_add' (t : T) (m m' : M) :
    (Submodule.Quotient.mk (t ⊗ₜ[ℤ] (m + m')) :
      T ⊗[ℤ] M ⧸ ModuleCat.balancedRel (D := D) (E := E) T M) =
      Submodule.Quotient.mk (t ⊗ₜ[ℤ] m) + Submodule.Quotient.mk (t ⊗ₜ[ℤ] m') := by
  rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]

omit [SMulCommClass E Dᵐᵒᵖ T] in
/-- `t ⊗ 0 = 0` in `T ⊗_D M`. -/
theorem mk_tmul_zero' (t : T) :
    (Submodule.Quotient.mk (t ⊗ₜ[ℤ] (0 : M)) :
      T ⊗[ℤ] M ⧸ ModuleCat.balancedRel (D := D) (E := E) T M) = 0 := by
  rw [TensorProduct.tmul_zero, Submodule.Quotient.mk_zero]

omit [SMulCommClass E Dᵐᵒᵖ T] in
/-- `t·d ⊗ m = t ⊗ d·m` in `T ⊗_D M`. -/
theorem mk_op_smul_tmul' (d : D) (t : T) (m : M) :
    (Submodule.Quotient.mk ((MulOpposite.op d • t) ⊗ₜ[ℤ] m) :
      T ⊗[ℤ] M ⧸ ModuleCat.balancedRel (D := D) (E := E) T M) =
      Submodule.Quotient.mk (t ⊗ₜ[ℤ] (d • m)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(d, t, m), rfl⟩)

omit [SMulCommClass E Dᵐᵒᵖ T] in
/-- `E`-linear maps out of `T ⊗_D M` agreeing on the `t ⊗ m` are equal. -/
theorem balanced_hom_ext {f g : (T ⊗[ℤ] M ⧸ ModuleCat.balancedRel (D := D) (E := E) T M) →ₗ[E] P}
    (h : ∀ t m, f (Submodule.Quotient.mk (t ⊗ₜ[ℤ] m)) = g (Submodule.Quotient.mk (t ⊗ₜ[ℤ] m))) :
    f = g :=
  Submodule.linearMap_qext _ (TensorProduct.AlgebraTensorModule.ext h)

end EvalAlong

/-- `P ↦ (a ↦ P(a))` for operators `P` along `φ : A → B`. -/
def evalAlong (φ : A →ₐ[k] B) : Algebra.diffOpAlong φ →+ A →+ B where
  toFun t := (t.1 : A →ₗ[k] B).toAddMonoidHom
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `P ⊗ a ↦ P(a)`, the comparison `φ^* 𝒪_A → 𝒪_B`. -/
def evalHom (φ : A →ₐ[k] B) :
    (Algebra.inverseImage φ).obj (ModuleCat.of (Algebra.diffOp k A) A) ⟶
      ModuleCat.of (Algebra.diffOp k B) B :=
  ModuleCat.ofHom (evalTensor (evalAlong φ) (fun _ _ _ => rfl) (fun _ _ _ => rfl))

/-- `evalHom` sends `1 ⊗ a` to `φ a`. -/
theorem evalHom_pullbackUnit (φ : A →ₐ[k] B) (a : A) :
    (evalHom φ).hom (DModule.pullbackUnit φ (ModuleCat.of (Algebra.diffOp k A) A) a) = φ a :=
  rfl

/-- For bijective `φ`, every class in `φ^* 𝒪_A` is `1 ⊗ a`. -/
theorem exists_pullbackUnit (φ : A →ₐ[k] B) (hφ : Function.Bijective φ)
    (x : (Algebra.inverseImage φ).obj (ModuleCat.of (Algebra.diffOp k A) A)) :
    ∃ a : A, DModule.pullbackUnit φ (ModuleCat.of (Algebra.diffOp k A) A) a = x := by
  let ψ := (AlgEquiv.ofBijective φ hφ).symm.toAlgHom
  have hψφ : ∀ a, a = ψ (φ a) := fun a =>
    ((AlgEquiv.ofBijective φ hφ).symm_apply_apply a).symm
  have hφψ : ∀ b, φ (ψ b) = b := fun b => (AlgEquiv.ofBijective φ hφ).apply_symm_apply b
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction x using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, mk_tmul_zero' (D := Algebra.diffOp k A) (E := Algebra.diffOp k B)
      (Algebra.diffOpAlongUnit φ)⟩
  | tmul t a =>
    let Q : Algebra.diffOp k A :=
      ⟨_, (Algebra.diffOpAlongComp (φ := ψ) (ψ := φ) (χ := AlgHom.id k A) hψφ
        (Algebra.diffOpAlongUnit ψ) t).2⟩
    have ht : MulOpposite.op Q • Algebra.diffOpAlongUnit φ = t :=
      Subtype.ext (LinearMap.ext fun a => hφψ (t.1 a))
    refine ⟨Q • a, ?_⟩
    rw [← ht]
    exact (mk_op_smul_tmul' (E := Algebra.diffOp k B) Q (Algebra.diffOpAlongUnit φ) a).symm
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (mk_tmul_add' (D := Algebra.diffOp k A) (E := Algebra.diffOp k B)
      (Algebra.diffOpAlongUnit φ) a b).trans (congrArg₂ (· + ·) ha hb)⟩

/-- For bijective `φ`, `P ⊗ a ↦ P(a)` is bijective, `φ^* 𝒪_A ≅ 𝒪_B`. -/
theorem evalHom_bijective (φ : A →ₐ[k] B) (hφ : Function.Bijective φ) :
    Function.Bijective (evalHom φ).hom := by
  refine ⟨fun x y hxy => ?_, fun b => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_pullbackUnit φ hφ x
    obtain ⟨a', rfl⟩ := exists_pullbackUnit φ hφ y
    rw [evalHom_pullbackUnit, evalHom_pullbackUnit] at hxy
    rw [hφ.1 hxy]
  · obtain ⟨a, rfl⟩ := hφ.2 b
    exact ⟨_, evalHom_pullbackUnit φ a⟩

variable {𝒞 : Type} [Category.{0} 𝒞] {O : 𝒞ᵒᵖ ⥤ CommAlgCat.{0} k}

/-- The structure sheaf `𝒪` as a Cartesian D-module, over a site of charts whose chart
maps induce bijections of coordinate rings. -/
def structureSheafOf (hO : ∀ {c c' : 𝒞} (f : c' ⟶ c), Function.Bijective (O.map f.op).hom) :
    CartesianDModule O where
  obj c := ModuleCat.of (Algebra.diffOp k (O.obj (op c))) (O.obj (op c))
  transition f := evalHom (O.map f.op).hom
  isIso_transition f := (ConcreteCategory.isIso_iff_bijective _).2 (evalHom_bijective _ (hO f))
  transition_id c m := by
    change (O.map (𝟙 c).op).hom m = m
    simp
  transition_comp f g m := by
    change (O.map (g ≫ f).op).hom m = (O.map g.op).hom ((O.map f.op).hom m)
    simp [op_comp, Functor.map_comp, CommAlgCat.hom_comp]

/-- Multiplication by `2` on `𝒪`, a morphism of D-modules. -/
def twoSmulOf (hO : ∀ {c c' : 𝒞} (f : c' ⟶ c), Function.Bijective (O.map f.op).hom) :
    CartesianDModule.Hom (structureSheafOf hO) (structureSheafOf hO) where
  app _ := ModuleCat.ofHom (2 • LinearMap.id)
  naturality f := by
    ext1
    refine balanced_hom_ext fun t a => ?_
    change t.1 ((2 : ℕ) • a) = (2 : ℕ) • t.1 a
    exact map_nsmul t.1 2 a

/-- The translation `x ↦ x + t` of `𝔸¹_ℚ`, on coordinate rings. -/
def translate (t : ℚ) : ℚ[X] →ₐ[ℚ] ℚ[X] := aeval (X + C t)

/-- `translate t p = p(x + t)`. -/
theorem translate_apply (t : ℚ) (p : ℚ[X]) : translate t p = p.comp (X + C t) :=
  comp_eq_aeval.symm

/-- `translate 0 = id`. -/
theorem translate_zero_apply (p : ℚ[X]) : translate 0 p = p := by simp [translate_apply]

/-- `translate s ∘ translate t = translate (s + t)`. -/
theorem translate_translate (s t : ℚ) (p : ℚ[X]) :
    translate s (translate t p) = translate (s + t) p := by
  simp only [translate_apply, comp_assoc, add_comp, X_comp, C_comp, C_add]
  ring_nf

/-- Translations are bijective. -/
theorem translate_bijective (t : ℚ) : Function.Bijective (translate t) :=
  Function.bijective_iff_has_inverse.2 ⟨translate (-t),
    fun p => by rw [translate_translate, neg_add_cancel, translate_zero_apply],
    fun p => by rw [translate_translate, add_neg_cancel, translate_zero_apply]⟩

/-- The position of a chart, `0 ↦ 0`, `1 ↦ 1`. -/
def chartPos : Fin 2 → ℚ := ![0, 1]

/-- The charts `U₀ → U₁ = 𝔸¹_ℚ` of `Y = 𝔸¹_ℚ`, the chart map the translation
`x ↦ x + 1`. -/
def translationSite : (Fin 2)ᵒᵖ ⥤ CommAlgCat.{0} ℚ where
  obj _ := CommAlgCat.of ℚ ℚ[X]
  map {a b} _ := CommAlgCat.ofHom (translate (chartPos a.unop - chartPos b.unop))
  map_id a := CommAlgCat.hom_ext (AlgHom.ext fun p => by
    change translate _ p = p
    rw [sub_self, translate_zero_apply])
  map_comp {a b c} f g := CommAlgCat.hom_ext (AlgHom.ext fun p => by
    change translate _ p = translate _ (translate _ p)
    rw [translate_translate]
    ring_nf)

/-- The chart maps of `translationSite` are isomorphisms of coordinate rings. -/
theorem translationSite_bijective {c c' : Fin 2} (f : c' ⟶ c) :
    Function.Bijective (translationSite.map f.op).hom :=
  translate_bijective _

/-- The structure sheaf `𝒪_Y` of `Y = 𝔸¹_ℚ` as a D-module on `Y` (BD §1.1.5): `M_S = ℚ[x]` with
`D(𝔸¹_ℚ)` acting by differential operators on each chart, and the transition `φ^* 𝒪 ≅ 𝒪`,
`P ⊗ p ↦ P(p)`, along the chart map `x ↦ x + 1`.
Catalogue: rt-def-d-module-stack-2. -/
def structureSheafA1 : CartesianDModule translationSite :=
  structureSheafOf translationSite_bijective

/-- The restriction of `x ∈ 𝒪(U₁)` along the chart map `U₀ → U₁` is `x + 1`. -/
theorem structureSheafA1_restrict_X :
    structureSheafA1.restrict (homOfLE (Fin.zero_le 1)) (show structureSheafA1.obj 1 from X) =
      (show structureSheafA1.obj 0 from X + 1) := by
  change translate (chartPos 1 - chartPos 0) X = X + 1
  simp [translate_apply, chartPos]

/-- The endomorphism `2 · id` of `𝒪_Y` in `M^l(𝔸¹_ℚ)`.
Catalogue: rt-def-d-module-stack-2. -/
def twoSmulA1 : CartesianDModule.Hom structureSheafA1 structureSheafA1 :=
  twoSmulOf translationSite_bijective

/-- `2 · id` is not the zero morphism: it sends `1 ∈ 𝒪(U₀)` to `2`. -/
theorem twoSmulA1_one :
    (twoSmulA1.app 0).hom (show structureSheafA1.obj 0 from (1 : ℚ[X])) =
      (show structureSheafA1.obj 0 from (2 : ℚ[X])) := by
  change (2 : ℕ) • (1 : ℚ[X]) = 2
  simp

/-- Multiplication by `a`, an operator of order `0`. -/
def mulDiffOp (a : A) : Algebra.diffOp k A :=
  ⟨LinearMap.mulLeft k a, by
    change _ ∈ Algebra.diffOpAlong (AlgHom.id k A)
    refine Submodule.mem_iSup_of_mem 1 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    ext x
    simp only [Algebra.diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, mul_left_comm, sub_self,
      LinearMap.zero_apply]⟩

/-- `𝒪_{𝔸¹_ℚ}` is coherent: `ℚ[x]` is generated by `1` over `D(𝔸¹_ℚ)`. -/
theorem isCoherent_structureSheafA1 : structureSheafA1.IsCoherent := fun _ => by
  show Module.Finite (Algebra.diffOp ℚ ℚ[X]) ℚ[X]
  refine ⟨⟨{1}, Submodule.eq_top_iff'.2 fun p => ?_⟩⟩
  rw [show p = mulDiffOp (k := ℚ) p • (1 : ℚ[X]) from (mul_one p).symm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- On `𝔸¹_ℚ` the restrictions `1 ⊗ p` generate every `𝒪(U)` (the chart maps are bijective). -/
theorem span_restrict_structureSheafA1 {c c' : Fin 2} (f : c' ⟶ c) :
    Submodule.span (Algebra.diffOp ℚ (translationSite.obj (op c')))
      (Set.range (structureSheafA1.restrict f)) = ⊤ :=
  Submodule.eq_top_iff'.2 fun p => Submodule.subset_span ((translationSite_bijective f).2 p)

/-- `End_𝒪` on `𝔸¹_ℚ`: restricting `2 · id ∈ End(𝒪(U₁))` along the chart map `x ↦ x + 1` gives
`2 · id ∈ End(𝒪(U₀))`. -/
theorem endPresheaf_structureSheafA1_twoSmul :
    ((structureSheafA1.endPresheaf span_restrict_structureSheafA1).map
      (homOfLE (Fin.zero_le 1)).op).hom (CartesianDModule.Hom.app twoSmulA1 1).hom =
      (CartesianDModule.Hom.app twoSmulA1 0).hom :=
  endRestrict_app structureSheafA1 twoSmulA1 _

end StructureSheaf

/-- `k[0]`, the complex `k` in degree `0`, in the homotopy category. -/
abbrev unitComplex (k : Type u) [CommRing k] : HomotopyCategory (ModuleCat.{u} k) (.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj ((HomologicalComplex.single _ _ 0).obj (ModuleCat.of k k))

/-- `k[0] ≠ 0` in `K(k)`: its `H^0` is `k`. -/
theorem not_isZero_unitComplex (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ Limits.IsZero (unitComplex k) := by
  intro h
  have h1 := (HomotopyCategory.homologyFunctor (ModuleCat.{u} k) (.up ℤ) 0).map_isZero h
  have h2 := h1.of_iso ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} k) (.up ℤ) 0).app
    ((HomologicalComplex.single _ _ 0).obj (ModuleCat.of k k))).symm
  have h3 := h2.of_iso (HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of k k)).symm
  have := ModuleCat.subsingleton_of_isZero h3
  exact one_ne_zero (Subsingleton.elim (1 : k) 0)

section TwoPoints

/-- The complexes of rational vector spaces, up to homotopy. -/
abbrev KVect : Type 1 := HomotopyCategory (ModuleCat.{0} ℚ) (.up ℤ)

/-- The constant pseudofunctor `S ↦ K(Vect_ℚ)` on affine schemes. -/
abbrev constVect : Pseudofunctor (LocallyDiscrete (FGAlgCat.{0} ℚ)ᵒᵖᵒᵖ) Cat.{0, 1} :=
  ((Functor.const (FGAlgCat.{0} ℚ)ᵒᵖᵒᵖ).obj (Cat.of KVect)).toPseudofunctor'

/-- The point prestack. -/
abbrev ptPrestack : (FGAlgCat.{0} ℚ)ᵒᵖᵒᵖ ⥤ Type := (Functor.const _).obj PUnit.{1}

/-- The two-point prestack. -/
abbrev twoPointPrestack : (FGAlgCat.{0} ℚ)ᵒᵖᵒᵖ ⥤ Type := (Functor.const _).obj (Fin 2)

/-- The constant family `(S, y) ↦ X y` over a constant prestack, with identity comparison maps. -/
def discreteFamily {ι : Type} (X : ι → KVect) :
    constVect.PresheafLimit ((Functor.const (FGAlgCat.{0} ℚ)ᵒᵖᵒᵖ).obj ι) where
  obj _ y := X y
  hom _ _ _ _ _ _ _ h := eqToHom (congrArg X h)
  pullHom_hom _ _ _ _ _ _ _ _ _ hgf₁ hgf₂ y₁ y₂ h _ := by
    subst hgf₁ hgf₂
    change y₁ = y₂ at h
    subst h
    simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp
  hom_self _ _ _ _ := rfl
  hom_comp _ _ _ _ _ _ _ _ _ _ _ _ := eqToHom_trans _ _

/-- The family with the values `0` and `ℚ[0]` on two points is not pulled back from the point. -/
theorem isEmpty_iso_pullback_twoPoint (φ : twoPointPrestack ⟶ ptPrestack)
    (M : constVect.PresheafLimit ptPrestack) :
    IsEmpty (discreteFamily ![0, unitComplex ℚ] ≅
      (Pseudofunctor.PresheafLimit.pullback φ).obj M) := by
  refine ⟨fun e => ?_⟩
  let S : (FGAlgCat.{0} ℚ)ᵒᵖ := op ⟨CommAlgCat.of ℚ ℚ, inferInstance⟩
  let c (i : Fin 2) : (discreteFamily ![0, unitComplex ℚ]).obj S i ≅ M.obj S PUnit.unit :=
    { hom := e.hom.hom S i
      inv := e.inv.hom S i
      hom_inv_id := congrArg (fun φ => φ.hom S i) e.hom_inv_id
      inv_hom_id := congrArg (fun φ => φ.hom S i) e.inv_hom_id }
  exact not_isZero_unitComplex ℚ (((Limits.isZero_zero KVect).of_iso (c 0).symm).of_iso (c 1))

end TwoPoints

end AlgebraicGeometry.DeRhamStackSanity

namespace ComplementaryLemmas.DeRhamStack

open DerivedGeometry hiding Prestack
open DerivedGeometry.Prestack hiding Spec
open ContractiblePrestack RegularLisse FurtherTheory.IntegralKernel
open AlgebraicGeometry.DModuleFormalism
open scoped Simplicial

section Holonomic

open AlgebraicGeometry AlgebraicGeometry.DeRhamStackSanity HolonomicParts
open scoped Polynomial

/-- If every chart has pure dimension, then a D-module is holonomic exactly if it is so on every
chart. -/
theorem isHolonomic_iff_of_pure {k : Type u} [Field k] {𝒞 : Type u} [Category.{u} 𝒞]
    {O : 𝒞ᵒᵖ ⥤ CommAlgCat.{u} k} (M : CartesianDModule O)
    (hO : ∀ c : 𝒞, ∀ p ∈ minimalPrimes (O.obj (op c)),
      ringKrullDim (O.obj (op c) ⧸ p) = ringKrullDim (O.obj (op c))) :
    M.IsHolonomic ↔ ∀ c, Algebra.IsHolonomicDModule k (O.obj (op c)) (hO c) (M.obj c) :=
  ⟨fun h c => isHolonomicDModule_iff.2 ⟨h.1 c, h.2 c⟩,
    fun h => ⟨fun c => (h c).1, fun c => (isHolonomicDModule_iff.1 (h c)).2⟩⟩

variable (k : Type u) [Field k]

/-- On a chart that is a point and a line, the functions are a holonomic D-module. -/
theorem isHolonomic_functions_pointAndLine [CharZero k] :
    (constChartModule (k := k) (k × k[X])
      (ModuleCat.of (Algebra.diffOp k (k × k[X])) (k × k[X])) (Discrete PUnit)).IsHolonomic :=
  ⟨fun _ => (isHolonomic_functions (k := k)).1, fun _ => (isHolonomic_functions (k := k)).2⟩

/-- On a site with one chart, a holonomic D-module is holonomic on every open and closed part of
pure dimension. -/
theorem isHolonomicDModule_part {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B]
    {M : CartesianDModule ((Functor.const (Discrete PUnit)ᵒᵖ).obj (CommAlgCat.of k A))}
    (h : M.IsHolonomic) {N : ModuleCat.{u} (Algebra.diffOp k A)} (e : M.obj ⟨PUnit.unit⟩ ≅ N)
    (φ : A →ₐ[k] B) (hB : ∀ p ∈ minimalPrimes B, ringKrullDim (B ⧸ p) = ringKrullDim B)
    (hφ : Function.Surjective φ) (he : ∃ e, IsIdempotentElem e ∧ RingHom.ker φ = Ideal.span {e}) :
    Algebra.IsHolonomicDModule k B hB ((Algebra.inverseImage φ).obj N) :=
  isHolonomicDModule_of_iso ((Algebra.inverseImage φ).mapIso e) (h.2 _ B φ hB hφ he)

/-- On a chart that is a point and a line, the differential operators are not holonomic. -/
theorem isEmpty_iso_operators_of_isHolonomic
    (M : CartesianDModule ((Functor.const (Discrete PUnit)ᵒᵖ).obj (CommAlgCat.of k (k × k[X]))))
    (h : M.IsHolonomic) : IsEmpty (M.obj ⟨PUnit.unit⟩ ≅
      ModuleCat.of (Algebra.diffOp k (k × k[X])) (Algebra.diffOp k (k × k[X]))) :=
  ⟨fun e => not_isHolonomic_operators fun _ => isHolonomicDModule_part h e⟩

end Holonomic

section RegularLisse

open AlgebraicGeometry ClassicalLanglands SatakeTheory

variable {k : Type u} [Field k]

/-- The functions on a smooth scheme are a lisse D-module with regular singularities. -/
theorem isRegularLisse_structureModule (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] :
    IsRegularLisse (structureModule X) :=
  ⟨isIntegrableConnection_structureModule X, fun _ hU _ => exists_lattice hU⟩

/-- The D-module of the function `exp x` on the affine line is lisse, but not with regular
singularities. -/
theorem exponentialModule_not_isRegularLisse [CharZero k] :
    IsIntegrableConnection (exponentialModule (functionsOnLine k (MvPolynomial.X 0))) ∧
      ¬ IsRegularLisse (exponentialModule (functionsOnLine k (MvPolynomial.X 0))) := by
  have : IsAffine (line k).left := inferInstanceAs (IsAffine (Spec _))
  refine ⟨isIntegrableConnection_exponentialModule _, fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_order_neg k
  exact not_exists_lattice _ ⊤ φ hφ (h.2 ⊤ (isAffineOpen_top _) k φ)

end RegularLisse

section Contractible

/-- A homologically contractible prestack has a point over some algebra. -/
theorem exists_nonempty_of_isHomologicallyContractible {k : Type u} [CommRing k] [Algebra ℚ k]
    [Nontrivial k] {Y : DerivedGeometry.Prestack k} (h : IsHomologicallyContractible Y) :
    ∃ d, Nonempty (Y.points.obj d) := by
  by_contra! hY
  exact not_isFullyFaithful_of_isEmpty hY h

/-- A contractible prestack has a point over some algebra. -/
theorem exists_nonempty_of_isContractible {k : Type u} [Field k] [CharZero k]
    {Y : DerivedGeometry.Prestack k} (h : IsContractible Y) : ∃ d, Nonempty (Y.points.obj d) :=
  exists_nonempty_of_isHomologicallyContractible h.1

variable (k : Type u) [Field k] [CharZero k]

/-- The D-modules on a prestack form an infinity-category. -/
theorem quasicategory_dModules (Y : DerivedGeometry.Prestack k) :
    ((DModuleFormalism k).obj (op Y)).Quasicategory :=
  quasicategory_qcoh (deRham Y)

/-- The point is homologically contractible. -/
theorem isHomologicallyContractible_point : IsHomologicallyContractible (point k) := by
  have := quasicategory_dModules k (point k)
  have h : constantOn (point k) = 𝟙 _ := (DModuleFormalism k).map_id _
  rw [IsHomologicallyContractible, h]
  exact (InfinityCat.isEquivalence_of_isIso _).isFullyFaithful_mapSpace

variable {k}

/-- The unit D-module on a scheme is the Verdier dual of a lisse D-module with regular
singularities: on every smooth affine scheme over it it is the functions. -/
theorem structureSheaf_mem_verdierDualsOfLisse (S : DerivedGeometry.Prestack k) :
    structureSheaf (deRham S) ∈ verdierDualsOfLisse S := fun X _ T f Λ L h => by
  have := X.property.1
  obtain ⟨K, hK, hK'⟩ := exists_complex_iso_unit (fun _ h => h.1) h
  refine ⟨DModule.structureSheaf X.obj, K, isRegularLisse_structureModule X.obj, hK, ?_⟩
  rwa [← underlyingPullback_structureSheaf (deRhamMap f)] at hK'

/-- The pullback of `V ⊗ ω_Y` along a map `Z ⟶ Y` is `V ⊗ ω_Z`. -/
theorem map_constantOn {Y Z : DerivedGeometry.Prestack k} (f : Z ⟶ Y)
    (V : (DModuleFormalism k).obj (op (point k)) _⦋0⦌) :
    ((DModuleFormalism k).map f.op).app _ ((constantOn Y).app _ V) = (constantOn Z).app _ V := by
  have h : f ≫ toPoint Y = toPoint Z :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w f.hom))
  rw [constantOn, constantOn, ← h, op_comp, Functor.map_comp]
  rfl

/-- `V ⊗ ω_S` is locally constant for every affine scheme `S` and every complex `V`. -/
theorem constantOn_mem_locallyConstantAffine (S : DerivedGeometry.Prestack k)
    (V : (DModuleFormalism k).obj (op (point k)) _⦋0⦌) :
    (constantOn S).app _ V ∈ locallyConstantAffine S := fun _ hP hc hf =>
  prop_pullback_dmod _ (hP _ (structureSheaf_mem_verdierDualsOfLisse _)) hc hf V

/-- `V ⊗ ω_Y` is locally constant for every prestack `Y` and every complex `V`. -/
theorem constantOn_mem_locallyConstant (Y : DerivedGeometry.Prestack k)
    (V : (DModuleFormalism k).obj (op (point k)) _⦋0⦌) :
    (constantOn Y).app _ V ∈ locallyConstant Y := fun _ _ _ _ g =>
  (map_constantOn g V).symm ▸ constantOn_mem_locallyConstantAffine _ V

/-- Whether a D-module is locally constant depends on it only up to isomorphism. -/
theorem mem_locallyConstant_of_iso {Y : DerivedGeometry.Prestack k}
    {M N : (DModuleFormalism k).obj (op Y) _⦋0⦌} (e : SSet.hoObj M ≅ SSet.hoObj N)
    (h : M ∈ locallyConstant Y) : N ∈ locallyConstant Y := fun A _ _ _ g P hP hc hf =>
  have := quasicategory_dModules k (DerivedGeometry.Prestack.Spec (animatedAlgebras.ofAlgebra A))
  prop_app_of_iso ((DModuleFormalism k).map g.op) hc e (h A g P hP hc hf)

/-- The objects of the essential image of `V ↦ V ⊗ ω_Y` are locally constant. -/
theorem mem_locallyConstant_of_mem_essentialImage {Y : DerivedGeometry.Prestack k}
    {M : (DModuleFormalism k).obj (op Y) _⦋0⦌}
    (h : M ∈ (InfinityCat.essentialImage (constantOn Y)).obj (op ⦋0⦌)) :
    M ∈ locallyConstant Y := by
  have := quasicategory_dModules k Y
  obtain ⟨V, f, hf⟩ := (InfinityCat.vertex_mem_essentialImage_iff _ M).1 h
  exact mem_locallyConstant_of_iso (@asIso _ _ _ _ _
    ((InfinityCat.isInvertibleEdge_iff_isIso_class f).1 hf)) (constantOn_mem_locallyConstant Y V)

/-- Every D-module on a constant prestack is locally constant. -/
theorem mem_locallyConstant_constantPrestack (K : SSet.{u + 1}) [K.KanComplex]
    (M : (DModuleFormalism k).obj (op (constantPrestack k K)) _⦋0⦌) :
    M ∈ locallyConstant (constantPrestack k K) := fun A _ _ _ g P hP hc hf =>
  have := quasicategory_dModules k (DerivedGeometry.Prestack.Spec (animatedAlgebras.ofAlgebra A))
  have ⟨V, ⟨e⟩⟩ := exists_iso_pullback_constantPrestack g M
  prop_app_of_iso (𝟙 _) hc e (constantOn_mem_locallyConstantAffine _ V P hP hc hf)

variable (k)

/-- The point is contractible. -/
theorem isContractible_point : IsContractible (point k) := by
  have h : constantOn (point k) = 𝟙 _ := (DModuleFormalism k).map_id _
  refine ⟨isHomologicallyContractible_point k, Set.ext fun M => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · have := constantOn_mem_locallyConstant (point k) M
    rwa [h] at this
  · refine (InfinityCat.vertex_mem_essentialImage_iff _ M).2 ⟨M, ?_⟩
    rw [h]
    exact ⟨SSet.Edge.id M, InfinityCat.isInvertibleEdge_id M⟩

/-- The spectrum of the dual numbers is homologically contractible: D-modules do not see
nilpotent functions. -/
theorem isHomologicallyContractible_spec_dualNumber : IsHomologicallyContractible
    (DerivedGeometry.Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (DualNumber k))) :=
  have := quasicategory_qcoh (deRham (point k))
  have := quasicategory_qcoh (deRham
    (DerivedGeometry.Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (DualNumber k))))
  (isEquivalence_spec_dualNumber k).isFullyFaithful_mapSpace

/-- The spectrum of the dual numbers is contractible. -/
theorem isContractible_spec_dualNumber : IsContractible
    (DerivedGeometry.Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (DualNumber k))) := by
  refine ⟨isHomologicallyContractible_spec_dualNumber k,
    Set.Subset.antisymm (fun M => mem_locallyConstant_of_mem_essentialImage) fun M _ => ?_⟩
  have h : InfinityCat.IsEquivalence (constantOn _) := isEquivalence_spec_dualNumber k
  have := h.2.1
  obtain ⟨⟨⟨V⟩⟩, ⟨i⟩⟩ :=
    (InfinityCat.isEquivalence_hoFunctor_map h).essSurj.mem_essImage (SSet.hoObj M)
  exact (InfinityCat.vertex_mem_essentialImage_iff _ M).2
    ⟨V, InfinityCat.exists_isInvertibleEdge_of_iso i⟩

/-- Two points are not homologically contractible. -/
theorem not_isHomologicallyContractible_twoPoints :
    ¬ IsHomologicallyContractible (twoPoints k) :=
  not_isFullyFaithful_twoPoints k

/-- The circle is not homologically contractible. -/
theorem not_isHomologicallyContractible_circle : ¬ IsHomologicallyContractible
    (classifyingPrestack k (ULift.{u + 1} (Multiplicative ℤ))) :=
  not_isFullyFaithful_circle k

/-- The classifying prestack of a finite group is homologically contractible. -/
theorem isHomologicallyContractible_classifyingPrestack (G : Type (u + 1)) [Group G] [Finite G] :
    IsHomologicallyContractible (classifyingPrestack k G) :=
  isFullyFaithful_classifyingPrestack k G

/-- The classifying prestack of the group of order two is homologically contractible, but not
contractible: the unit with the action by the sign is locally constant and not of the form
`V ⊗ ω_Y`. -/
theorem not_isContractible_classifyingPrestack :
    ¬ IsContractible (classifyingPrestack k (ULift.{u + 1} ℤˣ)) := fun h =>
  have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj (ULift.{u + 1} ℤˣ))
  have ⟨M, hM⟩ := exists_notMem_essentialImage k MulEquiv.ulift.toMonoidHom
    (g := (⟨-1⟩ : ULift.{u + 1} ℤˣ)) (by decide)
  hM (h.2.ge (mem_locallyConstant_constantPrestack _ M))

end Contractible

end ComplementaryLemmas.DeRhamStack
