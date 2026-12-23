import Canon.AlgebraicTopology.Spectrum.LSpectrum.ModuleSmash
import Canon.Lemmas.StableHomotopy.BasedSetModel
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

universe u v

open CategoryTheory Limits Opposite

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} (L : LSmashStructure 𝕃)
  [HasCoequalizers 𝕃.Algebra] {R : 𝕃.Algebra} (η : L.sphere ⟶ R)
  (φ : (L.smash.obj R).obj R ⟶ R)

/-- `R` as a right `R`-module under itself, from associativity and the right unit law. -/
def LSmashStructure.selfRightUnder
    (hassoc : (L.smash.obj R).map φ ≫ φ = (L.assoc R R R).inv ≫ (L.smash.map φ).app R ≫ φ)
    (hunit : (L.smash.obj R).map η ≫ φ = (L.braid R L.sphere).hom ≫ L.unitMap.app R) :
    L.RightModuleUnder η φ where
  carrier := R
  act := φ
  act_assoc := hassoc
  act_unit := hunit
  unit := 𝟙 R
  unit_act := by simp

/-- `R` as a left `R`-module under itself, from associativity and the left unit law. -/
def LSmashStructure.selfUnder
    (hassoc : (L.smash.map φ).app R ≫ φ = (L.assoc R R R).hom ≫ (L.smash.obj R).map φ ≫ φ)
    (hunit : (L.smash.map η).app R ≫ φ = L.unitMap.app R) : L.ModuleUnder η φ where
  carrier := R
  act := φ
  act_assoc := hassoc
  act_unit := hunit
  unit := 𝟙 R
  unit_act := by simp

section Smash

variable {M N : 𝕃.Algebra}

/-- Test (`R = S`): with the unit actions `μ = λ ∘ τ` on `M` and `ν = λ` on `N`, and granted the
triangle identity `(λ ∘ τ) ∧ 1 = (1 ∧ λ) ∘ α`, the projection `M ∧_𝕃 N → M ∧_S N` is an isomorphism.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
theorem LSmashStructure.relSmash_sphere_isIso (M N : 𝕃.Algebra)
    (htri : (L.smash.map ((L.braid M L.sphere).hom ≫ L.unitMap.app M)).app N =
      (L.assoc M L.sphere N).hom ≫ (L.smash.obj M).map (L.unitMap.app N)) :
    IsIso (coequalizer.π _ _ : (L.smash.obj M).obj N ⟶
      L.relSmash ((L.braid M L.sphere).hom ≫ L.unitMap.app M) (L.unitMap.app N)) :=
  coequalizer.π_of_eq htri

/-- The projection `M ∧_𝕃 N → M ∧_R N` identifies the two actions: `π ∘ (μ ∧ 1) = π ∘ (1 ∧ ν) ∘ α`.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
theorem LSmashStructure.relSmash_balanced (μ : (L.smash.obj M).obj R ⟶ M)
    (ν : (L.smash.obj R).obj N ⟶ N) :
    (L.smash.map μ).app N ≫ (coequalizer.π _ _ : _ ⟶ L.relSmash μ ν) =
      (L.assoc M R N).hom ≫ (L.smash.obj M).map ν ≫ (coequalizer.π _ _ : _ ⟶ L.relSmash μ ν) := by
  rw [← Category.assoc]
  exact coequalizer.condition _ _

/-- Functoriality: `1 ∧_R 1 = 1` in the first variable.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
theorem LSmashStructure.relSmashMapLeft_id (μ : (L.smash.obj M).obj R ⟶ M)
    (ν : (L.smash.obj R).obj N ⟶ N) (hf : μ ≫ 𝟙 M = (L.smash.map (𝟙 M)).app R ≫ μ) :
    L.relSmashMapLeft (𝟙 M) hf ν = 𝟙 _ := by
  refine coequalizer.hom_ext ?_
  simp [LSmashStructure.relSmashMapLeft]

/-- Functoriality: `1 ∧_R 1 = 1` in the second variable.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
theorem LSmashStructure.relSmashMapRight_id (μ : (L.smash.obj M).obj R ⟶ M)
    (ν : (L.smash.obj R).obj N ⟶ N) (hg : ν ≫ 𝟙 N = (L.smash.obj R).map (𝟙 N) ≫ ν) :
    L.relSmashMapRight (𝟙 N) hg μ = 𝟙 _ := by
  refine coequalizer.hom_ext ?_
  simp [LSmashStructure.relSmashMapRight]

omit [HasCoequalizers 𝕃.Algebra] in
variable {η φ} in
/-- Right unit law: if `λ_M` is invertible, the action of a right module is split epi, with section
`(1 ∧ η) ∘ τ⁻¹ ∘ λ⁻¹`.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
theorem LSmashStructure.RightModuleSpectrum.act_isSplitEpi (M : L.RightModuleSpectrum η φ)
    [IsIso (L.unitMap.app M.carrier)] : IsSplitEpi M.act :=
  IsSplitEpi.mk' ⟨inv (L.unitMap.app M.carrier) ≫ (L.braid M.carrier L.sphere).inv ≫
    (L.smash.obj M.carrier).map η, by
    rw [Category.assoc, Category.assoc, M.act_unit, Iso.inv_hom_id_assoc, IsIso.inv_hom_id]⟩

end Smash

section Pushout

variable [HasPushouts 𝕃.Algebra]
  (hassocR : (L.smash.obj R).map φ ≫ φ = (L.assoc R R R).inv ≫ (L.smash.map φ).app R ≫ φ)
  (hunitR : (L.smash.obj R).map η ≫ φ = (L.braid R L.sphere).hom ≫ L.unitMap.app R)
  (hassoc : (L.smash.map φ).app R ≫ φ = (L.assoc R R R).hom ≫ (L.smash.obj R).map φ ≫ φ)
  (hunit : (L.smash.map η).app R ≫ φ = L.unitMap.app R)

set_option backward.isDefEq.respectTransparency false in
include hassocR hunitR in
/-- Unit case `R ◁_R N ≅ N`: the mixed product with `R` under itself recovers `N`.
Catalogue: ht-def-mixed-smash-product-over-r-m-r-n-and-m-r-n. -/
theorem LSmashStructure.mixedSmashLeft_self (N : L.ModuleSpectrum η φ) :
    Nonempty (L.mixedSmashLeft (L.selfRightUnder η φ hassocR hunitR) N ≅ N.carrier) := by
  have h : L.relSmashMapLeft (L.selfRightUnder η φ hassocR hunitR).unit
      (L.selfRightUnder η φ hassocR hunitR).unit_act N.act = 𝟙 _ :=
    L.relSmashMapLeft_id _ _ _
  have : IsIso (L.relSmashMapLeft (L.selfRightUnder η φ hassocR hunitR).unit
      (L.selfRightUnder η φ hassocR hunitR).unit_act N.act) := by
    rw [h]; exact IsIso.id _
  exact ⟨(asIso (pushout.inr _ _)).symm⟩

set_option backward.isDefEq.respectTransparency false in
include hassoc hunit in
/-- Unit case `M ▷_R R ≅ M`: the mixed product with `R` under itself recovers `M`.
Catalogue: ht-def-mixed-smash-product-over-r-m-r-n-and-m-r-n. -/
theorem LSmashStructure.mixedSmashRight_self (M : L.RightModuleSpectrum η φ) :
    Nonempty (L.mixedSmashRight M (L.selfUnder η φ hassoc hunit) ≅ M.carrier) := by
  have h : L.relSmashMapRight (L.selfUnder η φ hassoc hunit).unit
      (L.selfUnder η φ hassoc hunit).unit_act M.act = 𝟙 _ :=
    L.relSmashMapRight_id _ _ _
  have : IsIso (L.relSmashMapRight (L.selfUnder η φ hassoc hunit).unit
      (L.selfUnder η φ hassoc hunit).unit_act M.act) := by
    rw [h]; exact IsIso.id _
  exact ⟨(asIso (pushout.inr _ _)).symm⟩

set_option backward.isDefEq.respectTransparency false in
include hassocR hunitR in
/-- Left unit law `R *_R N ≅ N` of the unital smash product, for `N` under `R`.
Catalogue: ht-def-unital-smash-product-over-r-m-r-n. -/
theorem LSmashStructure.unitalSmash_selfLeft (N : L.ModuleUnder η φ) :
    Nonempty (L.unitalSmash (L.selfRightUnder η φ hassocR hunitR) N ≅ N.carrier) := by
  have h₁ : L.relSmashMapLeft (L.selfRightUnder η φ hassocR hunitR).unit
      (L.selfRightUnder η φ hassocR hunitR).unit_act φ = 𝟙 _ := L.relSmashMapLeft_id _ _ _
  have h₂ : L.relSmashMapLeft (L.selfRightUnder η φ hassocR hunitR).unit
      (L.selfRightUnder η φ hassocR hunitR).unit_act N.act = 𝟙 _ := L.relSmashMapLeft_id _ _ _
  have : IsIso (L.relSmashMapLeft (L.selfRightUnder η φ hassocR hunitR).unit
      (L.selfRightUnder η φ hassocR hunitR).unit_act φ) := by
    rw [h₁]; exact IsIso.id _
  have : IsIso (pushout.inr (L.relSmashMapLeft (L.selfRightUnder η φ hassocR hunitR).unit
      (L.selfRightUnder η φ hassocR hunitR).unit_act φ) (L.relSmashMapRight N.unit N.unit_act φ) ≫
      L.unitalSmashTheta (L.selfRightUnder η φ hassocR hunitR) N) := by
    rw [LSmashStructure.unitalSmashTheta, pushout.inr_desc, h₂]
    exact IsIso.id _
  have : IsIso (L.unitalSmashTheta (L.selfRightUnder η φ hassocR hunitR) N) :=
    IsIso.of_isIso_comp_left (pushout.inr _ _) _
  have : IsIso (L.selfRightUnder η φ hassocR hunitR).unit := by
    exact IsIso.id R
  exact ⟨(asIso (pushout.inr (L.selfRightUnder η φ hassocR hunitR).unit N.unit) ≪≫
    asIso (pushout.inl (L.unitalSmashDelta (L.selfRightUnder η φ hassocR hunitR) N)
      (L.unitalSmashTheta (L.selfRightUnder η φ hassocR hunitR) N))).symm⟩

set_option backward.isDefEq.respectTransparency false in
include hassoc hunit in
/-- Right unit law `M *_R R ≅ M` of the unital smash product, for `M` under `R`.
Catalogue: ht-def-unital-smash-product-over-r-m-r-n. -/
theorem LSmashStructure.unitalSmash_selfRight (M : L.RightModuleUnder η φ) :
    Nonempty (L.unitalSmash M (L.selfUnder η φ hassoc hunit) ≅ M.carrier) := by
  have h₁ : L.relSmashMapRight (L.selfUnder η φ hassoc hunit).unit
      (L.selfUnder η φ hassoc hunit).unit_act φ = 𝟙 _ := L.relSmashMapRight_id _ _ _
  have h₂ : L.relSmashMapRight (L.selfUnder η φ hassoc hunit).unit
      (L.selfUnder η φ hassoc hunit).unit_act M.act = 𝟙 _ := L.relSmashMapRight_id _ _ _
  have : IsIso (L.relSmashMapRight (L.selfUnder η φ hassoc hunit).unit
      (L.selfUnder η φ hassoc hunit).unit_act φ) := by
    rw [h₁]; exact IsIso.id _
  have : IsIso (pushout.inl (L.relSmashMapLeft M.unit M.unit_act φ)
      (L.relSmashMapRight (L.selfUnder η φ hassoc hunit).unit
        (L.selfUnder η φ hassoc hunit).unit_act φ) ≫
      L.unitalSmashTheta M (L.selfUnder η φ hassoc hunit)) := by
    rw [LSmashStructure.unitalSmashTheta, pushout.inl_desc, h₂]
    exact IsIso.id _
  have : IsIso (L.unitalSmashTheta M (L.selfUnder η φ hassoc hunit)) :=
    IsIso.of_isIso_comp_left (pushout.inl _ _) _
  have : IsIso (L.selfUnder η φ hassoc hunit).unit := by
    exact IsIso.id R
  exact ⟨(asIso (pushout.inl M.unit (L.selfUnder η φ hassoc hunit).unit) ≪≫
    asIso (pushout.inl (L.unitalSmashDelta M (L.selfUnder η φ hassoc hunit))
      (L.unitalSmashTheta M (L.selfUnder η φ hassoc hunit)))).symm⟩

end Pushout

section Function

variable [HasEqualizers 𝕃.Algebra] [HasPullbacks 𝕃.Algebra] {M N : 𝕃.Algebra}

omit [HasCoequalizers 𝕃.Algebra] [HasPullbacks 𝕃.Algebra] in
/-- `F_R(M, N)` consists of `R`-maps: its inclusion into `F_𝕃(M, N)` equalizes `f ↦ f ∘ ν_M` and
`f ↦ ν_N ∘ (1 ∧ f)`.
Catalogue: ht-def-mixed-function-spectrum-over-r-f-r-m-n. -/
theorem LSmashStructure.relFunction_condition (νM : (L.smash.obj R).obj M ⟶ M)
    (νN : (L.smash.obj R).obj N ⟶ N) :
    (equalizer.ι _ _ : L.relFunction νM νN ⟶ _) ≫ (L.function.map νM.op).app N =
      (equalizer.ι _ _ : L.relFunction νM νN ⟶ _) ≫
        (L.adj ((L.smash.obj R).obj M)).homEquiv _ _
          (L.shuffle _ R M ≫ (L.smash.obj R).map ((L.adj M).counit.app N) ≫ νN) :=
  equalizer.condition _ _

omit [HasCoequalizers 𝕃.Algebra] [HasEqualizers 𝕃.Algebra] [HasPullbacks 𝕃.Algebra] in
/-- Agreement with `R = S`: for the unit action `λ`, `N → F_𝕃(S, N)` is `unitAdjoint`
(`LSpectrum.Basic`, Definition 1.17).
Catalogue: ht-def-mixed-function-spectrum-over-r-f-r-m-n. -/
theorem LSmashStructure.relUnitAdjoint_sphere (N : 𝕃.Algebra) :
    L.relUnitAdjoint (L.unitMap.app N) = L.unitAdjoint N :=
  rfl

omit [HasCoequalizers 𝕃.Algebra] in
/-- The defining square of `F▷_R(M, N)` commutes, with `N` in the corner:
`F_𝕃(η_M, 1) ∘ ι ∘ p₁ = relUnitAdjoint ∘ p₂`.
Catalogue: ht-def-mixed-function-spectrum-over-r-f-r-m-n. -/
theorem LSmashStructure.relMixedFunction_condition (M : L.ModuleUnder η φ)
    (N : L.ModuleSpectrum η φ) :
    (pullback.fst _ _ : L.relMixedFunction M N ⟶ L.relFunction M.act N.act) ≫
        (equalizer.ι _ _ : L.relFunction M.act N.act ⟶ _) ≫
          (L.function.map M.unit.op).app N.carrier =
      (pullback.snd _ _ : L.relMixedFunction M N ⟶ N.carrier) ≫ L.relUnitAdjoint N.act :=
  pullback.condition

omit [HasCoequalizers 𝕃.Algebra] in
/-- Degenerate case: if `N → F_𝕃(R, N)` is invertible, then `F▷_R(M, N) → F_R(M, N)` is an
isomorphism.
Catalogue: ht-def-mixed-function-spectrum-over-r-f-r-m-n. -/
theorem LSmashStructure.relMixedFunction_fst_isIso (M : L.ModuleUnder η φ)
    (N : L.ModuleSpectrum η φ) [IsIso (L.relUnitAdjoint N.act)] :
    IsIso (pullback.fst _ _ : L.relMixedFunction M N ⟶ L.relFunction M.act N.act) :=
  pullback_fst_iso_of_right_iso _ _

omit [HasCoequalizers 𝕃.Algebra] in
set_option backward.isDefEq.respectTransparency false in
/-- Unit law `F▷_R(R, N) ≅ N` for `R` under itself: if `N → F_𝕃(R, N)` factors through the
inclusion `F_R(R, N) → F_𝕃(R, N)`, then the projection `F▷_R(R, N) → N` is an isomorphism.
Catalogue: ht-def-mixed-function-spectrum-over-r-f-r-m-n. -/
theorem LSmashStructure.relMixedFunction_self
    (hassoc : (L.smash.map φ).app R ≫ φ = (L.assoc R R R).hom ≫ (L.smash.obj R).map φ ≫ φ)
    (hunit : (L.smash.map η).app R ≫ φ = L.unitMap.app R) (N : L.ModuleSpectrum η φ)
    (k : N.carrier ⟶ L.relFunction φ N.act)
    (hk : k ≫ equalizer.ι _ _ = L.relUnitAdjoint N.act) :
    IsIso (pullback.snd _ _ :
      L.relMixedFunction (L.selfUnder η φ hassoc hunit) N ⟶ N.carrier) := by
  have hleg : (equalizer.ι _ _ : L.relFunction φ N.act ⟶ _) ≫
      (L.function.map (L.selfUnder η φ hassoc hunit).unit.op).app N.carrier =
      equalizer.ι _ _ := by
    change _ ≫ (L.function.map (𝟙 R).op).app N.carrier = _
    rw [CategoryTheory.op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
  refine ⟨⟨pullback.lift k (𝟙 _) (by rw [Category.id_comp, ← hk]; exact congrArg (k ≫ ·) hleg),
    ?_, pullback.lift_snd _ _ _⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    rw [← cancel_mono (equalizer.ι _ _), Category.assoc]
    refine (congrArg (pullback.snd _ _ ≫ ·) hk).trans ?_
    refine pullback.condition.symm.trans ?_
    exact congrArg (pullback.fst _ _ ≫ ·) hleg
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

end Function

end CoordinateFree

namespace CoordinateFree.ModuleSmashExample

open BasedSetModel

/-- `ℤ` over based sets as a left module under the ring `ℤ`.
Catalogue: ht-def-mixed-smash-product-over-r-m-r-n-and-m-r-n. -/
def intModUnder : pointedSmash.ModuleUnder intSAlgebra.unit intSAlgebra.mul :=
  pointedSmash.selfUnder _ _ intSAlgebra.mul_assoc intSAlgebra.unit_mul

/-- `ℤ` over based sets as a right module under the ring `ℤ`.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
def intRightModUnder : pointedSmash.RightModuleUnder intSAlgebra.unit intSAlgebra.mul :=
  pointedSmash.selfRightUnder _ _ ((Iso.eq_inv_comp _).2 intSAlgebra.mul_assoc.symm)
    intSAlgebra.mul_unit

end CoordinateFree.ModuleSmashExample
