import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyRing.Derivation
import Canon.AlgebraicTopology.Spectrum.Symmetric.ModP
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

section

open CategoryTheory MonoidalCategory MonObj Limits
open scoped TensorProduct

universe w v v' u u'

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The identity of `R` is a derivation with coefficients in the regular bimodule `R` if and only
if `R = 0`: the Leibniz rule reads `μ = μ + μ`. -/
theorem isDerivation_id_regular_iff (A : Mon C) :
    IsDerivation (Bimod.regular A) (𝟙 A.X) ↔ 𝟙 A.X = 0 := by
  constructor
  · intro h
    have h' : μ[A.X] ≫ 𝟙 A.X = (𝟙 A.X ▷ A.X) ≫ μ[A.X] + (A.X ◁ 𝟙 A.X) ≫ μ[A.X] := h
    rw [Category.comp_id, id_whiskerRight, whiskerLeft_id, Category.id_comp] at h'
    have hμ : μ[A.X] = 0 := by simpa using h'
    calc 𝟙 A.X = (λ_ A.X).inv ≫ η[A.X] ▷ A.X ≫ μ[A.X] := by rw [MonObj.one_mul, Iso.inv_hom_id]
      _ = 0 := by rw [hμ, Limits.comp_zero, Limits.comp_zero]
  · intro h
    have h0 : ∀ {Y : C} (f : Y ⟶ A.X), f = 0 := fun f => by simpa using congrArg (f ≫ ·) h
    show μ[A.X] ≫ 𝟙 A.X = (𝟙 A.X ▷ A.X) ≫ μ[A.X] + (A.X ◁ 𝟙 A.X) ≫ μ[A.X]
    rw [h0 (μ[A.X] ≫ 𝟙 A.X), h0 ((𝟙 A.X ▷ A.X) ≫ μ[A.X]), h0 ((A.X ◁ 𝟙 A.X) ≫ μ[A.X]),
      add_zero]

/-- Inner derivations are derivations: for `m : 𝕊 → M`, `d(r) = r·m − m·r` satisfies the
Leibniz rule. -/
theorem isDerivation_inner {A : Mon C} (M : Bimod A A) (m : 𝟙_ C ⟶ M.X) :
    IsDerivation M ((ρ_ A.X).inv ≫ A.X ◁ m ≫ M.actLeft - (λ_ A.X).inv ≫ m ▷ A.X ≫ M.actRight) := by
  have h1 : ((ρ_ A.X).inv ≫ A.X ◁ m ≫ M.actLeft) ▷ A.X ≫ M.actRight =
      A.X ◁ ((λ_ A.X).inv ≫ m ▷ A.X ≫ M.actRight) ≫ M.actLeft := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [Bimod.middle_assoc]
    monoidal
  have h2 : ((λ_ A.X).inv ≫ m ▷ A.X ≫ M.actRight) ▷ A.X ≫ M.actRight =
      μ[A.X] ≫ (λ_ A.X).inv ≫ m ▷ A.X ≫ M.actRight := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, Bimod.right_assoc]
    monoidal
  have h3 : A.X ◁ ((ρ_ A.X).inv ≫ A.X ◁ m ≫ M.actLeft) ≫ M.actLeft =
      μ[A.X] ≫ (ρ_ A.X).inv ≫ A.X ◁ m ≫ M.actLeft := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, Bimod.left_assoc]
    monoidal
  have hl : A.X ◁ ((ρ_ A.X).inv ≫ A.X ◁ m ≫ M.actLeft - (λ_ A.X).inv ≫ m ▷ A.X ≫ M.actRight) =
      A.X ◁ ((ρ_ A.X).inv ≫ A.X ◁ m ≫ M.actLeft) -
        A.X ◁ ((λ_ A.X).inv ≫ m ▷ A.X ≫ M.actRight) :=
    (tensorLeft A.X).map_sub
  have hr : ((ρ_ A.X).inv ≫ A.X ◁ m ≫ M.actLeft - (λ_ A.X).inv ≫ m ▷ A.X ≫ M.actRight) ▷ A.X =
      ((ρ_ A.X).inv ≫ A.X ◁ m ≫ M.actLeft) ▷ A.X -
        ((λ_ A.X).inv ≫ m ▷ A.X ≫ M.actRight) ▷ A.X :=
    (tensorRight A.X).map_sub
  show _ = _ + _
  rw [hl, hr, Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.sub_comp, h1, h2, h3]
  abel

end Bimod

namespace ModuleCat

/-- The trivial `ℤ`-shift on `R`-modules, every shift functor the identity. -/
@[instance_reducible]
def trivialShift (R : Type) [Ring R] : HasShift (ModuleCat.{0} R) ℤ :=
  hasShiftMk (C := ModuleCat.{0} R) (A := ℤ)
    { F := fun _ => 𝟭 _, zero := Iso.refl _, add := fun _ _ => Iso.refl _ }

end ModuleCat

attribute [local instance] ModuleCat.trivialShift

namespace CategoryTheory.MonObj

/-- The unit is a field if and only if every object is a coproduct of shifts of the unit. -/
theorem unit_isFieldSpectrum_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasShift C ℤ] : IsFieldSpectrum (𝟙_ C) ↔ ∀ M : C, ∃ (ι : Type v) (n : ι → ℤ)
      (g : ∀ i, (𝟙_ C)⟦n i⟧ ⟶ M), Nonempty (IsColimit (Cofan.mk M g)) := by
  have key (M : C) [ModObj (𝟙_ C) M] {ι : Type v} {n : ι → ℤ} (g : ∀ i, (𝟙_ C)⟦n i⟧ ⟶ M) :
      Nonempty (IsColimit (Cofan.mk M fun i => 𝟙_ C ◁ g i ≫ γ[𝟙_ C, M])) ↔
        Nonempty (IsColimit (Cofan.mk M g)) := by
    have h : 𝟙 (𝟙_ C) ▷ M ≫ γ[𝟙_ C, M] = (λ_ M).hom := ModObj.one_smul (M := 𝟙_ C) M
    rw [id_whiskerRight, Category.id_comp] at h
    let e : Discrete.functor (fun i => 𝟙_ C ⊗ (𝟙_ C)⟦n i⟧) ≅
        Discrete.functor fun i => (𝟙_ C)⟦n i⟧ := Discrete.natIso fun i => λ_ ((𝟙_ C)⟦n i.as⟧)
    have c : Cofan.mk M (fun i => 𝟙_ C ◁ g i ≫ γ[𝟙_ C, M]) ≅
        (Cocone.precompose e.hom).obj (Cofan.mk M g) := Cocone.ext (Iso.refl _) fun i =>
      (Category.comp_id _).trans ((congrArg (_ ≫ ·) h).trans (leftUnitor_naturality (g i.as)))
    exact ((IsColimit.equivIsoColimit c).trans (IsColimit.precomposeHomEquiv e _)).nonempty_congr
  exact ⟨fun h M => (h M).imp fun ι => Exists.imp fun n => Exists.imp fun g => (key M g).1,
    fun h M _ => (h M).imp fun ι => Exists.imp fun n => Exists.imp fun g => (key M g).2⟩

/-- The unit `ℚ` of `ℚ`-modules is a field: every `ℚ`-vector space is the
direct sum of copies of `ℚ` along a basis (the zero space is the empty sum). -/
theorem rat_isFieldSpectrum : IsFieldSpectrum (𝟙_ (ModuleCat.{0} ℚ)) := by
  refine unit_isFieldSpectrum_iff.2 fun M => ?_
  let b := Module.Basis.ofVectorSpace ℚ M
  refine ⟨_, fun _ => 0, fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M (b i)), ⟨?_⟩⟩
  refine Cofan.IsColimit.mk _
    (fun t => ModuleCat.ofHom (b.constr ℚ fun i => (t.inj i).hom (1 : ℚ))) ?_ ?_
  · intro t i
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp [cofan_mk_inj, Module.Basis.constr_basis]
  · intro t g hg
    apply ModuleCat.hom_ext
    refine b.ext fun i => ?_
    have h := congrArg (fun φ : (𝟙_ (ModuleCat.{0} ℚ))⟦(0 : ℤ)⟧ ⟶ t.pt => φ.hom (1 : ℚ)) (hg i)
    simp only [cofan_mk_inj, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h
    rw [ModuleCat.hom_ofHom, Module.Basis.constr_basis]
    exact (congrArg g.hom (LinearMap.toSpanSingleton_apply_one ℚ _ (b i))).symm.trans h

/-- The unit `ℤ` of abelian groups is not a field: the `ℤ`-module `ℤ/2` is not a
direct sum of copies of `ℤ` (an empty sum is `0`, and a summand `ℤ → ℤ/2` has a retraction). -/
theorem int_not_isFieldSpectrum : ¬ IsFieldSpectrum (𝟙_ (ModuleCat.{0} ℤ)) := by
  intro h
  obtain ⟨ι, n, f, ⟨hc⟩⟩ := unit_isFieldSpectrum_iff.1 h (ModuleCat.of ℤ (ZMod 2))
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 := hc.hom_ext fun j => isEmptyElim j.as
    have h1 := congrArg (fun φ : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) =>
      φ.hom (1 : ZMod 2)) h0
    simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h1
    change (1 : ZMod 2) = 0 at h1
    exact absurd h1 (by decide)
  · classical
    obtain ⟨i⟩ := hι
    let g : ∀ j, (𝟙_ (ModuleCat.{0} ℤ))⟦n j⟧ ⟶ 𝟙_ (ModuleCat.{0} ℤ) :=
      fun j => if j = i then 𝟙 _ else 0
    have hr := Cofan.IsColimit.inj_desc (Cofan.mk _ g) hc i
    have e1 : (hc.desc (Cofan.mk _ g)).hom ((f i).hom (1 : ℤ)) = (1 : ℤ) := by
      have := congrArg (fun φ : (𝟙_ (ModuleCat.{0} ℤ))⟦n i⟧ ⟶ 𝟙_ (ModuleCat.{0} ℤ) =>
        φ.hom (1 : ℤ)) hr
      simpa [g] using this
    have two : ∀ z : ZMod 2, z + z = 0 := by decide
    have e2 := congrArg (hc.desc (Cofan.mk _ g)).hom (two ((f i).hom (1 : ℤ)))
    rw [map_add, map_zero, e1] at e2
    change (1 : ℤ) + 1 = 0 at e2
    norm_num at e2

/-- The `ℚ`-algebra `ℝ × ℝ`. -/
@[instance_reducible]
noncomputable def prodMon : MonObj (ModuleCat.of ℚ (ℝ × ℝ)) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ (ℝ × ℝ))

attribute [local instance] prodMon

/-- The `ℝ × ℝ`-module `ℝ`, on which `(a, b)` acts as `a`. -/
@[instance_reducible]
noncomputable def firstMod : ModObj (ModuleCat.of ℚ (ℝ × ℝ)) (ModuleCat.of ℚ ℝ) where
  smul := ModuleCat.ofHom (LinearMap.mul' ℚ ℝ ∘ₗ (LinearMap.fst ℚ ℝ ℝ).rTensor ℝ)
  one_smul := by
    refine ModuleCat.MonoidalCategory.tensor_ext (M₁ := ModuleCat.of ℚ ℚ) fun q x => ?_
    show (algebraMap ℚ (ℝ × ℝ) q).1 * x = q • x
    exact (Algebra.smul_def q x).symm
  mul_smul := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b x => ?_
    show (a * b).1 * x = a.1 * (b.1 * x)
    exact _root_.mul_assoc _ _ _

attribute [local instance] firstMod

/-- The splitting respects the action of `K`: the ring `ℝ × ℝ`, taken over `ℚ`, is not a field,
though every module over it is isomorphic to a sum of copies of it as a space over `ℚ`. -/
theorem prod_not_isFieldSpectrum : ¬ IsFieldSpectrum (ModuleCat.of ℚ (ℝ × ℝ)) := by
  intro h
  obtain ⟨ι, n, g, ⟨hc⟩⟩ := h (ModuleCat.of ℚ ℝ)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have h0 : 𝟙 (ModuleCat.of ℚ ℝ) = 0 := hc.hom_ext fun j => isEmptyElim j.as
    exact one_ne_zero (congrArg (fun φ : ModuleCat.of ℚ ℝ ⟶ ModuleCat.of ℚ ℝ => φ.hom (1 : ℝ)) h0)
  · classical
    let r : ∀ j, ModuleCat.of ℚ (ℝ × ℝ) ⊗ (𝟙_ (ModuleCat.{0} ℚ))⟦n j⟧ ⟶
        ModuleCat.of ℚ (ℝ × ℝ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) := fun j => if j = i then 𝟙 _ else 0
    have hr := Cofan.IsColimit.inj_desc (Cofan.mk _ r) hc i
    have h1 : (hc.desc (Cofan.mk _ r)).hom ((ModuleCat.of ℚ (ℝ × ℝ) ◁ g i ≫
        γ[ModuleCat.of ℚ (ℝ × ℝ), ModuleCat.of ℚ ℝ]).hom (((0, 1) : ℝ × ℝ) ⊗ₜ[ℚ] (1 : ℚ))) =
          ((0, 1) : ℝ × ℝ) ⊗ₜ[ℚ] (1 : ℚ) :=
      congrArg (fun φ : ModuleCat.of ℚ (ℝ × ℝ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶
        ModuleCat.of ℚ (ℝ × ℝ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) => φ.hom (((0, 1) : ℝ × ℝ) ⊗ₜ[ℚ] (1 : ℚ)))
          (hr.trans (if_pos rfl))
    have h2 : (ModuleCat.of ℚ (ℝ × ℝ) ◁ g i ≫ γ[ModuleCat.of ℚ (ℝ × ℝ), ModuleCat.of ℚ ℝ]).hom
        (((0, 1) : ℝ × ℝ) ⊗ₜ[ℚ] (1 : ℚ)) = (0 : ℝ) := zero_mul ((g i).hom (1 : ℚ) : ℝ)
    rw [h2, map_zero] at h1
    have h3 : (0 : ℝ × ℝ) = (1 : ℚ) • (0, 1) :=
      congrArg (TensorProduct.rid ℚ (ℝ × ℝ)) h1
    simp [Prod.ext_iff] at h3

end CategoryTheory.MonObj

namespace SymmetricSpectrum.SymmetricSpherePairingData

open HomotopySetting SpherePairingData

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {L : C ⥤ D} [L.IsLocalization S.stableEquivalence] [SymmetricCategory D]
  (P : SymmetricSpherePairingData S L)

omit [MonoidalCategory D] [SymmetricCategory D] in
/-- Evaluation is natural, `(f ≫ g)_*(ιₙ) = g_*(f_*(ιₙ))`. -/
theorem evalSHC_comp' (n : ℤ) {Y Z : D} (f : S.sphereObj L n ⟶ Y) (g : Y ⟶ Z) :
    S.evalSHC L n (f ≫ g) = (S.trueHomotopyLift L n).map g (S.evalSHC L n f) := by
  simp only [evalSHC, CategoryTheory.Functor.map_comp]
  rfl

/-- A representative of `f_*(x)` is `g_x ≫ f`. -/
theorem evalEquiv_symm_map' (n : ℤ) {Y Z : D} (f : Y ⟶ Z) (x : (S.trueHomotopyLift L n).obj Y) :
    (P.evalEquiv n Z).symm ((S.trueHomotopyLift L n).map f x) =
      (P.evalEquiv n Y).symm x ≫ f := by
  apply (P.evalEquiv n Z).injective
  rw [Equiv.apply_symm_apply]
  change _ = S.evalSHC L n _
  rw [evalSHC_comp']
  exact congrArg _ ((P.evalEquiv n Y).apply_symm_apply x).symm

/-- The derived pairing is natural in both variables, `f_*x · g_*y = (f ∧ g)_*(x · y)`. -/
theorem derivedPairing_map {n n' : ℤ} {Y Y' Z Z' : D} (f : Y ⟶ Z) (g : Y' ⟶ Z')
    (x : (S.trueHomotopyLift L n).obj Y) (y : (S.trueHomotopyLift L n').obj Y') :
    P.derivedPairing ((S.trueHomotopyLift L n).map f x) ((S.trueHomotopyLift L n').map g y) =
      (S.trueHomotopyLift L (n + n')).map (f ⊗ₘ g) (P.derivedPairing x y) := by
  rw [derivedPairing, derivedPairing, ← evalSHC_comp', P.evalEquiv_symm_map',
    P.evalEquiv_symm_map', Category.assoc, tensorHom_comp_tensorHom]

/-- Agreement at `X = 𝕊`: under `E ∧ 𝕊 ≅ E`, the product of `E_*(𝕊)` is the product
`a · b = µ_*(a · b)` of `π_*E`. -/
theorem homologyMul_unit_right (E : D) [MonObj E] {k l : ℤ}
    (x : (S.trueHomotopyLift L k).obj (E ⊗ 𝟙_ D)) (y : (S.trueHomotopyLift L l).obj (E ⊗ 𝟙_ D)) :
    (S.trueHomotopyLift L (k + l)).map (ρ_ E).hom (P.homologyMul E (𝟙_ D) x y) =
      P.homotopyMul E ((S.trueHomotopyLift L k).map (ρ_ E).hom x)
        ((S.trueHomotopyLift L l).map (ρ_ E).hom y) := by
  have key : tensorμ E (𝟙_ D) E (𝟙_ D) ≫ μ[E] ▷ (𝟙_ D ⊗ 𝟙_ D) ≫ E ◁ μ[𝟙_ D] ≫ (ρ_ E).hom =
      ((ρ_ E).hom ⊗ₘ (ρ_ E).hom) ≫ μ[E] := by
    have hμ : μ[𝟙_ D] = (λ_ (𝟙_ D)).hom := rfl
    rw [hμ, tensorμ, braiding_tensorUnit_left]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
    simp only [← Category.assoc]
    congr 1
    monoidal
  rw [homologyMul, homologyCross, homotopyMul, derivedPairing_map]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, Category.assoc]
  rw [key]

/-- Agreement at `E = 𝕊`: under `𝕊 ∧ X ≅ X`, the product of `𝕊_*(X)` is the product
`a · b = µ_*(a · b)` of `π_*X`. -/
theorem homologyMul_unit_left (X : D) [MonObj X] {k l : ℤ}
    (x : (S.trueHomotopyLift L k).obj (𝟙_ D ⊗ X)) (y : (S.trueHomotopyLift L l).obj (𝟙_ D ⊗ X)) :
    (S.trueHomotopyLift L (k + l)).map (λ_ X).hom (P.homologyMul (𝟙_ D) X x y) =
      P.homotopyMul X ((S.trueHomotopyLift L k).map (λ_ X).hom x)
        ((S.trueHomotopyLift L l).map (λ_ X).hom y) := by
  have key : tensorμ (𝟙_ D) X (𝟙_ D) X ≫ μ[𝟙_ D] ▷ (X ⊗ X) ≫ 𝟙_ D ◁ μ[X] ≫ (λ_ X).hom =
      ((λ_ X).hom ⊗ₘ (λ_ X).hom) ≫ μ[X] := by
    have hμ : μ[𝟙_ D] = (λ_ (𝟙_ D)).hom := rfl
    rw [hμ, tensorμ, braiding_tensorUnit_right]
    simp only [Category.assoc]
    rw [leftUnitor_naturality]
    simp only [← Category.assoc]
    congr 1
    monoidal
  rw [homologyMul, homologyCross, homotopyMul, derivedPairing_map]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, Category.assoc]
  rw [key]

/-- Agreement at `X = 𝕊`: under `E ∧ 𝕊 ≅ E`, the unit of `E_*(𝕊)` is the unit class
`[η_E] ∈ π_0E`. -/
theorem homologyOne_unit_right (E : D) [MonObj E] :
    (S.trueHomotopyLift L 0).map (ρ_ E).hom (P.homologyOne E (𝟙_ D)) =
      S.evalSHC L 0 (P.unitIso.hom ≫ η[E]) := by
  have key : (λ_ (𝟙_ D)).inv ≫ (η[E] ⊗ₘ η[𝟙_ D]) ≫ (ρ_ E).hom = η[E] := by
    have hη : η[𝟙_ D] = 𝟙 (𝟙_ D) := rfl
    rw [hη, tensorHom_id, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  rw [homologyOne, ← evalSHC_comp']
  congr 1
  erw [Category.assoc, Category.assoc, key]

/-- Agreement at `E = 𝕊`: under `𝕊 ∧ X ≅ X`, the unit of `𝕊_*(X)` is the unit class
`[η_X] ∈ π_0X`. -/
theorem homologyOne_unit_left (X : D) [MonObj X] :
    (S.trueHomotopyLift L 0).map (λ_ X).hom (P.homologyOne (𝟙_ D) X) =
      S.evalSHC L 0 (P.unitIso.hom ≫ η[X]) := by
  have key : (λ_ (𝟙_ D)).inv ≫ (η[𝟙_ D] ⊗ₘ η[X]) ≫ (λ_ X).hom = η[X] := by
    have hη : η[𝟙_ D] = 𝟙 (𝟙_ D) := rfl
    rw [hη, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [homologyOne, ← evalSHC_comp']
  congr 1
  erw [Category.assoc, Category.assoc, key]

end SymmetricSpectrum.SymmetricSpherePairingData

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasShift C ℤ]

/-- A periodic self-map is nonzero (stably essential): the zero map induces zero on `E_*`, which
is not bijective onto the nonzero `E_*(X)`. -/
theorem IsPeriodicSelfMap.ne_zero {E X : C} {q : ℤ} {v : X⟦q⟧ ⟶ X}
    (h : IsPeriodicSelfMap E v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨-, ⟨n, hn⟩, hb⟩ := h
  obtain ⟨a, b, hab⟩ := hn.exists_pair_ne
  obtain ⟨a', rfl⟩ := (hb n).2 a
  obtain ⟨b', rfl⟩ := (hb n).2 b
  simp at hab

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Degenerate case: the identity `X⟦0⟧ ≅ X`, an `E`-homology isomorphism of degree `0`, is not a
periodic self-map. -/
theorem not_isPeriodicSelfMap_shiftFunctorZero (E X : C) :
    ¬ IsPeriodicSelfMap E ((shiftFunctorZero C ℤ).hom.app X) :=
  fun h => lt_irrefl _ h.1

end CategoryTheory

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {p : ℕ} [Fact p.Prime]

/-- The source's example (Schwede p. 283), the Adams map `v₁ : Σ^q S/p → S/p` of an
`AdamsSelfMap` (`q = adamsPeriod p > 0`), is a periodic self-map for `E` whenever `E_*(S/p) ≠ 0`
(for `E = KU`, `KU_0(S/p) = ℤ/p`). -/
theorem adamsSelfMap_isPeriodicSelfMap {E : C} (A : AdamsSelfMap C p E)
    (hE : ∃ n : ℤ, Nontrivial ((𝟙_ C)⟦n⟧ ⟶ E ⊗ A.moore.obj)) :
    IsPeriodicSelfMap E A.v := by
  refine ⟨?_, hE, A.homology_bijective⟩
  have hp := (Fact.out : p.Prime).two_le
  unfold MooreSpectrum.adamsPeriod
  split_ifs <;> omega

end CategoryTheory.Pretriangulated

end
