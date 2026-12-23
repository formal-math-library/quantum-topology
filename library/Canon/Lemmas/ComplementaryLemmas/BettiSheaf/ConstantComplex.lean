import Canon.AlgebraicGeometry.Stack.BettiSheaf
import Canon.Lemmas.ComplementaryLemmas.BettiSheaf.ConstantSheaf
import Mathlib.Algebra.Field.ULift

/-!
# Constant Betti sheaves

The constant sheaf on the complex points of the affine schemes over a prestack is a Betti sheaf. Its
inverse image on a space of complex points is constant.

## Main definitions

* `ComplementaryLemmas.constantBettiSheaf`
* `ComplementaryLemmas.inverseImageConstantIso`

## Main results

* `ComplementaryLemmas.constructibleBettiSheaves_constant_iff`
-/

universe w w'

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

noncomputable section

namespace ComplementaryLemmas

section InverseImage

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {𝒴 : ClassicalPrestack ℂ} (k : Type 1) [Ring k] (A : ModuleCat.{1} k)
  [HasDerivedCategory.{w} (DiagramSheaf (complexPointDiagram 𝒴) k)]
  {M : Type 1} [TopologicalSpace M]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{1} k) (TopCat.of M))]

/-- The inverse image of the constant sheaf on a space of complex points is constant. -/
def inverseImageConstantIso (a : 𝒴.obj)
    (j : C(M, analyticPoints ((algSpec (.of ℂ)).obj (op (𝒴.p.obj a))))) :
    (inverseImageOnPoints k a j).obj
        ((DerivedCategory.singleFunctor _ 0).obj (DiagramSheaf.constant _ A)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (MicrolocalSheaf.constantSheafObj k (TopCat.of M) A) :=
  let f : TopCat.of M ⟶ (complexPointDiagram 𝒴).obj (op (AsSmall.up.obj a)) :=
    TopCat.ofHom ⟨fun x => ULift.up (j x), continuous_uliftUp.comp j.continuous⟩
  let r := DiagramSheaf.restrictConstantIso (complexPointDiagram 𝒴) A (op (AsSmall.up.obj a))
  ((DiagramSheaf.restrict _ k (op (AsSmall.up.obj a)) ⋙
    TopCat.Sheaf.pullback (ModuleCat.{1} k) f).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((TopCat.Sheaf.pullback (ModuleCat.{1} k) f).mapIso r.symm ≪≫
        (MicrolocalSheaf.pullbackConstantIso k f).app A)

end InverseImage

variable (𝒴 : ClassicalPrestack ℂ) (e : Type) [Field e] (A : ModuleCat.{1} (ULift.{1} e))
  [HasDerivedCategory.{w} (DiagramSheaf (complexPointDiagram 𝒴) (ULift.{1} e))]

/-- The constant Betti sheaf on a prestack over `ℂ`. -/
def constantBettiSheaf : BettiSheaf 𝒴 e :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj (DiagramSheaf.constant _ A),
    isCartesian_homology_constant A⟩

variable {𝒴 e}

/-- The constant Betti sheaf has constant cohomology in degree `0`. -/
def constantBettiSheafCohomologyIso (a : 𝒴.obj) :
    MicrolocalSheaf.constantSheafObj (ULift.{1} e) _ A ≅
      (constantBettiSheaf 𝒴 e A).cohomology 0 a :=
  DiagramSheaf.restrictConstantIso _ A _ ≪≫ (DiagramSheaf.restrict _ _ _).mapIso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm.app _)

/-- The constant Betti sheaf has no cohomology in other degrees. -/
theorem isZero_cohomology_constantBettiSheaf (a : 𝒴.obj) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((constantBettiSheaf 𝒴 e A).cohomology n a) :=
  Functor.map_isZero _ (isZero_homology_constant A hn)

/-- A point has a complex point. -/
theorem nonempty_complexPoint_of_iso {b : 𝒴.obj} (h : Nonempty (𝒴.p.obj b ≅ .of ℂ ℂ)) :
    Nonempty ((complexPointDiagram 𝒴).obj (op (AsSmall.up.obj b))) := by
  obtain ⟨i⟩ := h
  exact ⟨ULift.up ⟨Spec.map (CommRingCat.ofHom i.hom.hom.toRingHom), (Spec.map_comp _ _).symm.trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) i.hom.hom.comp_algebraMap)⟩⟩

/-- Constant sheaves are constructible exactly if they have finite rank and live on an affine
scheme. -/
theorem constructibleBettiSheaves_constant_iff [Nontrivial A] (b₀ : 𝒴.obj)
    (h₀ : Nonempty (𝒴.p.obj b₀ ≅ .of ℂ ℂ)) :
    constructibleBettiSheaves 𝒴 e (constantBettiSheaf 𝒴 e A) ↔ Module.Finite (ULift.{1} e) A ∧
      ∃ a : 𝒴.obj, ∀ b, Nonempty (𝒴.p.obj b ≅ .of ℂ ℂ) → Nonempty (a ⟶ b) := by
  have hz (n : ℤ) (a : 𝒴.obj) (h : ¬ IsZero ((constantBettiSheaf 𝒴 e A).cohomology n a)) : n = 0 :=
    by_contra fun hn => h (isZero_cohomology_constantBettiSheaf A a hn)
  constructor
  · rintro ⟨-, h₁, a, h₂⟩
    refine ⟨?_, a, fun b hb => h₂ b hb ⟨0, fun h => ?_⟩⟩
    · obtain ⟨ι, _, Z, -, hZ, h⟩ := h₁ b₀
      obtain ⟨x⟩ := nonempty_complexPoint_of_iso h₀
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hZ.symm ▸ Set.mem_univ (x.down.1 default))
      have hx : x ∈ {x : (complexPointDiagram 𝒴).obj (op (AsSmall.up.obj b₀)) |
        ∀ y, x.down.1 y ∈ Z i} := fun y => Subsingleton.elim default y ▸ hi
      have := (h 0 i).2 ⟨x, hx⟩
      have j := constantStalkOnSubsetIso (constantBettiSheafCohomologyIso A b₀) ⟨x, hx⟩
      exact Module.Finite.equiv j.toLinearEquiv.symm
    · obtain ⟨x⟩ := nonempty_complexPoint_of_iso hb
      exact not_isZero_constant A x (h.of_iso (constantBettiSheafCohomologyIso A b))
  · rintro ⟨_, a, ha⟩
    refine ⟨(Set.finite_singleton 0).subset fun n ⟨a, h⟩ => hz n a h, fun a => ⟨Unit, inferInstance,
      fun _ => Set.univ, fun _ => Topology.IsConstructible.univ, Set.iUnion_const _, fun n _ => ?_⟩,
      a, fun b hb _ => ha b hb⟩
    obtain rfl | hn := eq_or_ne n 0
    · exact isLocalSystemOn_constant (constantBettiSheafCohomologyIso A a) _
    · exact isLocalSystemOn_constant
        (constantIsoOfIsZero (isZero_cohomology_constantBettiSheaf A a hn)) _

end ComplementaryLemmas
