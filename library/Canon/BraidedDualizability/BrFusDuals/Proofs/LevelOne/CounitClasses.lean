/-
Cells out of a composite into a point-like target that agree along the second factor.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.IdentityClasses
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.SndCentral

/-!
# Classes of cells out of a composite determined along the second factor

Let `E` be a composite over the vector spaces of `C`, whose central functor restricted to the
left object is an equivalence, and `D`, and let the central functor of `F` restricted to the
right object be an equivalence. A cocontinuous functor between centred bimodule categories from
`E` to `F` that is linear along the inclusion of `D` underlies a morphism of them.

* `BraidedDualizability.LevelOne.exists_hom_of_leftLinear_sndInclusion`: the morphism.
* `BraidedDualizability.LevelOne.twoClass_eq_of_leftLinear_sndInclusion`: one class.
* `BraidedDualizability.LevelOne.eq_of_freeOutOfSnd`: cells free along `D` are unique.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open Functor.LeftLinear Functor.OplaxLeftLinear

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Reading

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  CentralAlg.Composite.monoidal CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A₁ A₃ : BrTensCat k}
  {C : CentralAlg A₁ (BrTensCat.vect k)} {D : CentralAlg (BrTensCat.vect k) A₃}
  {E F : CentralAlg A₁ A₃} (c : CentralAlg.Composite C D E)

/-- **A functor linear along the second factor underlies a centred bimodule functor.** -/
theorem exists_hom_of_leftLinear_sndInclusion
    [(C.left ⋙ Center.forget C.carrier).IsEquivalence]
    [(F.right ⋙ Center.forget F.carrier).IsEquivalence]
    (M N : CenteredBimod E F) (Φ : M.carrier ⥤ N.carrier) (hΦ : IsCocontinuousLinear k Φ)
    (hl : letI := Canon.restrictLeftAction (sndInclusion c) M.carrier
      letI := Canon.restrictLeftAction (sndInclusion c) N.carrier
      Nonempty (Φ.LeftLinear D.carrier)) :
    ∃ f : M ⟶ N, f.toHom.toBimoduleFunctor.toFunctor = Φ := by
  obtain ⟨l⟩ := hl
  obtain ⟨U, _, R, _, t, _, v, _, γ, hP, hγ⟩ := exists_snd_centralData c F
  let := Canon.restrictLeftAction (sndInclusion c) M.carrier
  let := Canon.restrictLeftAction (sndInclusion c) N.carrier
  exact exists_hom (ι := sndInclusion c) (U := U) R t v γ hγ
    (V := Prod.sectL A₁.carrier (𝟙_ A₃.bop.carrier)) hP
    (isCocontDense_generators_snd c ‹_›) M N Φ hΦ
    (fun d x => (μₗIso Φ d x).symm)
    (fun f x => δₗ_naturality_left Φ f x)
    (fun d {_ _} g => δₗ_naturality_right Φ d g)
    (fun d d' x => δₗ_associativity Φ d d' x)
    (fun x => δₗ_unitality_hom Φ x)

section Classes

variable {S : SubBrTens k} (hS : S.IsBrFus) {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation S A)

include hS

/-- **Cells linearly equivalent along the second factor have one class.** -/
theorem twoClass_eq_of_leftLinear_sndInclusion {Y : S.Obj}
    {C : S.One Y ⟨BrTensCat.vect k, S.obj_vect⟩}
    (hC : (C.1.left ⋙ Center.forget C.1.carrier).IsEquivalence)
    {D : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ Y} {E F : S.One Y Y}
    (hF : (F.1.right ⋙ Center.forget F.1.carrier).IsEquivalence)
    (c : CentralAlg.Composite C.1 D.1 E.1) {M N : S.Two E F}
    (Φ : M.1.carrier ⥤ N.1.carrier) [Φ.IsEquivalence] (hΦ : IsCocontinuousLinear k Φ)
    (hl : letI := Canon.restrictLeftAction (sndInclusion c) M.1.carrier
      letI := Canon.restrictLeftAction (sndInclusion c) N.1.carrier
      Nonempty (Φ.LeftLinear D.1.carrier)) :
    twoClass P M = twoClass P N := by
  obtain ⟨f, hf⟩ := exists_hom_of_leftLinear_sndInclusion c M.1 N.1 Φ hΦ hl
  exact twoClass_eq_of_hom hS P M N ⟨f, hf ▸ inferInstance⟩

end Classes

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B}

/-- **Cells free along the second factor of their source are unique.** -/
theorem eq_of_freeOutOfSnd (hS : S.IsBrFus) {j : (oneLabels P).Bicat C₀}
    {q : j ⟶ vectObj P C₀}
    (hq : (((oneLabels P).label C₀ q).1.left ⋙
      Center.forget ((oneLabels P).label C₀ q).1.carrier).IsEquivalence)
    {f : vectObj P C₀ ⟶ j} {r : j ⟶ j}
    (hr : (((oneLabels P).label C₀ r).1.right ⋙
      Center.forget ((oneLabels P).label C₀ r).1.carrier).IsEquivalence)
    {φ ψ : q ≫ f ⟶ r} (hφ : FreeOutOfSnd φ) (hψ : FreeOutOfSnd ψ) : φ = ψ := by
  obtain ⟨M, m, rfl, hm⟩ := hφ
  obtain ⟨N, n, rfl, hn⟩ := hψ
  let c := labelComposite q f
  refine congrArg ((oneLabels P).cell C₀) (twoClass_eq_of_hom hS P M N ?_)
  have : (throughGenerator (sndInclusion c) m).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.isoWhiskerRight (sndInclusionIso c).symm _) hm
  have : (throughGenerator (sndInclusion c) n).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.isoWhiskerRight (sndInclusionIso c).symm _) hn
  obtain ⟨U, _, R, _, t, _, v, _, γ, hP, hγ⟩ :=
    exists_snd_centralData c ((oneLabels P).label C₀ r).1
  exact exists_hom_of_generators (isCocontinuousLinear_sndInclusion c) (U := U) R t v γ hγ
    (V := Prod.sectL _ (𝟙_ _)) hP (isCocontDense_generators_snd c hq) M.1 N.1 m n

end BraidedDualizability.LevelOne

end
