import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Exchange
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.LeftExact
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.InfinityCat.ExtensionSquareTwoCells
import Canon.Lemmas.InfinityCat.PathFibreProductComparison

/-!
# The isomorphism of the composite pushforwards of a fibre product

The square of a fibre product gives an isomorphism between the composite pushforwards of
quasi-coherent sheaves, by exchanging adjoints twice.  The functor from ind-coherent to
quasi-coherent sheaves is fully faithful on bounded below sheaves, so it is bijective on
transformations between functors that preserve filtered colimits and carry coherent sheaves to
bounded below ones.  So there is such an isomorphism for ind-coherent sheaves.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 2.1.

## Main results

* `DerivedGeometry.Prestack.exists_pushforwardTransformation`: the isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

attribute [local instance] TwoCells.homCategoryQCat

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y Y' : Prestack k} (g : Y' ⟶ Y) (f : X ⟶ Y)

/-- The transformation of pullbacks around a fibre product goes from pullback along the first map
and the first projection to pullback along the second map and the second projection. -/
theorem pullbackTransformation_ends :
    ι₀ ≫ fibreProduct.pullbackTransformation g f =
        underlyingPullback g ≫ underlyingPullback (fibreProduct.fst g f) ∧
      ι₁ ≫ fibreProduct.pullbackTransformation g f =
        underlyingPullback f ≫ underlyingPullback (fibreProduct.snd g f) := by
  rw [← underlyingPullback_comp, ← underlyingPullback_comp]
  exact ⟨lift_const_pullbackHomotopy (fibreProduct.fst g f ≫ g) _ _ _
      (InfinityCat.pathFibreProduct.ι₀_homotopy g.hom f.hom),
    lift_const_pullbackHomotopy (fibreProduct.snd g f ≫ f) _ _ _
      (InfinityCat.pathFibreProduct.ι₁_homotopy g.hom f.hom)⟩

end

variable {k : Type u} [Field k] [CharZero k] {X Y Y' : Prestack k} {g : Y' ⟶ Y} {f : X ⟶ Y}
  {jX : coherentSheaves X ⟶ (indCoherentSheaves X : SSet.{u + 1})}
  {jY : coherentSheaves Y ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
  {jY' : coherentSheaves Y' ⟶ (indCoherentSheaves Y' : SSet.{u + 1})}
  {jP : coherentSheaves (fibreProduct g f) ⟶
    (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1})}
  {Fq : (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}) ⟶
    (indCoherentSheaves X : SSet.{u + 1})}
  {Ff : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}
  {Fp : (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}) ⟶
    (indCoherentSheaves Y' : SSet.{u + 1})}
  {Fg : (indCoherentSheaves Y' : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})}

/-- Composition with the functor to quasi-coherent sheaves is bijective on transformations between
functors that preserve filtered colimits and send coherent sheaves to bounded below ones. -/
theorem IsIndExtension.bijective_whiskerRight {Z W : Prestack k}
    {hIZ : SSet.Quasicategory (indCoherentSheaves Z : SSet.{u + 1})}
    {hIW : SSet.Quasicategory (indCoherentSheaves W : SSet.{u + 1})}
    {jZ : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1})}
    {jW : coherentSheaves W ⟶ (indCoherentSheaves W : SSet.{u + 1})}
    {ΨZ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    {ΨW : (indCoherentSheaves W : SSet.{u + 1}) ⟶ (QCoh W : SSet.{u + 1})}
    (hZ : IsSchemeAlmostFiniteType Z) (hW : IsSchemeAlmostFiniteType W)
    (hΨZ : IsIndExtension jZ ΨZ) (hΨW : IsIndExtension jW ΨW)
    {F F' : (⟨_, hIZ⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hIW⟩}
    (hF : InfinityCat.PreservesFilteredColimits.{u} F.hom ∧
      ∀ a, F.hom.app _ (jZ.app _ a) ∈ boundedBelow ΨW)
    (hF' : InfinityCat.PreservesFilteredColimits.{u} F'.hom ∧
      ∀ a, F'.hom.app _ (jZ.app _ a) ∈ boundedBelow ΨW) :
    Function.Bijective fun m : F ⟶ F' => Bicategory.whiskerRight m
      (ObjectProperty.homMk ΨW : (⟨_, hIW⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, quasicategory_qcoh W⟩) := by
  have hI := isStableCategory_indCoherentSheaves hW
  have := quasicategory_qcoh W
  obtain ⟨-, -, hs, S, _, hS⟩ := isStableCategory_coherentSheaves hZ
  exact IsIndCompletion.bijective_whiskerRight
    (j := (ObjectProperty.homMk jZ : (⟨_, hΨZ.1.fst⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hIZ⟩))
    (Ψ := (ObjectProperty.homMk ΨW : (⟨_, hIW⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, quasicategory_qcoh W⟩))
    (f := F) (g := F') hΨZ.1 hs S hS (hΨW.isFullyFaithful hW) (fun K hK _ p => hI.2.1 K hK p)
    (fun K hK _ p => isCocomplete_qcoh W K hK p) hΨW.2.1 hF.1 hF'.1 hF.2 hF'.2

/-- The composite of two pushforwards preserves filtered colimits and sends coherent sheaves to
bounded below ones. -/
theorem IsContinuousLeftExact.comp_mem {Z W V : Prestack k}
    {jZ : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1})}
    {ΨZ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    {ΨW : (indCoherentSheaves W : SSet.{u + 1}) ⟶ (QCoh W : SSet.{u + 1})}
    {ΨV : (indCoherentSheaves V : SSet.{u + 1}) ⟶ (QCoh V : SSet.{u + 1})}
    (hZ : IsSchemeAlmostFiniteType Z) (hW : IsSchemeAlmostFiniteType W)
    (hV : IsSchemeAlmostFiniteType V) (hΨZ : IsIndExtension jZ ΨZ)
    {F : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (indCoherentSheaves W : SSet.{u + 1})}
    {G : (indCoherentSheaves W : SSet.{u + 1}) ⟶ (indCoherentSheaves V : SSet.{u + 1})}
    (hF : IsContinuousLeftExact ΨZ ΨW F) (hG : IsContinuousLeftExact ΨW ΨV G) :
    InfinityCat.PreservesFilteredColimits.{u} (F ≫ G) ∧
      ∀ a, (F ≫ G).app _ (jZ.app _ a) ∈ boundedBelow ΨV :=
  ⟨hF.preservesFilteredColimits.comp hG.preservesFilteredColimits, fun a =>
    hG.app_mem_boundedBelow hW hV (hF.app_mem_boundedBelow hZ hW (hΨZ.app_mem_boundedBelow hZ a))⟩

/-- **The square of a fibre product induces an isomorphism between the composite pushforwards of
ind-coherent sheaves.** -/
theorem exists_pushforwardTransformation (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hY' : IsSchemeAlmostFiniteType Y')
    (hP : IsSchemeAlmostFiniteType (fibreProduct g f))
    (hFq : IsIndCoherentPushforward (fibreProduct.snd g f) jP jX Fq)
    (hFf : IsIndCoherentPushforward f jX jY Ff)
    (hFp : IsIndCoherentPushforward (fibreProduct.fst g f) jP jY' Fp)
    (hFg : IsIndCoherentPushforward g jY' jY Fg) :
    ∃ α, IsPushforwardTransformation g f jX jY jY' jP Fq Ff Fp Fg α := by
  have pick : ∀ {T : Type (u + 1)}, Nonempty T → T := Classical.choice
  obtain ⟨eX, eY, af⟩ : Nonempty {Ψ // IsIndExtension jX Ψ} ∧ Nonempty {Ψ // IsIndExtension jY Ψ} ∧
      Nonempty (QCohPushforward f) :=
    let ⟨_, _, hX, hY, _, ⟨h⟩, _⟩ := hFf; ⟨⟨_, hX⟩, ⟨_, hY⟩, ⟨_, h⟩⟩
  obtain ⟨eP, eY', ap⟩ : Nonempty {Ψ // IsIndExtension jP Ψ} ∧
      Nonempty {Ψ // IsIndExtension jY' Ψ} ∧ Nonempty (QCohPushforward (fibreProduct.fst g f)) :=
    let ⟨_, _, hP, hY', _, ⟨h⟩, _⟩ := hFp; ⟨⟨_, hP⟩, ⟨_, hY'⟩, ⟨_, h⟩⟩
  have ag : Nonempty (QCohPushforward g) := let ⟨_, _, _, _, _, ⟨h⟩, _⟩ := hFg; ⟨_, h⟩
  have aq : Nonempty (QCohPushforward (fibreProduct.snd g f)) :=
    let ⟨_, _, _, _, _, ⟨h⟩, _⟩ := hFq; ⟨_, h⟩
  have hΨX : IsIndExtension jX (pick eX).1 := (pick eX).2
  have hΨY : IsIndExtension jY (pick eY).1 := (pick eY).2
  have hΨY' : IsIndExtension jY' (pick eY').1 := (pick eY').2
  have hΨP : IsIndExtension jP (pick eP).1 := (pick eP).2
  obtain ⟨cf, θf⟩ := hFf.isContinuousLeftExact hX hY hΨX hΨY (pick af).2
  obtain ⟨cp, θp⟩ := hFp.isContinuousLeftExact hP hY' hΨP hΨY' (pick ap).2
  obtain ⟨cg, θg⟩ := hFg.isContinuousLeftExact hY' hY hΨY' hΨY (pick ag).2
  obtain ⟨cq, θq⟩ := hFq.isContinuousLeftExact hP hX hΨP hΨX (pick aq).2
  replace θf : Nonempty (NaturalEquivalence _ _) := nonempty_subtype.2 θf
  replace θp : Nonempty (NaturalEquivalence _ _) := nonempty_subtype.2 θp
  replace θg : Nonempty (NaturalEquivalence _ _) := nonempty_subtype.2 θg
  replace θq : Nonempty (NaturalEquivalence _ _) := nonempty_subtype.2 θq
  obtain ⟨γ, γ₀, γ₁, hγ, -⟩ := InfinityCat.Adjunction.exists_isExchangeMap (pick af).2
    (pick ap).2 (qcohPullback g) (qcohPullback (fibreProduct.snd g f))
    (fibreProduct.pullbackTransformation g f) (pullbackTransformation_ends g f).1
    (pullbackTransformation_ends g f).2
  obtain ⟨β, β₀, β₁, hβ, -⟩ := InfinityCat.Adjunction.exists_isExchangeMap (pick aq).2
    (pick ag).2 (pick af).1 (pick ap).1 γ γ₀ γ₁
  have := quasicategory_dgAlgebra k
  have hti : IsInvertibleTransformation (fibreProduct.pullbackTransformation g f) :=
    isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k) _ _
  have hβi : IsInvertibleTransformation β :=
    InfinityCat.Adjunction.isInvertibleTransformation_iteratedExchange hγ hβ hti
  let mX : (⟨_, quasicategory_indCoherentSheaves X⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨_, quasicategory_qcoh X⟩ := ObjectProperty.homMk (pick eX).1
  let mY : (⟨_, quasicategory_indCoherentSheaves Y⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨_, quasicategory_qcoh Y⟩ := ObjectProperty.homMk (pick eY).1
  let mY' : (⟨_, quasicategory_indCoherentSheaves Y'⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨_, quasicategory_qcoh Y'⟩ := ObjectProperty.homMk (pick eY').1
  let mP : (⟨_, quasicategory_indCoherentSheaves (fibreProduct g f)⟩ : SSet.QCat.{u + 1}) ⟶
    ⟨_, quasicategory_qcoh _⟩ := ObjectProperty.homMk (pick eP).1
  obtain ⟨α, hα, hαβ⟩ := exists_isExtensionOfSquare (jA := mP) (jB := mX) (jC := mY') (jD := mY)
    (a := indCohFunctor Fq) (b := indCohFunctor Ff) (c := indCohFunctor Fp) (d := indCohFunctor Fg)
    (a' := (pick aq).1) (b' := (pick af).1) (c' := (pick ap).1) (d' := (pick ag).1)
    {F | InfinityCat.PreservesFilteredColimits.{u} F.hom ∧
      ∀ a, F.hom.app _ (jP.app _ a) ∈ boundedBelow (pick eY).1}
    (fun _ hF _ hF' => hΨP.bijective_whiskerRight hP hY hΨY hF hF') (cq.comp_mem hP hX hY hΨP cf)
    (cp.comp_mem hP hY' hY hΨP cg) (pick θq).2.1 (pick θq).2.2.1 (pick θq).2.2.2
    (pick θf).2.1 (pick θf).2.2.1 (pick θf).2.2.2 (pick θp).2.1 (pick θp).2.2.1
    (pick θp).2.2.2 (pick θg).2.1 (pick θg).2.2.1 (pick θg).2.2.2 β₀ β₁ hβi
  refine ⟨α, ⟨hFq, hFf, hFp, hFg⟩, hα, ⟨pick, eX, eY, eY', eP, aq, af, ap, ag, θq, θf, θp, θg, γ,
    β, hγ, hβ, hαβ⟩, fun _ _ _ Ap Af => ?_⟩
  obtain ⟨-, -, -, -, ⟨α₀, α₁⟩, -⟩ := hαβ
  obtain ⟨δ, -, -, hδ, -⟩ := InfinityCat.Adjunction.exists_isExchangeMap Ap Af (indCohFunctor Fq)
    (indCohFunctor Fg) α α₀ α₁
  exact ⟨δ, hδ⟩

end DerivedGeometry.Prestack
