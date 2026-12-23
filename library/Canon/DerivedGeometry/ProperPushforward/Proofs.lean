import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.BaseChange
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalDual
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Dualising
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Duality
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Transformation
import Canon.DerivedGeometry.ProperPushforward.Statements

/-!
# Proper pushforward of ind-coherent sheaves: proof

Pushforward of ind-coherent sheaves along proper maps, its right adjoint, the dualising sheaf of
a smooth scheme over a point and base change, for schemes almost of finite type.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1 and 5.2.

## Main result

* `DerivedGeometry.Prestack.properPushforward_indCoherentSheaves_proved`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry.Prestack

/-- Proper pushforward of ind-coherent sheaves, proved.

Route: Gaitsgory–Rozenblyum I.4, 5.1.4–5.2, with the category of ind-coherent sheaves as the
ind-completion of coherent ones.  Pushforward of quasi-coherent sheaves keeps coherence by
devissage to the heart and the finiteness of the cohomology of coherent sheaves on proper schemes.
So the pushforward of ind-coherent sheaves is the extension of that of coherent ones
(`isIndCoherentPushforward_iff`), keeps compact objects and has a cocontinuous right adjoint
(`exists_cocontinuous_rightAdjoint`).  Exchange is reduced to base change of
quasi-coherent sheaves by approximating pullbacks of coherent sheaves by coherent ones, using
that pushforward has finite amplitude (`exists_amplitude_pushforward`).  Over a point `f^!(k)`
is computed by duality and not by gluing along affine opens: the pushforward of the unit along the
diagonal is dualisable, so pushforward to the point has a dualising sheaf with a trace
(`exists_dualising_setup`), whose values at affine opens with coordinates are the top exterior
power of the differentials by the Tor algebra of the diagonal (`exists_dualising_sheaf`). -/
theorem properPushforward_indCoherentSheaves_proved (k : Type u) [Field k] [CharZero k] :
    ∃ (hQ : ∀ Z : Prestack k, SSet.Quasicategory (QCoh Z : SSet.{u + 1}))
      (hI : ∀ Z : Prestack k, IsSchemeAlmostFiniteType Z →
        SSet.Quasicategory (indCoherentSheaves Z : SSet.{u + 1})),
    (∀ Z : Prestack k, IsSchemeAlmostFiniteType Z →
      ∃ j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}),
        InfinityCat.IsIndCompletion.{u} j) ∧
    ∀ (X Y : Prestack k) (f : X ⟶ Y) (hX : IsSchemeAlmostFiniteType X)
      (hY : IsSchemeAlmostFiniteType Y), IsProperMap f.hom →
    (let QX : SSet.QCat.{u + 1} := ⟨(QCoh X : SSet.{u + 1}), hQ X⟩
      let QY : SSet.QCat.{u + 1} := ⟨(QCoh Y : SSet.{u + 1}), hQ Y⟩
      let pb : QY ⟶ QX := ObjectProperty.homMk (underlyingPullback f)
      (∃ fqc, Nonempty (InfinityCat.Adjunction pb fqc)) ∧
      ∀ fqc, Nonempty (InfinityCat.Adjunction pb fqc) →
        ∀ x ∈ coherentObjects X, fqc.hom.app _ x ∈ coherentObjects Y) ∧
    let IndCoh : Prestack k → SSet.{u + 1} := fun Z => indCoherentSheaves Z
    let IX : SSet.QCat.{u + 1} := ⟨IndCoh X, hI X hX⟩
    let IY : SSet.QCat.{u + 1} := ⟨IndCoh Y, hI Y hY⟩
    ∀ (jX : coherentSheaves X ⟶ IndCoh X) (jY : coherentSheaves Y ⟶ IndCoh Y),
      InfinityCat.IsIndCompletion.{u} jX → InfinityCat.IsIndCompletion.{u} jY →
    (∃ F : IX ⟶ IY, IsIndCoherentPushforward f jX jY F.hom) ∧
      ∀ Ff : IX ⟶ IY, IsIndCoherentPushforward f jX jY Ff.hom →
      (∃ Gf, Nonempty (InfinityCat.Adjunction Ff Gf)) ∧
      ∀ (Gf : IY ⟶ IX) (Af : InfinityCat.Adjunction Ff Gf),
        SSet.PreservesSmallColimits.{u} Gf.hom ∧
        (InfinityCat.IsEquivalence Y.proj → ∀ d : ℕ, IsClassical X →
          (∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
            (e : (classicalPoints X.obj).left ⟶
              nerve ((AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements),
            IsUnderlyingScheme X.obj X₀ e ∧
              AlgebraicGeometry.SmoothOfRelativeDimension d X₀.hom) →
          ∃ O : (coherentSheaves Y) _⦋0⦌, InfinityCat.IsUnitVertex (qcohProj Y) O.1.1 ∧
            ∃ ω : (coherentSheaves X) _⦋0⦌, IsCanonicalSheafInDegree X d d ω.1 ∧
              Nonempty (SSet.hoObj (Gf.hom.app _ (jY.app _ O)) ≅ SSet.hoObj (jX.app _ ω))) ∧
        ∀ (Y' : Prestack k) (g : Y' ⟶ Y) (hY' : IsSchemeAlmostFiniteType Y'),
          IsProperMap g.hom →
          let P := fibreProduct g f
          ∃ hP : IsSchemeAlmostFiniteType P, IsProperMap (fibreProduct.fst g f).hom ∧
          IsProperMap (fibreProduct.snd g f).hom ∧
          ∀ (jY' : coherentSheaves Y' ⟶ IndCoh Y')
            (jP : coherentSheaves P ⟶ IndCoh P),
            InfinityCat.IsIndCompletion.{u} jY' → InfinityCat.IsIndCompletion.{u} jP →
              let IY' : SSet.QCat.{u + 1} := ⟨IndCoh Y', hI Y' hY'⟩
              let IP : SSet.QCat.{u + 1} := ⟨IndCoh P, hI P hP⟩
              ∀ (Fg : IY' ⟶ IY) (Fp : IP ⟶ IY') (Fq : IP ⟶ IX),
                IsIndCoherentPushforward g jY' jY Fg.hom →
                IsIndCoherentPushforward (fibreProduct.fst g f) jP jY' Fp.hom →
                IsIndCoherentPushforward (fibreProduct.snd g f) jP jX Fq.hom →
                (∃ α : IndCoh P ⊗ Δ[1] ⟶ IndCoh Y,
                  IsPushforwardTransformation g f jX jY jY' jP Fq.hom Ff.hom Fp.hom Fg.hom α) ∧
                ∀ α : IndCoh P ⊗ Δ[1] ⟶ IndCoh Y,
                  IsPushforwardTransformation g f jX jY jY' jP Fq.hom Ff.hom Fp.hom Fg.hom α →
                  ∀ (Gp : IY' ⟶ IP) (Ap : InfinityCat.Adjunction Fp Gp),
                    InfinityCat.IsExchangeEquivalence Ap Af Fq Fg α := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hcoh := forall_mem_coherentObjects_pushforward (k := k)
  refine ⟨fun Z => quasicategory_qcoh Z,
    fun Z hZ => (isStableCategory_indCoherentSheaves hZ).1.quasicategory,
    fun Z hZ => exists_isIndCompletion_of_isSchemeAlmostFiniteType hZ, fun X Y f hX hY hf =>
      ⟨⟨exists_adjunction_underlyingPullback_of_schemes f hX hY _ _, hcoh X Y f hX hY hf _ _⟩,
        fun jX jY hjX hjY => ?_⟩⟩
  -- the pushforward extends that of coherent sheaves
  obtain ⟨fqc, ⟨adjf⟩⟩ := exists_adjunction_underlyingPullback_of_schemes f hX hY
    (quasicategory_qcoh X) (quasicategory_qcoh Y)
  obtain ⟨fc, hfc⟩ := exists_coherentRestriction (hcoh X Y f hX hY hf _ _ fqc ⟨adjf⟩)
  obtain ⟨-, -, hs, S, _, hS⟩ := isStableCategory_coherentSheaves hX
  obtain ⟨F, hF⟩ := hjX.exists_exact_extension hjY hs S hS fc
  refine ⟨⟨ObjectProperty.homMk F, (isIndCoherentPushforward_iff hX hY hjX hjY adjf hfc).2 hF⟩,
    fun Ff hFf => ?_⟩
  have hFc := (isIndCoherentPushforward_iff hX hY hjX hjY adjf hfc).1 hFf
  obtain ⟨hG, hGc⟩ := exists_cocontinuous_rightAdjoint hX hY hjX hjY adjf hfc hFc
  refine ⟨hG, fun Gf Af => ⟨hGc Gf Af, fun hpt d hcl ⟨X₀, e, he, hd⟩ => ?_, fun Y' g hY' hg => ?_⟩⟩
  · obtain ⟨O, hO, ω, hω, h⟩ := exists_dualising_sheaf hq f hX hY hcl hpt he hd
      (fun G hG => hcoh X Y f hX hY hf _ _ G hG)
      (isDualisable_selfDiagonal_unit hq hcoh f hf hX hY hpt hcl ⟨X₀, e, he, hd.smooth⟩)
    obtain ⟨ε, hε⟩ := h _ _ fqc ⟨adjf⟩
    exact ⟨O, hO, ω, hω, nonempty_iso_of_pairing hX hjX hjY hfc hFc ε hε Af⟩
  · obtain ⟨hP, hp, hq'⟩ := isSchemeAlmostFiniteType_fibreProduct hX hY hY' hf hg
    exact ⟨hP, hp, hq', fun jY' jP _ _ Fg Fp Fq hFg hFp hFq =>
      ⟨exists_pushforwardTransformation hX hY hY' hP hFq hFf hFp hFg, fun α hα Gp Ap =>
        hα.isExchangeEquivalence Ap Af hX hY hY' hf hg⟩⟩

end DerivedGeometry.Prestack
