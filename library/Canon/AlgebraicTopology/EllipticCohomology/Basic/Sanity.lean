import Canon.AlgebraicGeometry.Surface.Classification.Sanity
import Canon.AlgebraicTopology.Chromatic.Landweber.Sanity
import Canon.AlgebraicTopology.EllipticCohomology.Basic
import Canon.Lemmas.ComplementaryLemmas.EtaleUnits
import Mathlib.AlgebraicGeometry.Geometrically.Connected

noncomputable section

universe u

open CategoryTheory Opposite TopPair TensorProduct AlgebraicGeometry

namespace ComplementaryLemmas

open Limits

/-- `H⁰(X, 𝔾_m)` is the group of invertible functions on `X`. -/
theorem nonempty_unitsCohomology_zero_iso (X : Scheme.{u}) : Nonempty
    ((unitsCohomology 0).obj (op X) ≅ .of (ULift.{u + 1} (Additive Γ(X, ⊤)ˣ))) :=
  ⟨(Functor.rightDerivedZeroIsoSelf (sheafToPresheaf Scheme.etaleTopology.{u}
      AddCommGrpCat.{u + 1} ⋙ (evaluation _ _).obj (op X))).app unitsSheaf ≪≫
    ((isoSheafify _ EtaleUnits.isSheaf_units).app (op X)).symm⟩

/-- The cohomology of the empty scheme vanishes. -/
theorem isZero_unitsCohomology (X : Scheme.{u}) [IsEmpty X] (n : ℕ) :
    IsZero ((unitsCohomology n).obj (op X)) := by
  obtain ⟨I⟩ := HasInjectiveResolution.out (Z := unitsSheaf.{u})
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj _ n)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ (Sheaf.isTerminalOfBotCover _ X
    (Scheme.bot_mem_grothendieckTopology X)).isZero

/-- A map of functors that is injective at `B` has no kernel at `B`. -/
theorem isZero_kernel_obj {C : Type*} [Category C] {F G : C ⥤ AddCommGrpCat.{u}} (η : F ⟶ G)
    (B : C) [Mono (η.app B)] : IsZero ((kernel η).obj B) :=
  IsZero.of_mono_eq_zero (NatTrans.app (kernel.ι η) B) <| (cancel_mono (η.app B)).1 <| by
    rw [← NatTrans.comp_app, kernel.condition, Limits.zero_comp]
    rfl

variable {R : CommRingCat.{u}} (X : Over (Spec R)) (B : CommAlgCat.{u} R)

/-- The groups `H²(X ×_R Spec B, 𝔾_m)`. -/
abbrev brauerFunctor : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u + 1} :=
  (commAlgCatEquivUnder R).functor ⋙
    ((Over.opEquivOpUnder R).inverse ⋙ Over.post Scheme.Spec).rightOp ⋙
    (Over.pullback X.hom ⋙ Over.forget X.left).op ⋙ unitsCohomology 2

/-- The formal Brauer group has only the unit over reduced algebras, such as fields. -/
theorem isZero_formalBrauerGroup_of_isReduced [IsReduced B] :
    IsZero ((formalBrauerGroup X).obj B) := by
  have : IsIso ((augmentation R).app B) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun r => ?_⟩
    · have hb : Ideal.Quotient.mk (nilradical B) x.1.2 = Ideal.Quotient.mk (nilradical B) y.1.2 :=
        x.2.symm.trans ((congrArg (algebraMap R (B ⧸ nilradical B)) h).trans y.2)
      exact Subtype.ext (Prod.ext h
        (sub_eq_zero.1 (mem_nilradical.1 (Ideal.Quotient.eq.1 hb)).eq_zero))
    · exact ⟨⟨(r, algebraMap R B r), rfl⟩, rfl⟩
  have : Mono ((Functor.whiskerRight (augmentation R) (brauerFunctor X)).app B) :=
    inferInstanceAs (Mono ((brauerFunctor X).map ((augmentation R).app B)))
  exact isZero_kernel_obj _ B

/-- The empty scheme has the trivial formal Brauer group. -/
theorem isZero_formalBrauerGroup_of_isEmpty [IsEmpty X.left] :
    IsZero ((formalBrauerGroup X).obj B) :=
  have : Mono ((Functor.whiskerRight (augmentation R) (brauerFunctor X)).app B) :=
    (@isZero_unitsCohomology _ (Function.isEmpty ((Over.pullback X.hom).obj _).hom) 2).mono _
  isZero_kernel_obj _ B

end ComplementaryLemmas

namespace EllipticCohomologyTheory

open TopCat in
/-- Degenerate case: over the zero ring every elliptic cohomology theory is Landweber-exact, as the
empty scheme is flat over the moduli stack of formal groups. -/
theorem isLandweberExact_of_subsingleton
    {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}} (E : EllipticCohomologyTheory μ) [Subsingleton E.R] :
    E.IsLandweberExact :=
  have : Subsingleton (E.A.coeff 0) := E.coeffIso.commRingCatIsoToRingEquiv.toEquiv.subsingleton
  ComplementaryLemmas.isLandweberExactGroup_of_subsingleton _

/-- Example: the zero theory, with the empty curve over the zero ring, is a Landweber-exact elliptic
cohomology theory. -/
theorem nonempty_landweberExact :
    Nonempty (LandweberEllipticCohomologyTheory QuillenFormalGroupSanity.segreMap.{0}) :=
  have : Subsingleton zero.R := inferInstanceAs (Subsingleton PUnit)
  ⟨⟨zero, isLandweberExact_of_subsingleton _⟩⟩

end EllipticCohomologyTheory

namespace K3Spectrum

open TopCat QuillenFormalGroupSanity

variable {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
  infiniteComplexProjectiveSpace.{u}} (T : K3Spectrum μ)

/-- The formal group of a K3 spectrum has only the unit over reduced algebras. -/
theorem subsingleton_formalGroup (B : CommAlgCat.{u} (T.A.coeff 0)) [IsReduced B] :
    Subsingleton (T.formalGroup.toFunctor.obj B) := by
  have : Subsingleton (ULift.{u + 1} (T.formalGroup.toFunctor.obj B)) :=
    AddCommGrpCat.subsingleton_of_isZero
      ((ComplementaryLemmas.isZero_formalBrauerGroup_of_isReduced T.X B).of_iso (T.formalIso.app B).symm)
  exact Equiv.ulift.symm.subsingleton

/-- Non-instance: the base `Spec A⁰(∗)` itself is not the surface of a K3 spectrum with `A⁰(∗) ≠ 0`:
it is smooth of relative dimension `0`, not `2`. -/
theorem subsingleton_of_X_eq_base (hX : T.X = Over.mk (𝟙 (Spec (.of (T.A.coeff 0))))) :
    Subsingleton (T.A.coeff 0) := by
  by_contra hR
  rw [not_subsingleton_iff_nontrivial] at hR
  have h := T.smooth
  rw [hX] at h
  have h' : SmoothOfRelativeDimension 2 (Spec.map (𝟙 (CommRingCat.of (T.A.coeff 0)))) := by
    rw [Spec.map_id]; exact h
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)] at h'
  obtain ⟨s, hs, H⟩ := h'
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (T.A.coeff 0)
  have := hm.isPrime
  obtain ⟨t, ht, htm⟩ : ∃ t ∈ s, t ∉ m := by
    by_contra! hc
    exact hm.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
  have hu : IsUnit (algebraMap (T.A.coeff 0) (Localization.AtPrime m) t) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m t).2 htm
  have : Nontrivial (Localization.Away t) :=
    (IsLocalization.Away.lift (S := Localization.Away t) t hu).domain_nontrivial
  have H1 := H t ht
  simp only [CommRingCat.hom_id, RingHom.comp_id] at H1
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at H1
  have hr : Module.rank (Localization.Away t) Ω[Localization.Away t⁄T.A.coeff 0] = (2 : ℕ) :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 2
  rw [rank_subsingleton'] at hr
  simp at hr

/-- The surface of a K3 spectrum has geometrically connected fibres. -/
theorem geometricallyConnected : GeometricallyConnected T.X.hom := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.2 fun K _ y => ?_⟩
  obtain ⟨-, -, -, _, -⟩ := T.isK3Surface K y
  infer_instance

/-- The geometric fibres of the surface of a K3 spectrum are minimal models: their canonical
divisor `0` is nef. -/
theorem isMinimalModel_fibre (K : Type u) [Field K] [IsAlgClosed K]
    (y : Spec (.of K) ⟶ Spec (.of (T.A.coeff 0))) :
    IsMinimalModel (Limits.pullback.snd T.X.hom y) :=
  ClassificationSanity.isMinimalModel_of_isK3Surface (T.isK3Surface K y)

/-- Degenerate case: the zero theory with the empty surface over the zero ring. -/
def zero : K3Spectrum segreMap.{0} :=
  have : Subsingleton (zeroTheory.{0}.coeff 0) := inferInstanceAs (Subsingleton PUnit)
  have he : IsEmpty (Spec (.of (zeroTheory.{0}.coeff 0))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum (zeroTheory.{0}.coeff 0)))
  { A := zeroTheory
    isEven := EllipticCohomologyTheory.zero.isEven
    weaklyPeriodic := EllipticCohomologyTheory.zero.weaklyPeriodic
    X := Over.mk (𝟙 _)
    isProper := inferInstanceAs (IsProper (𝟙 _))
    smooth := ⟨fun x => he.elim x⟩
    isK3Surface := fun K _ y => he.elim (y (IsLocalRing.closedPoint K))
    formalGroup := zeroQuillenSegre
    formalIso :=
      have hB (B) := @ComplementaryLemmas.isZero_formalBrauerGroup_of_isEmpty _ (Over.mk (𝟙 _)) B he
      NatIso.ofComponents (fun B => (hB B).iso
        (@AddCommGrpCat.isZero_of_subsingleton (.of (ULift.{1} PUnit.{1}))
          (inferInstanceAs (Subsingleton (ULift.{1} PUnit.{1})))))
        fun _ => (hB _).eq_of_src _ _ }

end K3Spectrum
