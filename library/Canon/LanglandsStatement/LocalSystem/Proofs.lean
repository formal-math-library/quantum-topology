import Canon.LanglandsStatement.LocalSystem.Statements
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityInverseImage
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LocalSystemsAtlas
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ConeClosed
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.TangentCohomology
import Canon.Lemmas.LanglandsSpectral.LS.DeRhamChartCohomology
import Canon.Lemmas.LanglandsSpectral.LS.EvaluationChange
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.FieldBundlePoints
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.FieldPointTransport
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.PairingClauses
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsSpectral.LS.SingularityFibreDual
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FieldsAssembly
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpConical
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport

/-!
# The stack of local systems: proof
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsSpectral

namespace LanglandsStatement

section Family

open SSet (hoObj edgeClass)

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {C : Type (u + 1)}

/-- The singularities at a family of points over constant algebras are the sections, with a
support condition and inverse images read on the pairings. -/
private theorem exists_singularityFibre_clauses (K : C → CommAlgCat.{u} k)
    (hK : ∀ A, IsField (K A))
    (σ : C → Y.points _⦋0⦌) (hv : ∀ A, Y.proj.app _ (σ A) = constantVertex (K A))
    (hft : ∀ y : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y)))
    (hchart : ∀ A (w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌),
      Nonempty (hoObj w.1.1 ≅ hoObj (σ A)) → Nonempty (Prestack.SmoothChartAt Y w))
    {S : C → Type u} [∀ A, AddCommGroup (S A)] [∀ A, Module (K A) (S A)]
    [∀ A, Module.IsReflexive (K A) (S A)]
    (β : ∀ A (m : ℕ),
      ShiftDeformation (K A) (Fin m → K A) (σ A) → S A →ₗ[K A] (Fin m → K A))
    (hβ : ∀ A, IsDeformationPairing (β A)) (N : Prestack.SupportCondition Y)
    (P : ∀ A, S A → Prop)
    (hP : ∀ A (w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (a : hoObj w.1.1 ≅ hoObj (σ A))
      (θ : CommDGAlgCat.zeroHomology
        (algebraOf ((Prestack.dgPoints.algebra Y).app _ w)).1 ≃ₐ[k] K A)
      (s : S A) (Λ : Prestack.chartFunctionals Y w (θ : _ →+* K A)),
      Prestack.dgPoints.IsEvaluationAlong a.hom θ.toAlgHom →
      (∀ (c : Prestack.SmoothChartAt Y w)
        (G : FreeGenerators (algebraOf ((Prestack.dgPoints.algebra Y).app _ c.chart.1)).1) f
        (d : ShiftDeformation (K A) (Fin 1 → K A) (σ A)),
        d.IsPushforward (chartClass c a.hom)
          (G.shiftMap (θ.toAlgHom.comp (CommDGAlgCat.zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
            fun _ => (1 : Fin 1 → K A)) →
          (Λ.1 c).1 (DGModule.homClass f) = β A 1 d s 0) →
        haveI := (hK A).isDomain
        (Prestack.LiesInOnCharts Y w _ N Λ ↔ P A s))
    (Hom : C → C → Type u) (γ : ∀ {A A'}, Hom A A' → (K A →ₐ[k] K A'))
    (μ : ∀ {A A'}, Hom A A' → (hoObj (σ A) ⟶ hoObj (σ A')))
    (hμ : ∀ {A A'} (m : Hom A A') {v : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {h : hoObj v.1.1 ⟶ hoObj (σ A)}
      {θ : CommDGAlgCat.zeroHomology
        (algebraOf ((Prestack.dgPoints.algebra Y).app _ v)).1 →ₐ[k] K A},
      Prestack.dgPoints.IsEvaluationAlong h θ →
        Prestack.dgPoints.IsEvaluationAlong (h ≫ μ m) ((γ m).comp θ))
    (R : ∀ {A A'}, Hom A A' → S A → S A' → Prop)
    (hR : ∀ {A A'} (m : Hom A A') s s', R m s s' →
      ∀ d d', ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point) d' (d.map ≫ μ m)
        (resolutionProj _ ≫
          shiftNat (γ m) (coordinatewiseMap (γ m)) (coordinatewiseMap_smul (γ m)) 1) →
        β A' 1 d' s' 0 = γ m (β A 1 d s 0)) :
    ∃ (ι : ∀ A (w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌), (hoObj w.1.1 ≅ hoObj (σ A)) →
        (CommDGAlgCat.zeroHomology
          (algebraOf ((Prestack.dgPoints.algebra Y).app _ w)).1 ≃ₐ[k] K A))
      (Φ : ∀ A (w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (a : hoObj w.1.1 ≅ hoObj (σ A)),
        S A ≃ₗ[K A] Prestack.singularityFibre Y w (ι A w a : _ →+* K A)),
      (∀ A w a, Prestack.dgPoints.IsEvaluationAlong a.hom (ι A w a).toAlgHom) ∧
      (∀ A w a s, Prestack.LiesInCondition Y w _ N (Φ A w a s) ↔ P A s) ∧
      ∀ A A' (m : Hom A A') (w w' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) a a'
        (g : SSet.Edge w w'),
        edgeClass (g.map (Prestack.dgPoints.point Y)) ≫ a'.hom = a.hom ≫ μ m →
        ∀ s s', R m s s' →
          Prestack.IsPullbackFunctional g (γ m : K A →+* K A') (Φ A w a s) (Φ A' w' a' s') := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨ι, hι⟩ : ∃ ι : ∀ A (w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌),
      (hoObj w.1.1 ≅ hoObj (σ A)) → (CommDGAlgCat.zeroHomology
        (algebraOf ((Prestack.dgPoints.algebra Y).app _ w)).1 ≃ₐ[k] K A),
      ∀ A w a, Prestack.dgPoints.IsEvaluationAlong a.hom (ι A w a).toAlgHom :=
    ⟨fun A _ a => Prestack.dgPoints.evaluationEquiv (hv A) a,
      fun A _ a => Prestack.dgPoints.isEvaluationAlong_evaluationEquiv (hv A) a⟩
  choose Φ hΦ using fun A w a =>
    exists_linearEquiv_singularityFibre (S := S A) (hι A w a) hT hft hqs (hchart A w ⟨a⟩) (hβ A)
  choose Ψ hΨ using fun A w a =>
    Prestack.exists_linearEquiv_onCharts (ev := (ι A w a : _ →+* K A)) hT hft hqs
      (hchart A w ⟨a⟩) (Φ A w a)
  exact ⟨ι, Ψ, hι, fun A w a s =>
      haveI := (hK A).isDomain
      (Prestack.liesInCondition_iff_onCharts hT hft hqs (hK A) (hchart A w ⟨a⟩) (hΨ A w a s)).trans
        (hP A w a _ s _ (hι A w a) (hΦ A w a s)),
    fun A A' m w w' a a' g hg s s' hs =>
      (Prestack.isPullbackFunctional_iff_onCharts hT hft hqs (hchart A w ⟨a⟩) (hΨ A w a s)
        (hΨ A' w' a' s')).2 (isPullbackFunctional_of_pairing (hι A w a) (hι A' w' a') (γ m) (μ m)
          (fun hh => hμ m hh) g hg (fun d => β A 1 d s 0) (fun d => β A' 1 d s' 0)
          (hΦ A w a s) (hΦ A' w' a' s') (hR m s s' hs))⟩

end Family

/-- **The geometry of the stack of local systems.**

Route: Arinkin–Gaitsgory 10.2–10.6 and 11.1.  The classifying stack exists by
`exists_isUniversalMapTo_isDerivedStack`.  Bundles with connection as points over fields (10.2.5)
are `exists_fieldBundlePoints`.  The chart `exists_bundleChart_of_closedSubgroup`, for the group
itself and for its parabolic subgroups, replaces 10.4.1–10.4.3; that local systems are cut out by
the polar part (Corollary 10.5.11), with an atlas and smooth charts, is
`localSystems_presentation_of_bundleChart`, and quasi-smoothness (Proposition 10.4.5) and the affine
diagonal (10.4.3) follow by `IsZeroLocusStack.isQuasiSmoothStack` and
`IsZeroLocusStack.isArtinStack`.  The tangent complex (10.9) is
`IsComparedFieldPoints.exists_linear`.  The singularities (Corollary 10.4.7) are
`exists_singularityFibre_clauses`, with Serre duality by residues `localSystemDuality` on classes of
deformations.  The nilpotent points (11.1.1) are
`liesInCondition_nilpotentSupport_iff_of_bundleReadings`, by reduction to parabolic subgroups;
closedness (11.1.1) is `isClosed_nilpotentSupport_of_reductionClasses`, invariant polynomials at a
horizontal section being scalars as in Lemma 11.1.4 (`exists_invariantValues`), and the cone is
conical by `isConicalSupportCondition_nilpotentSupport`; the torus (11.2.6) is
`nilpotentSupport_eq_zeroSectionCondition`.  Departures: quasi-smoothness comes from the
presentation as a zero locus, not from the cotangent spaces; these come from deformations on two
coordinate charts and their gluing, not from the deformation theory of mapping stacks; poles of high
order on one chart replace simple poles at a point; singularities are described at points over
fields only. -/
theorem localSystems_geometry_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      let LS := localSystems X BG
      let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
      let fields : ObjectProperty (CommAlgCat.{u} k) := fun K => IsField K
      let bundles : ObjectProperty (LocalSystemPoint X G) := fun A =>
        IsField A.toBunPoint.algebra
      let discrete := nerveMap (fields.ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k
      let N := nilpotentSupport X H η
      let dgPts := (Prestack.dgPoints LS : SSet.{u + 1}) _⦋0⦌
      (Prestack.IsQuasiSmoothStack LS ∧ HasAffineDiagonal LS.proj ∧
        ∃ u : PUnit.{u + 2} → LS.points _⦋0⦌, Prestack.IsSmoothAtlas LS u) ∧
      (∃ e : (nerve bundles.FullSubcategory : SSet.{u + 1}) ⟶ Limits.pullback LS.proj discrete,
        IsEquivalenceOver
            (nerveMap (fields.lift (bundles.ι ⋙ LocalSystemPoint.toAlgebra X G) fun A => A.2))
            (Limits.pullback.snd LS.proj discrete) e ∧
        IsClassifyingPoints η e ∧
        let σ := fun A : bundles.FullSubcategory =>
          (e ≫ Limits.pullback.fst LS.proj discrete).app (op ⦋0⦌) (ComposableArrows.mk₀ A)
        let coadjoint := HopfAlgebra.coadjointComodule k H
        (∀ A : bundles.FullSubcategory,
          Prestack.IsTangentCohomology LS (σ A) A.1.toBunPoint.algebra
              (fun i => A.1.deRhamCohomology (HopfAlgebra.adjointComodule k H) (i + 1)) ∧
          (∃ w : dgPts,
            Nonempty (SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A))) ∧
          ∀ w : dgPts,
            Nonempty (SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A)) →
              Nonempty (Prestack.SmoothChartAt LS w)) ∧
        ∃ (ι : ∀ (A : bundles.FullSubcategory) (w : dgPts),
              (SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A)) →
              (CommDGAlgCat.zeroHomology
                  (algebraOf ((Prestack.dgPoints.algebra LS).app _ w)).1 ≃ₐ[k]
                A.1.toBunPoint.algebra))
          (Φ : ∀ (A : bundles.FullSubcategory) (w : dgPts)
              (a : SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A)),
              A.1.horizontalSections coadjoint ≃ₗ[A.1.toBunPoint.algebra]
                Prestack.singularityFibre LS w (ι A w a : _ →+* A.1.toBunPoint.algebra)),
          (∀ (A : bundles.FullSubcategory) w a,
            Prestack.dgPoints.IsEvaluationAlong a.hom (ι A w a).toAlgHom) ∧
          (∀ (A : bundles.FullSubcategory) w a s,
            haveI : IsDomain A.1.toBunPoint.algebra := IsField.isDomain A.2
            Prestack.LiesInCondition LS w _ N (Φ A w a s) ↔ A.1.IsNilpotentSection s) ∧
          ∀ (A A' : bundles.FullSubcategory) (m : A ⟶ A')
            (w w' : dgPts)
            (a : SSet.hoObj w.1.1 ≅ SSet.hoObj (σ A))
            (a' : SSet.hoObj w'.1.1 ≅ SSet.hoObj (σ A'))
            (g : SSet.Edge w w'),
            SSet.Truncated.HomotopyCategory.homMk (g.map ((Prestack.dgPoints LS).ι ≫
                CartesianMonoidalCategory.fst _ _)).toTruncated ≫ a'.hom =
              a.hom ≫ SSet.Truncated.HomotopyCategory.homMk
                ((nerve.edgeMk m).map (e ≫ Limits.pullback.fst LS.proj discrete)).toTruncated →
            ∀ (s : A.1.horizontalSections coadjoint) (s' : A'.1.horizontalSections coadjoint),
              LocalSystemPoint.pullbackSection m.hom coadjoint s.1 = s'.1 →
                Prestack.IsPullbackFunctional g (m.hom.toBunHom.map.hom : _ →+* _)
                  (Φ A w a s) (Φ A' w' a' s')) ∧
      Prestack.IsConicalSupportCondition LS N ∧
      ∀ (r : ℕ) (_ : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)),
        N = Prestack.zeroSectionCondition LS := by
  refine ⟨?_, fun BG η hη => ?_⟩
  · obtain ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
    exact ⟨⟨W, h.1⟩, η, h⟩
  have : Algebra.Smooth k H := hG.1
  have hLS := isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη
  -- `obtain` normalises the whole goal; eliminate by hand
  refine Exists.elim (exists_coordinateChartCover (X := X)) fun C hC =>
    Exists.elim (exists_fieldBundlePoints (X := X) hG hη) fun ψ h =>
    Exists.elim h fun ρ h => Exists.elim h fun hρ h => Exists.elim h fun fa h =>
      Exists.elim h fun g h => Exists.elim h fun f h => Exists.elim h fun e h => ?_
  refine ⟨⟨hLS.1, (isArtinStack_localSystems X hG BG η hη).2.1, hLS.2⟩, ⟨e, h.2.1,
      ⟨ψ, ρ, hρ, f, h.1.1, h.1.2.1, h.2.2.1, h.2.2.2.2.1⟩, ?_⟩,
    isConicalSupportCondition_nilpotentSupport X (isEquivalence_toAnimated k) hLS.1
      (fun H' _ _ π Z η' hπ hη' => isQuasiSmoothStack_localSystems_parabolic X hG H' π Z η' hπ hη')
      (isClosed_nilpotentSupport X hG hη),
    fun _ e' => nilpotentSupport_eq_zeroSectionCondition X (isEquivalence_toAnimated k) hη hLS.1
      e'⟩
  have hg := h.2.2.2.2.2.1
  refine hg.comparison.elim fun G hG' => hG'.elim fun L hL => ?_
  refine (exists_bundleClasses_readings (C := C) hC.1 hC.2.1 hC.2.2 hG hη h.1.1 h.1.2.2 h.1.2.1 hg
    hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1 hL.2.2.2.2.2).elim fun cls hc => ?_
  refine (exists_pairingClauses (μ := fun m => SSet.edgeClass
      ((nerve.edgeMk m).map (e ≫ Limits.pullback.fst _ _))) hG hη hg cls hc.1 hc.2.1
      (exists_reductionPairings_of_classes hL.1 hL.2.1 hL.2.2.1 h.1.2.2 h.1.2.1 hg cls hc.2.2)
      (fieldPoint_eq_bundlePoint h.2.2.2.2.2.2)
      (fun m => fieldEdgeClass_comp_eqToHom h.2.2.2.2.2.2 m)).elim fun β hβ => ?_
  have hv := proj_app_fst_eq_constantVertex (k := k) (Y := localSystems X BG) _ e h.2.1.1
  have hc := fun A : (fieldBundles X H).FullSubcategory =>
    nonempty_smoothChartAt_localSystems X hG BG η hη _ _ A.2 (hv A)
  refine ⟨fun A => ⟨(h.2.2.1.exists_linear h.1.2.1 h.2.2.2.2.1 hη A).elim fun _ h => h.elim
    fun _ h => h.elim fun _ h => h.2.2, exists_dgPoint_iso _, hc A⟩, ?_⟩
  have hrefl : ∀ A : (fieldBundles X H).FullSubcategory, Module.IsReflexive A.1.toBunPoint.algebra
      (A.1.horizontalSections (HopfAlgebra.coadjointComodule k H)) := fun A => by
    let := A.2.toField
    have := finite_horizontalSections A.1 A.2 (HopfAlgebra.coadjointComodule k H)
    infer_instance
  have key := exists_singularityFibre_clauses (k := k) (Y := localSystems X BG)
    (C := (fieldBundles X H).FullSubcategory)
    (fun A => A.1.toBunPoint.algebra) (fun A => A.2) _ hv
    (Prestack.finiteType_zeroHomology_smoothPoints hLS.1.2.1) hLS.1.isQuasiSmoothAlgebra hc
    (S := fun A => A.1.horizontalSections (HopfAlgebra.coadjointComodule k H)) β hβ.1
    (nilpotentSupport X H η) (fun A s => A.1.IsNilpotentSection s) hβ.2.2
    (fun A A' => A ⟶ A') (fun m => m.hom.toBunHom.map.hom)
    (fun m => SSet.edgeClass ((nerve.edgeMk m).map (e ≫ Limits.pullback.fst _ _)))
    (fun m _ _ _ hh =>
      isEvaluationAlong_comp_familyEdge (k := k) (Y := localSystems X BG) _ h.2.1.1 m hh)
    (fun m s s' => LocalSystemPoint.pullbackSection m.hom _ s.1 = s'.1)
    fun m s s' hs => hβ.2.1 _ _ m s s' hs
  refine key.elim fun ι h => h.elim fun Φ h => ?_
  -- at default transparency the comparison unfolds the singularities
  with_reducible_and_instances refine ⟨ι, Φ, h.1, h.2.1, ?_⟩
  with_reducible_and_instances refine fun A A' m w w' a a' g hg => h.2.2 A A' m w w' a a' g ?_
  exact hg

end LanglandsStatement

end
