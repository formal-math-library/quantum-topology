import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.AffineGroup.Torsor.ColimitDescent
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorFibres
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.Filtered.GroupoidColimit
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The classifying stack takes filtered colimits of algebras to colimits

Let `Z` be a classifying stack of an affine group `Spec H` of finite type over a field of
characteristic zero.  Its points over ordinary algebras are the torsors.  Every torsor over a
filtered colimit of algebras and every map between two come from a stage, uniquely at a later one,
and every torsor is étale locally trivial as the group is smooth.  So the groupoids of torsors,
and with them the points of `Z`, take filtered colimits of ordinary algebras to colimits.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.7.

## Main results

* `SSet.Eventual.isWeakEquivalence_start_target_of_fibrewise`: colimits pass along fibrewise weak
  equivalences.
* `DerivedGeometry.ClassicalPrestack.isWeakEquivalence_start_torsors`: torsors.
* `DerivedGeometry.isWeakEquivalence_start_classifyingStack_of_isColimit`,
  `DerivedGeometry.isWeakEquivalence_pointsAtStart_classifyingStack`: the classifying stack.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityCat HopfAlgebra

noncomputable section

namespace SSet.Eventual

variable {Y Y' S L : SSet.{u}} {p : Y ⟶ S} {p' : Y' ⟶ S}

/-- A fibrewise weak equivalence of left fibrations carries a colimit in its source to one in
its target. -/
theorem isWeakEquivalence_start_target_of_fibrewise {h₀ : L ⊗ Δ[1] ⟶ S}
    (hp : leftFibrations p) (hp' : leftFibrations p') (φ : Y ⟶ Y') (hφ : φ ≫ p' = p)
    (h : ∀ b : S _⦋0⦌,
      HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ (const (X := Δ[0]) b)))
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p h₀) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p' h₀) ι₀) := by
  have hz : leftFibrations (pullback.snd p h₀) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback p h₀) hp
  have hz' : leftFibrations (pullback.snd p' h₀) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback p' h₀) hp'
  let Φ := pullbackFibreMap φ hφ h₀
  have hΦ : Φ ≫ pullback.snd p' h₀ = pullback.snd p h₀ := pullbackFibreMap_snd φ hφ h₀
  have h₁ := isWeakEquivalence_fibre_pullbackFibreMap φ hφ h₀ h
  refine HigherCat.IsWeakEquivalence.of_comp_left (g := pullback.fst _ _)
    (leftFibrations.isWeakEquivalence_of_fibres
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ ι₀) hz)
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ ι₀) hz') _ (pullbackFibreMap_snd Φ hΦ ι₀)
      (isWeakEquivalence_fibre_pullbackFibreMap Φ hΦ ι₀ h₁)) ?_
  rw [show pullbackFibreMap Φ hΦ ι₀ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ from
    pullback.lift_fst _ _ _]
  exact hw.comp (leftFibrations.isWeakEquivalence_of_fibres hz hz' Φ hΦ h₁)

end SSet.Eventual

namespace DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {J : Type (u + 1)} [Category.{u} J] [IsFiltered J]
  [EssentiallySmall.{u} J] {F : J ⥤ CommAlgCat.{u} k} {c : Cocone F}

omit [CharZero k] [Algebra.FiniteType k H] in
/-- A map of torsors over a map of algebras has that map under it. -/
theorem LocallyTrivialTorsor.base_eq_of_isHomLift {a b : LocallyTrivialTorsor k H} {φ : a ⟶ b}
    {f : (LocallyTrivialTorsor.forget k H).obj a ⟶ (LocallyTrivialTorsor.forget k H).obj b}
    (h : (LocallyTrivialTorsor.forget k H).IsHomLift f φ) : f = φ.base :=
  have := h
  IsHomLift.eq_of_isHomLift (LocallyTrivialTorsor.forget k H) f φ

/-- **Torsors take filtered colimits of algebras to colimits.** -/
theorem ClassicalPrestack.isWeakEquivalence_start_torsors (hc : IsColimit c) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (ClassicalPrestack.torsors k H).pointsProjection
        (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone c)) ι₀) := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  refine SSet.Eventual.isWeakEquivalence_start_of_groupoid
    (LocallyTrivialTorsor.forget k H) c
    (ClassicalPrestack.torsors k H).exists_lift (ClassicalPrestack.torsors k H).existsUnique_factor
    (fun y hy => ?_) (fun {j a b y} m m' hm hm' => ?_)
    (fun {i j} f {a b y} χ χ' m hχ hχ' hm h => ?_)
  · obtain ⟨B, T, hT⟩ := y
    change B = c.pt at hy
    subst hy
    obtain ⟨j, T', ⟨e⟩⟩ := AffineTorsor.exists_stage hc T
    let a : LocallyTrivialTorsor k H :=
      ⟨F.obj j, T', T'.isLocallyTrivial_of_smooth⟩
    let m : a ⟶ ⟨c.pt, T, hT⟩ := ⟨c.ι.app j, e⟩
    exact ⟨j, a, m, IsHomLift.map (LocallyTrivialTorsor.forget k H) m⟩
  · obtain ⟨A, P, hP⟩ := a
    obtain ⟨A', Q, hQ⟩ := b
    obtain ⟨B, X, hX⟩ := y
    obtain rfl : A = F.obj j :=
      IsHomLift.domain_eq (LocallyTrivialTorsor.forget k H) (c.ι.app j) m
    obtain rfl : A' = F.obj j :=
      IsHomLift.domain_eq (LocallyTrivialTorsor.forget k H) (c.ι.app j) m'
    obtain rfl : B = c.pt :=
      IsHomLift.codomain_eq (LocallyTrivialTorsor.forget k H) (c.ι.app j) m
    obtain ⟨mb, mm⟩ := m
    obtain ⟨mb', mm'⟩ := m'
    obtain rfl : c.ι.app j = mb :=
      LocallyTrivialTorsor.base_eq_of_isHomLift hm
    obtain rfl : c.ι.app j = mb' :=
      LocallyTrivialTorsor.base_eq_of_isHomLift hm'
    obtain ⟨l, f, X', g, g', t, hg, hg'⟩ := AffineTorsor.Hom.exists_stage_cospan hc mm mm'
    let d : LocallyTrivialTorsor k H := ⟨F.obj l, X', hP.of_hom g⟩
    let φ : (⟨F.obj j, P, hP⟩ : LocallyTrivialTorsor k H) ⟶ d := ⟨F.map f, g⟩
    let ψ : (⟨F.obj j, Q, hQ⟩ : LocallyTrivialTorsor k H) ⟶ d := ⟨F.map f, g'⟩
    let n : d ⟶ ⟨c.pt, X, hX⟩ := ⟨c.ι.app l, t⟩
    exact ⟨l, f, d, φ, ψ, n, IsHomLift.map (LocallyTrivialTorsor.forget k H) φ,
      IsHomLift.map (LocallyTrivialTorsor.forget k H) ψ,
      IsHomLift.map (LocallyTrivialTorsor.forget k H) n,
      LocallyTrivialTorsor.Hom.ext (c.w f) hg, LocallyTrivialTorsor.Hom.ext (c.w f) hg'⟩
  · obtain ⟨A, P, hP⟩ := a
    obtain ⟨A', Q, hQ⟩ := b
    obtain ⟨B, X, hX⟩ := y
    obtain rfl : A = F.obj i :=
      IsHomLift.domain_eq (LocallyTrivialTorsor.forget k H) (F.map f) χ
    obtain rfl : A' = F.obj j :=
      IsHomLift.codomain_eq (LocallyTrivialTorsor.forget k H) (F.map f) χ
    obtain rfl : B = c.pt :=
      IsHomLift.codomain_eq (LocallyTrivialTorsor.forget k H) (c.ι.app j) m
    obtain ⟨χb, g⟩ := χ
    obtain ⟨χb', g'⟩ := χ'
    obtain ⟨mb, t⟩ := m
    obtain rfl : F.map f = χb :=
      LocallyTrivialTorsor.base_eq_of_isHomLift hχ
    obtain rfl : F.map f = χb' :=
      LocallyTrivialTorsor.base_eq_of_isHomLift hχ'
    obtain rfl : c.ι.app j = mb :=
      LocallyTrivialTorsor.base_eq_of_isHomLift hm
    obtain ⟨l, u', hu⟩ := AffineTorsor.Hom.exists_stage_eq hc g g' t
      (congrArg (fun z : LocallyTrivialTorsor.Hom _ _ => z.map.toAlgHom) h)
    let d : LocallyTrivialTorsor k H :=
      ⟨F.obj l, Q.baseChange (F.map u').hom, hQ.of_hom (Q.baseChangeHom (F.map u').hom)⟩
    let s : (⟨F.obj j, Q, hQ⟩ : LocallyTrivialTorsor k H) ⟶ d :=
      ⟨F.map u', Q.baseChangeHom (F.map u').hom⟩
    exact ⟨l, u', d, s, IsHomLift.map (LocallyTrivialTorsor.forget k H) s,
      LocallyTrivialTorsor.Hom.ext rfl hu⟩

/-- **A classifying stack takes filtered colimits of ordinary algebras to colimits.** -/
theorem isWeakEquivalence_start_classifyingStack_of_isColimit {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η) (hc : IsColimit c) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Z.proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone c ≫
        animatedAlgebras.ofAlgebraFunctor k)) ι₀) := by
  obtain ⟨ψ, -, hψ⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη)
  let sq := IsPullback.of_hasPullback Z.proj (animatedAlgebras.ofAlgebraFunctor k)
  rw [← Eventual.isWeakEquivalence_start_comp_iff sq]
  let φ : (ClassicalPrestack.torsors k H).points ⟶
      pullback Z.proj (animatedAlgebras.ofAlgebraFunctor k) :=
    pullback.lift ψ.left (ClassicalPrestack.torsors k H).pointsProjection (Over.w ψ)
  have hφ : φ ≫ pullback.snd _ _ = (ClassicalPrestack.torsors k H).pointsProjection :=
    pullback.lift_snd _ _ _
  have hφ₁ : φ ≫ pullback.fst _ _ = ψ.left := pullback.lift_fst _ _ _
  refine Eventual.isWeakEquivalence_start_target_of_fibrewise
    (ClassicalPrestack.leftFibrations_pointsProjection _)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ Z.property) φ hφ
    (fun A => ?_) (ClassicalPrestack.isWeakEquivalence_start_torsors hc)
  let e := pullbackLeftPullbackSndIso Z.proj (animatedAlgebras.ofAlgebraFunctor k)
      (SSet.const (X := Δ[0]) A) ≪≫ pullback.congrHom rfl (SSet.const_comp _ _)
  refine HigherCat.IsWeakEquivalence.of_comp_right (g := e.hom)
    (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp (hψ A)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [pullback.lift_fst, Category.assoc, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
    pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst,
    pullbackFibreMap_fst_assoc, hφ₁]

/-- **A classifying stack takes filtered colimits of ordinary algebras to colimits**: the points
over the diagram include in those over the cocone by a weak homotopy equivalence. -/
theorem isWeakEquivalence_pointsAtStart_classifyingStack {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η) (hc : IsColimit c) :
    SSet.IsWeakEquivalence (Prestack.pointsAtStart Z
      (nerveCocone c ≫ animatedAlgebras.ofAlgebraFunctor k)) :=
  (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    ((Prestack.isWeakEquivalence_fst_iff_pointsAtStart Z _ rfl).1
      (isWeakEquivalence_start_classifyingStack_of_isColimit hη hc))

end DerivedGeometry

end
