import Canon.DerivedGeometry.AffineMorphism.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.DerivedGeometry.SchematicMap
import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.DerivedGeometry.AffineOpenBaseChange
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemePointsSheaf
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteEdges
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothPointsAux
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineScheme
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Smooth
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.FurtherNotions.DerivedSchemes.ClosedAgreement
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledLine
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.DerivedGeometry.OpensOfOpens
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineSchematic
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineStack
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledCharts
import Canon.Lemmas.FurtherNotions.DerivedSchemes.PuncturedSpace
import Canon.Lemmas.FurtherNotions.DerivedSchemes.SmoothCover
import Canon.Lemmas.FurtherNotions.DerivedSchemes.UngluedCover
import Canon.Lemmas.DerivedGeometry.InitialPointCharts
import Canon.Lemmas.ComplementaryLemmas.DerivedScheme.StackInvariance

/-!
# Tests for smooth schematic and separated maps

* The base changes of an identity map to affines are affine and smooth, and if the ground ring
  contains `ℚ` an identity map is smooth schematic (`isSmoothSchematic_id`).
* A prestack is smooth schematic over the point exactly when it is separated, its base changes to
  affines satisfy descent, and affine opens, smooth over the ground ring, cover it
  (`isSmoothSchematic_toPoint_iff`), and then it is a derived stack
  (`isDerivedStack_of_isSmoothSchematic`) and its underlying scheme is smooth
  (`smooth_of_isSmoothSchematic`).
* `Spec B` is smooth schematic over the point exactly when the algebra `B` is smooth
  (`isSmoothSchematic_toPoint_spec_iff`): the affine line is (`isSmoothSchematic_line`), although it
  is not étale, and `Spec 𝔽₂ ⟶ Spec ℤ` is not (`not_isSmoothSchematic_spec_zmod_two`).
* The line with doubled origin is covered by finitely many smooth affine opens and not affine
  (`isSmoothSchematic_doubledLine`).
* A left fibration is separated exactly when its diagonal `V ⟶ V ×_X V` is a closed immersion
  (`isSeparatedMap_iff`); composites and base changes of separated maps are separated
  (`isSeparatedMap_comp`, `isSeparatedMap_of_isPullback`).
* Affine maps are separated (`isSeparatedMap_of_isAffineMorphism`), so every `Spec A` is separated
  over the point (`isSeparatedMap_toPoint_spec`).
* A prestack without points is separated over every prestack
  (`isSeparatedMap_of_isEmpty`); two points over every algebra are not separated over the point
  (`not_isSeparatedMap_twoPoints`).
* The line with doubled origin is not separated (`not_isSeparatedMap_doubledLine`), although its
  diagonal is affine (`isDiagonalAffine_doubledLine`).
-/

namespace DerivedGeometry.SchematicMapSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat animatedAlgebras DiscreteValues
  MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

noncomputable section

variable {k : Type u} [CommRing k]

/-- An affine map is separated. -/
theorem isSeparatedMap_of_isAffineMorphism {V X : Prestack k} {f : V ⟶ X}
    (hf : IsAffineMorphism (Prestack.Hom.points f)) : Prestack.IsSeparatedMap f := by
  intro x
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  obtain ⟨c, hc⟩ := hf x
  have hl : leftFibrations (Prestack.baseChangeProj f x) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp
      ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _) V.proj
      (MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
        (isPullback_fibreProduct (Prestack.Hom.points f) _).flip
        (altSlice.leftFibrations_forget _)) V.property
  exact isAffineMorphismWith_diagonal FurtherNotions.hasPushouts_animatedAlgebras
    ⟨_, isStronglyInitial_ofAlgebra⟩ hl hc

/-- An initial vertex stays initial in the full subcomplex on all vertices. -/
theorem isStronglyInitial_univ {Y : SSet.{u + 1}} {c : Y _⦋0⦌} (hc : IsStronglyInitial c) :
    IsStronglyInitial (X := (InfinityCat.fullSubcomplex Y Set.univ : SSet.{u + 1}))
      ⟨c, fun _ => trivial⟩ := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hc n (σ ≫ (InfinityCat.fullSubcomplex Y Set.univ).ι)
    (congrArg (fun d : (InfinityCat.fullSubcomplex Y Set.univ : SSet.{u + 1}) _⦋0⦌ => d.1) hσ)
  refine ⟨Subcomplex.lift τ (fun _ _ _ _ => trivial), ?_⟩
  ext d b
  exact Subtype.ext (congrFun (congrArg
    (fun φ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ _ => (φ.app d : _ → _)) hτ) b)

/-- Over a ground ring that contains `ℚ`, a map is smooth schematic if its base changes to affines
are affine and smooth. -/
theorem isSmoothSchematic_of_forall [Algebra ℚ k] {V X : Prestack k} {f : V ⟶ X}
    (hf : ∀ x : X.points _⦋0⦌,
      ∃ c : (pointFibreProduct (Prestack.Hom.points f) x : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial c ∧ IsSmooth (X.proj.app _ (pointFibreProduct.edge c))) :
    Prestack.IsSmoothSchematic f := by
  refine ⟨isSeparatedMap_of_isAffineMorphism fun x => (hf x).imp fun _ => And.left, fun x => ?_⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  obtain ⟨c, hc, hs⟩ := hf x
  have hl : leftFibrations (Prestack.baseChangeProj f x) :=
    FurtherNotions.leftFibrations_baseChange V.property (Prestack.Hom.points f) x
  exact ⟨FurtherNotions.isDerivedStack_of_isStronglyInitial hl hc, PUnit, fun _ => Set.univ,
    fun _ => ⟨fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
      ⟨c, fun _ => trivial⟩, isStronglyInitial_univ hc, hs⟩, fun _ _ => ⟨⟨⟩, trivial⟩⟩

/-- Example: the base changes of an identity map to affines are identities of affines, so affine and
smooth, and if the ground ring contains `ℚ` an identity map is smooth schematic. -/
theorem isSmoothSchematic_id (X : Prestack k) [Quasicategory X.points] :
    (∀ x : X.points _⦋0⦌,
      ∃ c : (pointFibreProduct (Prestack.Hom.points (𝟙 X)) x : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial c ∧ IsSmooth (X.proj.app _ (pointFibreProduct.edge c))) ∧
    ∀ [Algebra ℚ k], Prestack.IsSmoothSchematic (𝟙 X) := by
  refine (and_iff_left_of_imp fun h => ?_).2 fun x => ?_
  · intro _
    exact isSmoothSchematic_of_forall h
  let e := altSlice.coconeVertexOf (p := (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X.points))
    (SSet.const x) x (comp_const _ _) (comp_const _ _)
  let P := pointFibreProduct (Prestack.Hom.points (𝟙 X)) x
  let c : (P : SSet.{u + 1}) _⦋0⦌ := ⟨((altSlice.forget _).app _ e, e), rfl⟩
  refine ⟨c, fun n σ hσ => ?_, ?_⟩
  · let σ' : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ P := σ
    obtain ⟨τ, hτ⟩ := HomInitial.isStronglyInitial_identity x n (σ' ≫ P.ι ≫ snd _ _)
      (congrArg (fun d : (P : SSet.{u + 1}) _⦋0⦌ => d.1.2) hσ)
    let τ' : (Δ[n + 1] : SSet.{u + 1}) ⟶ P := yonedaEquiv.symm
      ⟨(yonedaEquiv (τ ≫ altSlice.forget _), yonedaEquiv τ), SSet.yonedaEquiv_comp _ _⟩
    refine ⟨τ', ?_⟩
    ext d b
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine ((congrFun (congrArg (fun φ : Δ[n + 1] ⟶ _ => (φ.app d : _ → _))
        (yonedaEquiv.symm_apply_apply (τ ≫ altSlice.forget _))) (b.1 : Δ[n + 1].obj d)).trans
        ?_)
      exact (congrArg ((altSlice.forget _).app d) (congrFun (congrArg
        (fun φ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ _ => (φ.app d : _ → _)) hτ) b)).trans
        (σ'.app d b).2.symm
    · exact (congrFun (congrArg (fun φ : Δ[n + 1] ⟶ _ => (φ.app d : _ → _))
        (yonedaEquiv.symm_apply_apply τ)) (b.1 : Δ[n + 1].obj d)).trans
          (congrFun (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ _ => (φ.app d : _ → _)) hτ) b)
  · have hd : yonedaEquiv (lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫ e.1.1) = X.points.σ 0 x := by
      change yonedaEquiv (lift (lift (SSet.const _) (SSet.const _)) (𝟙 _) ≫ (fst _ _ ▷ Δ[1]) ≫
        SSet.const x) = _
      rw [comp_const, comp_const]
      exact congrArg (fun φ => X.points.map φ x)
        (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
    show IsSmooth (X.proj.app _ (pointFibreProduct.edge c))
    rw [show pointFibreProduct.edge c = X.points.σ 0 x from hd,
      show X.proj.app _ (X.points.σ 0 x) = (animatedAlgebras k).σ 0 (X.proj.app _ x) from
        NatTrans.naturality_apply X.proj _ x]
    exact isSmooth_σ _

/-- A separated map of prestacks whose base changes to affines satisfy descent is smooth schematic
if opens cover its source on each of which it is affine with smooth base changes. -/
theorem isSmoothSchematic_of_cover {V X : Prestack k} {f : V ⟶ X} {ι : Type u}
    {P : ι → Set (V.points _⦋0⦌)} (hsep : Prestack.IsSeparatedMap f)
    (hst : ∀ x : X.points _⦋0⦌, IsDerivedStack (Over.mk (Prestack.baseChangeProj f x)))
    (hP : ∀ i, IsZariskiOpen (piZero k) V.proj (P i))
    (hcov : ∀ x, IsField (pointRing (piZero k) V.proj x) → ∃ i, x ∈ P i)
    (hf : ∀ i, IsAffineMorphismWith X.proj {e | IsSmooth e}
      ((InfinityCat.fullSubcomplex V.points (P i)).ι ≫ Prestack.Hom.points f)) :
    Prestack.IsSmoothSchematic f := ⟨hsep, fun x =>
  ⟨hst x, ι, fun i => {v | v.1.1 ∈ P i}, fun i => ⟨by
    have h := (hP i).preimage (piZero k) ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _)
    rwa [Category.assoc] at h,
    exists_isStronglyInitial_preimage (S := {e | IsSmooth (X.proj.app _ e)})
      ((hf i).exists_initial x)⟩,
    fun v hv => hcov v.1.1 hv⟩⟩

/-- A prestack that is smooth schematic over the point is covered by affine opens whose algebras are
smooth over the ground ring. -/
theorem exists_smooth_cover_of_isSmoothSchematic {V : Prestack k}
    (h : Prestack.IsSmoothSchematic (Prestack.toPoint V)) :
    ∃ (ι : Type u) (y : ι → V.points _⦋0⦌),
      (∀ i, V.IsAffineOpenPoint (y i) ∧ IsSmoothOverBase (V.proj.app _ (y i))) ∧
        ∀ x, IsField (pointRing (piZero k) V.proj x) → ∃ i, Nonempty (SSet.Edge (y i) x) := by
  obtain ⟨ι, P, hP, hcov⟩ := (h.2 (animatedAlgebras.ofAlgebra (k := k) k)).2
  choose hPo c hc hs using hP
  obtain ⟨hy, hcov'⟩ := Prestack.isAffineOpenPoint_of_pointFibreProduct (V := V)
    isStronglyInitial_ofAlgebra hPo c hc hcov
  exact ⟨ι, _, fun i => ⟨hy i, SSet.Edge.mk (pointFibreProduct.edge (c i).1)
    (AffineMorphismSanity.edge_source _ _ _) (AffineMorphismSanity.edge_target _ _ _), hs i⟩, hcov'⟩

/-- **A prestack that is smooth schematic over the point is a derived stack**: it is its own base
change to the ground ring. -/
theorem isDerivedStack_of_isSmoothSchematic {V : Prestack k}
    (h : Prestack.IsSmoothSchematic (Prestack.toPoint V)) : IsDerivedStack V.obj := by
  have hW := (h.2 (animatedAlgebras.ofAlgebra (k := k) k)).1
  have ht := Prestack.trivialFibrations_fst_pointFibreProduct (V := V) isStronglyInitial_ofAlgebra
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations ht
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations V.property
  have : Quasicategory (pointFibreProduct V.proj (animatedAlgebras.ofAlgebra (k := k) k) :
      SSet.{u + 1}) := quasicategory_of_leftFibrations hW.1
  have hsV : s ≫ Prestack.baseChangeProj (Prestack.toPoint V) (animatedAlgebras.ofAlgebra k) =
      V.proj := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.proj) hs).trans
        (Category.id_comp _))
  exact ComplementaryLemmas.DerivedScheme.isDerivedStack_of_isEquivalence
    (X := ⟨_, hW.1⟩) (ObjectProperty.homMk (Over.homMk s hsV))
    ((isEquivalence_of_trivialFibration _ fun _ =>
      ht _ (MorphismProperty.monomorphisms.infer_property _)).of_comp_right
        (hs ▸ isEquivalence_identity _)) hW

/-- **A prestack is smooth schematic over the point exactly when it is separated, its base changes
to affines satisfy descent, and affine opens cover it whose algebras are smooth over the ground
ring.** -/
theorem isSmoothSchematic_toPoint_iff [Algebra ℚ k] {V : Prestack k} :
    Prestack.IsSmoothSchematic (Prestack.toPoint V) ↔
      Prestack.IsSeparatedMap (Prestack.toPoint V) ∧
      (∀ a : (Prestack.point k).points _⦋0⦌,
        IsDerivedStack (Over.mk (Prestack.baseChangeProj (Prestack.toPoint V) a))) ∧
      ∃ (ι : Type u) (y : ι → V.points _⦋0⦌),
        (∀ i, V.IsAffineOpenPoint (y i) ∧ IsSmoothOverBase (V.proj.app _ (y i))) ∧
          ∀ x, IsField (pointRing (piZero k) V.proj x) → ∃ i, Nonempty (SSet.Edge (y i) x) := by
  refine ⟨fun h => ⟨h.1, fun a => (h.2 a).1, exists_smooth_cover_of_isSmoothSchematic h⟩,
    fun ⟨hsep, hst, ι, y, hy, hcov⟩ => ?_⟩
  choose hy hs using hy
  choose P hPo hyP hi using hy
  choose e he using hs
  exact isSmoothSchematic_of_cover hsep hst hPo (fun x hx => (hcov x hx).imp fun i ⟨d⟩ =>
    (hPo i).mem_of_edge d ((vertex_mem_fullSubcomplex_iff _).1 (hyP i))) fun i =>
      isAffineMorphismWith_of_isSmooth
        (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (Prestack.point k).property
        (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
          (InfinityCat.leftFibrations_fullSubcomplex_ι _ fun _ _ => (hPo i).mem_of_edge) V.property)
        isStronglyInitial_ofAlgebra (hi i) (e i) (he i)

/-- **The scheme underlying a prestack that is smooth schematic over the point is smooth.** -/
theorem smooth_of_isSmoothSchematic {V : Prestack k} {X₀ : Over (Spec (CommRingCat.of k))}
    {e : (classicalPoints V.obj).left ⟶ schemePointsNerve X₀} (he : IsUnderlyingScheme V.obj X₀ e)
    (h : Prestack.IsSmoothSchematic (Prestack.toPoint V)) : Smooth X₀.hom := by
  obtain ⟨ι, y, hy, hcov⟩ := exists_smooth_cover_of_isSmoothSchematic h
  refine Prestack.smooth_of_affineOpenPoints he (fun i => (hy i).1) hcov fun i => ?_
  obtain ⟨-, d, hd⟩ := hy i
  exact RingHom.smooth_algebraMap.1
    (algebraMap_piZero_of_piZeroMap RingHom.Smooth.respectsIso d hd.2)

/-- An algebra `B` is smooth if `Spec B` is smooth schematic over the point. -/
theorem algebraSmooth_of_isSmoothSchematic {B : Type u} [CommRing B] [Algebra k B]
    (h : Prestack.IsSmoothSchematic (Prestack.toPoint (Prestack.Spec (ofAlgebra (k := k) B)))) :
    Algebra.Smooth k B := by
  obtain ⟨e, he⟩ := exists_isUnderlyingScheme_spec (ofAlgebra (k := k) B)
  obtain ⟨j⟩ := nonempty_piZero_ofAlgebra (k := k) B
  have : Algebra.Smooth k ((piZeroChain (ofAlgebra (k := k) B)).obj (0 : Fin 1)) :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1
      (smooth_of_isSmoothSchematic he h))
  exact Algebra.Smooth.of_equiv (CommAlgCat.algEquivOfIso j)

/-- **`Spec B` is smooth schematic over the point exactly when the algebra `B` is smooth.** -/
theorem isSmoothSchematic_toPoint_spec_iff [Algebra ℚ k] {B : Type u} [CommRing B] [Algebra k B] :
    Prestack.IsSmoothSchematic (Prestack.toPoint (Prestack.Spec (ofAlgebra (k := k) B))) ↔
      Algebra.Smooth k B := by
  have hA := AffineOpenPoints.isStronglyInitial_identityPoint (ofAlgebra (k := k) B)
  refine ⟨algebraSmooth_of_isSmoothSchematic, fun _ => ?_⟩
  have hs : IsSmoothOverBase ((Prestack.Spec (ofAlgebra (k := k) B)).proj.app _
      (Prestack.Spec.identityPoint _)) := by
    rw [Prestack.Spec.proj_identityPoint]
    exact ⟨DiscreteValues.ofAlgebraEdge (Algebra.ofId k B),
      isSmooth_discreteEdge (RingHom.smooth_algebraMap.2 inferInstance)⟩
  obtain ⟨e, he⟩ := hs
  have h : IsAffineMorphismWith (Prestack.point k).proj {e | IsSmooth e}
      (Prestack.Hom.points (Prestack.toPoint (Prestack.Spec (ofAlgebra (k := k) B)))) :=
    isAffineMorphismWith_of_isSmooth
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (Prestack.point k).property
      (Prestack.Spec (ofAlgebra (k := k) B)).property isStronglyInitial_ofAlgebra hA e he
  exact isSmoothSchematic_of_forall fun x => h.exists_initial x

/-- Example: the affine line is smooth schematic over the point. -/
theorem isSmoothSchematic_line [Algebra ℚ k] : Prestack.IsSmoothSchematic
    (Prestack.toPoint (Prestack.Spec (ofAlgebra (k := k) (Polynomial k)))) :=
  isSmoothSchematic_toPoint_spec_iff.2 {}

/-- An affine scheme on which a regular element of the ground ring vanishes is not smooth schematic,
as it is not flat. -/
theorem not_isSmoothSchematic_of_isSMulRegular {B : Type u} [CommRing B] [Algebra k B]
    [Nontrivial B] {x : k} (hx : IsSMulRegular k x) (h0 : algebraMap k B x = 0) :
    ¬ Prestack.IsSmoothSchematic (Prestack.toPoint (Prestack.Spec (ofAlgebra (k := k) B))) :=
  fun h => by
  have := algebraSmooth_of_isSmoothSchematic h
  have hB : IsSMulRegular B (algebraMap k B x) := IsSMulRegular.of_flat hx
  rw [h0] at hB
  exact one_ne_zero (hB (zero_smul B (1 : B) |>.trans (zero_smul B 0).symm))

/-- Non-example: `Spec 𝔽₂ ⟶ Spec ℤ` is not smooth schematic. -/
theorem not_isSmoothSchematic_spec_zmod_two : ¬ Prestack.IsSmoothSchematic
    (Prestack.toPoint (Prestack.Spec (ofAlgebra (k := ℤ) (ZMod 2)))) :=
  not_isSmoothSchematic_of_isSMulRegular (x := 2) (fun _ _ => mul_left_cancel₀ two_ne_zero)
    (by decide)

/-- Non-example: the origin of the line is not smooth schematic over the line. -/
theorem not_isSmoothSchematic_origin :
    ¬ Prestack.IsSmoothSchematic (Prestack.toPoint (Prestack.Spec (ofAlgebra (k := Polynomial ℚ)
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})))) := by
  have : Nontrivial (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) :=
    Ideal.Quotient.nontrivial_iff.2 fun h =>
      Polynomial.not_isUnit_X (Ideal.span_singleton_eq_top.1 h)
  exact not_isSmoothSchematic_of_isSMulRegular (x := Polynomial.X)
    (fun _ _ => mul_left_cancel₀ Polynomial.X_ne_zero)
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))

/-- **A map is separated exactly when its diagonal `V ⟶ V ×_X V` is a closed immersion.**  The
strict fibre product is the right one as the map is a left fibration. -/
theorem isSeparatedMap_iff {V X : Prestack k} {f : V ⟶ X}
    (hf : leftFibrations (Prestack.Hom.points f)) : Prestack.IsSeparatedMap f ↔
      IsAffineMorphismWith
        ((fibreProduct (Prestack.Hom.points f) (Prestack.Hom.points f)).ι ≫ fst _ _ ≫ V.proj)
        {e | Function.Surjective (piZeroMap e)} (diagonal (Prestack.Hom.points f)) := by
  have h := FurtherNotions.isAffineMorphismWith_diagonal_iff_forall hf X.property
  rw [Prestack.Hom.points_proj] at h
  exact ⟨fun H => h.2 fun x b hb => hb ▸ H x, fun H x => h.1 H x _ rfl⟩

/-- The same with Mathlib's pullback and diagonal. -/
theorem isSeparatedMap_iff_pullback {V X : Prestack k} {f : V ⟶ X}
    (hf : leftFibrations (Prestack.Hom.points f)) : Prestack.IsSeparatedMap f ↔
      IsAffineMorphismWith (Limits.pullback.fst (Prestack.Hom.points f) (Prestack.Hom.points f) ≫
        Prestack.Hom.points f ≫ X.proj) {e | Function.Surjective (piZeroMap e)}
        (Limits.pullback.diagonal (Prestack.Hom.points f)) := by
  rw [isSeparatedMap_iff hf, ← Prestack.Hom.points_proj f]
  exact FurtherNotions.isAffineMorphismWith_diagonal_iff hf X.property

/-- **A prestack is separated over the point exactly when its diagonal `V ⟶ V × V` is a closed
immersion.** -/
theorem isSeparatedMap_toPoint_iff {V : Prestack k} :
    Prestack.IsSeparatedMap (Prestack.toPoint V) ↔
      IsAffineMorphismWith ((fibreProduct V.proj V.proj).ι ≫ fst _ _ ≫ V.proj)
        {e | Function.Surjective (piZeroMap e)} (diagonal V.proj) :=
  isSeparatedMap_iff V.property

/-- The diagonal of a separated prestack is affine. -/
theorem isDiagonalAffine_of_isSeparatedMap {V : Prestack k}
    (h : Prestack.IsSeparatedMap (Prestack.toPoint V)) : V.IsDiagonalAffine := fun y =>
  ((isSeparatedMap_toPoint_iff.1 h).exists_initial y).imp fun _ => And.left

/-- Composites of separated maps are separated. -/
theorem isSeparatedMap_comp {V W X : Prestack k} {f : V ⟶ W} {g : W ⟶ X}
    (hf : leftFibrations (Prestack.Hom.points f)) (hg : leftFibrations (Prestack.Hom.points g))
    (h : Prestack.IsSeparatedMap f) (h' : Prestack.IsSeparatedMap g) :
    Prestack.IsSeparatedMap (f ≫ g) := by
  rw [isSeparatedMap_iff_pullback hf, ← Prestack.Hom.points_proj g] at h
  exact (isSeparatedMap_iff_pullback (f := f ≫ g) (MorphismProperty.comp_mem
    leftHornInclusions.{u + 1}.rlp _ _ hf hg)).2
      (FurtherNotions.isAffineMorphismWith_surjections_diagonal_comp hf hg X.property h
        ((isSeparatedMap_iff_pullback hg).1 h'))

/-- Base changes of separated maps are separated. -/
theorem isSeparatedMap_of_isPullback {V V' X X' : Prestack k} {f : V ⟶ X} {f' : V' ⟶ X'}
    {l : X' ⟶ X} {l' : V' ⟶ V} (hf : leftFibrations (Prestack.Hom.points f))
    (hl : leftFibrations (Prestack.Hom.points l))
    (sq : IsPullback (Prestack.Hom.points l') (Prestack.Hom.points f') (Prestack.Hom.points f)
      (Prestack.Hom.points l)) (h : Prestack.IsSeparatedMap f) : Prestack.IsSeparatedMap f' := by
  rw [isSeparatedMap_iff_pullback (MorphismProperty.of_isPullback
    (P := leftHornInclusions.{u + 1}.rlp) sq hf), ← Prestack.Hom.points_proj l]
  exact FurtherNotions.isAffineMorphismWith_diagonal_of_isPullback hf X.property sq hl
    ((isSeparatedMap_iff_pullback hf).1 h)

/-- Base changes of smooth schematic maps are smooth schematic. -/
theorem isSmoothSchematic_of_isPullback {V V' X X' : Prestack k} {f : V ⟶ X} {f' : V' ⟶ X'}
    {l : X' ⟶ X} {l' : V' ⟶ V} (hf : leftFibrations (Prestack.Hom.points f))
    (hl : leftFibrations (Prestack.Hom.points l))
    (sq : IsPullback (Prestack.Hom.points l') (Prestack.Hom.points f') (Prestack.Hom.points f)
      (Prestack.Hom.points l)) (h : Prestack.IsSmoothSchematic f) :
    Prestack.IsSmoothSchematic f' := by
  refine ⟨isSeparatedMap_of_isPullback hf hl sq h.1, fun x => ?_⟩
  obtain ⟨hd, ι, P, hP, hcov⟩ := h.2 ((Prestack.Hom.points l).app _ x)
  have hx : (SSet.const x : Δ[0] ⟶ X'.points) ≫ Prestack.Hom.points l =
    SSet.const ((Prestack.Hom.points l).app _ x) := SSet.const_comp _ _
  -- the base change to the affine of a point is that to the affine of its image
  let q := altSlice.postcomp (Prestack.Hom.points l) hx
  let Q' := pointFibreProduct (Prestack.Hom.points f') x
  let Q := pointFibreProduct (Prestack.Hom.points f) ((Prestack.Hom.points l).app _ x)
  have hs : IsPullback (Q'.ι ≫ snd _ _) ((Q'.ι ≫ fst _ _) ≫ Prestack.Hom.points l')
      (altSlice.forget (SSet.const x) ≫ Prestack.Hom.points l) (Prestack.Hom.points f) :=
    (isPullback_fibreProduct (Prestack.Hom.points f') _).flip.paste_vert sq.flip
  have ht : IsPullback (Q.ι ≫ snd _ _) (Q.ι ≫ fst _ _) (altSlice.forget _)
      (Prestack.Hom.points f) := (isPullback_fibreProduct (Prestack.Hom.points f) _).flip
  rw [← altSlice.postcomp_forget _ hx] at hs
  have hr := hs.of_bot' ht
  let r : (Q' : SSet.{u + 1}) ⟶ Q := ht.lift ((Q'.ι ≫ snd _ _) ≫ q)
    ((Q'.ι ≫ fst _ _) ≫ Prestack.Hom.points l') (by rw [Category.assoc, hs.w])
  have hrt : trivialFibrations r :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp) hr
      (altSlice.trivialFibrations_postcomp_vertex hl x hx)
  have hrp : r ≫ Prestack.baseChangeProj f _ = Prestack.baseChangeProj f' x := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc r, ht.lift_snd, Category.assoc,
      Prestack.Hom.points_proj, Category.assoc]
  refine ⟨isDerivedStack_of_rlp (W := Over.mk (Prestack.baseChangeProj f' x))
    (Q := Over.mk (Prestack.baseChangeProj f _)) (Over.homMk r hrp) hrt hd, ι,
    fun i => r.app _ ⁻¹' P i, fun i => ⟨hrp ▸ (hP i).1.preimage (piZero k) r, ?_⟩,
    fun v hv => hcov (r.app _ v) ?_⟩
  · obtain ⟨c, hc, hcs⟩ := (hP i).2
    obtain ⟨r', hr', sq'⟩ := exists_isPullback_fullSubcomplex_preimage r (P i)
    have ht' : trivialFibrations r' := MorphismProperty.of_isPullback
      (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp) sq' hrt
    obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations ht'
    have hsc : r'.app _ (s.app _ c) = c := ConcreteCategory.congr_hom (NatTrans.congr_app hs _) c
    refine ⟨s.app _ c, (isStronglyInitial_app_iff_of_trivialFibration ht' _).1 (by rwa [hsc]), ?_⟩
    have hv : r.app _ (s.app _ c).1 = c.1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hr' _) (s.app _ c)).symm.trans
        (congrArg Subtype.val hsc)
    have hq : c.1.1.2 = q.app _ (s.app _ c).1.1.2 := by
      rw [← hv]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (ht.lift_fst _ _ _) _) (s.app _ c).1
    have he : X.proj.app _ (pointFibreProduct.edge c.1) =
        X'.proj.app _ (pointFibreProduct.edge (s.app _ c).1) := by
      refine Eq.trans (congrArg (fun a => X.proj.app _ (slicePointEdge a).edge) hq) ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj l) _) _
    exact he ▸ hcs
  · change IsField (pointRing (piZero k) (r ≫ Prestack.baseChangeProj f _) v)
    rwa [hrp]

/-- Over an affine open `y` of its target, affine opens smooth over `y` cover the source of a smooth
schematic map. -/
theorem exists_smooth_cover_of_isAffineOpenPoint [Algebra ℚ k] {V X : Prestack k} {f : V ⟶ X}
    (hf : leftFibrations (Prestack.Hom.points f)) (h : Prestack.IsSmoothSchematic f)
    {y : X.points _⦋0⦌} (hy : X.IsAffineOpenPoint y) :
    ∃ (ι : Type u) (z : ι → V.points _⦋0⦌)
      (e : ∀ i, SSet.Edge y ((Prestack.Hom.points f).app _ (z i))),
        (∀ i, V.IsAffineOpenPoint (z i) ∧ IsSmooth (X.proj.app _ (e i).edge)) ∧
          ∀ v, IsField (pointRing (piZero k) V.proj v) →
            Nonempty (SSet.Edge y ((Prestack.Hom.points f).app _ v)) →
              ∃ i, Nonempty (SSet.Edge (z i) v) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨P, hP, hyP, hi⟩ := hy
  have hS := hP.preimage (piZero k) (Prestack.Hom.points f)
  rw [Prestack.Hom.points_proj] at hS
  obtain ⟨r, hr, sq⟩ := exists_isPullback_fullSubcomplex_preimage (Prestack.Hom.points f) P
  let V' := Prestack.subprestack V fun _ _ e => hS.mem_of_edge e
  let X' := Prestack.subprestack X fun _ _ e => hP.mem_of_edge e
  have : SSet.Quasicategory X'.points := quasicategory_of_leftFibrations X'.property
  let f' : V' ⟶ X' := ObjectProperty.homMk (Over.homMk r
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.proj) hr).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj f))))))
  have h' : Prestack.IsSmoothSchematic f' := isSmoothSchematic_of_isPullback
    (l := Prestack.subprestackMap X _) (l' := Prestack.subprestackMap V _) hf
    (leftFibrations_fullSubcomplex_ι P fun _ _ e => hP.mem_of_edge e) sq h
  obtain ⟨-, ι, P', hP', hcov⟩ := h'.2 ⟨y, hyP⟩
  choose hPo c hc hs using hP'
  obtain ⟨hz, hcov'⟩ := AdditionalLemmas.isAffineOpenPoint_of_isStronglyInitial (V := V')
    (X := X'.points) hi hPo c hc hcov
  refine ⟨ι, fun i => (c i).1.1.1.1, fun i => ((SSet.Edge.mk (pointFibreProduct.edge (c i).1)
    (AffineMorphismSanity.edge_source _ _ _) (AffineMorphismSanity.edge_target _ _ _)).map
      (InfinityCat.fullSubcomplex X.points P).ι).ofEq rfl ?_,
    fun i => ⟨(hz i).of_subprestack hS, hs i⟩, fun v hv ⟨e⟩ => ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr _) (c i).1.1.1
  · obtain ⟨i, ⟨e'⟩⟩ := hcov' ⟨v, (vertex_mem_fullSubcomplex_iff _).2 (hP.mem_of_edge e
      ((vertex_mem_fullSubcomplex_iff _).1 hyP))⟩ hv
    exact ⟨i, ⟨e'.map (InfinityCat.fullSubcomplex V.points _).ι⟩⟩

/-- **Composites of smooth schematic maps are smooth schematic.** -/
theorem isSmoothSchematic_comp [Algebra ℚ k] {V W X : Prestack k} {f : V ⟶ W} {g : W ⟶ X}
    (hf : leftFibrations (Prestack.Hom.points f)) (hg : leftFibrations (Prestack.Hom.points g))
    (h : Prestack.IsSmoothSchematic f) (h' : Prestack.IsSmoothSchematic g) :
    Prestack.IsSmoothSchematic (f ≫ g) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  refine ⟨isSeparatedMap_comp hf hg h.1 h'.1, fun x => ?_⟩
  obtain ⟨hd, ι, P, hP, hcov⟩ := h'.2 x
  -- the base changes of `g` and of `f ≫ g` to the affine of `x`, and the map between them
  let R : Prestack k := ⟨Over.mk (Prestack.baseChangeProj g x),
    FurtherNotions.leftFibrations_baseChange W.property _ x⟩
  let Q : Prestack k := ⟨Over.mk (Prestack.baseChangeProj (f ≫ g) x),
    FurtherNotions.leftFibrations_baseChange V.property _ x⟩
  let l : R ⟶ W := ObjectProperty.homMk (Over.homMk
    ((pointFibreProduct (Prestack.Hom.points g) x).ι ≫ fst _ _) rfl)
  let l' : Q ⟶ V := ObjectProperty.homMk (Over.homMk
    ((pointFibreProduct (Prestack.Hom.points (f ≫ g)) x).ι ≫ fst _ _) rfl)
  let τ : R.points ⟶ altSlice (SSet.const x : Δ[0] ⟶ X.points) :=
    (pointFibreProduct (Prestack.Hom.points g) x).ι ≫ snd _ _
  have sR : IsPullback τ (Prestack.Hom.points l) (altSlice.forget _) (Prestack.Hom.points g) :=
    (isPullback_fibreProduct (Prestack.Hom.points g) _).flip
  obtain ⟨r, sq, hr⟩ : ∃ r : Q.points ⟶ R.points,
      IsPullback (Prestack.Hom.points l') r (Prestack.Hom.points f) (Prestack.Hom.points l) ∧
        r ≫ τ = (pointFibreProduct (Prestack.Hom.points (f ≫ g)) x).ι ≫ snd _ _ :=
    ⟨_, (IsPullback.of_right' (isPullback_fibreProduct
      (Prestack.Hom.points f ≫ Prestack.Hom.points g) _).flip sR).flip, sR.lift_fst _ _ _⟩
  have hrp : r ≫ R.proj = Q.proj := by
    rw [← Prestack.Hom.points_proj l, ← Category.assoc, ← sq.w, Category.assoc,
      Prestack.Hom.points_proj, Prestack.Hom.points_proj]
  let r' : Q ⟶ R := ObjectProperty.homMk (Over.homMk r hrp)
  have hl : leftFibrations (Prestack.Hom.points l) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.{u + 1}.rlp) sR (altSlice.leftFibrations_forget _)
  have hr' : leftFibrations (Prestack.Hom.points r') :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq hf
  have h'' : Prestack.IsSmoothSchematic r' := isSmoothSchematic_of_isPullback hf hl sq h
  choose c hc hs using fun i => (hP i).2
  choose κ z e hz hzcov using fun i => exists_smooth_cover_of_isAffineOpenPoint hr' h''
    (y := (c i).1) ⟨P i, (hP i).1, (c i).2, hc i⟩
  choose T hT hzT hi using fun i j => (hz i j).1
  refine ⟨FurtherNotions.isDerivedStack_of_forall_baseChange hr' hd fun y => (h''.2 y).1,
    Σ i, κ i, fun a => T a.1 a.2, fun a => ⟨hT _ _, ⟨z a.1 a.2, hzT _ _⟩, hi _ _, ?_⟩, fun v hv => ?_⟩
  · have hRp : R.proj = τ ≫ altSlice.forget _ ≫ X.proj := by
      rw [← Prestack.Hom.points_proj l, ← Prestack.Hom.points_proj g, ← Category.assoc, ← sR.w,
        Category.assoc]
    have he := (hz a.1 a.2).2
    rw [hRp] at he
    exact FurtherNotions.isSmooth_slicePointEdge (((e a.1 a.2).map τ).ofEq rfl
      (ConcreteCategory.congr_hom (NatTrans.congr_app hr _) _)) (hs a.1) he
  · obtain ⟨i, hvi⟩ := hcov (r.app _ v) (by
      change IsField (pointRing (piZero k) (r ≫ R.proj) v)
      rwa [hrp])
    obtain ⟨a⟩ := (hc i).nonempty_edge ⟨r.app _ v, (vertex_mem_fullSubcomplex_iff _).2 hvi⟩
    obtain ⟨j, ⟨b⟩⟩ := hzcov i v hv ⟨a.map (InfinityCat.fullSubcomplex _ (P i)).ι⟩
    exact ⟨⟨i, j⟩, (hT i j).mem_of_edge b ((vertex_mem_fullSubcomplex_iff _).1 (hzT i j))⟩

/-- Example: a prestack without points is separated over every prestack: the empty scheme is. -/
theorem isSeparatedMap_of_isEmpty {V X : Prestack k} [IsEmpty (V.points _⦋0⦌)] (f : V ⟶ X) :
    Prestack.IsSeparatedMap f := fun x => by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  have h := FurtherNotions.leftFibrations_baseChange V.property (Prestack.Hom.points f) x
  exact ⟨inferInstance, MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp
    ((fibreProduct _ _).ι ≫ fst _ _) _ (MorphismProperty.of_isPullback
      (P := leftHornInclusions.{u + 1}.rlp) (isPullback_fibreProduct _ _).flip h) h, h,
    fun p => isEmptyElim p.1.1.1.1⟩

/-- An edge of the base change of the two points keeps the label. -/
theorem label_eq {x : (animatedAlgebras k) _⦋0⦌}
    {v w : (pointFibreProduct (Prestack.Hom.points (Prestack.toPoint (Prestack.twoPoints k))) x :
      SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w) : v.1.1.2 = w.1.1.2 :=
  Prestack.twoPoints.label_eq_of_edge ((e.map (pointFibreProduct
    (Prestack.Hom.points (Prestack.toPoint (Prestack.twoPoints k))) x).ι).map (fst _ _))

/-- Non-example: two points over every algebra are not separated over the point: over one
algebra they have no common specialisation. -/
theorem not_isSeparatedMap_twoPoints :
    ¬ Prestack.IsSeparatedMap (Prestack.toPoint (Prestack.twoPoints k)) := by
  intro h
  let a : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra (k := k) k
  let s := altSlice.coconeVertexOf (p := (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ _))
    (SSet.const a) a (comp_const _ _) (comp_const _ _)
  let v (b : Bool) : (pointFibreProduct (Prestack.Hom.points
      (Prestack.toPoint (Prestack.twoPoints k))) a : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((a, (⟨b⟩ : ULift.{u + 1} Bool)), s), (SSet.yonedaEquiv_const _).symm⟩
  obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := AffineMorphismSanity.exists_upperBound_of_hasAffineDiagonal
    (fun y => ((h a).exists_initial y).imp fun _ hc => hc.1) (v false) (v true) rfl
  exact Bool.false_ne_true (congrArg ULift.down ((label_eq e).trans (label_eq e').symm))

/-- Example: an affine scheme is separated over the point. -/
theorem isSeparatedMap_toPoint_spec (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsSeparatedMap (Prestack.toPoint (Prestack.Spec A)) := by
  have := animatedAlgebras.quasicategory k
  refine isSeparatedMap_of_isAffineMorphism ?_
  exact isAffineMorphism_of_isStronglyInitial FurtherNotions.hasPushouts_animatedAlgebras
    (Prestack.Hom.points (Prestack.toPoint (Prestack.Spec A))) (Prestack.point k).property
    (by rw [Prestack.Hom.points_proj]; exact (Prestack.Spec A).property)
    ⟨_, HomInitial.isStronglyInitial_identity A⟩ ⟨_, isStronglyInitial_ofAlgebra⟩

/-- The affine line with doubled origin: its points over an animated algebra `A` are the maps over
the line from `Spec π₀ A` to two copies of the line, glued where the coordinate is invertible. -/
def doubledLine : Prestack (Polynomial ℚ) :=
  let U : (Spec (CommRingCat.of (Polynomial ℚ))).Opens := PrimeSpectrum.basicOpen Polynomial.X
  ⟨nerveElements (piZero _) ((Scheme.schemePoints (CommRingCat.of (Polynomial ℚ))).obj
    (Over.mk (Limits.pushout.desc (𝟙 _) (𝟙 _) rfl : Limits.pushout U.ι U.ι ⟶ Spec _)) ⋙
      uliftFunctor.{1}), leftFibrations_elementsOver _ _⟩

/-- The line with doubled origin is a quasi-compact scheme with affine diagonal. -/
theorem isDiagonalAffine_doubledLine :
    doubledLine.IsQuasiCompactScheme ∧ doubledLine.IsDiagonalAffine :=
  ⟨⟨isDerivedStack_nerveElements_schemePoints _ (areNaturallyEquivalent_refl _),
    FurtherNotions.hasFiniteAffineOpenCover_doubledPrestack _⟩,
    FurtherNotions.hasAffineDiagonal_doubledPrestack rfl⟩

/-- The coordinate of the line vanishes somewhere. -/
theorem basicOpen_X_ne_top : PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ) ≠ ⊤ := fun h =>
  ((h ▸ trivial : (⟨_, RingHom.ker_isPrime (Polynomial.constantCoeff (R := ℚ))⟩ :
    PrimeSpectrum (Polynomial ℚ)) ∈ PrimeSpectrum.basicOpen Polynomial.X) :)
      Polynomial.coeff_X_zero

/-- Example: the line with doubled origin is covered by finitely many affine opens smooth over the
line, and not affine. -/
theorem isSmoothSchematic_doubledLine :
    (∃ (n : ℕ) (y : Fin n → doubledLine.points _⦋0⦌),
      (∀ i, doubledLine.IsAffineOpenPoint (y i) ∧
        IsSmoothOverBase (doubledLine.proj.app _ (y i))) ∧
      ∀ x, IsField (pointRing (piZero (Polynomial ℚ)) doubledLine.proj x) →
        ∃ i, Nonempty (SSet.Edge (y i) x)) ∧
    ¬ ∃ v : doubledLine.points _⦋0⦌, IsStronglyInitial v := by
  let U : (Spec (CommRingCat.of (Polynomial ℚ))).Opens := PrimeSpectrum.basicOpen Polynomial.X
  have key : ∀ s : Over.mk (𝟙 _) ⟶ FurtherNotions.doubledScheme U, IsOpenImmersion s.left →
      ∃ y : doubledLine.points _⦋0⦌, (doubledLine.IsAffineOpenPoint y ∧
        IsSmoothOverBase (doubledLine.proj.app _ y)) ∧ ∀ x : doubledLine.points _⦋0⦌,
          FurtherNotions.elementAt x = FurtherNotions.sectionPoint s _ → Nonempty (SSet.Edge y x) := by
    intro s _
    obtain ⟨c, hc, hk⟩ :=
      FurtherNotions.exists_isStronglyInitial_elementsIn (FurtherNotions.map_sectionPoint s)
    refine ⟨c.1, ⟨⟨_, FurtherNotions.isZariskiOpen_elementsIn (FurtherNotions.exists_opens_sectionPoint s),
      c.2, hc⟩, (SSet.Edge.id _).ofEq rfl hk.symm, isSmooth_σ _⟩, fun x hx => ?_⟩
    obtain ⟨e⟩ := hc.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
    exact ⟨e.map (InfinityCat.fullSubcomplex _ _).ι⟩
  obtain ⟨y₁, h₁, h₁'⟩ := key (FurtherNotions.firstCopy U) inferInstance
  obtain ⟨y₂, h₂, h₂'⟩ := key (FurtherNotions.secondCopy U) inferInstance
  refine ⟨⟨2, ![y₁, y₂], Fin.forall_fin_two.2 ⟨h₁, h₂⟩,
    fun x hx => ?_⟩, FurtherNotions.not_exists_isStronglyInitial_doubledPrestack (U := U)
      Polynomial.X_ne_zero le_rfl basicOpen_X_ne_top⟩
  let x' : (FurtherNotions.doubledPrestack U).points _⦋0⦌ := x
  have hx' : IsField (pointRing (piZero _) (FurtherNotions.doubledPrestack U).proj x') := hx
  let := hx'.toField
  exact (FurtherNotions.eq_sectionPoint_or U (FurtherNotions.elementAt x')).elim
    (fun h => ⟨0, h₁' x h⟩) fun h => ⟨1, h₂' x h⟩

/-- Non-example: the line with doubled origin is not separated. -/
theorem not_isSeparatedMap_doubledLine :
    ¬ Prestack.IsSeparatedMap (Prestack.toPoint doubledLine) := fun h =>
  FurtherNotions.not_isAffineMorphismWith_diagonal_doubledPrestack Polynomial.X_ne_zero le_rfl
    basicOpen_X_ne_top (isSeparatedMap_toPoint_iff.1 h)

/-- The two copies of the line are affine opens of the line with doubled origin, smooth over the
line, and cover it. -/
theorem exists_smooth_cover_doubledLine : ∃ y : Bool → doubledLine.points _⦋0⦌,
    (∀ i, doubledLine.IsAffineOpenPoint (y i) ∧ IsSmoothOverBase (doubledLine.proj.app _ (y i))) ∧
      ∀ x, IsField (pointRing (piZero _) doubledLine.proj x) → ∃ i, Nonempty (SSet.Edge (y i) x) :=
  FurtherNotions.exists_smooth_cover_doubledPrestack _

/-- Non-example: the line with doubled origin is not schematic over the line, as it is not
separated, although smooth affine opens cover it. -/
theorem not_isSmoothSchematic_doubledLine :
    ¬ Prestack.IsSmoothSchematic (Prestack.toPoint doubledLine) := fun h =>
  not_isSeparatedMap_doubledLine h.1

/-- The algebras over the line in which `X` or `1 - X` is invertible, the points of two opens of the
line before they are glued, are separated over the line. -/
theorem isSeparatedMap_unglued : Prestack.IsSeparatedMap
    (Prestack.toPoint (FurtherNotions.unglued (Polynomial.X : Polynomial ℚ))) := by
  have : Mono (FurtherNotions.unglued (Polynomial.X : Polynomial ℚ)).proj :=
    inferInstanceAs (Mono (InfinityCat.fullSubcomplex _ _).ι)
  exact isSeparatedMap_toPoint_iff.2 (FurtherNotions.isAffineMorphismWith_diagonal_of_mono _)

/-- Non-example: these algebras are not schematic over the line, as they have no descent, although
smooth affine opens cover them. -/
theorem not_isSmoothSchematic_unglued : ¬ Prestack.IsSmoothSchematic
    (Prestack.toPoint (FurtherNotions.unglued (Polynomial.X : Polynomial ℚ))) := fun h =>
  FurtherNotions.not_isDerivedStack_unglued Polynomial.not_isUnit_X
    (fun h => by simpa using h.map (Polynomial.evalRingHom (1 : ℚ)))
    (FurtherNotions.isDerivedStack_of_baseChange isStronglyInitial_ofAlgebra
      (h.2 (animatedAlgebras.ofAlgebra (k := Polynomial ℚ) (Polynomial ℚ))).1)

end

end DerivedGeometry.SchematicMapSanity
