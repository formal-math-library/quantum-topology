import Canon.DerivedGeometry.IntegralTransforms
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Projection
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.UnderTorsor
import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.FurtherTheory.RelativeMapping.ClassifyingLoops
import Canon.Lemmas.InfinityCat.CoCartesianSectionsBaseChange
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.PathFibreProduct.LeftFibredTerms

/-!
# Self-intersections of invariant points

Let an affine group `G` act on a functor of points `F` with an invariant point, and let `X` and
`X/G` be the stacks of `F` and of its quotient prestack.  The point gives `o : pt ⟶ X` and
`z : pt/G ⟶ X/G`, and the self-intersection of `z` is the quotient by `G` of the self-intersection
of `o`.

## Main results

* `DerivedGeometry.exists_isEquivalence_selfIntersection`: the fibre at the base point.
* `DerivedGeometry.isQuotientStack_selfIntersection`: the quotient, for all choices of the maps.
* `DerivedGeometry.exists_isQuotientStack_selfIntersection`: the maps and the quotient.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SSet InfinityCat
open InfinityCat.LeftLocalization InfinityCat.mappingFibration InfinityCat.CatTransfer

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **The self-intersection of a section of a quotient, as a fibre at the base point.**  Let `f` map
`Q` to `BG` with fibre `X` at a point under which the objects of `BG` are contractible, and let `z`
be a section of `f` up to homotopy.  Over a point `o` of `X`, the self-intersection of `o` is the
fibre of that of `z`. -/
theorem exists_isEquivalence_selfIntersection {BG Q X P : Over (animatedAlgebras k)}
    (hBG : leftFibrations BG.hom) (hQ : leftFibrations Q.hom) (hX : leftFibrations X.hom)
    (hP : leftFibrations P.hom) (hP' : InfinityCat.IsEquivalence P.hom) {v : BG.left _⦋0⦌}
    (hv : trivialFibrations (altSlice.forget (SSet.const v : Δ[0] ⟶ BG.left) ≫ BG.hom))
    {f : Q ⟶ BG} {a : X ⟶ Q} {e : X ⟶ basePointFibre f v} (he : InfinityCat.IsEquivalence e.left)
    (hea : e ≫ basePointFibre.fst f v = a) {z : BG ⟶ Q}
    (hzf : AreNaturallyEquivalentOver BG.hom (z ≫ f).left (𝟙 BG.left)) {o : P ⟶ X} {π : P ⟶ BG}
    (h : o ≫ a = π ≫ z) :
    ∃ e' : pathFibreProduct o o ⟶ basePointFibre (pathFibreProduct.fst z z ≫ z ≫ f) v,
      InfinityCat.IsEquivalence e'.left ∧
        e' ≫ basePointFibre.fst _ v = pathFibreProduct.mapTerms π π a h h := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.hom := hBG.innerFibration
  have : Quasicategory BG.left := quasicategory_of_leftFibrations hBG
  obtain ⟨t, sq⟩ := exists_isPullback_basePointFibre z f v
  let p := basePointFibre.fst (z ≫ f) v
  let p' := basePointFibre.fst f v
  have hta : t ≫ p' = p ≫ z := Over.OverMorphism.ext sq.w
  have w : (o ≫ e) ≫ p' = π ≫ z := by rw [Category.assoc, hea, h]
  -- the point of the strict fibre product of `BG` and `X`
  let s : P ⟶ basePointFibre (z ≫ f) v :=
    Over.homMk (sq.lift (o ≫ e).left π.left (congrArg (fun m => Over.Hom.left m) w)) (by
      rw [← Over.w p, ← Category.assoc]
      exact (congrArg (· ≫ BG.hom) (sq.lift_snd _ _ _)).trans (Over.w π))
  have hsp : s ≫ p = π := Over.OverMorphism.ext (sq.lift_snd _ _ _)
  have hst : s ≫ t = o ≫ e := Over.OverMorphism.ext (sq.lift_fst _ _ _)
  have hs : InfinityCat.IsEquivalence s.left := by
    let σ := altSlice.forget (SSet.const v : Δ[0] ⟶ BG.left)
    have sqv := isPullback_fibreProduct (z ≫ f).left σ
    have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
    have := quasicategory_of_leftFibrations hσ
    have hzf' : InfinityCat.IsEquivalence (z ≫ f).left :=
      (isEquivalence_of_isIso_map (𝟙 BG.left)).of_areNaturallyEquivalent
        hzf.areNaturallyEquivalent.symm
    obtain ⟨-, -, G, -, hG⟩ := id hzf'
    have h₁ := ((leftFibrations.isCoCartesianFibration
      hσ).exists_isEquivalence_lift_of_isPullback sqv.flip hzf' hG.symm).1
    have h₂ := h₁.comp (isEquivalence_of_trivialFibration _ fun n =>
      hv _ (MorphismProperty.monomorphisms.infer_property _))
    refine IsEquivalence.of_comp_right h₂ ?_
    refine (congrArg InfinityCat.IsEquivalence ?_).mpr hP'
    refine Eq.trans (congrArg (s.left ≫ ·) ?_) (Over.w s)
    rw [← Category.assoc, ← sqv.w, Category.assoc, Over.w (z ≫ f)]
    exact Category.assoc _ _ _
  let m₁ : pathFibreProduct o o ⟶ pathFibreProduct t t :=
    pathFibreProduct.mapTerms s s e hst.symm hst.symm
  have hT : leftFibrations (basePointFibre (z ≫ f) v).hom := by
    rw [← Over.w p]
    exact leftHornInclusions.rlp.comp_mem _ _ (leftFibrations_basePointFibre_fst hBG _ v) hBG
  have hY : leftFibrations (basePointFibre f v).hom := by
    rw [← Over.w p']
    exact leftHornInclusions.rlp.comp_mem _ _ (leftFibrations_basePointFibre_fst hBG f v) hQ
  have ho := pathFibreProduct.leftFibrations_hom o o hP hP hX
  have ht := pathFibreProduct.leftFibrations_hom t t hT hT hY
  have := quasicategory_of_leftFibrations ho
  have := quasicategory_of_leftFibrations ht
  have hm₁ : InfinityCat.IsEquivalence m₁.left := by
    have hwe : ∀ {U V : Over (animatedAlgebras k)} (_ : leftFibrations U.hom)
        (_ : leftFibrations V.hom) (i : U ⟶ V), InfinityCat.IsEquivalence i.left →
        ∀ A, HigherCat.IsWeakEquivalence (FurtherTheory.RelativeMapping.fibreMapAt i A) :=
      fun hU hV i hi => FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt hV i
        (hi.isEquivalenceOver hU.isCoCartesianFibration hV.isCoCartesianFibration (Over.w i))
    exact (isEquivalenceOver_of_isWeakEquivalence_fibres ho ht m₁ fun A =>
      FurtherTheory.RelativeMapping.isWeakEquivalence_mapTerms hP hP hX hT hT hY s s e _ _ A
        (hwe hP hT s hs A) (hwe hP hT s hs A) (hwe hX hY e he A)).isEquivalence
  let m₂ : pathFibreProduct t t ⟶ pathFibreProduct z z :=
    pathFibreProduct.mapTerms p p p' hta hta
  obtain ⟨t₂, sq₂⟩ := exists_isPullback_basePointFibre (pathFibreProduct.fst z z) (z ≫ f) v
  have w₂ : (pathFibreProduct.fst t t).left ≫ p.left =
      m₂.left ≫ (pathFibreProduct.fst z z).left :=
    (congrArg (fun m => Over.Hom.left m) (pathFibreProduct.mapTerms_fst p p p' hta hta)).symm
  let m₃ : pathFibreProduct t t ⟶ basePointFibre (pathFibreProduct.fst z z ≫ z ≫ f) v :=
    Over.homMk (sq₂.lift (pathFibreProduct.fst t t).left m₂.left w₂) (by
      rw [← Over.w (basePointFibre.fst (pathFibreProduct.fst z z ≫ z ≫ f) v), ← Category.assoc]
      exact (congrArg (· ≫ _) (sq₂.lift_snd _ _ _)).trans (Over.w m₂))
  have hm₃ : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp m₃.left :=
    pathFibreProduct.rlp_monomorphisms_of_isPullback p p p' hta hta
      (leftFibrations_basePointFibre_fst hBG f v) sq.flip sq₂ m₃.left (sq₂.lift_fst _ _ _)
      (sq₂.lift_snd _ _ _)
  have hZ : leftFibrations (basePointFibre (pathFibreProduct.fst z z ≫ z ≫ f) v).hom := by
    rw [← Over.w (basePointFibre.fst (pathFibreProduct.fst z z ≫ z ≫ f) v)]
    exact leftHornInclusions.rlp.comp_mem _ _ (leftFibrations_basePointFibre_fst hBG _ v)
      (pathFibreProduct.leftFibrations_hom z z hBG hBG hQ)
  have := quasicategory_of_leftFibrations hZ
  refine ⟨m₁ ≫ m₃, hm₁.comp (isEquivalence_of_trivialFibration _ fun n =>
    hm₃ _ (MorphismProperty.monomorphisms.infer_property _)), ?_⟩
  · have h₃ : m₃ ≫ basePointFibre.fst _ v = m₂ := Over.OverMorphism.ext (sq₂.lift_snd _ _ _)
    rw [Category.assoc, h₃, ← pathFibreProduct.mapTerms_comp]
    simp only [hsp, p', hea]

/-- The map of fibre products of prestacks induced by a map of cospans moves the two points and the
path. -/
theorem fibreProductMap_hom {X X' U U' V V' : Prestack k} {f : X ⟶ V} {g : U ⟶ V} {f' : X' ⟶ V'}
    {g' : U' ⟶ V'} (a : X ⟶ X') (b : U ⟶ U') (c : V ⟶ V') (ha : a ≫ f' = f ≫ c)
    (hb : b ≫ g' = g ≫ c) :
    (IntegralKernel.fibreProductMap a b c ha hb).hom = pathFibreProduct.mapTerms a.hom b.hom c.hom
      (congrArg InducedCategory.Hom.hom ha).symm (congrArg InducedCategory.Hom.hom hb).symm := by
  refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
  · refine Eq.trans ?_ (congrArg (fun m => Over.Hom.left m)
      (pathFibreProduct.mapTerms_fst a.hom b.hom c.hom _ _)).symm
    exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm))
  · refine Eq.trans ?_ (congrArg (fun m => Over.Hom.left m)
      (pathFibreProduct.mapTerms_snd a.hom b.hom c.hom _ _)).symm
    exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm))
  · refine Eq.trans ?_ (pathFibreProduct.mapTerms_homotopy a.hom b.hom c.hom _ _).symm
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ((congrArg
      (· ▷ Δ[1] ≫ VerticalPath.ev V'.obj.hom) (pullback.lift_snd _ _ _)).trans ?_)
    refine (comp_whiskerRight_assoc _ _ _ _).trans ((congrArg (_ ≫ ·)
      (VerticalPath.map_ev c.hom.left (Over.w c.hom))).trans (Category.assoc _ _ _).symm)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (A : ActedFunctor (affineGroupFunctor k H))

/-- **The self-intersection of an invariant point.**  Let `G` act on a functor of points with an
invariant point, `a : X ⟶ Q` be the projection from its stack to the quotient stack and
`z : pt/G ⟶ Q` the map given by the point.  For points `o` of `X` and `π` of `pt/G` with the same
image in `Q`, the self-intersection of `z` is the quotient by `G` of that of `o`. -/
theorem isQuotientStack_selfIntersection {BG Q X : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H η))) V))
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left) ((torsorArrows η).app _ (universalPair R)))
    {ηX : (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶ X.obj}
    {ηQ : (ClassicalPrestack.quotient A).animatedPoints ⟶ Q.obj}
    (hX : IsUniversalMapTo IsDerivedStack ηX) (hQ : IsUniversalMapTo IsDerivedStack ηQ) {a : X ⟶ Q}
    (ha : AreNaturallyEquivalentOver Q.obj.hom (ηX ≫ a.hom).left
      (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηQ).left)
    (ζ : (ActedFunctor.point (affineGroupFunctor k H)).Hom A) {z : BG ⟶ Q}
    (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z.hom).left
      (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap ζ) ≫ ηQ).left)
    {o : Prestack.point k ⟶ X} {π : Prestack.point k ⟶ BG} (h : π ≫ z = o ≫ a) :
    IsQuotientStack k H (IntegralKernel.fibreProductMap π π a h h) := by
  have : Quasicategory (Prestack.point k).obj.left := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  obtain ⟨f, hf, e, he, hea⟩ :=
    exists_isEquivalence_basePointFibre_of_action A hη hM hloop hX hQ a.hom ha
  have hzf : AreNaturallyEquivalentOver BG.obj.hom (z.hom ≫ f).left (𝟙 BG.obj.left) := by
    refine hη.areNaturallyEquivalentOver (f' := 𝟙 BG.obj) hη.1 hη.2.1 ?_
    have h₁ := areNaturallyEquivalentOver_comp_right (r := BG.obj.hom) f.left (Over.w f) hz
    have h₂ := areNaturallyEquivalentOver_comp_left
      (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap ζ)).left hf
    exact areNaturallyEquivalentOver_trans BG.property.isCoCartesianFibration h₁ h₂
  obtain ⟨e', he', h'⟩ := exists_isEquivalence_selfIntersection BG.property Q.property X.property
    (Prestack.point k).property (isEquivalence_of_isIso_map (𝟙 _))
    (trivialFibrations_altSlice_trivialTorsor η) he hea hzf
    (congrArg InducedCategory.Hom.hom h.symm)
  exact ⟨Prestack.isDerivedStack_fibreProduct z z hη.2.1 hη.2.1 hQ.2.1, BG, η, _, e', hη, he',
    h'.trans (fibreProductMap_hom π π a h h).symm⟩

/-- **The quotient of the self-intersection of an invariant point.**  The invariant point `o` of the
stack `X` of the functor and the trivial torsor `π` have the same image under a projection `a` to
the quotient stack, and the induced map from the self-intersection of `o` to that of `z` is the
projection to a quotient stack. -/
theorem exists_isQuotientStack_selfIntersection {BG Q X : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H η))) V))
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left) ((torsorArrows η).app _ (universalPair R)))
    {ηX : (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶ X.obj}
    {ηQ : (ClassicalPrestack.quotient A).animatedPoints ⟶ Q.obj}
    (hX : IsUniversalMapTo IsDerivedStack ηX) (hQ : IsUniversalMapTo IsDerivedStack ηQ)
    (ζ : (ActedFunctor.point (affineGroupFunctor k H)).Hom A) {z : BG ⟶ Q}
    (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z.hom).left
      (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap ζ) ≫ ηQ).left) :
    ∃ (o : Prestack.point k ⟶ X) (π : Prestack.point k ⟶ BG) (a : X ⟶ Q) (h : π ≫ z = o ≫ a),
      o.hom.left.app _ ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) = ηX.left.app (op ⦋0⦌) (ComposableArrows.mk₀
          (A.space.elementsMk (CommAlgCat.of k k) (ζ.toNatTrans.app _ PUnit.unit))) ∧
      IsTrivialTorsorPoint k H η π ∧
      AreNaturallyEquivalentOver Q.obj.hom (ηX ≫ a.hom).left
        (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηQ).left ∧
      IsQuotientStack k H (IntegralKernel.fibreProductMap π π a h h) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Q.obj.hom := Q.property.innerFibration
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  let K₀ := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  let y₀ : (ClassicalPrestack.ofFunctor A.space).animatedPoints.left _⦋0⦌ := ComposableArrows.mk₀
    (A.space.elementsMk (CommAlgCat.of k k) (ζ.toNatTrans.app _ PUnit.unit))
  -- the points of `X` and of `BG`
  obtain ⟨o, ho, ho₀⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial X.property (𝟙 _) hk
    (ηX.left.app _ y₀) (by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ηX) (op ⦋0⦌)) _).trans ?_
      exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))
  obtain ⟨π, hπ, hπ₀⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial BG.property (𝟙 _) hk
    (η.left.app _ (trivialTorsor k H)) (by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans ?_
      exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))
  obtain ⟨a₀, ha₀⟩ := (hX.2.2 Q.obj Q.property hQ.2.1).exists_comp_areNaturallyEquivalentOver
    Q.property (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηQ)
  -- the two composites are homotopic, and the homotopy extends to `X`
  have hh : AreNaturallyEquivalentOver Q.obj.hom (o ≫ a₀.left) (π ≫ z.hom.left) := by
    refine Q.property.areNaturallyEquivalentOver_of_vertex K₀ ?_ ?_ ?_
    · have h := hk.leftAnodyne
      rwa [SSet.yonedaEquiv_symm_zero] at h
    · rw [Category.assoc, Over.w a₀, ho, Category.assoc, Over.w z.hom, hπ]
    have h₁ := areNaturallyEquivalentOver_comp_left
      (SSet.const y₀ : (Δ[0] : SSet.{u + 1}) ⟶ _) ha₀
    have h₂ := areNaturallyEquivalentOver_comp_left
      (SSet.const (trivialTorsor k H) : (Δ[0] : SSet.{u + 1}) ⟶ _) hz
    have e₁ : SSet.const ((o ≫ a₀.left).app _ K₀) =
        (SSet.const y₀ : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ (ηX ≫ a₀).left :=
      (congrArg (fun x => SSet.const (a₀.left.app _ x)) ho₀).trans
        (SSet.const_comp y₀ (ηX ≫ a₀).left).symm
    have e₂ : SSet.const ((π ≫ z.hom.left).app _ K₀) =
        (SSet.const (trivialTorsor k H) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ (η ≫ z.hom).left :=
      (congrArg (fun x => SSet.const (z.hom.left.app _ x)) hπ₀).trans
        (SSet.const_comp (trivialTorsor k H) (η ≫ z.hom).left).symm
    have e₃ : (SSet.const y₀ : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
          (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηQ).left =
        (SSet.const (trivialTorsor k H) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
          (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap ζ) ≫ ηQ).left := by
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      exact congrArg (fun x => SSet.const (ηQ.left.app (op ⦋0⦌) x)) (ComposableArrows.ext₀ rfl)
    have hQc := Q.property.isCoCartesianFibration
    exact (congrArg₂ (AreNaturallyEquivalentOver Q.obj.hom) e₁ e₂).mpr
      (areNaturallyEquivalentOver_trans hQc h₁ ((congrArg (fun m =>
        AreNaturallyEquivalentOver Q.obj.hom m _) e₃).mpr (areNaturallyEquivalentOver_symm hQc h₂)))
  obtain ⟨K, hK₀, hK₁, hK, -⟩ := hh.exists_invertibleTransformation
  have : Mono o := mono_of_mono_fac ho
  obtain ⟨L, hL, hLo, hL₀⟩ := Q.property.exists_homotopy_lift o
    (CartesianMonoidalCategory.fst _ _ ≫ X.obj.hom) K a₀.left (by
      rw [hK, Category.assoc o, Over.w a₀, CartesianMonoidalCategory.whiskerRight_fst_assoc])
    (by rw [ι₀_fst_assoc, Over.w a₀]) hK₀.symm
  let a : X ⟶ Q := ObjectProperty.homMk (Over.homMk (ι₁ ≫ L)
    (by rw [Category.assoc, hL, ι₁_fst_assoc]))
  let o' : Prestack.point k ⟶ X := ObjectProperty.homMk (Over.homMk o ho)
  let π' : Prestack.point k ⟶ BG := ObjectProperty.homMk (Over.homMk π hπ)
  have h : π' ≫ z = o' ≫ a := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    change π ≫ z.hom.left = o ≫ ι₁ ≫ L
    rw [← hK₁, ← ι₁_comp_assoc, hLo]
  have ha : AreNaturallyEquivalentOver Q.obj.hom (ηX ≫ a.hom).left
      (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηQ).left := by
    have hQc := Q.property.isCoCartesianFibration
    have h₁ : AreNaturallyEquivalentOver Q.obj.hom a₀.left a.hom.left :=
      areNaturallyEquivalentOver_of_overHomotopy Q.property L hL₀ rfl hL
    exact areNaturallyEquivalentOver_trans hQc (areNaturallyEquivalentOver_symm hQc
      (areNaturallyEquivalentOver_comp_left ηX.left h₁)) ha₀
  obtain ⟨e⟩ := animatedAlgebras.nonempty_edge_ground (k := k)
  exact ⟨o', π', a, h, ho₀, ⟨(e.map π).ofEq hπ₀ rfl⟩, ha,
    isQuotientStack_selfIntersection A hη hM hloop hX hQ ha ζ hz h⟩

end DerivedGeometry

end
