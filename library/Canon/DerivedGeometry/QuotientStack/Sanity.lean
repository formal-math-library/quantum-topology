import Canon.DerivedGeometry.PrestackProduct
import Canon.DerivedGeometry.QuotientStack
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.FiniteType
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Projection
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.ReductiveLoops
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.InitialPoint
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.UnderTorsor
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianSectionsBaseChange
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Tests for quotient stacks

* Let an affine group `G` act on a functor of points `F`.  The étale stack of the quotient prestack
  `[F/G]` is the quotient of a prestack that receives the points of `F`
  (`exists_isQuotientStack_of_action`).  If `G` is of finite type over a field of characteristic
  zero, this prestack is the stack of `F`, with the given projection (`isQuotientStack_of_action`).
  So the quotient of such a group by its translations is the point (`isQuotientStack_translation`).
* The quotient of `Y` by the trivial action is `Y × pt/G` (`isQuotientStack_trivialAction`), and the
  trivial torsor `pt ⟶ pt/G` is the projection to the quotient of the point
  (`isQuotientStack_of_isTrivialTorsorPoint`).
* The quotients by the trivial group are the equivalences to derived stacks
  (`isQuotientStack_trivialGroup_iff`).
* Every derived stack over `pt/G` is the quotient of its fibre at the base point
  (`exists_of_map`).
* Nothing is the quotient of an empty `X`, as a derived stack has a point over the zero algebra and
  all such points of `pt/G` are joined to the base point.
-/

namespace DerivedGeometry.QuotientStackSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-! ### Quotients of given actions -/

/-- **The quotient stack of an action.**  Let `G` act on the functor of points `F` and let `Z` be
the étale stack of the quotient prestack `[F/G]`.  Then `Z` is the quotient stack of some `X`, and
the points of `F` map to `X` over the projection from `F` to `[F/G]`. -/
theorem exists_isQuotientStack_of_action (A : ActedFunctor (affineGroupFunctor k H))
    {Z : Prestack k} {ηZ : (ClassicalPrestack.quotient A).animatedPoints ⟶ Z.obj}
    (hZ : IsUniversalMapTo IsDerivedStack ηZ) :
    ∃ (X : Prestack k) (ηX : (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶ X.obj)
      (q : X ⟶ Z), IsQuotientStack k H q ∧
        AreNaturallyEquivalentOver Z.obj.hom (ηX ≫ q.hom).left
          (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηZ).left :=
  DerivedGeometry.exists_isQuotientStack_of_action A hZ

section Field

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **The projection to the quotient stack of an action.**  Let an affine algebraic group `G` over a
field of characteristic zero act on the functor of points `F`.  The map from the étale stack of `F`
to that of the quotient prestack `[F/G]` is the projection to a quotient stack. -/
theorem isQuotientStack_of_action (A : ActedFunctor (affineGroupFunctor k H)) {X Z : Prestack k}
    {ηX : (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶ X.obj}
    {ηZ : (ClassicalPrestack.quotient A).animatedPoints ⟶ Z.obj}
    (hX : IsUniversalMapTo IsDerivedStack ηX) (hZ : IsUniversalMapTo IsDerivedStack ηZ) (q : X ⟶ Z)
    (hq : AreNaturallyEquivalentOver Z.obj.hom (ηX ≫ q.hom).left
      (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηZ).left) : IsQuotientStack k H q := by
  obtain ⟨W, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  exact DerivedGeometry.isQuotientStack_of_action A (BG := ⟨W, hη.1⟩) hη
    (isDerivedStack_relativeMaps_torsorVertex
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) η hη.2.1)
    (isInitialOver_torsorArrows_of_finiteType hη) hX hZ q hq

/-- Example: the quotient of a group `Spec H` by its translations is the point. -/
theorem isQuotientStack_translation
    (q : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k H))) ⟶ Prestack.point k) :
    IsQuotientStack k H q := by
  have := (Prestack.point k).property.innerFibration
  let A := translationAction k H
  obtain ⟨η, -, hη⟩ := (ClassicalPrestack.ofFunctor A.space).exists_isUniversalMapTo_spec
    Translation.isInitialUniversalElement IsDerivedStack
    (SatakeTheory.AnimatedEquivalence.isDerivedStack_spec _)
  have h := isUniversalMapTo_point (T := .quotient A) Translation.isInitialOrigin rfl
  refine isQuotientStack_of_action A hη h q ?_
  rw [show η ≫ q.hom = ClassicalPrestack.animatedPointsMap A.atlas ≫ Over.homMk _ _ from
    Over.OverMorphism.ext ((Category.comp_id _).symm.trans ((Over.w _).trans
      ((Over.w _).symm.trans (Category.comp_id _))))]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

end Field

/-- A product of derived stacks is a derived stack. -/
theorem isDerivedStack_prod {Y Z : Prestack k} (hY : IsDerivedStack Y.obj)
    (hZ : IsDerivedStack Z.obj) : IsDerivedStack (Prestack.prod Y Z).obj := by
  have h := isDerivedStack_pullback (W := Y.obj) (S := (Prestack.point k).obj)
    (Prestack.toPoint Y).hom Y.property hY (Prestack.point.isDerivedStack k) Z.obj.hom Z.property
    ((congrArg (fun m => IsDerivedStack (Over.mk m)) (Category.comp_id Z.obj.hom)).mpr hZ)
  exact (congrArg (fun m => IsDerivedStack (Over.mk (Limits.pullback.snd Y.proj Z.proj ≫ m)))
    (Category.comp_id Z.proj)).mp h

/-- **The trivial action.**  The quotient of a derived stack `Y` by the trivial action of `G` is
`Y × pt/G`; the projection is the identity and the trivial torsor. -/
theorem isQuotientStack_trivialAction [Algebra ℚ k] {BG Y : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {π : Prestack.point k ⟶ BG}
    (hπ : IsTrivialTorsorPoint k H η π) (hY : IsDerivedStack Y.obj) :
    IsQuotientStack k H (Prestack.prod.lift (𝟙 Y) (Y.toPoint ≫ π)) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  have : InnerFibration Y.obj.hom := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.obj.hom
  obtain ⟨s, hs⟩ := hπ.exists_lift
  let σ := altSlice.forget (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)
  let q := Prestack.prod.lift (𝟙 Y) (Y.toPoint ≫ π)
  let f := (Prestack.prod.snd Y BG).hom
  have sq := isPullback_fibreProduct f.left σ
  let e := sq.lift q.hom.left (Y.proj ≫ s) ((Limits.pullback.lift_snd _ _ _).trans
    ((congrArg (Y.proj ≫ ·) hs.symm).trans (Category.assoc _ _ _).symm))
  have he : e ≫ (fibreProduct f.left σ).ι ≫ fst _ _ = q.hom.left := sq.lift_fst _ _ _
  -- the fibre consists of the points of `Y` with an object under the trivial torsor
  have ht := trivialFibrations_of_isPullback
    (sq.flip.paste_vert (IsPullback.of_hasPullback Y.proj BG.proj).flip)
    (trivialFibrations_altSlice_trivialTorsor η)
  have := quasicategory_of_trivialFibrations ht
  refine ⟨isDerivedStack_prod hY hη.2.1, BG, η, f, Over.homMk e ?_, hη,
    isEquivalence_section_of_rlp ht ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Limits.pullback.fst Y.proj BG.proj) he).trans
        (Limits.pullback.lift_fst _ _ _))), Over.OverMorphism.ext he⟩
  change e ≫ (fibreProduct f.left σ).ι ≫ fst _ _ ≫ _ = _
  rw [← Category.assoc (fibreProduct f.left σ).ι, ← Category.assoc, he]
  exact Over.w q.hom

/-- Example: the trivial torsor `pt ⟶ pt/G` is the projection to the quotient of the point. -/
theorem isQuotientStack_of_isTrivialTorsorPoint [Algebra ℚ k] {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {π : Prestack.point k ⟶ BG}
    (hπ : IsTrivialTorsorPoint k H η π) : IsQuotientStack k H π := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  obtain ⟨s, hs⟩ := hπ.exists_lift
  let σ := altSlice.forget (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)
  have sq := isPullback_fibreProduct (𝟙 BG.obj.left) σ
  let e := sq.lift π.hom.left s ((Category.comp_id _).trans hs.symm)
  have he : e ≫ (fibreProduct (𝟙 BG.obj.left) σ).ι ≫ fst _ _ = π.hom.left := sq.lift_fst _ _ _
  have ht := trivialFibrations_of_isPullback
    (sq.flip.paste_vert (IsPullback.of_horiz_isIso (snd := BG.proj) (f := BG.proj) (g := 𝟙 _)
      ⟨by simp⟩)) (trivialFibrations_altSlice_trivialTorsor η)
  have := quasicategory_of_trivialFibrations ht
  have hπ' := (congrArg (· ≫ BG.proj) he).trans (Over.w π.hom)
  exact ⟨hη.2.1, BG, η, 𝟙 _, Over.homMk e ((Category.assoc _ _ _).symm.trans hπ'), hη,
    isEquivalence_section_of_rlp ht ((Category.assoc _ _ _).symm.trans hπ'),
    Over.OverMorphism.ext he⟩

/-! ### Quotients over the classifying stack -/

/-- The fibre of a map of prestacks at a point is a prestack. -/
theorem leftFibrations_basePointFibre {Z BG : Prestack k} (f : Z.obj ⟶ BG.obj)
    (b : BG.obj.left _⦋0⦌) : leftFibrations (basePointFibre f b).hom := by
  rw [← Over.w (basePointFibre.fst f b)]
  exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
    (leftFibrations_basePointFibre_fst BG.property f b) Z.property

/-- A derived stack over a classifying stack is the quotient stack of its fibre at the base
point. -/
theorem exists_of_map {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) (hZ : IsDerivedStack Z.obj) (f : Z.obj ⟶ BG.obj) :
    ∃ (X : Prestack k) (q : X ⟶ Z), IsQuotientStack k H q ∧
      X.obj = basePointFibre f (η.left.app _ (trivialTorsor k H)) := by
  let X : Prestack k := ⟨_, leftFibrations_basePointFibre f (η.left.app _ (trivialTorsor k H))⟩
  have : InnerFibration X.obj.hom := X.property.innerFibration
  have := animatedAlgebras.quasicategory k
  have : Quasicategory X.obj.left := quasicategory_of_innerFibration X.obj.hom
  exact ⟨X, ObjectProperty.homMk (basePointFibre.fst f _),
    ⟨hZ, BG, η, f, 𝟙 _, hη, isEquivalence_of_isIso_map (𝟙 _), Category.id_comp _⟩, rfl⟩

/-! ### The trivial group -/

/-- The quotients by the trivial group are the equivalences to derived stacks. -/
theorem isQuotientStack_trivialGroup_iff {X Z : Prestack k} (q : X ⟶ Z) :
    IsQuotientStack k k q ↔ IsDerivedStack Z.obj ∧ InfinityCat.IsEquivalence q.hom.left := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.obj.hom := Z.property.innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.obj.hom
  have hfst {BG : Prestack k} {η : classifyingPoints k k ⟶ BG.obj} (hη : IsClassifyingStack k k η)
      (f : Z.obj ⟶ BG.obj) :
      trivialFibrations (basePointFibre.fst f (η.left.app _ (trivialTorsor k k))).left := by
    have : InnerFibration BG.obj.hom := BG.property.innerFibration
    have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
    exact trivialFibrations_pointFibreProduct_fst f.left (isStronglyInitial_trivialTorsor hη)
  constructor
  · rintro ⟨hZ, BG, η, f, e, hη, he, hq⟩
    have := quasicategory_of_trivialFibrations (hfst hη f)
    exact ⟨hZ, hq ▸ he.comp (isEquivalence_of_trivialFibration _ fun n =>
      hfst hη f _ (MorphismProperty.monomorphisms.infer_property _))⟩
  · rintro ⟨hZ, hq⟩
    let f : Z.obj ⟶ (Prestack.point k).obj := Over.homMk Z.obj.hom (Category.comp_id _)
    have h := hfst (isClassifyingStack_trivialGroup k) f
    have := quasicategory_of_trivialFibrations h
    obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations h
    exact ⟨hZ, Prestack.point k, _, f, q.hom ≫ Over.homMk s
      (by rw [← Over.w (basePointFibre.fst f _), reassoc_of% hs]),
      isClassifyingStack_trivialGroup k, hq.comp (isEquivalence_section_of_rlp h hs),
      Over.OverMorphism.ext ((Category.assoc _ _ _).trans
        ((congrArg (q.hom.left ≫ ·) hs).trans (Category.comp_id _)))⟩

/-! ### Points -/

variable (k H) in
/-- Every affine group has a quotient stack. -/
theorem exists_isQuotientStack :
    ∃ (X Z : Prestack k) (q : X ⟶ Z), IsQuotientStack k H q := by
  obtain ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  obtain ⟨X, q, hq, -⟩ := exists_of_map (H := H) (BG := ⟨W, h.1⟩) (Z := ⟨W, h.1⟩) h h.2.1 (𝟙 _)
  exact ⟨X, _, q, hq⟩

/-- An edge of the base lifts to a left fibration with given source. -/
theorem exists_edge_from {E B : SSet.{u}} {p : E ⟶ B} (hp : leftFibrations p) (x : E _⦋0⦌)
    {b : B _⦋0⦌} (e : SSet.Edge (p.app _ x) b) :
    ∃ y : E _⦋0⦌, p.app _ y = b ∧ Nonempty (SSet.Edge x y) := by
  have hl : HasLiftingProperty (horn.{u} 1 0).ι p :=
    hp _ (leftHornInclusions.intro (n := 0) 0 (by decide))
  have sq : CommSq (SSet.const x) (horn.{u} 1 0).ι p (yonedaEquiv.symm e.edge) := ⟨by
    rw [InfinityCat.horn_one_zero_ι, SSet.const_comp, SSet.const_comp,
      InfinityCat.yonedaEquiv_symm_app_zero]
    exact congrArg SSet.const e.src_eq.symm⟩
  refine ⟨sq.lift.app _ (stdSimplex.obj₀Equiv.symm 1), ?_, ⟨Edge.mk (yonedaEquiv sq.lift) ?_ ?_⟩⟩
  · refine (congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) sq.fac_right).trans ?_
    rw [InfinityCat.yonedaEquiv_symm_app_one]
    exact e.tgt_eq
  · rw [← InfinityCat.yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    have h := congrArg (fun φ => φ.app (op ⦋0⦌)
      (⟨stdSimplex.obj₀Equiv.symm 0, InfinityCat.hornZeroVertex.2⟩ :
        (Λ[1, 0] : SSet.{u}) _⦋0⦌)) sq.fac_left
    exact h.trans (InitialVertex.const_app_zero _ _)
  · rw [← InfinityCat.yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]

/-- The source of a quotient projection has a point, as the fibre at the base point has one over
the zero algebra. -/
theorem nonempty_source {X Z : Prestack k} {q : X ⟶ Z} (hq : IsQuotientStack k H q) :
    Nonempty (X.obj.left _⦋0⦌) := by
  obtain ⟨hZ, BG, η, f, e, hη, he, -⟩ := hq
  obtain ⟨-, -, G, -, -⟩ := he
  suffices h : Nonempty ((basePointFibre f (η.left.app _ (trivialTorsor k H))).left _⦋0⦌) from
    h.map (G.app _)
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  obtain ⟨A, hA⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨z, hz⟩ := IsDerivedStack.exists_point_over hZ hA
  obtain ⟨a⟩ := hA.nonempty_edge (BG.obj.hom.app _ (η.left.app _ (trivialTorsor k H)))
  obtain ⟨y, hy, ⟨d⟩⟩ := exists_edge_from BG.property _ a
  obtain ⟨d'⟩ := IsDerivedStack.nonempty_edge_over hη.2.1 hA hy
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋0⦌)) z).trans hz)
  obtain ⟨c, -⟩ := TwoCells.exists_homMk_eq
    (SSet.Truncated.HomotopyCategory.homMk d.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk d'.toTruncated)
  refine ⟨⟨(z, altSlice.coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm c.edge) _
    (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, c.src_eq])
    (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, c.tgt_eq])), ?_⟩⟩
  change f.left.app _ z = _
  exact (SSet.yonedaEquiv_const _).symm

/-- Nothing is the quotient stack of an empty prestack. -/
theorem not_isQuotientStack_of_isEmpty {X Z : Prestack k} (q : X ⟶ Z)
    [h : IsEmpty (X.obj.left _⦋0⦌)] : ¬ IsQuotientStack k H q :=
  fun hq => h.false (nonempty_source hq).some

end

end DerivedGeometry.QuotientStackSanity
