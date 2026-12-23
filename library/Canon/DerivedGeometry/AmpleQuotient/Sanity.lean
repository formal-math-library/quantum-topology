import Canon.DerivedGeometry.AmpleQuotient
import Canon.DerivedGeometry.AmpleSheaf.Sanity
import Canon.DerivedGeometry.QuotientStack.Sanity
import Canon.Lemmas.DerivedGeometry.AffineTruncation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.NotAmple
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.ProjectiveScaling
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.QuotientStackEquivalence
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Unit
import Canon.Lemmas.DerivedGeometry.UnitLocusQuotient
import Canon.Lemmas.InfinityCat.UniversalMapExtension

/-!
# Tests for quotient stacks with an ample linearisation

* The source's case: an affine algebraic group over a field of characteristic zero acts on a functor
  of points `F`, and a linearised line bundle on `F` is ample.  Then the stack of the quotient
  prestack `[F/G]` is such a quotient of the stack of `F` (`isAmpleQuotientStack_of_action`).  On an
  affine or quasi-affine scheme every action has such a bundle, the structure sheaf
  (`isAmpleQuotientStack_of_isCorepresentable`, `isAmpleQuotientStack_of_isQuasiAffine`).
* Projective space is such a quotient of the complement of the origin in affine space, which the
  multiplicative group scales (`exists_isAmpleQuotientStack_scaling`), and so is the quotient of
  the projective line by a trivial action (`exists_isAmpleQuotientStack_projectiveLine`).
* The quotient of the point is `pt/G` (`isAmpleQuotientStack_point`), and that of a derived stack
  `Y` with an ample line bundle by the trivial action is `Y × pt/G`
  (`isAmpleQuotientStack_trivialAction`).
* The quotients by the trivial group are the derived stacks with an ample line bundle
  (`isAmpleQuotientStack_trivialGroup_iff`).
* An action on a prestack whose classical truncation is affine has an ample linearisation, the
  structure sheaf (`isAmpleQuotientStack_of_isAffine`).
* The notion depends on the quotient stack only up to equivalence
  (`isAmpleQuotientStack_of_isEquivalence`).
* The bundle is linearised: the action preserves it, as maps that agree in the quotient pull it back
  to isomorphic sheaves (`exists_isAmpleOnClassicalPoints_invariant`).
* The group has to be algebraic: a diagonalisable group has an ample quotient exactly if its group
  of characters is finitely generated (`exists_isAmpleQuotientStack_iff_fg`).
* The group matters: over a field the quotient `pt/G` of the point, for a group with a nontrivial
  point, is none by the trivial group (`not_isAmpleQuotientStack_trivialGroup_point`).
* Non-examples: nothing is such a quotient of the empty prestack, nor, over a field, of infinitely
  many copies of the point, which carry no ample bundle.  The quotient of the complement of the
  origin in infinite-dimensional affine space, lifted to the fibre over `pt/G`, is a quotient
  stack without an ample linearisation.
-/

namespace DerivedGeometry.AmpleQuotientSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Prestack
open SatakeTheory.AnimatedEquivalence (isEquivalence_toAnimated)

noncomputable section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-! ### Examples -/

section Examples

variable [Algebra.FiniteType k H]

/-- An action on a prestack with affine classical truncation has an ample linearisation, the
structure sheaf. -/
theorem isAmpleQuotientStack_of_isAffine {X Z : Prestack k} {q : X ⟶ Z}
    (hq : IsQuotientStack k H q)
    (hX : IsAffineSubprestack (X := (classicalDGPoints X : SSet.{u + 1})) Set.univ) :
    IsAmpleQuotientStack k H X Z :=
  ⟨inferInstance, q, hq, structureSheaf Z,
    (AmpleSheafSanity.isAmpleLinearisation_structureSheaf_iff q).2
      (AmpleSheafSanity.isAmpleOnClassicalPoints_structureSheaf X hX)⟩

/-- Example: for every affine algebraic group `G` the classifying stack `pt/G` is an ample quotient
of the point. -/
theorem isAmpleQuotientStack_point {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) : IsAmpleQuotientStack k H (Prestack.point k) BG :=
  have ⟨_, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated k) η
  isAmpleQuotientStack_of_isAffine
    (QuotientStackSanity.isQuotientStack_of_isTrivialTorsorPoint hη hπ)
    (AmpleSheafSanity.isAffineSubprestack_classical_point k)

/-- **The trivial action.**  For a derived stack `Y` with an ample line bundle the quotient
`Y × pt/G` by the trivial action is an ample one. -/
theorem isAmpleQuotientStack_trivialAction {BG Y : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) (hY : IsDerivedStack Y.obj)
    {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hL : IsAmpleOnClassicalPoints Y L) :
    IsAmpleQuotientStack k H Y (Prestack.prod Y BG) := by
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated k) η
  have h : Prestack.prod.lift (𝟙 Y) (Y.toPoint ≫ π) ≫ Prestack.prod.fst Y BG = 𝟙 Y :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
  exact ⟨inferInstance, _, QuotientStackSanity.isQuotientStack_trivialAction hη hπ hY, _,
    (AmpleSheafSanity.isAmpleLinearisation_pullback_iff h L).2 hL⟩

/-- **The trivial group.**  A prestack is its own ample quotient by the trivial group when it is a
derived stack with an ample line bundle. -/
theorem isAmpleQuotientStack_trivialGroup_iff (X : Prestack k) :
    IsAmpleQuotientStack k k X X ↔
      IsDerivedStack X.obj ∧ ∃ L, IsAmpleOnClassicalPoints X L := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration X.obj.hom := X.property.innerFibration
  have : Quasicategory X.obj.left := quasicategory_of_innerFibration X.obj.hom
  refine ⟨fun ⟨_, q, hq, L, hL⟩ => ⟨hq.1, _, hL.2⟩, fun ⟨hX, L, hL⟩ => ⟨inferInstance, 𝟙 X,
      (QuotientStackSanity.isQuotientStack_trivialGroup_iff _).2
        ⟨hX, isEquivalence_of_isIso_map (𝟙 _)⟩, L,
      (AmpleSheafSanity.isAmpleLinearisation_id_iff X L).2 hL⟩⟩

variable (k H) in
/-- Every affine algebraic group has an ample quotient of the point. -/
theorem exists_isAmpleQuotientStack_point :
    ∃ BG : Prestack k, IsAmpleQuotientStack k H (Prestack.point k) BG :=
  have ⟨BG, _, _, hη, _⟩ := exists_classifyingStack_point k H (isEquivalence_toAnimated k)
  ⟨BG, isAmpleQuotientStack_point hη⟩

end Examples

/-- **Diagonalisable groups.**  The group `Spec k[M]` with group of characters `M` has an ample
quotient exactly if it is algebraic, that is, if `M` is finitely generated: tori and groups of roots
of one do, and a product of infinitely many multiplicative groups does not. -/
theorem exists_isAmpleQuotientStack_iff_fg [Nontrivial k] (M : Type u) [AddCommGroup M] :
    (∃ X Z : Prestack k, IsAmpleQuotientStack k (AddMonoidAlgebra k M) X Z) ↔ AddGroup.FG M := by
  rw [← AddMonoidAlgebra.finiteType_iff_group_fg (R := k)]
  exact ⟨fun ⟨_, _, h, _⟩ => h, fun _ => ⟨_, exists_isAmpleQuotientStack_point k _⟩⟩

/-! ### Invariance under equivalence -/

section Invariance

open MonoidalCategory CartesianMonoidalCategory

variable {X Z : Prestack k} {q r : X ⟶ Z} (K : X.points ⊗ Δ[1] ⟶ Z.points)
  (hK : K ≫ Z.proj = fst _ _ ≫ X.proj) (h₀ : ι₀ ≫ K = Hom.points q) (h₁ : ι₁ ≫ K = Hom.points r)

include hK h₀ h₁ in
/-- The pullbacks of a sheaf along homotopic maps are isomorphic. -/
theorem nonempty_iso_pullback (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (LeftClass.hoObj ((underlyingPullback q).app _ L) ≅
      LeftClass.hoObj ((underlyingPullback r).app _ L)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := (isSymmetricMonoidal_qcohProj hm X).isCoCartesianFibration.1
  have : Quasicategory (QCoh X : SSet.{u + 1}) := quasicategory_fibre (qcohProj X) (NFin.pt 1)
  have e₀ : ι₀ ≫ pullbackHomotopy K hK = underlyingPullback q :=
    lift_const_pullbackHomotopy q K hK _ h₀
  have e₁ : ι₁ ≫ pullbackHomotopy K hK = underlyingPullback r :=
    lift_const_pullbackHomotopy r K hK _ h₁
  have := (isInvertibleEdge_iff_isIso_class _).1
    (isInvertibleTransformation_pullbackHomotopy hm K hK L)
  rw [← e₀, ← e₁, ← δ_one_component, ← δ_zero_component]
  exact ⟨asIso (SSet.Truncated.HomotopyCategory.homMk (Edge.mk' _).toTruncated)⟩

include hK h₀ h₁ in
/-- An ample linearisation along a map is one along every homotopic map. -/
theorem isAmpleLinearisation_of_homotopy {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : IsAmpleLinearisation q L) : IsAmpleLinearisation r L := by
  obtain ⟨i⟩ := nonempty_iso_pullback K hK h₀ h₁ L
  exact ⟨hL.1, AmpleSheafSanity.isAmpleOnClassicalPoints_of_iso i hL.2⟩

/-- **Invariance.**  A derived stack that is equivalent to an ample quotient of `X` is one too. -/
theorem isAmpleQuotientStack_of_isEquivalence {W : Prestack k} (h : IsAmpleQuotientStack k H X W)
    (hZ : IsDerivedStack Z.obj) (g : Z ⟶ W) (hg : InfinityCat.IsEquivalence (Hom.points g)) :
    IsAmpleQuotientStack k H X Z := by
  obtain ⟨hH, q, hq, L, hL⟩ := h
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  obtain ⟨r, hr, -, Ψ, hΨ₀, hΨ₁, hΨ⟩ := SSet.leftFibrations.exists_inverse_over Z.property
    W.property (Hom.points g) (Hom.points_proj g) (isWeakEquivalence_fibre_of_isEquivalence g hg)
  let r' : W ⟶ Z := ObjectProperty.homMk (Over.homMk r hr)
  -- the projection to `W` is homotopic to that to `Z` followed by the equivalence
  let K := Hom.points q ▷ Δ[1] ≫ Ψ
  have hK : K ≫ W.proj = fst _ _ ≫ X.proj := by
    rw [Category.assoc, hΨ, whiskerRight_fst_assoc, Hom.points_proj]
  have h₀ : ι₀ ≫ K = Hom.points q := by rw [ι₀_comp_assoc, hΨ₀, Category.comp_id]
  have h₁ : ι₁ ≫ K = Hom.points ((q ≫ r') ≫ g) := by
    rw [ι₁_comp_assoc, hΨ₁]
    exact (Category.assoc _ _ _).symm
  refine ⟨hH, q ≫ r', hq.of_isEquivalence (𝟙 X) g (isEquivalence_of_isIso_map (𝟙 _)) hg hZ
    (areNaturallyEquivalentOver_of_overHomotopy (T := X.obj) (Q := W.obj) W.property K
      (h₀.trans (Category.id_comp _).symm) h₁ hK),
    (underlyingPullback g).app _ L, AmpleSheafSanity.isLineBundle_pullback _ g hL.1, ?_⟩
  have h := (isAmpleLinearisation_of_homotopy K hK h₀ h₁ hL).2
  rwa [← underlyingPullback_trans, NatTrans.comp_app_apply] at h

/-- **The ample bundle is linearised.**  The prestack on which the group acts has an ample line
bundle that the action preserves: maps that agree in the quotient pull it back to isomorphic
sheaves. -/
theorem exists_isAmpleOnClassicalPoints_invariant (h : IsAmpleQuotientStack k H X Z) :
    ∃ q : X ⟶ Z, IsQuotientStack k H q ∧ ∃ M : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      IsAmpleOnClassicalPoints X M ∧ ∀ {Y : Prestack k} {a b : Y ⟶ X},
        AreNaturallyEquivalentOver Z.proj (Hom.points (a ≫ q)) (Hom.points (b ≫ q)) →
          Nonempty (LeftClass.hoObj ((underlyingPullback a).app _ M) ≅
            LeftClass.hoObj ((underlyingPullback b).app _ M)) := by
  obtain ⟨-, q, hq, L, hL⟩ := h
  refine ⟨q, hq, _, hL.2, fun {Y a b} hab => ?_⟩
  obtain ⟨K, h₀, h₁, hK, -⟩ := hab.exists_invertibleTransformation
  have i := nonempty_iso_pullback K (hK.trans (congrArg (_ ≫ ·) (Hom.points_proj _))) h₀ h₁ L
  rwa [← underlyingPullback_trans, ← underlyingPullback_trans] at i

end Invariance

/-! ### Actions of affine algebraic groups over a field of characteristic zero -/

section Field

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (A : ActedFunctor (affineGroupFunctor k H)) {X Z : Prestack k}
  {ηX : (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶ X.obj}
  {ηZ : (ClassicalPrestack.quotient A).animatedPoints ⟶ Z.obj}

/-- **The source's case.**  Let an affine algebraic group `G` act on the functor of points `F`, and
let `q` be the projection from the étale stack of `F` to that of the quotient prestack `[F/G]`.  If
some line bundle on the latter, a linearised one on `F`, is ample on the former, this is an ample
quotient. -/
theorem isAmpleQuotientStack_of_action (hX : IsUniversalMapTo IsDerivedStack ηX)
    (hZ : IsUniversalMapTo IsDerivedStack ηZ) {q : X ⟶ Z}
    (hq : AreNaturallyEquivalentOver Z.obj.hom (ηX ≫ q.hom).left
      (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηZ).left)
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsAmpleLinearisation q L) :
    IsAmpleQuotientStack k H X Z :=
  ⟨inferInstance, q, QuotientStackSanity.isQuotientStack_of_action A hX hZ q hq, L, hL⟩

/-- Example: every action of an affine algebraic group on an affine scheme has an ample
linearisation, the structure sheaf. -/
theorem isAmpleQuotientStack_of_isCorepresentable [A.space.IsCorepresentable]
    (hX : IsUniversalMapTo IsDerivedStack ηX) (hZ : IsUniversalMapTo IsDerivedStack ηZ) :
    IsAmpleQuotientStack k H X Z := by
  obtain ⟨q, hq⟩ := (hX.2.2 Z.obj hZ.1 hZ.2.1).exists_comp_areNaturallyEquivalentOver hZ.1
    (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηZ)
  obtain ⟨x, hx, hxR⟩ := exists_isStronglyInitial_of_isUniversalMapTo
    (Functor.Elements.isInitialOfCorepresentableBy A.space.corepresentableBy) hX
  exact isAmpleQuotientStack_of_isAffine
    (QuotientStackSanity.isQuotientStack_of_action A hX hZ (ObjectProperty.homMk q) hq)
    (isAffineSubprestack_classical_of_isStronglyInitial X hx hxR)

/-- The structure sheaf of a quasi-affine scheme is ample. -/
theorem isAmple_structureModule (S : AlgebraicGeometry.Scheme.{u}) [S.IsQuasiAffine] :
    StatementNotions.IsAmple (AlgebraicGeometry.Scheme.Modules.structureModule S) :=
  StatementNotions.isAmple_of_sections (AlgebraicGeometry.Scheme.Modules.isInvertible_unit S)
    fun x => by
      obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hx, -⟩ :=
        (AlgebraicGeometry.Scheme.IsQuasiAffine.isBasis_basicOpen S).exists_subset_of_mem_open
          (Set.mem_univ x) isOpen_univ
      have h := StatementNotions.nonvanishingLocus_structureModule r
      exact ⟨r, h ▸ hx, h ▸ hr⟩

/-- **Quasi-affine schemes.**  Every action of an affine algebraic group on a quasi-affine scheme
`S` has an ample linearisation, the structure sheaf. -/
theorem isAmpleQuotientStack_of_isQuasiAffine (hX : IsUniversalMapTo IsDerivedStack ηX)
    (hZ : IsUniversalMapTo IsDerivedStack ηZ)
    {S : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [S.left.IsQuasiAffine]
    (e : (AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj S ≅ A.space) :
    IsAmpleQuotientStack k H X Z := by
  obtain ⟨q, hq⟩ := (hX.2.2 Z.obj hZ.1 hZ.2.1).exists_comp_areNaturallyEquivalentOver hZ.1
    (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηZ)
  refine isAmpleQuotientStack_of_action A hX hZ (q := ObjectProperty.homMk q) hq
    (L := structureSheaf Z) ((AmpleSheafSanity.isAmpleLinearisation_structureSheaf_iff _).2 ?_)
  have := animatedAlgebras.quasicategory k
  let φ : (schemeOrdinaryPoints k).obj S ⟶ (ClassicalPrestack.ofFunctor A.space).animatedPoints :=
    ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap e.hom)
  have : IsIso φ := ⟨ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap e.inv),
    (congrArg (fun α => ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α))
      e.hom_inv_id :),
    (congrArg (fun α => ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap α))
      e.inv_hom_id :)⟩
  have := hX.1.innerFibration
  obtain ⟨u, hu⟩ := exists_toSchemeAnimatedPoints k
  obtain ⟨η, hη⟩ := ((hu S).2.2 X.obj hX.1 hX.2.1).exists_comp_areNaturallyEquivalentOver hX.1
    (φ ≫ ηX)
  have h := ((hu S).isUniversalMapTo_iff_isEquivalenceOver hX.1 hX.2.1 hη).1
    ⟨hX.1, hX.2.1, fun V hV hPV => (isLocalAlong_of_isIso hV φ).comp (hX.2.2 V hV hPV)⟩
  exact (AmpleSheafSanity.isAmpleOnClassicalPoints_structureSheaf_iff_isAmple
    ⟨inferInstance, inferInstance⟩ (η := η) (((isUniversalMapTo_id (hu S).1
      (hu S).2.1).isUniversalMapTo_iff_isEquivalenceOver hX.1 hX.2.1
        (CatTransfer.areNaturallyEquivalentOver_rfl _)).2 h)).2 (isAmple_structureModule S.left)

variable (k) in
/-- **Example: projective space** is an ample quotient of the complement of the origin in affine
space, by the multiplicative group, which scales it. -/
theorem exists_isAmpleQuotientStack_scaling (n : ℕ) :
    ∃ (X Z : Prestack k)
      (ηX : (ClassicalPrestack.ofFunctor (ProjectiveScaling.scaling k n).space).animatedPoints ⟶
        X.obj)
      (ηZ : (ClassicalPrestack.quotient (ProjectiveScaling.scaling k n)).animatedPoints ⟶ Z.obj),
      IsUniversalMapTo IsDerivedStack ηX ∧ IsUniversalMapTo IsDerivedStack ηZ ∧
        IsAmpleQuotientStack k (AddMonoidAlgebra k ℤ) X Z := by
  obtain ⟨X, ηX, hX⟩ := exists_isUniversalMapTo_isDerivedStack
    (ClassicalPrestack.ofFunctor (ProjectiveScaling.scaling k n).space).animatedPoints
  obtain ⟨Z, ηZ, hZ⟩ := exists_isUniversalMapTo_isDerivedStack
    (ClassicalPrestack.quotient (ProjectiveScaling.scaling k n)).animatedPoints
  exact ⟨⟨X, hX.1⟩, ⟨Z, hZ.1⟩, ηX, ηZ, hX, hZ,
    isAmpleQuotientStack_of_isQuasiAffine _ hX hZ (ProjectiveScaling.pointsIso k n)⟩

end Field

/-- Example: for the trivial action of an affine algebraic group over a field of characteristic zero
the projective line has an ample quotient. -/
theorem exists_isAmpleQuotientStack_projectiveLine (k : Type) [Field k] [CharZero k] (H : Type)
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] :
    ∃ (X Z : Prestack k)
      (η : (schemeAnimatedPoints k).obj (AlgebraicGeometry.projectiveLine k) ⟶ X.obj),
      IsUniversalMapTo IsDerivedStack η ∧ IsAmpleQuotientStack k H X Z :=
  let ⟨X, Z, η, q, hη, hq, L, hL⟩ := AmpleSheafSanity.exists_isAmpleLinearisation_projectiveLine k H
  ⟨X, Z, η, hη, inferInstance, q, hq, L, hL⟩

/-! ### Consequences and non-examples -/

/-- The target is a derived stack with a line bundle. -/
theorem isDerivedStack_and_exists_isLineBundle {X Z : Prestack k}
    (h : IsAmpleQuotientStack k H X Z) :
    IsDerivedStack Z.obj ∧ ∃ L, IsLineBundle Z L :=
  let ⟨_, _, hq, L, hL⟩ := h
  ⟨hq.1, L, hL.1⟩

/-- Non-example: nothing is an ample quotient of an empty prestack. -/
theorem not_isAmpleQuotientStack_of_isEmpty {X Z : Prestack k} [IsEmpty (X.obj.left _⦋0⦌)] :
    ¬ IsAmpleQuotientStack k H X Z := fun ⟨_, q, hq, _⟩ =>
  QuotientStackSanity.not_isQuotientStack_of_isEmpty q hq

/-- Non-example: over a field infinitely many copies of the point have no ample quotient, by any
group, as no sheaf is ample on them. -/
theorem not_isAmpleQuotientStack_copies (hk : IsField k) (Z : Prestack k) :
    ¬ IsAmpleQuotientStack k H (CopiesOfPoint.copies k) Z := fun ⟨_, _, _, _, _, hL⟩ =>
  AmpleSheafSanity.not_isAmpleOnClassicalPoints_copies hk _ hL

/-- Non-example: over a field let `G` be an affine group scheme with a nontrivial point.  The
classifying stack `pt/G` is no ample quotient of the point by the trivial group. -/
theorem not_isAmpleQuotientStack_trivialGroup_point {k : Type u} [Field k] [Algebra ℚ k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {g : HopfAlgebra.Points k H k} (hg : g ≠ 1) :
    ¬ IsAmpleQuotientStack k k (Prestack.point k) BG := fun ⟨_, q, hq, _⟩ =>
  not_isAmpleOnClassicalPoints_classifyingStack hη hg _
    (AmpleSheafSanity.isAmpleOnClassicalPoints_structureSheaf BG
      (isAffineSubprestack_classical_of_isStronglyInitial BG
        (((QuotientStackSanity.isQuotientStack_trivialGroup_iff q).1 hq).2.isStronglyInitial_app
          (isStronglyInitial_ofAlgebraFunctor_ground k))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w q.hom) (op ⦋0⦌)) _)))

/-- Non-example: over the complement of the origin in infinite-dimensional affine space there is
a quotient stack with no ample linearisation. -/
theorem not_isAmpleQuotientStack_unitLocus {H : Type} [CommRing H]
    [HopfAlgebra (MvPolynomial ℕ ℚ) H] {W : Prestack (MvPolynomial ℕ ℚ)}
    (η : classifyingPoints (MvPolynomial ℕ ℚ) H ⟶ W.obj)
    (hη : IsClassifyingStack (MvPolynomial ℕ ℚ) H η) :
    (∃ q : UnitLocusQuotient.source MvPolynomial.X η ⟶ UnitLocusQuotient.locus MvPolynomial.X W,
      IsQuotientStack (MvPolynomial ℕ ℚ) H q) ∧
    ¬ IsAmpleQuotientStack (MvPolynomial ℕ ℚ) H (UnitLocusQuotient.source MvPolynomial.X η)
      (UnitLocusQuotient.locus MvPolynomial.X W) :=
  ⟨UnitLocusQuotient.isQuotientStack MvPolynomial.X η hη,
    fun ⟨_, _, _, _, _, hL⟩ => UnitLocusQuotient.not_isAmpleOnClassicalPoints η _ hL⟩

end

end DerivedGeometry.AmpleQuotientSanity
