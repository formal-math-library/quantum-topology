import Canon.AlgebraicGeometry.Prestack.StackifiedRealization
import Canon.DerivedGeometry.CechPrestack.Sanity
import Canon.DerivedGeometry.ClassicalPoints.Sanity
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ComplementaryLemmas.ClassifyingStackLoops
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors
import Canon.Lemmas.MainEquivalence.ClassifyingPrestack.RootTwoTorsor

/-!
# Tests for the stackified realisation of a simplicial prestack

* Every simplicial prestack has a stackified realisation, which is a derived stack and unique up to
  equivalence.  It is formed in two steps: the geometric realisation in prestacks, and its
  stackification.
* A derived stack is the stackified realisation of the Čech nerve of each étale surjection to it.
* For an affine group `G`, the classifying stack `pt/G` is the stackified realisation of the Čech
  nerve of the base point of the classifying prestack.  For the square roots of unity over the
  rationals the point is not: the quotient of the point by this group is more than a point.
-/

section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory DerivedGeometry
open DerivedGeometry.CechPrestackSanity (isUniversalMapTo_augmentation_iff
  isLocalAlong_augmentation_of_etale)

namespace ComplementaryLemmas.StackifiedRealizationSanity

variable {k : Type u} [CommRing k] {S : SimplicialObject (Prestack k)} {R Z Z' : Prestack k}
  {η : Prestack.totalPoints S ⟶ Z.obj}

variable (S) in
/-- Every simplicial prestack has a stackified realisation. -/
theorem exists_isStackifiedRealization :
    ∃ (Z : Prestack k) (η : Prestack.totalPoints S ⟶ Z.obj), IsStackifiedRealization S η :=
  have ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack (Prestack.totalPoints S)
  ⟨⟨W, h.1⟩, η, h⟩

/-- The stackified realisation is a derived stack. -/
theorem isDerivedStack (h : IsStackifiedRealization S η) : IsDerivedStack Z.obj :=
  h.2.1

/-- Two stackified realisations are equivalent over animated algebras, by an equivalence compatible
with the maps from the simplicial prestack. -/
theorem exists_isEquivalenceOver (h : IsStackifiedRealization S η)
    {η' : Prestack.totalPoints S ⟶ Z'.obj} (h' : IsStackifiedRealization S η') :
    ∃ e : Z ⟶ Z', InfinityCat.IsEquivalenceOver Z.proj Z'.proj (Prestack.Hom.points e) ∧
      InfinityCat.AreNaturallyEquivalentOver Z'.proj (η ≫ e.hom).left η'.left :=
  have := animatedAlgebras.quasicategory k
  have ⟨e, he, he'⟩ := SSet.IsUniversalMapTo.exists_isEquivalenceOver h h'
  ⟨ObjectProperty.homMk e, he, he'⟩

/-- **`L(|S|)`.** Let a prestack `R` be the geometric realisation `|S|`.  Then the stackified
realisations of `S` are the stackifications of `R`. -/
theorem isStackifiedRealization_comp_iff {p : Prestack.totalPoints S ⟶ R.obj}
    (hp : SSet.IsUniversalMapTo ⊤ p) (q : R ⟶ Z) :
    IsStackifiedRealization S (p ≫ q.hom) ↔ SSet.IsUniversalMapTo IsDerivedStack q.hom :=
  ⟨fun h ↦ ⟨h.1, h.2.1, fun W hW hW' ↦ (hp.2.2 W hW trivial).of_comp_left (h.2.2 W hW hW')⟩,
    fun h ↦ ⟨h.1, h.2.1, fun W hW hW' ↦ (hp.2.2 W hW trivial).comp (h.2.2 W hW hW')⟩⟩

/-- **Étale surjections.** A derived stack is the stackified realisation of the Čech nerve of each
étale surjection to it (Gaitsgory–Rozenblyum, volume 1, Lemma 2.3.8 on p.150). -/
theorem isStackifiedRealization_cechNerve [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y)
    (hY : IsDerivedStack Y.obj)
    (hf : ∀ y, ∃ x y', Nonempty (SSet.Edge ((Prestack.Hom.points f).app _ x) y') ∧
      ∃ e : SSet.Edge y y', animatedAlgebras.IsEtale (Y.proj.app _ e.edge) ∧
        animatedAlgebras.IsFaithfullyFlat (Y.proj.app _ e.edge)) :
    IsStackifiedRealization (cechNerve f) (Prestack.totalPoints.map (cechNerve.augmented f)) :=
  ⟨Y.property, hY, fun _ _ hW ↦ isLocalAlong_augmentation_of_etale f hf hW⟩

/-- A derived stack is the stackified realisation of the Čech nerve of its identity. -/
theorem isStackifiedRealization_cechNerve_id {Y : Prestack k} (hY : IsDerivedStack Y.obj) :
    IsStackifiedRealization (cechNerve (𝟙 Y))
      (Prestack.totalPoints.map (cechNerve.augmented (𝟙 Y))) :=
  ⟨Y.property, hY, fun W hW _ ↦ ((isUniversalMapTo_augmentation_iff (𝟙 Y)).2
    fun y ↦ ⟨y, ⟨SSet.Edge.id y⟩⟩).2.2 W hW trivial⟩

/-- Every point of a left fibration with a universal map from `T` receives an edge from the image of
a point of `T`. -/
theorem exists_edge_of_isUniversalMapTo {T W : Over (animatedAlgebras k)} {i : T ⟶ W}
    (hi : SSet.IsUniversalMapTo ⊤ i) (y : W.left _⦋0⦌) :
    ∃ t, Nonempty (SSet.Edge (i.left.app _ t) y) := by
  have := animatedAlgebras.quasicategory k
  have := hi.1.innerFibration
  have := SSet.quasicategory_of_innerFibration W.hom
  have hP (y y' : W.left _⦋0⦌) (e : SSet.Edge y y') :
      (∃ t, Nonempty (SSet.Edge (i.left.app _ t) y)) →
        ∃ t, Nonempty (SSet.Edge (i.left.app _ t) y') := fun ⟨t, ⟨a⟩⟩ ↦
    ⟨t, ⟨(InfinityCat.exists_compStruct a e).choose⟩⟩
  refine hi.mem {y | ∃ t, Nonempty (SSet.Edge (i.left.app _ t) y)} (fun z l hl ↦ ?_)
    (SSet.leftHornInclusions.rlp.comp_mem _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι _ hP) hi.1) trivial
    (fun t ↦ ⟨t, ⟨SSet.Edge.id _⟩⟩) y
  have h := SSet.leftFibrations.areNaturallyEquivalent_of_homotopy hi.1 (snd Δ[0] _ ≫ l)
    (p := SSet.const z) (by rw [Category.assoc, hl, SSet.comp_const, SSet.comp_const]) rfl rfl
  obtain ⟨e, -⟩ := h.exists_edge (SSet.stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨e', -⟩ := h.symm.exists_edge (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact ⟨hP _ _ e, hP _ _ e'⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **`pt/G`.** For an affine group `G` let `R` be its classifying prestack.  The classifying stack of
`G` is the stackified realisation of the Čech nerve of a map from the point to `R`. -/
theorem exists_isStackifiedRealization_classifyingStack {η : classifyingPoints k H ⟶ Z.obj}
    (h : IsClassifyingStack k H η) :
    ∃ (R : Prestack k) (i : classifyingPoints k H ⟶ R.obj) (b : Prestack.point k ⟶ R)
      (θ : Prestack.totalPoints (cechNerve b) ⟶ Z.obj),
      SSet.IsUniversalMapTo ⊤ i ∧ IsStackifiedRealization (cechNerve b) θ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨D, i, hi⟩ := ClassicalPointsSanity.exists_extension
    (ClassicalPrestack.classifying (affineGroupFunctor k H))
  have := hi.1.innerFibration
  have := SSet.quasicategory_of_innerFibration D.hom
  let R : Prestack k := ⟨D, hi.1⟩
  obtain ⟨σ, hσ, hσ'⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hi.1 (𝟙 _)
    (isStronglyInitial_ofAlgebraFunctor_ground k) (i.left.app _ (trivialTorsor k H))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w i) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  let b : Prestack.point k ⟶ R := ObjectProperty.homMk (Over.homMk σ hσ)
  have hb := (isUniversalMapTo_augmentation_iff b).2 fun y ↦ by
    obtain ⟨t, ⟨e⟩⟩ := exists_edge_of_isUniversalMapTo hi y
    obtain ⟨o, rfl⟩ := nerveEquiv.symm.surjective t
    let m : (⟨CommAlgCat.of k k, PUnit.unit⟩ :
        ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) ⟶ o :=
      ⟨CommAlgCat.ofHom (Algebra.ofId k _), 1, rfl⟩
    exact ⟨_, ⟨(InfinityCat.exists_compStruct
      (((nerve.edgeMk m).map i.left).ofEq (hσ'.symm) rfl) e).choose⟩⟩
  obtain ⟨q, hq⟩ := (hi.2.2 Z.obj Z.property trivial).exists_comp_areNaturallyEquivalentOver
    Z.property η
  refine ⟨R, i, b, Prestack.totalPoints.map (cechNerve.augmented b) ≫ q, hi,
    (isStackifiedRealization_comp_iff hb (ObjectProperty.homMk q)).2 ⟨h.1, h.2.1, fun W hW hW' ↦ ?_⟩⟩
  exact SSet.IsLocalAlong.of_comp_left (hi.2.2 W hW trivial)
    (SSet.IsLocalAlong.of_areNaturallyEquivalentOver hW
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm h.1.isCoCartesianFibration hq)
      (h.2.2 W hW hW'))

/-- **The quotient is not taken in sets.** The square roots of unity over the rationals act on a
point, and the stackified realisation of this action, the Čech nerve of a map from the point to the
classifying prestack, is not a point. -/
theorem exists_not_isStackifiedRealization_point :
    ∃ (R : Prestack ℚ) (i : classifyingPoints ℚ MainEquivalence.signFunctions ⟶ R.obj)
      (b : Prestack.point ℚ ⟶ R), SSet.IsUniversalMapTo ⊤ i ∧
      ∀ θ : Prestack.totalPoints (cechNerve b) ⟶ (Prestack.point ℚ).obj,
        ¬ IsStackifiedRealization (cechNerve b) θ := by
  have := animatedAlgebras.quasicategory ℚ
  have := HopfAlgebra.smooth_of_finiteType_of_charZero ℚ MainEquivalence.signFunctions
  obtain ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack
    (classifyingPoints ℚ MainEquivalence.signFunctions)
  let Z : Prestack ℚ := ⟨W, h.1⟩
  have := CechPrestackSanity.quasicategory_points Z
  have := CechPrestackSanity.quasicategory_points (Prestack.point ℚ)
  obtain ⟨R, i, b, θ, hi, hθ⟩ := exists_isStackifiedRealization_classifyingStack (Z := Z) h
  refine ⟨R, i, b, hi, fun θ' hθ' ↦ ?_⟩
  obtain ⟨e, he, -⟩ := exists_isEquivalenceOver hθ hθ'
  obtain ⟨z, hz, hz'⟩ := MainEquivalence.exists_isEmpty_edge (Z := Z) h
    MainEquivalence.rootTwoTorsor (HopfAlgebra.AffineTorsor.isLocallyTrivial_of_smooth _)
      MainEquivalence.isEmpty_trivialisation_rootTwoTorsor
  have hp (y : Z.points _⦋0⦌) : (Prestack.Hom.points e).app _ y = Z.proj.app _ y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj e) (op ⦋0⦌)) y
  have ht : Z.proj.app _ (η.left.app _ (trivialTorsor ℚ MainEquivalence.signFunctions)) =
      (animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of ℚ ℚ)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  obtain ⟨g⟩ := MainEquivalence.nonempty_edge_of_isEquivalence he.isEquivalence
    ((SSet.Edge.id _).ofEq (hp _).symm ((ht.trans hz.symm).trans (hp z).symm))
  exact hz'.false g

end ComplementaryLemmas.StackifiedRealizationSanity

end
