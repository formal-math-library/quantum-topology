import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalInitial
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.DGPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts

/-!
# The classical dg points of the stack of a scheme

The dg points of the stack of a scheme whose algebra has homology in degree zero only are its
affine points.

## Main results

* `DerivedGeometry.exists_isEquivalence_classicalDGPoints`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Over the rationals an animated algebra is discrete exactly when the homology of the dg algebra
is in degree zero alone. -/
theorem homologyVanishes_iff_mem_discreteAnimatedObjects [Algebra ℚ k] (R : (DGAlgebra k) _⦋0⦌) :
    (∀ i : ℤ, i ≠ 0 → (DGModule.self (algebraOf R).1.obj).HomologyVanishes i) ↔
      (toAnimated k).app _ R ∈ discreteAnimatedObjects k := by
  refine ⟨toAnimated_mem_discreteAnimatedObjects, fun h i hi => ?_⟩
  obtain hi | hi := hi.lt_or_gt
  · rintro x ⟨hx, -⟩
    have h₀ : x = 0 := by
      have := IsSemifree.deg_eq_bot (algebraOf R).2 i hi
      change x ∈ (algebraOf R).1.obj.deg i at hx
      rwa [this] at hx
    rw [h₀]
    exact zero_mem _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
    have h₁ := (animatedAlgebras.isTruncated_zero_iff _).2
      ((mem_discreteAnimatedObjects_iff k _).1 h).2 n (by omega)
    rintro x ⟨hx, hd⟩
    exact (homotopyClass_eq_zero_iff (m := op ⦋0⦌) R 0 n ⟨x, hx, hd⟩).1 (h₁.elim _ _)

/-- The embedding of algebras is an equivalence onto the discrete animated algebras. -/
theorem exists_isEquivalence_toDiscreteObjects (k : Type u) [CommRing k] :
    ∃ J : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
        (InfinityCat.fullSubcomplex (animatedAlgebras k) (discreteAnimatedObjects k) :
          SSet.{u + 1}),
      J ≫ (InfinityCat.fullSubcomplex _ (discreteAnimatedObjects k)).ι =
        animatedAlgebras.ofAlgebraFunctor k ∧ InfinityCat.IsEquivalence J := by
  obtain ⟨J, hJ, he⟩ := exists_isEquivalence_toDiscrete k
  let D := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
  let E := InfinityCat.fullSubcomplex (animatedAlgebras k) (discreteAnimatedObjects k)
  let κ := (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι
  let i : (D : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    Subcomplex.homOfLE fun m x hx v => (hx v).1
  let a : (D : SSet.{u + 1}) ⟶ (E : SSet.{u + 1}) := Subcomplex.lift i
    (range_le_fullSubcomplex _ fun v => (mem_discreteAnimatedObjects_iff k _).2
      ((vertex_mem_fullSubcomplex_iff _).1 v.2))
  let b : (E : SSet.{u + 1}) ⟶ (D : SSet.{u + 1}) := Subcomplex.lift (E.ι ≫ κ)
    (range_le_fullSubcomplex _ fun v => (mem_discreteAnimatedObjects_iff k _).1
      ((vertex_mem_fullSubcomplex_iff _).1 v.2))
  have ha : a ≫ E.ι = i := Subcomplex.lift_ι _ _
  have hb₀ : b ≫ D.ι = E.ι ≫ κ := Subcomplex.lift_ι _ _
  have hb : b ≫ i = E.ι := (cancel_mono κ).1 hb₀
  have : Mono i := mono_of_mono_fac (show i ≫ κ = D.ι from rfl)
  have : IsIso a := ⟨b, (cancel_mono i).1 ((Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) hb).trans (ha.trans (Category.id_comp _).symm))),
    (cancel_mono E.ι).1 ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·)
      ha).trans (hb.trans (Category.id_comp _).symm)))⟩
  have hq : Quasicategory (D : SSet.{u + 1}) := he.2.1
  exact ⟨J ≫ a, (Category.assoc _ _ _).trans ((congrArg (J ≫ ·) ha).trans
    ((cancel_mono κ).1 ((Category.assoc _ _ _).trans hJ))), he.comp (isEquivalence_of_isIso a)⟩

/-- A map out of the points of a scheme takes them to points over discrete algebras. -/
theorem app_schemeOrdinaryPoints_mem_discreteAnimatedObjects {X : Over (Spec (CommRingCat.of k))}
    {W : Over (animatedAlgebras k)} (η : (schemeOrdinaryPoints k).obj X ⟶ W)
    (x : ((schemeOrdinaryPoints k).obj X).left _⦋0⦌) :
    W.hom.app _ (η.left.app _ x) ∈ discreteAnimatedObjects k := by
  rw [← NatTrans.comp_app_apply, Over.w η]
  exact ofAlgebraFunctor_mem_discreteAnimatedObjects k ((nerveMap (CategoryOfElements.π
    ((Scheme.schemePoints (CommRingCat.of k)).obj X))).app _ x)

/-- **The classical dg points of the stack of a scheme are the affine points of the scheme.** -/
theorem exists_isEquivalence_classicalDGPoints [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {X : Over (Spec (CommRingCat.of k))}
    {Z : Prestack k} {η : (schemeOrdinaryPoints k).obj X ⟶ Z.obj}
    (hη : IsUniversalMapTo IsDerivedStack η)
    (s : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⟶
      (Prestack.dgPoints Z : SSet.{u + 1}))
    (hs : AreNaturallyEquivalent (η.left : nerve _ ⟶ Z.points)
      (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _)) :
    ∃ t : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⟶
        (Prestack.classicalDGPoints Z : SSet.{u + 1}),
      t ≫ (Prestack.classicalDGPoints Z).ι = s ∧ InfinityCat.IsEquivalence t := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.proj := Z.2.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  let Q : Set (Z.points _⦋0⦌) := {z | Z.proj.app _ z ∈ discreteAnimatedObjects k}
  have hQ : ∀ a b, Z.points.VertexIso a b → a ∈ Q → b ∈ Q := by
    rintro a b ⟨m⟩ ha
    obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
    have hinv : Z.points.IsInvertibleEdge ε.edge := by
      rw [isInvertibleEdge_iff_isIso_homMk, hε]
      exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
    exact mem_discreteAnimatedObjects_of_isInvertibleEdge k
      (((isInvertibleEdge_iff_edge ε).2 hinv).map Z.proj) ha
  -- the affine points of the scheme are the points over discrete algebras
  obtain ⟨J, hJ, hJe⟩ := exists_isEquivalence_toDiscreteObjects k
  obtain ⟨q, -, sq⟩ := exists_isPullback_fullSubcomplex_preimage Z.proj (discreteAnimatedObjects k)
  have hq : leftFibrations q :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq Z.2
  let N := fibreProduct Z.proj (animatedAlgebras.ofAlgebraFunctor k)
  have sqN : IsPullback (N.ι ≫ fst _ _) (N.ι ≫ snd _ _) Z.proj
      (animatedAlgebras.ofAlgebraFunctor k) := isPullback_fibreProduct _ _
  obtain ⟨m, hm₁, hm₂⟩ := sq.exists_lift (N.ι ≫ fst _ _) ((N.ι ≫ snd _ _) ≫ J)
    (sqN.w.trans ((congrArg ((N.ι ≫ snd _ _) ≫ ·) hJ.symm).trans (Category.assoc _ _ _).symm))
  have sqm : IsPullback m (N.ι ≫ snd _ _) q J := by
    refine IsPullback.of_right ?_ hm₂ sq
    rw [hm₁, hJ]
    exact sqN
  obtain ⟨-, -, g, -, hg⟩ := id hJe
  have hm := ((leftFibrations.isCoCartesianFibration hq).exists_isEquivalence_lift_of_isPullback
    sqm hJe hg.symm).1
  have ha := (isEquivalence_schemeOnClassicalPoints hT η hη).comp hm
  have ha' : (schemeOnClassicalPoints η ≫ m) ≫ (InfinityCat.fullSubcomplex Z.points Q).ι =
      η.left := (Category.assoc _ _ _).trans (congrArg (schemeOnClassicalPoints η ≫ ·) hm₁)
  -- so are the classical dg points
  obtain ⟨b, hb, hbe⟩ : ∃ b : (Prestack.classicalDGPoints Z : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex Z.points Q : SSet.{u + 1}),
      b ≫ (InfinityCat.fullSubcomplex Z.points Q).ι = (Prestack.classicalDGPoints Z).ι ≫
        (Prestack.dgPoints Z).ι ≫ fst _ _ ∧ InfinityCat.IsEquivalence b :=
    exists_isEquivalence_restrict_of_iff (Prestack.isEquivalence_dgPoints_fst hT Z)
      (fun y => (homologyVanishes_iff_mem_discreteAnimatedObjects _).trans
        (iff_of_eq (congrArg (· ∈ discreteAnimatedObjects k) y.2.symm))) hQ
  have : Quasicategory ((schemeOrdinaryPoints k).obj X).left :=
    inferInstanceAs (Quasicategory (nerve _))
  have hsc : Subcomplex.range s ≤ Prestack.classicalDGPoints Z := by
    refine range_le_fullSubcomplex _ fun x =>
      (homologyVanishes_iff_mem_discreteAnimatedObjects _).2
        (Set.mem_of_eq_of_mem (s.app _ x).2.symm (hQ _ _
          (vertexIso_app_of_areNaturallyEquivalent hs x)
          (app_schemeOrdinaryPoints_mem_discreteAnimatedObjects η x)))
  let t : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⟶
    (Prestack.classicalDGPoints Z : SSet.{u + 1}) := Subcomplex.lift s hsc
  have ht : t ≫ (Prestack.classicalDGPoints Z).ι = s := Subcomplex.lift_ι s hsc
  have e : t ≫ b ≫ (InfinityCat.fullSubcomplex Z.points Q).ι =
      s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _ :=
    (congrArg (t ≫ ·) hb).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (Prestack.dgPoints Z).ι ≫ fst _ _) ht))
  have h : AreNaturallyEquivalent
      ((schemeOnClassicalPoints η ≫ m) ≫ (InfinityCat.fullSubcomplex Z.points Q).ι)
      (t ≫ b ≫ (InfinityCat.fullSubcomplex Z.points Q).ι) := by
    rw [ha', e]
    exact hs
  exact ⟨t, ht, isEquivalence_of_comparison ha hbe h⟩

end DerivedGeometry

end
