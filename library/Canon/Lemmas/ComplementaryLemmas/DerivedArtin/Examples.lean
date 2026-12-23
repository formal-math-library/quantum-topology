import Canon.DerivedGeometry.AffineOpenCover
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Levels
import Canon.Lemmas.DerivedGeometry.ArtinStack.PointCopies
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.EtaleGroup
import Canon.Lemmas.FurtherTheory.QuasiSmooth.ClassifyingOpens

/-!
# Examples of `m`-Artin stacks

The disjoint union of copies of the point is `0`-Artin, and not affine if there are infinitely many
copies.  Algebraic stacks with affine diagonal are `1`-Artin, for instance the torsors under an
étale affine group.  These are not `0`-Artin if the group has a rational point other than the unit,
which is an automorphism of the trivial torsor.

## Main results

* `ComplementaryLemmas.DerivedArtin.isArtin_zero_pointCopies`,
  `ComplementaryLemmas.DerivedArtin.not_isStronglyInitial_pointCopies`: copies of the point.
* `ComplementaryLemmas.DerivedArtin.isArtin_one_of_isArtinStack`: algebraic stacks with affine diagonal.
* `ComplementaryLemmas.DerivedArtin.not_hasAffineOpenCover_torsorPrestack`: torsors under a group.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open HopfAlgebra SatakeTheory.DerivedFoundations ComplementaryLemmas.DerivedScheme

namespace ComplementaryLemmas.DerivedArtin

/-- A disjoint union of affine schemes is covered by affine opens. -/
theorem IsArtin.hasAffineOpenCover {k : Type u} [CommRing k] {Y : Prestack k} (h : IsArtin 0 Y) :
    Y.HasAffineOpenCover := fun x hx =>
  have ⟨_, _, _, hy, _⟩ := h
  have ⟨i, he⟩ := hy.2 x hx
  ⟨_, hy.1 i, he⟩

/-- **Algebraic stacks with affine diagonal** are `1`-Artin. -/
theorem isArtin_one_of_isArtinStack {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
    (h : Y.IsArtinStack) : IsArtin 1 Y :=
  isArtin_of_isArtinOfLevel 1 h.1 (isArtinOfLevel_one_iff.2 h.2)

/-- Affine Zariski opens that cover a prestack and of which no two have a point in common over a
ring other than zero make it their disjoint union. -/
theorem exists_isDisjointAtlas {k : Type u} [CommRing k] {Y : Prestack k} {ι : Type u}
    {P : ι → Set (Y.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i))
    (ha : ∀ i, IsAffineSubprestack (P i))
    (hc : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ i, x ∈ P i)
    (hd : ∀ i j x, x ∈ P i → x ∈ P j →
      i = j ∨ Subsingleton (pointRing (animatedAlgebras.piZero k) Y.proj x)) :
    ∃ y : ι → AffineOver Y.obj, IsDisjointAtlas Y y := by
  choose c hc' using ha
  have hmem (i) : (c i).1 ∈ P i := (vertex_mem_fullSubcomplex_iff _).1 (c i).2
  refine ⟨fun i => (c i).1, ⟨fun i => ⟨_, hP i, (c i).2, hc' i⟩, fun x hx => ?_⟩,
    fun i j x ⟨e⟩ ⟨d⟩ => hd i j x ((hP i).mem_of_edge e (hmem i)) ((hP j).mem_of_edge d (hmem j))⟩
  obtain ⟨i, hi⟩ := hc x hx
  obtain ⟨e⟩ := (hc' i).nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hi⟩
  exact ⟨i, ⟨e.map (InfinityCat.fullSubcomplex _ _).ι⟩⟩

variable (k : Type u) [CommRing k] (I : Type u)

/-- **The disjoint union of copies of the point** is `0`-Artin. -/
theorem isArtin_zero_pointCopies : IsArtin 0 (pointCopies k (ULift.{u + 1} I)) := by
  refine ⟨isDerivedStack_pointCopies k _, I, exists_isDisjointAtlas
    (P := fun i : I => FurtherNotions.elementsIn fun R => {oneCopy k (ULift.up.{u + 1} i) R})
    (fun i => isZariskiOpen_oneCopy k _)
    (fun i => FurtherNotions.isAffineSubprestack_elementsIn (map_oneCopy k _)) (fun x hx => ?_)
    fun i j x hi hj => ?_⟩
  · obtain ⟨i, hi⟩ := exists_mem_oneCopy k hx
    exact ⟨i.down, hi⟩
  · refine or_iff_not_imp_left.2 fun h => subsingleton_of_zero_eq_one ?_
    have h' := DFunLike.congr_fun (congrArg Subtype.val (hi.symm.trans hj)) (ULift.up.{u + 1} i)
    exact ((Finsupp.single_eq_same.symm.trans h').trans (Finsupp.single_eq_of_ne
      fun e => h (ULift.up_injective e))).symm

variable {k I} in
/-- Infinitely many copies of the point are not affine. -/
theorem not_isStronglyInitial_pointCopies [Nontrivial k] [Infinite I]
    (x : (pointCopies k (ULift.{u + 1} I)).points _⦋0⦌) : ¬ IsStronglyInitial x := fun hx =>
  have ⟨s, hs⟩ := exists_finset_of_isJointlySurjective k
    (isJointlySurjective_of_isStronglyInitial hx)
  Set.infinite_univ ((s ⟨⟩).finite_toSet.subset fun i _ => (hs i).choose_spec)

/-- **The torsors under a group with a nontrivial point** are not covered by affine opens. -/
theorem not_hasAffineOpenCover_torsorPrestack (k H : Type u) [Field k] [CommRing H]
    [HopfAlgebra k H] {g : HopfAlgebra.Points k H k} (hg : g ≠ 1) :
    ¬ (torsorPrestack k H).HasAffineOpenCover := by
  intro hcov
  let a : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  let l : a ⟶ a := ⟨𝟙 _, g, rfl⟩
  let η := classifyingToTorsorStack k H
  let e : SSet.Edge (trivialTorsor k H) (trivialTorsor k H) := nerve.edgeMk l
  have h₀ : (torsorPrestack k H).proj.app _ (η.left.app _ (trivialTorsor k H)) =
      (classifyingPoints k H).hom.app _ (trivialTorsor k H) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _
  obtain ⟨hO⟩ := nonempty_isInitial_pointRing (torsorPrestack.isStronglyInitial_trivialPoint k H)
  obtain ⟨y, hy, ⟨f⟩⟩ := hcov _ (MulEquiv.isField (Field.toIsField k) (CommAlgCat.algEquivOfIso
    (hO.uniqueUpToIso CommAlgCat.isInitialSelf)).toMulEquiv)
  have key := Prestack.homEquiv_loop_of_isAffineOpenPoint (T := ClassicalPrestack.torsors k H)
    (torsorPrestack.isPullback_torsor k H).w hy f (e.map η.left) <| by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌)) e.edge).trans ?_
      refine Eq.trans ?_ (congrArg ((animatedAlgebras k).σ 0) h₀).symm
      refine Eq.trans ?_ (SSet.σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 _)
      exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl rfl)
  let T := componentTorsors k H ⋙ torsorClassifyingFunctor k H
  have aux {ψ : nerve (ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) ⟶
      nerve (LocallyTrivialTorsor k H)} (hψ : ψ = nerveMap T)
      (h : nerve.homEquiv ((nerve.edgeMk l).map ψ) = 𝟙 _) : T.map l = 𝟙 _ := by
    subst hψ
    exact (nerve.homEquiv_edgeMk_map_nerveMap l T).symm.trans h
  have := (fullyFaithfulClassifyingFunctor k H).faithful
  exact hg (congrArg ActedFunctor.QuotientPoint.Hom.elem (T.map_injective
    ((aux (Limits.pullback.lift_fst _ _ _) key).trans (T.map_id a).symm)))

end ComplementaryLemmas.DerivedArtin
