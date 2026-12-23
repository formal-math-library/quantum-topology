import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange

/-!
# Strict base change of left adjointable maps of prestacks

Along a map that is a left fibration on points a strict pullback of prestacks maps to the fibre
product by paths by a pointwise equivalence.  So the opposite side of such a square is universally
left adjointable with the map, and an arrow universal to pullback along the map stays universal
when pulled back along the square.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `DerivedGeometry.Prestack.isPointwiseEquivalence_lift_left`: the comparison.
* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.of_isPullback`: base change.
* `DerivedGeometry.Prestack.IsLeftAdjointableAt.exists_universal_edge_of_isPullback`: edges
  universal on both sides of a square.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X U V T : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
  {a : T ⟶ X} {b : T ⟶ U}

omit [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] in
/-- A strict pullback along a map that is a left fibration on points maps to the fibre product by
paths by a pointwise equivalence. -/
theorem isPointwiseEquivalence_lift_left (hf : SSet.leftFibrations f.hom.left)
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) (w : a ≫ f = b ≫ g) :
    IsPointwiseEquivalence (fibreProduct.lift a b w) := by
  obtain ⟨Q, p, q, s, hp, hq, hsp, hsq⟩ := InfinityCat.pathFibreProduct.exists_trivialSpan_left
    a.hom b.hom X.property V.property hf h (congrArg InducedCategory.Hom.hom w)
  have hQ : SSet.leftFibrations Q.hom := by
    rw [← Over.w p]
    exact leftHornInclusions.rlp.comp_mem _ _
      (fun _ _ i hi => hp i (by
        cases hi; exact MorphismProperty.monomorphisms.infer_property _)) T.property
  let Q' : Prestack k := ⟨Q, hQ⟩
  let p' : Q' ⟶ T := ObjectProperty.homMk p
  let q' : Q' ⟶ fibreProduct f g := ObjectProperty.homMk q
  let s' : T ⟶ Q' := ObjectProperty.homMk s
  rw [show fibreProduct.lift a b w = s' ≫ q' from ObjectProperty.hom_ext _ hsq.symm]
  exact (isPointwiseEquivalence_of_section (p := p') (ObjectProperty.hom_ext _ hsp) hp).comp
    (isPointwiseEquivalence_of_rlp hq)

/-- **Universal left adjointability passes to strict base changes** along a map that is a left
fibration on points. -/
theorem IsUniversallyLeftAdjointable.of_isPullback (H : IsUniversallyLeftAdjointable f)
    (hf : SSet.leftFibrations f.hom.left)
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) :
    IsUniversallyLeftAdjointable b :=
  have w : a ≫ f = b ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  (H.baseChange g).of_square (isPointwiseEquivalence_lift_left hf h w)
    (isPointwiseEquivalence_id _)
    ((fibreProduct.lift_snd a b w).trans (Category.comp_id _).symm)

/-- **Universal arrows are kept by strict base change.** -/
theorem IsLeftAdjointableAt.isKeptUniversal_of_isPullback (H : IsLeftAdjointableAt f (𝟙 V))
    (hf : SSet.leftFibrations f.hom.left)
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) (w : a ≫ f = b ≫ g)
    {M : qcohHo.obj (op X)} {N : qcohHo.obj (op V)} {η : M ⟶ (sheafPullback f).obj N}
    (hη : (sheafPullback f).IsUniversalArrowTo η) : IsKeptUniversal w η := by
  have := (isPointwiseEquivalence_lift_left hf h w).isEquivalence_qcohHo_map
  have := isEquivalence_qcohHo_map_incl g
  have e : fibreProduct.lift a b w ≫ fibreProduct.toPathReplacement f g =
      b ≫ pathReplacement.incl g := by
    rw [show pathReplacement.incl g = fibreProduct.lift g (𝟙 U)
      ((Category.comp_id g).trans (Category.id_comp g).symm) from rfl]
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst_assoc,
        Category.assoc, fibreProduct.lift_fst, w]
    · rw [Category.assoc, fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd,
        Category.assoc, fibreProduct.lift_snd, Category.comp_id]
    · refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (fibreProduct.toPathReplacement_path f g)).trans ?_)
      refine (fibreProduct.lift_path a b w).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (fibreProduct.lift_path g (𝟙 U) _))).symm
      rw [w, Category.comp_id]
      exact Category.assoc _ _ _
  have key := (isKeptUniversal_cube_iff (κ := 𝟙 X) (ι := 𝟙 V)
    (κ' := fibreProduct.lift a b w) (ι' := pathReplacement.incl g)
    (fibreProduct.toPathReplacement_proj f g).symm w (by simp) e
    (by rw [fibreProduct.lift_fst, Category.comp_id])
    ((fibreProduct.lift_fst g (𝟙 U)
      ((Category.comp_id g).trans (Category.id_comp g).symm)).trans (Category.comp_id g).symm)
      η).2
      (H.isKeptUniversal_proj g hη)
  rw [IsKeptUniversal] at key ⊢
  have hn := CategoryTheory.Functor.congr_hom (sheafPullback_id X) η
  simp only [hn, Functor.map_comp, eqToHom_map, Functor.id_map, Category.assoc,
    eqToHom_trans] at key
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).1 key

/-- An edge and its copy with an equal end have the same simplex. -/
private theorem edge_eq_edge_mk {S : SSet.{u}} {x y y' : S _⦋0⦌} (e : Edge x y) (h : y = y') :
    e.edge = (Edge.mk e.edge e.src_eq (e.tgt_eq.trans h)).edge :=
  rfl

/-- **Universal edges on both sides of a strict square**: when pullback along `f` has universal
arrows out of all sheaves, each sheaf has an edge universal to pullback along `f` whose pullback
along `a` is universal to pullback along `b`. -/
theorem IsLeftAdjointableAt.exists_universal_edge_of_isPullback
    (H : IsLeftAdjointableAt f (𝟙 V))
    (hE : ∀ M : qcohHo.obj (op X), ∃ (N : qcohHo.obj (op V)) (η : M ⟶ (sheafPullback f).obj N),
      (sheafPullback f).IsUniversalArrowTo η)
    (hQ : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1}))
    (hf : SSet.leftFibrations f.hom.left)
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left)
    (y : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    ∃ (x : (QCoh V : SSet.{u + 1}) _⦋0⦌) (η : Edge y ((underlyingPullback f).app _ x))
      (η' : Edge ((underlyingPullback a).app _ y)
        ((underlyingPullback b).app _ ((underlyingPullback g).app _ x))),
      η'.edge = (underlyingPullback a).app _ η.edge ∧
      (SSet.Truncated.mapHomotopyCategory
          ((truncation 2).map (underlyingPullback f))).IsUniversalArrowTo
        (M := HomotopyCategory.mk y) (N := HomotopyCategory.mk x)
        (HomotopyCategory.homMk η.toTruncated) ∧
      (SSet.Truncated.mapHomotopyCategory
          ((truncation 2).map (underlyingPullback b))).IsUniversalArrowTo
        (M := HomotopyCategory.mk ((underlyingPullback a).app _ y))
        (N := HomotopyCategory.mk ((underlyingPullback g).app _ x))
        (HomotopyCategory.homMk η'.toTruncated) := by
  have w : a ≫ f = b ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  have := hQ X
  have := hQ T
  obtain ⟨N, η₀, hη₀⟩ := hE (HomotopyCategory.mk y)
  obtain ⟨x, rfl⟩ : ∃ x : (QCoh V : SSet.{u + 1}) _⦋0⦌,
      HomotopyCategory.mk (V := (truncation 2).obj (QCoh V : SSet.{u + 1})) x = N :=
    HomotopyCategory.mk_surjective N
  obtain ⟨η, hη⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := (QCoh X : SSet.{u + 1}))
    (x := y) (y := (underlyingPullback f).app _ x) η₀
  have hw : (underlyingPullback a).app _ ((underlyingPullback f).app _ x) =
      (underlyingPullback b).app _ ((underlyingPullback g).app _ x) := by
    rw [← NatTrans.comp_app_apply, ← underlyingPullback_comp, w, underlyingPullback_comp]
    rfl
  let η' : Edge ((underlyingPullback a).app _ y)
      ((underlyingPullback b).app _ ((underlyingPullback g).app _ x)) :=
    Edge.mk ((η.map (underlyingPullback a)).edge) (η.map (underlyingPullback a)).src_eq
      ((η.map (underlyingPullback a)).tgt_eq.trans hw)
  subst hη
  refine ⟨x, η, η', rfl, hη₀, ?_⟩
  have hk : (sheafPullback b).IsUniversalArrowTo _ := H.isKeptUniversal_of_isPullback hf h w hη₀
  exact (congrArg (fun m => Functor.IsUniversalArrowTo (sheafPullback b)
    (N := HomotopyCategory.mk ((underlyingPullback g).app _ x)) m)
    ((homMk_eq_of_edge_eq (η.map (underlyingPullback a)) η' (edge_eq_edge_mk _ hw)).trans
      (Category.id_comp _))).mpr hk

end DerivedGeometry.Prestack

end
