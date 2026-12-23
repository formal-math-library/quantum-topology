import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceNerve
import Canon.Lemmas.DerivedGeometry.Sieves.Basic
import Canon.Lemmas.DerivedGeometry.Sieves.ConerveCopowers
import Canon.Lemmas.DerivedGeometry.Sieves.SliceIdentity
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Čech conerves are detected by sieves

Let `W` be a left fibration over a quasicategory and `l` a lift to it of an augmented Čech conerve
of an edge `f`.  Then there are a point `w` over the source of `f` and an arrow `v` out of it
whose image is joined to `f` both ways among the arrows, such that a left fibration over `W` is local along the
levels of `l` exactly when restriction to the sieve of `v` is a trivial fibration.

## Main results

* `InfinityCat.IsAugmentedCechConerve.exists_sieve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry (augmentedCopowers augmentationLevels copowerPointValue)
open InfinityCat.LeftLocalization (slice sliceEnd sieve Restricts subι identityArrow
  sliceEnd_identityArrow)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

omit [Quasicategory C] in
/-- The edge of the degenerate arrow is degenerate. -/
theorem sliceEdge_identityArrow {X : SSet.{u}} (x : X _⦋0⦌) :
    (LeftLocalization.sliceEdge (identityArrow x)).edge = X.σ 0 x := by
  have e := LeftLocalization.whiskerLeft_sliceLift_sliceEval (Z := (Δ[0] : SSet.{u}))
    (s := x) (SSet.const x) (SSet.comp_const _ _)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌))
    ((LeftLocalization.arrow, (Δ[0] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[0]))) :
      ((Δ[1] : SSet.{u}) ⊗ Δ[0] : SSet.{u}) _⦋1⦌)
  refine Eq.trans ?_ (h'.trans
    (congrArg (fun φ => X.map φ x) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))))
  refine congrArg ((LeftLocalization.sliceEval x).app _) (Prod.ext rfl ?_)
  exact (NatTrans.naturality_apply _ (SimplexCategory.σ 0).op _).symm

/-- The arrows out of a point of the slice under it. -/
def altSlice.toArrows (a : C _⦋0⦌) :
    altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) ⟶ slice a :=
  LeftLocalization.sliceLift (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ altSlice.cylinder a) (by
    refine Eq.trans ?_ altSlice.ι₀_cylinder
    rw [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext m z <;> rfl)

omit [Quasicategory C] in
/-- The arrows of the slice end where it forgets to. -/
theorem altSlice.toArrows_sliceEnd (a : C _⦋0⦌) :
    altSlice.toArrows a ≫ sliceEnd a = altSlice.forget _ := by
  rw [← LeftLocalization.endIncl_one_sliceEval, ← altSlice.ι₁_cylinder, ← Category.assoc]
  have h : altSlice.toArrows a ≫ InfinityCat.endIncl 1 (slice a) =
      InfinityCat.endIncl 1 _ ≫ (Δ[1] ◁ altSlice.toArrows a) := by
    ext m z <;> rfl
  rw [h, Category.assoc, altSlice.toArrows, LeftLocalization.whiskerLeft_sliceLift_sliceEval,
    ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext m z <;> rfl

omit [Quasicategory C] in
/-- The arrow of the vertex of an edge is the edge. -/
theorem altSlice.sliceEdge_toArrows_edgeVertex {a b : C _⦋0⦌} (f : SSet.Edge a b) :
    (LeftLocalization.sliceEdge ((altSlice.toArrows a).app _ (altSlice.edgeVertex a f))).edge =
      f.edge := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (LeftLocalization.whiskerLeft_sliceLift_sliceEval _ _ :
      (Δ[1] ◁ altSlice.toArrows a) ≫ LeftLocalization.sliceEval a = _) (op ⦋1⦌))
    ((LeftLocalization.arrow,
      (altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)).σ 0 (altSlice.edgeVertex a f)) :
        ((Δ[1] : SSet.{u}) ⊗ altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) : SSet.{u}) _⦋1⦌)
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg ((LeftLocalization.sliceEval a).app _) (Prod.ext rfl ?_)
    exact (NatTrans.naturality_apply _ (SimplexCategory.σ 0).op _).symm
  · have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app (altSlice.edgeVertex_cylinder a f) (op ⦋1⦌))
      (((Δ[0] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[0])), LeftLocalization.arrow) :
        ((Δ[0] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
    refine Eq.trans ?_ (e.trans (SSet.yonedaEquiv.apply_symm_apply f.edge))
    have hz := (NatTrans.naturality_apply (SSet.yonedaEquiv.symm (altSlice.edgeVertex a f))
      (SimplexCategory.σ (0 : Fin 1)).op (SSet.yonedaEquiv (𝟙 Δ[0]))).trans (congrArg _
        ((SSet.yonedaEquiv_comp _ _).symm.trans
          (by rw [Category.id_comp, Equiv.apply_symm_apply])))
    exact congrArg
      (fun z => (altSlice.cylinder a).app (op ⦋1⦌) (z, LeftLocalization.arrow)) hz.symm

omit [Quasicategory C] in
/-- The arrow of the identity is degenerate. -/
theorem altSlice.toArrows_identityVertex (a : C _⦋0⦌) :
    (altSlice.toArrows a).app _ (altSlice.identityVertex a) = identityArrow a := by
  refine LeftLocalization.eq_of_sliceEdge_eq ?_
  have h : altSlice.identityVertex a = altSlice.edgeVertex a (SSet.Edge.id a) := by
    refine altSlice.obj_ext ?_ rfl
    ext m z
    exact Eq.trans (congrArg (fun φ => C.map φ a) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
      (Functor.map_comp_apply C _ _ a)
  rw [h, altSlice.sliceEdge_toArrows_edgeVertex, sliceEdge_identityArrow]
  rfl

/-- Maps over `C` from the slice to the arrows that keep the identity send the vertex of an edge
to an arrow joined to that edge both ways. -/
theorem nonempty_edges_of_map {a a' b : C _⦋0⦌} (f : SSet.Edge a b) (ha : a' = a)
    (θ : altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) ⟶ slice a')
    (hθ : θ ≫ sliceEnd a' = altSlice.forget _)
    (hθ₀ : θ.app _ (altSlice.identityVertex a) = identityArrow a')
    {v : (slice a') _⦋0⦌} (hv : (LeftLocalization.sliceEdge v).edge = f.edge) :
    Nonempty (SSet.Edge v (θ.app _ (altSlice.edgeVertex a f))) ∧
      Nonempty (SSet.Edge (θ.app _ (altSlice.edgeVertex a f)) v) := by
  subst ha
  obtain rfl : v = (altSlice.toArrows a').app _ (altSlice.edgeVertex a' f) :=
    LeftLocalization.eq_of_sliceEdge_eq (hv.trans (altSlice.sliceEdge_toArrows_edgeVertex f).symm)
  have hT := LeftLocalization.leftFibrations_sliceEnd a'
  have h := SSet.leftFibrations.areNaturallyEquivalent_of_isStronglyInitial hT
    (HomInitial.isStronglyInitial_identity a') (altSlice.toArrows a') θ
    ((altSlice.toArrows_sliceEnd a').trans hθ.symm)
    ((altSlice.toArrows_identityVertex a').trans hθ₀.symm)
  obtain ⟨e, g, -, -⟩ := h.exists_edge (altSlice.edgeVertex a' f)
  exact ⟨⟨e⟩, ⟨g⟩⟩

omit [Quasicategory C] in
/-- The degenerate arrow maps to the degenerate arrow. -/
theorem sliceMap_identityArrow {X : SSet.{u}} (p : X ⟶ C) (x : X _⦋0⦌) :
    (LeftLocalization.sliceMap p x).app _ (identityArrow x) = identityArrow (p.app _ x) := by
  refine LeftLocalization.eq_of_sliceEdge_eq ?_
  rw [← LeftLocalization.map_sliceEdge_edge, SSet.Edge.map_edge, sliceEdge_identityArrow,
    sliceEdge_identityArrow]
  exact NatTrans.naturality_apply p (SimplexCategory.σ 0).op x

variable {a b : C _⦋0⦌} {f : SSet.Edge a b}
  {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C} {W : Over C}

/-- **Čech conerves are detected by sieves.** -/
theorem IsAugmentedCechConerve.exists_sieve (hW : leftFibrations W.hom)
    (hX : IsAugmentedCechConerve f X) (l : Over.mk X ⟶ W) :
    ∃ (w : W.left _⦋0⦌) (v : (slice w) _⦋0⦌), W.hom.app _ w = a ∧
      (∀ v' : (slice (W.hom.app _ w)) _⦋0⦌, (LeftLocalization.sliceEdge v').edge = f.edge →
        Nonempty (SSet.Edge v' ((LeftLocalization.sliceMap W.hom w).app _ v)) ∧
          Nonempty (SSet.Edge ((LeftLocalization.sliceMap W.hom w).app _ v) v')) ∧
      ∀ M : Over W.left, leftFibrations M.hom →
        (Restricts (subι (sliceEnd w) (sieve fun _ : Unit => v)) M ↔
          IsLocalAlong (Over.homMk (nerveMap augmentationLevels) rfl :
            Over.mk (nerveMap augmentationLevels ≫ l.left) ⟶ Over.mk l.left) M) := by
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  obtain ⟨G, hG, hG₀, ⟨⟨eG⟩, ⟨eG'⟩⟩, hGX⟩ := hX.exists_copowers
  let π : altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) ⟶ C := altSlice.forget _
  have hπ : leftFibrations π := altSlice.leftFibrations_forget _
  have := hπ.innerFibration
  have : Quasicategory (altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) :=
    quasicategory_of_innerFibration π
  let Y := augmentedCopowers G ≫ π
  -- transport the lift to the diagram of copowers
  obtain ⟨H, h₀, h₁, hH⟩ := hGX.symm
  have sq : CommSq l.left ι₀ W.hom H := ⟨(Over.w l).trans h₀.symm⟩
  have := leftAnodyne_ι₀ (nerve (AsSmall.{u} AugmentedSimplexCategory)) W.hom hW
  let L := sq.lift
  have hL : AreNaturallyEquivalent l.left (ι₁ ≫ L) := ⟨L, sq.fac_left, rfl, fun k =>
    (isInvertibleEdge_iff_edge _).2 (hW.isInvertibleEdge_of_map (by
      have h := (isInvertibleEdge_iff_edge _).1 (hH k)
      rwa [show W.hom.app _ (SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ L))).edge =
        (SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))).edge from
          (SSet.yonedaEquiv_comp _ _).symm.trans (by rw [Category.assoc, sq.fac_right]; rfl)]))⟩
  have hLY : (ι₁ ≫ L) ≫ W.hom = Y := by rw [Category.assoc, sq.fac_right, h₁]
  let star : (nerve (AsSmall.{u} AugmentedSimplexCategory) : SSet.{u}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj WithInitial.star)
  let w : W.left _⦋0⦌ := (ι₁ ≫ L).app _ star
  have hw : W.hom.app _ w = a := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hLY (op ⦋0⦌)) star).trans ?_
    have hz : (augmentedCopowers G).app _ star = altSlice.identityVertex a :=
      (congrArg (G.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans hG₀
    exact (congrArg (π.app (op ⦋0⦌)) hz).trans (SSet.yonedaEquiv_const a)
  -- the slice under it
  have hT : leftFibrations (sliceEnd w) := LeftLocalization.leftFibrations_sliceEnd w
  have hTW : leftFibrations (sliceEnd w ≫ W.hom) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hT hW
  have := LeftLocalization.quasicategory_slice w
  obtain ⟨θ, hθ, hθ₀⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hTW π
    (HomInitial.isStronglyInitial_identity a) (identityArrow w) (by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, sliceEnd_identityArrow, hw]
      exact (SSet.yonedaEquiv_const a).symm)
  have hθe : IsEquivalence θ := SSet.leftFibrations.isEquivalence_of_isStronglyInitial hπ hTW θ hθ
    (HomInitial.isStronglyInitial_identity a)
    (hθ₀.symm ▸ LeftLocalization.isStronglyInitial_identityArrow w)
  let F : nerve FintypeCat.Skeleton.{u} ⟶ slice w := G ≫ θ
  have hF : ∀ n, IsColimitCocone (nerveCocone (pointsCofan n) ≫ F)
      (F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk n))) := fun n => by
    have hx := (hG n).1
    have h := (hθe.isColimitCocone_comp_iff hx).2 (hG n)
    rw [Category.assoc] at h
    exact h
  have hFW : (augmentedCopowers F ≫ sliceEnd w) ≫ W.hom = Y := by
    change ((nerveMap _ ≫ G ≫ θ) ≫ sliceEnd w) ≫ W.hom = (nerveMap _ ≫ G) ≫ π
    simp only [Category.assoc] at hθ ⊢
    rw [hθ]
  have hstar : IsStronglyInitial star := fun n σ hσ =>
    nerve_boundary_extension_of_isInitial (X := AsSmall.up.obj WithInitial.star)
      (Limits.IsInitial.ofUniqueHom (fun _ => AsSmall.up.map (WithInitial.starInitial.to _))
        fun _ _ => ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)) n σ hσ
  have hF₀ : (augmentedCopowers F).app _ star = identityArrow w := by
    refine Eq.trans ?_ hθ₀
    refine congrArg (θ.app (op ⦋0⦌)) (Eq.trans ?_ hG₀)
    exact congrArg (G.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hlift : AreNaturallyEquivalent l.left (augmentedCopowers F ≫ sliceEnd w) :=
    hL.trans (SSet.leftFibrations.areNaturallyEquivalent_of_isStronglyInitial hW hstar _ _ (hLY.trans hFW.symm)
      ((congrArg ((sliceEnd w).app _) hF₀).trans (sliceEnd_identityArrow w)).symm)
  refine ⟨w, copowerPointValue F, hw, ?_, fun M hM => ?_⟩
  · -- the arrow is the edge
    have := LeftLocalization.quasicategory_slice (W.hom.app (op ⦋0⦌) w)
    intro v' hv'
    let θ' := θ ≫ LeftLocalization.sliceMap W.hom w
    obtain ⟨⟨e⟩, ⟨e'⟩⟩ := nonempty_edges_of_map f hw θ'
      (by rw [Category.assoc, LeftLocalization.sliceMap_sliceEnd]; exact hθ)
      ((congrArg ((LeftLocalization.sliceMap W.hom w).app _) hθ₀).trans
        (sliceMap_identityArrow W.hom w)) hv'
    exact ⟨LeftLocalization.nonempty_edge_trans e (eG'.map θ'),
      LeftLocalization.nonempty_edge_trans (eG.map θ') e'⟩
  · obtain ⟨K, hK₀, hK₁, hK⟩ := hlift
    have hinv := isLocalAlong_iff_of_isInvertibleTransformation hM
      (nerveMap augmentationLevels) K hK
    rw [hK₀, hK₁] at hinv
    rw [hinv, DerivedGeometry.isLocalAlong_levels_iff_receiving hM (sliceEnd w) F hF]
    have he : (sieve fun _ : Unit => copowerPointValue F) =
        InfinityCat.fullSubcomplex (slice w) {z | Nonempty (SSet.Edge (copowerPointValue F) z)} :=
      congrArg _ (Set.ext fun _ => exists_const Unit)
    rw [← he]
    exact restricts_iff_isLocalAlong hM _

end InfinityCat
