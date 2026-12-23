/-
Gluings of 1-morphisms of the componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.SeamOfGluing
import Canon.Lemmas.Bordism.SignatureDisjointUnion
import Canon.Lemmas.BordismPresentation.Signature.Componentwise
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Collared
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CreaseSeams
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.HomClosedUp
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Gluings of 1-morphisms

Two 1-morphisms `f : A → B` and `g : B → C` are glued: for every gluing of their surfaces there
is a 1-morphism over it whose bounding 3-manifold is made of those of `f` and `g` glued along the
bounding surface of `B`, with the crease smoothed by the angle map.

## Main results

* `BordismB.CSig.exists_hom_isCollaredGluing`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismPresentation.Signature

noncomputable section

namespace BordismB

open ClosedOrientedManifold (empty)

/-- A bounding manifold of a closed surface is a bordism with corners to it from the empty
surface. -/
theorem Bounding.exists_twoBordism {K : BordismB (empty 1) (empty 1)}
    (W : Bounding (𝓡∂ (1 + 1)) K.carrier K.orientation) :
    ∃ (V : TwoBordism (emptyBordism (empty 1) (empty 1)) K) (e : W.carrier ≃ₜ V.carrier),
      (∀ p, V.targetCollar p = e (W.collar p)) ∧
      (∀ w, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
        e w) ∧ W.orientation.Preserves V.orientation e := by
  have : IsEmpty (emptyBordism (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
  have := isEmpty_cylinder_carrier (empty 1)
  refine ⟨{
    carrier := W.carrier
    orientation := W.orientation
    sourceCollar := fun p => isEmptyElim p.2
    targetCollar := W.collar
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
    injective_sourceCollar := fun p => isEmptyElim p.2
    preserves_sourceCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_collar
    injective_targetCollar := W.injective_collar
    reverses_targetCollar := W.reverses_collar
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      rw [W.boundary_eq]
      ext q
      refine ⟨fun h => Or.inl (Or.inr h), ?_⟩
      rintro ((⟨p, -, -⟩ | h) | ⟨p, -, -⟩ | ⟨p, -, -⟩)
      exacts [isEmptyElim p.2, h, isEmptyElim p.2, isEmptyElim p.2] }, Homeomorph.refl _,
    fun _ => rfl, (Diffeomorph.refl _ W.carrier ∞).isLocalDiffeomorph,
    fun w => W.orientation.preservesAt_id w⟩

namespace CSig

variable {A B C : Obj}

/-- A point of the half plane keeps its distance from the corner when the corner is opened. -/
theorem abs_cornerUnfold_fst_le {s t δ : ℝ} (hs : |s| < δ) (ht : |t| < δ) :
    |(cornerUnfold (s, t)).1| < δ + δ := by
  have h := sq_cornerUnfold (s, t)
  have h1 : (cornerUnfold (s, t)).1 ^ 2 ≤ (|s| + |t|) ^ 2 := by
    nlinarith [sq_nonneg (cornerUnfold (s, t)).2, abs_nonneg s, abs_nonneg t, sq_abs s, sq_abs t]
  calc |(cornerUnfold (s, t)).1| ≤ |s| + |t| := abs_le_of_sq_le_sq h1 (by positivity)
    _ < δ + δ := add_lt_add hs ht

/-- **Two 1-morphisms have a collared gluing over every gluing of their surfaces.** -/
theorem exists_hom_isCollaredGluing (f : Hom A B) (g : Hom B C)
    {S : BordismB A.manifold C.manifold} {a₁ : f.bordism.carrier → S.carrier}
    {a₂ : g.bordism.carrier → S.carrier} (hS : IsGluing f.bordism g.bordism S a₁ a₂) :
    ∃ (K : BordismB (empty 1) (empty 1)) (iIn : A.bounding.carrier → K.carrier)
      (iS : S.carrier → K.carrier) (iOut : C.bounding.reverse.carrier → K.carrier)
      (hK : IsClosedUpSurface A.bounding S C.bounding K iIn iS iOut)
      (V : TwoBordism (emptyBordism (empty 1) (empty 1)) K)
      (hV : IsComponentwise fun p => V.targetCollar (Manifold.halfLineMk 0, p))
      (k₁ : f.bounding.carrier → V.carrier) (k₂ : g.bounding.carrier → V.carrier),
      Hom.IsCollaredGluing f g ⟨S, K, iIn, iS, iOut, hK, V, hV⟩ a₁ a₂ k₁ k₂ := by
  obtain ⟨K, iIn, iS, iOut, U, V', uA, vB, u, v, hK, hA, hB, hP, hIn, hS₁, hS₂, hOut, δ, hδ,
    hcol⟩ := exists_closedUp_composite f g hS
  have : IsEmpty (emptyBordism (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
  have hem := isEmpty_cylinder_carrier (empty 1)
  have hbdF : (𝓡∂ (1 + 1)).boundary B.bounding.carrier =
      B.bounding.outCollar '' {p | p.1.1 0 = 0} := by
    rw [B.bounding.boundary_eq, image_eq_empty.2 (eq_empty_of_forall_notMem fun p => by
      exact isEmptyElim p.2), empty_union]
  have : LocallyPathConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) :=
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).locallyPathConnectedSpace
  have : LocallyConnectedSpace f.bounding.carrier :=
    ChartedSpace.locallyConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) _
  have : LocallyConnectedSpace g.bounding.carrier :=
    ChartedSpace.locallyConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) _
  have : LocallyConnectedSpace B.bounding.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (1 + 1)) _
  have : LocallyConnectedSpace K.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (1 + 1)) _
  obtain ⟨W, i₁, i₂, jA, jB, hW, hcw, hiU, hiV, hgermA, hgermB, ε, hε, hcrease⟩ :=
    exists_componentwise_gluing_of_seams (F := B.bounding.carrier)
      (cF := B.bounding.outCollar) (cU := U.outCollar) (cV := V'.inCollar)
      (oF := -B.bounding.orientation) (oF' := B.bounding.orientation)
      (uA := uA) (ιA := f.inclOut) (ιB := g.inclIn) (vB := vB) (u := u) (v := v)
      hA.isSeamGluing hB.isSeamGluing (Manifold.Orientation.neg_neg _).symm hP.isSeamGluing
      U.isLocalDiffeomorph_outCollar U.injective_outCollar V'.isLocalDiffeomorph_inCollar
      V'.injective_inCollar B.bounding.isLocalDiffeomorph_outCollar
      B.bounding.injective_outCollar hbdF B.componentwise
      f.bounding.isLocalDiffeomorph_targetCollar f.bounding.injective_targetCollar
      f.bounding.reverses_targetCollar (boundary_eq_targetCollar f.bounding) f.componentwise
      g.bounding.isLocalDiffeomorph_targetCollar g.bounding.injective_targetCollar
      g.bounding.reverses_targetCollar (boundary_eq_targetCollar g.bounding) g.componentwise
  obtain ⟨V, e, he, hed, heo⟩ := W.exists_twoBordism
  obtain ⟨⟨hi₁c, hi₂c⟩, ⟨hi₁, hi₂⟩, ⟨hcov, hglue⟩, hl₁, hl₂, hbic, hcol₁, hcol₂⟩ := hW
  let i : K.carrier → W.carrier := fun p => W.collar (Manifold.halfLineMk 0, p)
  have hii : Injective i := fun p q h => (Prod.mk.inj (W.injective_collar h)).2
  have hV : IsComponentwise fun p => V.targetCollar (Manifold.halfLineMk 0, p) := by
    rw [show (fun p => V.targetCollar (Manifold.halfLineMk 0, p)) = fun p => e (i p) from
      funext fun p => he _]
    exact hcw.comp_homeomorph (Homeomorph.refl _) e
  refine ⟨K, iIn, iS, iOut, hK, V, hV, e ∘ i₁, e ∘ i₂, ⟨hS, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- the bounding manifolds are glued along the bounding surface of `B`
    refine ⟨⟨e.continuous.comp hi₁c, e.continuous.comp hi₂c⟩,
      ⟨e.injective.comp hi₁, e.injective.comp hi₂⟩, ⟨?_, fun a b => ?_⟩, fun a ha => ?_,
      fun b hb => ?_, fun y hy => ?_, hcol₁, hcol₂⟩
    · rw [range_comp, range_comp, ← image_union, hcov, image_univ, e.range_coe]
    · rw [comp_apply, comp_apply, e.injective.eq_iff]
      exact hglue a b
    · exact ⟨(hl₁ a ha).1.comp _ _ (hed _), (heo _).comp (hl₁ a ha).2
        ((hed _).mdifferentiableAt (by simp)) ((hl₁ a ha).1.mdifferentiableAt (by simp))⟩
    · exact ⟨(hl₂ b hb).1.comp _ _ (hed _), (heo _).comp (hl₂ b hb).2
        ((hed _).mdifferentiableAt (by simp)) ((hl₂ b hb).1.mdifferentiableAt (by simp))⟩
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((hbic y hy).comp _ _ (hed _)) (Eventually.of_forall fun q => ?_)
      simp only [seamBicollar, comp_apply]
      split_ifs <;> rfl
  · intro p
    obtain ⟨w, h1, h2⟩ := hIn p
    show V.targetCollar _ = e (i₁ (f.boundaryIncl (f.inclIn p)))
    refine (he _).trans ?_
    rw [h1]
    simp only [h2]
    exact congrArg e (hiU w)
  · intro p
    obtain ⟨w, h1, h2⟩ := hS₁ p
    show V.targetCollar _ = e (i₁ (f.boundaryIncl (f.inclBordism p)))
    refine (he _).trans ?_
    rw [h1]
    simp only [h2]
    exact congrArg e (hiU w)
  · intro p
    obtain ⟨w, h1, h2⟩ := hS₂ p
    show V.targetCollar _ = e (i₂ (g.boundaryIncl (g.inclBordism p)))
    refine (he _).trans ?_
    rw [h1]
    simp only [h2]
    exact congrArg e (hiV w)
  · intro p
    obtain ⟨w, h1, h2⟩ := hOut p
    show V.targetCollar _ = e (i₂ (g.boundaryIncl (g.inclOut p)))
    refine (he _).trans ?_
    rw [h1]
    simp only [h2]
    exact congrArg e (hiV w)
  · -- off the piece the collar is that of `f`
    intro p hp
    have hz : Continuous fun z : EuclideanHalfSpace 1 × f.closed.carrier =>
        ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1), z.2) :=
      continuous_const.prodMk continuous_snd
    filter_upwards [hgermA p hp, (hz.tendsto (Manifold.halfLineMk 0, p)).eventually
      (hgermA p hp)] with z hz₁ hz₂ q hq
    have hq' : q = jA z.2 := hii (e.injective ((he _).symm.trans
      (hq.trans (congrArg e hz₂.symm))))
    show V.targetCollar (z.1, q) = e (i₁ (f.bounding.targetCollar z))
    rw [he, hq', hz₁]
  · -- off the piece the collar is that of `g`
    intro p hp
    have hz : Continuous fun z : EuclideanHalfSpace 1 × g.closed.carrier =>
        ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1), z.2) :=
      continuous_const.prodMk continuous_snd
    filter_upwards [hgermB p hp, (hz.tendsto (Manifold.halfLineMk 0, p)).eventually
      (hgermB p hp)] with z hz₁ hz₂ q hq
    have hq' : q = jB z.2 := hii (e.injective ((he _).symm.trans
      (hq.trans (congrArg e hz₂.symm))))
    show V.targetCollar (z.1, q) = e (i₂ (g.bounding.targetCollar z))
    rw [he, hq', hz₁]
  · -- at the crease
    refine ⟨min ε (δ / 2), lt_min hε (half_pos hδ), fun t s y ht hs => ?_⟩
    have hcoord : ∀ {r : ℝ}, |r| < δ → ((Manifold.halfLineMk r : EuclideanHalfSpace 1).1 0) < δ :=
      fun {r} hr => by
        show Manifold.halfLineCoord (Manifold.halfLineMk r) < δ
        rw [Manifold.halfLineCoord_mk]
        exact max_lt (abs_lt.1 hr).2 hδ
    have hs' : |s| < δ := hs.trans_le ((min_le_right _ _).trans (by linarith))
    have hχ : iS (BordismB.bicollar f.bordism g.bordism a₁ a₂ (s, y)) =
        seamBicollar U.outCollar V'.inCollar u v (s, y) := by
      rcases le_or_gt s 0 with h | h
      · simp only [BordismB.bicollar, seamBicollar, if_pos h]
        exact (hcol (_, y) (hcoord (by rwa [abs_neg]))).2.1.symm
      · simp only [BordismB.bicollar, seamBicollar, if_neg h.not_ge]
        exact (hcol (_, y) (hcoord hs')).2.2.2.symm
    have hbound : ∀ r : ℝ, |r| = |s| →
        |(cornerUnfold (r, Manifold.halfLineCoord t)).1| < δ := fun r hr => by
      have h := abs_cornerUnfold_fst_le (δ := δ / 2)
        (hr ▸ hs.trans_le (min_le_right _ _))
        (by
          rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg t)]
          exact ht.trans_le (min_le_right _ _))
      linarith
    obtain ⟨hc₁, hc₂⟩ := hcrease t (ht.trans_le (min_le_left _ _)) s y
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show V.targetCollar (t, iS _) = e (i₁ _)
      rw [he, hχ, hc₁ h]
      set a := (cornerUnfold (-s, Manifold.halfLineCoord t)).1 with ha
      have hb := hbound (-s) (abs_neg s)
      congr 4
      rcases le_or_gt (-a) 0 with h' | h'
      · simp only [BordismB.bicollar, seamBicollar, if_pos h']
        exact (hcol (_, y) (hcoord (by rwa [neg_neg]))).1
      · simp only [BordismB.bicollar, seamBicollar, if_neg h'.not_ge]
        rfl
    · show V.targetCollar (t, iS _) = e (i₂ _)
      rw [he, hχ, hc₂ h]
      set a := (cornerUnfold (s, Manifold.halfLineCoord t)).1 with ha
      have hb := hbound s rfl
      congr 4
      rcases le_or_gt a 0 with h' | h'
      · simp only [BordismB.bicollar, seamBicollar, if_pos h']
      · simp only [BordismB.bicollar, seamBicollar, if_neg h'.not_ge]
        exact (hcol (_, y) (hcoord hb)).2.2.1

end CSig

end BordismB

end
