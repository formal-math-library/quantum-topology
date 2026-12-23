/-
A horizontal gluing of representatives from a glued bounding 4-manifold.
-/
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.FreeSides
import Canon.Lemmas.BordismPresentation.Signature.Laws.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Componentwise
import Canon.Lemmas.Manifold.ModelTopology

/-!
# The representative of a horizontal gluing

Let the closed 3-manifold of a horizontal composite be joined from those of `x` and `y`, and let
a bounding 4-manifold of it be glued from those of `x` and `y` along the middle cylinder, the two
boundaries going to the free parts.  Each component of the cylinder over a bounding surface
meets the rim in one non-empty connected set, as each component of the surface has a connected
non-empty boundary.  So the glued boundary is componentwise, and the data form a collared
horizontal gluing of representatives.

## Main results

* `BordismB.CSig.isComponentwise_rim`: the rim of a cylinder over a bounding surface.
* `BordismB.CSig.IsJoinedClosedUp.exists_isCollaredHGluing`: the representative.
-/

open scoped Manifold ContDiff
open Set Function Manifold Topology

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)
open BordismPresentation.Signature (IsCollaredHGluing isComponentwise_of_gluing)

variable {A B C : Obj}

/-- **The rim of a cylinder over a bounding surface is componentwise in the cylinder**: each
component of the cylinder meets it in one component of the rim. -/
theorem isComponentwise_rim (B : Obj) :
    IsComponentwise (Subtype.val : {q // InRim B q} → Icc (0 : ℝ) 1 × B.bounding.carrier) := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  let bot : B.bounding.carrier → {q // InRim B q} := fun p => ⟨(0, p), Or.inl rfl⟩
  let top : B.bounding.carrier → {q // InRim B q} := fun p => ⟨(1, p), Or.inr (Or.inl rfl)⟩
  let wall : Icc (0 : ℝ) 1 → B.manifold.carrier → {q // InRim B q} := fun u z =>
    ⟨(u, B.bounding.outEnd z), Or.inr (Or.inr ⟨z, rfl⟩)⟩
  have hbot : Continuous bot := (continuous_const.prodMk continuous_id).subtype_mk _
  have htop : Continuous top := (continuous_const.prodMk continuous_id).subtype_mk _
  have hwall : ∀ u v z, wall u z ∈ connectedComponent (wall v z) := fun u v z => by
    have hc : Continuous fun w : Icc (0 : ℝ) 1 => wall w z :=
      (continuous_id.prodMk continuous_const).subtype_mk _
    exact mem_connectedComponent_map hc (PreconnectedSpace.connectedComponent_eq_univ v ▸
      mem_univ u)
  have hdown : ∀ r : {q // InRim B q}, r ∈ connectedComponent (bot r.1.2) := by
    rintro ⟨⟨u, p⟩, hr | hr | ⟨z, hz⟩⟩
    · obtain rfl : u = 0 := hr
      exact mem_connectedComponent
    · obtain rfl : u = 1 := hr
      obtain ⟨z, hz⟩ := B.componentwise.1 p
      exact mem_connectedComponent_trans
        (connectedComponent_eq (mem_connectedComponent_map htop hz) ▸ mem_connectedComponent)
        (mem_connectedComponent_trans (hwall 1 0 z) (mem_connectedComponent_map hbot hz))
    · obtain rfl : B.bounding.outEnd z = p := hz
      exact hwall u 0 z
  refine ⟨fun ⟨u, p⟩ => ⟨bot p, ?_⟩, fun r r' h => ?_⟩
  · exact mem_connectedComponent_map (f := fun w : Icc (0 : ℝ) 1 => (w, p))
      (continuous_id.prodMk continuous_const)
      (PreconnectedSpace.connectedComponent_eq_univ u ▸ mem_univ 0)
  · have h2 : r'.1.2 ∈ connectedComponent r.1.2 := mem_connectedComponent_map continuous_snd h
    exact mem_connectedComponent_trans
      (mem_connectedComponent_trans (hdown r') (mem_connectedComponent_map hbot h2))
      (connectedComponent_eq (hdown r) ▸ mem_connectedComponent)

variable {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier} {l₂ : g'.bounding.carrier → h'.bounding.carrier}
  {x : TwoHom f f'} {y : TwoHom g g'} {Z : TwoBordism h.bordism h'.bordism}
  {V : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
  {iS : h.bounding.carrier → V.carrier}
  {iIn : (TwoBordism.cylinder A.bounding).carrier → V.carrier} {iX : Z.carrier → V.carrier}
  {iOut : (TwoBordism.cylinder C.bounding.reverse).carrier → V.carrier}
  {iT : h'.bounding.carrier → V.carrier}
  {j : x.bordism.carrier → Z.carrier} {j' : y.bordism.carrier → Z.carrier}
  {β : x.closed.carrier → V.carrier} {γ : y.closed.carrier → V.carrier}

/-- **A bounding 4-manifold of a joined closed-up 3-manifold, glued along the middle cylinder,
gives a collared horizontal gluing of representatives.** -/
theorem IsJoinedClosedUp.exists_isCollaredHGluing (hh : f.IsCollaredGluing g h a₁ a₂ k₁ k₂)
    (hh' : f'.IsCollaredGluing g' h' b₁ b₂ l₁ l₂)
    (hZ : TwoBordism.IsHorizontalGluing x.bordism y.bordism Z a₁ a₂ b₁ b₂ j j')
    (hV : IsClosedUpBordism Z V iS iIn iX iOut iT)
    (hJ : IsJoinedClosedUp x y V iS iIn iX iOut iT k₁ k₂ l₁ l₂ j j' β γ)
    (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) V.carrier V.orientation)
    {i : x.bounding.carrier → W.carrier} {i' : y.bounding.carrier → W.carrier}
    (hW : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarOut y.collarIn x.bounding.orientation y.bounding.orientation W.orientation i i')
    (hl : ∀ d ∈ offOut x, W.collar (halfLineMk 0, β d) = i (x.boundaryIncl d))
    (hr : ∀ e ∈ offIn y, W.collar (halfLineMk 0, γ e) = i' (y.boundaryIncl e)) :
    ∃ (z : TwoHom h h') (j : x.bordism.carrier → z.bordism.carrier)
      (j' : y.bordism.carrier → z.bordism.carrier)
      (i : x.bounding.carrier → z.bounding.carrier)
      (i' : y.bounding.carrier → z.bounding.carrier),
      IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' := by
  have hox : ∀ d, (∀ q, x.inclOut q ≠ d) → d ∈ offOut x := fun d hd q hq => absurd hq (hd q)
  have hoy : ∀ e, (∀ q, y.inclIn q ≠ e) → e ∈ offIn y := fun e he q hq => absurd hq (he q)
  have hrim : ∀ q, InRim B q → x.inclOut q ∈ offOut x := fun q hq q' hq' =>
    x.isClosedUp.injective_out hq' ▸ hq
  have hbX : Continuous fun d => x.boundaryIncl d :=
    x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hbY : Continuous fun d => y.boundaryIncl d :=
    y.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hiX : Injective x.boundaryIncl := fun d d' he =>
    congrArg Prod.snd (x.bounding.injective_collar he)
  have hiY : Injective y.boundaryIncl := fun d d' he =>
    congrArg Prod.snd (y.bounding.injective_collar he)
  have hcO : Continuous fun q : Icc (0 : ℝ) 1 × B.bounding.carrier => x.inclOut q :=
    (x.continuous_incl_and_cover).1.2.2.2.1
  have hcI : Continuous fun q : Icc (0 : ℝ) 1 × B.bounding.carrier => y.inclIn q :=
    (y.continuous_incl_and_cover).1.2.1
  have hcP : Continuous fun v => W.collar (halfLineMk 0, v) :=
    W.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hiP : Injective fun v => W.collar (halfLineMk 0, v) := fun v v' he =>
    congrArg Prod.snd (W.injective_collar he)
  have hlc : LocallyPathConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) :=
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).locallyPathConnectedSpace
  have : LocallyConnectedSpace V.carrier := ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) _
  have hlcF : LocallyConnectedSpace (Icc (0 : ℝ) 1 × B.bounding.carrier) :=
    ChartedSpace.locallyConnectedSpace (ModelProd (EuclideanHalfSpace 1)
      (EuclideanHalfSpace (1 + 1))) (TwoBordism.cylinder B.bounding).carrier
  have : LocallyPathConnectedSpace (ModelProd (EuclideanHalfSpace 1)
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1)))) :=
    ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).locallyPathConnectedSpace
  have : LocallyConnectedSpace x.bounding.carrier := ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanHalfSpace 1)
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1)))) _
  have : LocallyConnectedSpace y.bounding.carrier := ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanHalfSpace 1)
      (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1)))) _
  have hcw : IsComponentwise fun v => W.collar (halfLineMk 0, v) := by
    refine isComponentwise_of_gluing (F := Icc (0 : ℝ) 1 × B.bounding.carrier)
      x.componentwise hbX y.componentwise hbY
      (hcO.isClosedEmbedding x.isClosedUp.injective_out)
      (hcI.isClosedEmbedding y.isClosedUp.injective_in)
      (isComponentwise_rim B) continuous_subtype_val
      (hW.1.1.isClosedEmbedding hW.2.1.1) (hW.1.2.isClosedEmbedding hW.2.1.2) hW.2.2.1.1
      (fun a b => hW.2.2.1.2 a b) (hcP.isClosedEmbedding hiP) (fun v => ?_) (fun d => ?_)
      (fun e => ?_) fun q => ⟨fun ⟨v, hv⟩ => ?_, fun ⟨r, hr'⟩ => ?_⟩
    · rcases hJ.cover v with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩
      · exact Or.inl ⟨d, (hl d hd).symm⟩
      · exact Or.inr ⟨e, (hr e he).symm⟩
    · by_cases hd : ∃ q, x.inclOut q = d
      · exact Or.inl hd
      · exact Or.inr ⟨β d, hl d (hox d (not_exists.1 hd))⟩
    · by_cases he : ∃ q, y.inclIn q = e
      · exact Or.inl he
      · exact Or.inr ⟨γ e, hr e (hoy e (not_exists.1 he))⟩
    · rcases hJ.cover v with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨⟨q, hd q (hiX (hW.2.1.1 ((hl d hd).symm.trans hv))).symm⟩, rfl⟩
      · obtain ⟨q', h₁, h₂⟩ := (hW.2.2.1.2 _ _).1 (hv.symm.trans (hr e he))
        obtain rfl : q = q' := x.isClosedUp.injective_out (hiX h₁)
        exact ⟨⟨q, he q (hiY h₂).symm⟩, rfl⟩
    · obtain ⟨q', hq'⟩ := r
      obtain rfl : q' = q := hr'
      exact ⟨_, hl _ (hrim _ hq')⟩
  refine ⟨⟨Z, V, iS, iIn, iX, iOut, iT, hV, W, hcw⟩, j, j', i, i', hh, hh', hZ, hW,
    fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_,
    fun p => ?_⟩
  · show W.collar (halfLineMk 0, iS (k₁ p)) = i (x.boundaryIncl _)
    rw [← hJ.left_source]
    exact hl _ fun q hq => x.isClosedUp.inRim_of_mem_out (Or.inl ⟨p, hq.symm⟩)
  · show W.collar (halfLineMk 0, iS (k₂ p)) = i' (y.boundaryIncl _)
    rw [← hJ.right_source]
    exact hr _ fun q hq => y.isClosedUp.inRim_of_mem_in (Or.inl ⟨p, hq.symm⟩)
  · show W.collar (halfLineMk 0, iT (l₁ p)) = i (x.boundaryIncl _)
    rw [← hJ.left_target]
    exact hl _ fun q hq => x.isClosedUp.inRim_of_mem_out (Or.inr (Or.inr (Or.inr ⟨p, hq.symm⟩)))
  · show W.collar (halfLineMk 0, iT (l₂ p)) = i' (y.boundaryIncl _)
    rw [← hJ.right_target]
    exact hr _ fun q hq => y.isClosedUp.inRim_of_mem_in (Or.inr (Or.inr (Or.inr ⟨p, hq.symm⟩)))
  · show W.collar (halfLineMk 0, iX (j p)) = i (x.boundaryIncl _)
    rw [← hJ.left_bordism]
    exact hl _ fun q hq => x.isClosedUp.inRim_of_mem_out (Or.inr (Or.inr (Or.inl ⟨p, hq.symm⟩)))
  · show W.collar (halfLineMk 0, iX (j' p)) = i' (y.boundaryIncl _)
    rw [← hJ.right_bordism]
    exact hr _ fun q hq => y.isClosedUp.inRim_of_mem_in (Or.inr (Or.inl ⟨p, hq.symm⟩))
  · show W.collar (halfLineMk 0, iIn p) = i (x.boundaryIncl _)
    rw [← hJ.left_in]
    exact hl _ fun q hq => x.isClosedUp.inRim_of_mem_out (Or.inr (Or.inl ⟨p, hq.symm⟩))
  · show W.collar (halfLineMk 0, iOut p) = i' (y.boundaryIncl _)
    rw [← hJ.right_out]
    exact hr _ fun q hq => y.isClosedUp.inRim_of_mem_in (Or.inr (Or.inr (Or.inl ⟨p, hq.symm⟩)))

end BordismB.CSig

end
