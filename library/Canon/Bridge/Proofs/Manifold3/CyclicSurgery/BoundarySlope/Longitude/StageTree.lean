/-
The tree of a compressible component of the surface of a stage.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandFrame
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandStage
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.ComponentSide
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Step

/-!
# The tree of a compressible component

When a component of the closed surface of a stage is not injective in the stage, the group of the
stage acts on a tree with free edges in which the group of the component keeps a connected part
with edges in one orbit and moves each vertex of it.

## Main results

* `CyclicSurgery.TubedPosition.SolidParam.exists_component_stageTree`
-/

open Set Function Metric Topology MulAction FundamentalGroup Canon
open TreeSpelling TreeAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.TubedPosition.SolidParam

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [SecondCountableTopology W] {P : TubedPosition W} (E : P.SolidParam) {A : Set Circle}
  (hA : IsArcs P.num A) (hW : Canon.manifoldInterior 3 W = univ)
  (hor : Canon.IsOrientableManifold 3 W)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  (hone : IsPathConnected P.pieceOne)

/-- The action through an isomorphism of groups keeps free edges. -/
theorem isFreeOnEdges_compHom {H H' : Type*} [Group H] [Group H'] {V : Type*} [MulAction H V]
    {Γ : SimpleGraph V} (hΓ : IsFreeOnEdges H Γ) (θ : H ≃* H') :
    letI := MulAction.compHom V θ.symm.toMonoidHom; IsFreeOnEdges H' Γ :=
  letI := MulAction.compHom V θ.symm.toMonoidHom
  ⟨hΓ.isTree, fun g _ _ h => hΓ.adj (θ.symm g) h, fun _ _ _ h hg =>
    (map_eq_one_iff _ θ.symm.injective).1 (hΓ.eq_one h hg)⟩

include hA hW hor hflat hone in
/-- The side of a component of the surface of a stage carries the group of the stage. -/
private theorem exists_component_group {U : Set W} (hU : U ⊆ E.stageSurface A)
    (hUp : IsPathConnected U) (hUc : IsClosed U) (hrest : IsClosed (E.stageSurface A \ U))
    (x : U) (i : C(U, E.stage A)) (hi : ∀ u, (i u : W) = u)
    (hnot : ¬ Injective (FundamentalGroup.map i x)) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W) (_ : IsManifold (𝓡 3) ∞ W)
      (T : Canon.ClosedOrientedManifold 2) (_ : ConnectedSpace T.carrier)
      (L : LevelSide T ∅ W) (z : ((∅ : Set T.carrier)ᶜ : Set T.carrier))
      (θ : FundamentalGroup L.side (L.inclusion z) ≃* FundamentalGroup (E.stage A) (i x)),
      (∀ g, g ∈ (FundamentalGroup.map i x).range ↔
        θ.symm g ∈ (FundamentalGroup.map L.inclusion z).range) ∧
      ¬ Injective (FundamentalGroup.map L.inclusion z) := by
  have hcaps : ∀ θ, θ ∉ caps P (∅ : Set Circle) := fun θ h => h.1
  obtain ⟨w₁, w₂, T, Φ, Q, L, ι, hTc, hQ, hι, hιb, hincl, -, -, -, -, -, -⟩ :=
    E.exists_component_side hA (IsArcs.empty P.num) (disjoint_empty A) hW hor hflat hone
      (U := U) (by rwa [union_empty]) hUp hUc (by rwa [union_empty])
  obtain rfl : Q = ∅ := eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨⟨z, θ⟩, ⟨-, hθ⟩, -⟩ := (hQ p).1 hp
    exact hcaps θ hθ
  have hincl' : ∀ p : ((∅ : Set T.carrier)ᶜ : Set T.carrier), (L.inclusion p : W) = Φ p.1 :=
    fun p => hincl p.1 p.2 fun ⟨q, hq, _⟩ => hcaps _ hq.2
  let ρ : C(U, ((∅ : Set T.carrier)ᶜ : Set T.carrier)) :=
    ⟨fun u => ⟨Φ.symm u, notMem_empty _⟩, Φ.symm.continuous.subtype_mk _⟩
  let e : U ≃ₜ ((∅ : Set T.carrier)ᶜ : Set T.carrier) :=
    { toFun := ρ
      invFun := fun p => Φ p.1
      left_inv := fun u => Φ.apply_symm_apply u
      right_inv := fun p => Subtype.ext (Φ.symm_apply_apply p.1)
      continuous_toFun := ρ.continuous
      continuous_invFun := Φ.continuous.comp continuous_subtype_val }
  have hρ : ∀ u, ι (L.inclusion (ρ u)) = i u := fun u => Subtype.ext (by
    rw [hι, hincl', hi]
    simp [ρ])
  have hρb : Bijective (FundamentalGroup.map ρ x) :=
    FundamentalGroup.map_homeomorph_bijective e x
  let θ : FundamentalGroup L.side (L.inclusion (ρ x)) ≃* FundamentalGroup (E.stage A) (i x) :=
    MulEquiv.ofBijective (mapOfEq ι (hρ x)) (CyclicSurgery.bijective_mapOfEq (hρ x) (hιb _))
  have hθ : ∀ c, θ (FundamentalGroup.map L.inclusion (ρ x) (FundamentalGroup.map ρ x c)) =
      FundamentalGroup.map i x c := fun c => by
    induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
    show mapOfEq ι (hρ x) (FundamentalGroup.fromPath
      (qmk ((p.map ρ.continuous).map L.inclusion.continuous))) = _
    rw [mapOfEq_apply]
    exact congrArg qmk (Path.ext (funext fun t => hρ (p t)))
  refine ⟨w₁, w₂, T, hTc, L, ρ x, θ, fun g => ⟨?_, ?_⟩, fun hinj => hnot fun c c' e' => ?_⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, θ.eq_symm_apply.2 (hθ c)⟩
  · rintro ⟨c', hc'⟩
    obtain ⟨c, rfl⟩ := hρb.2 c'
    exact ⟨c, (hθ c).symm.trans (θ.eq_symm_apply.1 hc')⟩
  · exact hρb.1 (hinj (θ.injective ((hθ c).trans (e'.trans (hθ c').symm))))

include hA hW hor hflat hone in
/-- **The tree of a compressible component.** -/
theorem exists_component_stageTree {U : Set W} (hU : U ⊆ E.stageSurface A)
    (hUp : IsPathConnected U) (hUc : IsClosed U) (hrest : IsClosed (E.stageSurface A \ U))
    (x : U) (i : C(U, E.stage A)) (hi : ∀ u, (i u : W) = u)
    (hnot : ¬ Injective (FundamentalGroup.map i x)) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup (E.stage A) (i x)) V) (Γ : SimpleGraph V)
      (Wt : Set V) (u v : V),
      IsFreeOnEdges (FundamentalGroup (E.stage A) (i x)) Γ ∧ (Γ.induce Wt).Preconnected ∧
      (∀ g ∈ (FundamentalGroup.map i x).range, ∀ z ∈ Wt, g • z ∈ Wt) ∧
      Γ.Adj u v ∧ u ∈ Wt ∧ v ∈ Wt ∧
      (∀ ⦃y z⦄, Γ.Adj y z →
        ∃ g : FundamentalGroup (E.stage A) (i x), s(g • u, g • v) = s(y, z)) ∧
      (∀ ⦃y z⦄, Γ.Adj y z → y ∈ Wt → z ∈ Wt → ∀ g : FundamentalGroup (E.stage A) (i x),
        g • y ∈ Wt → g • z ∈ Wt → g ∈ (FundamentalGroup.map i x).range) ∧
      (∀ z ∈ Wt, (stabilizer (FundamentalGroup.map i x).range z).FG) ∧
      (∀ z ∈ Wt, IsLocallyIndicable (stabilizer (FundamentalGroup.map i x).range z)) ∧
      ∀ z : V, z ∈ Wt → ∃ g ∈ (FundamentalGroup.map i x).range, g • z ≠ z := by
  obtain ⟨_, _, T, _, L, z₀, θ, hG, hnotL⟩ :=
    E.exists_component_group hA hW hor hflat hone hU hUp hUc hrest x i hi hnot
  let eR : C(((∅ : Set T.carrier)ᶜ : Set T.carrier), ((∅ : Set T.carrier)ᶜ : Set T.carrier)) :=
    ContinuousMap.id _
  have heR : ∀ c, FundamentalGroup.map eR z₀ c = c := fun c => FundamentalGroup.map_id_apply _ c
  obtain ⟨V, act₀, Γ, Wt, u, v, hΓ, hWc, hGW, hadj, hu, hv, hone', hWin, hfg, hloc, hmove, -⟩ :=
    L.exists_tubeTree (C := T) (P := (∅ : Set T.carrier)) (a := z₀.1) (b := z₀.1)
      (notMem_empty _) (notMem_empty _) (R := (∅ : Set T.carrier)) subset_rfl (fun p _ => p)
      (fun p hp => hp.elim) (fun p hp => hp.elim) (fun p hp => hp.elim)
      ⟨Subtype.val, continuous_subtype_val⟩ (fun p hp => hp.elim) (fun q hq => hq.elim) eR
      (fun _ _ => rfl) z₀ hnotL
      (u := 1) (top_unique fun c _ => Subgroup.mem_sup_left ⟨c, heR c⟩) (fun p hp => hp.elim)
  let θ' : FundamentalGroup L.side (L.inclusion (eR z₀)) ≃*
      FundamentalGroup (E.stage A) (i x) := θ
  let act : MulAction (FundamentalGroup (E.stage A) (i x)) V :=
    MulAction.compHom V θ'.symm.toMonoidHom
  set G := (FundamentalGroup.map i x).range
  set G₀ := ((FundamentalGroup.map L.inclusion (eR z₀)).comp (FundamentalGroup.map eR z₀)).range ⊔
    Subgroup.zpowers (FundamentalGroup.map L.inclusion (eR z₀) 1) with hG₀
  have hmem : ∀ g, g ∈ G ↔ θ'.symm g ∈ G₀ := fun g => by
    rw [hG₀, map_one, Subgroup.zpowers_one_eq_bot, sup_bot_eq]
    refine (hG g).trans ⟨fun ⟨c, hc⟩ => ⟨c, ?_⟩, fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
    · exact (congrArg (FundamentalGroup.map L.inclusion z₀) (heR c)).trans hc
    · exact (congrArg (FundamentalGroup.map L.inclusion z₀) (heR c)).symm.trans hc
  have hback : ∀ g, g ∈ G₀ → θ' g ∈ G := fun g hg =>
    (hmem _).2 (by rw [θ'.symm_apply_apply]; exact hg)
  have hstab : ∀ z : V, ∃ f : stabilizer G₀ z →* stabilizer G z, Bijective f := fun z => by
    refine ⟨MonoidHom.mk' (fun g => ⟨⟨θ' g.1.1, hback _ g.1.2⟩, ?_⟩) ?_, ?_, ?_⟩
    · show θ'.symm (θ' g.1.1) • z = z
      rw [θ'.symm_apply_apply]
      exact congrArg id g.2
    · exact fun g g' => Subtype.ext (Subtype.ext (map_mul θ' g.1.1 g'.1.1))
    · exact fun g g' h => Subtype.ext (Subtype.ext
        (θ'.injective (congrArg (fun k : stabilizer G z => k.1.1) h)))
    · exact fun g => ⟨⟨⟨θ'.symm g.1.1, (hmem _).1 g.1.2⟩, g.2⟩,
        Subtype.ext (Subtype.ext (θ'.apply_symm_apply _))⟩
  refine ⟨V, act, Γ, Wt, u, v, isFreeOnEdges_compHom hΓ θ', hWc,
    fun g hg z hz => hGW _ ((hmem g).1 hg) z hz, hadj, hu, hv, fun y z h => ?_,
    fun y z h hy hz g hgy hgz => (hmem g).2 (hWin h hy hz _ hgy hgz), fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨g, hg⟩ := hone' h
    exact ⟨θ' g, by
      show s(θ'.symm (θ' g) • u, θ'.symm (θ' g) • v) = s(y, z)
      rwa [θ'.symm_apply_apply]⟩
  · obtain ⟨f, hf⟩ := hstab z
    have : Group.FG (stabilizer G₀ z) := (Group.fg_iff_subgroup_fg _).2 (hfg z hz)
    exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := f) hf.2)
  · obtain ⟨f, hf⟩ := hstab z
    exact (hloc z hz).of_injective (MulEquiv.ofBijective f hf).symm.toMonoidHom
      (MulEquiv.ofBijective f hf).symm.injective
  · obtain ⟨g, hg, hgz⟩ := hmove z hz
    exact ⟨θ' g, hback g hg, by
      show θ'.symm (θ' g) • z ≠ z
      rwa [θ'.symm_apply_apply]⟩

include hA hW hor hflat hone in
/-- **The disc of a compressible component moves every vertex.** -/
theorem exists_moving_tree_of_not_injective {U : Set W} (hU : U ⊆ E.stageSurface A)
    (hUp : IsPathConnected U) (hUc : IsClosed U) (hrest : IsClosed (E.stageSurface A \ U))
    (x : U) (i : C(U, E.stage A)) (hi : ∀ u, (i u : W) = u)
    (hnot : ¬ Injective (FundamentalGroup.map i x)) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup (E.stage A) (i x)) V) (Γ : SimpleGraph V),
      IsFreeOnEdges (FundamentalGroup (E.stage A) (i x)) Γ ∧
      ∀ z : V, ∃ g ∈ (FundamentalGroup.map i x).range, g • z ≠ z := by
  obtain ⟨_, _, T, _, L, z₀, θ, hG, hnotL⟩ :=
    E.exists_component_group hA hW hor hflat hone hU hUp hUc hrest x i hi hnot
  obtain ⟨C, D, hD, hsc, -, -, -, hmov⟩ :=
    L.exists_disc_moving z₀ hnotL fun p hp => hp.elim
  have := L.pathConnectedSpace
  have := L.locallyPathConnectedSpace
  let act : MulAction (FundamentalGroup (E.stage A) (i x))
      (Piece (L.inclusion z₀) C.surfaceᶜ) := MulAction.compHom _ θ.symm.toMonoidHom
  refine ⟨_, act, C.graph _,
    isFreeOnEdges_compHom (isFreeOnEdges_graph C L.exists_nhds_loops_nullhomotopic) θ, fun z => ?_⟩
  obtain ⟨g, hg, hgz⟩ := hmov z
  exact ⟨θ g, (hG _).2 (by rwa [θ.symm_apply_apply]), by
    show θ.symm (θ g) • z ≠ z
    rwa [θ.symm_apply_apply]⟩

end CyclicSurgery.TubedPosition.SolidParam

end
