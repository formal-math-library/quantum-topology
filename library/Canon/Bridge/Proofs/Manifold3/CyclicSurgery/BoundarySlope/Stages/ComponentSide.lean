/-
A stage as the side of one component of a punctured closed surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Punctured
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Completion

/-!
# The side of one component

With the bands over some unfilled arcs taken out, and with them the rest of its surface, a stage
is the side of a component of the surface of the stage with these arcs filled, punctured at the
centres of their discs, and has the fundamental groups of the stage.

## Main results

* `CyclicSurgery.TubedPosition.SolidParam.exists_component_side`
-/

open Set Function Metric Topology
open Canon
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.TubedPosition.SolidParam

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [SecondCountableTopology W] {P : TubedPosition W} (E : P.SolidParam) {A B : Set Circle}
  (hA : IsArcs P.num A) (hB : IsArcs P.num B) (hAB : Disjoint A B)
  (hW : Canon.manifoldInterior 3 W = univ) (hor : Canon.IsOrientableManifold 3 W)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  (hone : IsPathConnected P.pieceOne)

include hA hB hAB hW hor hflat hone in
/-- **The side of one component.** A path connected part of the surface of the stage with the arcs
`B` filled that is open and closed in it, less the centres of their discs, is the surface of a
side with the fundamental groups of the stage before. -/
theorem exists_component_side {U : Set W} (hU : U ⊆ E.stageSurface (A ∪ B))
    (hUp : IsPathConnected U) (hUc : IsClosed U)
    (hrest : IsClosed (E.stageSurface (A ∪ B) \ U)) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W) (_ : IsManifold (𝓡 3) ∞ W)
      (T : ClosedOrientedManifold 2) (Φ : T.carrier ≃ₜ U) (Q : Set T.carrier)
      (L : LevelSide T Q W) (ι : C(L.side, E.stage A)),
      ConnectedSpace T.carrier ∧ (∀ p, p ∈ Q ↔ (Φ p : W) ∈ E.centres B) ∧
      (∀ y, (ι y : W) = y) ∧ (∀ y, Bijective (FundamentalGroup.map ι y)) ∧
      (∀ p ∉ Q, (Φ p : W) ∉ E.hat '' (closedBall 0 2 ×ˢ caps P B) → L.incl p = Φ p) ∧
      (∀ p ∉ Q, L.incl p ∈ E.stageSurface A \ E.band B) ∧
      L.domain = (E.stageSurface A \ L.incl '' Qᶜ)ᶜ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L.height ∧
      (∀ x, L.height x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L.height x ≠ 0) ∧
      (∀ x, L.height x = 0 ↔ x ∈ E.stageSurface A) ∧
      ∀ x, 0 ≤ L.height x ↔ x ∈ E.stage A := by
  obtain ⟨cs, H, hmf, hH, hreg, hzero, hside⟩ := E.exists_smooth_stage hA hW hflat
  obtain ⟨Φ₀, hΦ₀⟩ := E.exists_punctured_homeomorph hA hB hAB hW hflat
  -- the part of the surface of the stage that belongs to the component
  let i : ↥(E.stageSurface A \ E.band B) → E.stageSurface A := inclusion sdiff_subset
  have hi : IsOpenEmbedding i := by
    refine ⟨IsEmbedding.inclusion sdiff_subset, ?_⟩
    rw [show range i = Subtype.val ⁻¹' (E.band B)ᶜ by ext y; simp [i]]
    exact (E.isClosed_band hB.isClosed).isOpen_compl.preimage continuous_subtype_val
  set O := (fun x => (Φ₀ x : W)) '' {x | (x : W) ∈ U} with hOdef
  have hO : O ⊆ E.stageSurface A \ E.band B := by
    rintro _ ⟨x, -, rfl⟩; exact (Φ₀ x).2
  have hopen : IsOpen (Subtype.val ⁻¹' O : Set (E.stageSurface A)) := by
    have h1 : IsOpen {x : ↥(E.stageSurface (A ∪ B) \ E.centres B) | (x : W) ∈ U} := by
      rw [show {x : ↥(E.stageSurface (A ∪ B) \ E.centres B) | (x : W) ∈ U} =
        Subtype.val ⁻¹' (E.stageSurface (A ∪ B) \ U)ᶜ by ext x; simp [x.2.1]]
      exact hrest.isOpen_compl.preimage continuous_subtype_val
    convert (hi.comp Φ₀.isOpenEmbedding).isOpenMap _ h1 using 1
    ext y
    constructor
    · rintro ⟨x, hx, e⟩; exact ⟨x, hx, Subtype.ext e⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  set R := E.stageSurface A \ O with hRdef
  have hRc : IsClosed R := by
    have := (E.isCompact_stageSurface hA hflat).isClosed.isClosedMap_subtype_val _
      hopen.isClosed_compl
    rwa [← preimage_compl, Subtype.image_preimage_coe, ← Set.sdiff_eq] at this
  have hR : R ⊆ frontier (E.stage A) := by
    rw [E.frontier_stage hA hflat]; exact sdiff_subset
  obtain ⟨C, hC, hCX⟩ :=
    (E.hasHalfCharts_stage hA hflat).exists_collar (E.isClosed_stage hA.isClosed) hW
  have hsideq : {y | y ∈ Rᶜ ∧ 0 ≤ H y} = E.stage A \ R := by
    ext y; simp [hside, and_comm]
  have hlevel : {y | y ∈ Rᶜ ∧ H y = 0} = O := by
    ext y
    refine ⟨fun ⟨hy, h0⟩ => by_contra fun hyO => hy ⟨(hzero y).1 h0, hyO⟩, fun hy =>
      ⟨fun h => h.2 hy, (hzero y).2 (hO hy).1⟩⟩
  have hUA := hA.union hB
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUp
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc.isCompact
  have hiU : IsOpenEmbedding (inclusion hU) := by
    refine ⟨IsEmbedding.inclusion hU, ?_⟩
    rw [Set.range_inclusion, show {x : E.stageSurface (A ∪ B) | (x : W) ∈ U} =
      Subtype.val ⁻¹' (E.stageSurface (A ∪ B) \ U)ᶜ by ext x; simp]
    exact hrest.isOpen_compl.preimage continuous_subtype_val
  have hZ : Canon.IsOrientableManifold 2 U :=
    (E.isOrientableManifold_stageSurface hUA hW hflat hor).of_isOpenEmbedding hiU
  -- the discs in the component
  let κ : Type := {θ : caps P B // E.hat (0, (θ : Circle)) ∈ U}
  have := (finite_caps (P := P) B).to_subtype
  have hsub : ∀ θ : caps P B, (θ : Circle) ∈ caps P (A ∪ B) := fun θ => ⟨.inr θ.2.1, θ.2.2⟩
  have hmemU : ∀ (θ : κ) (w : ℂ), E.hat (w, (θ.1 : Circle)) ∈ U := fun θ w => by
    by_contra hw
    obtain ⟨v, -, hv, hv'⟩ := (isPreconnected_univ.image _
      ((E.isOpenEmbedding_hat.continuous.comp (by fun_prop)).continuousOn
        : ContinuousOn (fun v : ℂ => E.hat (v, (θ.1 : Circle))) univ)
      |> isPreconnected_closed_iff.1) U (E.stageSurface (A ∪ B) \ U) hUc hrest
      (by
        rintro _ ⟨v, -, rfl⟩
        by_cases h : E.hat (v, (θ.1 : Circle)) ∈ U
        exacts [.inl h, .inr ⟨E.hat_cap_mem_stageSurface (hsub θ.1) v, h⟩])
      ⟨_, mem_image_of_mem _ (mem_univ (0 : ℂ)), θ.2⟩
      ⟨_, mem_image_of_mem _ (mem_univ w), E.hat_cap_mem_stageSurface (hsub θ.1) w, hw⟩
    exact hv'.2 hv
  let d : κ → ℂ → U := fun θ w => ⟨E.hat (w, (θ.1 : Circle)), hmemU θ w⟩
  have hd : ∀ θ, IsOpenEmbedding (d θ) := fun θ =>
    IsOpenEmbedding.of_comp (d θ) hiU (E.isOpenEmbedding_capDisc hUA hW hflat (hsub θ.1))
  have hdd : Pairwise fun k l => Disjoint (range (d k)) (range (d l)) := fun k l hne =>
    disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => hne (Subtype.ext (Subtype.ext
      (congrArg Prod.snd (E.isOpenEmbedding_hat.injective
        (congrArg Subtype.val (hz.trans hw.symm))))))
  have hd0 : ∀ y : U, y ∈ range (fun θ => d θ 0) ↔ (y : W) ∈ E.centres B := fun y => by
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨(0, (θ.1 : Circle)), ⟨rfl, θ.1.2⟩, rfl⟩
    · rintro ⟨⟨w, θ⟩, ⟨rfl : w = 0, hθ⟩, e⟩
      exact ⟨⟨⟨θ, hθ⟩, by rw [e]; exact y.2⟩, Subtype.ext e⟩
  let a : ((range fun θ => d θ 0)ᶜ : Set U) ≃ₜ
      {x : ↥(E.stageSurface (A ∪ B) \ E.centres B) // (x : W) ∈ U} :=
    { toFun := fun y => ⟨⟨y.1, hU y.1.2, fun h => y.2 ((hd0 _).2 h)⟩, y.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2⟩, fun h => x.1.2.2 ((hd0 _).1 h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let g : {x : ↥(E.stageSurface (A ∪ B) \ E.centres B) // (x : W) ∈ U} ≃ₜ O :=
    ((IsEmbedding.subtypeVal.comp Φ₀.isEmbedding).homeomorphImage _)
  let h : ((range fun θ => d θ 0)ᶜ : Set U) ≃ₜ {y // y ∈ Rᶜ ∧ H y = 0} :=
    (a.trans g).trans (Homeomorph.setCongr hlevel.symm)
  obtain ⟨T, Φ, L, hdom, hht, hincl⟩ := exists_levelSide hRc.isOpen_compl hH.contMDiffOn
    (fun y _ => hreg y)
    (hsideq ▸ isPathConnected_diff C hC hCX hR (E.isPathConnected_stage hA hone)) hZ hd hdd h
  have himg : L.incl '' (Φ ⁻¹' range fun θ => d θ 0)ᶜ = O := by
    rw [L.image_eq, hdom, hht]; exact hlevel
  have hmem : ∀ y : L.side, (y : W) ∈ E.stage A \ R := fun y =>
    hsideq.subset ⟨hdom.subset y.2.1, (congrFun hht y).le.trans' y.2.2⟩
  let e : L.side ≃ₜ ↥(E.stage A \ R) :=
    { toFun := fun y => ⟨y, hmem y⟩
      invFun := fun y => ⟨y, by rw [hdom, hht]; exact ⟨y.2.2, (hside _).2 y.2.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let j : C(↥(E.stage A \ R), E.stage A) := ⟨inclusion sdiff_subset, continuous_inclusion _⟩
  refine ⟨cs, hmf, T, Φ, _, L, j.comp ⟨e, e.continuous⟩, Φ.symm.surjective.connectedSpace
    Φ.symm.continuous, fun p => hd0 _, fun _ => rfl, fun y => ?_, fun p hp hfar => ?_,
    fun p hp => ?_, by rw [himg, hdom], hht ▸ hH, hht ▸ hreg, hht ▸ hzero, hht ▸ hside⟩
  · have hc : (FundamentalGroup.map (j.comp ⟨e, e.continuous⟩) y : _ → _) =
        FundamentalGroup.map j (e y) ∘ FundamentalGroup.map ⟨e, e.continuous⟩ y :=
      funext fun c => FundamentalGroup.map_comp_apply j ⟨e, e.continuous⟩ y c
    rw [hc]
    exact (bijective_map_inclusion_diff C hC hCX hR (e y)).comp
      (FundamentalGroup.map_homeomorph_bijective e y)
  · rw [hincl p hp]
    exact hΦ₀ _ hfar
  · exact hO (himg.le (mem_image_of_mem _ hp))

end CyclicSurgery.TubedPosition.SolidParam

end
