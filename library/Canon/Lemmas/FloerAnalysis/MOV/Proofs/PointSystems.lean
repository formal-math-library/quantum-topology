/-
Systems which bound discs on one side are joined off one point of the surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodePointCut
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeSystems
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.MovePoints

/-!
# Systems off one point

On the frontier of a side two systems of circles which bound discs in the closed side are joined
by isotopies and handleslides off any one point that they avoid.  On the middle surface of a node
the point is first moved over the source, and the planar cut of the point and a partner near it
kills both systems.

This is bookkeeping of the proof that diagrams of a link are joined; no knot enters.

## Main definitions

* `FloerAnalysis.MOV.BoundsDiscIn A c`: the circle bounds a continuous disc in the set.

## Main results

* `FloerAnalysis.MOV.systemsJoined_of_boundsDiscIn_lowSide`: at a node.
* `FloerAnalysis.MOV.systemsJoined_of_boundsDiscIn`: at a side.
-/

noncomputable section

open Set Function Topology Canon TopologicalSpace Relation
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

/-- The circle `c` bounds a continuous disc in the set `A`. -/
def BoundsDiscIn {Y : Type*} [TopologicalSpace Y] (A : Set Y) (c : Circle → Y) : Prop :=
  ∃ F : C(Metric.closedBall (0 : ℂ) 1, Y), range F ⊆ A ∧
    ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u

/-- A disc is carried along by a continuous map. -/
theorem BoundsDiscIn.map {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {A : Set Y}
    {B : Set Z} {c : Circle → Y} (h : BoundsDiscIn A c) {f : Y → Z} (hf : Continuous f)
    (hAB : MapsTo f A B) : BoundsDiscIn B (f ∘ c) :=
  let ⟨F, hF, hc⟩ := h
  ⟨⟨f ∘ F, hf.comp F.continuous⟩, range_subset_iff.2 fun ζ => hAB (hF (mem_range_self ζ)),
    fun ζ u hu => congrArg f (hc ζ u hu)⟩

variable {M : ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ} {e : S → M.carrier} {w₀ : S}

/-- **Systems off a point at a node.**  Two systems on the middle surface off a point whose
circles bound discs in the closed low side are joined off the point. -/
theorem systemsJoined_of_boundsDiscIn_lowSide (N : SplittingNode M)
    (hS : Surface.IsOfType S g 0 0) (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (hrange : range e = frontier N.middle.lowSide) {γ γ' : Fin g → Circle → S}
    (hγ : IsSystem {w₀} γ) (hγ' : IsSystem {w₀} γ')
    (hnull : ∀ i, BoundsDiscIn (closure N.middle.lowSide) (e ∘ γ i))
    (hnull' : ∀ i, BoundsDiscIn (closure N.middle.lowSide) (e ∘ γ' i)) :
    SystemsJoined {w₀} γ γ' := by
  classical
  set m := N.middle
  obtain ⟨d, hd⟩ := exists_diffeomorph_level he hrange
  have := m.connectedSpace
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hcard : g = (N.flow.zeros 1).card := by
    have hn := m.isSurfaceOfType.of_homeomorph d.toHomeomorph.symm
    obtain ⟨a⟩ := hS.nonempty_addEquiv_abelianization_of_closed w₀
    obtain ⟨b⟩ := hn.firstHomology w₀
    have := (a.symm.trans b).toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    omega
  subst hcard
  -- a point over the source next to the point
  set Γ : Set S := (⋃ i, range (γ i)) ∪ ⋃ i, range (γ' i)
  have hΓ : IsClosed Γ :=
    (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hγ.isSmoothEmbedding i).isEmbedding.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hγ'.isSmoothEmbedding i).isEmbedding.continuous).isClosed)
  have hw : w₀ ∈ Γᶜ := by
    rintro (hw | hw) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    exacts [disjoint_left.1 (hγ.disjoint_avoid i) hi rfl,
      disjoint_left.1 (hγ'.disjoint_avoid i) hi rfl]
  set R : Set S := connectedComponentIn Γᶜ w₀
  have hRo : IsOpen R := hΓ.isOpen_compl.connectedComponentIn
  have hRΓ : R ⊆ Γᶜ := connectedComponentIn_subset _ _
  obtain ⟨a, haA, q, hqR, hqa⟩ := (dense_comingFrom m).exists_mem_open
    (d.toHomeomorph.isOpenMap R hRo) ⟨d w₀, w₀, mem_connectedComponentIn hw, rfl⟩
  have hqa : d q = a := hqa
  subst hqa
  obtain ⟨b, hab, hbO, x, Q, hQ, hkill⟩ := exists_pointCut m haA
    (O := (d '' Γ)ᶜ) ((d.toHomeomorph.isClosedMap Γ hΓ).isOpen_compl.mem_nhds
      fun ⟨y, hy, hye⟩ => hRΓ hqR (d.injective hye ▸ hy))
  have hV : ∀ y, d y ∈ (twoPointsFree m (d q) b : Set m.surface.carrier)ᶜ ↔
      d y = d q ∨ d y = b := fun y => by
    rw [show ((twoPointsFree m (d q) b : Set m.surface.carrier)ᶜ) = {d q, b} from compl_compl _]
    exact Iff.rfl
  have hoff : ∀ y ∈ Γ, d y ∉ (twoPointsFree m (d q) b : Set m.surface.carrier)ᶜ := fun y hy h => by
    rcases (hV y).1 h with h | h
    · exact hRΓ hqR (d.injective h ▸ hy)
    · exact hbO ⟨y, hy, h⟩
  have hsys : ∀ {δ : Fin (N.flow.zeros 1).card → Circle → S}, IsSystem {w₀} δ →
      (∀ i, range (δ i) ⊆ Γ) →
      IsSystem (d ⁻¹' (twoPointsFree m (d q) b : Set m.surface.carrier)ᶜ) δ := fun hδ hsub =>
    ⟨hδ.isSmoothEmbedding, hδ.disjoint,
      fun i => disjoint_left.2 fun y hy h => hoff y (hsub i hy) h, hδ.isPreconnected_compl⟩
  have hsubγ : ∀ i, range (γ i) ⊆ Γ := fun i y hy => Or.inl (mem_iUnion.2 ⟨i, hy⟩)
  have hsubγ' : ∀ i, range (γ' i) ⊆ Γ := fun i y hy => Or.inr (mem_iUnion.2 ⟨i, hy⟩)
  have killed : ∀ {δ : Fin (N.flow.zeros 1).card → Circle → S}, IsSystem {w₀} δ →
      (∀ i, range (δ i) ⊆ Γ) → (∀ i, BoundsDiscIn (closure m.lowSide) (e ∘ δ i)) →
      ∀ i, Killed Q.walls.cocycle (Subtype.val ⁻¹' (d '' range (δ i))) :=
    fun {δ} hδ hsub hδd i => by
    have hU : ∀ u, d (δ i u) ∈ (twoPointsFree m (d q) b) := fun u =>
      not_not.1 fun h => hoff _ (hsub i (mem_range_self u)) h
    obtain ⟨F, hF, hFc⟩ := hδd i
    have := hkill (fun u => ⟨d (δ i u), hU u⟩)
      (exists_push d _ (hδ.isSmoothEmbedding i) hU).isEmbedding
      (fun u h => h (mem_image_of_mem d (hsub i (mem_range_self u))))
      ⟨F, hF, fun ζ u hu => (hFc ζ u hu).trans (hd _).symm⟩
    convert this using 1
    rw [← range_comp, ← preimage_image_eq (range _) Subtype.val_injective, ← range_comp]
    rfl
  have hfeet : (twoPointsFree m (d q) b : Set m.surface.carrier)ᶜ = {d q, b} := compl_compl _
  have hj : SystemsJoined (d ⁻¹' (twoPointsFree m (d q) b : Set m.surface.carrier)ᶜ) γ γ' :=
    systemsJoined_of_killed d (twoPointsFree m (d q) b) hS
      (hfeet ▸ (toFinite _).preimage d.injective.injOn)
      ⟨q, (hV q).2 (Or.inl rfl)⟩ (m.surface.orientation.restrict _)
      (isEndProperty_reaches (V := twoPointsFree m (d q) b) (F := {d q, b}) disjoint_compl_right)
      (fun C hC => hfeet.subset.trans hC) hQ (hsys hγ hsubγ) (hsys hγ' hsubγ')
      (killed hγ hsubγ hnull) (killed hγ' hsubγ' hnull')
  -- back to the point
  obtain ⟨φ, hφ, hφR, -, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) hRo isPreconnected_connectedComponentIn
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hqR (mem_connectedComponentIn hw)
  have hfix : ∀ y ∈ Γ, φ y = y := fun y hy => hφR y fun h => hRΓ h hy
  have hj' := (hj.mono (avoid' := ({q} : Set S))
    (singleton_subset_iff.2 ((hV q).2 (Or.inl rfl)))).map φ
  rwa [image_singleton, hφ,
    show (fun i => φ ∘ γ i) = γ from funext fun i => funext fun u =>
      hfix _ (hsubγ i (mem_range_self u)),
    show (fun i => φ ∘ γ' i) = γ' from funext fun i => funext fun u =>
      hfix _ (hsubγ' i (mem_range_self u))] at hj'

/-- **Systems off a point at a side.**  Two systems on the frontier of a side off a point whose
circles bound discs in the closed side are joined off the point. -/
theorem systemsJoined_of_boundsDiscIn {U : Set M.carrier} (hU : IsSide U)
    (hS : Surface.IsOfType S g 0 0) (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (hinj : Injective e)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hrange : range e = frontier U)
    {γ γ' : Fin g → Circle → S} (hγ : IsSystem {w₀} γ) (hγ' : IsSystem {w₀} γ')
    (hnull : ∀ i, BoundsDiscIn (closure U) (e ∘ γ i))
    (hnull' : ∀ i, BoundsDiscIn (closure U) (e ∘ γ' i)) :
    SystemsJoined {w₀} γ γ' := by
  obtain ⟨N, hN⟩ := hU
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, Φ '' N.middle.lowSide = U := by
    clear hrange hnull hnull'
    induction hN with
    | refl => exact ⟨Diffeomorph.refl _ _ _, image_id _⟩
    | tail _ hs ih =>
      obtain ⟨ψ, Y, -, hψ, rfl⟩ := hs
      obtain ⟨Φ, rfl⟩ := ih
      exact ⟨Φ.trans (hψ.timeDiffeo 1), (image_image (hψ.timeDiffeo 1) Φ _).symm⟩
  subst hΦ
  have hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e :=
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) he hinj hd
  have hmaps : MapsTo Φ.symm (closure (Φ '' N.middle.lowSide)) (closure N.middle.lowSide) := by
    refine MapsTo.closure ?_ Φ.symm.continuous
    rintro _ ⟨y, hy, rfl⟩
    rwa [Φ.symm_apply_apply]
  refine systemsJoined_of_boundsDiscIn_lowSide N hS (hemb.diffeomorph_comp Φ.symm) ?_ hγ hγ'
    (fun i => (hnull i).map Φ.symm.continuous hmaps)
    fun i => (hnull' i).map Φ.symm.continuous hmaps
  rw [range_comp, hrange, show frontier (Φ '' N.middle.lowSide) = Φ '' frontier N.middle.lowSide
    from (Φ.toHomeomorph.image_frontier _).symm, image_image]
  simp

end FloerAnalysis.MOV

end
