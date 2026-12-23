/-
Points joined over a set of the base of a universal cover.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.LiftedLoops
import Canon.Bridge.Proofs.Manifold3.Lifted.FixedPiece

/-!
# Points joined over a set in a universal cover

Points joined over a set lie in one component over it, so the transformation of a loop in a set
keeps the component it starts in. A transformation that keeps a component over a locally path
connected set moves a point of it along a path over the set, and where distinct components over a
set are fixed by different elements, an element that conjugates one fixing a component to another
fixing it fixes that component as well.

## Main results

* `Canon.IsUniversalCover.loopDeck_smul_component`
* `Canon.joinedIn_smul_of_smul_component`
* `Canon.smul_component_of_conj`
* `Canon.IsUniversalCover.exists_loop_of_smul_component`
-/

noncomputable section

open Set Function Topology unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Pointwise

namespace Canon

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}

/-- Points joined in a set have the same component in it. -/
theorem connectedComponentIn_eq_of_joinedIn {X : Type*} [TopologicalSpace X] {A : Set X} {a b : X}
    (h : JoinedIn A a b) : connectedComponentIn A a = connectedComponentIn A b := by
  obtain ⟨γ, hγ⟩ := h
  exact connectedComponentIn_eq ((isPreconnected_range γ.continuous).subset_connectedComponentIn
    ⟨0, γ.source⟩ (range_subset_iff.2 hγ) ⟨1, γ.target⟩)

/-- A preconnected part of a set that meets a component of it lies in the component. -/
theorem subset_connectedComponentIn_of_inter_nonempty {X : Type*} [TopologicalSpace X]
    {A F : Set X} {x : X} (hA : IsPreconnected A) (hAF : A ⊆ F)
    (h : (A ∩ connectedComponentIn F x).Nonempty) : A ⊆ connectedComponentIn F x := by
  obtain ⟨a, haA, ha⟩ := h
  rw [connectedComponentIn_eq ha]
  exact hA.subset_connectedComponentIn haA hAF

/-- A map of a subset carries points joined in it to joined points. -/
theorem joinedIn_map_subtype {X : Type*} [TopologicalSpace X] {A B : Set X} (P : C(A, X))
    (hP : ∀ w, P w ∈ B) {a b : X} (h : JoinedIn A a b) :
    JoinedIn B (P ⟨a, h.source_mem⟩) (P ⟨b, h.target_mem⟩) :=
  ⟨h.joined_subtype.somePath.map P.continuous, fun _ => hP _⟩

/-- A deck transformation that a path over a set leads to keeps the component. -/
theorem smul_component_of_joinedIn {A : Set M} {w : W} {δ : deckTransformations p}
    (h : JoinedIn (p ⁻¹' A) w (δ • w)) :
    δ • connectedComponentIn (p ⁻¹' A) w = connectedComponentIn (p ⁻¹' A) w := by
  rw [← image_smul, image_connectedComponentIn_preimage δ (show p w ∈ A from h.source_mem)]
  exact (connectedComponentIn_eq_of_joinedIn h).symm

/-- An element that conjugates a transformation keeping a component over `O` to a non-trivial one
keeping it keeps it, if different such components have different stabilisers. -/
theorem smul_component_of_conj {O : Set M}
    (hmal : ∀ g : deckTransformations p, g ≠ 1 → ∀ u v, p u ∈ O → p v ∈ O →
      g • connectedComponentIn (p ⁻¹' O) u = connectedComponentIn (p ⁻¹' O) u →
      g • connectedComponentIn (p ⁻¹' O) v = connectedComponentIn (p ⁻¹' O) v →
      connectedComponentIn (p ⁻¹' O) u = connectedComponentIn (p ⁻¹' O) v)
    {x : W} (hx : p x ∈ O) {a b t : deckTransformations p} (hb1 : b ≠ 1)
    (ha : a • connectedComponentIn (p ⁻¹' O) x = connectedComponentIn (p ⁻¹' O) x)
    (hb : b • connectedComponentIn (p ⁻¹' O) x = connectedComponentIn (p ⁻¹' O) x)
    (h : t * a * t⁻¹ = b) :
    t • connectedComponentIn (p ⁻¹' O) x = connectedComponentIn (p ⁻¹' O) x := by
  have htx : t • connectedComponentIn (p ⁻¹' O) x = connectedComponentIn (p ⁻¹' O) (t • x) := by
    rw [← image_smul, image_connectedComponentIn_preimage t hx]
  rw [htx]
  refine (hmal b hb1 x (t • x) hx ((t.2 x).symm ▸ hx) hb ?_).symm
  rw [← htx, ← h, mul_smul, mul_smul, inv_smul_smul, ha]

/-- A deck transformation keeping a component over a set that is locally path connected moves a
point of it along a path over the set. -/
theorem joinedIn_smul_of_smul_component (hp : IsCoveringMap p) {S : Set M}
    [LocallyPathConnectedSpace S] {g : deckTransformations p} {w : W} (hw : p w ∈ S)
    (h : g • connectedComponentIn (p ⁻¹' S) w = connectedComponentIn (p ⁻¹' S) w) :
    JoinedIn (p ⁻¹' S) w (g • w) := by
  have hmem : g • w ∈ connectedComponentIn (p ⁻¹' S) w := by
    rw [← h]
    exact smul_mem_smul_set (mem_connectedComponentIn hw)
  have : LocallyPathConnectedSpace ↥(p ⁻¹' S) :=
    ((isCoveringMap_iff_isCoveringMapOn_univ.1 hp).mono (subset_univ S)
      ).isCoveringMap_restrictPreimage.locallyPathConnectedSpace
  rw [connectedComponentIn_eq_image (show w ∈ p ⁻¹' S from hw)] at hmem
  obtain ⟨v, hv, hve⟩ := hmem
  rw [← pathComponent_eq_connectedComponent] at hv
  obtain ⟨γ⟩ := hv
  exact ⟨(γ.map continuous_subtype_val).cast rfl hve.symm, fun s => (γ s).2⟩

namespace IsUniversalCover

variable [LocallyPathConnectedSpace W] (hp : IsUniversalCover p) {Y : Type*} [TopologicalSpace Y]
  (f : C(Y, M)) {y : Y} {w : W}

/-- The transformation of a loop in a set keeps the component over it. -/
theorem loopDeck_smul_component (h : f y = p w) (γ : Path y y) {A : Set M}
    (hγ : ∀ u, f (γ u) ∈ A) :
    hp.loopDeck f h (FundamentalGroup.fromPath (qmk γ)) • connectedComponentIn (p ⁻¹' A) w =
      connectedComponentIn (p ⁻¹' A) w := by
  obtain ⟨δ, Γ, hΓ, hδ⟩ := hp.exists_lift_loop f h γ
  rw [hδ, inv_smul_eq_iff]
  exact (smul_component_of_joinedIn ⟨Γ, fun u => show p (Γ u) ∈ A by rw [hΓ]; exact hγ u⟩).symm

/-- Loops with the same image give the same transformation. -/
theorem loopDeck_eq_of_comp (h : f y = p w) (γ : Path y y) {x : M} (hx : x = p w) (γ' : Path x x)
    (he : ∀ u, f (γ u) = γ' u) :
    hp.loopDeck f h (FundamentalGroup.fromPath (qmk γ)) =
      hp.loopDeck (ContinuousMap.id M) hx (FundamentalGroup.fromPath (qmk γ')) := by
  obtain ⟨δ, Γ, hΓ, hδ⟩ := hp.exists_lift_loop (ContinuousMap.id M) hx γ'
  exact (hp.loopDeck_of_lift f h γ Γ fun u => (hΓ u).trans (he u).symm).trans hδ.symm

/-- A transformation keeping a lifted component of a locally path connected set is that of a loop
in the set. -/
theorem exists_loop_of_smul_component {S : Set M} [LocallyPathConnectedSpace S]
    {g : deckTransformations p} (hw : p w ∈ S)
    (hg : g • connectedComponentIn (p ⁻¹' S) w = connectedComponentIn (p ⁻¹' S) w) :
    ∃ l : Path (p w) (p w), (∀ s, l s ∈ S) ∧
      hp.loopDeck (ContinuousMap.id M) rfl (FundamentalGroup.fromPath (qmk l)) = g⁻¹ := by
  obtain ⟨Γ, hΓ⟩ := joinedIn_smul_of_smul_component hp.isCoveringMap hw hg
  exact ⟨(Γ.map hp.isCoveringMap.continuous).cast rfl (g.2 w).symm, hΓ,
    hp.loopDeck_of_lift _ _ _ Γ fun _ => rfl⟩

/-- A set with a loop of non-trivial transformation has a non-trivial fundamental group. -/
theorem nontrivial_fundamentalGroup_of_loopDeck_ne_one {S : Set M} {s : S} {v : W}
    (hv : (s : M) = p v) (l : Path (s : M) s) (hl : ∀ u, l u ∈ S)
    (h : hp.loopDeck (ContinuousMap.id M) hv (FundamentalGroup.fromPath (qmk l)) ≠ 1) :
    Nontrivial (FundamentalGroup S s) := by
  let lS : Path s s := ⟨⟨fun u => ⟨l u, hl u⟩, by fun_prop⟩, Subtype.ext l.source,
    Subtype.ext l.target⟩
  refine nontrivial_of_ne (FundamentalGroup.fromPath (qmk lS)) 1 fun he => h ?_
  have he' : FundamentalGroup.fromPath (qmk l) = 1 := by
    have := congrArg (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) s) he
    rw [map_one] at this
    exact this
  rw [he', map_one]

end IsUniversalCover

end Canon

end
