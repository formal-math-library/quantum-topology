/-
Placed diagrams carried between two sides which differ inside a set off the link.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves

/-!
# Placed diagrams at sides differing off the link

Two sides agree off an open set which the link misses, and maps of the closed sides of the first
into those of the second fix what is off that set.  A diagram at the second side which agrees off
the set with one placed for the link at the first is placed for it there, when the shadows of the
arcs keep off the set and its circles bound in the two sides off the link.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.transfer`.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U V : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- A shadow off an open set is carried by a map of the manifold which fixes everything off that
set and by a map of the surfaces over it. -/
theorem hasShadow_transfer {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    {K : Circle → M.carrier} {A B O : Set M.carrier} {e : S → M.carrier} {e' : S' → M.carrier}
    {avoid : Set S} {avoid' : Set S'} {θ θ' : ℝ} {g : M.carrier → M.carrier} {f : S → S'}
    (h : BP.HasShadow K A e (avoid ∪ e ⁻¹' O) θ θ') (hK : Disjoint O (range K))
    (hgc : ContinuousOn g A) (hgm : MapsTo g A B) (hgid : ∀ x ∉ O, g x = x)
    (hgK : ∀ x ∈ A, g x ∈ range K → x ∈ range K) (hf : ContinuousOn f (e ⁻¹' O)ᶜ)
    (hfe : ∀ x, e x ∉ O → e' (f x) = e x)
    (hav : ∀ x, e x ∉ O → x ∉ avoid → f x ∉ avoid') :
    BP.HasShadow K B e' avoid' θ θ' := by
  obtain ⟨σ, G, hσ, hG, hσav, hends, hcorner, hGA, hoff⟩ := h
  have hσO : ∀ s ∈ Icc (0 : ℝ) 1, e (σ s) ∉ O := fun s hs hm => hσav s hs (.inr hm)
  have hgK' : ∀ t, g (K t) = K t := fun t =>
    hgid _ fun hm => disjoint_left.1 hK hm (mem_range_self t)
  refine ⟨f ∘ σ, g ∘ G, hf.comp hσ fun s hs => hσO s hs, hgc.comp hG hGA,
    fun s hs => hav _ (hσO s hs) fun hm => hσav s hs (.inl hm), fun s hs => ⟨?_, ?_⟩,
    fun t ht => ⟨?_, ?_⟩, fun p hp => hgm (hGA p hp), fun s hs t ht hm =>
      hoff s hs t ht (hgK _ (hGA _ ⟨Ioo_subset_Icc_self hs, Ico_subset_Icc_self ht⟩) hm)⟩
  · rw [comp_apply, (hends s hs).1, hgid _ (hσO s hs)]
    exact (hfe _ (hσO s hs)).symm
  · rw [comp_apply, (hends s hs).2, hgK']
  · rw [comp_apply, (hcorner t ht).1, hgK']
  · rw [comp_apply, (hcorner t ht).2, hgK']

/-- **Transfer.**  A diagram at a side which agrees with the side of a placed one off an open set
missed by the link is placed for the link, when it agrees with the placed one off that set. -/
theorem LinkPointed.IsPlacedFor.transfer (h : P.IsPlacedFor L comp U e) (hV : IsSide V)
    {Q : LinkPointed k} {e' : Q.D.Surface → M.carrier} (hQ : IsPlaced Q.D L.carrier V e')
    {O : Set M.carrier} (hO : Disjoint O L.carrier)
    (hagree : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, y ∈ V ↔ y ∈ U)
    {f : P.D.Surface → Q.D.Surface} (hm : P.Matches Q f) (hf : ContinuousOn f (e ⁻¹' O)ᶜ)
    (hfe : ∀ x, e x ∉ O → e' (f x) = e x)
    (hlo : ∀ x, e x ∉ O → x ∉ ⋃ j, range (P.D.lower j) → f x ∉ ⋃ j, range (Q.D.lower j))
    (hup : ∀ x, e x ∉ O → x ∉ ⋃ j, range (P.D.upper j) → f x ∉ ⋃ j, range (Q.D.upper j))
    {g g' : M.carrier → M.carrier} (hgc : ContinuousOn g (closure U))
    (hgm : MapsTo g (closure U) (closure V)) (hgid : ∀ x ∉ O, g x = x)
    (hgK : ∀ x ∈ closure U, g x ∈ L.carrier → x ∈ L.carrier)
    (hgc' : ContinuousOn g' Uᶜ) (hgm' : MapsTo g' Uᶜ Vᶜ) (hgid' : ∀ x ∉ O, g' x = x)
    (hgK' : ∀ x ∈ Uᶜ, g' x ∈ L.carrier → x ∈ L.carrier)
    (hl : ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ L.toCircle (comp i) (Circle.exp θ) = e (P.z i) ∧
      L.toCircle (comp i) (Circle.exp θ') = e (P.w i) ∧
      (∀ s ∈ Ioo θ θ', L.toCircle (comp i) (Circle.exp s) ∈ U) ∧
      BP.HasShadow (L.toCircle (comp i)) (closure U ∩ offOthers L (comp i)) e
        ((⋃ j, range (P.D.lower j)) ∪ e ⁻¹' O) θ θ')
    (hu : ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ L.toCircle (comp i) (Circle.exp θ') ∈ e '' range P.z ∧
      L.toCircle (comp i) (Circle.exp θ) = e (P.w i) ∧
      (∀ s ∈ Ioo θ θ', L.toCircle (comp i) (Circle.exp s) ∉ closure U) ∧
      BP.HasShadow (L.toCircle (comp i)) (Uᶜ ∩ offOthers L (comp i)) e
        ((⋃ j, range (P.D.upper j)) ∪ e ⁻¹' O) θ θ') :
    Q.IsPlacedFor L comp V e' := by
  have hcirc : ∀ c, range (L.toCircle c) ⊆ L.carrier := range_toCircle_subset_carrier
  have hLO : ∀ {x}, x ∈ L.carrier → x ∉ O := fun hx hm => disjoint_left.1 hO hm hx
  have hcl : ∀ x ∉ O, (x ∈ closure V ↔ x ∈ closure U) := fun x hx => by
    simp only [mem_closure_iff_frequently]
    exact frequently_congr (hagree x hx)
  have hfr : ∀ x ∉ O, (x ∈ frontier V ↔ x ∈ frontier U) := fun x hx => by
    simp only [frontier_eq_closure_inter_closure, mem_inter_iff, hcl x hx]
    simp only [mem_closure_iff_frequently]
    exact and_congr Iff.rfl (frequently_congr ((hagree x hx).mono fun _ hy => not_congr hy))
  have hV' : ∀ c u, (L.toCircle c u ∈ V ↔ L.toCircle c u ∈ U) ∧
      (L.toCircle c u ∈ closure V ↔ L.toCircle c u ∈ closure U) := fun c u => by
    have hx := hLO (hcirc c (mem_range_self u))
    exact ⟨(hagree _ hx).self_of_nhds, hcl _ hx⟩
  have hmark : ∀ x ∈ range P.w ∪ range P.z, e' (f x) = e x := fun x hx =>
    hfe x (hLO (h.inter_eq.ge (mem_image_of_mem e hx)).1)
  have hw : ∀ i, e' (Q.w i) = e (P.w i) := fun i =>
    (hm i).1 ▸ hmark _ (.inl (mem_range_self i))
  have hz : ∀ i, e' (Q.z i) = e (P.z i) := fun i =>
    (hm i).2 ▸ hmark _ (.inr (mem_range_self i))
  have hwr : e' '' range Q.w = e '' range P.w := by
    rw [← range_comp, ← range_comp]; exact congrArg range (funext hw)
  have hzr : e' '' range Q.z = e '' range P.z := by
    rw [← range_comp, ← range_comp]; exact congrArg range (funext hz)
  have hoffO : ∀ {x c}, g x ∈ range (L.toCircle c) → x ∈ closure U →
      x ∈ range (L.toCircle c) := fun {x c} hx hxU => by
    rwa [hgid x (hLO (hgK x hxU (hcirc c hx)))] at hx
  have hoffO' : ∀ {x c}, g' x ∈ range (L.toCircle c) → x ∈ Uᶜ →
      x ∈ range (L.toCircle c) := fun {x c} hx hxU => by
    rwa [hgid' x (hLO (hgK' x hxU (hcirc c hx)))] at hx
  refine
    { toIsPlaced := hQ
      isSide := hV
      crossesOut := fun i => ?_
      crossesIn := fun i => ?_
      inter_eq := ?_
      z_injective := fun i j hij => h.z_injective (h.isEmbedding.injective ?_)
      lower_arc := fun i => ?_
      upper_arc := fun i => ?_ }
  · obtain ⟨θ, hθ, hev⟩ := h.crossesOut i
    exact ⟨θ, hθ.trans (hw i).symm, hev.mono fun u hu =>
      ⟨fun hc => hu.1 ((hV' _ _).2.1 hc), (hV' _ _).1.2 hu.2⟩⟩
  · obtain ⟨θ, hθ, hev⟩ := h.crossesIn i
    exact ⟨θ, hθ.trans (hz i).symm, hev.mono fun u hu =>
      ⟨(hV' _ _).1.2 hu.1, fun hc => hu.2 ((hV' _ _).2.1 hc)⟩⟩
  · rw [image_union, hwr, hzr, ← image_union, ← h.inter_eq]
    ext x
    exact and_congr_right fun hx => hfr x (hLO hx)
  · rw [← hz i, hij, hz j]
  · obtain ⟨θ, θ', hlt, h0, h1, hin, hsh⟩ := hl i
    exact ⟨θ, θ', hlt, h0.trans (hz i).symm, h1.trans (hw i).symm,
      fun s hs => (hV' _ _).1.2 (hin s hs),
      hasShadow_transfer hsh (hO.mono_right (hcirc _)) (hgc.mono inter_subset_left)
        (fun x hx => ⟨hgm hx.1, fun j hj hc => hx.2 j hj (hoffO hc hx.1)⟩) hgid
        (fun x hx hm => hoffO hm hx.1) hf hfe hlo⟩
  · obtain ⟨θ, θ', hlt, h0, h1, hin, hsh⟩ := hu i
    exact ⟨θ, θ', hlt, hzr ▸ h0, h1.trans (hw i).symm,
      fun s hs hc => hin s hs ((hV' _ _).2.1 hc),
      hasShadow_transfer hsh (hO.mono_right (hcirc _)) (hgc'.mono inter_subset_left)
        (fun x hx => ⟨hgm' hx.1, fun j hj hc => hx.2 j hj (hoffO' hc hx.1)⟩) hgid'
        (fun x hx hm => hoffO' hm hx.1) hf hfe hup⟩

end FloerAnalysis.Link

end
