import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Propagation

/-!
# Rigidity of figures with linked trivalent nodes

Two figures in spheres with the same incidences, at most three bands at a node, any two trivalent
nodes linked, are homeomorphic by a map that carries each band onto the band of the same name,
parameter to parameter up to one flip across.  For nodes of valence two both flips are possible.

Route: the sources regard the circle, theta and tetrahedral figures as known; here it is the
extension theorem of figures with the passage of cyclic orders along linking cycles.

## Main results

* `Canon.ShadowRow.RibbonFigure.exists_homeomorph_of_linked`: rigidity;
* `Canon.ShadowRow.RibbonFigure.exists_homeomorphs_of_le_two`: the two maps when all nodes are
  two-valent.
-/

open Set Metric Relation
open OnePoint MarkedSurface
open scoped ComplexConjugate

noncomputable section

namespace Canon.ShadowRow

theorem bandFlip_comp (s t : Bool) (x : ℝ × ℝ) :
    bandFlip s (bandFlip t x) = bandFlip (xor s t) x := by
  cases s <;> cases t <;> simp [bandFlip]

theorem image_conjIf_closedBall (s : Bool) :
    conjIf s '' closedBall (0 : ℂ) 1 = closedBall 0 1 :=
  Subset.antisymm (image_subset_iff.2 fun _ => conjIf_mem_closedBall.2) fun z hz =>
    ⟨conjIf s z, conjIf_mem_closedBall.2 hz, conjIf_conjIf s z⟩

namespace RibbonFigure

variable {N B : Type*}

/-- The figure or its mirror. -/
def mirrorIf (m : Bool) (F : RibbonFigure ℂ N B) : RibbonFigure ℂ N B := cond m F.mirror F

theorem mirrorIf_ends (m : Bool) (F : RibbonFigure ℂ N B) : (F.mirrorIf m).ends = F.ends := by
  cases m <;> rfl

theorem Positive.mirrorIf {F : RibbonFigure ℂ N B} (hF : F.Positive) (m : Bool) :
    (F.mirrorIf m).Positive := by
  cases m
  · exact hF
  · exact hF.mirror

theorem mirrorIf_band (m : Bool) (F : RibbonFigure ℂ N B) (e : B) (x : ℝ × ℝ) :
    (F.mirrorIf m).band e x = conjIf m (F.band e (bandFlip m x)) := by
  cases m <;> rfl

theorem mirrorIf_node_image (m : Bool) (F : RibbonFigure ℂ N B) (n : N) :
    (F.mirrorIf m).node n '' closedBall 0 1 = conjIf m '' (F.node n '' closedBall 0 1) := by
  cases m
  · exact (image_id' _).symm
  · show (conj ∘ F.node n ∘ conjIf true) '' closedBall 0 1 = _
    rw [image_comp, image_comp, image_conjIf_closedBall]
    rfl

/-- With at most three ends the order at a node is that of one figure or of its mirror. -/
theorem sameOrder_or_mirror [Finite B] {F G : RibbonFigure ℂ N B} (he : G.ends = F.ends) {n : N}
    (h3 : (F.endsAt n).ncard = 3) : F.SameOrder G n ∨ F.SameOrder G.mirror n := by
  obtain ⟨p, q, r, hpq, hpr, hqr, hs⟩ := ncard_eq_three.1 h3
  have hm : ∀ x ∈ ({p, q, r} : Set (B × Bool)), F.ends x.1 x.2 = n := fun x hx => hs.symm.subset hx
  have hp := hm p (by simp)
  have hq := hm q (by simp)
  have hr := hm r (by simp)
  have hmid : ∀ x, G.mirror.endMid x = conj (G.endMid x) := fun x => by
    simpa [endMid] using G.mirror_endPoint x.1 x.2 (a := 0) (by norm_num)
  have hneg : turn (G.mirror.endMid p) (G.mirror.endMid q) (G.mirror.endMid r) =
      -turn (G.endMid p) (G.endMid q) (G.endMid r) := by
    rw [hmid, hmid, hmid, turn_conj]
  have hF := F.turn_endMid_ne_zero hp hq hr hpq hpr hqr
  have hG := G.turn_endMid_ne_zero (n := n) (by rw [he]; exact hp) (by rw [he]; exact hq)
    (by rw [he]; exact hr) hpq hpr hqr
  rcases lt_or_gt_of_ne hF with hF | hF <;> rcases lt_or_gt_of_ne hG with hG | hG
  · exact .inl (sameOrder_of_three hs.subset (iff_of_false (by linarith) (by linarith))
      (iff_of_true hF hG))
  · exact .inr (sameOrder_of_three hs.subset (iff_of_false (by linarith) (by linarith))
      (iff_of_true hF (by linarith)))
  · exact .inr (sameOrder_of_three hs.subset (iff_of_true hF (by linarith))
      (iff_of_false (by linarith) (by linarith)))
  · exact .inl (sameOrder_of_three hs.subset (iff_of_true hF hG)
      (iff_of_false (by linarith) (by linarith)))

/-- Positive versions with the same orders give a homeomorphism of spheres with the flips. -/
theorem exists_sphereHomeomorph_of_sameOrder [Finite N] [Finite B] {F G : RibbonFigure ℂ N B}
    (hF : F.Connected) (n₀ : N) (he : G.ends = F.ends) {τ τ' : N → Bool} {σ σ' : B → Bool}
    (hFp : ((F.turnNodes τ).flip σ).Positive) (hGp : ((G.turnNodes τ').flip σ').Positive)
    (m : Bool)
    (hord : ∀ n, ((F.turnNodes τ).flip σ).SameOrder
      (((G.turnNodes τ').flip σ').mirrorIf m) n) :
    ∃ H : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ n, H '' ((↑) '' (F.node n '' closedBall 0 1)) = (↑) '' (G.node n '' closedBall 0 1)) ∧
      ∀ e, ∀ x ∈ bandDomain,
        H (F.band e x) = (G.band e (bandFlip (xor (xor (σ e) (σ' e)) m) x) : OnePoint ℂ) := by
  set F' := (F.turnNodes τ).flip σ
  set G' := ((G.turnNodes τ').flip σ').mirrorIf m
  have he' : G'.ends = F'.ends := by
    simp only [G', mirrorIf_ends]; exact he
  have hex : ∀ n, ∃ g, F'.IsFit G' n g := fun n =>
    exists_fit hFp (hGp.mirrorIf m) he' (hord n)
  choose g hg using hex
  obtain ⟨H, hHn, hHb⟩ := exists_sphereHomeomorph_of_fits (F := F') hF n₀ he' hg
  let c : ℂ ≃ₜ ℂ :=
    { toFun := conjIf m
      invFun := conjIf m
      left_inv := conjIf_conjIf m
      right_inv := conjIf_conjIf m
      continuous_toFun := continuous_conjIf m
      continuous_invFun := continuous_conjIf m }
  have hcoe : ∀ z : ℂ, c.onePointCongr (z : OnePoint ℂ) = (conjIf m z : OnePoint ℂ) := fun z => rfl
  refine ⟨H.trans c.onePointCongr, fun n => ?_, fun e x hx => ?_⟩
  · have h1 : F.node n '' closedBall 0 1 = F'.node n '' closedBall 0 1 := by
      show _ = (F.node n ∘ conjIf (τ n)) '' _
      rw [image_comp, image_conjIf_closedBall]
    have h2 : G'.node n '' closedBall 0 1 = conjIf m '' (G.node n '' closedBall 0 1) := by
      rw [mirrorIf_node_image]
      show conjIf m '' ((G.node n ∘ conjIf (τ' n)) '' _) = _
      rw [image_comp _ (conjIf (τ' n)), image_conjIf_closedBall]
    have h3 : G.node n '' closedBall 0 1 = conjIf m '' (G'.node n '' closedBall 0 1) := by
      rw [h2, image_image]
      simp
    rw [h1, h3]
    conv_rhs => rw [← (hg n).image]
    simp only [image_image]
    refine image_congr fun z hz => ?_
    show c.onePointCongr (H _) = _
    rw [hHn n z hz, hcoe]
  · have hx' : bandFlip (σ e) x ∈ bandDomain := bandFlip_mem hx
    have h := hHb e _ hx'
    simp only [F', RibbonFigure.flip_band, RibbonFigure.turnNodes_band, Function.comp_apply,
      bandFlip_bandFlip] at h
    rw [Homeomorph.trans_apply, h, hcoe]
    simp only [G', mirrorIf_band, RibbonFigure.flip_band, RibbonFigure.turnNodes_band,
      Function.comp_apply, conjIf_conjIf, bandFlip_comp]
    congr 3
    cases σ e <;> cases σ' e <;> cases m <;> rfl

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- A figure short of the whole sphere drawn in the plane. -/
theorem exists_plane [Finite N] [Finite B] (e : X ≃ₜ OnePoint ℂ) (F : RibbonFigure X N B)
    (hfree : F.support ≠ univ) :
    ∃ (e' : X ≃ₜ OnePoint ℂ) (P : RibbonFigure ℂ N B), P.ends = F.ends ∧
      (∀ n, e' '' (F.node n '' closedBall 0 1) = (↑) '' (P.node n '' closedBall 0 1)) ∧
      ∀ b, ∀ x ∈ bandDomain, e' (F.band b x) = (P.band b x : OnePoint ℂ) := by
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hfree
  obtain ⟨e', he'⟩ := exists_homeomorph_infty e q
  obtain ⟨hc, hi, hval⟩ := continuousOn_injOn_chart e' (S := F.support) fun x hx h =>
    hq (e'.injective (h.trans he'.symm) ▸ hx)
  refine ⟨e', F.map _ hc hi, rfl, fun n => ?_, fun b x hx => ?_⟩
  · simp only [RibbonFigure.map_node, image_image, Function.comp_apply]
    exact image_congr fun z hz => (hval _ (F.node_mem_support hz)).symm
  · exact (hval _ (F.band_mem_support hx)).symm

/-- A homeomorphism of spheres, read between the spaces of two figures drawn in the plane. -/
theorem exists_homeomorph_of_plane {F : RibbonFigure X N B} {G : RibbonFigure X' N B}
    {P P' : RibbonFigure ℂ N B} {e₁ : X ≃ₜ OnePoint ℂ} {e₂ : X' ≃ₜ OnePoint ℂ}
    (h₁n : ∀ n, e₁ '' (F.node n '' closedBall 0 1) = (↑) '' (P.node n '' closedBall 0 1))
    (h₁b : ∀ b, ∀ x ∈ bandDomain, e₁ (F.band b x) = (P.band b x : OnePoint ℂ))
    (h₂n : ∀ n, e₂ '' (G.node n '' closedBall 0 1) = (↑) '' (P'.node n '' closedBall 0 1))
    (h₂b : ∀ b, ∀ x ∈ bandDomain, e₂ (G.band b x) = (P'.band b x : OnePoint ℂ))
    {σ : B → Bool} {H : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hn : ∀ n, H '' ((↑) '' (P.node n '' closedBall 0 1)) = (↑) '' (P'.node n '' closedBall 0 1))
    (hb : ∀ e, ∀ x ∈ bandDomain, H (P.band e x) = (P'.band e (bandFlip (σ e) x) : OnePoint ℂ)) :
    ∃ H : X ≃ₜ X', (∀ n, H '' (F.node n '' closedBall 0 1) = G.node n '' closedBall 0 1) ∧
      ∀ e, ∀ x ∈ bandDomain, H (F.band e x) = G.band e (bandFlip (σ e) x) := by
  refine ⟨(e₁.trans H).trans e₂.symm, fun n => e₂.injective.image_injective ?_,
    fun e x hx => e₂.injective ?_⟩
  · rw [h₂n, ← hn, ← h₁n]
    simp only [image_image]
    refine image_congr fun z _ => ?_
    simp
  · simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, h₁b e x hx, hb e x hx,
      h₂b e _ (bandFlip_mem hx)]

variable [Finite N] [Finite B]

/-- **Rigidity.**  Connected figures with the same incidences and at most three bands at a node,
any two trivalent nodes linked, are homeomorphic keeping nodes and bands, flips across allowed. -/
theorem exists_homeomorph_of_linked (e₁ : X ≃ₜ OnePoint ℂ) (e₂ : X' ≃ₜ OnePoint ℂ)
    (F : RibbonFigure X N B) (G : RibbonFigure X' N B) (hF : F.Connected)
    (hFfree : F.support ≠ univ) (hGfree : G.support ≠ univ) (he : G.ends = F.ends)
    (hval : ∀ n, (F.endsAt n).ncard ≤ 3)
    (hlink : ∀ u v, (F.endsAt u).ncard = 3 → (F.endsAt v).ncard = 3 →
      ReflTransGen F.Linked u v) :
    ∃ (σ : B → Bool) (H : X ≃ₜ X'),
      (∀ n, H '' (F.node n '' closedBall 0 1) = G.node n '' closedBall 0 1) ∧
        ∀ e, ∀ x ∈ bandDomain, H (F.band e x) = G.band e (bandFlip (σ e) x) := by
  obtain ⟨c₁, P, hPe, h₁n, h₁b⟩ := F.exists_plane e₁ hFfree
  obtain ⟨c₂, P', hP'e, h₂n, h₂b⟩ := G.exists_plane e₂ hGfree
  rcases isEmpty_or_nonempty N with hN | ⟨⟨n₀⟩⟩
  · have : IsEmpty B := ⟨fun e => hN.false (F.ends e true)⟩
    exact ⟨fun _ => false, e₁.trans e₂.symm, fun n => hN.elim n, fun e => isEmptyElim e⟩
  have heP : P'.ends = P.ends := by rw [hP'e, hPe, he]
  have hPc : P.Connected := by
    simpa only [RibbonFigure.Connected, hPe] using hF
  obtain ⟨τ, σ, hFp⟩ := P.exists_positive
  obtain ⟨τ', σ', hGp⟩ := P'.exists_positive
  set A := (P.turnNodes τ).flip σ
  set A' := (P'.turnNodes τ').flip σ'
  have hAe : A.ends = F.ends := hPe
  have hA'e : ∀ m, (A'.mirrorIf m).ends = A.ends := fun m => by rw [mirrorIf_ends]; exact heP
  have hat : ∀ n, A.endsAt n = F.endsAt n := fun n => by simp only [endsAt, hAe]
  have hLk : A.Linked = F.Linked := by
    have h₁ : A.AdjAvoiding = F.AdjAvoiding := by
      funext Z v a b; simp only [AdjAvoiding, hAe]
    have h₂ : A.AdjWithin = F.AdjWithin := by
      funext S Q a b; simp only [AdjWithin, hAe]
    funext u v
    simp only [Linked, endsAt, h₁, h₂, hAe]
  obtain ⟨m, hm⟩ : ∃ m, ∀ n, A.SameOrder (A'.mirrorIf m) n := by
    by_cases h : ∃ u, (F.endsAt u).ncard = 3
    · obtain ⟨u, hu⟩ := h
      obtain ⟨m, hm⟩ : ∃ m, A.SameOrder (A'.mirrorIf m) u :=
        (sameOrder_or_mirror (F := A) (G := A') (hA'e false) (by rw [hat]; exact hu)).elim
          (fun h => ⟨false, h⟩)
          fun h => ⟨true, h⟩
      have hprop : ∀ v, ReflTransGen A.Linked u v → A.SameOrder (A'.mirrorIf m) v := fun v hv => by
        induction hv with
        | refl => exact hm
        | tail _ hl ih =>
          exact sameOrder_of_linked hFp (hGp.mirrorIf m) (hA'e m) (by rw [hat]; exact hval _) hl ih
      refine ⟨m, fun n => ?_⟩
      by_cases hn : (F.endsAt n).ncard = 3
      · exact hprop n (by rw [hLk]; exact hlink u n hu hn)
      · exact sameOrder_of_le_two (by rw [hat]; have := hval n; omega)
    · push Not at h
      exact ⟨false, fun n => sameOrder_of_le_two (by
        rw [hat]; have := hval n; have := h n; omega)⟩
  obtain ⟨H, hn, hb⟩ := exists_sphereHomeomorph_of_sameOrder hPc n₀ heP hFp hGp m hm
  exact ⟨_, exists_homeomorph_of_plane h₁n h₁b h₂n h₂b hn hb⟩

/-- **Two-valent figures.**  When no node has three bands both flips occur. -/
theorem exists_homeomorphs_of_le_two (e₁ : X ≃ₜ OnePoint ℂ) (e₂ : X' ≃ₜ OnePoint ℂ)
    (F : RibbonFigure X N B) (G : RibbonFigure X' N B) (hF : F.Connected)
    (hFfree : F.support ≠ univ) (hGfree : G.support ≠ univ) (he : G.ends = F.ends)
    (hval : ∀ n, (F.endsAt n).ncard ≤ 2) :
    ∃ σ : B → Bool, ∀ m : Bool, ∃ H : X ≃ₜ X',
      (∀ n, H '' (F.node n '' closedBall 0 1) = G.node n '' closedBall 0 1) ∧
        ∀ e, ∀ x ∈ bandDomain, H (F.band e x) = G.band e (bandFlip (xor (σ e) m) x) := by
  obtain ⟨c₁, P, hPe, h₁n, h₁b⟩ := F.exists_plane e₁ hFfree
  obtain ⟨c₂, P', hP'e, h₂n, h₂b⟩ := G.exists_plane e₂ hGfree
  rcases isEmpty_or_nonempty N with hN | ⟨⟨n₀⟩⟩
  · have : IsEmpty B := ⟨fun e => hN.false (F.ends e true)⟩
    exact ⟨fun _ => false, fun _ => ⟨e₁.trans e₂.symm, fun n => hN.elim n, fun e => isEmptyElim e⟩⟩
  have heP : P'.ends = P.ends := by rw [hP'e, hPe, he]
  have hPc : P.Connected := by
    simpa only [RibbonFigure.Connected, hPe] using hF
  obtain ⟨τ, σ, hFp⟩ := P.exists_positive
  obtain ⟨τ', σ', hGp⟩ := P'.exists_positive
  refine ⟨fun e => xor (σ e) (σ' e), fun m => ?_⟩
  obtain ⟨H, hn, hb⟩ := exists_sphereHomeomorph_of_sameOrder hPc n₀ heP hFp hGp m fun n =>
    sameOrder_of_le_two (by
      rw [show ((P.turnNodes τ).flip σ).endsAt n = F.endsAt n by
        simp only [endsAt, RibbonFigure.flip_ends, RibbonFigure.turnNodes_ends, hPe]]
      exact hval n)
  exact exists_homeomorph_of_plane h₁n h₁b h₂n h₂b hn hb

end RibbonFigure

end Canon.ShadowRow

end
