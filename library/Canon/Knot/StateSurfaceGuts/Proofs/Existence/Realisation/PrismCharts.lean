/-
The charts of the blocks of regions with two faces.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Shells

/-!
# Prism charts

Between the two discs of a region with two faces stand squares: the sections of its members and
the squares over their gaps, each from the one face to the other.  They meet in whole lines over
the gaps and close up to a band, so their lower sides fill the rim of the lower disc, and a ball
on the shell of the region is the product of that disc with the interval, with these lines kept.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_prismChart_of_shell`
-/

open Set Metric Topology BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {M : Mating D} {W : WallFamily M}

/-- The vertical line over a gap, from the end `r` of the gap to the other. -/
private def gapLine (g : D.memberGaps) (r : Bool) (v : I) : X :=
  D.side g.1.1.1 g.1.1.2 (D.gapPiece g.1.2.1 g.1.2.2 (turn r v))

/-- The square over a gap, turned to start at the end `r` of the gap. -/
private def turnedLink (L : Links W) (g : D.memberGaps) (r : Bool) : C(I × I, X) :=
  ⟨fun p => L.link g (p.1, turn r p.2),
    (L.link g).continuous.comp (continuous_fst.prodMk ((continuous_turn r).comp continuous_snd))⟩

/-- A square between the discs of the faces `F` and `G` of the region `Φ` in its shell, that
meets `P` in its two other sides only. -/
private structure IsBetween (L : Links W) (Φ : Set (Set X)) (F G : Set X) (Q : C(I × I, X)) :
    Prop where
  injective : Function.Injective Q
  mem_shell : range Q ⊆ regionShell L Φ
  mem_iff : ∀ p, Q p ∈ P ↔ p.2 = 0 ∨ p.2 = 1
  bot : ∀ a, Q (a, 0) ∈ M.hull Φ F '' {z | ‖(z : ℂ)‖ = 1}
  top : ∀ a, Q (a, 1) ∈ M.hull Φ G '' {z | ‖(z : ℂ)‖ = 1}

/-- The square of a member between the two faces of its region. -/
private theorem exists_memberSquare (hD : D.IsPrime) (L : Links W) {Φ : Set (Set X)}
    (h2 : Φ.ncard = 2) {F G : Set X} (hpair : Φ = {F, G})
    {w : Fin m × Bool} {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1)
    (hf : D.cellFaces w.2 V = Φ) {sq : C(I × I, closedBall (0 : ℂ) 1)}
    (hsq : D.IsSquareChart w.1 V sq) :
    ∃ (Q : C(I × I, X)) (r : Bool), IsBetween L Φ F G Q ∧
      (∀ a u, Q (a, u) = D.side w.1 w.2 (sq (a, turn r u))) ∧
      range Q = D.side w.1 w.2 '' ((↑) ⁻¹' D.cellSection w.1 V 0) ∧
      (∀ g : D.memberGaps, g.1.1 = w → g.1.2.1 = V → ∀ e, D.linkFace g e = F →
        ∃ a, (a = 0 ∨ a = 1) ∧ ∀ v, Q (a, v) = gapLine g e v) ∧
      ∀ b, ∃ (g : D.memberGaps) (e : Bool), g.1.1 = w ∧ g.1.2.1 = V ∧ D.linkFace g e = F ∧
        ∀ v, Q (endPoint b, v) = gapLine g e v := by
  obtain ⟨hse, hsr, hsi, s, hs, hl, hr, hb, ht⟩ := hsq
  set y := D.cellNext V s
  obtain ⟨hy, hys, -⟩ := cellNext_spec hD hV.1 s
  have hcard : V.ncard = 2 := by rw [← ncard_cellFaces hD hV.1 w.2, hf, h2]
  have hVe : ∀ x ∈ V, x = s ∨ x = y := fun x hx => by
    rw [← eq_of_subset_of_ncard_le (pair_subset hs hy)
      (by rw [ncard_pair hys.symm, hcard]) (toFinite _)] at hx
    exact hx
  have hyy : D.cellNext V y = s :=
    (hVe _ (cellNext_spec hD hV.1 y).1).resolve_right (cellNext_spec hD hV.1 y).2.1
  have hmem : ∀ x ∈ V, D.edgeFace x.1 w.2 x.2 = F ∨ D.edgeFace x.1 w.2 x.2 = G := fun x hx => by
    have h : D.edgeFace x.1 w.2 x.2 ∈ Φ := hf ▸ ⟨x, hx, rfl⟩
    rw [hpair] at h
    exact h
  have hne : D.edgeFace s.1 w.2 s.2 ≠ D.edgeFace y.1 w.2 y.2 := fun h =>
    hys (eq_of_edgeFace_eq hD hV.1 hs hy h).symm
  -- the turn that puts the edge in `F` at the bottom
  obtain ⟨r, hF, hG⟩ : ∃ r : Bool, D.edgeFace (bif r then y else s).1 w.2 (bif r then y else s).2 =
      F ∧ D.edgeFace (bif r then s else y).1 w.2 (bif r then s else y).2 = G := by
    rcases hmem s hs with h | h <;> rcases hmem y hy with h' | h'
    exacts [absurd (h.trans h'.symm) hne, ⟨false, h, h'⟩, ⟨true, h', h⟩,
      absurd (h.trans h'.symm) hne]
  have hmemr : (bif r then y else s) ∈ V := by cases r; exacts [hs, hy]
  let Q : C(I × I, X) := ⟨fun p => D.side w.1 w.2 (sq (p.1, turn r p.2)),
    (continuous_side _ _).comp (sq.continuous.comp
      (continuous_fst.prodMk ((continuous_turn r).comp continuous_snd)))⟩
  have hQ : ∀ a u, Q (a, u) = D.side w.1 w.2 (sq (a, turn r u)) := fun a u => rfl
  have hQr : range Q = D.side w.1 w.2 '' ((↑) ⁻¹' D.cellSection w.1 V 0) := by
    rw [← hsr, ← range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun p => mem_range_self _) ?_
    rintro _ ⟨⟨a, u⟩, rfl⟩
    exact ⟨(a, turn r u), by rw [hQ, turn_xor, Bool.xor_self]; rfl⟩
  -- the edges are the horizontal sides
  have hedge : ∀ (c : Bool) (a : I), ∃ u, sq (a, endPoint c) =
      D.edgeInterval V (bif c then y else s) u := fun c a => by
    cases c
    exacts [⟨a, hb a⟩, ⟨unitInterval.symm a, ht a⟩]
  have hrim : ∀ (c : Bool) (a : I) (H : Set X),
      D.edgeFace (bif c then y else s).1 w.2 (bif c then y else s).2 = H →
      D.side w.1 w.2 (sq (a, endPoint c)) ∈ M.hull Φ H '' {z | ‖(z : ℂ)‖ = 1} := by
    rintro c a H rfl
    obtain ⟨u, hu⟩ := hedge c a
    rw [hu, ← hf]
    exact side_edgeInterval_mem_hull hD M hV (by cases c <;> assumption) u
  have hlines : ∀ g : D.memberGaps, g.1.1 = w → g.1.2.1 = V → ∀ e, D.linkFace g e = F →
      ∃ a, (a = 0 ∨ a = 1) ∧ ∀ v, Q (a, v) = gapLine g e v := by
    rintro ⟨⟨w', V', x⟩, hV', hx⟩ rfl rfl e he
    have hFe : D.linkEdge ⟨(w', V', x), hV', hx⟩ e = bif r then y else s :=
      eq_of_edgeFace_eq hD hV.1 (linkEdge_mem hD ⟨(w', V', x), hV', hx⟩ e) hmemr
        (he.trans hF.symm)
    rcases hVe x hx with hxs | hxy
    · subst x
      obtain rfl : e = r := by
        cases e <;> cases r
        exacts [rfl, absurd hFe.symm hys, absurd hFe hys, rfl]
      exact ⟨1, Or.inr rfl, fun v => congrArg (D.side _ _) (hr _)⟩
    · obtain rfl : x = D.cellNext V' s := hxy
      obtain rfl : e = !r := by
        cases e <;> cases r
        exacts [absurd hFe hys, rfl, rfl, absurd (hyy.symm.trans hFe) hys.symm]
      refine ⟨0, Or.inl rfl, fun v => ?_⟩
      show D.side _ _ (sq (0, turn r v)) = _
      rw [hl, gapLine]
      cases r <;> simp [turn, y]
  refine ⟨Q, r, ⟨?_, ?_, ?_, ?_, ?_⟩, hQ, hQr, hlines, ?_⟩
  · rintro ⟨a, u⟩ ⟨a', u'⟩ h
    obtain ⟨rfl, hu⟩ := Prod.mk.inj (hse.injective (side_inj h).2)
    exact Prod.ext rfl (turn_injective r hu)
  · rw [hQr]
    rintro _ ⟨z, hz, rfl⟩
    exact Or.inl (Or.inl ⟨w, V, z, hV, hf, hz, rfl⟩)
  · intro p
    show D.slab w.1 (sq (p.1, turn r p.2), height w.2) ∈ P ↔ _
    rw [D.slab_mem_iff, ← turn_eq_end_iff r]
    exact hsi _
  · intro a
    rw [hQ, show (0 : I) = endPoint false from rfl, turn_endPoint, Bool.xor_false]
    exact hrim r a F hF
  · intro a
    rw [hQ, show (1 : I) = endPoint true from rfl, turn_endPoint, Bool.xor_true]
    refine hrim (!r) a G ?_
    cases r <;> exact hG
  · intro b
    cases b
    · refine ⟨⟨(w, V, y), hV, hy⟩, !r, rfl, rfl, ?_, fun v => ?_⟩
      · cases r
        · show D.edgeFace (D.cellNext V y).1 w.2 (D.cellNext V y).2 = F
          rwa [hyy]
        · exact hF
      · show D.side _ _ (sq (0, turn r v)) = _
        rw [hl, gapLine]
        cases r <;> simp [turn, y]
    · refine ⟨⟨(w, V, s), hV, hs⟩, r, rfl, rfl, ?_, fun v => congrArg (D.side _ _) (hr _)⟩
      cases r <;> exact hF

/-- The square over a gap between the two faces of its region, turned to start in the face `F`. -/
private theorem isBetween_turnedLink (hD : D.IsPrime) (L : Links W) {Φ : Set (Set X)}
    {F G : Set X} (hpair : Φ = {F, G}) {g : D.memberGaps}
    (hg : D.cellFaces g.1.1.2 g.1.2.1 = Φ) {r : Bool} (hr : D.linkFace g r = F) :
    IsBetween L Φ F G (turnedLink L g r) := by
  have hG : D.linkFace g (!r) = G := by
    have h : D.linkFace g (!r) ∈ Φ := hg ▸ linkFace_mem hD g _
    rw [hpair] at h
    exact h.resolve_left fun e => Bool.not_eq_self r |>.1 (linkFace_inj hD g (e.trans hr.symm))
  refine ⟨fun p q h => ?_, ?_, fun p => ?_, fun a => ?_, fun a => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (L.injective_link g h)
    exact Prod.ext h1 (turn_injective r h2)
  · rintro _ ⟨p, rfl⟩
    exact Or.inr (mem_iUnion₂.2 ⟨g, hg, mem_range_self _⟩)
  · show L.link g _ ∈ P ↔ _
    rw [L.link_mem_iff, turn_eq_end_iff]
  · show L.link g (a, turn r (endPoint false)) ∈ _
    rw [turn_endPoint, Bool.xor_false, ← hr, ← hg]
    exact L.link_mem_hull hD g r a
  · show L.link g (a, turn r (endPoint true)) ∈ _
    rw [turn_endPoint, Bool.xor_true, ← hG, ← hg]
    exact L.link_mem_hull hD g (!r) a

/-- **The prism of a region with two faces.**  A ball on the shell of such a region is a product,
in which the lines of the sections of the members are kept. -/
theorem exists_prismChart_of_shell (hX : IsPared P) (hD : D.IsPrime) (L : Links W)
    {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions) (h2 : Φ.ncard = 2)
    {square : Set (Σ i, Fin (D.sides i)) → C(I × I, closedBall (0 : ℂ) 1)}
    (hsq : ∀ i V, V ∈ D.cellsOn i → V.ncard = 2 → D.IsSquareChart i V (square V))
    {K : Set X} (hK : IsBallPair (ℂ × ℝ) K (D.cutSphere ∪ middles W))
    (hKS : regionShell L Φ ⊆ K) :
    ∃ H : closedBall (0 : ℂ) 1 × I → X, IsEmbedding H ∧ range H = K ∧
      K ∩ (D.cutSphere ∪ middles W) ⊆ regionShell L Φ ∧
      (∀ p, H p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      ∀ (w : Fin m × Bool) (V : Set (Σ i, Fin (D.sides i))) (z : closedBall (0 : ℂ) 1) (u : I),
        V ∈ D.cellsOn w.1 → D.cellFaces w.2 V = Φ → H (z, u) ∈ range (D.side w.1 w.2) →
          ∃ a r, ∀ u', H (z, u') = D.side w.1 w.2 (square V (a, turn r u')) := by
  classical
  have := hX.t2Space
  obtain ⟨F, G, hFG, hpair⟩ := ncard_eq_two.1 h2
  have hF : F ∈ Φ := hpair ▸ mem_insert _ _
  have hG : G ∈ Φ := hpair ▸ mem_insert_of_mem _ rfl
  obtain ⟨heF, hFsub⟩ := M.isEmbedding_hull hΦ hF
  obtain ⟨heG, hGsub⟩ := M.isEmbedding_hull hΦ hG
  have hface : ∀ H ∈ Φ, H ⊆ P ∧ ∃ x, H = connectedComponentIn (P ∩ D.cut) x := by
    obtain ⟨w₀, V₀, -, rfl⟩ := hΦ
    rintro H ⟨y, -, rfl⟩
    exact ⟨fun x hx => (connectedComponentIn_subset _ _ hx).1, _, rfl⟩
  have hdisj : Disjoint F G := by
    obtain ⟨x, rfl⟩ := (hface F hF).2
    obtain ⟨y, rfl⟩ := (hface G hG).2
    exact disjoint_left.2 fun z hz hz' =>
      hFG ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  -- the squares of the members, the squares over the gaps
  let Mem := {v : (Fin m × Bool) × Set (Σ i, Fin (D.sides i)) //
    v.2 ∈ D.cellsOn v.1.1 ∧ D.cellFaces v.1.2 v.2 = Φ}
  have hmsq : ∀ v : Mem, D.IsSquareChart v.1.1.1 v.1.2 (square v.1.2) := fun v =>
    hsq _ _ v.2.1 (by rw [← ncard_cellFaces hD v.2.1.1 v.1.1.2, v.2.2, h2])
  choose Q rQ hQ hQsq hQr hQline hQend using fun v : Mem =>
    exists_memberSquare hD L h2 hpair v.2.1 v.2.2 (hmsq v)
  let Gap := {g : D.memberGaps // D.cellFaces g.1.1.2 g.1.2.1 = Φ}
  have hturn : ∀ g : Gap, ∃ r, D.linkFace g.1 r = F := fun g => by
    have hmem : ∀ e, D.linkFace g.1 e = F ∨ D.linkFace g.1 e = G := fun e => by
      have h := linkFace_mem hD g.1 e
      rw [g.2] at h
      exact (Set.ext_iff.1 hpair _).1 h
    rcases hmem false with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, (hmem true).resolve_right fun h' =>
        Bool.false_ne_true (linkFace_inj hD g.1 (h.trans h'.symm))⟩
  let Lnk := range fun g : Gap => range (L.link g.1)
  choose rep hrep using fun R : Lnk => R.2
  choose rL hrL using fun R : Lnk => hturn (rep R)
  let Λ : Mem ⊕ Lnk → C(I × I, X) := Sum.elim Q fun R => turnedLink L (rep R).1 (rL R)
  have hΛ : ∀ k, IsBetween L Φ F G (Λ k) := fun k => match k with
    | .inl v => hQ v
    | .inr R => isBetween_turnedLink hD L hpair (rep R).2 (hrL R)
  have hzero : ∀ {k p}, Λ k p ∈ F → p.2 = 0 := fun {k p} h => by
    refine (((hΛ k).mem_iff p).1 ((hface F hF).1 h)).resolve_right fun e => ?_
    obtain ⟨a, u⟩ := p
    obtain rfl : u = 1 := e
    obtain ⟨z, -, hz⟩ := (hΛ k).top a
    exact disjoint_left.1 hdisj h (hz ▸ hGsub (mem_range_self z))
  have hone : ∀ {k p}, Λ k p ∈ G → p.2 = 1 := fun {k p} h => by
    refine (((hΛ k).mem_iff p).1 ((hface G hG).1 h)).resolve_left fun e => ?_
    obtain ⟨a, u⟩ := p
    obtain rfl : u = 0 := e
    obtain ⟨z, -, hz⟩ := (hΛ k).bot a
    exact disjoint_left.1 hdisj (hz ▸ hFsub (mem_range_self z)) h
  -- the member on the side of a point
  have hside : ∀ (v : Mem) {z : closedBall (0 : ℂ) 1},
      D.side v.1.1.1 v.1.1.2 z ∈ regionShell L Φ → D.side v.1.1.1 v.1.1.2 z ∈ range (Q v) := by
    intro v z h
    obtain ⟨V', hV', hf', hz⟩ := side_mem_memberSet_iff.1
      ((side_mem_regionShell_iff hD L hΦ).1 h)
    obtain rfl := eq_of_cellFaces_eq hD hV' v.2.1 (hf'.trans v.2.2.symm)
    rw [hQr]
    exact ⟨z, hz, rfl⟩
  -- the vertical ends of the squares over the gaps are on members
  have hlink : ∀ (g : D.memberGaps) (r : Bool), D.cellFaces g.1.1.2 g.1.2.1 = Φ →
      D.linkFace g r = F → ∀ b, ∃ (v : Mem) (a : I), (a = 0 ∨ a = 1) ∧
        ∀ u, Q v (a, u) = L.link g (endPoint b, turn r u) := by
    intro g r hg hr b
    have key : ∀ (g : D.memberGaps) (e : Bool), D.cellFaces g.1.1.2 g.1.2.1 = Φ →
        D.linkFace g e = F → ∃ (v : Mem) (a : I), (a = 0 ∨ a = 1) ∧
          ∀ u, Q v (a, u) = gapLine g e u := fun g e hg he =>
      ⟨⟨(g.1.1, g.1.2.1), g.2.1, hg⟩, hQline _ g rfl rfl e he⟩
    cases b
    · obtain ⟨v, a, ha, h⟩ := key g r hg hr
      exact ⟨v, a, ha, fun u => (h u).trans (L.link_zero g _).symm⟩
    · obtain ⟨v, a, ha, h⟩ := key (L.opp g) (xor (L.flip g) r) ((L.region_opp g).trans hg)
        ((L.linkFace_opp hD g r).trans hr)
      refine ⟨v, a, ha, fun u => (h u).trans ?_⟩
      rw [show endPoint true = (1 : I) from rfl, L.link_one, turn_xor]
      rfl
  have hmixed : ∀ (v : Mem) (R : Lnk) p q, Λ (.inl v) p = Λ (.inr R) q →
      (p.1 = 0 ∨ p.1 = 1) ∧ (q.1 = 0 ∨ q.1 = 1) ∧ q.2 = p.2 ∧
        ∀ u, Λ (.inr R) (q.1, u) = Λ (.inl v) (p.1, u) := by
    rintro v R ⟨a, u⟩ ⟨c, u'⟩ h
    change Q v (a, u) = L.link (rep R).1 (c, turn (rL R) u') at h
    obtain ⟨b, rfl⟩ : ∃ b, c = endPoint b := by
      rcases L.side_mem_link (rep R).1 _ ⟨_, _, _, h.symm.trans (hQsq v a u)⟩ with e | e
      exacts [⟨false, e⟩, ⟨true, e⟩]
    obtain ⟨v', a', ha', hv'⟩ := hlink _ (rL R) (rep R).2 (hrL R) b
    have h' : Q v (a, u) = Q v' (a', u') := h.trans (hv' u').symm
    obtain rfl : v = v' := by
      have h'' := h'
      rw [hQsq, hQsq] at h''
      obtain ⟨hw, hz⟩ := side_inj h''
      have hs₁ : square v.1.2 (a, turn (rQ v) u) ∈
          (↑) ⁻¹' D.cellSection v.1.1.1 v.1.2 0 := (hmsq v).2.1 ▸ mem_range_self _
      have hs₂ : square v'.1.2 (a', turn (rQ v') u') ∈
          (↑) ⁻¹' D.cellSection v'.1.1.1 v'.1.2 0 := (hmsq v').2.1 ▸ mem_range_self _
      obtain ⟨⟨w, V⟩, hV, hf⟩ := v
      obtain ⟨⟨w', V'⟩, hV', hf'⟩ := v'
      obtain rfl : w = w' := hw
      obtain rfl := eq_of_mem_cellSection hX hD hV hV' (by simp) (by simp) hs₁ (hz ▸ hs₂)
      rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hQ v).injective h')
    refine ⟨ha', ?_, rfl, fun u => (hv' u).symm⟩
    cases b
    exacts [Or.inl rfl, Or.inr rfl]
  have hmeet : ∀ i j p p', Λ i p = Λ j p' → (i = j ∧ p = p') ∨
      ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1) ∧ p'.2 = p.2 ∧
        ∀ u, Λ j (p'.1, u) = Λ i (p.1, u)) := by
    intro i j p p' h
    by_cases hij : i = j
    · subst hij
      exact Or.inl ⟨rfl, (hΛ i).injective h⟩
    rcases i with v | R <;> rcases j with v' | R'
    · refine absurd ?_ hij
      obtain ⟨a, u⟩ := p
      obtain ⟨a', u'⟩ := p'
      change Q v (a, u) = Q v' (a', u') at h
      rw [hQsq, hQsq] at h
      obtain ⟨hw, hz⟩ := side_inj h
      have hs₁ : square v.1.2 (a, turn (rQ v) u) ∈
          (↑) ⁻¹' D.cellSection v.1.1.1 v.1.2 0 := (hmsq v).2.1 ▸ mem_range_self _
      have hs₂ : square v'.1.2 (a', turn (rQ v') u') ∈
          (↑) ⁻¹' D.cellSection v'.1.1.1 v'.1.2 0 := (hmsq v').2.1 ▸ mem_range_self _
      obtain ⟨⟨w, V⟩, hV, hf⟩ := v
      obtain ⟨⟨w', V'⟩, hV', hf'⟩ := v'
      obtain rfl : w = w' := hw
      obtain rfl := eq_of_mem_cellSection hX hD hV hV' (by simp) (by simp) hs₁ (hz ▸ hs₂)
      rfl
    · exact Or.inr (hmixed v R' p p' h)
    · obtain ⟨h1, h2, h3, h4⟩ := hmixed v' R p' p h.symm
      exact Or.inr ⟨h2, h1, h3.symm, fun u => (h4 u).symm⟩
    · refine absurd ?_ hij
      have hx : L.link (rep R).1 (p.1, turn (rL R) p.2) ∈ range (L.link (rep R).1) ∩
          range (L.link (rep R').1) := ⟨mem_range_self _, _, h.symm⟩
      have he : range (L.link (rep R).1) = range (L.link (rep R').1) := by
        by_contra hne
        refine disjoint_left.1 (L.disjoint_link (rep R).1 (rep R').1 (fun e => hne (by rw [e]))
          fun e => hne ?_) hx.1 hx.2
        rw [e]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨a, u⟩, rfl⟩
          exact ⟨(unitInterval.symm a, turn (L.flip (rep R).1) u), by
            rw [L.link_opp, unitInterval.symm_symm, turn_xor, Bool.xor_self]; rfl⟩
        · rintro _ ⟨⟨a, u⟩, rfl⟩
          exact ⟨_, (L.link_opp _ a u).symm⟩
      exact congrArg Sum.inr (Subtype.ext ((hrep R).symm.trans (he.trans (hrep R'))))
  have hnext : ∀ i b, ∃ j b', j ≠ i ∧ ∀ u, Λ j (endPoint b', u) = Λ i (endPoint b, u) := by
    rintro (v | R) b
    · obtain ⟨g, e, hw, hV, he, hline⟩ := hQend v b
      have hg : D.cellFaces g.1.1.2 g.1.2.1 = Φ := by rw [hw, hV, v.2.2]
      let R : Lnk := ⟨range (L.link g), ⟨g, hg⟩, rfl⟩
      obtain ⟨⟨c, u₀⟩, hc⟩ := (hrep R).symm.subset (mem_range_self ((0 : I), turn e 0))
      have h0 : Λ (.inl v) (endPoint b, 0) = Λ (.inr R) (c, turn (rL R) u₀) := by
        show Q v (endPoint b, 0) = L.link _ (c, turn (rL R) (turn (rL R) u₀))
        rw [turn_xor, Bool.xor_self, hline, gapLine, ← L.link_zero, ← hc]
        rfl
      obtain ⟨-, hc', -, hlines⟩ := hmixed v R _ _ h0
      obtain ⟨b', rfl⟩ : ∃ b', c = endPoint b' := by
        rcases hc' with h | h
        exacts [⟨false, h⟩, ⟨true, h⟩]
      exact ⟨.inr R, b', Sum.inr_ne_inl, hlines⟩
    · obtain ⟨v, a, ha, h⟩ := hlink _ (rL R) (rep R).2 (hrL R) b
      obtain ⟨b', rfl⟩ : ∃ b', a = endPoint b' := by
        rcases ha with h | h
        exacts [⟨false, h⟩, ⟨true, h⟩]
      exact ⟨.inl v, b', Sum.inl_ne_inr, h⟩
  have : Nonempty (Mem ⊕ Lnk) := by
    obtain ⟨w, V, hV, hf⟩ := hΦ
    exact ⟨.inl ⟨(w, V), hV, hf⟩⟩
  -- the band fills the rim of the lower disc
  obtain ⟨β, hβi, hβ⟩ := exists_band_of_squares Λ (fun i => (hΛ i).injective) hmeet hnext
  have hrim : M.hull Φ F '' {z | ‖(z : ℂ)‖ = 1} = ⋃ k, range fun a => Λ k (a, 0) := by
    refine Subset.antisymm ?_ (iUnion_subset fun k => range_subset_iff.2 (hΛ k).bot)
    obtain ⟨-, -, -, -, -, hr⟩ := exists_disc_of_rim heF (γ := fun z => β (z, 0))
      (β.continuous.comp (continuous_id.prodMk continuous_const))
      (fun z z' h => (Prod.mk.inj (hβi h)).1) fun z => by
        obtain ⟨i, θ, θ', -, -, ⟨a, rfl⟩, h⟩ := hβ z
        exact (h a 0).symm ▸ (hΛ i).bot a
    rw [← hr]
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, θ, θ', -, -, ⟨a, rfl⟩, h⟩ := hβ z
    exact mem_iUnion.2 ⟨i, a, (h a 0).symm⟩
  have hmeet' : ∀ k l p q, Λ k p = Λ l q → p.2 = q.2 ∧ ∀ u, Λ k (p.1, u) = Λ l (q.1, u) := by
    intro k l p q h
    rcases hmeet k l p q h with ⟨rfl, rfl⟩ | ⟨-, -, h1, h2⟩
    exacts [⟨rfl, fun _ => rfl⟩, ⟨h1.symm, fun u => (h2 u).symm⟩]
  obtain ⟨e₁, he₁, he₁r, he₁Λ, he₁rim⟩ :=
    exists_top_of_squares heF heG Λ hrim hmeet' fun k a => (hΛ k).top a
  have hT := regionShell_subset hX L hΦ
  have hsub : ∀ H ∈ Φ, range (M.hull Φ H) ⊆ regionShell L Φ := fun H hH x hx =>
    Or.inl (Or.inr (mem_iUnion₂.2 ⟨H, hH, hx⟩))
  obtain ⟨H, hH, hHr, hH0, hH1, hHs, hHT, hKT⟩ := exists_blockChart_of_squares hK heF he₁
    (fun x hx => ⟨hKS (hsub F hF hx), (hT (hsub F hF hx)).2⟩)
    (he₁r ▸ fun x hx => ⟨hKS (hsub G hG hx), (hT (hsub G hG hx)).2⟩)
    (he₁r ▸ hdisj.mono hFsub hGsub) Λ hrim
    (fun k a a' h => congrArg Prod.fst ((hΛ k).injective h))
    (fun k x hx => ⟨hKS ((hΛ k).mem_shell hx), (hT ((hΛ k).mem_shell hx)).2⟩)
    he₁Λ hmeet' (fun k p h => hzero (hFsub h)) (fun k p h => hone (hGsub (he₁r ▸ h)))
  have hshell : K ∩ (D.cutSphere ∪ middles W) ⊆ regionShell L Φ := by
    rw [hKT, he₁r]
    exact union_subset (union_subset (hsub F hF) (hsub G hG))
      (iUnion_subset fun k => (hΛ k).mem_shell)
  have hΛH : ∀ (z : closedBall (0 : ℂ) 1) (u : I), ‖(z : ℂ)‖ = 1 →
      ∃ k a, ∀ u, H (z, u) = Λ k (a, u) := fun z u hz => by
    obtain ⟨k, a, h⟩ := mem_iUnion.1 (hrim.subset ⟨z, hz, rfl⟩)
    exact ⟨k, a, fun u => hHs k a z u h.symm⟩
  refine ⟨H, hH, hHr, hshell, fun ⟨z, u⟩ => ⟨fun hP => ?_, ?_⟩, fun w V z u hV hf hm => ?_⟩
  · rcases (hHT (z, u)).1 (Or.inl (Or.inr (hX.subset_boundary hP))) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨k, a, h'⟩ := hΛH z u h
      exact ((hΛ k).mem_iff (a, u)).1 (h' u ▸ hP)
  · rintro (h | h) <;> obtain rfl : u = _ := h
    · rw [hH0]
      exact (hface F hF).1 (hFsub (mem_range_self z))
    · rw [hH1]
      exact (hface G hG).1 (hGsub (he₁r ▸ mem_range_self z))
  · let v : Mem := ⟨(w, V), hV, hf⟩
    obtain ⟨y, hy⟩ := hm
    have hT' : H (z, u) ∈ D.cutSphere ∪ middles W :=
      hy ▸ Or.inl (Or.inl (mem_iUnion₂.2 ⟨_, _, mem_range_self y⟩))
    obtain ⟨p, hp⟩ : H (z, u) ∈ range (Q v) := by
      rw [← hy]
      refine hside v ?_
      rw [show D.side v.1.1.1 v.1.1.2 y = H (z, u) from hy]
      exact hshell ⟨hHr ▸ mem_range_self _, hT'⟩
    have hz : ‖(z : ℂ)‖ = 1 := by
      rcases (hHT (z, u)).1 hT' with h | h | h
      · obtain rfl : u = 0 := h
        rw [hH0] at hp
        obtain ⟨a, u'⟩ := p
        obtain rfl : u' = 0 :=
          hzero (k := .inl v) (p := (a, u')) (hp ▸ hFsub (mem_range_self z))
        obtain ⟨z', hz', he⟩ := (hQ v).bot a
        exact heF.injective (hp.symm.trans he.symm).symm ▸ hz'
      · obtain rfl : u = 1 := h
        rw [hH1] at hp
        obtain ⟨a, u'⟩ := p
        obtain rfl : u' = 1 :=
          hone (k := .inl v) (p := (a, u')) (hp ▸ hGsub (he₁r ▸ mem_range_self z))
        exact (he₁rim z).1 (hp ▸ (hQ v).top a)
      · exact h
    obtain ⟨k, a, hk⟩ := hΛH z u hz
    have hkv : Λ (.inl v) p = Λ k (a, u) := hp.trans (hk u)
    exact ⟨p.1, rQ v, fun u' => by
      rw [hk u', ← (hmeet' _ _ _ _ hkv).2 u']
      exact hQsq v p.1 u'⟩

end SkeinStructure.Guts.DiscSystem

end
