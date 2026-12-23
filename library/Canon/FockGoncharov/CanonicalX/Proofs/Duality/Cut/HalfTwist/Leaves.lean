import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Branch
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Walks
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Petal

/-!
# The half twist at a leaf

Two flips at the edge above a loop and at the loop, or three flips at the edge above a band and
at its two edges, move the leaf to the other side of the branch next to it. The graph they give
is the old one with the two children exchanged and with renamed edges, and on balanced vectors
they act as this renaming.

## Main definitions

* `HasHalfTwist`: some flips exchange two children up to a renaming of the edges.

## Main results

* `hasHalfTwist_loop`, `hasHalfTwist_band`: the half twist at a leaf.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph
open Reversal (eq_or_eq_otherEnd)

variable {E : Type*} [DecidableEq E]

/-- Some flips exchange the children `p₁`, `p₂` at the head of `d` up to a renaming of the edges
of the branch `t` at `p₁` and of the edge of `p₁`, and act as this renaming on the balanced
vectors whose value above `t` is the larger of the values on the two other edges. -/
def HasHalfTwist (Γ : TrivalentRibbonGraph E) (d p₁ p₂ : E × Bool) (t : Branch E) : Prop :=
  ∃ (w : List E) (ρ : Equiv.Perm (E × Bool)) (σ : Equiv.Perm E), (∀ x, (ρ x).1 = σ x.1) ∧
    (∀ x : E × Bool, x.1 ∉ p₁.1 :: t.edges → ρ x = x) ∧
    flips Γ w = Γ.conj (ρ * Equiv.swap p₁ p₂) ∧
    ∀ v : E → ℤ, v p₁.1 = max (v d.1) (v p₂.1) → t.Balanced v p₁ →
      tropAChart Γ v w = fun e => v (σ.symm e)

variable {Γ : TrivalentRibbonGraph E}

omit [DecidableEq E] in
/-- A graph whose turns are the renamed turns of another is its renaming. -/
theorem eq_conj_of_rot {Δ : TrivalentRibbonGraph E} {τ : Equiv.Perm (E × Bool)}
    (h : ∀ x, Δ.rot (τ x) = τ (Γ.rot x)) : Δ = Γ.conj τ := by
  refine eq_of_rot_eq (Equiv.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := τ.surjective y
  rw [h, conj_rot]

/-- The six new turns of a flip, from the turns around the flipped edge. -/
theorem flip_vertices_of_rot {e p q r s : E × Bool} (h : ¬ Γ.IsLoop e.1) (hp : Γ.rot e = p)
    (hq : Γ.rot p = q) (hr : Γ.rot (otherEnd e) = r) (hs : Γ.rot r = s) :
    (Γ.flip e.1).rot e = q ∧ (Γ.flip e.1).rot q = r ∧ (Γ.flip e.1).rot r = e ∧
      (Γ.flip e.1).rot (otherEnd e) = s ∧ (Γ.flip e.1).rot s = p ∧
      (Γ.flip e.1).rot p = otherEnd e := by
  subst hp hq hr hs
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := flip_vertices Γ e.1 (u := e) rfl h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The other turns of a flip. -/
theorem flip_rot_away {e p q r s x : E × Bool} (hp : Γ.rot e = p)
    (hq : Γ.rot p = q) (hr : Γ.rot (otherEnd e) = r) (hs : Γ.rot r = s) (he : x.1 ≠ e.1)
    (xp : x ≠ p) (xq : x ≠ q) (xr : x ≠ r) (xs : x ≠ s) :
    (Γ.flip e.1).rot x = Γ.rot x := by
  subst hp hq hr hs
  have h1 : x ≠ e := fun e' => he (by rw [e'])
  have h2 : x ≠ otherEnd e := fun e' => he (by rw [e']; rfl)
  exact flip_rot_of_end_ne (by simp [h1, h2, xp, xq, xr, xs])

/-- The flip of the `A`-coordinates, read from either end of the flipped edge. -/
theorem tropAFlip_apply_self {e p q r s : E × Bool} (h : ¬ Γ.IsLoop e.1) (hp : Γ.rot e = p)
    (hq : Γ.rot p = q) (hr : Γ.rot (otherEnd e) = r) (hs : Γ.rot r = s) (v : E → ℤ) :
    tropAFlip Γ e.1 v e.1 = max (v p.1 + v r.1) (v q.1 + v s.1) - v e.1 := by
  subst hp hq hr hs
  exact tropAFlip_self_of_end h v

omit [DecidableEq E] in
/-- An edge with two different edges next to it is not a loop. -/
theorem not_isLoop_of_rot {e p r : E × Bool} (hp : Γ.rot e = p) (hr : Γ.rot (otherEnd e) = r)
    (h₁ : p.1 ≠ e.1) (h₂ : r.1 ≠ e.1) : ¬ Γ.IsLoop e.1 := fun h => by
  rcases (Reversal.isLoop_iff_rot Γ e).1 h with h | h
  · exact h₁ (by rw [← hp, h]; rfl)
  · exact h₂ (by rw [← hr, h])

/-- The product of two transpositions is the cyclic permutation of three different things. -/
theorem threeCycle_apply {D : Type*} [DecidableEq D] {p q r : D} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : (Equiv.swap p q * Equiv.swap q r) p = q ∧
      (Equiv.swap p q * Equiv.swap q r) q = r ∧ (Equiv.swap p q * Equiv.swap q r) r = p ∧
      ∀ x, x ≠ p → x ≠ q → x ≠ r → (Equiv.swap p q * Equiv.swap q r) x = x := by
  refine ⟨?_, ?_, ?_, fun x x1 x2 x3 => ?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne hpq hpr]
  · simp [Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm]
  · simp
  · simp [Equiv.swap_apply_of_ne_of_ne x1 x2, Equiv.swap_apply_of_ne_of_ne x2 x3]

omit [DecidableEq E] in
/-- Ends of different edges are different. -/
theorem ne_of_fst_ne {x y : E × Bool} (h : x.1 ≠ y.1) : x ≠ y := fun e => h (congrArg Prod.fst e)

variable {d p₁ p₂ : E × Bool}

/-- **The half twist at a loop.** -/
theorem hasHalfTwist_loop {l : E × Bool} (r₁ : Γ.rot (otherEnd d) = p₁)
    (r₂ : Γ.rot p₁ = p₂) (r₃ : Γ.rot p₂ = otherEnd d) (ht : (Branch.loop l).Hangs Γ p₁)
    (hp : p₁.1 ∉ (Branch.loop l).edges) (hd : d.1 ∉ p₁.1 :: (Branch.loop l).edges)
    (h₂ : p₂.1 ∉ p₁.1 :: (Branch.loop l).edges) :
    HasHalfTwist Γ d p₁ p₂ (.loop l) := by
  obtain ⟨t1, t2, t3⟩ := ht
  simp only [Branch.edges_loop, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp hd h₂
  obtain ⟨dp, dl⟩ := hd
  obtain ⟨qp, ql⟩ := h₂
  have oo := otherEnd_otherEnd_eq l
  -- the two flips
  have hk : ¬ Γ.IsLoop p₁.1 := not_isLoop_of_rot r₂ t1 qp (Ne.symm hp)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := flip_vertices_of_rot hk r₂ r₃ t1 t2
  have hl : ¬ (Γ.flip p₁.1).IsLoop l.1 := not_isLoop_of_rot a3 a5 hp ql
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := flip_vertices_of_rot hl a3 a1 a5 a6
  -- the renaming
  obtain ⟨c1, c2, c3, c4, c5⟩ := fourCycle_apply
    (p := p₁) (q := l) (r := otherEnd p₁) (s := otherEnd l)
    (ne_of_fst_ne hp) (otherEnd_ne p₁).symm (ne_of_fst_ne hp) (ne_of_fst_ne (Ne.symm hp))
    (otherEnd_ne l).symm (ne_of_fst_ne (show (otherEnd p₁).1 ≠ (otherEnd l).1 from hp))
  set ρ := Equiv.swap p₁ l * Equiv.swap l (otherEnd p₁) * Equiv.swap (otherEnd p₁) (otherEnd l)
  have fix : ∀ x : E × Bool, x.1 ≠ p₁.1 → x.1 ≠ l.1 → ρ x = x := fun x x1 x2 =>
    c5 x (ne_of_fst_ne x1) (ne_of_fst_ne x2) (ne_of_fst_ne x1) (ne_of_fst_ne x2)
  have hρ : ∀ x, (ρ x).1 = Equiv.swap p₁.1 l.1 x.1 := by
    intro x
    by_cases x1 : x.1 = p₁.1
    · rw [x1, Equiv.swap_apply_left]
      rcases eq_or_eq_otherEnd x1 with rfl | rfl
      exacts [by rw [c1], by rw [c3]; rfl]
    by_cases x2 : x.1 = l.1
    · rw [x2, Equiv.swap_apply_right]
      rcases eq_or_eq_otherEnd x2 with rfl | rfl
      exacts [by rw [c2]; rfl, by rw [c4]]
    rw [fix x x1 x2, Equiv.swap_apply_of_ne_of_ne x1 x2]
  refine ⟨[p₁.1, l.1], ρ, Equiv.swap p₁.1 l.1, hρ, fun x hx => ?_, ?_, fun v hv _ => ?_⟩
  · simp only [Branch.edges_loop, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact fix x hx.1 hx.2
  · rw [flips_cons, flips_cons, flips_nil]
    refine eq_conj_of_rot fun x => ?_
    have sw : ∀ y : E × Bool, y ≠ p₁ → y ≠ p₂ → Equiv.swap p₁ p₂ y = y := fun y =>
      Equiv.swap_apply_of_ne_of_ne
    have so := sw (otherEnd d) (ne_of_fst_ne dp) fun e => Γ.rot_ne p₂ (r₃.trans e)
    have ro : ρ (otherEnd d) = otherEnd d := fix _ dp dl
    have r2 : ρ p₂ = p₂ := fix _ qp ql
    have sc := sw (otherEnd p₁) (otherEnd_ne p₁) (ne_of_fst_ne (Ne.symm qp))
    have sl := sw l (ne_of_fst_ne (Ne.symm hp)) (ne_of_fst_ne (Ne.symm ql))
    have sl' := sw (otherEnd l) (ne_of_fst_ne (Ne.symm hp)) (ne_of_fst_ne (Ne.symm ql))
    simp only [Equiv.Perm.mul_apply]
    by_cases x1 : x = p₁
    · rw [x1, r₂, Equiv.swap_apply_left, Equiv.swap_apply_right, r2, c1]
      exact b3
    by_cases x2 : x = p₂
    · rw [x2, r₃, Equiv.swap_apply_right, so, c1, ro]
      exact b1
    by_cases x3 : x = otherEnd d
    · rw [x3, r₁, so, Equiv.swap_apply_left, ro, r2]
      exact b2
    by_cases x4 : x = otherEnd p₁
    · rw [x4, t1, sc, sl, c3, c2]
      exact b4
    by_cases x5 : x = l
    · rw [x5, t2, sl, sl', c2, c4]
      exact b5
    by_cases x6 : x = otherEnd l
    · rw [x6, t3, sl', sc, c4, c3]
      exact b6
    have x7 : x.1 ≠ p₁.1 := fun e => (eq_or_eq_otherEnd e).elim x1 x4
    have x8 : x.1 ≠ l.1 := fun e => (eq_or_eq_otherEnd e).elim x5 x6
    have x9 : (Γ.rot x).1 ≠ p₁.1 := fun e => (eq_or_eq_otherEnd e).elim
      (fun h => x3 (Γ.rot.injective (h.trans r₁.symm)))
      (fun h => x6 (Γ.rot.injective (h.trans t3.symm)))
    have x10 : (Γ.rot x).1 ≠ l.1 := fun e => (eq_or_eq_otherEnd e).elim
      (fun h => x4 (Γ.rot.injective (h.trans t1.symm)))
      (fun h => x5 (Γ.rot.injective (h.trans t2.symm)))
    rw [sw x x1 x2, sw _ (ne_of_fst_ne x9) (fun h => x1 (Γ.rot.injective (h.trans r₂.symm))),
      fix x x7 x8, fix _ x9 x10, flip_rot_away a3 a1 a5 a6 x8 x1 x3 x2 x4,
      flip_rot_away r₂ r₃ t1 t2 x7 x2 x3 x5 x6]
  · funext e
    simp only [tropAChart, Equiv.symm_swap]
    have k1 : tropAFlip Γ p₁.1 v p₁.1 = _ := tropAFlip_apply_self hk r₂ r₃ t1 t2 v
    have k2 := tropAFlip_apply_self hl a3 a1 a5 a6 (tropAFlip Γ p₁.1 v)
    rw [show (otherEnd d).1 = d.1 from rfl, show (otherEnd l).1 = l.1 from rfl] at k1
    rw [show (otherEnd d).1 = d.1 from rfl, show (otherEnd p₁).1 = p₁.1 from rfl, k1,
      tropAFlip_of_ne _ _ _ _ dp, tropAFlip_of_ne _ _ _ _ qp,
      tropAFlip_of_ne _ _ _ _ (Ne.symm hp)] at k2
    by_cases e1 : e = l.1
    · rw [e1, k2, Equiv.swap_apply_right]
      omega
    rw [tropAFlip_of_ne _ _ _ _ e1]
    by_cases e2 : e = p₁.1
    · rw [e2, k1, Equiv.swap_apply_left]
      omega
    rw [tropAFlip_of_ne _ _ _ _ e2, Equiv.swap_apply_of_ne_of_ne e2 e1]

omit [DecidableEq E] in
/-- The turn after the leg of a band, and the ends that differ from it. -/
theorem band_leg {a b h : E × Bool} (ht : (Branch.band a b h).Hangs Γ p₁)
    (pa : p₁.1 ≠ a.1) :
    Γ.rot h = otherEnd a ∧ a.1 ≠ b.1 ∧ h.1 ≠ a.1 ∧
      ∀ {y z : E × Bool}, Γ.rot y = z → z.1 ≠ a.1 → h ≠ y := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  have t6 : Γ.rot h = otherEnd a := by rw [← t5, ← t4, Γ.rot_rot_rot]
  have ab : a.1 ≠ b.1 := fun e => by
    rcases eq_or_eq_otherEnd e.symm with h' | h'
    · exact Γ.rot_ne a (t2.trans h')
    · subst h'
      rw [otherEnd_otherEnd_eq, t3] at t4
      exact pa (congrArg Prod.fst t4 :)
  refine ⟨t6, ab, fun e => ?_, fun e hz e' => hz (by rw [← e, ← e', t6]; rfl)⟩
  rcases eq_or_eq_otherEnd e with h' | h'
  · rw [h', t2] at t6
    exact ab (congrArg Prod.fst t6).symm
  · exact Γ.rot_ne h (t6.trans h'.symm)

/-- The renaming of the edges at a band. -/
theorem exists_relabel_band {a b : E × Bool} (pa : p₁.1 ≠ a.1) (pb : p₁.1 ≠ b.1)
    (ab : a.1 ≠ b.1) :
    ∃ (ρ : Equiv.Perm (E × Bool)) (σ : Equiv.Perm E), (∀ x, (ρ x).1 = σ x.1) ∧
      (∀ x : E × Bool, x.1 ≠ p₁.1 → x.1 ≠ a.1 → x.1 ≠ b.1 → ρ x = x) ∧
      (σ p₁.1 = b.1 ∧ σ b.1 = a.1 ∧ σ a.1 = p₁.1 ∧
        ∀ e, e ≠ p₁.1 → e ≠ b.1 → e ≠ a.1 → σ e = e) ∧
      (ρ p₁ = otherEnd b ∧ ρ (otherEnd b) = otherEnd a ∧ ρ (otherEnd a) = p₁) ∧
      ρ (otherEnd p₁) = b ∧ ρ b = a ∧ ρ a = otherEnd p₁ := by
  have nb : ∀ {x y : E × Bool}, x.1 = p₁.1 → y.1 = b.1 → x ≠ y := fun h h' =>
    ne_of_fst_ne (by rw [h, h']; exact pb)
  have na : ∀ {x y : E × Bool}, x.1 = p₁.1 → y.1 = a.1 → x ≠ y := fun h h' =>
    ne_of_fst_ne (by rw [h, h']; exact pa)
  have ba : ∀ {x y : E × Bool}, x.1 = b.1 → y.1 = a.1 → x ≠ y := fun h h' =>
    ne_of_fst_ne (by rw [h, h']; exact Ne.symm ab)
  obtain ⟨c1, c2, c3, c4⟩ := threeCycle_apply (p := p₁) (q := otherEnd b) (r := otherEnd a)
    (nb rfl rfl) (na rfl rfl) (ba rfl rfl)
  obtain ⟨d1, d2, d3, d4⟩ := threeCycle_apply (p := otherEnd p₁) (q := b) (r := a)
    (nb rfl rfl) (na rfl rfl) (ba rfl rfl)
  obtain ⟨s1, s2, s3, s4⟩ := threeCycle_apply (p := p₁.1) (q := b.1) (r := a.1) pb pa (Ne.symm ab)
  set κ := Equiv.swap p₁ (otherEnd b) * Equiv.swap (otherEnd b) (otherEnd a)
  set μ := Equiv.swap (otherEnd p₁) b * Equiv.swap b a
  have m1 : μ p₁ = p₁ := d4 _ (otherEnd_ne p₁).symm (nb rfl rfl) (na rfl rfl)
  have m2 : μ (otherEnd b) = otherEnd b :=
    d4 _ (ne_of_fst_ne (Ne.symm pb)) (otherEnd_ne b) (ba rfl rfl)
  have m3 : μ (otherEnd a) = otherEnd a :=
    d4 _ (ne_of_fst_ne (Ne.symm pa)) (ne_of_fst_ne ab) (otherEnd_ne a)
  have k1 : κ (otherEnd p₁) = otherEnd p₁ := c4 _ (otherEnd_ne p₁) (nb rfl rfl) (na rfl rfl)
  have k2 : κ b = b := c4 _ (ne_of_fst_ne (Ne.symm pb)) (otherEnd_ne b).symm (ba rfl rfl)
  have k3 : κ a = a := c4 _ (ne_of_fst_ne (Ne.symm pa)) (ne_of_fst_ne ab) (otherEnd_ne a).symm
  have fix : ∀ x : E × Bool, x.1 ≠ p₁.1 → x.1 ≠ a.1 → x.1 ≠ b.1 → κ (μ x) = x := fun x x1 x2 x3 =>
    by rw [d4 x (ne_of_fst_ne x1) (ne_of_fst_ne x3) (ne_of_fst_ne x2),
      c4 x (ne_of_fst_ne x1) (ne_of_fst_ne x3) (ne_of_fst_ne x2)]
  refine ⟨κ * μ, Equiv.swap p₁.1 b.1 * Equiv.swap b.1 a.1, fun x => ?_, fun x x1 x2 x3 => ?_,
    ⟨s1, s2, s3, s4⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply κ μ]
    by_cases x1 : x.1 = p₁.1
    · rw [x1, s1]
      rcases eq_or_eq_otherEnd x1 with rfl | rfl
      exacts [by rw [m1, c1]; rfl, by rw [d1, k2]]
    by_cases x2 : x.1 = b.1
    · rw [x2, s2]
      rcases eq_or_eq_otherEnd x2 with rfl | rfl
      exacts [by rw [d2, k3], by rw [m2, c2]; rfl]
    by_cases x3 : x.1 = a.1
    · rw [x3, s3]
      rcases eq_or_eq_otherEnd x3 with rfl | rfl
      exacts [by rw [d3, k1]; rfl, by rw [m3, c3]]
    rw [fix x x1 x3 x2, s4 x.1 x1 x2 x3]
  · exact fix x x1 x2 x3
  all_goals simp only [Equiv.Perm.mul_apply, m1, m2, m3, d1, d2, d3, c1, c2, c3, k1, k2, k3]

/-- **The half twist at a band.** -/
theorem hasHalfTwist_band {a b h : E × Bool} (r₁ : Γ.rot (otherEnd d) = p₁)
    (r₂ : Γ.rot p₁ = p₂) (r₃ : Γ.rot p₂ = otherEnd d) (ht : (Branch.band a b h).Hangs Γ p₁)
    (hp : p₁.1 ∉ (Branch.band a b h).edges) (hd : d.1 ∉ p₁.1 :: (Branch.band a b h).edges)
    (h₂ : p₂.1 ∉ p₁.1 :: (Branch.band a b h).edges) :
    HasHalfTwist Γ d p₁ p₂ (.band a b h) := by
  simp only [Branch.edges_band, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd h₂ hp
  obtain ⟨pa, pb⟩ := hp
  obtain ⟨t6, ab, hha, hh⟩ := band_leg ht pa
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  obtain ⟨dp, da, db⟩ := hd
  obtain ⟨qp, qa, qb⟩ := h₂
  have hp1 : h ≠ p₁ := hh r₂ qa
  have hp2 : h ≠ p₂ := hh r₃ da
  have hO : h ≠ otherEnd d := hh r₁ pa
  have hb : h ≠ b := hh t3 pa
  have hb' : h ≠ otherEnd b := fun e => Γ.rot_ne (otherEnd b) (t5.trans e)
  have hc : h ≠ otherEnd p₁ := fun e => otherEnd_ne a (by rw [← t6, e, t1])
  have hhp : h.1 ≠ p₁.1 := fun e => (eq_or_eq_otherEnd e).elim hp1 hc
  have hhb : h.1 ≠ b.1 := fun e => (eq_or_eq_otherEnd e).elim hb hb'
  -- the three flips
  have hk : ¬ Γ.IsLoop p₁.1 := not_isLoop_of_rot r₂ t1 qp (Ne.symm pa)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := flip_vertices_of_rot hk r₂ r₃ t1 t2
  have a7 : (Γ.flip p₁.1).rot (otherEnd a) = otherEnd b :=
    (flip_rot_away (x := otherEnd a) r₂ r₃ t1 t2 (Ne.symm pa) (ne_of_fst_ne (Ne.symm qa))
      (ne_of_fst_ne (Ne.symm da)) (otherEnd_ne a) (ne_of_fst_ne ab)).trans t4
  have a8 : (Γ.flip p₁.1).rot (otherEnd b) = h :=
    (flip_rot_away (x := otherEnd b) r₂ r₃ t1 t2 (Ne.symm pb) (ne_of_fst_ne (Ne.symm qb))
      (ne_of_fst_ne (Ne.symm db)) (ne_of_fst_ne (Ne.symm ab)) (otherEnd_ne b)).trans t5
  have hl : ¬ (Γ.flip p₁.1).IsLoop a.1 := not_isLoop_of_rot a3 a7 pa (Ne.symm ab)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := flip_vertices_of_rot hl a3 a1 a7 a8
  have away : ∀ x : E × Bool, x.1 ≠ a.1 → x ≠ p₁ → x ≠ otherEnd d → x ≠ otherEnd b → x ≠ h →
      ((Γ.flip p₁.1).flip a.1).rot x = (Γ.flip p₁.1).rot x := fun x x1 x2 x3 x4 x5 =>
    flip_rot_away a3 a1 a7 a8 x1 x2 x3 x4 x5
  have b7 : ((Γ.flip p₁.1).flip a.1).rot b = p₂ :=
    (away b (Ne.symm ab) (ne_of_fst_ne (Ne.symm pb)) (ne_of_fst_ne (Ne.symm db))
      (otherEnd_ne b).symm hb.symm).trans a5
  have b8 : ((Γ.flip p₁.1).flip a.1).rot p₂ = otherEnd p₁ :=
    (away p₂ qa (ne_of_fst_ne qp) (fun e => Γ.rot_ne p₂ (r₃.trans e.symm))
      (ne_of_fst_ne qb) hp2.symm).trans a6
  have hm : ¬ ((Γ.flip p₁.1).flip a.1).IsLoop b.1 := not_isLoop_of_rot b7 b3 qb ab
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := flip_vertices_of_rot hm b7 b8 b3 b1
  have away' : ∀ x : E × Bool, x.1 ≠ b.1 → x ≠ p₂ → x ≠ otherEnd p₁ → x ≠ a → x ≠ otherEnd d →
      (((Γ.flip p₁.1).flip a.1).flip b.1).rot x = ((Γ.flip p₁.1).flip a.1).rot x :=
    fun x x1 x2 x3 x4 x5 => flip_rot_away b7 b8 b3 b1 x1 x2 x3 x4 x5
  have e7 := (away' (otherEnd a) ab (ne_of_fst_ne (Ne.symm qa)) (ne_of_fst_ne (Ne.symm pa))
    (otherEnd_ne a) (ne_of_fst_ne (Ne.symm da))).trans b4
  have e8 := (away' h hhb hp2 hc (ne_of_fst_ne hha) hO).trans b5
  have e9 := (away' p₁ pb (ne_of_fst_ne (Ne.symm qp)) (otherEnd_ne p₁).symm (ne_of_fst_ne pa)
    (ne_of_fst_ne (Ne.symm dp))).trans b6
  -- the renaming
  obtain ⟨ρ, σ, hρ, fix, ⟨s1, s2, s3, s4⟩, ⟨c1, c2, c3⟩, d1, d2, d3⟩ :=
    exists_relabel_band pa pb ab
  refine ⟨[p₁.1, a.1, b.1], ρ, σ, hρ, fun x hx => ?_, ?_, fun v hv hbal => ?_⟩
  · simp only [Branch.edges_band, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact fix x hx.1 hx.2.1 hx.2.2
  · rw [flips_cons, flips_cons, flips_cons, flips_nil]
    refine eq_conj_of_rot fun x => ?_
    have sw : ∀ y : E × Bool, y ≠ p₁ → y ≠ p₂ → Equiv.swap p₁ p₂ y = y := fun y =>
      Equiv.swap_apply_of_ne_of_ne
    have so := sw (otherEnd d) (ne_of_fst_ne dp) fun e => Γ.rot_ne p₂ (r₃.trans e)
    have ro : ρ (otherEnd d) = otherEnd d := fix _ dp da db
    have r2 : ρ p₂ = p₂ := fix _ qp qa qb
    have rh : ρ h = h := fix _ hhp hha hhb
    have sc := sw (otherEnd p₁) (otherEnd_ne p₁) (ne_of_fst_ne (Ne.symm qp))
    have sa := sw a (ne_of_fst_ne (Ne.symm pa)) (ne_of_fst_ne (Ne.symm qa))
    have sb := sw b (ne_of_fst_ne (Ne.symm pb)) (ne_of_fst_ne (Ne.symm qb))
    have sa' := sw (otherEnd a) (ne_of_fst_ne (Ne.symm pa)) (ne_of_fst_ne (Ne.symm qa))
    have sb' := sw (otherEnd b) (ne_of_fst_ne (Ne.symm pb)) (ne_of_fst_ne (Ne.symm qb))
    have sh := sw h hp1 hp2
    simp only [Equiv.Perm.mul_apply]
    by_cases x1 : x = p₁
    · rw [x1, r₂, Equiv.swap_apply_left, Equiv.swap_apply_right, r2, c1]
      exact e6
    by_cases x2 : x = p₂
    · rw [x2, r₃, Equiv.swap_apply_right, so, c1, ro]
      exact e4
    by_cases x3 : x = otherEnd d
    · rw [x3, r₁, so, Equiv.swap_apply_left, ro, r2]
      exact e5
    by_cases x4 : x = otherEnd p₁
    · rw [x4, t1, sc, sa, d1, d3]
      exact e1
    by_cases x5 : x = a
    · rw [x5, t2, sa, sb, d3, d2]
      exact e2
    by_cases x6 : x = b
    · rw [x6, t3, sb, sc, d2, d1]
      exact e3
    by_cases x7 : x = otherEnd a
    · rw [x7, t4, sa', sb', c3, c2]
      exact e9
    by_cases x8 : x = otherEnd b
    · rw [x8, t5, sb', sh, c2, rh]
      exact e7
    by_cases x9 : x = h
    · rw [x9, t6, sh, sa', rh, c3]
      exact e8
    have xp : x.1 ≠ p₁.1 := fun e => (eq_or_eq_otherEnd e).elim x1 x4
    have xa : x.1 ≠ a.1 := fun e => (eq_or_eq_otherEnd e).elim x5 x7
    have xb : x.1 ≠ b.1 := fun e => (eq_or_eq_otherEnd e).elim x6 x8
    have inj : ∀ {y z : E × Bool}, Γ.rot y = z → x ≠ y → Γ.rot x ≠ z := fun h hne e =>
      hne (Γ.rot.injective (e.trans h.symm))
    have yp : (Γ.rot x).1 ≠ p₁.1 := fun e =>
      (eq_or_eq_otherEnd e).elim (inj r₁ x3) (inj t3 x6)
    have ya : (Γ.rot x).1 ≠ a.1 := fun e =>
      (eq_or_eq_otherEnd e).elim (inj t1 x4) (inj t6 x9)
    have yb : (Γ.rot x).1 ≠ b.1 := fun e =>
      (eq_or_eq_otherEnd e).elim (inj t2 x5) (inj t4 x7)
    rw [sw x x1 x2, sw _ (ne_of_fst_ne yp) (inj r₂ x1), fix x xp xa xb, fix _ yp ya yb,
      away' x xb x2 x4 x5 x3, away x xa x1 x3 x8 x9, flip_rot_away r₂ r₃ t1 t2 xp x2 x3 x5 x6]
  · obtain ⟨hab, hsum⟩ := hbal
    have oe : ∀ y : E × Bool, (otherEnd y).1 = y.1 := fun _ => rfl
    have k1 : tropAFlip Γ p₁.1 v p₁.1 = v a.1 := by
      rw [tropAFlip_apply_self hk r₂ r₃ t1 t2, oe, ← hab]
      omega
    have k2 : tropAFlip (Γ.flip p₁.1) a.1 (tropAFlip Γ p₁.1 v) a.1 = v a.1 := by
      rw [tropAFlip_apply_self hl a3 a1 a7 a8, oe, oe, k1,
        tropAFlip_of_ne _ _ _ _ (Ne.symm pb), tropAFlip_of_ne _ _ _ _ dp,
        tropAFlip_of_ne _ _ _ _ hhp, tropAFlip_of_ne _ _ _ _ (Ne.symm pa), ← hab]
      omega
    have k3 : tropAFlip ((Γ.flip p₁.1).flip a.1) b.1
        (tropAFlip (Γ.flip p₁.1) a.1 (tropAFlip Γ p₁.1 v)) b.1 = v p₁.1 := by
      rw [tropAFlip_apply_self hm b7 b8 b3 b1, oe, oe, k2,
        tropAFlip_of_ne _ _ _ _ qa, tropAFlip_of_ne _ _ _ _ qp,
        tropAFlip_of_ne _ _ _ _ pa, k1, tropAFlip_of_ne _ _ _ _ da,
        tropAFlip_of_ne _ _ _ _ dp, tropAFlip_of_ne _ _ _ _ (Ne.symm ab),
        tropAFlip_of_ne _ _ _ _ (Ne.symm pb), ← hab]
      omega
    funext e
    simp only [tropAChart]
    by_cases eb : e = b.1
    · rw [eb, k3, σ.symm_apply_eq.2 s1.symm]
    rw [tropAFlip_of_ne _ _ _ _ eb]
    by_cases ea : e = a.1
    · rw [ea, k2, σ.symm_apply_eq.2 s2.symm, hab]
    rw [tropAFlip_of_ne _ _ _ _ ea]
    by_cases ep : e = p₁.1
    · rw [ep, k1, σ.symm_apply_eq.2 s3.symm]
    rw [tropAFlip_of_ne _ _ _ _ ep, σ.symm_apply_eq.2 (s4 e ep eb ea).symm]

end ConjectureProofs.FGDuality.Cut
