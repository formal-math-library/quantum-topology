import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Halving
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Basic
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Twice

/-!
# An `X`-point split into straight arcs and closed curves

A splitting of the coordinates `x` consists of edge multiplicities `u` of arcs that are edges and
of the coordinates `i` of curves whose shear is twice `x - u`, that avoid those edges and have
no negative weight through a corner. The leaves of `x` that return and turn to both sides are
then those over the strands of `i`, and a flip at an edge without an arc keeps the splitting.

## Main results

* `IsSplit.eq_zero_of_periodic`, `IsSplit.exists_strand`: the closed leaves.
* `IsSplit.of_strand`: the leaves over the strands.
* `IsSplit.flip`: the splitting after a flip.
-/

namespace ConjectureProofs.FGDuality.AtomicX

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IA IXFlip Function

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

variable (Γ) in
omit [Fintype E] [DecidableEq E] in
/-- A splitting of `x` into the arcs `u` and the closed curves with the coordinates `i`. -/
structure IsSplit (x i u : E → ℤ) : Prop where
  /-- The shear of the curves is twice the rest of the coordinates. -/
  shear_eq : shear Γ i = (2 : ℤ) • (x - u)
  /-- The curves have no negative weight through a corner. -/
  corners : HasNonnegCorners Γ i
  /-- The multiplicities of the arcs are not negative. -/
  nonneg : ∀ e, 0 ≤ u e
  /-- The curves avoid the edges of the arcs. -/
  disjoint : ∀ e, u e = 0 ∨ i e = 0

variable (Γ) in
/-- A leaf returns to the piece and turns to both sides. -/
def IsClosedPiece (x : E → ℤ) (p : (E × Bool) × ℤ) : Prop :=
  p ∈ periodicPts (leafNext Γ x) ∧ (∃ n, ((leafNext Γ x)^[n] p).2 < 0) ∧
    ∃ n, 0 ≤ ((leafNext Γ x)^[n] p).2

section Leaves

/-- Along edges where `y` has the coordinates of `x` the leaves agree. -/
theorem leafNext_eq_of_eq (x y : E → ℤ) (p : (E × Bool) × ℤ)
    (h : x (leafNext Γ y p).1.1 = y (leafNext Γ y p).1.1) : leafNext Γ x p = leafNext Γ y p := by
  rcases lt_or_ge p.2 0 with hp | hp
  · rw [leafNext_of_neg Γ y hp] at h ⊢
    rw [leafNext_of_neg Γ x hp]
    exact Prod.ext rfl (by simp only [h])
  · rw [leafNext_of_nonneg Γ y hp] at h ⊢
    rw [leafNext_of_nonneg Γ x hp]
    exact Prod.ext rfl (by simp only [h])

/-- Along edges where `y` has the coordinates of `x` the iterated leaves agree. -/
theorem iterate_eq_of_eq (x y : E → ℤ) (p : (E × Bool) × ℤ)
    (h : ∀ n, x ((leafNext Γ y)^[n] p).1.1 = y ((leafNext Γ y)^[n] p).1.1) (n : ℕ) :
    (leafNext Γ x)^[n] p = (leafNext Γ y)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    refine leafNext_eq_of_eq x y _ ?_
    have := h (n + 1)
    rwa [iterate_succ_apply'] at this

/-- Above a piece of a leaf of `y` that only turns right, the leaves of a larger point only turn
right. -/
theorem iterate_nonneg_of_le {x y : E → ℤ} (hle : ∀ e, y e ≤ x e) {p : (E × Bool) × ℤ}
    (h : ∀ n, 0 ≤ ((leafNext Γ y)^[n] p).2) (n : ℕ) : 0 ≤ ((leafNext Γ x)^[n] p).2 := by
  suffices H : ((leafNext Γ x)^[n] p).1 = ((leafNext Γ y)^[n] p).1 ∧
      ((leafNext Γ y)^[n] p).2 ≤ ((leafNext Γ x)^[n] p).2 from (h n).trans H.2
  induction n with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', leafNext_of_nonneg Γ y (h n),
      leafNext_of_nonneg Γ x ((h n).trans ih.2), ih.1]
    exact ⟨rfl, by
      simp only
      linarith [ih.2, hle (Γ.right ((leafNext Γ y)^[n] p).1).1]⟩

/-- A leaf that returns turns to both sides in the opposite direction too. -/
theorem IsClosedPiece.rev {x : E → ℤ} {p : (E × Bool) × ℤ} (h : IsClosedPiece Γ x p) :
    IsClosedPiece Γ x ((XTropicalPoint.ofCoord x : XTropicalPoint Γ).rev p) := by
  set X : XTropicalPoint Γ := XTropicalPoint.ofCoord x
  obtain ⟨⟨P, hP, hper⟩, hL, hR⟩ := h
  have hper' : IsPeriodicPt X.next P (X.rev p) := IXFlip.next_iterate_rev_of_eq X hper
  refine ⟨⟨P, hP, hper'⟩, ?_⟩
  have key : ∀ n, ∃ m, ((X.next)^[m] (X.rev p)).2 = -1 - ((X.next)^[n] p).2 := by
    intro n
    refine ⟨P * (n + 1) - (n + 1), ?_⟩
    have hle : n + 1 ≤ P * (n + 1) := Nat.le_mul_of_pos_left _ hP
    have h1 := IXFlip.next_iterate_rev X (n + 1) ((X.next)^[P * (n + 1) - (n + 1)] (X.rev p))
    rw [← iterate_add_apply, show n + 1 + (P * (n + 1) - (n + 1)) = P * (n + 1) by omega,
      (hper'.mul_const _).eq, IXFlip.rev_rev] at h1
    have h2 := congrArg X.rev h1
    rw [IXFlip.rev_rev] at h2
    rw [← h2, iterate_succ_apply']
    obtain ⟨d, j⟩ := (X.next)^[n] p
    unfold XTropicalPoint.next XTropicalPoint.rev
    split_ifs <;> simp only <;> ring
  constructor
  · obtain ⟨n, hn⟩ := hR
    obtain ⟨m, hm⟩ := key n
    have hn' : 0 ≤ ((X.next)^[n] p).2 := hn
    exact ⟨m, lt_of_eq_of_lt hm (by omega)⟩
  · obtain ⟨n, hn⟩ := hL
    obtain ⟨m, hm⟩ := key n
    have hn' : ((X.next)^[n] p).2 < 0 := hn
    exact ⟨m, le_of_le_of_eq (by omega) hm.symm⟩

/-- The later pieces of a leaf that returns. -/
theorem IsClosedPiece.iterate {x : E → ℤ} {p : (E × Bool) × ℤ} (h : IsClosedPiece Γ x p)
    (k : ℕ) : IsClosedPiece Γ x ((leafNext Γ x)^[k] p) := by
  obtain ⟨⟨P, hP, hper⟩, ⟨a, ha⟩, b, hb⟩ := h
  have hk : k ≤ P * k := Nat.le_mul_of_pos_left _ hP
  refine ⟨⟨P, hP, hper.apply_iterate k⟩, ⟨a + (P * k - k), ?_⟩, b + (P * k - k), ?_⟩ <;>
    rw [← iterate_add_apply]
  · rwa [show a + (P * k - k) + k = a + P * k by omega, iterate_add_apply,
      (hper.mul_const k).eq]
  · rwa [show b + (P * k - k) + k = b + P * k by omega, iterate_add_apply,
      (hper.mul_const k).eq]

end Leaves

section Split

variable {x i u : E → ℤ} (h : IsSplit Γ x i u)
include h

/-- The strands of the curves avoid the arcs. -/
theorem IsSplit.eq_zero_of_strand {t : (E × Bool) × ℕ}
    (ht : t ∈ (lam Γ i).strands) : u t.1.1 = 0 := by
  rcases h.disjoint t.1.1 with h1 | h1
  · exact h1
  · rw [mem_strands, h.corners.width_eq_zero h1] at ht
    omega

/-- **A leaf that returns and turns to both sides avoids the arcs.** -/
theorem IsSplit.eq_zero_of_periodic {p : (E × Bool) × ℤ} (hp : IsClosedPiece Γ x p) :
    u p.1.1 = 0 := by
  by_contra hne
  set l : ATropicalPoint Γ := lam Γ i
  have hi : i p.1.1 = 0 := (h.disjoint _).resolve_left hne
  have hle : ∀ e, (x - u) e ≤ x e := fun e => by
    simp only [Pi.sub_apply]
    linarith [h.nonneg e]
  have hR : ∀ q : (E × Bool) × ℤ, q.1.1 = p.1.1 → 0 ≤ q.2 →
      ∀ n, 0 ≤ ((leafNext Γ (x - u))^[n] q).2 := by
    intro q hq h0 n
    have hw : l.width q.1 = 0 := h.corners.width_eq_zero (hq ▸ hi)
    have habove := iterate_snd_nonneg_of_above l (p := (q.1, 2 * q.2)) (by
      have : l.width q.1 = l.bundle q.1 + l.bundle (otherEnd (Γ.right q.1)) := rfl
      simp only
      omega) n
    rw [show l.coord = i from coord_ofCoord i, h.shear_eq] at habove
    rw [show q = half (q.1, 2 * q.2) from Prod.ext rfl (by simp only [half]; omega),
      ← half_iterate]
    simp only [half]
    omega
  rcases lt_or_ge p.2 0 with hj | hj
  · obtain ⟨-, ⟨n, hn⟩, -⟩ := hp.rev
    refine absurd (iterate_nonneg_of_le hle
      (hR ((XTropicalPoint.ofCoord x : XTropicalPoint Γ).rev p) rfl ?_) n) (not_le.2 hn)
    have hv : shear Γ l.coord p.1.1 = 0 := by
      obtain ⟨d, hd⟩ := Γ.left.surjective p.1
      have hw : l.width (Γ.left d) = 0 := h.corners.width_eq_zero (by rw [hd]; exact hi)
      have h1 := width_left l d
      have h2 : l.width (Γ.left d) =
          l.bundle (Γ.left d) + l.bundle (otherEnd (Γ.right (Γ.left d))) := rfl
      rw [← hd, shear_left]
      omega
    rw [show l.coord = i from coord_ofCoord i, h.shear_eq] at hv
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hv
    show 0 ≤ x p.1.1 - 1 - p.2
    linarith [h.nonneg p.1.1]
  · obtain ⟨n, hn⟩ := hp.2.1
    exact absurd (iterate_nonneg_of_le hle (hR p rfl hj) n) (not_le.2 hn)

/-- The closed leaves are those of the rest of the coordinates. -/
theorem IsSplit.iterate_eq {p : (E × Bool) × ℤ} (hp : IsClosedPiece Γ x p) (n : ℕ) :
    (leafNext Γ (x - u))^[n] p = (leafNext Γ x)^[n] p := by
  refine iterate_eq_of_eq _ _ _ (fun m => ?_) n
  simp only [Pi.sub_apply, h.eq_zero_of_periodic (hp.iterate m), sub_zero]

/-- **A leaf that returns and turns to both sides lies under the strands.** -/
theorem IsSplit.exists_strand {p : (E × Bool) × ℤ} (hp : IsClosedPiece Γ x p)
    (q : (E × Bool) × ℤ) (hq : half q = p) :
    ∃ t ∈ (lam Γ i).strands,
      piece (lam Γ i) t = q := by
  have key : ∀ n, half ((leafNext Γ (shear Γ (lam Γ i).coord))^[n]
      q) = (leafNext Γ x)^[n] p := fun n => by
    rw [coord_ofCoord, h.shear_eq, half_iterate, hq, h.iterate_eq hp]
  obtain ⟨-, ⟨a, ha⟩, b, hb⟩ := hp
  refine exists_strand_of_turns _ ⟨a, ?_⟩ ⟨b, ?_⟩
  · have := congrArg Prod.snd (key a)
    simp only [half] at this
    omega
  · have := congrArg Prod.snd (key b)
    simp only [half] at this
    omega

/-- **The leaves under the strands return and turn to both sides.** -/
theorem IsSplit.of_strand {t : (E × Bool) × ℕ}
    (ht : t ∈ (lam Γ i).strands) :
    IsClosedPiece Γ x (half (piece (lam Γ i) t)) ∧ ∀ n,
      (leafNext Γ x)^[n] (half (piece (lam Γ i) t)) =
        half (piece (lam Γ i)
          ((lam Γ i).next^[n] t)) := by
  set l : ATropicalPoint Γ := lam Γ i
  have hy : ∀ n, (leafNext Γ (x - u))^[n] (half (piece l t)) =
      half (piece l (l.next^[n] t)) := fun n => by
    rw [← piece_iterate, show l.coord = i from coord_ofCoord i, h.shear_eq, half_iterate]
  have key : ∀ n, (leafNext Γ x)^[n] (half (piece l t)) = half (piece l (l.next^[n] t)) := by
    intro n
    rw [iterate_eq_of_eq x (x - u) _ (fun m => ?_) n, hy]
    rw [hy, show (half (piece l (l.next^[m] t))).1 = (l.next^[m] t).1 from rfl, Pi.sub_apply,
      h.eq_zero_of_strand (iterate_mem_strands l m ht), sub_zero]
  obtain ⟨P, -, hP, -⟩ := exists_period l ht
  obtain ⟨⟨a, ha⟩, b, hb⟩ := exists_turns l ht
  rw [piece_iterate] at ha hb
  refine ⟨⟨mk_mem_periodicPts P.succ_pos (by show _ = _; rw [key, hP]), ⟨a, ?_⟩, b, ?_⟩, key⟩ <;>
    rw [key] <;> simp only [half] <;> omega

end Split

section Flip

omit [Fintype E] in
/-- A flip keeps the corners non-negative. -/
theorem HasNonnegCorners.flip {a : E → ℤ} (ha : HasNonnegCorners Γ a) {k : E}
    (hk : ¬ Γ.IsLoop k) : HasNonnegCorners (Γ.flip k) (tropAFlip Γ k a) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k hk
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k hk
  have hne : ∀ e, e ≠ k → tropAFlip Γ k a e = a e := tropAFlip_of_ne Γ k a
  have hself := tropAFlip_self Γ k hk a
  have o1 : a k ≤ a (Γ.rot (k, false)).1 + a (Γ.rot (Γ.rot (k, false))).1 := ha (k, false)
  have o2 := ha (Γ.rot (k, false))
  have o3 := ha (Γ.rot (Γ.rot (k, false)))
  have o4 : a k ≤ a (Γ.rot (k, true)).1 + a (Γ.rot (Γ.rot (k, true))).1 := ha (k, true)
  have o5 := ha (Γ.rot (k, true))
  have o6 := ha (Γ.rot (Γ.rot (k, true)))
  simp only [Γ.rot_rot_rot] at o2 o3 o5 o6
  intro f
  by_cases hfa : f = (k, false)
  · subst hfa; rw [f1, f2, hne _ hq, hne _ hr, hself]; omega
  by_cases hfb : f = (k, true)
  · subst hfb; rw [f4, f5, hne _ hs, hne _ hp, hself]; omega
  by_cases hfp : f = Γ.rot (k, false)
  · subst hfp; rw [f6, f4, hne _ hp, hne _ hs]; simp only; rw [hself]; omega
  by_cases hfq : f = Γ.rot (Γ.rot (k, false))
  · subst hfq; rw [f2, f3, hne _ hq, hne _ hr]; simp only; rw [hself]; omega
  by_cases hfr : f = Γ.rot (k, true)
  · subst hfr; rw [f3, f1, hne _ hq, hne _ hr]; simp only; rw [hself]; omega
  by_cases hfs : f = Γ.rot (Γ.rot (k, true))
  · subst hfs; rw [f5, f6, hne _ hs, hne _ hp]; simp only; rw [hself]; omega
  obtain ⟨g1, g2, n1, n2⟩ := flip_rot_rot_of_ne Γ k f hfa hfb hfp hfq hfr hfs
  rw [g2, g1, hne _ n1, hne _ n2, hne _ (fst_ne_of_ne k f hfa hfb)]
  exact ha f

omit [Fintype E] in
/-- **A flip at an edge without an arc keeps the splitting.** -/
theorem IsSplit.flip {x i u : E → ℤ} (h : IsSplit Γ x i u) {k : E} (hk : u k = 0) :
    IsSplit (Γ.flip k) (tropXFlip Γ k x) (tropAFlip Γ k i) u := by
  by_cases hloop : Γ.IsLoop k
  · rwa [flip_of_isLoop Γ k hloop, tropXFlip_of_isLoop Γ k hloop,
      tropAFlip_of_isLoop Γ k hloop]
  refine ⟨?_, h.corners.flip hloop, h.nonneg, fun e => ?_⟩
  · rw [shear_tropAFlip, h.shear_eq]
    funext e
    by_cases he : e = k
    · subst he
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, tropXFlip_self Γ e hloop, hk]
      ring
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, tropXFlip_apply Γ k hloop _ e he, hk]
      split_ifs <;> omega
  · by_cases he : e = k
    · exact Or.inl (he ▸ hk)
    · rw [tropAFlip_of_ne Γ k i e he]
      exact h.disjoint e

omit [Fintype E] in
/-- Flips at edges without arcs keep the splitting. -/
theorem IsSplit.chart {x i u : E → ℤ} (h : IsSplit Γ x i u) (w : List E)
    (hw : ∀ k ∈ w, u k = 0) :
    IsSplit (flips Γ w) (tropXChart Γ x w) (tropAChart Γ i w) u := by
  induction w generalizing Γ x i with
  | nil => exact h
  | cons k w ih =>
    exact ih (h.flip (hw k List.mem_cons_self)) fun j hj => hw j (List.mem_cons_of_mem k hj)

end Flip

end ConjectureProofs.FGDuality.AtomicX
