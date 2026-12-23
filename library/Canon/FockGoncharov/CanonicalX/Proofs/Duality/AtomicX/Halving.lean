import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Band
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# Leaves of half a shear

The leaves of twice a point of the `X`-space lie in pairs over those of the point: halving the
position of a piece commutes with following the leaf. For a point of the `A`-space the leaves of
the shear that turn to both sides are the strands, and there are none along an edge with the
coordinate zero when no weight through a corner is negative.

## Main results

* `half_iterate`: halving commutes with following a leaf.
* `exists_strand_of_leftRight`, `exists_strand_of_turns`: the pieces that are strands.
* `width_eq_zero`, `shear_width`: the widths of the bands.
-/

namespace ConjectureProofs.FGDuality.AtomicX

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IA

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The lamination with the coordinates `a`. -/
abbrev lam (a : E → ℤ) : ATropicalPoint Γ :=
  ATropicalPoint.ofCoord a

section Halving

omit [Fintype E] [DecidableEq E] in
/-- The piece over which a piece of the doubled point lies. -/
def half (p : (E × Bool) × ℤ) : (E × Bool) × ℤ :=
  (p.1, p.2 / 2)

/-- Halving commutes with following a leaf. -/
theorem half_leafNext (y : E → ℤ) (p : (E × Bool) × ℤ) :
    half (leafNext Γ ((2 : ℤ) • y) p) = leafNext Γ y (half p) := by
  rcases lt_or_ge p.2 0 with h | h
  · rw [leafNext_of_neg Γ _ h, leafNext_of_neg Γ y (show (half p).2 < 0 by
      simp only [half]; omega)]
    refine Prod.ext rfl ?_
    simp only [half, Pi.smul_apply, smul_eq_mul]
    omega
  · rw [leafNext_of_nonneg Γ _ h, leafNext_of_nonneg Γ y (show 0 ≤ (half p).2 by
      simp only [half]; omega)]
    refine Prod.ext rfl ?_
    simp only [half, Pi.smul_apply, smul_eq_mul]
    omega

/-- Halving commutes with following a leaf for several steps. -/
theorem half_iterate (y : E → ℤ) (p : (E × Bool) × ℤ) (n : ℕ) :
    half ((leafNext Γ ((2 : ℤ) • y))^[n] p) = (leafNext Γ y)^[n] (half p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', half_leafNext, ih]

end Halving

section Band

variable {Γ} (l : ATropicalPoint Γ)

/-- A piece below the band turns left for ever. -/
theorem iterate_snd_neg_of_below {p : (E × Bool) × ℤ} (hp : p.2 < -(l.bundle p.1 : ℤ)) (n : ℕ) :
    ((leafNext Γ (shear Γ l.coord))^[n] p).2 < 0 := by
  induction n generalizing p with
  | zero => simp only [Function.iterate_zero_apply]; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih ?_
    rw [leafNext_of_neg Γ _ (show p.2 < 0 by omega)]
    simp only
    rw [shear_left]
    omega

/-- A piece that is not below or above the band is the piece of a strand. -/
theorem exists_strand_of_mem_band {p : (E × Bool) × ℤ} (h₁ : -(l.bundle p.1 : ℤ) ≤ p.2)
    (h₂ : p.2 < l.bundle (otherEnd (Γ.right p.1))) : ∃ t ∈ l.strands, piece l t = p := by
  refine ⟨(p.1, (p.2 + l.bundle p.1).toNat), (mem_strands l _).2 ?_, Prod.ext rfl ?_⟩
  · show (p.2 + l.bundle p.1).toNat < l.width p.1
    unfold ATropicalPoint.width
    omega
  · simp only [piece]
    omega

/-- A piece from which the leaf turns to both sides is the piece of a strand. -/
theorem exists_strand_of_turns {p : (E × Bool) × ℤ}
    (hL : ∃ n, ((leafNext Γ (shear Γ l.coord))^[n] p).2 < 0)
    (hR : ∃ n, 0 ≤ ((leafNext Γ (shear Γ l.coord))^[n] p).2) :
    ∃ t ∈ l.strands, piece l t = p := by
  refine exists_strand_of_mem_band l ?_ ?_
  · obtain ⟨n, hn⟩ := hR
    by_contra h
    exact absurd (iterate_snd_neg_of_below l (not_le.1 h) n) (not_lt.2 hn)
  · obtain ⟨n, hn⟩ := hL
    by_contra h
    exact absurd (iterate_snd_nonneg_of_above l (not_lt.1 h) n) (not_le.2 hn)

/-- A segment that is entered by a left turn and left by a right turn consists of strands. -/
theorem exists_strand_of_leftRight {p : (E × Bool) × ℤ} (hp : p.2 < shear Γ l.coord p.1.1)
    {n : ℕ} (hn : 0 ≤ ((leafNext Γ (shear Γ l.coord))^[n] p).2) :
    ∃ t ∈ l.strands, piece l t = p := by
  refine exists_strand_of_mem_band l ?_ ?_
  · by_contra h
    exact absurd (iterate_snd_neg_of_below l (not_le.1 h) n) (not_lt.2 hn)
  · obtain ⟨d, hd⟩ := Γ.left.surjective p.1
    rw [← hd, shear_left] at hp
    rw [← hd]
    have h1 := width_left l d
    have h2 : l.width (Γ.left d) =
        l.bundle (Γ.left d) + l.bundle (otherEnd (Γ.right (Γ.left d))) := rfl
    omega

/-- A leaf through a strand turns to both sides. -/
theorem exists_turns {t : (E × Bool) × ℕ} (ht : t ∈ l.strands) :
    (∃ n, ((leafNext Γ (shear Γ l.coord))^[n] (piece l t)).2 < 0) ∧
      ∃ n, 0 ≤ ((leafNext Γ (shear Γ l.coord))^[n] (piece l t)).2 := by
  simp only [piece_iterate]
  exact ⟨exists_left_turn l ht, exists_right_turn l t⟩

/-- When both pieces over each of the pieces in `P` on an oriented edge are pieces of strands,
twice as many strands as pieces lie over them. -/
theorem card_filter_half (P : Finset ((E × Bool) × ℤ)) (d : E × Bool)
    (hP : ∀ p ∈ P, p.1 = d → ∀ q, half q = p → ∃ t ∈ l.strands, piece l t = q) :
    ((Finset.range (l.width d)).filter fun j => half (piece l (d, j)) ∈ P).card =
      2 * (P.filter fun p => p.1 = d).card := by
  have hb : ∀ p ∈ P.filter (fun p => p.1 = d), ∀ b : ℤ, 0 ≤ b → b < 2 →
      ∃ k, k < l.width d ∧ piece l (d, k) = (d, 2 * p.2 + b) := by
    intro p hp b hb0 hb1
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨⟨d', k⟩, ht, he⟩ := hP p hp1 hp2 (d, 2 * p.2 + b)
      (Prod.ext hp2.symm (by simp only [half]; omega))
    obtain rfl : d' = d := congrArg Prod.fst he
    exact ⟨k, (mem_strands l _).1 ht, he⟩
  rw [Nat.mul_comm, show (2 : ℕ) = (Finset.Ico (0 : ℤ) 2).card from rfl, ← Finset.card_product]
  symm
  refine Finset.card_nbij' (fun pb => (2 * pb.1.2 + pb.2 + l.bundle d).toNat)
    (fun j => (half (piece l (d, j)), (piece l (d, j)).2 % 2)) ?_ ?_ ?_ ?_
  · rintro ⟨p, b⟩ hpb
    simp only [Finset.coe_product, Finset.coe_Ico, Set.mem_prod, Finset.mem_coe,
      Set.mem_Ico] at hpb
    obtain ⟨k, hk, he⟩ := hb p hpb.1 b hpb.2.1 hpb.2.2
    have hk2 := congrArg Prod.snd he
    simp only [piece] at hk2
    have hkk : (2 * p.2 + b + (l.bundle d : ℤ)).toNat = k := by omega
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, hkk]
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hpb.1
    refine ⟨hk, ?_⟩
    rwa [he, show half ((d, 2 * p.2 + b) : (E × Bool) × ℤ) = p from
      Prod.ext hp2.symm (by simp only [half]; omega)]
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    simp only [Finset.coe_product, Finset.coe_Ico, Set.mem_prod, Finset.mem_coe,
      Finset.mem_filter, Set.mem_Ico]
    exact ⟨⟨hj.2, rfl⟩, by omega, by omega⟩
  · rintro ⟨p, b⟩ hpb
    simp only [Finset.coe_product, Finset.coe_Ico, Set.mem_prod, Finset.mem_coe,
      Set.mem_Ico] at hpb
    obtain ⟨k, -, he⟩ := hb p hpb.1 b hpb.2.1 hpb.2.2
    have hk2 := congrArg Prod.snd he
    simp only [piece] at hk2
    obtain ⟨-, hp2⟩ := Finset.mem_filter.1 hpb.1
    refine Prod.ext (Prod.ext hp2.symm ?_) ?_ <;> simp only [half, piece] <;> omega
  · intro j _
    simp only [half, piece]
    omega

/-- The widths have twice the shear of the coordinates. -/
theorem shear_width : shear Γ (fun e => (l.width (e, false) : ℤ)) = (2 : ℤ) • shear Γ l.coord := by
  let w : Γ.Hole → ℤ := fun P => l.loopWeight P.out
  have hw : ∀ d, l.loopWeight d = w (Γ.hole d) := fun d =>
    loopWeight_eq_of_hole_eq l (Quotient.out_eq (Γ.hole d)).symm
  rw [show (fun e => (l.width (e, false) : ℤ)) = (2 : ℤ) • l.coord -
      (fun e => w (Γ.hole (e, false)) + w (Γ.hole (e, true))) from funext fun e => ?_,
    shear_sub, shear_smul, shear_holeLoops, sub_zero]
  have h := width_add_loopWeight l (e, false)
  rw [hw, hw, show otherEnd (e, false) = (e, true) from rfl] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

end Band

section Corners

omit [Fintype E] [DecidableEq E] in
/-- At every vertex the coordinates satisfy the triangle inequalities: no weight through a
corner is negative. -/
def HasNonnegCorners (a : E → ℤ) : Prop :=
  ∀ f : E × Bool, a f.1 ≤ a (Γ.rot f).1 + a (Γ.rot (Γ.rot f)).1

variable {Γ}

omit [Fintype E] [DecidableEq E] in
/-- Coordinates without negative corners are not negative. -/
theorem HasNonnegCorners.nonneg {a : E → ℤ} (h : HasNonnegCorners Γ a) (e : E) : 0 ≤ a e := by
  have h1 := h (Γ.rot (e, false))
  have h2 := h (Γ.rot (Γ.rot (e, false)))
  simp only [Γ.rot_rot_rot] at h1 h2
  linarith

/-- Coordinates without negative corners have no negative loop weight. -/
theorem HasNonnegCorners.loopWeight_nonneg {a : E → ℤ} (h : HasNonnegCorners Γ a)
    (d : E × Bool) : 0 ≤ (ATropicalPoint.ofCoord a : ATropicalPoint Γ).loopWeight d := by
  refine Finset.le_inf' _ _ fun b _ => ?_
  have h1 := h (Γ.right b)
  have e1 : Γ.rot (Γ.right b) = Γ.left b := by
    rw [right_apply, ← rot_left Γ b, Γ.rot_rot_rot]
  rw [e1, rot_left, show (otherEnd b).1 = b.1 from rfl] at h1
  unfold ATropicalPoint.corner
  rw [coord_ofCoord]
  linarith

/-- Coordinates without negative corners have no strands along an edge with the coordinate
zero. -/
theorem HasNonnegCorners.width_eq_zero {a : E → ℤ} (h : HasNonnegCorners Γ a) {d : E × Bool}
    (hd : a d.1 = 0) : (ATropicalPoint.ofCoord a : ATropicalPoint Γ).width d = 0 := by
  have h1 := width_add_loopWeight (ATropicalPoint.ofCoord a : ATropicalPoint Γ) d
  rw [coord_ofCoord, hd] at h1
  have h2 := h.loopWeight_nonneg d
  have h3 := h.loopWeight_nonneg (otherEnd d)
  omega

end Corners

end ConjectureProofs.FGDuality.AtomicX
