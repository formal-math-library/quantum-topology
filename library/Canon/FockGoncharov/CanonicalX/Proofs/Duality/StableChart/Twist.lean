import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Exists
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Face

/-!
# The twist of a point with one leg

Along flips at positive shears the tropical flips are linear: `afterAFlip` on the `A`-space,
`afterFlip` on the exponents. The period of the forced word of a point `a` with one leg fixes
the points of pairing zero with `a` and moves an exponent along the leg vector by a positive
multiple of the value of `a` on it.

## Main definitions

* `afterAFlip`, `afterAChart`: the linear branch of a flip and of a word on the `A`-space.

## Main statements

* `posWord_sum`: a word positive for one member is positive for a sum of compatible points.
* `OneLeg.exists_twist`: the period moves exponents towards the leg.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function AtomicX

variable {E : Type*} [DecidableEq E] [Fintype E]

/-- The branch of the tropical flip of the `A`-space for a shear that is not negative. -/
def afterAFlip (Γ : TrivalentRibbonGraph E) (k : E) (b : E → ℤ) : E → ℤ :=
  update b k (pairing b (afterEnds Γ k) - b k)

/-- The composite of these branches along a word. -/
def afterAChart : TrivalentRibbonGraph E → (E → ℤ) → List E → E → ℤ
  | _, b, [] => b
  | Δ, b, k :: w => afterAChart (Δ.flip k) (afterAFlip Δ k b) w

variable {Γ : TrivalentRibbonGraph E}

/-- The branch of a flip is linear. -/
theorem afterAFlip_add_smul (k : E) (t : ℤ) (a b : E → ℤ) :
    afterAFlip Γ k (a + t • b) = afterAFlip Γ k a + t • afterAFlip Γ k b := by
  funext e
  by_cases he : e = k
  · subst he
    simp only [afterAFlip, update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      pairing_add_left, pairing_smul_left]
    ring
  · simp [afterAFlip, update_of_ne he]

/-- The branches keep the weights. -/
theorem pairing_afterAFlip {k : E} (hk : ¬ Γ.IsLoop k) (b m : E → ℤ) :
    pairing (afterAFlip Γ k b) (afterFlip Γ k m) = pairing b m := by
  rw [afterAFlip, pairing_comm, pairing_update, pairing_comm _ b, afterFlip, pairing_add_right,
    pairing_smul_right, pairing_update, Pi.add_apply, update_self, Pi.smul_apply,
    afterEnds_self Γ k hk, smul_zero, add_zero]
  ring

/-- On a positive word of `a` the branches keep the weights. -/
theorem pairing_afterAChart (w : List E) : ∀ {Γ : TrivalentRibbonGraph E} {a : E → ℤ},
    PosWord Γ a w → ∀ b m : E → ℤ,
      pairing (afterAChart Γ b w) (afterChart Γ m w) = pairing b m := by
  induction w with
  | nil => exact fun _ _ _ => rfl
  | cons k w ih =>
    intro Γ a hw b m
    exact (ih hw.2.2 _ _).trans (pairing_afterAFlip hw.1 b m)

/-- The branch at a positive shear, applied to the point itself. -/
theorem afterAFlip_eq {k : E} (hk : ¬ Γ.IsLoop k) {a : E → ℤ} (h : 0 ≤ shear Γ a k) :
    afterAFlip Γ k a = tropAFlip Γ k a :=
  (tropAFlip_eq_update_afterEnds Γ k hk a h).symm

/-- The shear turns one branch into the other. -/
theorem shear_afterAFlip {k : E} (hk : ¬ Γ.IsLoop k) {a : E → ℤ} (ha : 0 < shear Γ a k)
    (b : E → ℤ) : shear (Γ.flip k) (afterAFlip Γ k b) = afterFlip Γ k (shear Γ b) := by
  have key : ∀ c, 0 ≤ shear Γ c k →
      shear (Γ.flip k) (afterAFlip Γ k c) = afterFlip Γ k (shear Γ c) := fun c hc => by
    rw [afterAFlip_eq hk hc, shear_tropAFlip, afterFlip_eq_tropXFlip Γ hk hc]
  have hb : 0 ≤ shear Γ (b + |shear Γ b k| • a) k := by
    simp only [shear_add, shear_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [neg_abs_le (shear Γ b k), abs_nonneg (shear Γ b k)]
  have h1 := key _ hb
  simp only [afterAFlip_add_smul, shear_add, shear_smul, afterFlip_add, afterFlip_smul,
    key a ha.le] at h1
  exact add_right_cancel h1

/-- On a positive word the shear turns one branch into the other. -/
theorem shear_afterAChart (w : List E) : ∀ {Γ : TrivalentRibbonGraph E} {a : E → ℤ},
    PosWord Γ a w → ∀ b : E → ℤ,
      shear (flips Γ w) (afterAChart Γ b w) = afterChart Γ (shear Γ b) w := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons k w ih =>
    intro Γ a hw b
    show shear (flips (Γ.flip k) w) (afterAChart (Γ.flip k) _ w) = _
    rw [ih hw.2.2, shear_afterAFlip hw.1 hw.2.1]
    rfl

/-- A word positive for one member is positive for a sum of compatible points, and there the
chart change of every member and of the sum is the linear branch. -/
theorem posWord_sum {ι : Type*} [Fintype ι] {c : ι → ℤ} (hc : ∀ i, 0 ≤ c i) {i₀ : ι}
    (h₀ : 0 < c i₀) (w : List E) : ∀ {Γ : TrivalentRibbonGraph E} {g : ι → E → ℤ},
      (∀ i, Compatible Γ (g i₀) (g i)) → PosWord Γ (g i₀) w →
        PosWord Γ (∑ i, c i • g i) w ∧
          (∀ i, tropAChart Γ (g i) w = afterAChart Γ (g i) w) ∧
          tropAChart Γ (∑ i, c i • g i) w = ∑ i, c i • tropAChart Γ (g i) w := by
  induction w with
  | nil => exact fun _ _ => ⟨trivial, fun _ => rfl, rfl⟩
  | cons k w ih =>
    intro Γ g hg hw
    obtain ⟨hk, hpos, hw⟩ := hw
    have hi : ∀ i, 0 ≤ shear Γ (g i) k := fun i => by
      have := (hg i).mul_nonneg k
      nlinarith
    have hsum : ∀ e, shear Γ (∑ i, c i • g i) e = ∑ i, c i * shear Γ (g i) e := fun e => by
      simp only [shear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hs : 0 < shear Γ (∑ i, c i • g i) k := by
      rw [hsum]
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (hi i))
        ⟨i₀, Finset.mem_univ _, mul_pos h₀ hpos⟩
    have hstep : tropAFlip Γ k (∑ i, c i • g i) = ∑ i, c i • tropAFlip Γ k (g i) := by
      funext e
      simp only [← afterAFlip_eq hk hs.le, ← afterAFlip_eq hk (hi _), afterAFlip,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases he : e = k
      · subst he
        simp only [update_self, mul_sub, Finset.sum_sub_distrib, pairing, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      · simp [update_of_ne he]
    obtain ⟨h1, h2, h3⟩ := ih (g := fun i => tropAFlip Γ k (g i)) (fun i => (hg i).flip k) hw
    refine ⟨⟨hk, hs, hstep ▸ h1⟩, fun i => ?_, ?_⟩
    · show tropAChart _ (tropAFlip Γ k (g i)) w = afterAChart _ (afterAFlip Γ k (g i)) w
      rw [afterAFlip_eq hk (hi i)]
      exact h2 i
    · show tropAChart _ (tropAFlip Γ k _) w = _
      rw [hstep]
      exact h3

variable {a : E → ℤ} {u : E × Bool} {M : ℤ}

/-- Along the forced word, a vector that is one more at the leg than after it loses at least one
at the flipped edge. -/
theorem exists_afterAChart_legWord (n : ℕ) : ∀ {s : LegState E} {a c : E → ℤ},
    OneLeg s.1 a s.2.1 M → s.2.2 s.2.1.1 = s.2.2 (legBack s.1 s.2.1) →
      c s.2.1.1 = c (legBack s.1 s.2.1) + 1 → ∀ k₀, (∀ e, c e ≤ 0) → c k₀ ≤ -1 →
      ∃ c' : E → ℤ, c' k₀ ≤ -1 ∧ (∀ e, c' e ≤ 0) ∧
        c' (legStep^[n] s).2.1.1 = c' (legBack (legStep^[n] s).1 (legStep^[n] s).2.1) + 1 ∧
        (∀ e, e ∉ legWord s n → c' e = c e) ∧
        ∀ (b : E → ℤ) (D : ℤ), afterAChart s.1 (b ∘ s.2.2 + D • c) (legWord s n) =
          b ∘ (legStep^[n] s).2.2 + D • c' := by
  induction n with
  | zero =>
    exact fun _ _ hc k₀ hle hk₀ => ⟨_, hk₀, hle, hc, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro s a c h hπ hc k₀ hle hk₀
    obtain ⟨-, kp, -⟩ := IXFlip.ends_ne s.1 s.2.1.1 rfl h.not_isLoop
    set c₁ := update c s.2.1.1 (c (s.1.rot s.2.1).1 - 1) with hc₁
    have hle₁ : ∀ e, c₁ e ≤ 0 := fun e => by
      by_cases he : e = s.2.1.1
      · have := hle (s.1.rot s.2.1).1
        simp only [hc₁, he, update_self]
        omega
      · simpa [hc₁, update_of_ne he] using hle e
    have hk₁ : c₁ k₀ ≤ -1 := by
      by_cases he : k₀ = s.2.1.1
      · have := hle (s.1.rot s.2.1).1
        simp only [hc₁, he, update_self]
        omega
      · simpa [hc₁, update_of_ne he] using hk₀
    have hinv : c₁ (legStep s).2.1.1 = c₁ (legBack (legStep s).1 (legStep s).2.1) + 1 := by
      show c₁ (s.1.rot s.2.1).1 = c₁ (legBack (s.1.flip s.2.1.1) (otherEnd (s.1.rot s.2.1))) + 1
      rw [legBack_legStep h.not_isLoop, hc₁, update_of_ne kp, update_self]
      ring
    obtain ⟨c', h1, h2, h3, h4, h5⟩ :=
      ih (s := legStep s) h.flip (legStep_values s h.not_isLoop) hinv k₀ hle₁ hk₁
    refine ⟨c', h1, h2, h3, fun e he => ?_, fun b D => ?_⟩
    · rw [legWord, List.mem_cons, not_or] at he
      rw [h4 e he.2, hc₁, update_of_ne he.1]
    show afterAChart (s.1.flip s.2.1.1) (afterAFlip s.1 s.2.1.1 _) _ = _
    rw [iterate_succ_apply]
    refine Eq.trans ?_ (h5 b D)
    congr 1
    obtain ⟨Δ, ⟨k, i⟩, π⟩ := s
    funext e
    by_cases he : e = k
    · subst he
      have hπ' := congrArg b hπ
      cases i <;> simp [afterAFlip, pairing_afterEnds, legStep, legBack, otherEnd, hc₁] at hπ' hc ⊢
        <;> rw [hπ', hc] <;> ring
    · simp [afterAFlip, legStep, hc₁, update_of_ne he]

/-- The forced word flips edges where coordinates without negative corners do not vanish. -/
theorem OneLeg.apply_ne_zero_of_mem_legWord (n : ℕ) : ∀ {s : LegState E} {a : E → ℤ},
    OneLeg s.1 a s.2.1 M → HasNonnegCorners s.1 a → ∀ e ∈ legWord s n, a e ≠ 0 := by
  induction n with
  | zero => exact fun _ _ e he => absurd he (by simp [legWord])
  | succ n ih =>
    intro s a h ha e he h0
    by_cases hek : e = s.2.1.1
    · subst hek
      have := h.shear_self
      have := h.pos
      have := shear_eq_zero_of_apply_eq_zero ha h0
      omega
    · rw [legWord, List.mem_cons] at he
      exact ih (s := legStep s) h.flip (ha.flip h.not_isLoop) e (he.resolve_left hek)
        ((tropAFlip_of_ne _ _ _ e hek).trans h0)

/-- **The twist.** For a point with one leg and without negative corners, on whose support only
zero has shear zero, the period of the forced word is positive, gives back the graph, fixes the
points of pairing zero with it and moves exponents along the leg vector by a fixed positive
multiple of its value on them. -/
theorem OneLeg.exists_twist (h : OneLeg Γ a u M) (ha : HasNonnegCorners Γ a)
    (hrig : ∀ x : E → ℤ, (∀ e, a e = 0 → x e = 0) → shear Γ x = 0 → x = 0) :
    ∃ w : List E, PosWord Γ a w ∧ flips Γ w = Γ ∧
      (∀ b : E → ℤ, pairing b (shear Γ a) = 0 → afterAChart Γ b w = b) ∧
      ∃ c : ℤ, 0 < c ∧ ∀ m : E → ℤ, ∃ φ : ℤ, M * φ = c * pairing a m ∧
        afterChart Γ m w = m + φ • legVector Γ u := by
  obtain ⟨P, hP, hper⟩ := h.exists_iterate_eq
  obtain ⟨P, rfl⟩ : ∃ n, P = n + 1 := ⟨P - 1, by omega⟩
  obtain ⟨-, kp, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h.not_isLoop
  set s := legStart Γ u with hs
  have hπ : s.2.2 u.1 = s.2.2 (legBack Γ u) := by
    simp [hs, legStart, legBack, update_of_ne kr]
  set k₀ := u.1 with hk₀
  -- the first flip makes the transversal vector nonpositive
  set c₁ : E → ℤ := update (Pi.single k₀ 1) k₀ ((Pi.single k₀ 1 : E → ℤ) (Γ.rot u).1 - 1) with hc₁
  have hfirst : ∀ e, c₁ e ≤ 0 := fun e => by
    by_cases he : e = k₀
    · simp [hc₁, he, kp]
    · simp [hc₁, he]
  have hinv : c₁ (legStep s).2.1.1 = c₁ (legBack (legStep s).1 (legStep s).2.1) + 1 := by
    show c₁ (Γ.rot u).1 = c₁ (legBack (Γ.flip u.1) (otherEnd (Γ.rot u))) + 1
    rw [legBack_legStep h.not_isLoop, hc₁, update_of_ne kp, update_self]
    simp [hk₀]
  obtain ⟨c', hc1, -, hc3, hc4, hc5⟩ := exists_afterAChart_legWord P (s := legStep s) h.flip
    (legStep_values s h.not_isLoop) hinv k₀ hfirst (by simp [hc₁, kp])
  have hper' : legStep^[P] (legStep s) = s := hper
  rw [hper'] at hc3 hc5
  set w := legWord s (P + 1) with hw
  obtain ⟨hpw, hfl, hleg⟩ := h.legWord_spec (P + 1) (s := s)
  replace hpw : PosWord Γ a w := hpw
  replace hfl : flips Γ w = (legStep^[P + 1] s).1 := hfl
  have hflw : flips Γ w = Γ := hfl.trans (by rw [hper]; rfl)
  -- the linear branch of the period
  set U := c' - Pi.single k₀ 1 with hU
  have hC : ∀ b : E → ℤ, afterAChart Γ b w = b + (b k₀ - b (legBack Γ u)) • U := by
    intro b
    set D := b k₀ - b (legBack Γ u) with hD
    have hstep : afterAFlip Γ k₀ b = b ∘ (legStep s).2.2 + D • c₁ := by
      obtain ⟨k, i⟩ := u
      funext e
      by_cases he : e = k
      · subst he
        have kp' : (Γ.rot (e, i)).1 ≠ e := kp
        cases i <;> simp [afterAFlip, pairing_afterEnds, hs, legStart, legStep, legBack, otherEnd,
          hc₁, hD, hk₀, kp'] at kp' ⊢ <;> ring
      · simp [afterAFlip, hs, legStart, legStep, hc₁, hk₀, he]
    show afterAChart (Γ.flip k₀) (afterAFlip Γ k₀ b) (legWord (legStep s) P) = _
    rw [hstep]
    refine (hc5 b D).trans ?_
    funext e
    by_cases he : e = k₀
    · simp [hs, legStart, hU, he, hD, ← hk₀]
      ring
    · simp [hs, legStart, hU, he, ← hk₀]
  have hUk : U k₀ ≤ -2 := by
    simp only [hU, Pi.sub_apply, Pi.single_eq_same]
    omega
  have hUz : U k₀ = U (legBack Γ u) := by
    have : c' k₀ = c' (legBack Γ u) + 1 := hc3
    simp [hU, show legBack Γ u ≠ k₀ from kr]
    omega
  have hsupp : ∀ e, a e = 0 → U e = 0 := fun e he => by
    have hne : e ∉ w := fun hm => h.apply_ne_zero_of_mem_legWord (P + 1) (s := s) ha e hm he
    rw [hw, legWord, List.mem_cons, not_or] at hne
    have hek : e ≠ k₀ := hne.1
    simp [hU, hc4 e hne.2, hc₁, hek]
  have hH : ∀ b : E → ℤ, b k₀ = b (legBack Γ u) → afterAChart Γ b w = b := fun b hb => by
    rw [hC, hb, sub_self, zero_smul, add_zero]
  -- an exponent moves along the leg vector
  have hL : ∀ m : E → ℤ, afterChart Γ m w = m + (-pairing U m) • legVector Γ u := by
    intro m
    set d := afterChart Γ m w - m with hd
    have hperp : ∀ b : E → ℤ, b k₀ = b (legBack Γ u) → pairing b d = 0 := fun b hb => by
      have h1 := pairing_afterAChart w hpw b m
      rw [hH b hb] at h1
      rw [hd, pairing_sub_right, h1, sub_self]
    have hoff : ∀ e, e ≠ k₀ → e ≠ legBack Γ u → d e = 0 := fun e he hz => by
      have := hperp (Pi.single e 1) (by simp [Ne.symm he, Ne.symm hz])
      rwa [pairing_comm, pairing_single, mul_one] at this
    have hsum : d k₀ + d (legBack Γ u) = 0 := by
      have := hperp (Pi.single k₀ 1 + Pi.single (legBack Γ u) 1)
        (by
          simp [show legBack Γ u ≠ k₀ from kr, Ne.symm (show legBack Γ u ≠ k₀ from kr)])
      rwa [pairing_comm, pairing_add_right, pairing_single, pairing_single, mul_one,
        mul_one] at this
    have hdv : d = d k₀ • legVector Γ u := by
      funext e
      simp only [legVector, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hk₀]
      by_cases he : e = k₀
      · simp [he, Ne.symm (show legBack Γ u ≠ k₀ from kr)]
      by_cases hz : e = legBack Γ u
      · subst hz
        simp [he]
        omega
      · simp [he, hz, hoff e he hz]
    have hm : afterChart Γ m w = m + d := by simp [hd]
    have h1 := pairing_afterAChart w hpw (Pi.single k₀ 1) m
    rw [hC, hm] at h1
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show legBack Γ u ≠ k₀ from kr), sub_zero,
      one_smul, pairing_add_left, pairing_add_right, pairing_comm (Pi.single k₀ 1 : E → ℤ),
      pairing_single, mul_one] at h1
    have h2 : pairing U d = 0 := by
      rw [hdv, pairing_smul_right, legVector, pairing_sub_right, pairing_single, pairing_single,
        mul_one, mul_one, ← hk₀, hUz, sub_self, mul_zero]
    rw [hm, show -pairing U m = d k₀ by omega, ← hdv]
  -- the moving vector is a negative multiple of the point
  have hsh : shear Γ U = (-pairing U (shear Γ (Pi.single k₀ 1))) • legVector Γ u := by
    have h1 := shear_afterAChart w hpw (Pi.single k₀ 1)
    rw [hflw, hC, hL, shear_add, shear_smul] at h1
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show legBack Γ u ≠ k₀ from kr), sub_zero,
      one_smul] at h1
    exact add_left_cancel h1
  set σ := -pairing U (shear Γ (Pi.single k₀ 1))
  have hX : M • U - σ • a = 0 := hrig _ (fun e he => by simp [hsupp e he, he])
    (by rw [shear_sub, shear_smul, shear_smul, hsh, h.shear_eq_smul, smul_smul, smul_smul,
      mul_comm, sub_self])
  have hk : M * U k₀ = σ * a k₀ := by
    have := congrFun hX k₀
    simpa [sub_eq_zero] using this
  have hpos := ha.nonneg k₀
  refine ⟨w, hpw, hflw, fun b hb => hH b (h.apply_eq hb), -σ, ?_, fun m => ⟨-pairing U m, ?_, hL m⟩⟩
  · have hM := h.pos
    nlinarith
  · have := congrArg (pairing · m) (sub_eq_zero.1 hX)
    simp only [pairing_smul_left] at this
    linarith

end ConjectureProofs.FGDuality.StableChart
