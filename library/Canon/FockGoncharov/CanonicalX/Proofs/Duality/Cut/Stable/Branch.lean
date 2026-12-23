import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Branch
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Stable.Cut
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Stable.Root

/-!
# Charts with tied weights satisfy the segment criterion

A branch with band leaves is tied when the weight at each node is a large multiple of the class
of the node up to the ties. Tied branches cover a chart when every edge off the bands lies in a
component of two branches, of a branch and a loop, or of two loops. Then the segments of the
leaves have no positive weight.

## Main definitions

* `Stable.value`: the value of the class of a branch.
* `Stable.IsTiedBranch`, `Stable.TiedComponent`: tied branches and components.

## Main results

* `Stable.rightLeftNonpos_of_tiedComponents`: the segment criterion of a tied chart.
-/

namespace ConjectureProofs.FGDuality.Stable

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Cut

variable {E : Type*}

/-- The value of the class of a branch. -/
def value (m : E → ℤ) : Branch E → ℤ
  | .loop l => m l.1
  | .band a b _ => m b.1 + m a.1
  | .node p₁ p₂ t₁ t₂ => value m t₁ + value m t₂ + 2 * (m p₂.1 + m p₁.1)

/-- The branch at `d` has bands of `L` as leaves and is tied by `σ`, which gives the tie of the
class beyond each oriented edge. -/
def IsTiedBranch (L : List (E × E)) (m W : E → ℤ) (σ : E × Bool → ℤ) (K R N : ℤ) :
    Branch E → E × Bool → Prop
  | .loop _, _ => False
  | .band a b _, d => (b.1, a.1) ∈ L ∧ W b.1 + W a.1 = 4 * σ d ∧ Tied K R (m b.1 + m a.1) (σ d)
  | .node p₁ p₂ t₁ t₂, d => (IsOffBands L p₁.1 ∧ IsOffBands L p₂.1) ∧
      (∃ M, NodeBound K R N M (m p₂.1) (m p₁.1) (value m t₁) (value m t₂) (σ d) (σ p₁) (σ p₂) ∧
        W p₁.1 = M + σ d - 2 * σ p₁ ∧ W p₂.1 = -M + σ d - 2 * σ p₂) ∧
      IsTiedBranch L m W σ K R N t₁ p₁ ∧ IsTiedBranch L m W σ K R N t₂ p₂

/-- A component of a chart with tied weights and the set of its edges off the bands. The outer
face has a degree that is not negative, and next to a branch a loop has at most this degree. -/
inductive TiedComponent (Γ : TrivalentRibbonGraph E) (L : List (E × E)) (m W : E → ℤ)
    (σ : E × Bool → ℤ) (K R N : ℤ) : Set E → Prop
  | branches {d : E × Bool} {t t' : Branch E} (hd : IsOffBands L d.1) (ht : t.Hangs Γ d)
      (ht' : t'.Hangs Γ (otherEnd d)) (hs : IsTiedBranch L m W σ K R N t d)
      (hs' : IsTiedBranch L m W σ K R N t' (otherEnd d))
      (hD : 0 ≤ 2 * m d.1 + value m t + value m t') (hK : 2 * R ≤ K)
      (hW : W d.1 = -2 * σ d - 2 * σ (otherEnd d)) :
      TiedComponent Γ L m W σ K R N (insert d.1 {e | e ∈ t.stems ∨ e ∈ t'.stems})
  | hole {d y : E × Bool} {t : Branch E} (hd : IsOffBands L d.1) (hy : IsOffBands L y.1)
      (ht : t.Hangs Γ d) (ht' : (Branch.loop y).Hangs Γ (otherEnd d))
      (hs : IsTiedBranch L m W σ K R N t d) (hm : 0 ≤ m y.1) (hD : 0 ≤ 2 * m d.1 + value m t)
      (hK : R ≤ K) (hW : W d.1 = -2 * σ d) (hW' : W y.1 = 0) :
      TiedComponent Γ L m W σ K R N (insert d.1 {e | e ∈ t.stems ∨ e = y.1})
  | pants {d y y' : E × Bool} (hd : IsOffBands L d.1) (hy : IsOffBands L y.1)
      (hy' : IsOffBands L y'.1) (ht : (Branch.loop y).Hangs Γ d)
      (ht' : (Branch.loop y').Hangs Γ (otherEnd d)) (hm : 0 ≤ m y.1) (hm' : 0 ≤ m y'.1)
      (hD : 0 ≤ 2 * m d.1 + m y.1 + m y'.1) (hW : W d.1 = 0) (hℓ : W y.1 = 0)
      (hℓ' : W y'.1 = 0) :
      TiedComponent Γ L m W σ K R N (insert d.1 {e | e = y.1 ∨ e = y'.1})

variable [Fintype E] [DecidableEq E] {T : TrivalentRibbonGraph E} {m W : E → ℤ}
  {K R N β τ : ℤ}

omit [Fintype E] [DecidableEq E] in
/-- A part contains the vertex at its head, apart from the entering end. -/
theorem Part.rot_mem {d : E × Bool} {S : Set (E × Bool)} (h : Part T m W K R N d β τ S)
    {x : E × Bool} (hx : x ∈ S ∨ x = otherEnd d) : T.rot x ∈ S ∨ T.rot x = otherEnd d := by
  induction h generalizing x with
  | @leaf d y _ h₁ h₂ h₃ _ _ _ =>
    rcases hx with (rfl | rfl) | rfl
    · exact Or.inl (by simp [h₂])
    · exact Or.inr h₃
    · exact Or.inl (by simp [h₁])
  | @node d p₁ p₂ _ _ _ _ _ _ S₁ S₂ h₁ h₂ h₃ _ _ _ _ _ ih₁ ih₂ =>
    have step : ∀ {p : E × Bool} {S' : Set (E × Bool)},
        (∀ {x}, x ∈ S' ∨ x = otherEnd p → T.rot x ∈ S' ∨ T.rot x = otherEnd p) →
        (∀ z, z ∈ S' ∨ z = otherEnd p → z ∈ S₁ ∪ S₂ ∪ {p₁, p₂, otherEnd p₁, otherEnd p₂}) →
        ∀ {x}, x ∈ S' ∨ x = otherEnd p →
          T.rot x ∈ S₁ ∪ S₂ ∪ {p₁, p₂, otherEnd p₁, otherEnd p₂} ∨ T.rot x = otherEnd d :=
      fun ih sub _ hx => Or.inl (sub _ (ih hx))
    have sub₁ : ∀ z, z ∈ S₁ ∨ z = otherEnd p₁ →
        z ∈ S₁ ∪ S₂ ∪ {p₁, p₂, otherEnd p₁, otherEnd p₂} := by
      rintro z (hz | rfl)
      · exact Or.inl (Or.inl hz)
      · simp
    have sub₂ : ∀ z, z ∈ S₂ ∨ z = otherEnd p₂ →
        z ∈ S₁ ∪ S₂ ∪ {p₁, p₂, otherEnd p₁, otherEnd p₂} := by
      rintro z (hz | rfl)
      · exact Or.inl (Or.inr hz)
      · simp
    rcases hx with ((hx | hx) | (rfl | rfl | rfl | rfl)) | rfl
    · exact step ih₁ sub₁ (Or.inl hx)
    · exact step ih₂ sub₂ (Or.inl hx)
    · exact Or.inl (by simp [h₂])
    · exact Or.inr h₃
    · exact step ih₁ sub₁ (Or.inr rfl)
    · exact step ih₂ sub₂ (Or.inr rfl)
    · exact Or.inl (by simp [h₁])

variable {Γ : TrivalentRibbonGraph E} {L : List (E × E)} {σ : E × Bool → ℤ}

omit [Fintype E] in
/-- A tied branch is a part of the cut graph. -/
theorem exists_part (h : IsBands Γ L)
    (hoff : ∀ d : E × Bool, IsOffBands L d.1 → IsOffBands L (Γ.rot d).1 → T.rot d = Γ.rot d)
    (hon : ∀ p ∈ L, ∀ i, ∃ y : E × Bool, (y.1 = p.1 ∨ y.1 = p.2) ∧ T.rot (Γ.rot (p.1, i)) = y ∧
      T.rot y = otherEnd y ∧ T.rot (otherEnd y) = Γ.rot (p.1, i))
    (hb : ∀ p ∈ L, 0 ≤ m p.1 + m p.2) {t : Branch E} {d : E × Bool} (hd : IsOffBands L d.1)
    (ht : t.Hangs Γ d) (hs : IsTiedBranch L m W σ K R N t d) :
    ∃ S, Part T (cutSum L m) (cutSum L W) K R N d (value m t) (σ d) S ∧
      ∀ e ∈ t.stems, ∀ b, (e, b) ∈ S := by
  induction t generalizing d with
  | loop l => exact hs.elim
  | band a b x =>
    obtain ⟨hL, hW, hT⟩ := hs
    obtain ⟨-, -, e3, -, -⟩ := ht
    obtain ⟨y, hy, y1, y2, y3⟩ := hon _ hL b.2
    rw [show ((b.1, b.2) : E × Bool) = b from rfl, e3] at y1 y3
    obtain ⟨m0, m1⟩ := cutSum_of_mem m h.1 hL
    obtain ⟨w0, w1⟩ := cutSum_of_mem W h.1 hL
    have em : cutSum L m y.1 = m b.1 + m a.1 := by rcases hy with e | e <;> rw [e] <;> assumption
    have ew : cutSum L W y.1 = 4 * σ d := by
      rcases hy with e | e <;> rw [e]
      · rw [w0, hW]
      · rw [w1, hW]
    refine ⟨{y, otherEnd y}, ?_, fun e he => absurd he (by simp [Branch.stems])⟩
    show Part T _ _ K R N d (m b.1 + m a.1) _ _
    rw [← em]
    exact .leaf y1 y2 y3 (by rw [em]; exact hb _ hL) ew (by rw [em]; exact hT)
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨e1, e2, e3⟩, g1, g2⟩ := ht
    obtain ⟨⟨o1, o2⟩, ⟨M, hn, hW1, hW2⟩, s1, s2⟩ := hs
    obtain ⟨S₁, P1, c1⟩ := ih₁ o1 g1 s1
    obtain ⟨S₂, P2, c2⟩ := ih₂ o2 g2 s2
    have hod : IsOffBands L (otherEnd d).1 := hd
    have m1 : cutSum L m p₁.1 = m p₁.1 := cutSum_of_isOffBands m o1
    have m2 : cutSum L m p₂.1 = m p₂.1 := cutSum_of_isOffBands m o2
    have w1 : cutSum L W p₁.1 = W p₁.1 := cutSum_of_isOffBands W o1
    have w2 : cutSum L W p₂.1 = W p₂.1 := cutSum_of_isOffBands W o2
    refine ⟨S₁ ∪ S₂ ∪ {p₁, p₂, otherEnd p₁, otherEnd p₂}, ?_, fun e he b => ?_⟩
    · show Part T _ _ K R N d (value m t₁ + value m t₂ + 2 * (m p₂.1 + m p₁.1)) _ _
      rw [← m1, ← m2]
      exact .node ((hoff _ hod (e1.symm ▸ o1)).trans e1)
        ((hoff _ o1 (e2.symm ▸ o2)).trans e2) ((hoff _ o2 (e3.symm ▸ hod)).trans e3) P1 P2
        (by rw [m1, m2]; exact hn) (by rw [w1]; exact hW1) (by rw [w2]; exact hW2)
    · rcases List.mem_cons.1 he with rfl | he
      · rcases p₁ with ⟨f, c⟩
        cases b <;> cases c <;> simp [otherEnd]
      rcases List.mem_cons.1 he with rfl | he
      · rcases p₂ with ⟨f, c⟩
        cases b <;> cases c <;> simp [otherEnd]
      rcases List.mem_append.1 he with he | he
      · exact Or.inl (Or.inl (c1 e he b))
      · exact Or.inl (Or.inr (c2 e he b))

omit [Fintype E] [DecidableEq E] in
/-- A loop with its stem is closed under the rotation. -/
theorem rot_mem_loop {x od y : E × Bool} (h₁ : T.rot od = y) (h₂ : T.rot y = otherEnd y)
    (h₃ : T.rot (otherEnd y) = od) (hx : x ∈ ({y, otherEnd y} : Set (E × Bool)) ∨ x = od) :
    T.rot x ∈ ({y, otherEnd y} : Set (E × Bool)) ∨ T.rot x = od := by
  rcases hx with (rfl | rfl) | rfl
  · exact Or.inl (Or.inr h₂)
  · exact Or.inr h₃
  · exact Or.inl (Or.inl h₁)

/-- **The segment criterion of a chart with tied weights.** -/
theorem rightLeftNonpos_of_tiedComponents (h : IsBands Γ L)
    (hband : ∀ p ∈ L, 0 ≤ m p.1 + m p.2 ∧ m p.1 ≤ 0 ∧ ∀ j : ℕ,
      (j : ℤ) * (m p.1 + m p.2) ≤ 2 * (m p.1 + m p.2) - m p.1 →
        W p.1 + j * (W p.1 + W p.2) ≤ 0)
    (hcover : ∀ e, IsOffBands L e → ∃ C, e ∈ C ∧ TiedComponent Γ L m W σ K R N C) :
    RightLeftNonpos Γ m W := by
  obtain ⟨T, hoff, hon, hloop, hlift⟩ := exists_cut_of_isBand h
  refine hlift m W hband (rightLeftNonpos_of_components (K := K) (R := R) (N := N) fun x => ?_)
  have main : ∀ e, IsOffBands L e → ∃ S, Component T (cutSum L m) (cutSum L W) K R N S ∧
      (∀ b, (e, b) ∈ S) ∧ ∀ z ∈ S, T.rot z ∈ S := by
    intro e he
    obtain ⟨C, heC, hC⟩ := hcover e he
    have part := fun {t : Branch E} {d : E × Bool} =>
      exists_part (T := T) (W := W) (σ := σ) (K := K) (R := R) (N := N) h hoff hon
        (fun p hp => (hband p hp).1) (t := t) (d := d)
    have loop : ∀ {y d : E × Bool}, IsOffBands L d.1 → IsOffBands L y.1 →
        (Branch.loop y).Hangs Γ d →
          T.rot (otherEnd d) = y ∧ T.rot y = otherEnd y ∧ T.rot (otherEnd y) = otherEnd d := by
      intro y d hd hy ⟨e1, e2, e3⟩
      have hod : IsOffBands L (otherEnd d).1 := hd
      have hoy : IsOffBands L (otherEnd y).1 := hy
      exact ⟨(hoff _ hod (e1.symm ▸ hy)).trans e1, (hoff _ hy (e2.symm ▸ hoy)).trans e2,
        (hoff _ hoy (e3.symm ▸ hod)).trans e3⟩
    have off : ∀ v : E → ℤ, ∀ {y : E}, IsOffBands L y → cutSum L v y = v y := fun v _ hy =>
      cutSum_of_isOffBands v hy
    have ends : ∀ y : E × Bool, ∀ b, (y.1, b) = y ∨ (y.1, b) = otherEnd y := fun ⟨f, c⟩ b => by
      cases b <;> cases c <;> simp [otherEnd]
    have close : ∀ (S S' : Set (E × Bool)) (d : E × Bool),
        (∀ {x}, x ∈ S ∨ x = otherEnd d → T.rot x ∈ S ∨ T.rot x = otherEnd d) →
        (∀ {x}, x ∈ S' ∨ x = d → T.rot x ∈ S' ∨ T.rot x = d) →
        ∀ z ∈ S ∪ S' ∪ {d, otherEnd d}, T.rot z ∈ S ∪ S' ∪ {d, otherEnd d} := by
      intro S S' d c c' z hz
      have a : z ∈ S ∨ z = otherEnd d → T.rot z ∈ S ∪ S' ∪ {d, otherEnd d} := fun hz =>
        (c hz).elim (fun e => Or.inl (Or.inl e)) (fun e => by simp [e])
      have a' : z ∈ S' ∨ z = d → T.rot z ∈ S ∪ S' ∪ {d, otherEnd d} := fun hz =>
        (c' hz).elim (fun e => Or.inl (Or.inr e)) (fun e => by simp [e])
      rcases hz with (hz | hz) | (hz | hz)
      exacts [a (Or.inl hz), a' (Or.inl hz), a' (Or.inr hz), a (Or.inr hz)]
    cases hC with
    | @branches d t t' hd ht ht' hs hs' hD hK hW =>
      obtain ⟨S, P, c⟩ := part hd ht hs
      obtain ⟨S', P', c'⟩ := part (d := otherEnd d) hd ht' hs'
      refine ⟨_, .parts P P' (by rw [off m hd]; exact hD) hK (by rw [off W hd]; exact hW),
        fun b => ?_, close S S' d (fun hx => P.rot_mem hx)
          (fun {x} hx => by
            simpa only [otherEnd_otherEnd_eq] using P'.rot_mem (x := x)
              (by rwa [otherEnd_otherEnd_eq]))⟩
      rcases heC with rfl | he' | he'
      · exact Or.inr (ends d b)
      · exact Or.inl (Or.inl (c e he' b))
      · exact Or.inl (Or.inr (c' e he' b))
    | @hole d y t hd hy ht ht' hs hm hD hK hW hW' =>
      obtain ⟨S, P, c⟩ := part hd ht hs
      obtain ⟨l1, l2, l3⟩ := loop (d := otherEnd d) hd hy ht'
      rw [otherEnd_otherEnd_eq] at l1 l3
      refine ⟨_, .hole P l1 l2 l3 (by rw [off m hy]; exact hm) (by rw [off m hd]; exact hD) hK
        (by rw [off W hd]; exact hW) (by rw [off W hy]; exact hW'), fun b => ?_,
          close S _ d (fun hx => P.rot_mem hx) (fun hx => rot_mem_loop l1 l2 l3 hx)⟩
      rcases heC with rfl | he' | rfl
      · exact Or.inr (ends d b)
      · exact Or.inl (Or.inl (c e he' b))
      · exact Or.inl (Or.inr (ends y b))
    | @pants d y y' hd hy hy' ht ht' hm hm' hD hW hℓ hℓ' =>
      obtain ⟨l1, l2, l3⟩ := loop hd hy ht
      obtain ⟨k1, k2, k3⟩ := loop (d := otherEnd d) hd hy' ht'
      rw [otherEnd_otherEnd_eq] at k1 k3
      refine ⟨_, .pants l1 l2 l3 k1 k2 k3 (by rw [off m hy]; exact hm)
        (by rw [off m hy']; exact hm') (by rw [off m hd, off m hy, off m hy']; exact hD)
        (by rw [off W hd]; exact hW) (by rw [off W hy]; exact hℓ) (by rw [off W hy']; exact hℓ'),
          fun b => ?_, close _ _ d (fun hx => rot_mem_loop l1 l2 l3 hx)
            (fun hx => rot_mem_loop k1 k2 k3 hx)⟩
      rcases heC with rfl | rfl | rfl
      · exact Or.inr (ends d b)
      · exact Or.inl (Or.inl (ends y b))
      · exact Or.inl (Or.inr (ends y' b))
  by_cases hx : IsOffBands L x.1
  · obtain ⟨S, hS, he, -⟩ := main _ hx
    exact ⟨S, he x.2, hS⟩
  obtain ⟨p, hp, i, hi⟩ := hloop x hx
  obtain ⟨S, hS, he, hc⟩ := main _ (h.leg_isOffBands hp i)
  have h0 : Γ.rot (p.1, i) ∈ S := he (Γ.rot (p.1, i)).2
  exact ⟨S, hi.elim (fun e => e ▸ hc _ h0) (fun e => e ▸ hc _ (hc _ h0)), hS⟩

end ConjectureProofs.FGDuality.Stable
