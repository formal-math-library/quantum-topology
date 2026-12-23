/-
For every smoothing there is a choice of upper strands at which the value is known.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Code
import Canon.Lemmas.BorderedKnot.StateSum.Times
import Canon.Lemmas.Knot.CrowellMurasugi.CutDeterminant

/-!
# A climbing choice for every smoothing

The climbing time of a smoothed row diagram lists the visits of its code.  For the choice of
upper strands that it climbs, the value of the state sum is a power of `u` if the smoothing is one
curve and zero otherwise, and the smoothing sum is one or zero.

## Main results

* `BorderedKnot.StateSum.CodeOf.exists_climbing`: the choice and the two values.
-/

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced Knot.CrowellMurasugi Function

variable {w : List (List Elementary)} {o : List (List Bool)} {D : PD} {O : D.Orientation}
variable {R : Type*} [CommRing R] (C : CodeOf w o D O)

namespace CodeOf

/-- In which rows the strand from the upper right end is the upper one. -/
def choice (oX : D.Crossing → Bool) (j : ℕ) : Bool :=
  decide (∃ x, C.row x = j ∧ oX x = C.mixed x)

/-- The choice in the row of a crossing. -/
theorem choice_row (oX : D.Crossing → Bool) (x : D.Crossing) :
    C.choice oX (C.row x) = (oX x == C.mixed x) := by
  have : (∃ y, C.row y = C.row x ∧ oX y = C.mixed y) ↔ oX x = C.mixed x :=
    ⟨fun ⟨y, hy, h⟩ => C.row_injective hy ▸ h, fun h => ⟨x, rfl, h⟩⟩
  rw [choice, decide_eq_decide.2 this]
  exact Bool.beq_eq_decide_eq (oX x) (C.mixed x) |>.symm

/-- The state sum with the crossings of `S` smoothed and the upper visits `(x, oX x)`. -/
def codeValue (u : Rˣ) (S : Finset D.Crossing) (oX : D.Crossing → Bool) : R :=
  value u w o (C.rows S) (C.choice oX)

variable (hd : IsRowDiagram w o)
include hd

/-- **A climbing choice.**  For the visit `v₀` that follows the last minimum and any smoothing
there is a choice of upper strands at which the value is a power of `u` and the smoothing sum
one, if the smoothing is one curve, and at which both vanish otherwise. -/
theorem exists_climbing (u : Rˣ) (z : R)
    (hreach : ∀ g, IsEntering w o g → ∃ n, isCrossEnd w ((Sliced.next w)^[n] g) = true)
    {v₀ : D.Crossing × Bool}
    (hv₀ : ∀ g, IsEntering w o g → g.2.1 = false → levelOf g = w.length - 1 →
      FirstCross w g (C.visitEnd v₀))
    (S : Finset D.Crossing) :
    ∃ oX : D.Crossing → Bool,
      ((∃ T, IsTour (succPerm O) S v₀ T) ∧ (∃ k : ℤ, C.codeValue u S oX = ((u ^ k : Rˣ) : R)) ∧
          smoothingSum v₀ z (succPerm O) S oX = 1) ∨
        (C.codeValue u S oX = 0 ∧ smoothingSum v₀ z (succPerm O) S oX = 0) := by
  classical
  obtain ⟨T, K, s₀, hup₀, hlev₀, hT₀, hTinj, hTstep, hTlater, hTinc, hcases⟩ :=
    exists_time hd (C.rows S)
  set f := stepPerm hd (C.rows S) with hf
  set σ := succ (succPerm O) S with hσ
  set τ : D.Crossing × Bool → ℕ := fun v => T (C.visitPt hd v).1 with hτ
  have hτinj : Injective τ := fun v v' h =>
    C.visitEnd_injective (congrArg Subtype.val (hTinj _ _ h))
  have hiter : ∀ (g : Entering w o) (k : ℕ),
      (∀ i < k, isCrossEnd w ((Sliced.next w)^[i] g.1) = false) →
        ∀ i ≤ k, (f^[i] g).1 = (Sliced.next w)^[i] g.1 := by
    intro g k hk i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have ih := ih (by omega)
      rw [iterate_succ_apply', hf, stepPerm_val, ih, C.stepEnd_of_not_isCrossEnd hd S
        (ih ▸ (f^[i] g).2) (hk i (by omega)), iterate_succ_apply']
  -- the first visit
  obtain ⟨k₀, hk₀lt, hk₀c, hk₀⟩ := hv₀ s₀.1 s₀.2 hup₀ hlev₀
  have hpre : ∀ i ≤ k₀, (f^[i] s₀).1 = (Sliced.next w)^[i] s₀.1 := hiter s₀ k₀ hk₀lt
  have hk₀pt : f^[k₀] s₀ = C.visitPt hd v₀ := Subtype.ext ((hpre k₀ le_rfl).trans hk₀)
  have hfirst : ∀ i, (∀ i' < i, isCrossEnd w (f^[i'] s₀).1 = false) → ∀ v,
      f^[i] s₀ = C.visitPt hd v → i = k₀ := by
    intro i hi v hv
    rcases lt_trichotomy i k₀ with h | h | h
    · have h₁ := hk₀lt i h
      rw [← hpre i h.le, hv, show (C.visitPt hd v).1 = C.visitEnd v from rfl,
        (C.isEntering_visitEnd hd v).2] at h₁
      simp at h₁
    · exact h
    · have h₁ := hi k₀ h
      rw [hk₀pt, show (C.visitPt hd v₀).1 = C.visitEnd v₀ from rfl,
        (C.isEntering_visitEnd hd v₀).2] at h₁
      simp at h₁
  have hne : ∀ i < k₀, f^[i + 1] s₀ ≠ s₀ := by
    intro i hi he
    have h₁ := hk₀lt (k₀ - (i + 1)) (by omega)
    rw [← hpre _ (by omega)] at h₁
    have h₂ : f^[k₀] s₀ = f^[k₀ - (i + 1)] s₀ := by
      conv_lhs => rw [← Nat.sub_add_cancel (show i + 1 ≤ k₀ by omega), iterate_add_apply, he]
    rw [← h₂, hk₀pt, show (C.visitPt hd v₀).1 = C.visitEnd v₀ from rfl,
      (C.isEntering_visitEnd hd v₀).2] at h₁
    simp at h₁
  have hs₀v₀ : f.SameCycle s₀ (C.visitPt hd v₀) :=
    ⟨(k₀ : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hk₀pt⟩
  have hTi : ∀ i ≤ k₀, T (f^[i] s₀).1 = i := by
    intro i hi
    induction i with
    | zero => exact hT₀
    | succ i ih =>
      rw [iterate_succ_apply', hTstep _
        ⟨(i : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
        (by rw [← iterate_succ_apply' f]; exact hne i (by omega)), ih (by omega)]
  have hcycle : ∀ v, f.SameCycle s₀ (C.visitPt hd v) ↔ σ.SameCycle v₀ v := fun v =>
    ⟨fun h => (C.sameCycle_iff hd S v₀ v).1 (hs₀v₀.symm.trans h),
      fun h => hs₀v₀.trans ((C.sameCycle_iff hd S v₀ v).2 h)⟩
  have hmin : ∀ v, τ v₀ ≤ τ v := by
    intro v
    have hτ₀ : τ v₀ = k₀ := by
      simp only [hτ]
      rw [← hk₀pt, hTi k₀ le_rfl]
    rw [hτ₀]
    by_cases h : f.SameCycle s₀ (C.visitPt hd v)
    · by_contra hlt
      have h₁ : f^[τ v] s₀ = C.visitPt hd v := hTinj _ _ (hTi _ (by omega))
      have := hfirst (τ v) (fun i hi => by rw [hpre i (by omega)]; exact hk₀lt i (by omega)) v h₁
      omega
    · have := hTlater _ _ hs₀v₀ h
      rw [← hk₀pt, hTi k₀ le_rfl] at this
      exact this.le
  -- the rank of the visits
  set rk : D.Crossing × Bool → ℕ := fun v => (Finset.univ.filter fun v' => τ v' < τ v).card
    with hrk
  have hmono : ∀ v v', τ v < τ v' → rk v < rk v' := fun v v' h => by
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      omega
    · have := hsub (show v ∈ Finset.univ.filter fun a => τ a < τ v' by simpa using h)
      simp at this
  have hrkinj : Injective rk := fun v v' h => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (hτinj e)) with h₁ | h₁ <;> have := hmono _ _ h₁ <;> omega
  have hlist : IsListing (succPerm O) S v₀ rk := by
    refine ⟨?_, hrkinj, fun v hv hnv₀ => ?_, fun v v' hv hv' => ?_⟩
    · simp only [hrk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      exact not_lt.2 (hmin v)
    · obtain ⟨k, hk, hmid⟩ := C.exists_iterate_succ hd S v
      have hv₁ : f.SameCycle s₀ (C.visitPt hd v) := (hcycle v).2 hv
      have hwrap : ∀ i ≤ k, f^[i + 1] (C.visitPt hd v) ≠ s₀ := by
        intro i hi he
        have h₁ : f^[k - i] s₀ = C.visitPt hd (σ v) := by
          rw [← hk, ← he, ← iterate_add_apply, show k - i + (i + 1) = k + 1 by omega]
        have h₂ := hfirst (k - i) (fun i' hi' => by
          rw [← he, ← iterate_add_apply]
          exact hmid _ (by omega) (by omega)) _ h₁
        rw [h₂, hk₀pt] at h₁
        exact hnv₀ (C.visitEnd_injective (congrArg Subtype.val h₁).symm)
      have hTk : ∀ i ≤ k + 1, T (f^[i] (C.visitPt hd v)).1 = τ v + i := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [iterate_succ_apply', hTstep _ (hv₁.trans
            ⟨(i : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩)
            (by rw [← iterate_succ_apply' f]; exact hwrap i (by omega)), ih (by omega)]
          omega
      have hτσ : τ (σ v) = τ v + (k + 1) := by
        simp only [hτ]
        rw [← hk]
        exact hTk _ le_rfl
      simp only [hrk]
      rw [show (Finset.univ.filter fun v' => τ v' < τ (σ v)) =
          insert v (Finset.univ.filter fun v' => τ v' < τ v) from ?_,
        Finset.card_insert_of_notMem (by simp)]
      ext v'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hτσ]
      constructor
      · intro hlt
        by_contra hne
        rw [not_or, not_lt] at hne
        have hgt : τ v < τ v' := lt_of_le_of_ne hne.2 fun e => hne.1 (hτinj e).symm
        have h₁ := hTinj _ _ ((hTk (τ v' - τ v) (by omega)).trans
          (show τ v + (τ v' - τ v) = T (C.visitPt hd v').1 by
            show τ v + (τ v' - τ v) = τ v'; omega))
        have h₂ := hmid (τ v' - τ v) (by omega) (by omega)
        rw [h₁, show (C.visitPt hd v').1 = C.visitEnd v' from rfl,
          (C.isEntering_visitEnd hd v').2] at h₂
        simp at h₂
      · rintro (rfl | h) <;> omega
    · exact hmono _ _ (hTlater _ _ ((hcycle v).2 hv) fun h => hv' ((hcycle v').1 h))
  set oX : D.Crossing → Bool := fun x => decide (rk (x, false) < rk (x, true)) with hoX
  have hclimbing : IsClimbing S oX rk := by
    intro x _
    have : rk (x, false) ≠ rk (x, true) := fun e => by simpa using congrArg Prod.snd (hrkinj e)
    by_cases h : rk (x, false) < rk (x, true)
    · simp [hoX, h]
    · simp [hoX, h]
      omega
  have hclimb : ∀ i < K, (turnPiece (layer w i)).isCross = true → i ∉ C.rows S →
      if C.choice oX i then
        T (inLeft o i (turnAt (layer w i))) < T (inRight o i (turnAt (layer w i)))
      else T (inRight o i (turnAt (layer w i))) < T (inLeft o i (turnAt (layer w i))) := by
    intro i hi hc hS
    have hilen : i < w.length := by
      rcases hcases with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    obtain ⟨x, rfl⟩ := C.exists_row i hilen hc
    have hx : x ∉ S := fun h => hS (C.row_mem_rows.2 h)
    have hlow : τ (x, !oX x) < τ (x, oX x) := by
      rcases lt_trichotomy (τ (x, !oX x)) (τ (x, oX x)) with h | h | h
      · exact h
      · simpa using congrArg Prod.snd (hτinj h)
      · have := hmono _ _ h
        have := hclimbing x hx
        omega
    have hL : inLeft o (C.row x) (turnAt (layer w (C.row x))) = C.visitEnd (x, !C.mixed x) := by
      rw [C.visitEnd_eq hd, if_neg (by simp)]
    have hR : inRight o (C.row x) (turnAt (layer w (C.row x))) = C.visitEnd (x, C.mixed x) := by
      rw [C.visitEnd_eq hd, if_pos (by simp)]
    rw [C.choice_row, hL, hR]
    simp only [hτ, visitPt] at hlow
    cases h₁ : oX x <;> cases h₂ : C.mixed x <;> rw [h₁] at hlow <;>
      simpa [h₁, h₂] using hlow
  refine ⟨oX, ?_⟩
  have hsum : smoothingSum v₀ z (succPerm O) S oX =
      if ∃ T', IsTour (succPerm O) S v₀ T' then 1 else 0 := by
    rw [smoothingSum, Finset.sum_eq_single S
      (fun S' _ hne => if_neg fun ⟨h1, T', h2, h3⟩ =>
        hne (hlist.eq_of_ascending hclimbing h1 h2 h3))
      (fun hn => absurd (Finset.mem_univ S) hn)]
    refine if_congr ?_ (by simp) rfl
    simp
  rcases hcases with ⟨hK, hall⟩ | ⟨hK, ⟨g, hg⟩, hcl, hlast⟩
  · have htour : IsTour (succPerm O) S v₀ rk :=
      hlist.isTour fun v => (hcycle v).1 (hall _)
    refine Or.inl ⟨⟨rk, htour⟩, ?_, by rw [hsum, if_pos ⟨rk, htour⟩]⟩
    exact exists_value_eq_zpow hd.sliced hd.one_turn hd.oriented hd.ne_nil u
      (fun g hg hlt => hTinc g hg (by omega)) fun i hi => hclimb i (by omega)
  · refine Or.inr ⟨value_eq_zero hd.sliced hd.one_turn hd.oriented u hK hTinc hclimb hcl hlast,
      ?_⟩
    rw [hsum, if_neg]
    rintro ⟨T', hT'⟩
    -- some cycle of the walk avoids the first one, but it passes a visit
    obtain ⟨n, hn⟩ := hreach g.1 g.2
    have hex : ∃ n, isCrossEnd w ((Sliced.next w)^[n] g.1) = true := ⟨n, hn⟩
    set m := Nat.find hex
    have hm := hiter g m (fun i hi => by simpa using Nat.find_min hex hi) m le_rfl
    obtain ⟨v, hv⟩ := C.exists_visitEnd_eq hd (f^[m] g).2 (by rw [hm]; exact Nat.find_spec hex)
    have hgv : f.SameCycle g (C.visitPt hd v) :=
      ⟨(m : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact Subtype.ext hv.symm⟩
    refine hg (((hcycle v).2 ?_).trans hgv.symm)
    have hb : σ^[T' v] v₀ = v := hT'.injective (hT'.iterate (hT'.lt_card v))
    exact ⟨(T' v : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hb⟩

end CodeOf

end BorderedKnot.StateSum
