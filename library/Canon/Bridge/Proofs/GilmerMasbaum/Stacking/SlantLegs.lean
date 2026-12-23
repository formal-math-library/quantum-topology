/-
The legs of two layered sheets around one pushed leg.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.LayerPush
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.CrossingTangle
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.WindowFlatten

/-!
# A pushed leg among the others

When the upper leg just to the right of a lower one is pushed to the left of it, it is a slanted
path over a range of levels, crosses that lower leg once, and meets no other.

## Main definitions

* `Canon.BHMVPlanar.upperLegs`: the legs of the upper sheet with one of them slanted.

## Main results

* `Canon.BHMVPlanar.exists_exchanged_places`: the places after the exchange;
* `Canon.BHMVPlanar.exists_slant`: a share that makes the pushed leg such a path;
* `Canon.BHMVPlanar.shiftMap_image`: the upper sheet with its legs after the push;
* `Canon.BHMVPlanar.IsSlant.upperLegs_window`: the legs at the crossing.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon.BHMVPlanar

/-- A place just to the left of one place, to the right of those before. -/
lemma exists_place_before {N : ℕ} {z : Fin N → ℝ} (hz : StrictMono z) (k : Fin N)
    (hk : 0 < z k) : ∃ l, 0 < l ∧ l < z k ∧ ∀ r < k, z r < l := by
  have h : ∀ᶠ l in 𝓝[<] z k, 0 < l ∧ l < z k ∧ ∀ r < k, z r < l := by
    refine (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hk)).and
      (eventually_mem_nhdsWithin.and (eventually_all.2 fun r => ?_))
    by_cases hr : r < k
    · exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (hz hr))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hr
  exact h.exists

/-- New places for a neighbouring pair: the left one moved a little left, the right one to the
former place of the left one. -/
theorem exists_exchanged_places {N : ℕ} {z : Fin N → ℝ} (hz : StrictMono z) {W : ℝ}
    (hmem : ∀ p, z p ∈ Ioo 0 W) {k k' : Fin N} (hk : (k' : ℕ) = k + 1) :
    ∃ z' : Fin N → ℝ, StrictMono z' ∧ (∀ p, z' p ∈ Ioo 0 W) ∧ z' k < z k ∧ z' k' = z k ∧
      ∀ p, p ≠ k → p ≠ k' → z' p = z p := by
  have hkk : k < k' := Fin.lt_def.2 (by omega)
  obtain ⟨l, hl0, hla, hlr⟩ := exists_place_before hz k (hmem k).1
  set z' := Function.update (Function.update z k l) k' (z k) with hz'
  have h₁ : z' k = l := by simp [hz', hkk.ne]
  have h₂ : z' k' = z k := by simp [hz']
  have ho : ∀ p, p ≠ k → p ≠ k' → z' p = z p := fun p hp hp' => by simp [hz', hp, hp']
  have hlt : ∀ p, p ≠ k → p ≠ k' → p < k ∨ k' < p := fun p hp hp' => by
    have := Fin.val_ne_of_ne hp
    have := Fin.val_ne_of_ne hp'
    simp only [Fin.lt_def]
    omega
  refine ⟨z', fun p q hpq => ?_, fun p => ?_, by rwa [h₁], h₂, ho⟩
  · by_cases hp : p = k
    · subst hp
      rw [h₁]
      by_cases hq : q = k'
      · subst hq; rwa [h₂]
      · rw [ho q hpq.ne' hq]; exact hla.trans (hz hpq)
    by_cases hp' : p = k'
    · subst hp'
      rw [h₂, ho q (hkk.trans hpq).ne' hpq.ne']
      exact hz (hkk.trans hpq)
    rw [ho p hp hp']
    by_cases hq : q = k
    · subst hq; rw [h₁]; exact hlr p hpq
    by_cases hq' : q = k'
    · subst hq'
      rcases hlt p hp hp' with h' | h'
      · rw [h₂]; exact hz h'
      · exact absurd hpq h'.not_gt
    rw [ho q hq hq']
    exact hz hpq
  · by_cases hp : p = k
    · subst hp; rw [h₁]; exact ⟨hl0, hla.trans (hmem _).2⟩
    by_cases hp' : p = k'
    · subst hp'; rw [h₂]; exact hmem _
    rw [ho p hp hp']; exact hmem p

/-- A share between two levels that makes a path from `l` to `w` cross the place `z k` once, and a
window for the crossing. -/
theorem exists_slant {N : ℕ} {z : Fin N → ℝ} (hz : Injective z) (k : Fin N) {l w W lo m : ℝ}
    (hk : z k ∈ Ioo (0 : ℝ) W) (hl : l < z k) (hw : z k < w) (hlm : lo < m) :
    ∃ (y₀ r κ δ : ℝ) (ρ : ℝ → ℝ), lo < y₀ - 4 * r ∧ y₀ + 4 * r < m ∧ 0 < r ∧ 2 * δ ≤ r ∧
      IsWindow κ δ ∧ 3 * (κ * δ) < z k ∧ 3 * (κ * δ) < W - z k ∧
      (∀ p, p ≠ k → κ * δ < |z p - z k|) ∧ ContDiff ℝ ∞ ρ ∧ (∀ t, ρ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ≤ y₀ - 2 * r, ρ t = 1) ∧ (∀ t, y₀ + 2 * r ≤ t → ρ t = 0) ∧
      (∀ b, m < b → IsSlant (fun t => w + ρ t * (l - w)) l (z k) w y₀ κ δ (y₀ - 2 * r) b) ∧
      ∀ t, |t - y₀| ≤ 2 * δ → w + ρ t * (l - w) = z k + κ * (t - y₀) := by
  have hwl : 0 < w - l := by linarith
  obtain ⟨y₀, r, s, ρ, hr, hs, hy₁, hy₂, hρc, hρI, hρ₁, hρ₀, hρl, hρlt, hρgt⟩ :=
    exists_share hlm (v := (w - z k) / (w - l))
      ⟨div_pos (by linarith) hwl, by rw [div_lt_one hwl]; linarith⟩
  set κ := s * (w - l) with hκ'
  have hκ := mul_pos hs hwl
  have h0 : Tendsto (fun δ => κ * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero κ))
  have h2 : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero 2))
  have h3 : Tendsto (fun δ => 3 * (κ * δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using h0.const_mul 3
  obtain ⟨δ, ⟨hwin, hδr, hδ₁, hδ₂, hδz⟩⟩ : ∃ δ, IsWindow κ δ ∧ 2 * δ ≤ r ∧ 3 * (κ * δ) < z k ∧
      3 * (κ * δ) < W - z k ∧ ∀ p, p ≠ k → κ * δ < |z p - z k| := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsWindow κ δ ∧ 2 * δ ≤ r ∧ 3 * (κ * δ) < z k ∧
        3 * (κ * δ) < W - z k ∧ ∀ p, p ≠ k → κ * δ < |z p - z k| := by
      filter_upwards [eventually_mem_nhdsWithin, h0.eventually (gt_mem_nhds one_pos),
        h2.eventually (gt_mem_nhds one_pos), h2.eventually (gt_mem_nhds hr),
        h3.eventually (gt_mem_nhds hk.1), h3.eventually (gt_mem_nhds (sub_pos.2 hk.2)),
        eventually_all.2 fun p => show ∀ᶠ δ in 𝓝[>] (0 : ℝ), p ≠ k → κ * δ < |z p - z k| by
          by_cases hp : p = k
          · exact Eventually.of_forall fun _ h => absurd hp h
          · exact (h0.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hz.ne hp))))).mono
              fun _ h _ => h] with δ a b c d e f i
      exact ⟨⟨hκ, a, b, c⟩, d.le, e, f, i⟩
    exact h.exists
  have hdiff : ∀ t, w + ρ t * (l - w) - z k = (w - l) * ((w - z k) / (w - l) - ρ t) := fun t => by
    rw [mul_sub (w - l), mul_div_cancel₀ _ hwl.ne']; ring
  have hlin : ∀ t, |t - y₀| ≤ 2 * δ → w + ρ t * (l - w) = z k + κ * (t - y₀) := fun t ht => by
    have := hdiff t
    rw [hρl t (ht.trans hδr)] at this ⊢
    linear_combination this
  refine ⟨y₀, r, κ, δ, ρ, hy₁, hy₂, hr, hδr, hwin, hδ₁, hδ₂, hδz, hρc, hρI, hρ₁, hρ₀,
    fun b hb => ?_, hlin⟩
  exact {
    continuous := continuous_const.add (hρc.continuous.mul continuous_const)
    slope_pos := hκ
    pos := hwin.pos
    low := by linarith [hwin.pos]
    high := by linarith [hwin.pos]
    apply_low := by simp [hρ₁ (y₀ - 2 * r) le_rfl]
    apply_high := by simp [hρ₀ b (by linarith)]
    linear := fun t ht => hlin t (ht.trans (by linarith [hwin.pos]))
    lt := fun t ht => by nlinarith [hdiff t, hρlt t ht]
    gt := fun t ht => by nlinarith [hdiff t, hρgt t ht]
    mem := fun t => ⟨show l ≤ w + ρ t * (l - w) by nlinarith [(hρI t).1, (hρI t).2],
      show w + ρ t * (l - w) ≤ w by nlinarith [(hρI t).1, (hρI t).2]⟩ }

/-- Legs over a range of levels divided at one of them. -/
lemma legSegments_split {n : ℕ} (u : Fin n → ℝ) {lo b₂ b : ℝ} (h₁ : lo ≤ b₂) (h₂ : b₂ ≤ b) :
    legSegments u lo b = legSegments u lo b₂ ∪ legSegments u b₂ b := by
  ext p
  simp only [legSegments, mem_union, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hp, h⟩
    rcases le_total p.2 b₂ with h' | h'
    exacts [.inl ⟨⟨hp.1, h'⟩, h⟩, .inr ⟨⟨h', hp.2⟩, h⟩]
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    exacts [⟨⟨hp.1, hp.2.trans h₂⟩, h⟩, ⟨⟨h₁.trans hp.1, hp.2⟩, h⟩]

/-- The legs of the upper sheet with one of them slanted. -/
def upperLegs {n : ℕ} (P : ℝ → ℝ) (u : Fin n → ℝ) (j : Fin n) (b₂ b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc b₂ b ∧ (p.1 = P p.2 ∨ ∃ r, r ≠ j ∧ p.1 = u r)}

/-- An upper sheet with its legs after a push that moves one leg. -/
theorem shiftMap_image {n : ℕ} {u u' : Fin n → ℝ} {U : Set (ℝ × ℝ)} {ρ η : ℝ → ℝ} {j : Fin n}
    {lo b₂ b : ℝ} (hη : ∀ r, η (u r) = u' r) (ho : ∀ r, r ≠ j → u' r = u r)
    (hρ : ∀ t ≤ b₂, ρ t = 1) (hU : ∀ q ∈ U, q.2 ≤ lo) (h₁ : lo ≤ b₂) (h₂ : b₂ ≤ b) :
    shiftMap ρ η '' (U ∪ legSegments u lo b) =
      ((fun p : ℝ × ℝ => (η p.1, p.2)) '' U ∪ legSegments u' lo b₂) ∪
        upperLegs (fun t => u j + ρ t * (u' j - u j)) u j b₂ b := by
  have hlow : ∀ p : ℝ × ℝ, p.2 ≤ b₂ → shiftMap ρ η p = (η p.1, p.2) := fun p hp => by
    simp [shiftMap, hρ p.2 hp]
  rw [legSegments_split u h₁ h₂, image_union, image_union, ← union_assoc]
  congr 1
  · congr 1
    · exact image_congr fun p hp => hlow p ((hU p hp).trans h₁)
    · ext p
      constructor
      · rintro ⟨q, ⟨hq, r, hr⟩, rfl⟩
        rw [hlow q hq.2, hr, hη]
        exact ⟨hq, r, rfl⟩
      · rintro ⟨hp, r, hr⟩
        refine ⟨(u r, p.2), ⟨hp, r, rfl⟩, ?_⟩
        rw [hlow (u r, p.2) hp.2, hη]
        exact Prod.ext hr.symm rfl
  · ext p
    constructor
    · rintro ⟨q, ⟨hq, r, hr⟩, rfl⟩
      refine ⟨hq, ?_⟩
      simp only [shiftMap, hr, hη]
      rcases eq_or_ne r j with rfl | h
      · exact .inl rfl
      · exact .inr ⟨r, h, by rw [ho r h, sub_self, mul_zero, add_zero]⟩
    · rintro ⟨hp, hp' | ⟨r, hr, hp'⟩⟩
      · refine ⟨(u j, p.2), ⟨hp, j, rfl⟩, ?_⟩
        simp only [shiftMap, hη]
        exact Prod.ext hp'.symm rfl
      · refine ⟨(u r, p.2), ⟨hp, r, rfl⟩, ?_⟩
        simp only [shiftMap, hη, ho r hr, sub_self, mul_zero, add_zero]
        exact Prod.ext hp'.symm rfl

variable {n n' : ℕ} {e : Equiv.Perm (Fin (n + n'))} {z z' : Fin (n + n') → ℝ}
  {k k' : Fin (n + n')} {i : Fin n'} {j : Fin n} {P : ℝ → ℝ} {l y₀ κ δ b₂ b : ℝ}

/-- **The legs at the crossing.** Near the crossing only the slanted leg and the upright one are
present; the two families meet nowhere else; outside the window they are the strands away from
the crossing and the other legs. -/
theorem IsSlant.upperLegs_window (hP : IsSlant P l (z k) (z k') y₀ κ δ b₂ b)
    (hlin : ∀ t, |t - y₀| ≤ 2 * δ → P t = z k + κ * (t - y₀))
    (hin : b₂ ≤ y₀ - 2 * δ ∧ y₀ + 2 * δ ≤ b)
    (hfar : ∀ p, p ≠ k → κ * δ < |z p - z k|) (hz : StrictMono z) (hz' : StrictMono z')
    (hk : (k' : ℕ) = k + 1) (h₁ : z' k = l)
    (ho : ∀ p, p ≠ k → p ≠ k' → z' p = z p)
    (hi : e (Fin.natAdd n i) = k) (hj : e (Fin.castAdd n' j) = k') :
    (∀ p : ℝ × ℝ, |p.1 - z k| < κ * δ → |p.2 - y₀| < 2 * δ →
      (p ∈ upperLegs P (fun r => z (e (Fin.castAdd n' r))) j b₂ b ↔
          p.1 = z k + κ * (p.2 - y₀)) ∧
        (p ∈ legSegments (fun r => z (e (Fin.natAdd n r))) b₂ b ↔ p.1 = z k)) ∧
    (∀ p ∈ upperLegs P (fun r => z (e (Fin.castAdd n' r))) j b₂ b,
      p ∈ legSegments (fun r => z (e (Fin.natAdd n r))) b₂ b →
        p ∈ windowShadow (z k) y₀ κ δ) ∧
    upperLegs P (fun r => z (e (Fin.castAdd n' r))) j b₂ b \ windowShadow (z k) y₀ κ δ ∪
        legSegments (fun r => z (e (Fin.natAdd n r))) b₂ b \ windowShadow (z k) y₀ κ δ =
      outsideStrands P (z k) y₀ δ b₂ b ∪ otherLegs z k k' b₂ b := by
  have hcast : ∀ r, r ≠ j → e (Fin.castAdd n' r) ≠ k ∧ e (Fin.castAdd n' r) ≠ k' := fun r hr =>
    ⟨fun h => by
      have := congrArg Fin.val (e.injective (h.trans hi.symm))
      simp at this
      omega, fun h => hr (Fin.castAdd_injective n n' (e.injective (h.trans hj.symm)))⟩
  have hnat : ∀ r, r ≠ i → e (Fin.natAdd n r) ≠ k ∧ e (Fin.natAdd n r) ≠ k' := fun r hr =>
    ⟨fun h => hr (Fin.natAdd_injective n' n (e.injective (h.trans hi.symm))), fun h => by
      have := congrArg Fin.val (e.injective (h.trans hj.symm))
      simp at this
      omega⟩
  have hne : ∀ p, p ≠ k → ∀ x, |x - z k| < κ * δ → x ≠ z p := fun p hp x hx hxp => by
    subst hxp
    linarith [hfar p hp]
  have hκδ := mul_pos hP.slope_pos hP.pos
  refine ⟨fun p h₀ h₂ => ⟨⟨?_, fun hp => ?_⟩, ⟨?_, fun hp => ?_⟩⟩, ?_, ?_⟩
  · rintro ⟨-, hp | ⟨r, hr, hp⟩⟩
    · rw [hp, hlin _ h₂.le]
    · exact absurd hp (hne _ (hcast r hr).1 _ h₀)
  · obtain ⟨c₁, c₂⟩ := abs_lt.1 h₂
    exact ⟨⟨by linarith, by linarith⟩, .inl (hp.trans (hlin _ h₂.le).symm)⟩
  · rintro ⟨-, r, hp⟩
    rcases eq_or_ne r i with rfl | hr
    · rw [hp]; simp [hi]
    · exact absurd hp (hne _ (hnat r hr).1 _ h₀)
  · obtain ⟨c₁, c₂⟩ := abs_lt.1 h₂
    exact ⟨⟨by linarith, by linarith⟩, i, by rw [hp]; simp [hi]⟩
  · rintro p ⟨-, hp | ⟨r₁, hr₁, hp⟩⟩ ⟨-, r, hr⟩
    · rcases eq_or_ne r i with rfl | hr'
      · simp only [hi] at hr
        have : p.2 = y₀ := by
          rcases lt_trichotomy p.2 y₀ with h | h | h
          · exact absurd (hp.symm.trans hr) (hP.lt _ h).ne
          · exact h
          · exact absurd (hp.symm.trans hr) (hP.gt _ h).ne'
        exact ⟨by rw [hr, sub_self, abs_zero]; exact hκδ,
          by rw [this, sub_self, abs_zero]; exact hP.pos⟩
      · obtain ⟨e₁, e₂⟩ := hnat r hr'
        obtain ⟨c₁, c₂⟩ := hP.mem p.2
        rw [← hp, hr] at c₁ c₂
        rcases IsSlant.other_outside hk hz hz' rfl h₁ ho e₁ e₂ with h | h <;> linarith
    · have := congrArg Fin.val (e.injective (hz.injective (hp.symm.trans hr)))
      simp at this
      omega
  · ext p
    simp only [mem_union, Set.mem_sdiff, upperLegs, windowShadow, outsideStrands, otherLegs,
      legSegments, mem_ofPred_eq, not_and, not_lt]
    constructor
    · rintro (⟨⟨hp, h | ⟨r, hr, h⟩⟩, hn⟩ | ⟨⟨hp, r, h⟩, hn⟩)
      · refine .inl ⟨hp, ?_, .inl h⟩
        by_contra hd
        rw [not_le] at hd
        refine absurd (hn ?_) hd.not_ge
        rw [h, hP.linear _ hd.le, add_sub_cancel_left, abs_mul, abs_of_pos hP.slope_pos]
        exact mul_lt_mul_of_pos_left hd hP.slope_pos
      · exact .inr ⟨hp, _, (hcast r hr).1, (hcast r hr).2, h⟩
      · rcases eq_or_ne r i with rfl | hr
        · rw [hi] at h
          refine .inl ⟨hp, hn ?_, .inr h⟩
          rw [h, sub_self, abs_zero]
          exact hκδ
        · exact .inr ⟨hp, _, (hnat r hr).1, (hnat r hr).2, h⟩
    · rintro (⟨hp, hd, h | h⟩ | ⟨hp, p', hk₁, hk₂, h⟩)
      · exact .inl ⟨⟨hp, .inl h⟩, fun _ => hd⟩
      · exact .inr ⟨⟨hp, i, by rw [h, hi]⟩, fun _ => hd⟩
      · have hn : |p.1 - z k| < κ * δ → δ ≤ |p.2 - y₀| := fun hx =>
          absurd h (hne p' hk₁ _ hx)
        obtain ⟨q, rfl⟩ := e.surjective p'
        induction q using Fin.addCases with
        | left r => exact .inl ⟨⟨hp, .inr ⟨r, fun h' => hk₂ (h' ▸ hj), h⟩⟩, hn⟩
        | right r => exact .inr ⟨⟨hp, r, h⟩, hn⟩

end Canon.BHMVPlanar

end
