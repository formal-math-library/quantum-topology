/-
Slots that bring one leg next to another, and the parameters of arcs over a disc between two rims.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.Twist
import Mathlib.Topology.Connected.PathConnected

/-!
# Slots next to a given one

An order of slots keeps the order of the angles of all legs but one, which it puts just beside
another one, on a given side.  Arcs with a core meet each rim between at one point of each leg,
and two points of such a rim are joined along it off whatever does not meet the piece between.

## Main results

* `Canon.exists_slotOrder`;
* `Canon.Link.DescendingArcs.IsCore.exists_rimParams`;
* `Canon.joinedIn_roundDisc_diff`.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- **An order that puts one element next to another** and keeps the others in their order. -/
theorem exists_slotOrder {ι : Type*} [Finite ι] {θ : ι → ℝ} (hθ : Function.Injective θ)
    {x₀ x₁ : ι} (hne : x₁ ≠ x₀) (after : Prop) :
    ∃ p : ι → ℕ, Function.Injective p ∧
      (∀ x y, x ≠ x₀ → y ≠ x₀ → (p x < p y ↔ θ x < θ y)) ∧
      (after → p x₁ < p x₀) ∧ (¬ after → p x₀ < p x₁) ∧
      ∀ y, ¬ (p x₁ < p y ∧ p y < p x₀) ∧ ¬ (p x₀ < p y ∧ p y < p x₁) := by
  classical
  have := Fintype.ofFinite ι
  set rk := fun x => (Finset.univ.filter fun y => θ y < θ x).card with hrk
  have hmono : ∀ {x y}, θ x < θ y → rk x < rk y := fun {x y} h => by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun e => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.trans h
    · have hx : x ∈ Finset.univ.filter fun z => θ z < θ y := by simpa using h
      rw [← e] at hx
      simp at hx
  have hiff : ∀ x y, rk x < rk y ↔ θ x < θ y := fun x y =>
    ⟨fun h => (lt_trichotomy (θ x) (θ y)).resolve_right fun h' => h'.elim
      (fun e => by rw [hθ e] at h; exact lt_irrefl _ h) fun hgt => lt_asymm h (hmono hgt), hmono⟩
  set new := if after then 3 * rk x₁ + 2 else 3 * rk x₁ with hnew
  refine ⟨fun x => if x = x₀ then new else 3 * rk x + 1, fun x y h => ?_, fun x y hx hy => ?_,
    fun ha => ?_, fun ha => ?_, fun y => ?_⟩
  · by_cases hx : x = x₀ <;> by_cases hy : y = x₀
    · rw [hx, hy]
    · simp only [hx, hy, if_true, if_false, hnew] at h
      split_ifs at h <;> omega
    · simp only [hx, hy, if_true, if_false, hnew] at h
      split_ifs at h <;> omega
    · simp only [hx, hy, if_false] at h
      rcases lt_trichotomy (θ x) (θ y) with h' | h' | h'
      · have := hmono h'; omega
      · exact hθ h'
      · have := hmono h'; omega
  · simp only [hx, hy, if_false]
    rw [← hiff x y]
    omega
  · simp [hne, hnew, ha]
  · simp [hne, hnew, ha]
  · by_cases hy : y = x₀
    · simp [hy, hne]
    · simp only [hy, hne, if_true, if_false, hnew]
      constructor <;> split_ifs <;> omega

/-- Two points of the rim are joined along it off a set that misses the piece between. -/
theorem joinedIn_roundDisc_diff {c : ℝ × ℝ} {r ψ₀ ψ₁ : ℝ} {K : Set (ℝ × ℝ)}
    (h : ∀ ψ ∈ uIcc ψ₀ ψ₁, circlePlanePoint c r ψ ∉ K) :
    JoinedIn (roundDisc c r \ K) (circlePlanePoint c r ψ₀) (circlePlanePoint c r ψ₁) := by
  refine JoinedIn.ofLine
    (f := fun u => circlePlanePoint c r (ψ₀ + u * (ψ₁ - ψ₀))) (by unfold circlePlanePoint; fun_prop)
    (by simp) (by simp) ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨(sqDist_circlePlanePoint _ _ _).le, h _ ?_⟩
  rcases le_total ψ₀ ψ₁ with hle | hle
  · rw [uIcc_of_le hle]
    constructor <;> nlinarith [hu.1, hu.2]
  · rw [uIcc_of_ge hle]
    constructor <;> nlinarith [hu.1, hu.2]

namespace Link.DescendingArcs.IsCore

variable {L : Link} {c : ℝ × ℝ} {r r₂ : ℝ} {m : ℕ} {A : L.DescendingArcs c r₂ m}
  {a b : Fin m → ℝ}

/-- **Each arc with a core meets a rim between once on each leg**, and is over the disc between
these points. -/
theorem exists_rimParams (hC : A.IsCore r a b) {ρ : ℝ} (h₁ : r < ρ) (h₂ : ρ < r₂) :
    ∃ lo' hi' : Fin m → ℝ,
      (∀ j, lo' j ∈ Ioo (A.lo j) (a j) ∧ hi' j ∈ Ioo (b j) (A.hi j)) ∧
      (∀ j, L.sqDist c (A.comp j) (lo' j) = ρ ^ 2 ∧ L.sqDist c (A.comp j) (hi' j) = ρ ^ 2) ∧
      ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
        (L.sqDist c (A.comp j) s ≤ ρ ^ 2 ↔ s ∈ Icc (lo' j) (hi' j)) ∧
        (L.sqDist c (A.comp j) s < ρ ^ 2 ↔ s ∈ Ioo (lo' j) (hi' j)) := by
  have hρ0 : 0 < ρ := hC.pos.trans h₁
  have hrρ : r ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ h₁ hC.pos.le two_ne_zero
  have hρ₂ : ρ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ h₂ hρ0.le two_ne_zero
  have hanti : ∀ j, StrictAntiOn (L.sqDist c (A.comp j)) (Icc (A.lo j) (a j)) := fun j => by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (L.continuous_sqDist c _).continuousOn
      fun s hs => ?_
    rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
    linarith [hC.speed_neg j s (interior_subset hs)]
  have hmono : ∀ j, StrictMonoOn (L.sqDist c (A.comp j)) (Icc (b j) (A.hi j)) := fun j => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (L.continuous_sqDist c _).continuousOn
      fun s hs => ?_
    rw [(L.hasDerivAt_sqDist_self c _ s).deriv]
    linarith [hC.speed_pos j s (interior_subset hs)]
  choose lo' hlo' hDlo using fun j => intermediate_value_Ioo' (hC.lo_lt j).le
    (L.continuous_sqDist c (A.comp j)).continuousOn
    (show ρ ^ 2 ∈ Ioo (L.sqDist c (A.comp j) (a j)) (L.sqDist c (A.comp j) (A.lo j)) by
      rw [hC.sqDist_a, A.sqDist_lo]; exact ⟨hrρ, hρ₂⟩)
  choose hi' hhi' hDhi using fun j => intermediate_value_Ioo (hC.b_lt j).le
    (L.continuous_sqDist c (A.comp j)).continuousOn
    (show ρ ^ 2 ∈ Ioo (L.sqDist c (A.comp j) (b j)) (L.sqDist c (A.comp j) (A.hi j)) by
      rw [hC.sqDist_b, A.sqDist_hi]; exact ⟨hrρ, hρ₂⟩)
  refine ⟨lo', hi', fun j => ⟨hlo' j, hhi' j⟩, fun j => ⟨hDlo j, hDhi j⟩, fun j s hs => ?_⟩
  have hab := hC.lt_b j
  have hl := Ioo_subset_Icc_self (hlo' j)
  have hh := Ioo_subset_Icc_self (hhi' j)
  rcases le_or_gt s (a j) with h | h
  · rw [← hDlo j, (hanti j).le_iff_ge ⟨hs.1, h⟩ hl, (hanti j).lt_iff_gt ⟨hs.1, h⟩ hl]
    exact ⟨⟨fun h' => ⟨h', by linarith [hh.1]⟩, fun h' => h'.1⟩,
      ⟨fun h' => ⟨h', by linarith [hh.1]⟩, fun h' => h'.1⟩⟩
  rcases le_or_gt (b j) s with h' | h'
  · rw [← hDhi j, (hmono j).le_iff_le ⟨h', hs.2⟩ hh, (hmono j).lt_iff_lt ⟨h', hs.2⟩ hh]
    exact ⟨⟨fun h'' => ⟨by linarith [hl.2], h''⟩, fun h'' => h''.2⟩,
      ⟨fun h'' => ⟨by linarith [hl.2], h''⟩, fun h'' => h''.2⟩⟩
  · have h3 : L.sqDist c (A.comp j) s < r ^ 2 := (hC.mem_iff j s hs).2 ⟨h, h'⟩
    exact ⟨iff_of_true (h3.trans hrρ).le ⟨by linarith [hl.2], by linarith [hh.1]⟩,
      iff_of_true (h3.trans hrρ) ⟨by linarith [hl.2], by linarith [hh.1]⟩⟩

end Link.DescendingArcs.IsCore

end Canon

end
