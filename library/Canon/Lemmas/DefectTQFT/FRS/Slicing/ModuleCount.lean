/-
Counts of colourings of rows with a tail of passive points.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponReads

/-!
# Rows with a passive tail

Between passive points on both sides an event admits the colours of a row with more passive points
on the right exactly when it admits those of the shorter row and the further points keep theirs.
So sums over the colourings of a row that vanish off a fixed tail are sums over the colourings of
its start.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.PassiveAdmits`: colours at an event between passive points.

## Main results

* `DefectTQFT.FrobeniusNetwork.passiveAdmits_append_iff`: further passive points on the right.
* `DefectTQFT.FrobeniusNetwork.sum_eq_sum_start`: sums over rows with a fixed tail.
-/

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- The colours at an event with `l` passive points on the left and `r` on the right, whose own
colours are related by `M`. -/
def PassiveAdmits {S : Type*} (l r : ℕ) (M : List S → List S → Prop) (α β : List S) : Prop :=
  ∃ L m m' R, α = L ++ (m ++ R) ∧ β = L ++ (m' ++ R) ∧ L.length = l ∧ R.length = r ∧ M m m'

/-- **Further passive points on the right.** -/
theorem passiveAdmits_append_iff {S : Type*} {l r s p q : ℕ} {M : List S → List S → Prop}
    (hM : ∀ m m', M m m' → m.length = p ∧ m'.length = q) {α β σ σ' : List S}
    (hα : α.length = l + p + r) (hσ : σ.length = s)
    (hσ' : σ'.length = s) :
    PassiveAdmits l (r + s) M (α ++ σ) (β ++ σ') ↔ PassiveAdmits l r M α β ∧ σ = σ' := by
  constructor
  · rintro ⟨L, m, m', R, h₁, h₂, hL, hR, hm⟩
    obtain ⟨hp, hq⟩ := hM m m' hm
    obtain ⟨R₀, R₁, rfl, hR₀⟩ : ∃ R₀ R₁, R = R₀ ++ R₁ ∧ R₀.length = r :=
      ⟨R.take r, R.drop r, (List.take_append_drop r R).symm, by simp [hR]⟩
    rw [List.length_append, hR₀, Nat.add_left_cancel_iff] at hR
    rw [← List.append_assoc, ← List.append_assoc, List.append_assoc L] at h₁
    rw [← List.append_assoc, ← List.append_assoc, List.append_assoc L] at h₂
    obtain ⟨rfl, rfl⟩ := List.append_inj' h₁ (by rw [hσ, hR])
    obtain ⟨rfl, rfl⟩ := List.append_inj' h₂ (by rw [hσ', hR])
    exact ⟨⟨L, m, m', R₀, rfl, rfl, hL, hR₀, hm⟩, rfl⟩
  · rintro ⟨⟨L, m, m', R, rfl, rfl, hL, hR, hm⟩, rfl⟩
    exact ⟨L, m, m', R ++ σ, by simp, by simp, hL, by simp [hR, hσ], hm⟩

/-- The colours at a coupon are those at an event between passive points. -/
theorem couponAdmits_iff_passive {l p q r : ℕ} {α β : List Bool} (hα : α.length = l + p + r) :
    CouponAdmits l p q α β ↔
      PassiveAdmits l r
        (fun m m' => ∃ x, m = List.replicate p x ∧ m' = List.replicate q x) α β := by
  constructor
  · rintro ⟨L, R, x, hL, rfl, rfl⟩
    refine ⟨L, _, _, R, rfl, rfl, hL, ?_, x, rfl, rfl⟩
    simp only [List.length_append, List.length_replicate, hL] at hα
    omega
  · rintro ⟨L, _, _, R, rfl, rfl, hL, -, x, rfl, rfl⟩
    exact ⟨L, R, x, hL, rfl, rfl⟩

/-- A colouring with a given list of colours. -/
theorem exists_col_list {n : ℕ} (k : List Bool) (h : k.length = n) :
    ∃ T : Col n, List.ofFn (ofCol T) = k := by
  subst h
  exact ⟨toCol k.get, by rw [ofCol_toCol, List.ofFn_get]⟩

/-- **A sum over rows that vanishes off a fixed tail is a sum over their starts.** -/
theorem sum_eq_sum_start {n m : ℕ} (σ : List Bool) (hn : n = m + σ.length)
    (F : (Fin n → Bool) → ℕ) (G : Col m → ℕ)
    (h0 : ∀ h, (∀ u : Col m, List.ofFn h ≠ List.ofFn (ofCol u) ++ σ) → F h = 0)
    (hG : ∀ h u, List.ofFn h = List.ofFn (ofCol u) ++ σ → F h = G u) :
    ∑ h, F h = ∑ u, G u := by
  classical
  have key : ∀ u : Col m, ∃ h : Fin n → Bool, List.ofFn h = List.ofFn (ofCol u) ++ σ := fun u => by
    obtain ⟨T, hT⟩ := exists_col_list (List.ofFn (ofCol u) ++ σ) (n := n) (by simp [hn])
    exact ⟨ofCol T, hT⟩
  choose e he using key
  refine (Fintype.sum_of_injective e (fun u v h => ?_) G F (fun h hh => ?_)
    fun u => (hG _ u (he u)).symm).symm
  · have := (he u).symm.trans ((congrArg List.ofFn h).trans (he v))
    exact ofFn_ofCol_injective (List.append_cancel_right this)
  · exact h0 h fun u hu => hh ⟨u, List.ofFn_injective ((he u).trans hu.symm)⟩

end DefectTQFT.FrobeniusNetwork

end
