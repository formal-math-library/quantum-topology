/-
The signs at a crossing from families of twists at the other crossings.
-/
import Canon.Lemmas.Braid.SignedSkein
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Signs from grids of twists

Let a function of the numbers of twists at some crossings be affine in each of them at the values
`0`, `1`, `2`, and at every point be a second such function up to a sign.  Then one sign serves
the whole grid.  Two braids with one permutation are read from two words which differ only in
the senses of their letters.  So when the values around a crossing of a closed braid extend so to
the twists at all its other crossings, the sign of the skein relation depends only on the
permutations, as far as the smoothings have values which are not zero.

## Main definitions

* `Braid.HasTwistGrid`: values which extend to grids of twists.

## Main results

* `Braid.exists_unit_of_grid`: one sign on a grid.
* `Braid.BraidGroup.exists_words_of_toPerm_eq`: two braids with one permutation.
* `Braid.sign_eq_of_twistGrid`: the sign depends only on the permutations.
-/

open Function

namespace Braid

section Grid

variable {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]

/-- Two sequences of three terms in arithmetic progression which agree up to signs agree up to
one sign. -/
theorem exists_unit_of_progression {g Y : Fin 3 → M} (hg : g 0 + g 2 = g 1 + g 1)
    (hY : Y 0 + Y 2 = Y 1 + Y 1) (h : ∀ b, ∃ ε : ℤˣ, Y b = (ε : ℤ) • g b) :
    ∃ σ : ℤˣ, ∀ b, Y b = (σ : ℤ) • g b := by
  have hz : ∀ x : M, x + x = 0 → x = 0 := fun x hx => by
    rwa [← two_nsmul, nsmul_eq_zero_iff_right two_ne_zero] at hx
  choose ε hε using h
  rw [hε, hε, hε] at hY
  rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε 2) with h2 | h2 <;>
    simp only [h0, h1, h2, Units.val_neg, Units.val_one, neg_smul, one_smul] at hY
  · exact ⟨1, fun b => by fin_cases b <;> simp [hε, h0, h1, h2]⟩
  · have : g 2 = 0 := hz _ (by linear_combination (norm := abel) hg - hY)
    exact ⟨1, fun b => by fin_cases b <;> simp [hε, h0, h1, h2, this]⟩
  · have : g 1 = 0 := hz _ (hz _ (by linear_combination (norm := abel) hY - hg))
    exact ⟨1, fun b => by fin_cases b <;> simp [hε, h0, h1, h2, this]⟩
  · have : g 0 = 0 := hz _ (by linear_combination (norm := abel) hg + hY)
    exact ⟨-1, fun b => by fin_cases b <;> simp [hε, h0, h1, h2, this]⟩
  · have : g 0 = 0 := hz _ (by linear_combination (norm := abel) hg - hY)
    exact ⟨1, fun b => by fin_cases b <;> simp [hε, h0, h1, h2, this]⟩
  · have : g 1 = 0 := hz _ (hz _ (by linear_combination (norm := abel) -hY - hg))
    exact ⟨-1, fun b => by fin_cases b <;> simp [hε, h0, h1, h2, this]⟩
  · have : g 2 = 0 := hz _ (by linear_combination (norm := abel) hg + hY)
    exact ⟨-1, fun b => by fin_cases b <;> simp [hε, h0, h1, h2, this]⟩
  · exact ⟨-1, fun b => by fin_cases b <;> simp [hε, h0, h1, h2]⟩

/-- **One sign on a grid**: two functions on a grid which are affine in each coordinate and agree
up to a sign at each point agree up to one sign. -/
theorem exists_unit_of_grid {ι : Type*} [Finite ι] [DecidableEq ι] {g Y : (ι → Fin 3) → M}
    (hg : ∀ p k, g (update p k 0) + g (update p k 2) = g (update p k 1) + g (update p k 1))
    (hY : ∀ p k, Y (update p k 0) + Y (update p k 2) = Y (update p k 1) + Y (update p k 1))
    (h : ∀ p, ∃ ε : ℤˣ, Y p = (ε : ℤ) • g p) : ∃ σ : ℤˣ, ∀ p, Y p = (σ : ℤ) • g p := by
  have := Fintype.ofFinite ι
  suffices key : ∀ (s : Finset ι) (p : ι → Fin 3), ∃ σ : ℤˣ, ∀ q, (∀ j ∉ s, q j = p j) →
      Y q = (σ : ℤ) • g q by
    obtain ⟨σ, hσ⟩ := key Finset.univ 0
    exact ⟨σ, fun q => hσ q fun j hj => absurd (Finset.mem_univ j) hj⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    intro p
    obtain ⟨ε, hε⟩ := h p
    exact ⟨ε, fun q hq => by
      rwa [show q = p from funext fun j => hq j (Finset.notMem_empty j)]⟩
  | insert k s _ ih =>
    intro p
    let S := {q : ι → Fin 3 // ∀ j ∉ insert k s, q j = p j}
    obtain ⟨σ, hσ⟩ := exists_unit_of_progression (M := S → M)
      (g := fun b q => g (update q.1 k b)) (Y := fun b q => Y (update q.1 k b))
      (funext fun q => hg q.1 k) (funext fun q => hY q.1 k) fun b => by
        obtain ⟨σ, hσ⟩ := ih (update p k b)
        refine ⟨σ, funext fun q => hσ _ fun j hj => ?_⟩
        rcases eq_or_ne j k with rfl | hne
        · simp
        · simp [hne, q.2 j (by simp [hne, hj])]
    refine ⟨σ, fun q hq => ?_⟩
    simpa using congrFun (hσ (q k)) ⟨q, hq⟩

end Grid

namespace BraidGroup

variable {n : ℕ}

/-- Every braid is that of a word. -/
theorem exists_word (x : BraidGroup n) :
    ∃ w : List (Fin (n - 1) × Bool), mk n (FreeGroup.mk w) = x := by
  obtain ⟨y, rfl⟩ := mk_surjective n x
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = y := Quot.exists_rep y
  exact ⟨w, rfl⟩

/-- **Braids with one permutation are read from two words which differ only in the senses of
their letters.** -/
theorem exists_words_of_toPerm_eq {x x' : BraidGroup n} (h : toPerm n x = toPerm n x') :
    ∃ w w' : List (Fin (n - 1) × Bool), w.map Prod.fst = w'.map Prod.fst ∧
      mk n (FreeGroup.mk w) = x ∧ mk n (FreeGroup.mk w') = x' := by
  have happ : ∀ a b : List (Fin (n - 1) × Bool), mk n (FreeGroup.mk (a ++ b)) =
      mk n (FreeGroup.mk a) * mk n (FreeGroup.mk b) := fun a b => by
    rw [← FreeGroup.mul_mk, map_mul]
  have hinv : ∀ a : List (Fin (n - 1) × Bool),
      mk n (FreeGroup.mk (FreeGroup.invRev a)) = (mk n (FreeGroup.mk a))⁻¹ := fun a => by
    rw [← FreeGroup.inv_mk, map_inv]
  let N : Subgroup (BraidGroup n) :=
    { carrier := {g | ∃ w w' : List (Fin (n - 1) × Bool), w.map Prod.fst = w'.map Prod.fst ∧
        mk n (FreeGroup.mk w) = 1 ∧ mk n (FreeGroup.mk w') = g}
      one_mem' := ⟨[], [], rfl, map_one _, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨w, w', he, h1, rfl⟩ ⟨v, v', he', h1', rfl⟩
        exact ⟨w ++ v, w' ++ v', by simp [he, he'], by rw [happ, h1, h1', one_mul], happ _ _⟩
      inv_mem' := by
        rintro _ ⟨w, w', he, h1, rfl⟩
        exact ⟨FreeGroup.invRev w, FreeGroup.invRev w', by
          simp [FreeGroup.invRev, List.map_reverse, Function.comp_def, he],
          by rw [hinv, h1, inv_one], hinv _⟩ }
  have : N.Normal := ⟨fun g ⟨w, w', he, h1, hg⟩ a => by
    obtain ⟨v, rfl⟩ := exists_word a
    exact ⟨v ++ w ++ FreeGroup.invRev v, v ++ w' ++ FreeGroup.invRev v, by simp [he],
      by rw [happ, happ, h1, hinv, mul_one, mul_inv_cancel],
      by rw [happ, happ, hg, hinv]⟩⟩
  have hker := eq_one_of_forall_σ_sq (QuotientGroup.mk' N) (fun j => ?_)
    (show toPerm n (x⁻¹ * x') = 1 by simp [h])
  · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hker
    obtain ⟨w, w', he, h1, hw'⟩ := hker
    obtain ⟨v, rfl⟩ := exists_word x
    exact ⟨v ++ w, v ++ w', by simp [he], by rw [happ, h1, mul_one],
      by rw [happ, hw', mul_inv_cancel_left]⟩
  · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have h1 : mk n (FreeGroup.mk [(j, true)]) = σ j := mk_of j
    refine ⟨[(j, true), (j, false)], [(j, true), (j, true)], rfl, ?_, ?_⟩
    · rw [show [(j, true), (j, false)] = [(j, true)] ++ FreeGroup.invRev [(j, true)] from rfl,
        happ, hinv, mul_inv_cancel]
    · rw [show [(j, true), (j, true)] = [(j, true)] ++ [(j, true)] from rfl, happ, h1, pow_two]

end BraidGroup

open BraidGroup

variable {R : Type*} [CommRing R] {n : ℕ}

/-- At the crossing `σ i` between the braids of any two words the values extend to a grid of
twists at the other letters: affine in each twist, and with the relation up to a sign at each
point. -/
def HasTwistGrid (z : R) (value : BraidGroup n → R) (i : Fin (n - 1)) : Prop :=
  ∀ u v : List (Fin (n - 1)), ∃ (ι : Type) (_ : Finite ι) (_ : DecidableEq ι)
    (g Y : (ι → Fin 3) → R),
    (∀ p k, g (update p k 0) + g (update p k 2) = g (update p k 1) + g (update p k 1)) ∧
    (∀ p k, Y (update p k 0) + Y (update p k 2) = Y (update p k 1) + Y (update p k 1)) ∧
    (∀ p, ∃ ε : ℤˣ, Y p = (ε : ℤ) • (z * g p)) ∧
    ∀ u' v' : List (Fin (n - 1) × Bool), u'.map Prod.fst = u → v'.map Prod.fst = v →
      ∃ p, g p = value (mk n (FreeGroup.mk u') * mk n (FreeGroup.mk v')) ∧
        Y p = value (mk n (FreeGroup.mk u') * σ i * mk n (FreeGroup.mk v')) -
          value (mk n (FreeGroup.mk u') * (σ i)⁻¹ * mk n (FreeGroup.mk v'))

/-- **The sign of a skein relation depends only on the permutations.**  When the values extend to
grids of twists, two crossings with the same permutations whose smoothings have values which are
not zero have one sign. -/
theorem sign_eq_of_twistGrid [IsDomain R] [CharZero R] {z : R} (hz : z ≠ 0)
    {value : BraidGroup n → R} {i : Fin (n - 1)} {s : BraidGroup n → BraidGroup n → ℤˣ}
    (hskein : ∀ α γ, value (α * σ i * γ) - value (α * (σ i)⁻¹ * γ) =
      ((s α γ : ℤ) : R) * z * value (α * γ))
    (hgrid : HasTwistGrid z value i)
    {α α' γ γ' : BraidGroup n} (hα : toPerm n α = toPerm n α') (hγ : toPerm n γ = toPerm n γ')
    (hne : value (α * γ) ≠ 0) (hne' : value (α' * γ') ≠ 0) : s α γ = s α' γ' := by
  obtain ⟨u₁, u₂, hu, rfl, rfl⟩ := exists_words_of_toPerm_eq hα
  obtain ⟨v₁, v₂, hv, rfl, rfl⟩ := exists_words_of_toPerm_eq hγ
  obtain ⟨ι, _, _, g, Y, hg, hY, hpm, hread⟩ := hgrid (u₁.map Prod.fst) (v₁.map Prod.fst)
  obtain ⟨σ', hσ'⟩ := exists_unit_of_grid (g := fun p => z * g p)
    (fun p k => by rw [← mul_add, hg, mul_add]) hY hpm
  have key : ∀ u v p, g p = value (u * v) →
      Y p = value (u * σ i * v) - value (u * (σ i)⁻¹ * v) → value (u * v) ≠ 0 → s u v = σ' := by
    intro u v p hp hd h0
    have e := hσ' p
    rw [hd, hskein, hp, zsmul_eq_mul, ← mul_assoc] at e
    exact Units.ext (Int.cast_injective (mul_right_cancel₀ hz (mul_right_cancel₀ h0 e)))
  obtain ⟨p₁, hp₁, hd₁⟩ := hread u₁ v₁ rfl rfl
  obtain ⟨p₂, hp₂, hd₂⟩ := hread u₂ v₂ hu.symm hv.symm
  rw [key _ _ _ hp₁ hd₁ hne, key _ _ _ hp₂ hd₂ hne']

end Braid
