import Canon.HigherCat.Gamma
import Mathlib.Order.Interval.Finset.Fin

/-!
# Segal's functor from the opposite simplex category to `Γ`

Segal's category `Γ` receives a functor from the opposite of the simplex category: the simplex
`⦋m⦌` goes to the pointed set `⟨m⟩ = {0, …, m}`, whose nonzero elements stand for the `m` steps of
`⦋m⦌`, and a monotone map `f` from `⦋n⦌` to `⦋m⦌` goes to the pointed map from `⟨m⟩` to `⟨n⟩`
sending the step `j` of `⦋m⦌` to the step of `⦋n⦌` whose image under `f` covers it, and to the
base point when there is none. Restricting a functor out of `Γ` along it gives its underlying
simplicial object, the bar construction of a commutative monoid being the basic example.

## Main definitions

* `HigherCat.cutIndex`: the pointed map induced by a monotone map.
* `HigherCat.SegalGamma.ofSimplex`: Segal's functor from the opposite simplex category to `Γ`.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- For a monotone map `f` from `{0, …, n}` to `{0, …, m}` and an element `j` of `{0, …, m}`:
the least `i` with `j ≤ f i`, and `0` when there is no such `i`. It is computed as the number of
`i` with `f i < j`, which lies between `0` and `n + 1`, read modulo `n + 1`. -/
def cutIndex {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (j : Fin (m + 1)) : Fin (n + 1) :=
  Fin.ofNat (n + 1) (Finset.univ.filter fun i => f i < j).card

/-- The set of `i` with `f i < j` is an initial segment: `f i < j` holds exactly when `i` is
smaller than the number of its elements. -/
theorem lt_iff_val_lt_card {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (j : Fin (m + 1))
    (i : Fin (n + 1)) : f i < j ↔ (i : ℕ) < (Finset.univ.filter fun i => f i < j).card := by
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun i => f i < j := by
      intro i' hi'
      simp only [Finset.mem_Iic] at hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (f.monotone hi') h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun i => f i < j) ⊆ Finset.Iio i := by
      intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      simp only [Finset.mem_Iio]
      by_contra hii
      exact hn (lt_of_le_of_lt (f.monotone (not_lt.mp hii)) hi')
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- The base point goes to the base point. -/
theorem cutIndex_zero {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) : cutIndex f 0 = 0 := by
  have : (Finset.univ.filter fun i => f i < 0) = ∅ := by
    ext i
    simp
  change Fin.ofNat (n + 1) (Finset.univ.filter fun i => f i < 0).card = 0
  rw [this]
  simp

/-- The identity map induces the identity. -/
theorem cutIndex_id {m : ℕ} (j : Fin (m + 1)) : cutIndex OrderHom.id j = j := by
  have : (Finset.univ.filter fun i : Fin (m + 1) => i < j) = Finset.Iio j := by
    ext i
    simp
  change Fin.ofNat (m + 1) (Finset.univ.filter fun i : Fin (m + 1) => i < j).card = j
  rw [this, Fin.card_Iio]
  simp

/-- The induced maps compose contravariantly. -/
theorem cutIndex_comp {p n m : ℕ} (g : Fin (p + 1) →o Fin (n + 1))
    (f : Fin (n + 1) →o Fin (m + 1)) (j : Fin (m + 1)) :
    cutIndex (f.comp g) j = cutIndex g (cutIndex f j) := by
  have hc : (Finset.univ.filter fun i => f i < j).card ≤ n + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) fun i => f i < j
  rcases Nat.lt_or_ge (Finset.univ.filter fun i => f i < j).card (n + 1) with h | h
  · have hcut : ((cutIndex f j : Fin (n + 1)) : ℕ) =
        (Finset.univ.filter fun i => f i < j).card := by
      simp [cutIndex, Nat.mod_eq_of_lt h]
    have : (Finset.univ.filter fun l => (f.comp g) l < j) =
        Finset.univ.filter fun l => g l < cutIndex f j := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderHom.comp_coe,
        Function.comp_apply]
      rw [lt_iff_val_lt_card f j (g l), Fin.lt_def, hcut]
    change Fin.ofNat (p + 1) (Finset.univ.filter fun l => (f.comp g) l < j).card =
      Fin.ofNat (p + 1) (Finset.univ.filter fun l => g l < cutIndex f j).card
    rw [this]
  · have hcard : (Finset.univ.filter fun i => f i < j).card = n + 1 := le_antisymm hc h
    have h0 : cutIndex f j = 0 := by
      simp [cutIndex, hcard]
    have : (Finset.univ.filter fun l => (f.comp g) l < j) = Finset.univ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderHom.comp_coe,
        Function.comp_apply]
      rw [lt_iff_val_lt_card f j (g l), hcard]
      exact iff_of_true (g l).isLt trivial
    rw [h0, cutIndex_zero]
    change Fin.ofNat (p + 1) (Finset.univ.filter fun l => (f.comp g) l < j).card = 0
    rw [this]
    simp

/-- Segal's functor from the opposite of the simplex category to the category `Γ`. It sends the
simplex `⦋m⦌` to `⟨m⟩` and a monotone map `f` from `⦋n⦌` to `⦋m⦌` to the pointed map from `⟨m⟩`
to `⟨n⟩` that sends `j` to the least `i` with `j ≤ f i`, and to the base point `0` when there is
no such `i`. In particular the inner face of `⦋2⦌` induces the fold map from `⟨2⟩` to `⟨1⟩` and
the two outer faces induce the two Segal morphisms. -/
def SegalGamma.ofSimplex : SimplexCategoryᵒᵖ ⥤ SegalGamma where
  obj k := (k.unop.len : ℕ)
  map {k l} f := InducedCategory.homMk
    { toFun := cutIndex f.unop.toOrderHom
      map_point := cutIndex_zero _ }
  map_id k := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    exact cutIndex_id j
  map_comp {k l r} f g := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    exact cutIndex_comp g.unop.toOrderHom f.unop.toOrderHom j

end HigherCat
