/-
γ_{n+1}-equivalence of knots is n-equivalence, and the Goussarov groups exist.
-/
import Canon.Lemmas.Braid.GammaGroup.Bridge
import Canon.Lemmas.Knot.KnotTypeSum
import Canon.Lemmas.Vassiliev.NEquivalence
import Canon.Vassiliev.GoussarovGroup

/-!
# γ_{n+1}-equivalence, `n`-equivalence and the Goussarov groups

Two knots are γ_{n+1}-equivalent exactly when no Vassiliev invariant of order at most `n` with
values in an abelian group tells them apart, that is, when they are `n`-equivalent.  With the
theorem of Goussarov and Habiro on the classes of knots up to γ_n-equivalence this gives the
`n`-th Goussarov group of knots for every `n`.

## Main results

* `Braid.GammaEquivalent.equivalence`, `Braid.GammaEquivalent.isConnectedSum`: γ_n-equivalence
  is an equivalence relation and a congruence for the connected sum, for `n` positive.
* `Braid.gammaEquivalent_succ_iff_forall_isVassilievOfOrderLE`: two knots are
  γ_{n+1}-equivalent exactly when every Vassiliev invariant of order at most `n` takes the same
  value on both.
* `Braid.gammaEquivalent_succ_iff_nEquivalent`: γ_{n+1}-equivalence of two knots is the
  `n`-equivalence of their knot types.
* `Vassiliev.exists_isGoussarovGroup`: the `n`-th Goussarov group exists, and it is abelian.
-/

open scoped Manifold

namespace Braid

/-- γ_n-equivalence of knots is an equivalence relation, for `n` positive. -/
theorem GammaEquivalent.equivalence {n : ℕ} (hn : 0 < n) : Equivalence (GammaEquivalent n) := by
  rw [gammaEquivalent_eq_closureGammaRel hn]
  exact ClosureGammaRel.equivalence n

/-- The connected sum is compatible with γ_n-equivalence, for `n` positive: connected sums of
γ_n-equivalent knots are γ_n-equivalent. -/
theorem GammaEquivalent.isConnectedSum {n : ℕ} (hn : 0 < n)
    {K₁ K₂ K K₁' K₂' K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : GammaEquivalent n K₁ K₁') (h₂ : GammaEquivalent n K₂ K₂')
    (h : Knot.IsConnectedSum K₁ K₂ K) (h' : Knot.IsConnectedSum K₁' K₂' K') :
    GammaEquivalent n K K' := by
  rw [gammaEquivalent_eq_closureGammaRel hn] at h₁ h₂ ⊢
  exact ClosureGammaRel.isConnectedSum n h₁ h₂ h h'

/-- **Two knots are γ_{n+1}-equivalent exactly when every Vassiliev invariant of order at most
`n` with values in an abelian group takes the same value on both.** The groups of values may be
taken in the lowest universe. -/
theorem gammaEquivalent_succ_iff_forall_isVassilievOfOrderLE {n : ℕ}
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    GammaEquivalent (n + 1) K₁ K₂ ↔ ∀ (A : Type) [AddCommGroup A]
      (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
      Knot.Link.IsVassilievOfOrderLE n v → v K₁ = v K₂ :=
  ⟨fun h _ _ _ hv => GammaEquivalent.eq_of_isVassilievOfOrderLE' hv h,
    fun h => (ClosureGammaRel.of_forall_isVassilievOfOrderLE h).gammaEquivalent⟩

/-- **γ_{n+1}-equivalence is `n`-equivalence**: two knots are γ_{n+1}-equivalent exactly when
their knot types are `n`-equivalent. -/
theorem gammaEquivalent_succ_iff_nEquivalent {n : ℕ}
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    GammaEquivalent (n + 1) K₁ K₂ ↔ Vassiliev.NEquivalent n K₁.knotType K₂.knotType := by
  rw [gammaEquivalent_succ_iff_forall_isVassilievOfOrderLE, Vassiliev.nEquivalent_knotType_iff]

end Braid

namespace Vassiliev

open Braid

/-- **The `n`-th Goussarov group of knots exists, and it is abelian**: there are an abelian group
and a map from the knot types onto it under which two knot types have the same image exactly when
they are `n`-equivalent, and the image of a connected sum is the product of the images. The
group is the group of the classes of knots up to γ_{n+1}-equivalence. -/
theorem exists_isGoussarovGroup (n : ℕ) :
    ∃ (G : Type) (_ : CommGroup G) (c : KnotType → G), IsGoussarovGroup n c := by
  obtain ⟨G, hG⟩ := ClosureGammaRel.exists_commGroup (n + 1)
  have hrel : ∀ k₁ k₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Quot.mk (ClosureGammaRel (n + 1)) k₁ = Quot.mk (ClosureGammaRel (n + 1)) k₂ ↔
        NEquivalent n k₁.knotType k₂.knotType := by
    intro k₁ k₂
    rw [← gammaEquivalent_succ_iff_nEquivalent, gammaEquivalent_eq_closureGammaRel (Nat.succ_pos n)]
    exact ⟨fun h => (ClosureGammaRel.equivalence (n + 1)).eqvGen_iff.1 (Quot.eqvGen_exact h),
      fun h => Quot.sound h⟩
  have hc : ∀ K : KnotType, ∃ q : Quot (ClosureGammaRel (n + 1)),
      ∀ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        k.knotType = K → q = Quot.mk (ClosureGammaRel (n + 1)) k := by
    intro K
    obtain ⟨k₀, rfl⟩ := Knot.Link.knotType_surjective K
    refine ⟨Quot.mk _ k₀, fun k hk => ?_⟩
    rw [hrel, hk]
    exact fun _ _ _ _ => rfl
  choose c hc using hc
  refine ⟨Quot (ClosureGammaRel (n + 1)), G, c, ?_, ?_, ?_⟩
  · intro q
    induction q using Quot.ind with
    | mk k => exact ⟨k.knotType, hc _ k rfl⟩
  · intro K₁ K₂
    obtain ⟨k₁, rfl⟩ := Knot.Link.knotType_surjective K₁
    obtain ⟨k₂, rfl⟩ := Knot.Link.knotType_surjective K₂
    rw [hc _ k₁ rfl, hc _ k₂ rfl, hrel]
  · intro K₁ K₂ K h
    obtain ⟨k₁, rfl⟩ := Knot.Link.knotType_surjective K₁
    obtain ⟨k₂, rfl⟩ := Knot.Link.knotType_surjective K₂
    obtain ⟨k, rfl⟩ := Knot.Link.knotType_surjective K
    obtain ⟨k', hk', hmul⟩ := hG k₁ k₂
    have hiso : k.IsotopicB k' := (KnotType.isConnectedSum_knotType_iff.1 h).isotopic hk'
    rw [hc _ k rfl, hc _ k₁ rfl, hc _ k₂ rfl, Quot.sound (ClosureGammaRel.of_isotopic (n + 1) hiso)]
    exact hmul.symm

end Vassiliev
