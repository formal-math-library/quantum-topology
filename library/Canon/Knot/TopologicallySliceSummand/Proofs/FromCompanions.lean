/-
Topologically slice knots with bends near zero from companions of Alexander polynomial one.
-/
import Canon.Alexander.Module
import Canon.Knot.Complement
import Canon.Knot.TopologicallySliceSummand.Proofs.FromBends
import Canon.KnotFloer.Upsilon.Proofs.Bend
import Canon.KnotFloer.Upsilon.Proofs.Companions
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.UnitLevelClass
import Canon.Lemmas.Grid.Weight.BlownAlexander
import Canon.Lemmas.Grid.Weight.BlownTop
import Canon.TopManifold.SliceKnot

/-!
# Bends of topologically slice knots, from companions

The blown grid of a companion with framing zero has a class of weight `25 n / 2` at `2 / n`,
while every level of a hat cycle is at least `n` times the top value of the companion.  If that
value is at least `13 n` the least weights bend on `(0, 2 / n]`.  The knot of the blown grid is
topologically slice when its Alexander polynomial is one, which holds when the companion's is.

## Main results

* `Grid.Diagram.not_affine_of_hasWeightClass`: the bend, from a weight class.
* `Knot.exists_bending_of_companions`: topologically slice knots bending near zero, given
  Freedman's theorem.
* `Knot.exists_topologicallySlice_summand_of_sliceDiscs`: Hom's summand, given that theorem.
-/

open scoped Manifold LaurentPolynomial
open Metric

namespace Grid.Diagram

/-- The criterion for a bend, for a class given by its weight. -/
theorem not_affine_of_hasWeightClass {N : ℕ} {G : Diagram N}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hG : G.Presents K)
    {μ : Fin N} {τ : ℤ} (hτ : ∀ a, G.HasHatCycle μ a → τ ≤ a) {t₀ ε c : ℝ} (h0 : 0 < t₀)
    (hε : t₀ ≤ ε) (h2 : t₀ ≤ 2) (hc : G.HasWeightClass μ t₀ c) (hlt : c < t₀ / 2 * τ) :
    ¬ ∃ a b : ℝ, ∀ t s : ℝ, 0 < t → t ≤ ε → t ≤ 2 →
      IsLeast {r | G.HasLevelClass μ t r} s → -2 * s = a * t + b := by
  obtain ⟨p, rfl⟩ := hG.exists_add_two
  exact not_affine_hasLevelClass hG.comp_eq hτ h0 hε h2
    ((G.hasWeightClass_iff_hasLevelClass μ ⟨h0.le, h2⟩ c).1 hc) hlt

end Grid.Diagram

namespace Knot

/-- **Topologically slice knots whose least weights bend arbitrarily close to zero**, from
Freedman's theorem: the knots of the blown grids of the companions. -/
theorem exists_bending_of_companions
    (hdisc : ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹]) →
        TopManifold.IsTopologicallySliceKnot K.carrier)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      TopManifold.IsTopologicallySliceKnot K.carrier ∧ ∃ (n : ℕ) (G : Grid.Diagram n) (μ : Fin n),
        G.Presents K ∧ ¬ ∃ a b : ℝ, ∀ t s : ℝ, 0 < t → t ≤ ε → t ≤ 2 →
          IsLeast {r | G.HasLevelClass μ t r} s → -2 * s = a * t + b := by
  set n : ℕ := ⌈2 / ε⌉₊ + 2 with hn
  obtain ⟨L, cp, rp, hL, hc0, hcL, hrL, hr, hk, H, K₀, hO, hX, hH, hΔ, hm⟩ :=
    exists_companions (13 * n)
  set b : Fin n := ⟨n - 1, by omega⟩ with hb
  have hadj : (cp 0 : ℕ) + 1 = cp (Fin.last L) ∨ (cp (Fin.last L) : ℕ) + 1 = cp 0 :=
    Or.inr (by rw [hc0, hcL, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
  have hcyc : ∀ k k', (finRotate n).SameCycle k k' := fun k k' =>
    (isCycle_finRotate_of_le (by omega : 2 ≤ n)).sameCycle
      (Equiv.Perm.mem_support.1 (by rw [support_finRotate_of_le (by omega : 2 ≤ n)]; simp))
      (Equiv.Perm.mem_support.1 (by rw [support_finRotate_of_le (by omega : 2 ≤ n)]; simp))
  obtain ⟨G, hGO, hGX, hcomp, hclass⟩ :=
    Grid.exists_blownGrid_hasWeightClass (by omega : 2 ≤ n) hL cp rp hadj (finRotate n) hcyc b
  have hcard : Fintype.card G.Component = 1 :=
    Fintype.card_eq_one_iff.2 ⟨G.comp 0, fun y => by
      obtain ⟨i, rfl⟩ := G.comp_surjective y
      exact hcomp i 0⟩
  obtain ⟨K, hK⟩ : ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, G.Presents K := by
    have h := G.exists_link_presents
    rw [hcard] at h
    exact h
  have hb1 : (b : ℕ) + 1 = n := by simp only [hb]; omega
  refine ⟨K, hdisc K (Grid.isAlexanderPolynomial_one_of_blown n L cp rp b H G K₀ K (by omega) hb1 hL
    hc0 hcL hrL hr hk hO hX hGO hGX hH hK hΔ), _, G, 0, hK, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine Grid.Diagram.not_affine_of_hasWeightClass hK
    (fun a ha => Grid.mul_totalAlexander_topState_le_of_hasHatCycle cp rp H hO hX b G hGO hGX hb1
      hL hc0 hcL hrL hr hk hH.comp_eq hcomp ha) (div_pos two_pos hn0) ?_ ?_ (hclass 0) ?_
  · rw [div_le_iff₀ hn0]
    have h1 : 2 / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2)
    rw [div_le_iff₀ hε] at h1
    linarith
  · rw [div_le_iff₀ hn0]
    exact_mod_cast (show 2 ≤ 2 * n by omega)
  · rw [hk, Int.cast_zero, mul_zero, sub_zero]
    have h1 : (2 / (n : ℝ)) / 2 * ((n : ℤ) * H.totalAlexander H.topState : ℤ) =
        (H.totalAlexander H.topState : ℝ) := by
      push_cast
      field_simp
    rw [h1]
    have h2 : (13 * n : ℝ) ≤ (H.totalAlexander H.topState : ℝ) := by exact_mod_cast hm
    linarith

/-- **Hom's summand**, given that knots of Alexander polynomial one are topologically slice. -/
theorem exists_topologicallySlice_summand_of_sliceDiscs
    (hdisc : ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹]) →
        TopManifold.IsTopologicallySliceKnot K.carrier) :
    (∃ (G : Type) (_ : AddCommGroup G)
        (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G), IsConcordanceGroup G c) ∧
      ∀ (G : Type) [AddCommGroup G]
        (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        IsConcordanceGroup G c →
        ∃ T : AddSubgroup G,
          (T : Set G) = c '' {K | TopManifold.IsTopologicallySliceKnot K.carrier} ∧
            ∃ A B : AddSubgroup G, A ⊓ B = ⊥ ∧ A ⊔ B = T ∧ Nonempty (A ≃+ (ℕ →₀ ℤ)) :=
  exists_topologicallySlice_summand_of_bends fun _ hε => exists_bending_of_companions hdisc hε

end Knot
