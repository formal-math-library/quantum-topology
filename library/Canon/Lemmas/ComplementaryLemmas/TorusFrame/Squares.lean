/-
Squares of the torus with increasing coordinates are positive.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Squeeze

/-!
# Positive squares of the torus

A square of the torus whose two coordinates increase, each along its own side of the square, is
positive, and so is its image under the quarter turn of the torus.

## Main results

* `ComplementaryLemmas.TorusFrame.grid_mem`
* `ComplementaryLemmas.TorusFrame.turned_mem`
-/

open Set Topology TorusWinding unitInterval

namespace ComplementaryLemmas.TorusFrame

/-- A square of the torus whose coordinates increase along the sides of the square, by less than
one, is positive. -/
theorem grid_mem {φ : C(I × I, T2)} {f g : I → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf' : StrictMono f) (hg' : StrictMono g) (hf1 : f 1 - f 0 < 1) (hg1 : g 1 - g 0 < 1)
    (h : ∀ p, φ p = ((f p.1 : UnitAddCircle), (g p.2 : UnitAddCircle))) : φ ∈ posSquares := by
  let u (k : I → ℝ) (t s : I) : ℝ := (1 - t) * ((s : ℝ) / 2) + t * k s
  have hu {k : I → ℝ} (hk : StrictMono k) (hk1 : k 1 - k 0 < 1) (t : I) :
      Function.Injective fun s => (u k t s : UnitAddCircle) := by
    have hmono : StrictMono (u k t) := fun a b hab => by
      have h1 : (a : ℝ) < b := hab
      have h2 := hk hab
      have h3 : 0 ≤ (1 - (t : ℝ)) := sub_nonneg.2 t.2.2
      show (1 - (t : ℝ)) * ((a : ℝ) / 2) + t * k a < (1 - (t : ℝ)) * ((b : ℝ) / 2) + t * k b
      rcases t.2.1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · have h4 : (1 - (t : ℝ)) * ((a : ℝ) / 2) ≤ (1 - (t : ℝ)) * ((b : ℝ) / 2) := by gcongr
        have h5 : (t : ℝ) * k a < t * k b := by gcongr
        linarith
    have hlt (a b : I) : u k t a - u k t b < 1 := by
      have h1 : u k t a ≤ u k t 1 := hmono.monotone le_one'
      have h2 : u k t 0 ≤ u k t b := hmono.monotone nonneg'
      have h3 : u k t 1 - u k t 0 = (1 - t) * (1 / 2) + t * (k 1 - k 0) := by
        simp only [u, Set.Icc.coe_one, Set.Icc.coe_zero]
        ring
      have h4 : (1 - (t : ℝ)) * (1 / 2) + t * (k 1 - k 0) < 1 := by
        rcases t.2.2.eq_or_lt with h0 | h0
        · rw [h0]
          linarith
        · nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 hk1.le)]
      linarith
    exact fun a b hab => hmono.injective (eq_of_coe_eq hab (hlt a b) (hlt b a))
  let H : C(I × (I × I), T2) :=
    ⟨fun p => ((u f p.1 p.2.1 : UnitAddCircle), (u g p.1 p.2.2 : UnitAddCircle)), by
      simp only [u]
      fun_prop⟩
  have h0 : H.curry 0 = halfSquare := by
    ext1 p
    simp [H, u, halfSquare]
  have h1 : H.curry 1 = φ := by
    ext1 p
    rw [h]
    simp [H, u]
  rw [← h1]
  refine posSquares_isotopy H (fun t => isEmbedding_of_injective _ fun p q hpq => ?_)
    (h0 ▸ halfSquare_mem)
  exact Prod.ext (hu hf' hf1 t (congrArg Prod.fst hpq)) (hu hg' hg1 t (congrArg Prod.snd hpq))

/-- The image of a positive square under the quarter turn of the torus is positive. -/
theorem turned_mem {φ ψ : C(I × I, T2)} (hφ : φ ∈ posSquares)
    (h : ∀ x, ψ x = (-(φ x).2, (φ x).1)) : ψ ∈ posSquares := by
  refine ⟨isEmbedding_of_injective _ fun x y hxy => hφ.1.injective ?_,
    (wind_rot hφ.1.injective h).trans hφ.2⟩
  rw [h, h, Prod.mk.injEq, neg_inj] at hxy
  exact Prod.ext hxy.2 hxy.1

end ComplementaryLemmas.TorusFrame
