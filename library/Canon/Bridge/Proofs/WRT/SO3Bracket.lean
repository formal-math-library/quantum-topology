/-
The bracket of the Kirby colour of all colours and that of the even colours.
-/
import Canon.Bridge.Proofs.WRT.Values
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourReflection
import Canon.Other.Proofs.Lemmas.Skein.Slide.KirbyValue

/-!
# The two Kirby colours at an odd level

At a primitive `2r`-th root of unity with `r` odd a colour and its reflection have the same
brackets.  So the bracket of a framed link with `n` components, all coloured by the Kirby colour of
all colours, is `2 ^ n` times the bracket with the Kirby colour of the even colours.

## Main results

* `Canon.Skein.SpaceBracket.threadValue_allColours_eq_two_pow_mul_even`: for a framed link.
* `Canon.LinkDiagram.RepresentsFramed.bracketEval_kirbyBracket_eq_two_pow`: for a diagram.
-/

noncomputable section

open scoped Manifold ContDiff
open Function Polynomial

namespace Canon.Skein.SpaceBracket

variable {A : ℂˣ} {M : ℕ} (hM : 1 ≤ M) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1)))
  (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))

include hM hA

/-- Threaded on every component, the Kirby colour of all `2 M` colours has `2 ^ n` times the
bracket of the Kirby colour of the even colours. -/
theorem threadValue_allColours_eq_two_pow_mul_even :
    threadValue A L (fun _ => ∑ i : Fin (2 * M),
        ProductToSum.circleWeight A (i : ℕ) • Chebyshev.S ℂ ((i : ℕ) : ℤ)) =
      2 ^ L.numComponents * threadValue A L fun _ => ProductToSum.evenKirbyColour A M := by
  classical
  have hreg : ∀ x : ℂ, (((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) * x = 0 → x = 0 :=
    fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => by
      refine hA.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by omega) ?_
      simp [zpow_neg, zpow_ofNat] at h
      field_simp at h
      linear_combination h
  have hA2 : A ^ (2 * (2 * M + 1)) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one])
  -- every colour is an even colour or the reflection of one
  let ι : Fin M × Bool → Fin (2 * M) := fun p =>
    ⟨if p.2 then 2 * M - 1 - 2 * (p.1 : ℕ) else 2 * (p.1 : ℕ), by
      have := p.1.isLt
      split_ifs <;> omega⟩
  have hι : Bijective ι := by
    refine (Fintype.bijective_iff_injective_and_card ι).2 ⟨?_, by simp [mul_comm]⟩
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have := congrArg Fin.val h
    have := a.isLt
    have := a'.isLt
    cases b <;> cases b' <;> simp [ι] at * <;> first | exact Fin.ext (by omega) | omega
  have hval : ∀ p : Fin M × Bool, ((ι p : ℕ) : ℤ) =
      if p.2 then 2 * (M : ℤ) - 1 - 2 * ((p.1 : ℕ) : ℤ) else 2 * ((p.1 : ℕ) : ℤ) := fun p => by
    have := p.1.isLt
    obtain ⟨a, _ | _⟩ := p <;> simp [ι]
    omega
  have hw : ∀ p : Fin M × Bool, ProductToSum.circleWeight A (ι p : ℕ) =
      ProductToSum.circleWeight A (2 * ((p.1 : ℕ) : ℤ)) := fun p => by
    rw [hval]
    obtain ⟨a, _ | _⟩ := p
    · rfl
    · exact ProductToSum.circleWeight_reflect hreg hA2 _
  have hΩ : (∑ i : Fin (2 * M), ProductToSum.circleWeight A (i : ℕ) •
      Chebyshev.S ℂ ((i : ℕ) : ℤ)) = ∑ p : Fin M × Bool,
        ProductToSum.circleWeight A (2 * ((p.1 : ℕ) : ℤ)) • Chebyshev.S ℂ ((ι p : ℕ) : ℤ) := by
    rw [← (Equiv.ofBijective ι hι).sum_comp]
    exact Finset.sum_congr rfl fun p _ => by rw [Equiv.ofBijective_apply, hw]
  have hE : ProductToSum.evenKirbyColour A M = ∑ a : Fin M,
      ProductToSum.circleWeight A (2 * ((a : ℕ) : ℤ)) • Chebyshev.S ℂ (2 * ((a : ℕ) : ℤ)) := by
    simp only [ProductToSum.evenKirbyColour, ← smul_eq_C_mul, ← Fin.sum_univ_eq_sum_range]
  -- one component at a time, reflected colours are replaced by even ones
  have key : ∀ (f : Fin L.numComponents → Fin M × Bool) (s : Finset (Fin L.numComponents)),
      threadValue A L (fun c => if c ∈ s then Chebyshev.S ℂ (2 * (((f c).1 : ℕ) : ℤ))
        else Chebyshev.S ℂ ((ι (f c) : ℕ) : ℤ)) =
      threadValue A L fun c => Chebyshev.S ℂ ((ι (f c) : ℕ) : ℤ) := by
    intro f s
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      rw [← ih]
      set P : Fin L.numComponents → ℂ[X] := fun d =>
        if d ∈ s then Chebyshev.S ℂ (2 * (((f d).1 : ℕ) : ℤ))
        else Chebyshev.S ℂ ((ι (f d) : ℕ) : ℤ)
      have e₁ : (fun d => if d ∈ insert c s then Chebyshev.S ℂ (2 * (((f d).1 : ℕ) : ℤ))
          else Chebyshev.S ℂ ((ι (f d) : ℕ) : ℤ)) =
          update P c (Chebyshev.S ℂ (2 * (((f c).1 : ℕ) : ℤ))) := funext fun d => by
        rcases eq_or_ne d c with rfl | hd
        · simp
        · simp [P, hd]
      have e₂ : update P c (Chebyshev.S ℂ ((ι (f c) : ℕ) : ℤ)) = P := funext fun d => by
        rcases eq_or_ne d c with rfl | hd
        · simp [P, hc]
        · simp [hd]
      rw [e₁]
      conv_rhs => rw [← e₂]
      rw [hval]
      obtain ⟨a, _ | _⟩ := f c
      · rfl
      · exact (threadValue_colour_reflect hM hA L c P _).symm
  rw [hΩ, hE, threadValue_sum, threadValue_sum]
  let g : (Fin L.numComponents → Fin M) → ℂ := fun f =>
    (∏ c, ProductToSum.circleWeight A (2 * ((f c : ℕ) : ℤ))) *
      threadValue A L fun c => Chebyshev.S ℂ (2 * ((f c : ℕ) : ℤ))
  have step : ∀ f : Fin L.numComponents → Fin M × Bool,
      (∏ c, ProductToSum.circleWeight A (2 * (((f c).1 : ℕ) : ℤ))) *
          threadValue A L (fun c => Chebyshev.S ℂ ((ι (f c) : ℕ) : ℤ)) = g fun c => (f c).1 := by
    intro f
    have := key f Finset.univ
    simp only [Finset.mem_univ, if_true] at this
    simp only [g, this]
  rw [Finset.sum_congr rfl fun f _ => step f,
    Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _)
      (fun f : Fin L.numComponents → Fin M × Bool => g fun c => (f c).1)
      (fun p : (Fin L.numComponents → Fin M) × (Fin L.numComponents → Bool) => g p.1)
      (fun f => rfl),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [g]

end Canon.Skein.SpaceBracket

namespace Canon.LinkDiagram.RepresentsFramed

variable {D : LinkDiagram} {F : SpatialFramedLink}

/-- At a primitive `2r`-th root of unity, `r` odd, the bracket with the Kirby colour of all colours
of a diagram of a framed link is `2 ^ n` times that with the even colours. -/
theorem bracketEval_kirbyBracket_eq_two_pow (hD : D.RepresentsFramed F) {r : ℕ} (hr : Odd r)
    (h3 : 3 ≤ r) {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    bracketEval a (D.kirbyBracket (r - 1)) =
      2 ^ F.numComponents * bracketEval a (D.evenKirbyBracket r) := by
  obtain ⟨M, rfl⟩ := hr
  have hw : ∀ i : ℕ, bracketEval a (unknotColourValue i) = ProductToSum.circleWeight a i :=
      fun i => by
    rw [unknotColourValue, ProductToSum.circleWeight, ← Polynomial.eval₂_at_apply,
      ← Polynomial.eval_map, Polynomial.Chebyshev.map_S]
    congr 1
    simp [circleValue, bracketEval, LaurentPolynomial.eval₂_T]
  rw [Nat.add_sub_cancel, hD.bracketEval_kirbyBracket_eq, hD.bracketEval_evenKirbyBracket_eq,
    show (2 * M + 1 - 1) / 2 = M by omega]
  simp only [hw]
  exact Skein.SpaceBracket.threadValue_allColours_eq_two_pow_mul_even (by omega) ha F.toFramedLink

end Canon.LinkDiagram.RepresentsFramed

end
