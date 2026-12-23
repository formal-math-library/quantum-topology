/-
Loops of pairs of points in a disc with real punctures that go about different punctures have
different classes.
-/
import Canon.Lemmas.BraidGroup.PairLoop

/-!
# The loops about different punctures have different classes

For a puncture `p` the function `{x, y} ↦ (x - p) (y - p)` on the pairs of points of the
punctured disc has no zero, so the number of turns of its values about the origin is a
homomorphism on the fundamental group of the space of pairs: the winding of the pair about `p`
alone.  A loop of the first base point that stays in the union of the open lower half plane and
a disc about a real puncture `p'` which reaches no other puncture has winding `0` about every
other puncture, since there its distance vector to that puncture stays in a slit plane.  Hence
a loop of this kind about `p` which the total winding homomorphism sends to `q` has winding `1`
about `p`, a loop of this kind about `p' ≠ p` has winding `0` about `p`, and the two loops of
pairs have different classes.  These are the loops that define the generators `x_j` of
Bigelow's presentation of the fundamental group of the space of pairs.

* `BraidGroup.exists_monoidHom_winding_puncture`: the winding about one puncture, read off
  logarithms;
* `BraidGroup.exists_lift_sub_ofReal_of_im_neg_or_norm_lt`: the logarithm in the slit plane;
* `BraidGroup.fromPath_pairPathPoint_ne_of_ne`: the loops of pairs about two different punctures
  have different classes.
-/

namespace BraidGroup

open unitInterval

/-- The winding of a pair of points about one puncture `p`, as a homomorphism on the fundamental
group of the space of pairs of points of `D ∖ P`: on a loop of pairs `{x(s), y(s)}` it is `a`
whenever `(x - p) (y - p)` has a continuous logarithm along the loop whose ends differ by
`2πia`. -/
theorem exists_monoidHom_winding_puncture {D : Set ℂ} (P : Finset ℂ) {p : ℂ} (hp : p ∈ P)
    (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))) :
    ∃ χ : FundamentalGroup (UnorderedConfigTwo ↥(D \ (P : Set ℂ))) c₀ →* Multiplicative ℤ,
      ∀ (γ : Path c₀ c₀) (x y : C(I, ↥(D \ (P : Set ℂ)))) (h : ∀ s, x s ≠ y s),
        (∀ s, γ s = pairPath x y h s) → ∀ (U : C(I, ℂ)) (a : ℤ),
        (∀ s, Complex.exp (U s) = ((x s : ℂ) - p) * ((y s : ℂ) - p)) →
        U 1 = U 0 + 2 * Real.pi * Complex.I * a →
        χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
          Multiplicative.ofAdd a := by
  let f : C(UnorderedConfigTwo ↥(D \ (P : Set ℂ)), {z : ℂ // z ≠ 0}) :=
    UnorderedConfigTwo.lift
      (fun c => ⟨((c.1.1 : ℂ) - p) * ((c.1.2 : ℂ) - p), mul_ne_zero
        (sub_ne_zero.2 fun h => c.1.1.2.2 (Finset.mem_coe.2 (h ▸ hp)))
        (sub_ne_zero.2 fun h => c.1.2.2.2 (Finset.mem_coe.2 (h ▸ hp)))⟩)
      (Continuous.subtype_mk (by fun_prop) _) fun a b h => Subtype.ext <| by
        simp only [h, Prod.fst_swap, Prod.snd_swap]
        exact mul_comm _ _
  refine ⟨(loopDegree _).comp (FundamentalGroup.map f c₀), fun γ x y h hγ U a hU hU1 => ?_⟩
  refine loopDegree_eq_ofAdd_of_exp_lift (γ.map f.continuous) U (fun s => ?_) a hU1
  rw [hU s]
  change _ = (f (γ s) : ℂ)
  rw [hγ s]
  rfl

/-- Let the curve `g` stay in the union of the open lower half plane and the open disc of
radius `r` about the real number `a`, and let the real number `b` have distance at least `r`
from `a`.  Then `g - b` takes its values in a slit plane, so `(g - b) w` has a continuous
logarithm for every `w ≠ 0`, and the logarithm has equal ends when the curve is closed. -/
theorem exists_lift_sub_ofReal_of_im_neg_or_norm_lt (g : C(I, ℂ)) {a b r : ℝ}
    (hr : r ≤ |b - a|) (hg : ∀ s, (g s).im < 0 ∨ ‖g s - a‖ < r) {w : ℂ} (hw : w ≠ 0) :
    ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = (g s - b) * w) ∧
      (g 1 = g 0 → L 1 = L 0 + 2 * Real.pi * Complex.I * ((0 : ℤ) : ℤ)) := by
  obtain ⟨ε, hε, hside⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ s, (g s).im < 0 ∨ 0 < ε * (g s - b).re := by
    rcases lt_or_ge b a with hba | hab
    · refine ⟨1, by norm_num, fun s => (hg s).imp_right fun hs => ?_⟩
      have h1 := Complex.abs_re_le_norm (g s - a)
      have h2 := neg_abs_le (g s - a).re
      rw [abs_of_neg (sub_neg.2 hba)] at hr
      simp only [Complex.sub_re, Complex.ofReal_re] at h1 h2 ⊢
      linarith
    · refine ⟨-1, by norm_num, fun s => (hg s).imp_right fun hs => ?_⟩
      have h1 := Complex.abs_re_le_norm (g s - a)
      have h2 := le_abs_self (g s - a).re
      rw [abs_of_nonneg (sub_nonneg.2 hab)] at hr
      simp only [Complex.sub_re, Complex.ofReal_re] at h1 h2 ⊢
      linarith
  set u : ℂ := (ε : ℂ) + Complex.I with hu
  have hu0 : u ≠ 0 := fun h0 => by
    have h1 := congrArg Complex.im h0
    simp [hu] at h1
  have hmem : ∀ s : I, u * (g s - b) ∈ Complex.slitPlane := by
    intro s
    rw [Complex.mem_slitPlane_iff]
    have hre : (u * (g s - b)).re = ε * (g s - b).re - (g s).im := by
      simp [hu, Complex.mul_re]
    have him : (u * (g s - b)).im = ε * (g s).im + (g s - b).re := by
      simp [hu, Complex.mul_im]
    by_cases h0 : (u * (g s - b)).im = 0
    · left
      rw [him] at h0
      have h1 : ε * (g s - b).re = -(g s).im := by
        have h2 : (g s - b).re = -(ε * (g s).im) := by linarith
        rw [h2, mul_neg, ← mul_assoc, hε, one_mul]
      rw [hre, h1]
      rcases hside s with h3 | h3
      · linarith
      · rw [h1] at h3
        linarith
    · exact Or.inr h0
  have hgc : Continuous fun s : I => u * (g s - b) := by fun_prop
  refine ⟨⟨fun s => Complex.log (u * (g s - b)) - Complex.log u + Complex.log w,
    ((Continuous.clog hgc hmem).sub continuous_const).add continuous_const⟩, fun s => ?_,
    fun h1 => ?_⟩
  · rw [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_sub,
      Complex.exp_log (Complex.slitPlane_ne_zero (hmem s)), Complex.exp_log hu0,
      Complex.exp_log hw, mul_div_cancel_left₀ _ hu0]
  · simp only [ContinuousMap.coe_mk, h1, Int.cast_zero, mul_zero, add_zero]

/-- **Loops about different punctures have different classes.**  Let the punctures `P` be real,
`p ≠ p'` two of them, and `ξ`, `ξ'` loops at `d₁` in the punctured disc that avoid `d₂`, the first
in the union of the open lower half plane and a disc about `p` that reaches no other puncture,
the second likewise about `p'`.  If the winding homomorphism sends the loop of pairs `{ξ, d₂}` to
`q`, then the loops of pairs `{ξ, d₂}` and `{ξ', d₂}` have different classes in the fundamental
group of the space of pairs: the first winds once about `p`, the second does not wind about
it. -/
theorem fromPath_pairPathPoint_ne_of_ne (P : Finset ℂ) (hP : ∀ p ∈ P, p.im = 0)
    (p p' : ℂ) (hp : p ∈ P) (hp' : p' ∈ P) (hpp' : p ≠ p') (d₁ d₂ : puncturedDisc P)
    (r r' : ℝ) (hgap : ∀ z ∈ P, z ≠ p → r ≤ ‖z - p‖) (hgap' : ∀ z ∈ P, z ≠ p' → r' ≤ ‖z - p'‖)
    (ξ ξ' : Path d₁ d₁) (h : ∀ s, ξ s ≠ d₂) (h' : ∀ s, ξ' s ≠ d₂)
    (hreg : ∀ s, (ξ s : ℂ).im < 0 ∨ ‖(ξ s : ℂ) - p‖ < r)
    (hreg' : ∀ s, (ξ' s : ℂ).im < 0 ∨ ‖(ξ' s : ℂ) - p'‖ < r')
    (c₀ : UnorderedConfigTwo (puncturedDisc P)) (γ γ' : Path c₀ c₀)
    (hγ : ∀ s, γ s = pairPathPoint ξ.toContinuousMap d₂ h s)
    (hγ' : ∀ s, γ' s = pairPathPoint ξ'.toContinuousMap d₂ h' s)
    (hφ : windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      LKMonomial.q) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ≠
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') := by
  classical
  intro e
  have hreal : ∀ z ∈ P, ∃ b : ℝ, z = b := fun z hz =>
    ⟨z.re, Complex.ext (Complex.ofReal_re _).symm ((hP z hz).trans (Complex.ofReal_im _).symm)⟩
  have hnorm : ∀ a b : ℝ, ‖(b : ℂ) - a‖ = |b - a| := fun a b => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨χ, hχ⟩ := exists_monoidHom_winding_puncture P hp c₀
  have hd₂ : ∀ z ∈ P, (d₂ : ℂ) - z ≠ 0 := fun z hz =>
    sub_ne_zero.2 fun e' => d₂.2.2 (Finset.mem_coe.2 (e' ▸ hz))
  obtain ⟨a, rfl⟩ := hreal p hp
  obtain ⟨a', rfl⟩ := hreal p' hp'
  -- the loop about `p'` does not wind about `p`
  have h0 : χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) =
      Multiplicative.ofAdd 0 := by
    obtain ⟨L, hL, hL1⟩ := exists_lift_sub_ofReal_of_im_neg_or_norm_lt
      ⟨fun s => (ξ' s : ℂ), continuous_subtype_val.comp ξ'.continuous⟩
      (hnorm a' a ▸ hgap' a hp hpp') hreg' (hd₂ _ hp)
    exact hχ γ' ξ'.toContinuousMap (.const I d₂) h' hγ' L 0 hL
      (hL1 (by simp only [ContinuousMap.coe_mk, ξ'.source, ξ'.target]))
  -- the loop about `p` winds once about `p`
  have h1 : χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
    obtain ⟨Lp, hLp⟩ := exists_lift_of_continuous
      ⟨fun s => ⟨((ξ s : ℂ) - a) * ((d₂ : ℂ) - a), mul_ne_zero
        (sub_ne_zero.2 fun e' => (ξ s).2.2 (Finset.mem_coe.2 (e' ▸ hp))) (hd₂ _ hp)⟩,
        Continuous.subtype_mk (((continuous_subtype_val.comp ξ.continuous).sub
          continuous_const).mul continuous_const) _⟩
    have hLp' : ∀ s, Complex.exp (Lp s) = ((ξ s : ℂ) - a) * ((d₂ : ℂ) - a) := fun s => hLp s
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Lp 1 = Lp 0 + m * (2 * Real.pi * Complex.I) := by
      apply Complex.exp_eq_exp_iff_exists_int.1
      rw [hLp' 1, hLp' 0, ξ.source, ξ.target]
    have hL : ∀ z ∈ P, ∃ L : C(I, ℂ),
        (∀ s, Complex.exp (L s) = ((ξ s : ℂ) - z) * ((d₂ : ℂ) - z)) ∧
        L 1 = L 0 + 2 * Real.pi * Complex.I * ((if z = (a : ℂ) then m else 0 : ℤ) : ℤ) := by
      intro z hz
      by_cases hza : z = (a : ℂ)
      · subst hza
        refine ⟨Lp, hLp', ?_⟩
        rw [if_pos rfl, hm]
        ring
      · obtain ⟨b, rfl⟩ := hreal z hz
        obtain ⟨L, hL, hL1⟩ := exists_lift_sub_ofReal_of_im_neg_or_norm_lt
          ⟨fun s => (ξ s : ℂ), continuous_subtype_val.comp ξ.continuous⟩
          (hnorm a b ▸ hgap b hz hza) hreg (hd₂ _ hz)
        refine ⟨L, hL, ?_⟩
        rw [if_neg hza]
        exact hL1 (by simp only [ContinuousMap.coe_mk, ξ.source, ξ.target])
    obtain ⟨U, hU, hU1⟩ := exists_lift_prod P
      (fun z s => ((ξ s : ℂ) - z) * ((d₂ : ℂ) - z)) (fun z => if z = (a : ℂ) then m else 0) hL
    obtain ⟨V, hV⟩ := exists_lift_of_continuous
      ((discriminant P).comp (pairPathPoint ξ.toContinuousMap d₂ h))
    have hV' : ∀ s, Complex.exp (V s) = ((ξ s : ℂ) - (d₂ : ℂ)) ^ 2 := fun s => hV s
    obtain ⟨b, hb⟩ : ∃ b : ℤ, V 1 = V 0 + b * (2 * Real.pi * Complex.I) := by
      apply Complex.exp_eq_exp_iff_exists_int.1
      rw [hV' 1, hV' 0, ξ.source, ξ.target]
    have key : windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd (∑ z ∈ P, if z = (a : ℂ) then m else 0, b) :=
      windingHom_eq_ofAdd_of_lifts P c₀ γ ξ.toContinuousMap (.const I d₂) h hγ U V _ b hU hU1
        hV' (by rw [hb]; ring)
    rw [Finset.sum_ite_eq' P (a : ℂ) fun _ => m, if_pos hp, hφ] at key
    have hm1 : m = 1 :=
      (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) key).symm
    exact hχ γ ξ.toContinuousMap (.const I d₂) h hγ Lp 1 hLp' (by rw [hm, hm1]; push_cast; ring)
  exact one_ne_zero (α := ℤ)
    (Multiplicative.ofAdd.injective (h1.symm.trans ((congrArg χ e).trans h0)))

end BraidGroup
