/-
Kashaev's invariant in the two parts of the library.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.KnotPolynomial.BraidJones
import Canon.Kashaev.OfLink
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.Equality

/-!
# Kashaev's invariant and coloured Jones values of diagrams

`Kashaev.invariant` and `Canon.BraidWord.kashaevInvariant` are built from one R-matrix and one
shift matrix. For a word whose closure is a knot they agree, and the value is the reduced coloured
Jones value at `exp (2π i / N)` of every diagram of the knot, as proved there. So for a knot of
the 3-sphere both `Kashaev.ofLink` and the value of `ColoredJones.ofLink` at
`T = exp (2π i / (4N))` are that value.

## Main results

* `Kashaev.invariant_eq_kashaevInvariant`: the two invariants of a word that closes to a knot.
* `Kashaev.ofLink_eq_invariant`: `Kashaev.ofLink` of a knot is computed by each of its words.
* `Kashaev.ofLink_eq_reducedColoredJonesValue`, `Kashaev.ofLink_eq_kashaevInvariant`: it is the
  reduced coloured Jones value of a diagram, and the invariant of a word of period one.
* `ColoredJones.eval₂_ofLink_eq_reducedColoredJonesValue`: values of `ColoredJones.ofLink` are
  reduced coloured Jones values of a diagram.
* `Kashaev.ofLink_eq_eval₂_ofLink`: the theorem of Murakami and Murakami for knots of the
  3-sphere.
-/

noncomputable section

open scoped Manifold
open Real LaurentPolynomial

namespace Kashaev

variable {n : ℕ}

/-- The two R-matrices of Kashaev are one matrix. -/
theorem rMatrix_eq_rMatrix (N : ℕ) : rMatrix N = Canon.Kashaev.rMatrix N :=
  rfl

/-- The two matrices that close a strand are one matrix. -/
theorem mu_eq_muMatrix (N : ℕ) : mu N = Canon.Kashaev.muMatrix N :=
  rfl

/-- The exponent sum of a word is that of its braid. -/
theorem wordExponent_eq_exponentSum {m : ℕ} (w : Canon.BraidWord m) :
    YangBaxter.wordExponent w =
      (Canon.BraidGroup.exponentSum (Canon.BraidGroup.ofWord w)).toAdd := by
  induction w with
  | nil => simp [YangBaxter.wordExponent]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    cases b <;> simp [YangBaxter.wordExponent, Canon.BraidGroup.ofWord_cons] at ih ⊢ <;> rw [ih]

/-- The two operators of a letter are one matrix. -/
theorem letterMatrix_eq_localMatrix {N : ℕ}
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (x : Fin n × Bool) :
    YangBaxter.letterMatrix R R' (n + 1) x =
      Canon.QHolonomicity.WeightModule.localMatrix (if x.2 then R else R') x.1 := by
  ext b a
  have hiff : (∀ j : Fin (n + 1), j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → b j = a j) ↔
      ∀ j : Fin (n + 1), j ≠ x.1.castSucc → j ≠ x.1.succ → b j = a j := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  simp only [YangBaxter.letterMatrix, Canon.QHolonomicity.WeightModule.localMatrix,
    Matrix.of_apply]
  by_cases h : ∀ j : Fin (n + 1), j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → b j = a j
  · rw [if_pos h, if_pos (hiff.1 h), Bool.cond_eq_ite]
    rfl
  · rw [if_neg h, if_neg (mt hiff.2 h)]

/-- The two operators of a word are one matrix. -/
theorem wordMatrix_eq_braidMatrix (N : ℕ) (w : Canon.BraidWord (n + 1)) :
    YangBaxter.wordMatrix (rMatrix N) (rMatrix N)⁻¹ (n + 1) w =
      Canon.Kashaev.braidMatrix N w := by
  have h := List.map_congr_left (l := w)
    (fun x _ => letterMatrix_eq_localMatrix (rMatrix N) (rMatrix N)⁻¹ x)
  simp only [rMatrix_eq_rMatrix] at h
  exact congrArg List.prod h

/-- Closing all strands but the first gives the same matrix in the two parts of the library. -/
theorem oneTangle_eq_openTrace (N : ℕ) (w : Canon.BraidWord (n + 1)) :
    YangBaxter.oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) (n + 1) w =
      Canon.Kashaev.openTrace N w := by
  ext i l
  have hfst : ∀ f : Fin (n + 1) → Fin N, ∀ z : Fin N, f 0 = z →
      Fin.cons z (fun p => f p.succ) = f := fun f z h => by
    subst h
    exact Fin.cons_self_tail f
  simp only [YangBaxter.oneTangle, Canon.Kashaev.openTrace, Matrix.of_apply,
    wordMatrix_eq_braidMatrix]
  rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [if_pos fun j hj => by
        obtain rfl : j = 0 := Fin.ext hj
        exact ⟨rfl, rfl⟩, Fin.prod_univ_succ]
      simp [Fin.consEquiv, mu_eq_muMatrix]
    · intro z _ hz
      refine Finset.sum_eq_zero fun k _ => if_neg fun hk => hz ?_
      simpa [Fin.consEquiv] using (hk 0 rfl).2
    · simp
  · intro z _ hz
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun a _ => if_neg fun hk => hz ?_
    simpa [Fin.consEquiv] using (hk 0 rfl).1
  · simp

/-- The two Kashaev invariants of a word that closes to a knot agree. -/
theorem invariant_eq_kashaevInvariant {w : Canon.BraidWord (n + 1)}
    (hK : w.closureDiagram.IsKnotDiagram) (N : ℕ) :
    invariant N (n + 1) w = w.kashaevInvariant N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [invariant, Canon.BraidWord.kashaevInvariant]
  rw [invariant, oneTangle_eq_openTrace, Canon.BraidWord.kashaevInvariant, dif_pos hN,
    wordExponent_eq_exponentSum, mul_assoc]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Canon.Kashaev.openTrace_eq_closureDiagram hK hN, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm _ (N : ℂ), inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne')]

/-- The closure diagram of a word of a knot is a knot diagram. -/
theorem isKnotDiagram_closureDiagram_of_isClosure {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀) :
    (Canon.BraidWord.closureDiagram w).IsKnotDiagram :=
  h.closureDiagram_represents.isKnotDiagram_iff.2 rfl

/-- A word of a knot has the reduced coloured Jones value of every diagram of the knot as its
Kashaev invariant. -/
theorem invariant_eq_reducedColoredJonesValue {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    {D : Canon.LinkDiagram} (hD : D.Represents L₀.toPeriodOne) {N : ℕ} (hN : N ≠ 0) :
    invariant N m w = D.reducedColoredJonesValue N (2 * π * Complex.I / N) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 :=
    ⟨m - 1, by have := ColoredJones.one_le_of_isClosure h; omega⟩
  have hK := isKnotDiagram_closureDiagram_of_isClosure h
  rw [invariant_eq_kashaevInvariant hK,
    Canon.Kashaev.kashaevInvariant_eq_reducedColoredJonesValue h.closureDiagram_represents hD hK
      (Nat.one_le_iff_ne_zero.2 hN)]

/-- Every word whose braid has a closure isotopic to a knot of the 3-sphere gives its Kashaev
invariant. -/
theorem ofLink_eq_invariant
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB K) (N : ℕ) :
    ofLink K N = invariant N m w := by
  have hex : ∃! c : ℂ, ∀ (m' : ℕ) (w' : List (Fin (m' - 1) × Bool))
      (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) L' → L'.toSphere.IsotopicB K →
        invariant N m' w' = c := by
    refine ⟨invariant N m w, fun m' w' L' h' hL' => ?_, fun c hc => (hc m w L₀ h hL).symm⟩
    rcases eq_or_ne N 0 with rfl | hN
    · simp [invariant]
    have hiso : L'.IsotopicB L₀ := Knot.Link.isotopic_of_isotopic_toSphere (hL'.trans hL.symm)
    rw [invariant_eq_reducedColoredJonesValue h'
        (h.closureDiagram_represents.of_isIsotopic (Knot.Link.isIsotopic_toPeriodOne hiso).symm) hN,
      invariant_eq_reducedColoredJonesValue h h.closureDiagram_represents hN]
  rw [ofLink, dif_pos hex]
  exact (hex.choose_spec.1 m w L₀ h hL).symm

/-- Kashaev's invariant of a knot of the 3-sphere is the reduced coloured Jones value at
`exp (2π i / N)` of every diagram of a representative in `ℝ³`. -/
theorem ofLink_eq_reducedColoredJonesValue
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K₀.toSphere.IsotopicB K)
    {D : Canon.LinkDiagram} (hD : D.Represents K₀.toPeriodOne) {N : ℕ} (hN : N ≠ 0) :
    ofLink K N = D.reducedColoredJonesValue N (2 * π * Complex.I / N) := by
  obtain ⟨m, w, h⟩ := ColoredJones.exists_isClosure_mk K₀
  rw [ofLink_eq_invariant h hK, invariant_eq_reducedColoredJonesValue h hD hN]

/-- The invariant of the other part of the library of a word of a representative in `ℝ³` is Kashaev's
invariant of the knot of the 3-sphere. -/
theorem ofLink_eq_kashaevInvariant
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K₀.toSphere.IsotopicB K)
    {w : Canon.BraidWord (n + 1)} (hw : w.closureDiagram.Represents K₀.toPeriodOne) (N : ℕ) :
    ofLink K N = w.kashaevInvariant N := by
  rcases eq_or_ne N 0 with rfl | hN
  · obtain ⟨m, v, h⟩ := ColoredJones.exists_isClosure_mk K₀
    rw [ofLink_eq_invariant h hK]
    simp [invariant, Canon.BraidWord.kashaevInvariant]
  rw [ofLink_eq_reducedColoredJonesValue hK hw hN,
    Canon.Kashaev.kashaevInvariant_eq_reducedColoredJonesValue hw hw
      (hw.isKnotDiagram_iff.2 rfl) (Nat.one_le_iff_ne_zero.2 hN)]

end Kashaev

namespace ColoredJones

/-- The values of the coloured Jones polynomial of a knot of the 3-sphere are the reduced
coloured Jones values of every diagram of a representative in `ℝ³`. -/
theorem eval₂_ofLink_eq_reducedColoredJonesValue
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K₀.toSphere.IsotopicB K)
    {D : Canon.LinkDiagram} (hD : D.Represents K₀.toPeriodOne) {N : ℕ} (hN : N ≠ 0) (θ : ℂ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp (θ / 4)) (Complex.exp_ne_zero _))
      (ofLink K N) = D.reducedColoredJonesValue N θ := by
  obtain ⟨m, w, h⟩ := exists_isClosure_mk K₀
  have hw := h.closureDiagram_represents
  have hKw : (Canon.BraidWord.closureDiagram w).IsKnotDiagram := hw.isKnotDiagram_iff.2 rfl
  have hDK : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 rfl
  have hred : D.reducedColoredJones (N : ℤ) = toA (normalized N m w) := by
    rw [← reducedColoredJones_closureDiagram w hKw hN, Canon.LinkDiagram.reducedColoredJones,
      Canon.LinkDiagram.reducedColoredJones,
      Canon.LinkDiagram.coloredJones_eq_of_isIsotopic hw hD (Canon.Link.isIsotopic_refl _) hKw
        (N : ℤ)]
  rw [ofLink_eq_invert_normalized h hK, Canon.LinkDiagram.reducedColoredJonesValue, hred,
    toA_apply, show D.numComponents = 1 from hDK]
  simp only [Nat.cast_one, sub_self, mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    one_mul]
  exact (Canon.MelvinMorton.eval_intLaurentToRatFunc
    (Units.mk0 _ (Complex.exp_ne_zero _)) _).symm

end ColoredJones

namespace Kashaev

/-- **Murakami–Murakami for knots of the 3-sphere.** Kashaev's invariant is the value at
`T = exp (2π i / (4N))` of the coloured Jones polynomial of colour `N`. -/
theorem ofLink_eq_eval₂_ofLink
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {N : ℕ} (hN : N ≠ 0) :
    ofLink K N = eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * π * Complex.I / N / 4)) (Complex.exp_ne_zero _))
      (ColoredJones.ofLink K N) := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, h⟩ := ColoredJones.exists_isClosure_mk K₀
  rw [ofLink_eq_reducedColoredJonesValue hK₀.symm h.closureDiagram_represents hN,
    ColoredJones.eval₂_ofLink_eq_reducedColoredJonesValue hK₀.symm h.closureDiagram_represents hN]

end Kashaev

end
