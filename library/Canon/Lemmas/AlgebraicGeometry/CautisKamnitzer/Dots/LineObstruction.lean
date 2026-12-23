/-
The line of a cap does not lift to a deformation of the chains of length two.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.LineTransition
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The obstruction of the line of a cap

On the deformation of the chains of length two in a direction `c` with `c 0 ≠ c 1` no element of a
module over the overlap of the two charts of the line `z L 2 = 0` can be killed by lifts of both
equations of the line, coming from the two charts, and have only the equations of the line in its
annihilator modulo `ε`: the terms of degree one in the coordinate of the line disagree.  So
neither the line nor a line bundle on it lifts flatly.

## Main results

* `CautisKamnitzer.capLineChart`, `CautisKamnitzer.capLineOverlap`
* `CautisKamnitzer.eq_of_capLineLift`
-/

noncomputable section

open DualNumber TrivSqZeroExt LaurentPolynomial

namespace CautisKamnitzer

open Submodule Chain

variable {N : ℕ}

/-- The chart of the word `a`, `b`. -/
def capLineChart (a b : Fin 2) : ChartSet 2 := ⟨{![a, b]}, Finset.singleton_nonempty _⟩

/-- The overlap of the charts of the words `a`, `b` and `b`, `a`. -/
def capLineOverlap (a b : Fin 2) : ChartSet 2 := ⟨{![a, b], ![b, a]}, Finset.insert_nonempty _ _⟩

theorem capLineChart_le (a b : Fin 2) :
    capLineChart a b ≤ capLineOverlap a b ∧ capLineChart b a ≤ capLineOverlap a b :=
  ⟨fun _ hx => Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 hx)),
    fun _ hx => Finset.mem_insert.2 (Or.inr hx)⟩

theorem chartWord_capLineChart {a b : Fin 2} (hab : a ≠ b) :
    IsWordPair (chartWord (capLineChart a b)) a b := by
  have h : (capLineChart a b).2.choose = ![a, b] :=
    Finset.mem_singleton.1 (capLineChart a b).2.choose_spec
  refine ⟨?_, ?_, hab⟩
  · rw [chartWord, dif_pos (show 0 < 2 by omega), h]
    rfl
  · rw [chartWord, dif_pos (show 1 < 2 by omega), h]
    rfl

/-- A chain framed at the word of a chart of one word is framed there. -/
theorem isDeformedFramed_capLineChart {A : Type} [CommRing A] (hn : 2 < N) (a b : Fin 2)
    {L : ℕ → Submodule A (Fin 2 × Fin N → A)}
    (h : IsStackFramed (chartWord (capLineChart a b)) hn.le L) :
    IsDeformedFramed (chartFrames hn.le (capLineChart a b)) L := fun s hs i => by
  have h1 : chartFrames hn.le (capLineChart a b) = {wordFrame hn.le ![a, b]} :=
    Finset.image_singleton _ _
  have h2 := stackFrame_chartWord_mem hn (capLineChart a b)
  rw [h1, Finset.mem_singleton] at hs h2
  subst hs
  rw [← h2]
  exact h i (Nat.le_of_lt_succ i.2)

variable (hn : 2 < N) (c : Fin 2 → ℂ) {n : ℕ}

/-- The image of the coordinates in a smaller intersection. -/
theorem hasStepCoords_deformedRes (hn : n < N) (c : Fin n → ℂ) {U V : ChartSet n} (h : U ≤ V) :
    IsStackFramed (chartWord U) hn.le (chartDeformedChain hn c V) ∧
      HasStepCoords (chartWord U) hn.le (chartDeformedChain hn c V)
        fun i => deformedRes hn c h (inl (chartWordCoords hn U i)) := by
  refine ⟨(isUniversalDeformed_chartDeformedChain hn c V).2.1.isStackFramed
    (Finset.image_subset_image h (stackFrame_chartWord_mem hn U)), fun i => ?_⟩
  obtain ⟨v, hv, h0, h1, ht⟩ :=
    (chartDeformedChain_spec hn c U).2.2.map (deformedRes hn c h).toRingHom i
  exact ⟨v, coordMap_deformedRes hn c h i.2 ▸ hv, h0, h1, ht⟩

/-- The first and second coordinate of a chart, as deformed functions. -/
abbrev capLineCoord (a b : Fin 2) (i : Fin 2) : (chartOverlap hn.le (capLineChart a b))[ε] :=
  inl (chartWordCoords hn (capLineChart a b) i)

/-- The equation of the line, on the overlap, from the chart of `a`, `b`. -/
abbrev capLineEquation (a b : Fin 2) : (chartOverlap hn.le (capLineOverlap a b))[ε] :=
  deformedRes hn c (capLineChart_le a b).1 (capLineCoord hn a b 1)

/-- The same from the chart of `b`, `a`. -/
abbrev capLineEquation' (a b : Fin 2) : (chartOverlap hn.le (capLineOverlap a b))[ε] :=
  deformedRes hn c (capLineChart_le a b).2 (capLineCoord hn b a 1)

/-- The line of the two words over `ℂ[T;T⁻¹]`, coming from lines over polynomials in either
coordinate. -/
theorem exists_capLineChain {a b : Fin 2} {w w' : ℕ → Fin 2} (hn : 2 < N) (c : Fin 2 → ℂ)
    (hw : IsWordPair w a b) (hw' : IsWordPair w' b a) :
    ∃ La Lb : ℕ → Submodule (Polynomial ℂ) (Fin 2 × Fin N → Polynomial ℂ),
      (IsDeformedChain 2 (deformationParam c (0 : Polynomial ℂ)) La ∧ IsStackFramed w hn.le La ∧
        HasStepCoords w hn.le La ![Polynomial.X, 0]) ∧
      (IsDeformedChain 2 (deformationParam c (0 : Polynomial ℂ)) Lb ∧ IsStackFramed w' hn.le Lb ∧
        HasStepCoords w' hn.le Lb ![Polynomial.X, 0]) ∧
      IsStackFramed w' hn.le
        (fun k => coordMap (Polynomial.toLaurentAlg : Polynomial ℂ →ₐ[ℂ] ℂ[T;T⁻¹]).toRingHom
          (La k)) ∧
      ∀ k ≤ 2, coordMap (Polynomial.toLaurentAlg : Polynomial ℂ →ₐ[ℂ] ℂ[T;T⁻¹]).toRingHom (La k) =
        coordMap ((invert (R := ℂ)).toAlgHom.comp Polynomial.toLaurentAlg).toRingHom (Lb k) := by
  obtain ⟨La, hda, hfa, hca⟩ := exists_isDeformedChain (A := Polynomial ℂ) w hn c (mul_zero 0)
    ![Polynomial.X, 0]
  obtain ⟨Lb, hdb, hfb, hcb⟩ := exists_isDeformedChain (A := Polynomial ℂ) w' hn c (mul_zero 0)
    ![Polynomial.X, 0]
  let ιa : Polynomial ℂ →ₐ[ℂ] ℂ[T;T⁻¹] := Polynomial.toLaurentAlg
  let ιb : Polynomial ℂ →ₐ[ℂ] ℂ[T;T⁻¹] := invert.toAlgHom.comp Polynomial.toLaurentAlg
  let L := fun k => coordMap ιa.toRingHom (La k)
  let L' := fun k => coordMap ιb.toRingHom (Lb k)
  have hd : IsDeformedChain 2 (deformationParam c (0 : ℂ[T;T⁻¹])) L := by
    have := hda.map_algHom ιa
    rwa [map_zero] at this
  have hd' : IsDeformedChain 2 (deformationParam c (0 : ℂ[T;T⁻¹])) L' := by
    have := hdb.map_algHom ιb
    rwa [map_zero] at this
  have hf : IsStackFramed w hn.le L := fun k hk => by
    obtain ⟨M, hM⟩ := hfa k hk
    exact ⟨_, hM.coordMap _⟩
  have hf' : IsStackFramed w' hn.le L' := fun k hk => by
    obtain ⟨M, hM⟩ := hfb k hk
    exact ⟨_, hM.coordMap _⟩
  have hT : IsUnit ((ιa.toRingHom ∘ ![Polynomial.X, 0]) 0) := by
    show IsUnit (Polynomial.toLaurent (Polynomial.X : Polynomial ℂ))
    rw [Polynomial.toLaurent_X]
    exact isUnit_T 1
  have hfs := isStackFramed_swap hn.le hw hw' hf (hca.map ιa.toRingHom) hT
  obtain ⟨t', ht'⟩ := exists_hasStepCoords hfs
  obtain ⟨hs0, hs1⟩ := (hca.map ιa.toRingHom).swap hn.le hd hw hw' hf hfs ht'
  simp only [deformationParam_zero, sub_self, zero_mul, add_zero] at hs1
  have ht'eq : t' = ιb.toRingHom ∘ ![Polynomial.X, 0] := by
    funext i
    fin_cases i
    · have h1 : (T 1 : ℂ[T;T⁻¹]) * t' 0 = 1 := by simpa [ιa] using hs0
      show t' 0 = invert (Polynomial.toLaurent (Polynomial.X : Polynomial ℂ))
      rw [Polynomial.toLaurent_X, invert_T, ← one_mul (t' 0), ← T_zero,
        show (0 : ℤ) = -1 + 1 by rfl, T_add, mul_assoc, h1, mul_one]
    · simpa [ιa, ιb] using hs1
  exact ⟨La, Lb, ⟨hda, hfa, hca⟩, ⟨hdb, hfb, hcb⟩, hfs, fun k hk =>
    hd.eq_of_hasStepCoords hd' hfs hf' ht' (ht'eq ▸ hcb.map ιb.toRingHom) hk⟩

/-- Maps out of a deformed ring that kill `ε` and give the same chain commute with restriction. -/
theorem comp_deformedRes_eq {n : ℕ} (hn : n < N) (c : Fin n → ℂ) {U V : ChartSet n} (h : U ≤ V)
    {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C] {ι : B →ₐ[ℂ] C}
    {φ : (chartOverlap hn.le U)[ε] →ₐ[ℂ] B} {ψ : (chartOverlap hn.le V)[ε] →ₐ[ℂ] C}
    (hφ : φ ε = 0) (hψ : ψ ε = 0)
    (hk : ∀ k ≤ n, coordMap ψ.toRingHom (chartDeformedChain hn c V k) =
      coordMap ι.toRingHom (coordMap φ.toRingHom (chartDeformedChain hn c U k))) :
    ψ.comp (deformedRes hn c h) = ι.comp φ := by
  refine isDetectedBy_chartDeformedChain hn c U _ _ _ ?_ fun k hk' => ?_
  · rw [AlgHom.comp_apply, deformedRes_eps, hψ, AlgHom.comp_apply, hφ, map_zero]
  · rw [← coordMap_algHom_comp, coordMap_deformedRes hn c h hk', hk k hk', ← coordMap_algHom_comp]

/-- **Evaluation on the line**: the first coordinates become `T` and `T⁻¹`. -/
theorem exists_capLineEvaluation {a b : Fin 2} (hab : a ≠ b) :
    ∃ ψ : (chartOverlap hn.le (capLineOverlap a b))[ε] →ₐ[ℂ] ℂ[T;T⁻¹],
      ψ ε = 0 ∧ ψ (capLineEquation hn c a b) = 0 ∧
      ψ (deformedRes hn c (capLineChart_le a b).1 (capLineCoord hn a b 0)) = T 1 ∧
      (∀ f, ∃ P : Polynomial ℂ,
        ψ (deformedRes hn c (capLineChart_le a b).1 f) = Polynomial.toLaurent P) ∧
      ∀ g, ∃ Q : Polynomial ℂ,
        ψ (deformedRes hn c (capLineChart_le a b).2 g) = invert (Polynomial.toLaurent Q) := by
  have hwa := chartWord_capLineChart hab
  have hwb := chartWord_capLineChart (Ne.symm hab)
  obtain ⟨La, Lb, ⟨hda, hfa, hca⟩, ⟨hdb, hfb, hcb⟩, hfs, hLL⟩ := exists_capLineChain hn c hwa hwb
  obtain ⟨φa, ⟨hεa, hφa⟩, -⟩ := (isUniversalDeformed_chartDeformedChain hn c
    (capLineChart a b)).2.2 _ 0 (mul_zero 0) La hda (isDeformedFramed_capLineChart hn a b hfa)
  obtain ⟨φb, ⟨hεb, hφb⟩, -⟩ := (isUniversalDeformed_chartDeformedChain hn c
    (capLineChart b a)).2.2 _ 0 (mul_zero 0) Lb hdb (isDeformedFramed_capLineChart hn b a hfb)
  let ιa : Polynomial ℂ →ₐ[ℂ] ℂ[T;T⁻¹] := Polynomial.toLaurentAlg
  let L := fun k => coordMap ιa.toRingHom (La k)
  have hd : IsDeformedChain 2 (deformationParam c (0 : ℂ[T;T⁻¹])) L := by
    have := hda.map_algHom ιa
    rwa [map_zero] at this
  have hS : IsDeformedFramed (chartFrames hn.le (capLineOverlap a b)) L := by
    intro s hs i
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ((isDeformedFramed_capLineChart hn a b hfa).map ιa.toRingHom) _
        (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)) i
    · exact isDeformedFramed_capLineChart hn b a hfs _ (Finset.mem_image_of_mem _ hv) i
  obtain ⟨ψ, ⟨hψε, hψ⟩, -⟩ :=
    (isUniversalDeformed_chartDeformedChain hn c (capLineOverlap a b)).2.2 _ 0 (mul_zero 0) L hd hS
  have hra : ψ.comp (deformedRes hn c (capLineChart_le a b).1) = ιa.comp φa :=
    comp_deformedRes_eq hn c (capLineChart_le a b).1 hεa hψε fun k hk => by
      rw [hψ k hk, hφa k hk]
  have hrb : ψ.comp (deformedRes hn c (capLineChart_le a b).2) =
      ((invert (R := ℂ)).toAlgHom.comp Polynomial.toLaurentAlg).comp φb :=
    comp_deformedRes_eq hn c (capLineChart_le a b).2 hεb hψε fun k hk => by
      rw [hψ k hk, hφb k hk]
      exact hLL k hk
  have hco : φa.toRingHom ∘ (fun i => capLineCoord hn a b i) = ![Polynomial.X, 0] := by
    refine HasStepCoords.unique hfa (fun i => ?_) hca
    obtain ⟨v, hv, h0, h1, ht⟩ :=
      (chartDeformedChain_spec hn c (capLineChart a b)).2.2.map φa.toRingHom i
    exact ⟨v, hφa _ i.2 ▸ hv, h0, h1, ht⟩
  refine ⟨ψ, hψε, ?_, ?_, fun f => ⟨φa f, DFunLike.congr_fun hra f⟩,
    fun g => ⟨φb g, DFunLike.congr_fun hrb g⟩⟩
  · rw [capLineEquation, ← AlgHom.comp_apply, hra, AlgHom.comp_apply,
      show φa (capLineCoord hn a b 1) = 0 from congrFun hco 1, map_zero]
  · rw [← AlgHom.comp_apply, hra, AlgHom.comp_apply,
      show φa (capLineCoord hn a b 0) = Polynomial.X from congrFun hco 0]
    exact Polynomial.toLaurent_X

/-- Polynomials times `T ^ 2` have no term of degree one. -/
theorem coeff_one_toLaurent_mul_T_two (P : Polynomial ℂ) :
    (Polynomial.toLaurent P * T 2 : ℂ[T;T⁻¹]).coeff 1 = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | monomial m r =>
    rw [Polynomial.toLaurent_C_mul_T, mul_assoc, ← T_add, LaurentCoaction.coeff_C_mul_T,
      if_neg (by omega)]

/-- Polynomials in `T⁻¹` have no term of degree one. -/
theorem coeff_one_invert_toLaurent (P : Polynomial ℂ) :
    (invert (Polynomial.toLaurent P) : ℂ[T;T⁻¹]).coeff 1 = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m r =>
    rw [Polynomial.toLaurent_C_mul_T, map_mul, invert_C, invert_T,
      LaurentCoaction.coeff_C_mul_T, if_neg (by omega)]

/-- The relations on the overlap force equal parameters, the terms of degree one in `T`. -/
theorem eq_of_capLineRelation {R : Type} [CommRing R] [Algebra ℂ R] {M : Type*} [AddCommGroup M]
    [Module R M] {G : M} {e x y y' f g : R} {z z' : ℂ} (ψ : R →ₐ[ℂ] ℂ[T;T⁻¹])
    (hy' : y' = -(x * x * y) + (algebraMap ℂ R z * e - algebraMap ℂ R z' * e) * x)
    (hG : ∀ q, (e * q) • G = 0 → ψ q = 0) (hf : (y - e * f) • G = 0) (hg : (y' - e * g) • G = 0)
    (hx : ψ x = T 1) {P Q : Polynomial ℂ} (hP : ψ f = Polynomial.toLaurent P)
    (hQ : ψ g = invert (Polynomial.toLaurent Q)) : z = z' := by
  have h := hG (algebraMap ℂ R (z - z') * x - f * (x * x) - g) (by
    rw [show e * (algebraMap ℂ R (z - z') * x - f * (x * x) - g) =
        (y' - e * g) + x * x * (y - e * f) by rw [hy', map_sub]; ring,
      add_smul, mul_smul, hg, hf, smul_zero, add_zero])
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, AlgHom.commutes, hx, hP, hQ, ← T_add,
    LaurentPolynomial.algebraMap_apply] at h
  have h1 := congrArg (fun q : ℂ[T;T⁻¹] => q.coeff 1) h
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [show (1 : ℤ) + 1 = 2 by rfl, coeff_one_toLaurent_mul_T_two, coeff_one_invert_toLaurent,
    LaurentCoaction.coeff_C_mul_T, if_pos rfl, sub_zero, sub_zero] at h1
  exact sub_eq_zero.1 h1

/-- **The line does not lift.** An element killed by lifts of the equations from both charts,
whose multiples by `ε` are killed only by functions vanishing on the line, forces equal
parameters. -/
theorem eq_of_capLineLift {a b : Fin 2} (hab : a ≠ b) {M : Type*} [AddCommGroup M]
    [Module (chartOverlap hn.le (capLineOverlap a b))[ε] M] {G : M}
    (hG : ∀ q : (chartOverlap hn.le (capLineOverlap a b))[ε], (ε * q) • G = 0 →
      q ∈ Ideal.span {(ε : (chartOverlap hn.le (capLineOverlap a b))[ε]), capLineEquation hn c a b})
    (f : (chartOverlap hn.le (capLineChart a b))[ε])
    (hf : (capLineEquation hn c a b - ε * deformedRes hn c (capLineChart_le a b).1 f) • G = 0)
    (g : (chartOverlap hn.le (capLineChart b a))[ε])
    (hg : (capLineEquation' hn c a b - ε * deformedRes hn c (capLineChart_le a b).2 g) • G = 0) :
    c 0 = c 1 := by
  obtain ⟨hfa, hca⟩ := hasStepCoords_deformedRes hn c (capLineChart_le a b).1
  obtain ⟨hfb, hcb⟩ := hasStepCoords_deformedRes hn c (capLineChart_le a b).2
  have hs := (hca.swap hn.le (isUniversalDeformed_chartDeformedChain hn c (capLineOverlap a b)).1
    (chartWord_capLineChart hab) (chartWord_capLineChart (Ne.symm hab)) hfa hfb hcb).2
  obtain ⟨ψ, hψε, hψy, hψx, hψa, hψb⟩ := exists_capLineEvaluation hn c hab
  obtain ⟨P, hP⟩ := hψa f
  obtain ⟨Q, hQ⟩ := hψb g
  refine eq_of_capLineRelation ψ ?_ (fun q hq => ?_) hf hg hψx hP hQ
  · rw [deformationParam, deformationParam, dif_pos (show 0 < 2 by omega),
      dif_pos (show 1 < 2 by omega)] at hs
    exact hs
  · obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.1 (hG q hq)
    rw [← hrs, map_add, map_mul, map_mul, hψε, hψy, mul_zero, mul_zero, add_zero]

end CautisKamnitzer

end
