import Canon.AlgebraicGeometry.FarguesFontaine.PerfectoidPair
import Canon.Lemmas.ComplementaryLemmas.BunG.DenseSubfield
import Canon.Lemmas.ComplementaryLemmas.BunG.GaussNorm
import Canon.Lemmas.HuberRing.NonarchimedeanField

/-!
# Examples of affinoid perfectoid spaces

* `fieldPair`: the pair `(C, O_C)` of a complete nonarchimedean perfect field `C` of characteristic
  `p`. On the curve over `Spa(C, O_C)` the powers of `p` give different line bundles
  (`eq_of_frob_eq`).
* `geometricPair`: such a pair with `C` algebraically closed, over an algebraic closure of `𝔽_p`.
* `zeroPair`: the zero ring. Its functions `𝒪(Y_S)` are the zero ring.
-/

noncomputable section

open CategoryTheory NonarchimedeanField
open scoped NNReal

namespace ComplementaryLemmas.PairExamples

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

section Field

variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [CharP C p]
  [PerfectRing C p]

variable (p C) in
theorem exists_isPerfectoidTateAlgebra :
    ∃ _ : Algebra (ZMod p) C, IsPerfectoidTateAlgebra (ZMod p) C := by
  let := ZMod.algebra C p
  refine ⟨inferInstance, isTateRing, inferInstance, exists_le_nhds_of_cauchy, ?_⟩
  rw [ringChar.eq (ZMod p) p]
  exact bijective_frobenius C p

variable (i : k →+* C) (hi : ∀ a, ‖i a‖ ≤ 1)

variable (p) in
/-- The pair `(C, O_C)` of a complete nonarchimedean perfect field `C` with `k` in `O_C`. -/
def fieldPair : PerfectoidPair p k where
  obj := Under.mk (Y := ⟨C, huberPair C, inferInstance, exists_le_nhds_of_cauchy⟩)
    ⟨i, continuous_bot, fun a _ => mem_unitBall_iff.2 (hi a)⟩
  property := exists_isPerfectoidTateAlgebra p C

/-- The norm of `C` as a valuation on `O_C`. -/
def valuation : Valuation (fieldPair p i hi).plus ℝ≥0 :=
  (NormedField.valuation (K := C)).comap (Subring.subtype (unitBall C))

theorem valuation_le_one (a : (fieldPair p i hi).plus) : valuation i hi a ≤ 1 := a.2

instance : PreValuationRing (fieldPair p i hi).plus := by
  have key : ∀ a b : unitBall C, ‖(a : C)‖ ≤ ‖(b : C)‖ → b ∣ a := fun a b h => by
    by_cases hb : (b : C) = 0
    · have ha : a = 0 := Subtype.ext (norm_le_zero_iff.1 (h.trans_eq (by rw [hb, norm_zero])))
      exact ha ▸ dvd_zero b
    · exact Ideal.mem_span_singleton.1 ((mem_span_singleton_iff hb a).2 h)
  exact PreValuationRing.iff_dvd_total.2 ⟨fun a b => (le_total _ _).symm.imp (key b a) (key a b)⟩

theorem valuation_uniformizer : valuation i hi (fieldPair p i hi).uniformizer ≠ 0 ∧
    valuation i hi (fieldPair p i hi).uniformizer < 1 := by
  have h := (isPseudoUniformizer_iff (K := C)).1 (fieldPair p i hi).isPseudoUniformizer_uniformizer
  exact ⟨fun h₀ => h.1 (nnnorm_eq_zero.1 h₀), h.2⟩

/-- If `φ(u) pᵃ = u pᵇ` for a unit `u` of `𝒪(Y_S)`, `S = Spa(C, O_C)`, then `a = b`. -/
theorem eq_of_frob_eq [CharP k p] [PerfectRing k p]
    {u : ((PerfectoidPair.functions p k).obj (fieldPair p i hi)).ring} (hu : IsUnit u) {a b : ℕ}
    (h : ((PerfectoidPair.functions p k).obj (fieldPair p i hi)).frob u * p ^ a = u * p ^ b) :
    a = b :=
  WittGauss.eq_of_frobeniusEquiv_eq (valuation_le_one i hi) (valuation_uniformizer i hi).1
    (valuation_uniformizer i hi).2 k hu h

omit [CompleteSpace C] [PerfectRing C p] in
/-- The elements of `C` that are algebraic over the prime field lie in `O_C`. -/
theorem norm_le_one_of_isIntegral [Algebra (ZMod p) k] [Algebra.IsIntegral (ZMod p) k] (a : k) :
    ‖i a‖ ≤ 1 := by
  have : CharP (unitBall C) p := (Subring.subtype (unitBall C)).charP Subtype.val_injective p
  obtain ⟨f, hf, h⟩ := Algebra.IsIntegral.isIntegral (R := ZMod p) a
  have hx : IsIntegral (unitBall C) (i a) := by
    refine ⟨f.map (ZMod.castHom dvd_rfl _), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map, Subsingleton.elim (RingHom.comp _ _) (i.comp (algebraMap (ZMod p) k)),
      ← Polynomial.hom_eval₂, h, map_zero]
  obtain ⟨b, hb⟩ := (isIntegrallyClosedIn_iff.1 (isIntegrallyClosedIn_unitBall (K := C))).2 hx
  exact hb ▸ b.2

end Field

variable (p) in
/-- The geometric point `Spa(C, O_C)` over an algebraic closure `k` of `𝔽_p`, for the completed
algebraic closure `C` of `𝔽_p((X))`. -/
def geometricPair : PerfectoidPair p (AlgebraicClosure (ZMod p)) :=
  fieldPair p (IsAlgClosed.lift (R := ZMod p) (S := AlgebraicClosure (ZMod p))
    (M := PerfectoidFieldFp.PerfectoidFp p)).toRingHom (norm_le_one_of_isIntegral _)

section Zero

variable (p k)

theorem exists_isPerfectoidTateAlgebra_of_subsingleton (P : CompleteHuberPair.{0})
    [Subsingleton P.carrier] :
    ∃ _ : Algebra (ZMod p) P.carrier, IsPerfectoidTateAlgebra (ZMod p) P.carrier := by
  let : Algebra (ZMod p) P.carrier := RingHom.toAlgebra
    ⟨⟨⟨fun _ => 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, rfl,
      fun _ _ => Subsingleton.elim _ _⟩
  have := P.pair.isHuberRing
  exact ⟨inferInstance, { exists_isPseudoUniformizer := ⟨0, isUnit_of_subsingleton 0,
    tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _⟩ }, P.t2Space, P.complete,
    fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The zero ring, whose adic spectrum is empty. -/
def zeroPair : PerfectoidPair p k where
  obj := Under.mk (Y := discretePair PUnit)
    ⟨⟨⟨⟨fun _ => 0, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, continuous_bot, fun _ _ => trivial⟩
  property :=
    have : Subsingleton (discretePair PUnit).carrier := inferInstanceAs (Subsingleton PUnit)
    exists_isPerfectoidTateAlgebra_of_subsingleton p (discretePair PUnit)

instance [CharP k p] [PerfectRing k p] :
    Subsingleton ((PerfectoidPair.functions p k).obj (zeroPair p k)).ring := by
  have : Subsingleton (zeroPair p k).plus := inferInstanceAs (Subsingleton (⊤ : Subring PUnit))
  have h : (1 : WittVector p (zeroPair p k).plus) = 0 :=
    WittVector.ext fun _ => Subsingleton.elim _ _
  have h₁ := congrArg (CurveFunctions.of p (zeroPair p k).uniformizer) h
  rw [map_one, map_zero] at h₁
  exact subsingleton_of_zero_eq_one h₁.symm

end Zero

end ComplementaryLemmas.PairExamples
