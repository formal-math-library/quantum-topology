/-
The de Rham differential of composite fields on integrals against a form.
-/
import Canon.Lemmas.Manifold.Integral.BoundaryParts
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.FieldTheoryResults.BVBFV.DeRhamField

/-!
# Integration by parts for composite fields

The derivation by the de Rham differential moves to the form in the functionals `∫ λ ∧ 𝔸ⁱ` and
`∫ λ ∧ 𝔹ᵢ`.

## Main results

* `FieldTheoryResults.BVBFV.derivation_integralAgainst`: **integration by parts**.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {R : Type} [CommRing R]

open Classical in
/-- A sum over the components of a vector with one component. -/
theorem sumImage_single {W W' : GradedSpace.{0}} {s : ℤ}
    (L : GradedLinearMap W' W s) {i : W'.Index} {j : W.Index} {h : W.degree j = W'.degree i + s}
    {φ : W'.space i →ₗ[ℝ] W.space j} (hL : L.toFun i = toDegreePart j h φ) (v : W'.space i)
    {g : W.Point → R} (h0 : g ⟨j, 0⟩ = 0) : L.sumImage ⟨i, v⟩ g = g ⟨j, φ v⟩ := by
  simp only [GradedLinearMap.sumImage, hL]
  exact DFinsupp.sum_single_index h0

/-- A derivation keeps the number of variables. -/
theorem derivation_of_length {W : GradedSpace.{0}} {s : ℤ} (L : GradedLinearMap W W s) (k : ℕ)
    {F : List W.Point → R} (hF : ∀ l, l.length ≠ k → F l = 0) (l : List W.Point)
    (h : l.length ≠ k) : L.derivation F l = 0 := by
  have hc {G : List W.Point → R} {x l} (h1 : ∀ y : W.Point, G (y :: l) = 0)
      (h2 : L.derivation (fun k => G (x :: k)) l = 0) : L.derivation G (x :: l) = 0 := by
    rw [show L.derivation G (x :: l) = L.sumImage x (fun y => G (y :: l)) +
      koszulSign R s (W.degree x.1) * L.derivation (fun k => G (x :: k)) l from rfl, h2,
      show L.sumImage x (fun y => G (y :: l)) = 0 from Finset.sum_eq_zero fun y _ => h1 _,
      mul_zero, add_zero]
  have hz {G : List W.Point → R} (hG : ∀ l, G l = 0) (l) : L.derivation G l = 0 := by
    induction l generalizing G with
    | nil => rfl
    | cons x l ih => exact hc (fun y => hG _) (ih fun l => hG _)
  induction l generalizing F k with
  | nil => rfl
  | cons x l ih =>
    refine hc (fun y => hF _ h) ?_
    rcases k with _ | k
    · exact hz (G := fun l => F (x :: l)) (fun l => hF (x :: l) (Nat.succ_ne_zero _)) l
    · exact ih k (fun l hl => hF _ fun h => hl (Nat.succ_injective h)) fun hl => h (congrArg _ hl)

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

variable (P) in
/-- The parts of the boundary are closed. -/
theorem isClosed_side (inA : Bool) : IsClosed (bif inA then P.aPart else P.aPartᶜ) := by
  cases inA
  exacts [P.isClopen_aPart.2.isClosed_compl, P.isClopen_aPart.1]

/-- The form `(-1) ^ r dα`. -/
theorem coe_signedDeriv (inA : Bool) (r : ℤ) {q : ℕ}
    (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q) :
    (signedDeriv (isClosed_side P inA) r q α).1 =
      (((r.negOnePow : ℤˣ) : ℤ) : ℝ) • Manifold.extDeriv (𝓡 n) α.1 :=
  Eq.trans (AddSubgroupClass.coe_zsmul _ _) (Int.cast_smul_eq_zsmul ℝ _ _).symm

/-- The derivation on one composite field, for a functional that is linear in it. -/
theorem derivation_singleton (inA : Bool)
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → R} {I : {I : List ι // I ≠ []}} {q : ℕ}
    (h0 : F [⟨Sum.inr (inA, I, q + 1),
      (0 : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (q + 1))⟩] = 0)
    (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q) :
    (deRhamField P ι ρ deg).derivation F [⟨Sum.inr (inA, I, q), α⟩] =
      F [⟨Sum.inr (inA, I, q + 1),
        signedDeriv (isClosed_side P inA) (compositeDegree n inA I.1.length - q) q α⟩] := by
  refine Eq.trans (congrArg (_ + ·) (mul_zero _)) ((add_zero _).trans ?_)
  exact sumImage_single (deRhamField P ι ρ deg) (i := Sum.inr (inA, I, q)) rfl α h0

variable [Algebra ℝ R]

variable (R ρ deg) in
open scoped Classical in
/-- The functional `∫ λ ∧ 𝔸ⁱ` (or `∫ λ ∧ 𝔹ᵢ`) of one boundary field, for a form `λ`. -/
def integralAgainst (inA : Bool) (i : ι) {p : ℕ}
    (lam : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    List (compositeSpace n P.N ι ρ P.aPart deg).Point → R
  | [⟨Sum.inr c, α⟩] => if (c.1, c.2.1.1) = (inA, [i]) then
      algebraMap ℝ R (Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms lam
        (show sideForms n P.N (bif c.1 then P.aPart else P.aPartᶜ) c.2.2 from α).1))
    else 0
  | _ => 0

variable (inA : Bool) (i : ι) {p : ℕ} (lam : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)

/-- It vanishes on lists of another length than one. -/
theorem integralAgainst_of_length {l : List (compositeSpace n P.N ι ρ P.aPart deg).Point}
    (h : l.length ≠ 1) : integralAgainst R ρ deg inA i lam l = 0 := by
  rcases l with _ | ⟨⟨_ | _, _⟩, _ | ⟨_, _⟩⟩
  all_goals first | rfl | exact absurd rfl h

/-- Its value on one field. -/
theorem integralAgainst_singleton (hw : [i] ≠ []) {q : ℕ}
    (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q) :
    integralAgainst R ρ deg inA i lam [⟨Sum.inr (inA, ⟨[i], hw⟩, q), α⟩] =
      algebraMap ℝ R (Manifold.integral (𝓡 n) P.boundaryOrientation
        (Manifold.wedgeForms lam α.1)) :=
  if_pos rfl

/-- It vanishes where the degrees do not add up to that of the boundary. -/
theorem integralAgainst_of_degree {c : Bool × {I : List ι // I ≠ []} × ℕ} (h : p + c.2.2 ≠ n)
    (α : (compositeSpace n P.N ι ρ P.aPart deg).space (Sum.inr c)) :
    integralAgainst R ρ deg inA i lam [⟨Sum.inr c, α⟩] = 0 := by
  have h0 : Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms lam
      (show sideForms n P.N (bif c.1 then P.aPart else P.aPartᶜ) c.2.2 from α).1) = 0 :=
    dif_neg (by rwa [finrank_euclideanSpace_fin])
  rw [integralAgainst, h0, map_zero, ite_self]

variable {lam}

open Classical in
/-- **Integration by parts**: the derivation of `∫ λ ∧ 𝔸ⁱ` is `(-1) ^ d ∫ dλ ∧ 𝔸ⁱ`, that of
`∫ λ ∧ 𝔹ᵢ` is `-∫ dλ ∧ 𝔹ᵢ`. -/
theorem derivation_integralAgainst (hl : Manifold.IsSmoothForm (𝓡 n) lam) (l) :
    (deRhamField P ι ρ deg).derivation (integralAgainst R ρ deg inA i lam) l =
      (if inA then (-1) ^ (n + 1) else -1) *
        integralAgainst R ρ deg inA i (Manifold.extDeriv (𝓡 n) lam) l := by
  have hz {a b d : R} (hb : b = 0) (hd : d = 0) : b = a * d := by rw [hb, hd, mul_zero]
  by_cases h1 : l.length = 1
  swap
  · exact hz (derivation_of_length _ 1 (fun _ => integralAgainst_of_length inA i lam) l h1)
      (integralAgainst_of_length inA i _ h1)
  obtain ⟨⟨r | ⟨b, ⟨w, hw⟩, q⟩, α⟩, rfl⟩ := List.length_eq_one_iff.1 h1
  · refine hz ?_ rfl
    exact (congrArg (_ + ·) (mul_zero _)).trans ((add_zero _).trans DFinsupp.sum_zero_index)
  change sideForms n P.N (bif b then P.aPart else P.aPartᶜ) q at α
  have hs := derivation_singleton (ρ := ρ) (deg := deg) b (I := ⟨w, hw⟩)
    (F := integralAgainst R ρ deg inA i lam) (q := q) ?_ α
  by_cases hc : (b, w) = (inA, [i])
  swap
  · exact hz (hs.trans (if_neg hc)) (if_neg hc)
  by_cases h : p + q + 1 = n
  swap
  · exact hz (hs.trans (integralAgainst_of_degree inA i lam (c := (b, ⟨w, hw⟩, q + 1)) h _))
      (integralAgainst_of_degree inA i _ (c := (b, ⟨w, hw⟩, q)) (show p + 1 + q ≠ n by omega) α)
  · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hc
    have hk : p + q + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      h.trans finrank_euclideanSpace_fin.symm
    have ht := Manifold.integral_extDeriv_wedgeForms P.boundaryOrientation hk hl α.2.1
    rw [Manifold.integral_extDeriv_eq_zero _ hk
      (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hl α.2.1)] at ht
    refine (hs.trans (integralAgainst_singleton b i lam hw _)).trans (Eq.trans ?_
      (congrArg (_ * ·) (integralAgainst_singleton b i _ hw α).symm))
    rw [coe_signedDeriv, Manifold.LocalCohomology.wedgeForms_smul_right,
      Manifold.LocalCohomology.integral_smul_form _ _ _ hk, eq_neg_of_add_eq_zero_left ht.symm]
    generalize Manifold.integral (𝓡 n) P.boundaryOrientation
      (Manifold.wedgeForms lam (Manifold.extDeriv (𝓡 n) α.1)) = x
    have hn : (-1 : ℝ) ^ n = (-1) ^ p * (-1) ^ q * -1 := by rw [← h]; ring
    have hp : ((-1 : ℝ) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have e : ((((compositeDegree n b [i].length - q).negOnePow : ℤˣ) : ℤ) : ℝ) * x =
        (if b then (-1) ^ (n + 1) else -1) * -((-1) ^ p * x) := by
      cases b
      · have hd : compositeDegree n false 1 - q = p := by simp [compositeDegree]; omega
        simp only [List.length_singleton, hd, Int.coe_negOnePow_natCast]
        push_cast
        simp
      · have hd : (compositeDegree n true 1 - q).negOnePow = ((q + 1 : ℕ) : ℤ).negOnePow := by
          rw [Int.negOnePow_eq_iff]
          exact ⟨-q, by simp [compositeDegree]; ring⟩
        simp only [List.length_singleton, hd, Int.coe_negOnePow_natCast]
        push_cast
        rw [pow_succ _ n, hn]
        linear_combination ((-1 : ℝ) ^ q * x) * hp
    refine (congrArg (algebraMap ℝ R) e).trans ((map_mul _ _ _).trans (congrArg (· * _) ?_))
    cases b <;> simp
  · by_cases h' : (b, w) = (inA, [i])
    · refine (if_pos h').trans ?_
      have h0 : Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms lam
          ((0 : ℝ) • (0 : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) (q + 1)).1)) = 0 := by
        by_cases hk : p + (q + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
        · rw [Manifold.LocalCohomology.wedgeForms_smul_right,
            Manifold.LocalCohomology.integral_smul_form _ _ _ hk, zero_mul]
        · exact dif_neg hk
      rw [zero_smul] at h0
      exact (congrArg _ h0).trans (map_zero _)
    · exact if_neg h'

end FieldTheoryResults.BVBFV
