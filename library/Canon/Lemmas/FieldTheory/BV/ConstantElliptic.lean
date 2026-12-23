/-
Elliptic complexes with constant coefficients on Euclidean space.
-/
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham

/-!
# First order elliptic complexes with constant coefficients

On a trivial bundle over `ℝⁿ` an operator `∑ L_i ∂_i` of degree one, whose coefficients
anticommute, makes an elliptic complex as soon as every symbol `∑ ξ_i L_i` with `ξ ≠ 0` has a
contraction.

## Main results

* `BVTheory.isEllipticComplex_firstOrder`
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
  {L : Fin n → (Fin E.size → ℝ) →L[ℝ] (Fin E.size → ℝ)}

/-- The part of degree `p` of a value. -/
def degreeProj (E : FieldBundle n (EuclideanSpace ℝ (Fin n))) (p : ℤ) :
    (Fin E.size → ℝ) →L[ℝ] (Fin E.size → ℝ) :=
  ContinuousLinearMap.pi fun c => if E.degree c = p then ContinuousLinearMap.proj (R := ℝ) c else 0

theorem degreeProj_apply (p : ℤ) (v : Fin E.size → ℝ) (c : Fin E.size) :
    degreeProj E p v c = if E.degree c = p then v c else 0 := by
  unfold degreeProj
  split_ifs <;> simp [*]

theorem onDegree_firstOrder (p : ℤ) :
    FieldOp.onDegree (E := E) (firstOrder L (ContinuousLinearMap.id ℝ _)) p =
      firstOrder L (degreeProj E p) := by
  funext u
  have : (fun x c => if E.degree c = p then u x c else 0) = fun y => degreeProj E p (u y) := by
    funext x c
    exact (degreeProj_apply p (u x) c).symm
  show firstOrder L _ _ = _
  rw [this]
  rfl

/-- **Constant coefficients**: an operator `∑ L_i ∂_i` of degree one on a trivial bundle over `ℝⁿ`
makes an elliptic complex when the `L_i` anticommute and every symbol `∑ ξ_i L_i`, `ξ ≠ 0`, is
contractible. -/
theorem isEllipticComplex_firstOrder (hE : ∀ x, E.proj x = 1)
    (hdeg : ∀ i v a, (∀ c, E.degree c + 1 = E.degree a → v c = 0) → L i v a = 0)
    (hsq : ∀ i j v, L i (L j v) + L j (L i v) = 0)
    (hK : ∀ ξ : Fin n → ℝ, ξ ≠ 0 → ∃ K : (Fin E.size → ℝ) → (Fin E.size → ℝ), K 0 = 0 ∧
      ∀ v, ∑ i, ξ i • L i (K v) + K (∑ i, ξ i • L i v) = v) :
    IsEllipticComplex (E := E) (firstOrder L (ContinuousLinearMap.id ℝ _)) := by
  have hproj : ∀ u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ, E.projectField u = u :=
    fun u => funext fun x => by simp [FieldBundle.projectField, hE]
  have hcomp : ∀ {u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ}, ContDiff ℝ ∞ u →
      ∀ i c x, partialDeriv i u x c = partialDeriv i (fun y => u y c) x := fun hu i c x =>
    (congrFun (partialDeriv_comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin E.size => ℝ) c) hu i) x).symm
  refine ⟨⟨⟨1, isDiffOpOfOrder_firstOrder _ _⟩, fun u _ => by rw [hproj], fun u _ => hproj _,
    fun u hu a x h => ?_⟩, fun u hu => ?_, fun _ => 1, fun p => ?_,
    fun x f hf hdf p v _ hv h0 => ?_⟩
  · -- the degree
    have hu' := contMDiff_iff_contDiff.mp hu
    rw [firstOrder_apply _ _ hu', Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => hdeg i _ a fun c hc => ?_
    rw [ContinuousLinearMap.id_apply, hcomp hu',
      show (fun y => u y c) = fun _ => (0 : ℝ) from funext fun y => h y c hc, partialDeriv_const]
    rfl
  · -- the square
    have hu' := contMDiff_iff_contDiff.mp hu
    have h1 : ContDiff ℝ ∞ (firstOrder L (ContinuousLinearMap.id ℝ (Fin E.size → ℝ)) u) :=
      contMDiff_iff_contDiff.mp ((isDiffOpOfOrder_firstOrder L _).contMDiff_apply u hu)
    have hL : ∀ i, ContDiff ℝ ∞ fun y => L i (partialDeriv i u y) := fun i =>
      (L i).contDiff.comp (contDiff_partialDeriv hu' i)
    have h2 : ∀ j y, partialDeriv j (firstOrder L (ContinuousLinearMap.id ℝ (Fin E.size → ℝ)) u) y =
        ∑ i, L i (partialDeriv j (partialDeriv i u) y) := fun j y => by
      have e : firstOrder L (ContinuousLinearMap.id ℝ (Fin E.size → ℝ)) u =
          fun y => ∑ i, L i (partialDeriv i u y) := funext fun y => firstOrder_apply _ _ hu' y
      rw [e, partialDeriv, fderiv_fun_sum fun i _ => (hL i).differentiable (by simp) y,
        _root_.sum_apply]
      exact Finset.sum_congr rfl fun i _ =>
        congrFun (partialDeriv_comp (L i) (contDiff_partialDeriv hu' i) j) y
    funext x
    rw [firstOrder_apply _ _ h1, Pi.zero_apply]
    simp only [ContinuousLinearMap.id_apply, h2, map_sum]
    have key : ∑ j, ∑ i, L j (L i (partialDeriv j (partialDeriv i u) x)) =
        -∑ j, ∑ i, L j (L i (partialDeriv j (partialDeriv i u) x)) := by
      conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_comm hu' i j]
      exact eq_neg_of_add_eq_zero_left (hsq j i _)
    exact self_eq_neg.1 key
  · rw [onDegree_firstOrder]
    exact isDiffOpOfOrder_firstOrder _ _
  · -- the symbol
    have hf' := contMDiff_iff_contDiff.mp hf
    set ξ : Fin n → ℝ := fun i => partialDeriv i f x with hξ
    have hξ0 : ξ ≠ 0 := fun h => hdf <| by
      rw [mfderiv_eq_fderiv]
      show (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) = 0
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => ?_)
      simpa [hξ, partialDeriv] using congrFun h i
    have hsymb : ∀ q w, (FieldOp.onDegree (E := E) (firstOrder L (ContinuousLinearMap.id ℝ _))
        q).symbol 1 f x w = ∑ i, ξ i • L i (degreeProj E q w) := fun q w => by
      rw [onDegree_firstOrder]
      exact congrFun (commutator_firstOrder L (degreeProj E q) hf' contDiff_const) x
    obtain ⟨K, hK0, hK⟩ := hK ξ hξ0
    rw [hsymb] at h0
    have hv' : degreeProj E p v = v := funext fun c => by
      rw [degreeProj_apply]
      split_ifs with h
      exacts [rfl, (hv c h).symm]
    rw [hv'] at h0
    refine ⟨K v, ?_⟩
    have hKv := hK v
    rw [h0, hK0, add_zero] at hKv
    rw [hsymb]
    funext a
    have hsum : ∀ w : Fin E.size → ℝ, (∑ i, ξ i • L i w) a = ∑ i, ξ i * L i w a := fun w => by
      simp
    by_cases ha : E.degree a = p
    · rw [← hKv, hsum, hsum]
      refine Finset.sum_congr rfl fun i _ => congrArg (ξ i * ·) (sub_eq_zero.1 ?_)
      rw [← Pi.sub_apply, ← map_sub]
      refine hdeg i _ a fun c hc => ?_
      rw [Pi.sub_apply, degreeProj_apply, if_pos (by omega), hKv, sub_self]
    · rw [hv a ha, hsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hdeg i _ a fun c hc => ?_, mul_zero]
      rw [degreeProj_apply, if_neg (by omega)]

end BVTheory
