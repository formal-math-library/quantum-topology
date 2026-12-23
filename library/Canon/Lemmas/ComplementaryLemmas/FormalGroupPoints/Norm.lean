import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.SecondOrder
import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.Group
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-!
# The norm on the points of a formal group law

Let `L/K` be a finite Galois extension of complete valued fields and `F` a commutative formal group
law over a ring of integers of `K`. The sum under `F` of the conjugates of a point of `F` with
values in `L` is a point with values in `K`. For the multiplicative law it is `N(1 + x) - 1`.
-/

noncomputable section

open scoped NNReal

namespace ComplementaryLemmas.FormalGroup

variable {K L : Type*} [Field L] [Valued L ℝ≥0]

section Action

/-- Automorphisms of an algebraic extension of a complete field preserve the valuation. -/
theorem v_galois [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] [Algebra K L]
    [Algebra.IsAlgebraic K L] (hL : ∀ k : K, Valued.v (algebraMap K L k) = ‖k‖₊)
    (σ : Gal(L/K)) (x : L) : Valued.v (σ x) = Valued.v x := by
  let f : AbsoluteValue L ℝ :=
    { toFun := fun x => ((Valued.v x : ℝ≥0) : ℝ)
      map_mul' := fun x y => by simp
      nonneg' := fun x => NNReal.coe_nonneg _
      eq_zero' := fun x => by simp
      add_le' := fun x y => by
        have h := (Valued.v.map_add x y).trans (max_le_add_of_nonneg zero_le zero_le)
        exact_mod_cast h }
  have h (x : L) : ((Valued.v x : ℝ≥0) : ℝ) = spectralNorm K L x :=
    spectralNorm_unique_field_norm_ext (K := K) (f := f) (fun k => by
      change ((Valued.v (algebraMap K L k) : ℝ≥0) : ℝ) = ‖k‖
      rw [hL, coe_nnnorm]) x
  rw [← NNReal.coe_inj, h, h, spectralNorm_eq_of_equiv σ x]

variable [Field K] [Algebra K L]

/-- The action of the Galois group on the integers, if it preserves the valuation. -/
@[instance_reducible]
def integerAction (h : ∀ (σ : Gal(L/K)) (x : L), Valued.v (σ x) = Valued.v x) :
    MulSemiringAction Gal(L/K) (Valued.integer L) where
  smul σ x := ⟨σ x, (h σ x).trans_le x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ x y := Subtype.ext (map_add σ (x : L) y)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ x y := Subtype.ext (map_mul σ (x : L) y)

/-- Automorphisms that preserve the valuation are continuous. -/
theorem continuous_of_v_eq {σ : L →+* L} (h : ∀ x, Valued.v (σ x) = Valued.v x) :
    Continuous σ := by
  refine continuous_of_continuousAt_zero σ ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero L ℝ≥0).tendsto_iff
    (Valued.hasBasis_nhds_zero L ℝ≥0)]
  refine fun γ _ => ⟨γ, trivial, fun x hx => ?_⟩
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
  rwa [h]

end Action

variable [Field K] [Algebra K L] [FiniteDimensional K L] {A : Type*} [CommRing A]
  [Algebra A (Valued.integer L)] (F : FormalGroup A)
  (h : ∀ (σ : Gal(L/K)) (x : L), Valued.v (σ x) = Valued.v x)

/-- The sum under `F` of the conjugates of an integer `x` of `L`. -/
def conjSum (x : Valued.integer L) : Valued.integer L :=
  (Finset.univ : Finset Gal(L/K)).toList.foldr
    (fun σ y => F.evalAdd ⟨σ x, (h σ x).trans_le x.2⟩ y) 0

variable [CompleteSpace L]

/-- The sum under `F` of the conjugates of a point with values in `L` lies in `K`. -/
theorem exists_algebraMap_eq_conjSum [IsGalois K L] [F.IsComm]
    (hA : ∀ (σ : Gal(L/K)) (a : A), σ (algebraMap A (Valued.integer L) a : L) =
      algebraMap A (Valued.integer L) a) (x : F.Points L) :
    ∃ k : K, algebraMap K L k = conjSum F h x.val := by
  let _ := integerAction h
  have : SMulCommClass Gal(L/K) A (Valued.integer L) := ⟨fun σ a y => Subtype.ext (by
    rw [Algebra.smul_def, Algebra.smul_def]
    change σ ((algebraMap A (Valued.integer L) a : L) * y) = algebraMap A (Valued.integer L) a * σ y
    rw [map_mul, hA])⟩
  have : ContinuousConstSMul Gal(L/K) (Valued.integer L) := ⟨fun σ =>
    ((continuous_of_v_eq (σ := (σ : L →+* L)) (h σ)).comp continuous_subtype_val).subtype_mk _⟩
  exact IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed (F := K) _).2 fun σ =>
    congrArg Subtype.val (smul_foldr_univ F σ (isTopologicallyNilpotent_of_mem x.mem)))

omit [FiniteDimensional K L] [CompleteSpace L] in
/-- The conjugates of a point are points. -/
theorem conj_mem {x : Valued.integer L} (hx : x ∈ Valued.maximalIdeal L) (σ : Gal(L/K)) :
    (⟨σ x, (h σ x).trans_le x.2⟩ : Valued.integer L) ∈ Valued.maximalIdeal L :=
  mem_maximalIdeal_iff.2 ((h σ x).trans_lt (mem_maximalIdeal_iff.1 hx))

/-- The sum of the conjugates of a point is a point. -/
theorem conjSum_mem {x : Valued.integer L} (hx : x ∈ Valued.maximalIdeal L) :
    conjSum F h x ∈ Valued.maximalIdeal L := by
  have hn (σ : Gal(L/K)) := isTopologicallyNilpotent_of_mem (conj_mem h hx σ)
  rw [conjSum]
  induction (Finset.univ : Finset Gal(L/K)).toList with
  | nil => exact Ideal.zero_mem _
  | cons σ l ih =>
    exact evalAdd_mem F isClosed_maximalIdeal (hn σ) (isTopologicallyNilpotent_foldr F hn l)
      (conj_mem h hx σ) ih

omit [CompleteSpace L] in
/-- For `𝔾ₘ(X, Y) = X + Y + XY` the sum of the conjugates of `x` is `N(1 + x) - 1`. -/
theorem conjSum_multiplicative [IsGalois K L] (x : Valued.integer L) :
    (conjSum (FormalGroup.𝔾ₘ (R := A)) h x : L) =
      algebraMap K L (Algebra.norm K (1 + (x : L))) - 1 := by
  have key (y w : Valued.integer L) : (FormalGroup.𝔾ₘ (R := A)).evalAdd y w = y + w + y * w := by
    have : ((FormalGroup.𝔾ₘ (R := A)).map (algebraMap A (Valued.integer L))).toPowerSeries =
        ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) (Valued.integer L)) : MvPowerSeries (Fin 2) (Valued.integer L)) := by
      simp [MvPowerSeries.map_X]
    rw [FormalGroup.evalAdd, this, MvPowerSeries.eval₂_coe]
    simp
  rw [Algebra.norm_eq_prod_automorphisms, conjSum, ← Finset.prod_map_toList]
  induction (Finset.univ : Finset Gal(L/K)).toList with
  | nil => simp
  | cons g l ih =>
    rw [List.foldr_cons, List.map_cons, List.prod_cons, key, Subring.coe_add, Subring.coe_add,
      Subring.coe_mul, ih, map_add, map_one]
    ring

/-- The sum under `F` of the conjugates of a point `x` differs from the trace by at most `|x|²`. -/
theorem v_conjSum_sub_trace_le [IsGalois K L] {x : Valued.integer L}
    (hx : x ∈ Valued.maximalIdeal L) :
    Valued.v ((conjSum F h x : L) - algebraMap K L (Algebra.trace K L x)) ≤
      Valued.v (x : L) ^ 2 := by
  let f (σ : Gal(L/K)) : Valued.integer L := ⟨σ x, (h σ x).trans_le x.2⟩
  let J : Ideal (Valued.integer L) :=
    { carrier := {z | Valued.v (z : L) ≤ Valued.v ((x : L) ^ 2)}
      add_mem' := fun {y z} hy hz => (Valued.v.map_add (y : L) z).trans (max_le hy hz)
      zero_mem' := by simp
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at hz ⊢
        exact (mul_le_of_le_one_left' c.2).trans hz }
  have hJ : IsClosed (J : Set (Valued.integer L)) := by
    have e : (J : Set (Valued.integer L)) = ((↑) : Valued.integer L → L) ⁻¹'
        {z | Valued.v.restrict z ≤ Valued.v.restrict ((x : L) ^ 2)} := by
      ext z
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Valuation.restrict_le_iff]
      rfl
    rw [e]
    exact (Valued.isClosed_closedBall L _).preimage continuous_subtype_val
  have hfJ (σ τ : Gal(L/K)) : f σ * f τ ∈ J := by
    change Valued.v (σ x * τ x) ≤ Valued.v ((x : L) ^ 2)
    rw [map_mul, h, h, map_pow, sq]
  have key := foldr_evalAdd_sub_sum_mem F hJ
    (fun σ => isTopologicallyNilpotent_of_mem (conj_mem h hx σ)) hfJ
    (Finset.univ : Finset Gal(L/K)).toList
  rw [trace_eq_sum_automorphisms, ← map_pow, ← Finset.sum_map_toList]
  change Valued.v ((conjSum F h x - ((Finset.univ : Finset Gal(L/K)).toList.map f).sum :
    Valued.integer L) : L) ≤ _ at key
  have e := map_list_sum (Valued.integer L).subtype ((Finset.univ : Finset Gal(L/K)).toList.map f)
  rw [List.map_map] at e
  exact (congrArg (fun z => Valued.v ((conjSum F h x : L) - z)) e).symm.trans_le key

/-- The sum under `F` of the conjugates of a point of `K` is not zero unless the point is, if the
degree of the extension is a unit in the integers. -/
theorem conjSum_ne_zero [IsGalois K L] {x : Valued.integer L} (hx : x ∈ Valued.maximalIdeal L)
    (hx0 : x ≠ 0) {k : K} (hk : algebraMap K L k = x)
    (hn : Valued.v (Module.finrank K L : L) = 1) : conjSum F h x ≠ 0 := by
  intro h0
  have h1 := v_conjSum_sub_trace_le F h hx
  rw [h0, ← hk, Algebra.trace_algebraMap, nsmul_eq_mul, map_mul, map_natCast, hk, Subring.coe_zero,
    zero_sub, Valuation.map_neg, map_mul, hn, one_mul, sq] at h1
  have hv : Valued.v (x : L) ≠ 0 := by simpa using hx0
  exact absurd (mem_maximalIdeal_iff.1 hx) (not_lt.2 (one_le_of_le_mul_right₀ (by positivity) h1))

end ComplementaryLemmas.FormalGroup
