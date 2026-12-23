import Canon.Algebra.Lie.Bialgebra.Quantization.RMatrix
import Canon.Algebra.Lie.Bialgebra.Quantization.Sanity
import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.Lie.TensorProduct
import Canon.Hadic.QUEAlgebraPair
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Hadic.EnvelopingRMatrixCoefficients
import Canon.Lemmas.Quantization.QuasitriangularBialgebra
import Canon.Lemmas.Quantization.TwistElement
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Tests for quasitriangular QUE algebras

For the undeformed maps the notion is, coefficient by coefficient, the identities of a universal
R-matrix, and it agrees with the `h`-adic notion. The Jordanian quantization of the nonabelian
two-dimensional Lie algebra is quasitriangular with `R = 1 + h r` modulo `h²`, and in any
quasitriangular QUE algebra with undeformed product the term of index `1` of `R` gives the
cobracket. On `U(ℚ²)⟦h⟧` the series `exp(h x ⊗ y)` is a quasitriangular structure, while `1 + h`,
and `1` on a QUE algebra with nonzero cobracket, are not.
-/

noncomputable section

universe u v

open scoped TensorProduct

open TensorProduct (lid rid tensorTensorTensorComm)
open FormalLinearMap (seriesComp seriesTensor seriesConst)

namespace QuantizationRMatrixSanity


section Series

variable {k : Type u} [CommRing k] {V W X V' W' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W']

theorem const_comp (f : W →ₗ[k] X) (G : ℕ → V →ₗ[k] W) (n : ℕ) :
    seriesComp (seriesConst f) G n = f ∘ₗ G n := by
  simp only [seriesComp, seriesConst]
  rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have : i ≠ 0 := fun hi => hne (by simp_all)
    simp [Pi.single_eq_of_ne this]

theorem comp_const (F : ℕ → W →ₗ[k] X) (g : V →ₗ[k] W) (n : ℕ) :
    seriesComp F (seriesConst g) n = F n ∘ₗ g := by
  simp only [seriesComp, seriesConst]
  rw [Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have : j ≠ 0 := fun hi => hne (by simp_all)
    simp [Pi.single_eq_of_ne this]

theorem const_tensor (f : V →ₗ[k] W) (G : ℕ → V' →ₗ[k] W') (n : ℕ) :
    seriesTensor (seriesConst f) G n = TensorProduct.map f (G n) := by
  simp only [seriesTensor, seriesConst]
  rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have : i ≠ 0 := fun hi => hne (by simp_all)
    simp [Pi.single_eq_of_ne this]

theorem tensor_const (F : ℕ → V →ₗ[k] W) (g : V' →ₗ[k] W') (n : ℕ) :
    seriesTensor F (seriesConst g) n = TensorProduct.map (F n) g := by
  simp only [seriesTensor, seriesConst]
  rw [Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have : j ≠ 0 := fun hi => hne (by simp_all)
    simp [Pi.single_eq_of_ne this]

theorem const_const (f : V →ₗ[k] W) (f' : V' →ₗ[k] W') :
    seriesTensor (seriesConst f) (seriesConst f') = seriesConst (TensorProduct.map f f') := by
  funext n
  rw [const_tensor]
  rcases n with _ | n <;> simp [seriesConst]

theorem comp_const_const (f : W →ₗ[k] X) (f' : V →ₗ[k] W) :
    seriesComp (seriesConst f) (seriesConst f') = seriesConst (f ∘ₗ f') := by
  funext n
  rw [const_comp]
  rcases n with _ | n <;> simp [seriesConst]

end Series

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Bialgebra k A]

open Algebra.TensorProduct (includeLeft includeRight)

/-- The multiplication of `A ⊗ B` after the middle shuffle. -/
theorem shuffle_tmul {B : Type*} [Ring B] [Algebra k B] (f : B ⊗[k] B →ₗ[k] B)
    (hf : ∀ x y, f (x ⊗ₜ y) = x * y) {C : Type*} [Ring C] [Algebra k C] (f' : C ⊗[k] C →ₗ[k] C)
    (hf' : ∀ x y, f' (x ⊗ₜ y) = x * y) (x y : B ⊗[k] C) :
    TensorProduct.map f f' (tensorTensorTensorComm k B C B C (x ⊗ₜ y)) = x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, add_mul]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd, mul_add]
    | tmul c d => simp [hf, hf', Algebra.TensorProduct.tmul_mul_tmul]

theorem m₂_tmul (x y : A ⊗[k] A) :
    TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k A)
      (tensorTensorTensorComm k A A A A (x ⊗ₜ y)) = x * y :=
  shuffle_tmul _ (fun _ _ => LinearMap.mul'_apply) _ (fun _ _ => LinearMap.mul'_apply) x y


/-- The element with coefficients `R`, as a sequence of maps from `k`. -/
abbrev el {V : Type*} [AddCommMonoid V] [Module k V] (R : ℕ → V) : ℕ → k →ₗ[k] V :=
  fun n => LinearMap.toSpanSingleton k V (R n)

theorem pair_apply {V W X : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    [AddCommMonoid X] [Module k X] (m : V ⊗[k] W →ₗ[k] X) (F : ℕ → k →ₗ[k] V)
    (G : ℕ → k →ₗ[k] W) (n : ℕ) :
    seriesComp (seriesConst m)
        (seriesComp (seriesTensor F G) (seriesConst (lid k k).symm.toLinearMap)) n 1 =
      ∑ p ∈ Finset.antidiagonal n, m (F p.1 1 ⊗ₜ G p.2 1) := by
  simp [const_comp, comp_const, seriesTensor, map_sum]

theorem map_inl (t : A ⊗[k] A) : TensorProduct.map
    (TensorProduct.map LinearMap.id (Algebra.linearMap k A) ∘ₗ (rid k A).symm.toLinearMap)
    LinearMap.id t = Algebra.TensorProduct.map (includeLeft (R := k) (S := k) (B := A))
      (AlgHom.id k A) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

theorem map_inr (t : A ⊗[k] A) : TensorProduct.map
    (TensorProduct.map (Algebra.linearMap k A) LinearMap.id ∘ₗ (lid k A).symm.toLinearMap)
    LinearMap.id t = Algebra.TensorProduct.map (includeRight (R := k) (A := A))
      (AlgHom.id k A) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

theorem map_inl' (t : A ⊗[k] A) : TensorProduct.map LinearMap.id
    (TensorProduct.map LinearMap.id (Algebra.linearMap k A) ∘ₗ (rid k A).symm.toLinearMap)
    t = Algebra.TensorProduct.map (AlgHom.id k A)
      (includeLeft (R := k) (S := k) (B := A)) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

theorem map_inr' (t : A ⊗[k] A) : TensorProduct.map LinearMap.id
    (TensorProduct.map (Algebra.linearMap k A) LinearMap.id ∘ₗ (lid k A).symm.toLinearMap)
    t = Algebra.TensorProduct.map (AlgHom.id k A)
      (includeRight (R := k) (A := A)) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

theorem series_ext_ring_iff {V : Type*} [AddCommMonoid V] [Module k V] (F G : ℕ → k →ₗ[k] V) :
    F = G ↔ ∀ n, F n 1 = G n 1 :=
  ⟨fun h _ => h ▸ rfl, fun h => funext fun n => LinearMap.ext_ring (h n)⟩

/-- The two equations of invertibility say that the power series with coefficients `R` is a unit. -/
theorem inverse_iff (R : ℕ → A ⊗[k] A) :
    (∃ R' : ℕ → A ⊗[k] A,
      (∀ n, ∑ p ∈ Finset.antidiagonal n, R p.1 * R' p.2 = if n = 0 then 1 else 0) ∧
      ∀ n, ∑ p ∈ Finset.antidiagonal n, R' p.1 * R p.2 = if n = 0 then 1 else 0) ↔
      IsUnit (PowerSeries.mk R) := by
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨R', h₁, h₂⟩
    refine ⟨PowerSeries.mk R', ?_, ?_⟩ <;> ext n
    · simpa [PowerSeries.coeff_mul, PowerSeries.coeff_one] using h₁ n
    · simpa [PowerSeries.coeff_mul, PowerSeries.coeff_one] using h₂ n
  · rintro ⟨b, h₁, h₂⟩
    refine ⟨fun n => PowerSeries.coeff n b, fun n => ?_, fun n => ?_⟩
    · simpa [PowerSeries.coeff_mul, PowerSeries.coeff_one] using
        congrArg (PowerSeries.coeff n) h₁
    · simpa [PowerSeries.coeff_mul, PowerSeries.coeff_one] using
        congrArg (PowerSeries.coeff n) h₂

variable {g : Type v} [LieRing g] [LieAlgebra k g]

/-- For undeformed structure maps the notion is, coefficient by coefficient: `1` in order zero,
an inverse, `R_n Δ(x) = Δᵒᵖ(x) R_n`, and the two hexagons as Cauchy products in the algebras
`(U ⊗ U) ⊗ U` and `U ⊗ (U ⊗ U)`. -/
theorem isQuasitriangular_const_iff (A : QUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (hu : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g))) (hc :
        A.comul = seriesConst Coalgebra.comul)
    (R : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g)) :
    A.IsQuasitriangular R ↔
      R 0 = 1 ∧ IsUnit (PowerSeries.mk R) ∧
      (∀ n (x : (UniversalEnvelopingAlgebra k g)), R n * Coalgebra.comul (R := k) x =
        TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
            (Coalgebra.comul (R := k) x) * R n) ∧
      (∀ n, (Coalgebra.comul (R := k) (A := (UniversalEnvelopingAlgebra k g))).rTensor
          (UniversalEnvelopingAlgebra k g) (R n) =
        ∑ p ∈ Finset.antidiagonal n,
          Algebra.TensorProduct.map (includeLeft (R := k) (S := k) (B :=
              (UniversalEnvelopingAlgebra k g))) (AlgHom.id k (UniversalEnvelopingAlgebra k g))
              (R p.1) *
            Algebra.TensorProduct.map (includeRight (R := k) (A := (UniversalEnvelopingAlgebra k
                g))) (AlgHom.id k (UniversalEnvelopingAlgebra k g)) (R p.2)) ∧
      ∀ n, (Coalgebra.comul (R := k) (A := (UniversalEnvelopingAlgebra k g))).lTensor
          (UniversalEnvelopingAlgebra k g) (R n) =
        ∑ p ∈ Finset.antidiagonal n,
          Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g)) (includeRight
              (R := k) (A := (UniversalEnvelopingAlgebra k g))) (R p.1) *
            Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g)) (includeLeft
                (R := k) (S := k) (B := (UniversalEnvelopingAlgebra k g)))
              (R p.2) := by
  have h3l : ∀ x y : ((UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g)) ⊗[k]
      (UniversalEnvelopingAlgebra k g), TensorProduct.map
      (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) (LinearMap.mul' k
          (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
            g) (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap)
                (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
      (tensorTensorTensorComm k ((UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra
          k g)) (UniversalEnvelopingAlgebra k g) ((UniversalEnvelopingAlgebra k g) ⊗[k]
              (UniversalEnvelopingAlgebra k g)) (UniversalEnvelopingAlgebra k g) (x ⊗ₜ y)) = x * y
                  :=
    fun x y => shuffle_tmul _ (fun a b => m₂_tmul a b) _ (fun _ _ => LinearMap.mul'_apply) x y
  have h3r : ∀ x y : (UniversalEnvelopingAlgebra k g) ⊗[k] ((UniversalEnvelopingAlgebra k g) ⊗[k]
      (UniversalEnvelopingAlgebra k g)), TensorProduct.map (LinearMap.mul' k
          (UniversalEnvelopingAlgebra k g))
      (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) (LinearMap.mul' k
          (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k
            g) (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).toLinearMap)
      (tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g) ((UniversalEnvelopingAlgebra k g)
          ⊗[k] (UniversalEnvelopingAlgebra k g)) (UniversalEnvelopingAlgebra k g)
              ((UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g)) (x ⊗ₜ y)) =
                  x * y :=
    fun x y => shuffle_tmul _ (fun _ _ => LinearMap.mul'_apply) _ (fun a b => m₂_tmul a b) x y
  have hone : ∀ n, (seriesConst (TensorProduct.map (Algebra.linearMap k
      (UniversalEnvelopingAlgebra k g))
      (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∘ₗ (lid k k).symm.toLinearMap) : ℕ →
          k →ₗ[k] (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g)) n 1 =
      if n = 0 then 1 else 0 := fun n => by
    rcases n with _ | n <;> simp [seriesConst, Algebra.TensorProduct.one_def]
  rw [← inverse_iff R]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨h.apply_zero, ?_, fun n x => ?_, fun n => ?_, fun n => ?_⟩
    · obtain ⟨R', h₁, h₂⟩ := h.exists_inverse
      simp only [hm, hu, FormalLinearMap.seriesPairMul, FormalLinearMap.seriesProd, const_const,
        comp_const_const, series_ext_ring_iff, pair_apply, hone] at h₁ h₂
      exact ⟨R', fun n => by simpa [m₂_tmul] using h₁ n, fun n => by simpa [m₂_tmul] using h₂ n⟩
    · have := h.mul_comul
      simp only [hm, hc, FormalLinearMap.seriesPairMul] at this
      replace this := congr($this n x)
      simpa [const_const, comp_const_const, const_comp, comp_const, const_tensor, tensor_const,
        m₂_tmul] using this
    · have := h.comul_fst
      simp only [hm, hu, hc, FormalLinearMap.seriesPairMul, FormalLinearMap.seriesProd, const_const,
        comp_const_const, series_ext_ring_iff, pair_apply] at this
      simpa [const_comp, h3l, map_inl, map_inr, LinearMap.rTensor_def] using this n
    · have := h.comul_snd
      simp only [hm, hu, hc, FormalLinearMap.seriesPairMul, FormalLinearMap.seriesProd, const_const,
        comp_const_const, series_ext_ring_iff, pair_apply] at this
      simpa [const_comp, h3r, map_inl', map_inr', LinearMap.lTensor_def] using this n
  · obtain ⟨h₀, ⟨R', h₁, h₂⟩, h₃, h₄, h₅⟩ := h
    refine ⟨⟨R', ?_⟩, ?_, ?_, ?_, h₀⟩
    · simp only [hm, hu, FormalLinearMap.seriesPairMul, FormalLinearMap.seriesProd, const_const,
        comp_const_const, series_ext_ring_iff, pair_apply, hone]
      exact ⟨fun n => by simpa [m₂_tmul] using h₁ n, fun n => by simpa [m₂_tmul] using h₂ n⟩
    · simp only [hm, hc, FormalLinearMap.seriesPairMul]
      funext n; refine LinearMap.ext fun x => ?_
      simpa [const_const, comp_const_const, const_comp, comp_const, const_tensor, tensor_const,
        m₂_tmul] using h₃ n x
    · simp only [hm, hu, hc, FormalLinearMap.seriesPairMul, FormalLinearMap.seriesProd, const_const,
        comp_const_const, series_ext_ring_iff, pair_apply]
      intro n; simpa [const_comp, h3l, map_inl, map_inr, LinearMap.rTensor_def] using h₄ n
    · simp only [hm, hu, hc, FormalLinearMap.seriesPairMul, FormalLinearMap.seriesProd, const_const,
        comp_const_const, series_ext_ring_iff, pair_apply]
      intro n; simpa [const_comp, h3r, map_inl', map_inr', LinearMap.lTensor_def] using h₅ n

section Quasitriangular

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **Example.** The undeformed QUE algebra of any Lie algebra is quasitriangular with `R = 1`. -/
theorem exists_isQuasitriangular_one (K : Type u) [CommRing K] (L : Type v) [LieRing L]
    [LieAlgebra K L] : ∃ A : QUEAlgebra K L, A.IsQuasitriangular (Pi.single 0 1) := by
  obtain ⟨A, hm, hu, hc, -⟩ := QuantizationSanity.exists_que_const K L
  refine ⟨A, (isQuasitriangular_const_iff A hm hu hc _).2
    ⟨Pi.single_eq_same _ _, PowerSeries.isUnit_iff_constantCoeff.2 (by simp),
      fun n x => ?_, fun n => ?_, fun n => ?_⟩⟩ <;>
  rcases n with _ | n
  all_goals first
    | (simp [Finset.Nat.antidiagonal_succ, Pi.single_apply]; done)
    | simp [Algebra.TensorProduct.one_def, Pi.single_apply]

/-- **Non-example.** Over a nontrivial ground ring the series `0` makes no QUE algebra
quasitriangular. -/
theorem not_isQuasitriangular_zero {K : Type u} [CommRing K] [Nontrivial K] {L : Type v}
    [LieRing L] [LieAlgebra K L] (A : QUEAlgebra K L) :
    ¬ A.IsQuasitriangular 0 := fun h => by
  have h1 := congrArg (TensorProduct.map (Coalgebra.counit (R := K))
    (Coalgebra.counit (R := K))) h.apply_zero
  simpa [Algebra.TensorProduct.one_def] using congrArg (TensorProduct.lid K K) h1

/-- **Non-example.** On an undeformed QUE algebra the series `1 + h` is `1` modulo `h`, but it
is no universal R-matrix, as the hexagon would make `1 + h` its own square. -/
theorem exists_not_isQuasitriangular_one_add (K : Type u) [CommRing K] [Nontrivial K] (L : Type v)
    [LieRing L] [LieAlgebra K L] :
    ∃ A : QUEAlgebra K L, ¬ A.IsQuasitriangular (fun n => if n ≤ 1 then 1 else 0) := by
  obtain ⟨A, hm, hu, hc, -⟩ := QuantizationSanity.exists_que_const K L
  refine ⟨A, fun h => ?_⟩
  have h' := ((isQuasitriangular_const_iff A hm hu hc _).1 h).2
  have h1 := congrArg (TensorProduct.map (TensorProduct.map (Coalgebra.counit (R := K))
    (Coalgebra.counit (R := K))) (Coalgebra.counit (R := K))) (h'.2.2.1 1)
  simp [Algebra.TensorProduct.one_def, Finset.Nat.antidiagonal_succ] at h1
  simpa using congrArg (fun t => TensorProduct.lid K K ((TensorProduct.lid K K).toLinearMap.rTensor
    K t)) h1

/-- On `U(g)⟦h⟧` with the undeformed maps a quasitriangular structure in the `h`-adic sense
gives one in coefficients, the coefficients being read in the tensor square of `U(g)`. -/
theorem exists_isQuasitriangular_of_hadic {K : Type u} [Field K] {L : Type u} [LieRing L]
    [LieAlgebra K L] (A : QUEAlgebra K L)
    (hm : A.mul = seriesConst (LinearMap.mul' K (UniversalEnvelopingAlgebra K L)))
    (hu : A.unit = seriesConst (Algebra.linearMap K (UniversalEnvelopingAlgebra K L)))
    (hc : A.comul = seriesConst Coalgebra.comul)
    {S : Hadic.FormalSeries (UniversalEnvelopingAlgebra K L) →ₗ[PowerSeries K]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra K L)}
    {R : Hadic.completedTensor K (Hadic.FormalSeries (UniversalEnvelopingAlgebra K L))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra K L))}
    (hR : Hadic.IsQuasitriangularQUEAlgebra K (Hadic.EnvelopingSeries.comul K L)
      (Hadic.EnvelopingSeries.counit K L) S R) :
    ∃ r, A.IsQuasitriangular r ∧ ∀ n,
      Hadic.FormalSeries.pairToPower K (UniversalEnvelopingAlgebra K L) (r n) =
        PowerSeries.coeff n (Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K L) R)) := by
  choose r hr using fun n => (Hadic.EnvelopingSeries.pairToPower_bijective K L).2
    (PowerSeries.coeff n (Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K L) R)))
  refine ⟨r, (isQuasitriangular_const_iff A hm hu hc r).2
    ⟨?_, Hadic.EnvelopingSeries.isUniversalRMatrix_coefficients hR.isUniversalRMatrix hr⟩, hr⟩
  · obtain ⟨c, rfl⟩ := hR.exists_eq_one_add_X_smul
    refine (Hadic.EnvelopingSeries.pairToPower_bijective K L).1 ?_
    rw [hr, map_add, map_one, map_smul, map_add, map_one,
      Hadic.FormalSeries.toPowerSeries_smul, map_one]
    simp

/-- If `r² = 0` then `(1 + r a) (1 + r b) = 1 + r (a + b)`. -/
theorem one_add_smul_mul_one_add_smul {K : Type u} [CommRing K] {r : K} (hr : r * r = 0)
    {B : Type v} [Ring B] [Algebra K B] (a b : B) :
    (1 + r • a) * (1 + r • b) = 1 + r • (a + b) := by
  have h0 : r • a * r • b = 0 := by rw [smul_mul_smul_comm, hr, zero_smul]
  rw [mul_add, mul_one, add_mul, one_mul, h0, add_zero, smul_add, add_assoc]

/-- **Non-example.** Over the dual numbers, `1 + ε x ⊗ x` in order zero satisfies the laws of a
universal R-matrix of the undeformed `U(g)`, `g` abelian of rank one, but is not `1` modulo `h`,
so that it makes no QUE algebra quasitriangular. -/
theorem exists_not_isQuasitriangular_one_add_eps :
    ∃ A : QUEAlgebra (DualNumber ℚ) (DualNumber ℚ),
      A.mul = seriesConst (LinearMap.mul' (DualNumber ℚ) _) ∧
      A.unit = seriesConst (Algebra.linearMap (DualNumber ℚ) _) ∧
      A.comul = seriesConst Coalgebra.comul ∧
      ¬ A.IsQuasitriangular (Pi.single 0 (1 + (DualNumber.eps : DualNumber ℚ) •
        (UniversalEnvelopingAlgebra.ι (DualNumber ℚ) (1 : DualNumber ℚ) ⊗ₜ[DualNumber ℚ]
          UniversalEnvelopingAlgebra.ι (DualNumber ℚ) (1 : DualNumber ℚ)))) := by
  obtain ⟨A, hm, hu, hc, -⟩ := QuantizationSanity.exists_que_const (DualNumber ℚ) (DualNumber ℚ)
  refine ⟨A, hm, hu, hc, fun h => ?_⟩
  let φ : UniversalEnvelopingAlgebra (DualNumber ℚ) (DualNumber ℚ) →ₐ[DualNumber ℚ]
    DualNumber ℚ := UniversalEnvelopingAlgebra.lift (DualNumber ℚ) LieHom.id
  have h1 := congrArg (fun t => LinearMap.mul' (DualNumber ℚ) (DualNumber ℚ)
    (TensorProduct.map φ.toLinearMap φ.toLinearMap t)) h.apply_zero
  simp [φ, Algebra.TensorProduct.one_def, -UniversalEnvelopingAlgebra.ι_apply] at h1
  exact one_ne_zero (α := ℚ) (by simpa using congrArg TrivSqZeroExt.snd h1)

/-- **Non-examples, one for each hexagon.** Over the dual numbers, with `x` the generator of `g`,
the series `1 + ε h x² ⊗ x` satisfies the second hexagon but not the first and `1 + ε h x ⊗ x²`
the first but not the second, as `x²` is not primitive. -/
theorem exists_not_isQuasitriangular_sq :
    ∃ A : QUEAlgebra (DualNumber ℚ) (DualNumber ℚ),
      A.mul = seriesConst (LinearMap.mul' (DualNumber ℚ) _) ∧
      A.unit = seriesConst (Algebra.linearMap (DualNumber ℚ) _) ∧
      A.comul = seriesConst Coalgebra.comul ∧
      let x := UniversalEnvelopingAlgebra.ι (DualNumber ℚ) (1 : DualNumber ℚ)
      ¬ A.IsQuasitriangular (Pi.single 0 1 + Pi.single 1 ((DualNumber.eps : DualNumber ℚ) •
          ((x * x) ⊗ₜ[DualNumber ℚ] x))) ∧
      ¬ A.IsQuasitriangular (Pi.single 0 1 + Pi.single 1 ((DualNumber.eps : DualNumber ℚ) •
          (x ⊗ₜ[DualNumber ℚ] (x * x)))) := by
  obtain ⟨A, hm, hu, hc, -⟩ := QuantizationSanity.exists_que_const (DualNumber ℚ) (DualNumber ℚ)
  let φ : UniversalEnvelopingAlgebra (DualNumber ℚ) (DualNumber ℚ) →ₐ[DualNumber ℚ]
    DualNumber ℚ := UniversalEnvelopingAlgebra.lift (DualNumber ℚ) LieHom.id
  have hd := QuasiHopfQUEAlgebra.comul_ι_eq (DualNumber ℚ) (DualNumber ℚ) (1 : DualNumber ℚ)
  refine ⟨A, hm, hu, hc, fun h => ?_, fun h => ?_⟩ <;>
    replace h := ((isQuasitriangular_const_iff A hm hu hc _).1 h).2.2.2
  · have h1 := congrArg (TensorProduct.map (TensorProduct.map φ.toLinearMap φ.toLinearMap)
      φ.toLinearMap) (h.1 1)
    simp [Finset.Nat.antidiagonal_succ, Algebra.TensorProduct.one_def, φ, hd, mul_add, add_mul,
      TensorProduct.add_tmul, mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      -UniversalEnvelopingAlgebra.ι_apply] at h1
    have h2 := congrArg (fun t => TrivSqZeroExt.snd (LinearMap.mul' (DualNumber ℚ) (DualNumber ℚ)
      ((LinearMap.mul' (DualNumber ℚ) (DualNumber ℚ)).rTensor (DualNumber ℚ) t))) h1
    simp at h2
  · have h1 := congrArg (TensorProduct.map φ.toLinearMap
      (TensorProduct.map φ.toLinearMap φ.toLinearMap)) (h.2 1)
    simp [Finset.Nat.antidiagonal_succ, Algebra.TensorProduct.one_def, φ, hd, mul_add, add_mul,
      TensorProduct.tmul_add, mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      -UniversalEnvelopingAlgebra.ι_apply] at h1
    have h2 := congrArg (fun t => TrivSqZeroExt.snd (LinearMap.mul' (DualNumber ℚ) (DualNumber ℚ)
      ((LinearMap.mul' (DualNumber ℚ) (DualNumber ℚ)).lTensor (DualNumber ℚ) t))) h1
    simp at h2

section Inverse

open QuantizationSanity.Realisation

/-- The tensor product of two constant sequences. -/
theorem seqTensor_single {V W : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W]
    [Module k W] (v : V) (w : W) :
    seqTensor k (Pi.single 0 v) (Pi.single 0 w) = (Pi.single 0 (v ⊗ₜ[k] w) : ℕ → V ⊗[k] W) := by
  rw [seqTensor_single_left]
  funext n; rcases n with _ | n <;> simp

/-- The product of the completed tensor square, on sequences of elements. -/
def seqMul₂ (A : QUEAlgebra k g) (x y : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
        (UniversalEnvelopingAlgebra k g) :=
  seqApply (FormalLinearMap.seriesPairMul A.mul A.mul) (seqTensor k x y)

/-- The product of two series is the product of their coefficient sequences. -/
theorem seriesProd_el (A : QUEAlgebra k g) (x y : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    FormalLinearMap.seriesProd (FormalLinearMap.seriesPairMul A.mul A.mul) (el x) (el y) n 1 =
      seqMul₂ A x y n := by
  have hel : ∀ z : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g),
      seqApply (el z) (Pi.single 0 (1 : k)) = z := fun z => by
    rw [seqApply_single]; simp
  have h1 : (fun m => (lid k k).symm ((Pi.single 0 1 : ℕ → k) m)) =
      seqTensor k (Pi.single 0 (1 : k)) (Pi.single 0 (1 : k)) := by
    rw [seqTensor_single_left]; funext m; rcases m with _ | m <;> simp
  have h := congrFun (seqApply_single (FormalLinearMap.seriesProd
    (FormalLinearMap.seriesPairMul A.mul A.mul) (el x) (el y)) (1 : k)) n
  rw [← h, FormalLinearMap.seriesProd, seqApply_seriesComp, seqApply_seriesComp,
    seqApply_seriesConst]
  simp only [LinearEquiv.coe_coe]
  rw [h1, seqApply_seriesTensor, hel, hel]
  rfl

/-- The product of the completed tensor square on pure tensors. -/
theorem seqApply_pairMul (A : QUEAlgebra k g) (a b c d : ℕ → (UniversalEnvelopingAlgebra k g)) :
    seqMul₂ A (seqTensor k a b) (seqTensor k c d) =
      seqTensor k (seqApply A.mul (seqTensor k a c)) (seqApply A.mul (seqTensor k b d)) := by
  rw [seqMul₂, FormalLinearMap.seriesPairMul, seqApply_seriesComp, seqApply_seriesConst,
    ← seqApply_seriesTensor]
  congr 1
  funext n
  simp only [seqTensor, map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    LinearEquiv.coe_coe]
  simp only [TensorProduct.tensorTensorTensorComm_tmul]
  exact sum_interchange n fun i j l m => (a i ⊗ₜ[k] c l) ⊗ₜ[k] (b j ⊗ₜ[k] d m)

/-- The product of the completed tensor square is associative. -/
theorem seqMul₂_assoc (A : QUEAlgebra k g) (x y z : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    seqMul₂ A (seqMul₂ A x y) z = seqMul₂ A x (seqMul₂ A y z) := by
  let M := FormalLinearMap.seriesPairMul A.mul A.mul
  have hA : ∀ a b c : ℕ → (UniversalEnvelopingAlgebra k g), seqApply A.mul (seqTensor k (seqApply
      A.mul (seqTensor k a b)) c) =
      seqApply A.mul (seqTensor k a (seqApply A.mul (seqTensor k b c))) := fun a b c => by
    have h := congrArg (fun F => seqApply F (seqTensor k (seqTensor k a b) c)) A.mul_assoc
    simp only [seqApply_seriesComp, seqApply_seriesConst, LinearEquiv.coe_coe] at h
    rw [seqApply_seriesTensor, show (fun n => TensorProduct.assoc k _ _ _
        (seqTensor k (seqTensor k a b) c n)) = seqTensor k a (seqTensor k b c) from
        funext (assoc_seqTensor a b c), seqApply_seriesTensor, seqApply_seriesConst,
      seqApply_seriesConst] at h
    exact h
  have key : seriesComp M (seriesTensor M (seriesConst LinearMap.id)) = seriesComp M (seriesComp
      (seriesTensor (seriesConst LinearMap.id) M) (seriesConst (TensorProduct.assoc k
          ((UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g))
        ((UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g))
            ((UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k
                g))).toLinearMap)) := by
    funext n
    refine TensorProduct.ext_threefold fun u v w => ?_
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hp, hq]
      | tmul c d =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
        | tmul e f =>
          refine (congrFun (seqApply_single _ _) n).symm.trans
            ((Eq.trans ?_ (congrFun (seqApply_single _ _) n)))
          rw [← seqTensor_single, ← seqTensor_single]
          simp only [seqApply_seriesComp, seqApply_seriesConst, LinearEquiv.coe_coe]
          rw [funext (assoc_seqTensor _ _ _), seqApply_seriesTensor, seqApply_seriesTensor,
            seqApply_seriesConst, seqApply_seriesConst]
          simp only [LinearMap.id_coe, id_eq]
          simp only [← seqTensor_single]
          change seqMul₂ A (seqMul₂ A _ _) _ n = seqMul₂ A _ (seqMul₂ A _ _) n
          simp only [seqApply_pairMul, hA]
  have h := congrArg (fun F => seqApply F (seqTensor k (seqTensor k x y) z)) key
  simp only [seqApply_seriesComp, seqApply_seriesConst, LinearEquiv.coe_coe] at h
  rw [seqApply_seriesTensor, funext (assoc_seqTensor x y z), seqApply_seriesTensor,
    seqApply_seriesConst, seqApply_seriesConst] at h
  exact h

/-- Multiplication by `R` on the left, as a sequence of maps. -/
def mulL (A : QUEAlgebra k g) (R : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
        (UniversalEnvelopingAlgebra k g) →ₗ[k] (UniversalEnvelopingAlgebra k g) ⊗[k]
            (UniversalEnvelopingAlgebra k g) :=
  fun n => ∑ p ∈ Finset.antidiagonal n,
    FormalLinearMap.seriesPairMul A.mul A.mul p.1 ∘ₗ TensorProduct.mk k _ _ (R p.2)

/-- Multiplication by `R` on the right, as a sequence of maps. -/
def mulR (A : QUEAlgebra k g) (R : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
        (UniversalEnvelopingAlgebra k g) →ₗ[k] (UniversalEnvelopingAlgebra k g) ⊗[k]
            (UniversalEnvelopingAlgebra k g) :=
  fun n => ∑ p ∈ Finset.antidiagonal n,
    FormalLinearMap.seriesPairMul A.mul A.mul p.1 ∘ₗ (TensorProduct.mk k _ _).flip (R p.2)

/-- `mulL A R` is multiplication by `R` on the left. -/
theorem seqApply_mulL (A : QUEAlgebra k g) (R y : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    seqApply (mulL A R) y = seqMul₂ A R y := by
  funext n
  simp only [seqMul₂, seqApply, seqTensor, map_sum, mulL, LinearMap.sum_apply,
    LinearMap.comp_apply, TensorProduct.mk_apply]
  exact sum_assoc n fun i a b => FormalLinearMap.seriesPairMul A.mul A.mul i (R a ⊗ₜ[k] y b)

/-- `mulR A R` is multiplication by `R` on the right. -/
theorem seqApply_mulR (A : QUEAlgebra k g) (R y : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    seqApply (mulR A R) y = seqMul₂ A y R := by
  funext n
  simp only [seqMul₂, seqApply, seqTensor, map_sum, mulR, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [sum_assoc n fun i a b => FormalLinearMap.seriesPairMul A.mul A.mul i (y b ⊗ₜ[k] R a)]
  exact Finset.sum_congr rfl fun p _ => Finset.Nat.sum_antidiagonal_swap
    (f := fun q => FormalLinearMap.seriesPairMul A.mul A.mul p.1 (y q.1 ⊗ₜ[k] R q.2))

/-- The unit of the completed tensor square. -/
theorem seqMul₂_one (A : QUEAlgebra k g) (x : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    seqMul₂ A (seqTensor k (seqApply A.unit (Pi.single 0 (1:k))) (seqApply A.unit (Pi.single 0 1)))
        x = x ∧
    seqMul₂ A x
        (seqTensor k (seqApply A.unit (Pi.single 0 (1:k))) (seqApply A.unit (Pi.single 0 1))) = x
            := by
  let η := seqApply A.unit (Pi.single 0 (1 : k))
  have hl : ∀ a, seqApply A.mul (seqTensor k η a) = a := fun a => by
    have h := congrArg (fun F => seqApply F (seqTensor k (Pi.single 0 (1 : k)) a)) A.unit_mul
    simp only [seqApply_seriesComp, seqApply_seriesTensor] at h
    simp only [seqApply_seriesConst, seqTensor_single_left, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, one_smul, LinearMap.id_coe, id_eq] at h
    exact h
  have hr : ∀ a, seqApply A.mul (seqTensor k a η) = a := fun a => by
    have h := congrArg (fun F => seqApply F (seqTensor k a (Pi.single 0 (1 : k)))) A.mul_unit
    simp only [seqApply_seriesComp, seqApply_seriesTensor] at h
    simp only [seqApply_seriesConst, seqTensor_single_right, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, one_smul, LinearMap.id_coe, id_eq] at h
    exact h
  have hL : mulL A (seqTensor k η η) = seriesConst LinearMap.id := funext fun n =>
    TensorProduct.ext' fun a b => by
      rw [← congrFun (seqApply_single (mulL A (seqTensor k η η)) _) n, seqApply_mulL,
        ← seqTensor_single, seqApply_pairMul, hl, hl, seqTensor_single,
        ← congrFun (seqApply_single (seriesConst LinearMap.id) _) n, seqApply_seriesConst]
      simp
  have hR : mulR A (seqTensor k η η) = seriesConst LinearMap.id := funext fun n =>
    TensorProduct.ext' fun a b => by
      rw [← congrFun (seqApply_single (mulR A (seqTensor k η η)) _) n, seqApply_mulR,
        ← seqTensor_single, seqApply_pairMul, hr, hr, seqTensor_single,
        ← congrFun (seqApply_single (seriesConst LinearMap.id) _) n, seqApply_seriesConst]
      simp
  rw [← seqApply_mulL, ← seqApply_mulR, hL, hR, seqApply_seriesConst]
  simp

/-- A series with `1` in order zero divides every series on either side. -/
theorem exists_seqMul₂_eq (A : QUEAlgebra k g) (R e : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) (h0 : R 0 = 1) :
    (∃ y, seqMul₂ A R y = e) ∧ ∃ y, seqMul₂ A y R = e := by
  have hM : ∀ v, FormalLinearMap.seriesPairMul A.mul A.mul 0 ((1 : (UniversalEnvelopingAlgebra k
      g) ⊗[k] (UniversalEnvelopingAlgebra k g)) ⊗ₜ[k] v) = v ∧
      FormalLinearMap.seriesPairMul A.mul A.mul 0 (v ⊗ₜ[k] (1 : (UniversalEnvelopingAlgebra k g)
          ⊗[k] (UniversalEnvelopingAlgebra k g))) = v := fun v => by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hp.1,
        hp.2, hq.1, hq.2, and_self]
    | tmul a b => simp [FormalLinearMap.seriesPairMul, seriesComp, seriesTensor, seriesConst,
        A.mul_zero, Algebra.TensorProduct.one_def]
  have causal : ∀ (F : ℕ → ((UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k
      g)) →ₗ[k] (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g)), F 0 =
          LinearMap.id →
      ∃ y, seqApply F y = e := fun F hF => by
    obtain ⟨y, hy⟩ := FormalLinearMap.exists_fixedPoint_of_causal
      (fun y n => e n - (seqApply F y n - y n)) fun f f' n hf => by
        have : ∀ f : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g),
            seqApply F f n - f n =
            ∑ p ∈ (Finset.antidiagonal n).erase (0, n), F p.1 (f p.2) := fun f => by
          rw [seqApply, ← Finset.add_sum_erase _ _ (show (0, n) ∈ Finset.antidiagonal n by simp)]
          simp [hF]
        simp only [this]
        refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
        rw [hf p.2]
        simp only [Finset.mem_erase, Finset.mem_antidiagonal, ne_eq, Prod.ext_iff] at hp
        omega
    refine ⟨y, funext fun n => ?_⟩
    have := congrFun hy n
    linear_combination (norm := abel) -this
  obtain ⟨y, hy⟩ := causal (mulL A R) (LinearMap.ext fun v => by simp [mulL, h0, (hM v).1])
  obtain ⟨y', hy'⟩ := causal (mulR A R) (LinearMap.ext fun v => by simp [mulR, h0, (hM v).2])
  exact ⟨⟨y, (seqApply_mulL A R y).symm.trans hy⟩, y', (seqApply_mulR A R y').symm.trans hy'⟩

/-- **`R ≡ 1` modulo `h` makes `R` invertible.** In a QUE algebra a series with `1` in order zero
has an inverse for the product of the completed tensor square. -/
theorem exists_inverse_of_apply_zero (A : QUEAlgebra k g) (R : ℕ → (UniversalEnvelopingAlgebra k
    g) ⊗[k] (UniversalEnvelopingAlgebra k g)) (h0 : R 0 = 1) :
    ∃ R' : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g),
      let one₂ := seriesComp (seriesTensor A.unit A.unit) (seriesConst (lid k k).symm.toLinearMap)
      FormalLinearMap.seriesProd (FormalLinearMap.seriesPairMul A.mul A.mul) (el R) (el R') =
          one₂ ∧
        FormalLinearMap.seriesProd (FormalLinearMap.seriesPairMul A.mul A.mul) (el R') (el R) =
          one₂ := by
  let e := seqTensor k (seqApply A.unit (Pi.single 0 (1:k))) (seqApply A.unit (Pi.single 0 1))
  obtain ⟨⟨y, hy⟩, y', hy'⟩ := exists_seqMul₂_eq A R e h0
  have hyy : y' = y := by
    rw [← (seqMul₂_one A y').2]
    change seqMul₂ A y' e = y
    rw [← hy, ← seqMul₂_assoc, hy']
    exact (seqMul₂_one A y).1
  subst hyy
  have he : ∀ n, seriesComp (seriesTensor A.unit A.unit) (seriesConst (lid k k).symm.toLinearMap) n
      1 = e n := fun n => by
    rw [← congrFun (seqApply_single _ _) n, seqApply_seriesComp, seqApply_seriesConst]
    refine congrFun ((congrArg _ ?_).trans (seqApply_seriesTensor _ _ _ _)) n
    rw [seqTensor_single]
    funext m; rcases m with _ | m <;> simp
  refine ⟨y', ?_, ?_⟩ <;> funext n <;> refine LinearMap.ext_ring ?_ <;> rw [seriesProd_el, he]
  · rw [hy]
  · rw [hy']

end Inverse

/-- The coefficient form of `R Δ(x) = Δᵒᵖ(x) R` for an undeformed product. -/
theorem sum_mul_comul {A : QUEAlgebra k g} {R : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)} (h : A.IsQuasitriangular R)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))) (n : ℕ) (x :
        (UniversalEnvelopingAlgebra k g)) :
    ∑ p ∈ Finset.antidiagonal n, R p.1 * A.comul p.2 x =
      ∑ p ∈ Finset.antidiagonal n, TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (A.comul p.1 x) * R p.2 := by
  have := h.mul_comul
  simp only [hm, FormalLinearMap.seriesPairMul] at this
  replace this := congr($this n x)
  simpa [const_const, comp_const_const, const_comp, comp_const, seriesTensor, map_sum, m₂_tmul]
    using this

/-- **The cobracket from the R-matrix.** In a quasitriangular QUE algebra with undeformed product
the cobracket of `x` is the commutator of `Δ₀(x) = x ⊗ 1 + 1 ⊗ x` with the term of index `1` of
`R`. -/
theorem cobracket_eq_commutator {A : QUEAlgebra k g} {R : ℕ → (UniversalEnvelopingAlgebra k g)
    ⊗[k] (UniversalEnvelopingAlgebra k g)}
    (h : A.IsQuasitriangular R) (hm : A.mul = seriesConst (LinearMap.mul' k
        (UniversalEnvelopingAlgebra k g))) (x : g) :
    A.cobracket x = (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1 +
        1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x) * R 1 -
      R 1 * (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1 +
        1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x) := by
  have h1 := sum_mul_comul h hm 1 (UniversalEnvelopingAlgebra.ι k x)
  have hd : A.comul 0 (UniversalEnvelopingAlgebra.ι k x) =
      UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x := by
    rw [A.comul_zero]
    exact QuasiHopfQUEAlgebra.comul_ι_eq k g x
  simp [Finset.Nat.antidiagonal_succ, h.apply_zero, hd, add_comm (_ ⊗ₜ[k] (1 :
      (UniversalEnvelopingAlgebra k g))),
    -UniversalEnvelopingAlgebra.ι_apply] at h1
  simp only [QUEAlgebra.cobracket, LinearMap.comp_apply, LinearMap.sub_apply,
    LieHom.coe_toLinearMap, LinearEquiv.coe_coe]
  linear_combination (norm := abel_nf) h1

/-- **The normalisation.** With undeformed product, a quasitriangular QUE algebra with
`R = 1 + h r` modulo `h²` quantizes `x ↦ x · r` itself: no factor `2` separates the two. -/
theorem isQuantization_lie_of_apply_one {A : QUEAlgebra k g}
    {R : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g)}
    (h : A.IsQuasitriangular R)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    {r : g ⊗[k] g} (hR : R 1 = TensorProduct.map
      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap r)
    {δ : g →ₗ[k] g ⊗[k] g} (hδ : ∀ x, δ x = ⁅x, r⁆) : A.IsQuantization δ := by
  refine LinearMap.ext fun x => ?_
  rw [cobracket_eq_commutator h hm x, hR, LinearMap.comp_apply, hδ]
  clear hR hδ h hm
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.map_tmul,
      LieHom.coe_toLinearMap, LieHom.map_lie, LieRing.of_associative_ring_bracket, add_mul,
      mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub]
    abel
  | add s t hs ht =>
    simp only [map_add, lie_add, mul_add, add_mul] at hs ht ⊢
    rw [← hs, ← ht]
    abel

/-- **Non-example.** `1` makes no QUE algebra with undeformed product and nonzero cobracket
quasitriangular, although it is `1` modulo `h`. -/
theorem not_isQuasitriangular_one_of_cobracket_ne_zero (A : QUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (hδ : A.cobracket ≠ 0) : ¬ A.IsQuasitriangular (Pi.single 0 1) := fun h =>
  hδ <| LinearMap.ext fun x => by simp [cobracket_eq_commutator h hm x]

/-- The matrix `!![1, 0; 0, 0]`. -/
abbrev e₀ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]

/-- The matrix `!![0, 1; 0, 0]`; its commutator with `e₀` is `⁅e₀, e₁⁆ = e₁`. -/
abbrev e₁ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

theorem lie_e₀_e₁ : ⁅e₀, e₁⁆ = e₁ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def]

/-- The Jordanian element of two elements with `⁅a, b⁆ = b` solves the classical Yang–Baxter
equation. -/
theorem isClassicalYangBaxter_of_lie_eq {L : Type v} [LieRing L] [LieAlgebra ℚ L] {a b : L}
    (hab : ⁅a, b⁆ = b) : LieAlgebra.IsClassicalYangBaxter ℚ (a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a) := by
  have hba : ⁅b, a⁆ = -b := by rw [← lie_skew, hab]
  simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter,
    LieModule.toModuleHom_apply, hab, hba, TensorProduct.tmul_sub, TensorProduct.sub_tmul,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

/-- The Lie algebra `𝔤𝔩₂(ℚ)` and the enveloping algebra of it. -/
abbrev U₁ : Type := UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- **Example, with `Δ ≠ Δᵒᵖ` and `U(g)` noncommutative.** The Jordanian element
`r = e₀ ⊗ e₁ - e₁ ⊗ e₀` of `𝔤𝔩₂(ℚ)`, `⁅e₀, e₁⁆ = e₁`, gives a quasitriangular quantization of
the cobracket `⁅·, r⁆`, with `R = 1 + h r` modulo `h²` and the product undeformed. -/
theorem exists_isQuasitriangular_jordanian :
    ∃ (A : QUEAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (R : ℕ → UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⊗[ℚ]
        UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
      A.mul = seriesConst (LinearMap.mul' ℚ _) ∧
      A.unit = seriesConst (Algebra.linearMap ℚ _) ∧
      A.IsQuantization (LieAlgebra.coboundaryCobracket ℚ
        ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ]
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) -
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ]
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ))) ∧
      A.IsQuasitriangular R ∧
      R 1 = UniversalEnvelopingAlgebra.ι ℚ (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ]
            UniversalEnvelopingAlgebra.ι ℚ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) -
          UniversalEnvelopingAlgebra.ι ℚ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ]
            UniversalEnvelopingAlgebra.ι ℚ (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  set r := e₀ ⊗ₜ[ℚ] e₁ - e₁ ⊗ₜ[ℚ] e₀ with hrdef
  have hinv : ∀ a : Matrix (Fin 2) (Fin 2) ℚ, ⁅a, r + TensorProduct.comm ℚ _ _ r⁆ = 0 :=
    fun a => by simp [hrdef]
  have hr : LieAlgebra.IsClassicalYangBaxter ℚ r := isClassicalYangBaxter_of_lie_eq lie_e₀_e₁
  obtain ⟨B, hB⟩ := LieAlgebra.exists_lieBialgebra_coboundaryCobracket r hr hinv
  have ht : LieAlgebra.IsSymmInvariantTensor ℚ (r + TensorProduct.comm ℚ _ _ r) :=
    ⟨by rw [map_add, ← LinearEquiv.trans_apply, TensorProduct.comm_trans_comm,
      LinearEquiv.refl_apply, add_comm], hinv⟩
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra ℚ
  obtain ⟨G, htw, hG, hl, hr', hR⟩ :=
    LieBialgebra.exists_twist hB hr hinv (⟨Φ, hΦ⟩ : LieBialgebra.UnitAssociator ℚ)
  obtain ⟨A, R, hm, hu, hq, hqt, hR1⟩ := UniversalEnvelopingAlgebra.exists_queAlgebra_of_twist G ht
    (hΦ.isAlgAssociator_eval ht) htw hG hl hr' hR (LieAlgebra.coboundaryCobracket ℚ r)
    (fun a => rfl)
  refine ⟨A, R, hm, hu, hq, hqt, ?_⟩
  rw [hR1, hrdef, map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

/-- **Non-example.** The Jordanian QUE algebra has nonzero cobracket, so `R = 1` does not make it
quasitriangular, although `1` is invertible and satisfies both hexagons on it. -/
theorem exists_not_isQuasitriangular_one :
    ∃ A : QUEAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      A.mul = seriesConst (LinearMap.mul' ℚ _) ∧
      A.unit = seriesConst (Algebra.linearMap ℚ _) ∧
      ¬ A.IsQuasitriangular (Pi.single 0 1) := by
  obtain ⟨A, R, hm, hu, hq, -, -⟩ := exists_isQuasitriangular_jordanian
  refine ⟨A, hm, hu, not_isQuasitriangular_one_of_cobracket_ne_zero A hm fun h0 => ?_⟩
  have h := LinearMap.congr_fun (hq.symm.trans h0) e₀
  let ρ : U₁ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ := UniversalEnvelopingAlgebra.lift ℚ LieHom.id
  have hρ : ∀ a, ρ (UniversalEnvelopingAlgebra.ι ℚ a) = a := fun a =>
    UniversalEnvelopingAlgebra.lift_ι_apply ℚ LieHom.id a
  clear_value ρ
  let entry : Fin 2 → U₁ →ₗ[ℚ] ℚ := fun j =>
    { toFun := fun u => ρ u 0 j
      map_add' := fun u v => by simp
      map_smul' := fun c u => by simp }
  have h' := congrArg (fun t => LinearMap.mul' ℚ ℚ (TensorProduct.map (entry 0) (entry 1) t)) h
  simp [entry, LieAlgebra.coboundaryCobracket_apply, lie_e₀_e₁, hρ,
    -UniversalEnvelopingAlgebra.ι_apply] at h'

open QuantizationSanity QuantizationSanity.PrepWitness in
/-- The algebra `U(ℚ²)`. -/
abbrev U₂ : Type := UniversalEnvelopingAlgebra ℚ G

open QuantizationSanity QuantizationSanity.PrepWitness QuantizationSanity.QHAssoc in
/-- The element `x ⊗ y` of `U(ℚ²) ⊗ U(ℚ²)`. -/
abbrev xy : U₂ ⊗[ℚ] U₂ :=
  UniversalEnvelopingAlgebra.ι ℚ xG ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ yG

open QuantizationSanity QuantizationSanity.PrepWitness QuantizationSanity.QHAssoc in
/-- **Example.** On the undeformed `U(ℚ²)⟦h⟧`, which is `ℚ[x, y]⟦h⟧`, the series `exp(h x ⊗ y)`
is a quasitriangular structure with `x ⊗ y` in order one. -/
theorem isQuasitriangular_exp :
    undeformed.IsQuasitriangular (fun n => PowerSeries.coeff n
        (E xy)) ∧
      PowerSeries.coeff 1 (E (UniversalEnvelopingAlgebra.ι ℚ xG ⊗ₜ[ℚ]
        UniversalEnvelopingAlgebra.ι ℚ yG)) =
        UniversalEnvelopingAlgebra.ι ℚ xG ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ yG := by
  obtain ⟨hm, hu, hc, -⟩ := undeformed_spec
  refine ⟨(isQuasitriangular_const_iff _ hm hu hc _).2
    ⟨by simp [E, Algebra.TensorProduct.one_def], ?_⟩, by simp [E, ← Algebra.TensorProduct.one_def]⟩
  have hmk : PowerSeries.mk (fun n => PowerSeries.coeff n (E xy)) = E xy := by ext; simp
  refine ⟨?_, fun n x => ?_, fun n => ?_, fun n => ?_⟩
  · rw [hmk]
    exact ⟨⟨E xy, E (-xy), by rw [E_add, add_neg_cancel, E_zero],
      by rw [E_add, neg_add_cancel, E_zero]⟩, rfl⟩
  · rw [mul_comm]
    congr 1
    simp
  · let D : U₂ ⊗[ℚ] U₂ →ₐ[ℚ] (U₂ ⊗[ℚ] U₂) ⊗[ℚ] U₂ :=
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U₂) (AlgHom.id ℚ U₂)
    have hD : ∀ z, (Coalgebra.comul (R := ℚ) (A := U₂)).rTensor U₂ z = D z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [D]
    have hDc : D xy = Algebra.TensorProduct.map (includeLeft (R := ℚ) (S := ℚ) (B := U₂))
        (AlgHom.id ℚ U₂) xy + Algebra.TensorProduct.map (includeRight (R := ℚ) (A := U₂))
        (AlgHom.id ℚ U₂) xy := by
      simp [D, comul_ι, TensorProduct.add_tmul, -UniversalEnvelopingAlgebra.ι_apply]
    rw [hD, coeff_E_map, hDc, ← E_add, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p _ =>
      (congrArg₂ (· * ·) (coeff_E_map _ _ _) (coeff_E_map _ _ _)).symm
  · let D : U₂ ⊗[ℚ] U₂ →ₐ[ℚ] U₂ ⊗[ℚ] (U₂ ⊗[ℚ] U₂) :=
      Algebra.TensorProduct.map (AlgHom.id ℚ U₂) (Bialgebra.comulAlgHom ℚ U₂)
    have hD : ∀ z, (Coalgebra.comul (R := ℚ) (A := U₂)).lTensor U₂ z = D z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [D]
    have hDc : D xy = Algebra.TensorProduct.map (AlgHom.id ℚ U₂)
        (includeRight (R := ℚ) (A := U₂)) xy + Algebra.TensorProduct.map (AlgHom.id ℚ U₂)
        (includeLeft (R := ℚ) (S := ℚ) (B := U₂)) xy := by
      simp [D, comul_ι, TensorProduct.tmul_add, add_comm, -UniversalEnvelopingAlgebra.ι_apply]
    rw [hD, coeff_E_map, hDc, ← E_add, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p _ =>
      (congrArg₂ (· * ·) (coeff_E_map _ _ _) (coeff_E_map _ _ _)).symm

end Quasitriangular

end QuantizationRMatrixSanity

end
