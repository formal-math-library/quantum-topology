import Canon.Associator.DrinfeldSeries
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Associator.NegParameter

/-!
# Even Drinfel'd series

Over every field of characteristic zero there is a Drinfel'd series without terms of odd degree:
the hypotheses of the invariance of the combinatorial Kontsevich integral hold together.

The relations of a Drinfeld associator do not see the sign of its parameter, so `Φ` and
`Φ(u A, u B)` have the same parameter for every scalar `u` with `u² = 1`.  Over `ℚ × ℚ` with
`u = (1, -1)` this says that the first term of odd degree is an infinitesimal symmetry, whose flow
removes it.

## Main statements

* `Checks.EvenAssociator.exists_isDrinfeldSeries_isEven`.
-/

open PowerSeries TensorProduct Associator

namespace Checks.EvenAssociator

section Glue

variable {k : Type*} [CommRing k]

/-- Combinations with the coefficients of two complementary idempotents multiply term by term. -/
theorem glue_mul {e e' : k} (he : e * e = e) (he' : e' * e' = e') (h0 : e * e' = 0) {R : Type*}
    [Ring R] [Algebra k R] (x y x' y' : R) :
    (e • x + e' • y) * (e • x' + e' • y') = e • (x * x') + e' • (y * y') := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, he, he', h0, mul_comm e' e, h0, zero_smul, zero_smul, add_zero, zero_add]

variable [Algebra ℚ k]

/-- The exponential series with a parameter of square one, from those with parameters `1` and
`-1`. -/
theorem expSeries_of_mul_self {S : Type*} [Ring S] [Algebra k S] {u : k} (hu : u * u = 1) (a : S) :
    expSeries ((2⁻¹ : ℚ) • u) a =
      ((2⁻¹ : ℚ) • (1 + u)) • expSeries ((2⁻¹ : ℚ) • (1 : k)) a +
        ((2⁻¹ : ℚ) • (1 - u)) • expSeries ((2⁻¹ : ℚ) • (-1 : k)) a := by
  have hpow : ∀ n : ℕ, u ^ n = (2⁻¹ : ℚ) • (1 + u) + ((2⁻¹ : ℚ) • (1 - u)) * (-1) ^ n := by
    have h2 : (2⁻¹ : ℚ) • (2 : k) = 1 := by
      rw [Algebra.smul_def, show (2 : k) = algebraMap ℚ k 2 from (map_ofNat _ 2).symm, ← map_mul]
      norm_num
    intro n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [pow_mul, pow_two, hu, one_pow, pow_mul, neg_one_sq, one_pow, mul_one, ← smul_add,
        show 1 + u + (1 - u) = 2 by ring, h2]
    · rw [pow_succ, pow_mul, pow_two, hu, one_pow, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow,
        one_mul, mul_neg_one, ← smul_neg, ← smul_add, show 1 + u + -(1 - u) = 2 * u by ring,
        ← smul_mul_assoc, h2, one_mul]
  ext n
  simp only [expSeries, map_add, coeff_mk, coeff_smul, smul_pow, hpow n, one_pow]
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  simp only [Algebra.smul_def]
  ring

/-- A Drinfeld associator with parameter `1` has every parameter of square one. -/
theorem isDrinfeldAssociator_of_mul_self {u : k} (hu : u * u = 1)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator (1 : k) Φ) : IsDrinfeldAssociator u Φ where
  pentagon := h.pentagon
  groupLike := h.groupLike
  swap_mul := h.swap_mul
  hexagon := by
    have hm := (h.rescale_neg_one.rescale (-1)).hexagon
    simp only [eval_rescale, smul_smul, neg_mul_neg, one_smul, mul_one] at hm
    have h2 : (2⁻¹ : ℚ) • (2 : k) = 1 := by
      rw [Algebra.smul_def, show (2 : k) = algebraMap ℚ k 2 from (map_ofNat _ 2).symm, ← map_mul]
      norm_num
    set e := (2⁻¹ : ℚ) • (1 + u) with he
    set e' := (2⁻¹ : ℚ) • (1 - u) with he'
    have hs : e + e' = 1 := by
      rw [he, he', ← smul_add, show 1 + u + (1 - u) = 2 by ring, h2]
    have h0 : e * e' = 0 := by
      rw [he, he', smul_mul_smul_comm, show (1 + u) * (1 - u) = 1 - u * u by ring, hu, sub_self,
        smul_zero]
    have hee : e * e = e := by
      linear_combination e * hs - h0
    have hee' : e' * e' = e' := by
      linear_combination e' * hs - h0
    have hx : ∀ x : PowerSeries (FreeAlgebra k (Fin 2)), x = e • x + e' • x := fun x => by
      rw [← add_smul, hs, one_smul]
    rw [expSeries_of_mul_self hu, expSeries_of_mul_self hu, expSeries_of_mul_self hu, ← he, ← he',
      hx (eval Φ (-_ - _) _), hx (eval Φ _ (-_ - _)), hx (eval Φ (FreeAlgebra.ι k 0) _),
      glue_mul hee hee' h0, glue_mul hee hee' h0, glue_mul hee hee' h0, glue_mul hee hee' h0,
      glue_mul hee hee' h0, h.hexagon, hm, ← hx]

/-- Together with `Φ` also `Φ(u A, u B)` is a Drinfeld associator with parameter `1`, for a scalar
`u` of square one. -/
theorem isDrinfeldAssociator_rescale {u : k} (hu : u * u = 1)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator (1 : k) Φ) :
    IsDrinfeldAssociator (1 : k) (Associator.rescale u (Fin 2) Φ) := by
  simpa only [hu] using (isDrinfeldAssociator_of_mul_self hu h).rescale u

end Glue

/-- The term of degree `d` of `Φ(u A, u B)` is that of `Φ` times the `d`-th power of `u`. -/
theorem component_rescale {k : Type*} [CommRing k] (u : k)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d
        (Associator.rescale u (Fin 2) Φ) =
      u ^ d • GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ := by
  have hid : FreeAlgebra.lift k ![FreeAlgebra.ι k (0 : Fin 2), FreeAlgebra.ι k 1] =
      AlgHom.id k (FreeAlgebra k (Fin 2)) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp
  have h := lift_smul_of_mem_gradedPart u (FreeAlgebra.ι k (0 : Fin 2)) (FreeAlgebra.ι k 1)
    (GradedCompletion.component_mem d Φ)
  rw [← coeff_eval, ← eval_rescale, coeff_eval, hid] at h
  exact h

namespace Symmetry

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The multiples of an infinitesimal symmetry. -/
theorem smul {ψ : FreeAlgebra k (Fin 2)} (h : IsInfinitesimalSymmetry n ψ) (c : k) :
    IsInfinitesimalSymmetry n (c • ψ) where
  mem := Submodule.smul_mem _ c h.mem
  two_le := h.two_le
  primitive := by rw [map_smul, h.primitive, smul_add, tmul_smul, smul_tmul']
  swap := by rw [map_smul, ← smul_add, h.swap, smul_zero]
  cyclic := by rw [map_smul, map_smul, ← smul_add, ← smul_add, h.cyclic, smul_zero]
  bracket := by
    have e := congrArg (c • ·) h.bracket
    simpa only [Ring.lie_def, map_smul, smul_sub, smul_mul_assoc, mul_smul_comm] using e
  pentagon := by
    have e := congrArg (c • ·) h.pentagon
    simpa only [map_smul, smul_add] using e

/-- A polynomial over `ℚ` whose change of coefficients is an infinitesimal symmetry is one. -/
theorem of_cast {L : Type*} [CommRing L] [Algebra ℚ L]
    [Algebra ℚ (ChordDiagram.HorizontalAlgebra L 4)]
    [IsScalarTower ℚ L (ChordDiagram.HorizontalAlgebra L 4)] {ρ : L →ₗ[ℚ] ℚ} (hρ : ρ 1 = 1)
    {x : FreeAlgebra ℚ (Fin 2)} (h : IsInfinitesimalSymmetry n (freeCast L (Fin 2) x)) :
    IsInfinitesimalSymmetry n x := by
  have hf := isRationalForm_free L (Fin 2)
  have hfi := hf.cast_injective hρ
  have hA : FreeAlgebra.ι L (0 : Fin 2) = freeCast L (Fin 2) (FreeAlgebra.ι ℚ 0) :=
    (freeCast_ι L (Fin 2) 0).symm
  have hB : FreeAlgebra.ι L (1 : Fin 2) = freeCast L (Fin 2) (FreeAlgebra.ι ℚ 1) :=
    (freeCast_ι L (Fin 2) 1).symm
  have hc : ∀ (i j : Fin 4) (hij : i ≠ j), ChordDiagram.HorizontalAlgebra.chord L i j hij =
      chordCast L 4 (ChordDiagram.HorizontalAlgebra.chord ℚ i j hij) :=
    fun i j hij => (chordCast_chord L 4 i j hij).symm
  refine ⟨?_, h.two_le, ?_, hfi ?_, hfi ?_, hfi ?_, (isRationalForm_chord L 4).cast_injective hρ ?_⟩
  · rw [← hf.ratRetract_cast hρ x]
    exact ratRetract_mem_gradedPart (Fin 2) h.mem
  · refine (isRationalForm_square L (Fin 2)).cast_injective hρ ?_
    rw [← freeComul_freeCast, h.primitive, map_add, squareCast_tmul, squareCast_tmul, map_one]
  · have e := h.swap
    rw [hA, hB, lift_freeCast] at e
    simpa only [map_add, map_zero] using e
  · have e := h.cyclic
    rw [hA, hB, ← map_neg, ← map_sub, lift_freeCast, lift_freeCast] at e
    simpa only [map_add, map_zero] using e
  · have e := h.bracket
    rw [hA, hB, ← map_neg, ← map_sub, lift_freeCast] at e
    simpa only [Ring.lie_def, map_mul, map_sub] using e
  · have e := h.pentagon
    simp only [hc, ← map_add, lift_freeCast] at e
    exact e

end Symmetry

/-- A Drinfeld associator over `ℚ` with parameter `1` is one over every `ℚ`-algebra. -/
theorem exists_cast (k : Type*) [CommRing k] [Algebra ℚ k]
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hφ : IsDrinfeldAssociator (1 : ℚ) φ) :
    ∃ Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)), IsDrinfeldAssociator (1 : k) Φ ∧
      ∀ d, GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ =
        freeCast k (Fin 2) (GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ) := by
  let _ : Algebra ℚ (ChordDiagram.HorizontalAlgebra k 4) :=
    ((algebraMap k _).comp (algebraMap ℚ k)).toAlgebra' fun r x => Algebra.commutes _ x
  have : IsScalarTower ℚ k (ChordDiagram.HorizontalAlgebra k 4) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : ∀ d, FreeAlgebra.gradedPart k (Fin 2) d := fun d =>
    ⟨freeCast k (Fin 2) (GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ),
      freeCast_mem_gradedPart (Fin 2) (GradedCompletion.component_mem d φ)⟩
  exact ⟨GradedCompletion.mk (FreeAlgebra.gradedPart k (Fin 2)) f,
    (isDrinfeldAssociator_cast fun d => GradedCompletion.component_mk f d).1 hφ,
    fun d => GradedCompletion.component_mk f d⟩

/-- The first term of odd degree of a Drinfeld associator over `ℚ` is, with the other sign, an
infinitesimal symmetry. -/
theorem isInfinitesimalSymmetry_neg_component
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))} (hφ : IsDrinfeldAssociator (1 : ℚ) φ)
    {n : ℕ} (hn : Odd n) (h2 : 2 ≤ n) (hlt : ∀ j < n, Odd j →
      GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j φ = 0) :
    IsInfinitesimalSymmetry n
      (-GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) n φ) := by
  let _ : Algebra ℚ (ChordDiagram.HorizontalAlgebra (ℚ × ℚ) 4) :=
    ((algebraMap (ℚ × ℚ) _).comp (algebraMap ℚ (ℚ × ℚ))).toAlgebra' fun r x => Algebra.commutes _ x
  have : IsScalarTower ℚ (ℚ × ℚ) (ChordDiagram.HorizontalAlgebra (ℚ × ℚ) 4) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Φ, hΦ, hc⟩ := exists_cast (ℚ × ℚ) hφ
  set u : ℚ × ℚ := (1, -1) with hu
  have huu : u * u = 1 := by rw [hu]; norm_num
  have hpow : u ^ n = u := by
    obtain ⟨m, rfl⟩ := hn
    rw [pow_succ, pow_mul, pow_two, huu, one_pow, one_mul]
  set ρ : ℚ × ℚ →ₗ[ℚ] ℚ := (2⁻¹ : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ) with hρ
  have hρ1 : ρ 1 = 1 := by simp [hρ]; norm_num
  have hρu : ρ u = 0 := by simp [hρ, hu]
  have hf := isRationalForm_free (ℚ × ℚ) (Fin 2)
  have hd := (isDrinfeldAssociator_rescale huu hΦ).isInfinitesimalSymmetry_defect hρ1 h2
    (fun j hj => by
      rw [component_rescale, hc]
      rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
      · rw [pow_mul, pow_two, huu, one_pow, one_smul]
        exact ⟨_, rfl⟩
      · rw [hlt _ hj (odd_two_mul_add_one m), map_zero, smul_zero]
        exact Subalgebra.zero_mem _)
  rw [defect, ← GradedCompletion.component_apply, component_rescale, hpow, hc, ratPart,
    LinearMap.comp_apply, hf.ratRetract_smul, hρu, zero_smul, map_zero, zero_sub] at hd
  refine Symmetry.of_cast (L := ℚ × ℚ) hρ1 ?_
  simpa only [smul_neg, smul_smul, huu, one_smul, map_neg] using Symmetry.smul hd u

/-- One more term of odd degree can be removed from a Drinfeld associator over `ℚ`. -/
theorem exists_succ {φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))} {n : ℕ}
    (hφ : IsDrinfeldAssociator (1 : ℚ) φ) (hlt : ∀ j < n, Odd j →
      GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j φ = 0) :
    ∃ φ' : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2)), IsDrinfeldAssociator (1 : ℚ) φ' ∧
      (∀ j < n, GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j φ' =
        GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j φ) ∧
      ∀ j < n + 1, Odd j →
        GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j φ' = 0 := by
  by_cases hn : Odd n ∧ 2 ≤ n
  · obtain ⟨φ', h', hlow, hn'⟩ :=
      (isInfinitesimalSymmetry_neg_component hφ hn.1 hn.2 hlt).exists_isDrinfeldAssociator_add hφ
    refine ⟨φ', h', hlow, fun j hj ho => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · rw [hlow j hj', hlt j hj' ho]
    · rw [hn', add_neg_cancel]
  · refine ⟨φ, hφ, fun _ _ => rfl, fun j hj ho => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · exact hlt j hj' ho
    · obtain rfl : j = 1 := by
        have := ho.pos
        have := not_le.1 fun h => hn ⟨ho, h⟩
        omega
      exact hφ.component_one

/-- There is a Drinfeld associator over `ℚ` with parameter `1` without terms of odd degree. -/
theorem exists_isDrinfeldAssociator_odd_eq_zero :
    ∃ φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2)), IsDrinfeldAssociator (1 : ℚ) φ ∧
      ∀ d, Odd d → GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ = 0 := by
  obtain ⟨φ₀, h₀⟩ := exists_isDrinfeldAssociator_one_of_algebra ℚ
  let P : ℕ → Type := fun n =>
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2)) // IsDrinfeldAssociator (1 : ℚ) φ ∧
      ∀ j < n, Odd j → GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j φ = 0}
  have step : ∀ n (φ : P n), ∃ φ' : P (n + 1), ∀ j < n,
      GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j φ'.1 =
        GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j φ.1 := fun n φ =>
    let ⟨φ', h1, h2, h3⟩ := exists_succ φ.2.1 φ.2.2
    ⟨⟨φ', h1, h3⟩, h2⟩
  choose g hg using step
  let s : ∀ n, P n := fun n =>
    Nat.rec ⟨φ₀, h₀, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ (fun n φ => g n φ) n
  have hs : ∀ j m, j < m →
      GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j (s m).1 =
        GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) j (s (j + 1)).1 := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hg m (s m) j hm).trans ih
  let t : ∀ d, FreeAlgebra.gradedPart ℚ (Fin 2) d := fun d =>
    ⟨GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) d (s (d + 1)).1,
      GradedCompletion.component_mem d _⟩
  refine ⟨GradedCompletion.mk (FreeAlgebra.gradedPart ℚ (Fin 2)) t,
    isDrinfeldAssociator_of_forall_exists fun m => ⟨(s m).1, (s m).2.1, fun j hj => ?_⟩,
    fun d hd => ?_⟩
  · rw [GradedCompletion.component_mk]
    exact (hs j m hj).symm
  · rw [GradedCompletion.component_mk]
    exact (s (d + 1)).2.2 d (Nat.lt_succ_self d) hd

/-- Over every field of characteristic zero there is an even Drinfel'd series: the hypotheses on
`φ` in `Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_invariant` hold together. -/
theorem exists_isDrinfeldSeries_isEven (K : Type*) [Field K] [CharZero K] :
    ∃ φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2)), IsDrinfeldSeries φ ∧ IsEven φ := by
  obtain ⟨φ, hφ, h0⟩ := exists_isDrinfeldAssociator_odd_eq_zero
  obtain ⟨Φ, hΦ, hc⟩ := exists_cast K hφ
  refine ⟨Φ, hΦ, fun d => ?_⟩
  rcases Nat.even_or_odd d with hd | hd
  · rw [hd.neg_one_pow, one_smul]
  · rw [hc, h0 d hd, map_zero, smul_zero]

end Checks.EvenAssociator
