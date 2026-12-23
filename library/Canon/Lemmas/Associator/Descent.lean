import Canon.Hadic.Module
import Canon.Lemmas.Associator.FlowInvariance
import Canon.Lemmas.Associator.RationalDefect
import Canon.Lemmas.PowerSeries.EqBelow

/-!
# Drinfeld associators over the rational numbers

A Drinfeld associator over a commutative `ℚ`-algebra `L` of which `ℚ` is a direct summand is
moved degree by degree, by flows of infinitesimal symmetries, to one with rational coefficients.
With the associator over `ℂ` this gives a Drinfeld associator with parameter `1` over every
commutative `ℚ`-algebra.

## Main statements

* `Associator.exists_isDrinfeldAssociator_one_of_algebra`: existence over every `ℚ`-algebra.
-/

open TensorProduct PowerSeries

namespace Associator

section BaseChange

variable {L : Type*} [CommRing L] [Algebra ℚ L]
  {φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
  {Φ : GradedCompletion (FreeAlgebra.gradedPart L (Fin 2))}

/-- The change of coefficients of a value of a series. -/
theorem map_eval_cast {S : Type*} [Ring S] [Algebra L S] [Algebra ℚ S] [IsScalarTower ℚ L S]
    {S₀ : Type*} [Ring S₀] [Algebra ℚ S₀] (c : S₀ →ₐ[ℚ] S)
    (hc : ∀ d, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) d Φ =
      freeCast L (Fin 2) (GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ))
    (a b : S₀) : PowerSeries.map c.toRingHom (eval φ a b) = eval Φ (c a) (c b) := by
  ext d
  rw [coeff_map, coeff_eval, coeff_eval, hc]
  exact (lift_freeCast c a b _).symm

/-- The change of coefficients of an exponential series. -/
theorem map_expSeries_cast {S : Type*} [Ring S] [Algebra L S] [Algebra ℚ S]
    [IsScalarTower ℚ L S] {S₀ : Type*} [Ring S₀] [Algebra ℚ S₀] (c : S₀ →ₐ[ℚ] S) (q : ℚ)
    (a : S₀) :
    PowerSeries.map c.toRingHom (expSeries q a) = expSeries (algebraMap ℚ L q) (c a) := by
  ext d
  rw [coeff_map, expSeries, expSeries, coeff_mk, coeff_mk, ← map_pow (algebraMap ℚ L),
    ← map_mul (algebraMap ℚ L), IsScalarTower.algebraMap_smul]
  simp

/-- A series over `ℚ` is a Drinfeld associator with parameter `1` exactly when its change of
coefficients is one, provided that `ℚ` is a direct summand of the new coefficients. -/
theorem isDrinfeldAssociator_cast [Algebra ℚ (ChordDiagram.HorizontalAlgebra L 4)]
    [IsScalarTower ℚ L (ChordDiagram.HorizontalAlgebra L 4)]
    (hc : ∀ d, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) d Φ =
      freeCast L (Fin 2) (GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ)) :
    (IsDrinfeldAssociator (1 : ℚ) φ → IsDrinfeldAssociator (1 : L) Φ) ∧
      ∀ ρ : L →ₗ[ℚ] ℚ, ρ 1 = 1 →
        IsDrinfeldAssociator (1 : L) Φ → IsDrinfeldAssociator (1 : ℚ) φ := by
  have hA : (freeCast L (Fin 2)) (FreeAlgebra.ι ℚ 0) = FreeAlgebra.ι L 0 := freeCast_ι L (Fin 2) 0
  have hB : (freeCast L (Fin 2)) (FreeAlgebra.ι ℚ 1) = FreeAlgebra.ι L 1 := freeCast_ι L (Fin 2) 1
  have hd : ∀ (i j : Fin 4) (h : i ≠ j), (chordCast L 4) (ChordDiagram.HorizontalAlgebra.chord ℚ i j h) =
      ChordDiagram.HorizontalAlgebra.chord L i j h := chordCast_chord L 4
  have hsq : ∀ p : ℕ × ℕ, squareCast L (Fin 2)
      (GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) p.1 φ ⊗ₜ
        GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) p.2 φ) =
      GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) p.1 Φ ⊗ₜ
        GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) p.2 Φ :=
    fun p => by rw [squareCast_tmul, hc, hc]
  refine ⟨fun h => ⟨?_, ?_, ⟨?_, fun d => ?_⟩, ?_⟩, fun ρ hρ h => ⟨?_, ?_, ⟨?_, fun d => ?_⟩, ?_⟩⟩
  · have e := congrArg (PowerSeries.map (freeCast L (Fin 2)).toRingHom) h.hexagon
    simpa only [map_mul, map_one, map_eval_cast (freeCast L (Fin 2)) hc, map_expSeries_cast (L := L) (freeCast L (Fin 2)),
      map_sub, map_neg, hA, hB, Algebra.smul_def, mul_one, Algebra.algebraMap_self, RingHom.id_apply] using e
  · have e := congrArg (PowerSeries.map (chordCast L 4).toRingHom) h.pentagon
    simpa only [map_mul, map_eval_cast (chordCast L 4) hc, map_add, hd] using e
  · rw [hc, h.groupLike.component_zero, map_one]
  · rw [hc, freeComul_freeCast, h.groupLike.comul_component, map_sum]
    exact Finset.sum_congr rfl fun p _ => hsq p
  · have e := congrArg (PowerSeries.map (freeCast L (Fin 2)).toRingHom) h.swap_mul
    simpa only [map_mul, map_one, map_eval_cast (freeCast L (Fin 2)) hc, hA, hB] using e
  · refine PowerSeries.map_injective _ ((isRationalForm_free L (Fin 2)).cast_injective hρ) ?_
    simpa only [map_mul, map_one, map_eval_cast (freeCast L (Fin 2)) hc, map_expSeries_cast (L := L) (freeCast L (Fin 2)),
      map_sub, map_neg, hA, hB, Algebra.smul_def, mul_one, Algebra.algebraMap_self, RingHom.id_apply] using h.hexagon
  · refine PowerSeries.map_injective _ ((isRationalForm_chord L 4).cast_injective hρ) ?_
    simpa only [map_mul, map_eval_cast (chordCast L 4) hc, map_add, hd] using h.pentagon
  · refine (isRationalForm_free L (Fin 2)).cast_injective hρ ?_
    rw [← hc, h.groupLike.component_zero, map_one]
  · refine (isRationalForm_square L (Fin 2)).cast_injective hρ ?_
    rw [← freeComul_freeCast, ← hc, h.groupLike.comul_component, map_sum]
    exact (Finset.sum_congr rfl fun p _ => hsq p).symm
  · refine PowerSeries.map_injective _ ((isRationalForm_free L (Fin 2)).cast_injective hρ) ?_
    simpa only [map_mul, map_one, map_eval_cast (freeCast L (Fin 2)) hc, hA, hB] using h.swap_mul

end BaseChange

section Descent

variable {L : Type*} [CommRing L] [Algebra ℚ L] [Algebra ℚ (ChordDiagram.HorizontalAlgebra L 4)]
  [IsScalarTower ℚ L (ChordDiagram.HorizontalAlgebra L 4)] {ρ : L →ₗ[ℚ] ℚ}

/-- One step of the descent: one more rational term. -/
theorem exists_isDrinfeldAssociator_rational_succ (hρ : ρ 1 = 1)
    {Φ : GradedCompletion (FreeAlgebra.gradedPart L (Fin 2))}
    (hΦ : IsDrinfeldAssociator (1 : L) Φ) (n : ℕ)
    (hrat : ∀ j < n, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ ∈
      (freeCast L (Fin 2)).range) :
    ∃ Φ' : GradedCompletion (FreeAlgebra.gradedPart L (Fin 2)), IsDrinfeldAssociator (1 : L) Φ' ∧
      (∀ j < n, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ' =
        GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ) ∧
      ∀ j < n + 1, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ' ∈
        (freeCast L (Fin 2)).range := by
  rcases lt_or_ge n 2 with hn | hn
  · refine ⟨Φ, hΦ, fun _ _ => rfl, fun j hj => ?_⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [hΦ.groupLike.component_zero]; exact Subalgebra.one_mem _
    · rw [hΦ.component_one]; exact Subalgebra.zero_mem _
  · obtain ⟨Φ', hΦ', hlt, heq⟩ :=
      (hΦ.isInfinitesimalSymmetry_defect hρ hn hrat).exists_isDrinfeldAssociator_add hΦ
    refine ⟨Φ', hΦ', hlt, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · rw [hlt j hj']; exact hrat j hj'
    · rw [heq, defect, ← GradedCompletion.component_apply, add_sub_cancel]
      exact ratPart_mem _ _

omit [Algebra ℚ L] [Algebra ℚ (ChordDiagram.HorizontalAlgebra L 4)]
  [IsScalarTower ℚ L (ChordDiagram.HorizontalAlgebra L 4)] in
/-- Values of series that agree below a degree agree below it. -/
theorem eqBelow_eval {S : Type*} [Ring S] [Algebra L S] {m : ℕ}
    {Φ Ψ : GradedCompletion (FreeAlgebra.gradedPart L (Fin 2))}
    (h : ∀ j < m, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ =
      GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Ψ) (a b : S) :
    PowerSeries.EqBelow m (eval Φ a b) (eval Ψ a b) :=
  fun j hj => by rw [coeff_eval, coeff_eval, h j hj]

omit [Algebra ℚ (ChordDiagram.HorizontalAlgebra L 4)]
  [IsScalarTower ℚ L (ChordDiagram.HorizontalAlgebra L 4)] in
/-- A series that agrees below every degree with some Drinfeld associator is one. -/
theorem isDrinfeldAssociator_of_forall_exists {μ : L}
    {Φ : GradedCompletion (FreeAlgebra.gradedPart L (Fin 2))}
    (h : ∀ m, ∃ Ψ, IsDrinfeldAssociator μ Ψ ∧ ∀ j < m,
      GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ =
        GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Ψ) :
    IsDrinfeldAssociator μ Φ := by
  refine ⟨?_, ?_, ⟨?_, fun d => ?_⟩, ?_⟩
  · refine PowerSeries.ext fun d => ?_
    obtain ⟨Ψ, hΨ, he⟩ := h (d + 1)
    rw [← hΨ.hexagon]
    exact (((((EqBelow.refl _ _).mul (eqBelow_eval he _ _)).mul (EqBelow.refl _ _)).mul
      (eqBelow_eval he _ _)).mul (EqBelow.refl _ _)).mul (eqBelow_eval he _ _) d (by omega)
  · refine PowerSeries.ext fun d => ?_
    obtain ⟨Ψ, hΨ, he⟩ := h (d + 1)
    rw [(eqBelow_eval he _ _).mul (eqBelow_eval he _ _) d (by omega),
      ((eqBelow_eval he _ _).mul (eqBelow_eval he _ _)).mul (eqBelow_eval he _ _) d (by omega),
      hΨ.pentagon]
  · obtain ⟨Ψ, hΨ, he⟩ := h 1
    rw [he 0 (by omega), hΨ.groupLike.component_zero]
  · obtain ⟨Ψ, hΨ, he⟩ := h (d + 1)
    rw [he d (by omega), hΨ.groupLike.comul_component]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [he p.1 (by omega), he p.2 (by omega)]
  · refine PowerSeries.ext fun d => ?_
    obtain ⟨Ψ, hΨ, he⟩ := h (d + 1)
    rw [← hΨ.swap_mul]
    exact (eqBelow_eval he _ _).mul (eqBelow_eval he _ _) d (by omega)

/-- A Drinfeld associator with parameter `1` over `L` gives one over `ℚ` when `ℚ` is a direct
summand of `L`. -/
theorem exists_isDrinfeldAssociator_rat_of_retraction (hρ : ρ 1 = 1)
    {Φ₀ : GradedCompletion (FreeAlgebra.gradedPart L (Fin 2))}
    (h₀ : IsDrinfeldAssociator (1 : L) Φ₀) :
    ∃ φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2)), IsDrinfeldAssociator (1 : ℚ) φ := by
  classical
  let P : ℕ → Type _ := fun n =>
    {Φ : GradedCompletion (FreeAlgebra.gradedPart L (Fin 2)) // IsDrinfeldAssociator (1 : L) Φ ∧
      ∀ j < n, GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ ∈
        (freeCast L (Fin 2)).range}
  have step : ∀ n (Φ : P n), ∃ Φ' : P (n + 1), ∀ j < n,
      GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ'.1 =
        GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j Φ.1 := by
    intro n Φ
    obtain ⟨Φ', h1, h2, h3⟩ :=
      exists_isDrinfeldAssociator_rational_succ hρ Φ.2.1 n Φ.2.2
    exact ⟨⟨Φ', h1, h3⟩, h2⟩
  choose g hg using step
  let s : ∀ n, P n := fun n =>
    Nat.rec ⟨Φ₀, h₀, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ (fun n Φ => g n Φ) n
  have hs : ∀ j m, j < m →
      GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j (s m).1 =
        GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) j (s (j + 1)).1 := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hg m (s m) j hm).trans ih
  let t : ∀ d, FreeAlgebra.gradedPart L (Fin 2) d := fun d =>
    ⟨GradedCompletion.component (FreeAlgebra.gradedPart L (Fin 2)) d (s (d + 1)).1,
      GradedCompletion.component_mem d _⟩
  set Φ := GradedCompletion.mk (FreeAlgebra.gradedPart L (Fin 2)) t
  have hΦ : IsDrinfeldAssociator (1 : L) Φ := by
    refine isDrinfeldAssociator_of_forall_exists fun m => ⟨(s m).1, (s m).2.1, fun j hj => ?_⟩
    rw [GradedCompletion.component_mk]
    exact (hs j m hj).symm
  let f : ∀ d, FreeAlgebra.gradedPart ℚ (Fin 2) d := fun d =>
    ⟨ratRetract ρ (freeCoord L (Fin 2)) (t d : FreeAlgebra L (Fin 2)),
      ratRetract_mem_gradedPart (Fin 2) (t d).2⟩
  refine ⟨GradedCompletion.mk (FreeAlgebra.gradedPart ℚ (Fin 2)) f,
    (isDrinfeldAssociator_cast (fun d => ?_)).2 ρ hρ hΦ⟩
  rw [GradedCompletion.component_mk, GradedCompletion.component_mk]
  exact ((isRationalForm_free L (Fin 2)).ratPart_of_mem hρ
    ((s (d + 1)).2.2 d (Nat.lt_succ_self d))).symm

end Descent

/-- Over every commutative `ℚ`-algebra there is a Drinfeld associator with parameter `1`. -/
theorem exists_isDrinfeldAssociator_one_of_algebra (k : Type*) [CommRing k] [Algebra ℚ k] :
    ∃ Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)), IsDrinfeldAssociator (1 : k) Φ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2)),
      IsDrinfeldAssociator (1 : ℚ) φ := by
    let _ : Algebra ℚ (ChordDiagram.HorizontalAlgebra ℂ 4) :=
      ((algebraMap ℂ _).comp (algebraMap ℚ ℂ)).toAlgebra' fun r x => Algebra.commutes _ x
    have : IsScalarTower ℚ ℂ (ChordDiagram.HorizontalAlgebra ℂ 4) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨Φ₀, h₀⟩ := exists_isDrinfeldAssociator_one
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
      (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
    have hρ : g 1 = 1 := by simpa using LinearMap.congr_fun hg 1
    exact exists_isDrinfeldAssociator_rat_of_retraction hρ h₀
  let _ : Algebra ℚ (ChordDiagram.HorizontalAlgebra k 4) :=
    ((algebraMap k _).comp (algebraMap ℚ k)).toAlgebra' fun r x => Algebra.commutes _ x
  have : IsScalarTower ℚ k (ChordDiagram.HorizontalAlgebra k 4) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : ∀ d, FreeAlgebra.gradedPart k (Fin 2) d := fun d =>
    ⟨freeCast k (Fin 2) (GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ),
      freeCast_mem_gradedPart (Fin 2) (GradedCompletion.component_mem d φ)⟩
  exact ⟨GradedCompletion.mk (FreeAlgebra.gradedPart k (Fin 2)) f,
    (isDrinfeldAssociator_cast fun d => GradedCompletion.component_mk f d).1 hφ⟩

end Associator
