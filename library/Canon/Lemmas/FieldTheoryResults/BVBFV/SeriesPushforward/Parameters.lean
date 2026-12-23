/-
Formal Gaussian averages and operations on the parameters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Fibre
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exponential
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Translation

/-!
# Gaussian averages and parameters

Multiplication by an even function of the parameters and substitutions in the parameters commute
with formal Gaussian averages.

## Main definitions

* `FieldTheoryResults.BVBFV.parameterMap`: a substitution in the parameters.

## Main results

* `FieldTheoryResults.BVBFV.isSeriesExpectation_comap`, `FieldTheoryResults.BVBFV.isSeriesExpectation_mul`

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV QuantisationTheory.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {G G' : GradedSpace.{0}} {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
  {g : List (G.prod (lineSpace de)).Point → StateRing} {Ψ : List G.Point → StateRing}

/-- A substitution in the parameters, with the lines unchanged. -/
def parameterMap (de : Fin m → ℤ) (L : GradedMap G' G 0) :
    GradedMap (G'.prod (lineSpace de)) (G.prod (lineSpace de)) 0 where
  components
    | Sum.inl i => (L.components i).map fun c => ⟨Sum.inl c.1, c.2⟩
    | Sum.inr r => [⟨Sum.inr r, LinearMap.id (R := ℝ) (M := ℝ)⟩]
  degree_eq
    | Sum.inl i, c, hc => by
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
      exact L.degree_eq i c hc'
    | Sum.inr r, c, hc => by
      obtain rfl := List.mem_singleton.1 hc
      exact (add_zero _).symm

/-- The substitution leaves lines. -/
theorem comap_parameterMap_line (L : GradedMap G' G 0)
    (f : List (G.prod (lineSpace de)).Point → StateRing) (r : Fin m)
    (l : List (G'.prod (lineSpace de)).Point) :
    comap (parameterMap de L) f (unitLine de G' r :: l) =
      comap (parameterMap de L) (insertion (unitLine de G r) f) l :=
  (comap_cons _ f _ l).trans (add_zero _)

/-- The substitution on parameters. -/
theorem comap_parameterMap_parameter (L : GradedMap G' G 0)
    (f : List (G.prod (lineSpace de)).Point → StateRing) (l : List G'.Point) :
    comap (parameterMap de L) f (l.map (parameter de G')) =
      comap L (fun k => f (k.map (parameter de G))) l := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    refine (comap_cons _ f _ _).trans (Eq.trans ?_ (comap_cons ..).symm)
    refine congrArg List.sum ((congrArg (List.map _) (List.map_map ..)).trans
      ((List.map_map ..).trans (Eq.trans ?_ (List.map_map ..).symm)))
    exact List.map_congr_left fun c _ => ih _

/-- The substitution commutes with contractions. -/
theorem iterate_seriesContraction_comap (L : GradedMap G' G 0)
    (f : List (G.prod (lineSpace de)).Point → StateRing) (j : ℕ) :
    (seriesContraction de q G')^[j] (comap (parameterMap de L) f) =
      comap (parameterMap de L) ((seriesContraction de q G)^[j] f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    rw [seriesContraction_eq_sum, seriesContraction_eq_sum]
    simp only [comap_finset_sum, comap_smul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => congrArg _ ?_
    funext l
    exact (comap_parameterMap_line L f r _).trans (comap_parameterMap_line L _ s l)

/-- The quadratic function of the lines is unchanged. -/
theorem comap_parameterMap_seriesQuadratic (L : GradedMap G' G 0) :
    comap (parameterMap de L) (seriesQuadratic de q G) = seriesQuadratic de q G' := by
  funext l
  by_cases hl : l.length = 2
  swap
  · rw [comap_eq_zero_of_length _ (seriesQuadratic_eq_zero de G q) l hl,
      seriesQuadratic_eq_zero de G' q l hl]
  have h0 : ∀ (i : G'.Index) (u : G'.space i) (y : (G'.prod (lineSpace de)).Point),
      comap (parameterMap de L) (seriesQuadratic de q G) [⟨Sum.inl i, u⟩, y] = 0 := fun i u y => by
    refine (comap_pair ..).trans (List.sum_eq_zero fun a ha => ?_)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
    exact List.sum_eq_zero fun a ha => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; rfl
  obtain ⟨⟨i | r, u⟩, ⟨j | s, v⟩, rfl⟩ := List.length_eq_two.1 hl
  · exact h0 i u _
  · exact h0 i u _
  · refine (comap_pair ..).trans (List.sum_singleton.trans (List.sum_eq_zero fun a ha => ?_))
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
    rfl
  · exact (comap_pair ..).trans (List.sum_singleton.trans List.sum_singleton)

/-- **Averages commute with operations on the parameters** that are linear and, at each order and
list, see finitely many values. -/
theorem isSeriesExpectation_of_linear
    (Θ : (List G.Point → StateRing) →ₗ[StateRing] (List G'.Point → StateRing))
    (hΘ : ∀ u v : ℕ → List G.Point → StateRing, (∀ l K, ∀ᶠ N in Filter.atTop,
        PowerSeries.coeff K (u N l) = PowerSeries.coeff K (v N l)) → ∀ l K, ∀ᶠ N in Filter.atTop,
      PowerSeries.coeff K (Θ (u N) l) = PowerSeries.coeff K (Θ (v N) l))
    {g' : List (G'.prod (lineSpace de)).Point → StateRing}
    (hg : ∀ j l, (seriesContraction de q G')^[j] g' (l.map (parameter de G')) =
      Θ (fun k => (seriesContraction de q G)^[j] g (k.map (parameter de G))) l)
    (h : IsSeriesExpectation de q G g Ψ) : IsSeriesExpectation de q G' g' (Θ Ψ) := by
  refine isSeriesExpectation_of_eventually fun l K => ⟨?_, ?_⟩
  · refine (hΘ (fun j k => (seriesContraction de q G)^[j] g (k.map (parameter de G))) 0
      (fun l K => ?_) l K).mono fun j hj => ?_
    · rw [← Nat.cofinite_eq_atTop]
      exact Filter.eventually_cofinite.2 (h l K).1
    · rw [hg, hj, Pi.zero_apply, map_zero, Pi.zero_apply, map_zero]
  · refine (hΘ (fun _ => Ψ) (fun N => truncatedExpectation de q G N g)
      (eventually_coeff_truncatedExpectation h) l K).mono fun N hN => hN.trans (congrArg _ ?_)
    have e : truncatedExpectation de q G N g = ∑ j ∈ Finset.range N, wickCoefficient j •
        fun k => (seriesContraction de q G)^[j] g (k.map (parameter de G)) := by
      funext k
      simp [truncatedExpectation]
    rw [e, map_sum, Finset.sum_apply, truncatedExpectation]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, hg]

/-- **Averages commute with substitutions in the parameters.** -/
theorem isSeriesExpectation_comap (L : GradedMap G' G 0) (h : IsSeriesExpectation de q G g Ψ) :
    IsSeriesExpectation de q G' (comap (parameterMap de L) g) (comap L Ψ) := by
  refine isSeriesExpectation_of_linear
    { toFun := comap L, map_add' := comap_add L, map_smul' := comap_smul L } (fun u v huv l K => ?_)
    (fun j l => ?_) h
  · refine ((Filter.eventually_all_finite (L.choices l).finite_toSet).2 fun k _ => huv k K).mono
      fun N hN => ?_
    show PowerSeries.coeff K (comap L (u N) l) = PowerSeries.coeff K (comap L (v N) l)
    rw [comap, comap, map_list_sum, map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun k hk => hN k hk)
  · rw [iterate_seriesContraction_comap, comap_parameterMap_parameter]
    rfl

/-- A factor that is an even function of the parameters commutes with contractions. -/
theorem iterate_seriesContraction_mul {A : List G.Point → StateRing} (hA : ∀ b, twist b A = A)
    (f : List (G.prod (lineSpace de)).Point → StateRing) (j : ℕ) :
    (seriesContraction de q G)^[j] (mul (comap (forgetLines de G) A) f) =
      mul (comap (forgetLines de G) A) ((seriesContraction de q G)^[j] f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    have h : ∀ r s : Fin m, insertion (unitLine de G s) (insertion (unitLine de G r)
        (mul (comap (forgetLines de G) A) f)) = mul (comap (forgetLines de G) A)
          (insertion (unitLine de G s) (insertion (unitLine de G r) f)) := fun r s =>
      funext fun l => (mul_comap_forgetLines_unitLines de G [r, s] l A f).trans (by rw [hA]; rfl)
    simp only [seriesContraction_eq_sum, h, mul_finset_sum', BVBFV.mul_smul']

/-- **Averages commute with factors that are even functions of the parameters.** -/
theorem isSeriesExpectation_mul {A : List G.Point → StateRing} (hA : ∀ b, twist b A = A)
    (h : IsSeriesExpectation de q G g Ψ) :
    IsSeriesExpectation de q G (mul (comap (forgetLines de G) A) g) (mul A Ψ) := by
  refine isSeriesExpectation_of_linear
    { toFun := mul A, map_add' := mul_add' A, map_smul' := fun c => BVBFV.mul_smul' c A }
    (fun u v huv l K => ?_) (fun j l => ?_) h
  · refine ((Filter.eventually_all_finite (splits StateRing l).finite_toSet).2 fun s _ =>
      (Filter.eventually_all_finite (Finset.range (K + 1)).finite_toSet).2 fun i _ =>
        huv s.2.1 i).mono fun N hN => ?_
    show PowerSeries.coeff K (mul A (u N) l) = PowerSeries.coeff K (mul A (v N) l)
    rw [mul, mul, map_list_sum, map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    simp only [Function.comp_apply, ← mul_assoc, PowerSeries.coeff_mul _ (_ * A _)]
    refine Finset.sum_congr rfl fun x hx => congrArg _ (hN s hs x.2 ?_)
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    simp
    omega
  · rw [iterate_seriesContraction_mul hA, mul_comp_map (parameter de G) fun _ => rfl]
    simp only [comap_forgetLines_map_parameter]
    rfl

end FieldTheoryResults.BVBFV
