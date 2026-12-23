/-
Formal Gaussian averages do not change when the lines are shifted by functions of the parameters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.FactorDifference
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.ShortLists

/-!
# Translations in Gaussian averages

The integral of a function over a family of parallel affine subspaces does not depend on the points
chosen on them.  For formal series: the exponential of a nondegenerate quadratic function of lines
times `g` is shifted by a linear function of the parameters, and divided by the exponential; the
Gaussian average is that of `g`.

## Main definitions

* `FieldTheoryResults.BVBFV.lineShift`: the shift.

## Main results

* `FieldTheoryResults.BVBFV.isSeriesExpectation_lineShift`: averages are invariant under shifts.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV QuantisationTheory.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {G : GradedSpace.{0}} {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- The lines of one degree. -/
def linesOfDegree (de : Fin m → ℤ) (k : ℤ) : Finset (Fin m) := {r | de r = k}

theorem mem_linesOfDegree {k : ℤ} {r : Fin m} : r ∈ linesOfDegree de k ↔ de r = k := by
  simp [linesOfDegree]

/-- The lines are shifted by the linear functions `τ` of the parameters of their degrees. -/
def lineShift (de : Fin m → ℤ) (τ : ∀ i, Fin m → G.space i →ₗ[ℝ] ℝ) :
    GradedMap (G.prod (lineSpace de)) (G.prod (lineSpace de)) 0 where
  components
    | Sum.inl i => ⟨Sum.inl i, LinearMap.id (R := ℝ) (M := G.space i)⟩ ::
        (linesOfDegree de (G.degree i)).toList.map fun r => ⟨Sum.inr r, τ i r⟩
    | Sum.inr r => [⟨Sum.inr r, LinearMap.id (R := ℝ) (M := ℝ)⟩]
  degree_eq
    | Sum.inl i, c, hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact (add_zero _).symm
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
        exact (mem_linesOfDegree.1 (Finset.mem_toList.1 hr)).trans (add_zero _).symm
    | Sum.inr r, c, hc => by
      obtain rfl := List.mem_singleton.1 hc
      exact (add_zero _).symm

variable {τ : ∀ i, Fin m → G.space i →ₗ[ℝ] ℝ}
  {f g : List (G.prod (lineSpace de)).Point → StateRing}

/-- The images of a parameter. -/
theorem apply_lineShift_parameter (x : G.Point) : (lineShift de τ).apply (parameter de G x) =
    parameter de G x :: (linesOfDegree de (G.degree x.1)).toList.map fun r =>
      (⟨Sum.inr r, τ x.1 r x.2⟩ : (G.prod (lineSpace de)).Point) :=
  congrArg (parameter de G x :: ·) List.map_map

/-- The shift on a parameter. -/
theorem insertion_comap_lineShift (hf : f ∈ formalFunctions (G.prod (lineSpace de)) StateRing)
    (x : G.Point) : insertion (parameter de G x) (comap (lineShift de τ) f) =
      comap (lineShift de τ) (insertion (parameter de G x) f) +
        ∑ r ∈ linesOfDegree de (G.degree x.1), algebraMap ℝ StateRing (τ x.1 r x.2) •
          comap (lineShift de τ) (insertion (unitLine de G r) f) := by
  funext l
  refine (comap_cons _ f _ l).trans ((congrArg (fun k => (k.map fun y =>
    comap (lineShift de τ) (insertion y f) l).sum) (apply_lineShift_parameter x)).trans ?_)
  rw [Pi.add_apply, Finset.sum_apply]
  refine congrArg₂ (· + ·) rfl ((congrArg List.sum List.map_map).trans
    ((Finset.sum_map_toList _ _).trans (Finset.sum_congr rfl fun r _ => ?_)))
  have h := (congrArg (fun y : ℝ => insertion (⟨Sum.inr r, y⟩ : (G.prod (lineSpace de)).Point) f)
    (mul_one (τ x.1 r x.2))).symm.trans (insertion_smul_of_mem hf (Sum.inr r) _ (1 : ℝ))
  exact (congrArg (comap (lineShift de τ) · l) h).trans (congrFun (comap_smul _ _ _) l)

/-- The derivative of a product with the exponential of an even function. -/
theorem insertion_mul_exp {V : GradedSpace.{0}} {A : List V.Point → StateRing}
    (hA : ∀ b, twist b A = A) (g : List V.Point → StateRing) (x : V.Point) :
    insertion x (mul (exp A) g) = mul (exp A) (insertion x g + mul (insertion x A) g) := by
  funext l
  refine (mul_cons (exp A) g x l).trans ?_
  rw [twist_exp hA, show insertion x (exp A) = mul (insertion x A) (exp A) from
    funext fun k => exp_cons hA x k, mul_comm_of_even (twist_exp hA) (insertion x A) |>.symm,
    mul_assoc', mul_add', Pi.add_apply, add_comm]

variable (q τ) in
/-- The factor of the shifted product of `g` with the exponential. -/
def shiftedFactor (g : List (G.prod (lineSpace de)).Point → StateRing) :
    List (G.prod (lineSpace de)).Point → StateRing :=
  mul (exp (-seriesQuadratic de q G))
    (comap (lineShift de τ) (mul (exp (seriesQuadratic de q G)) g))

/-- The lines are marked. -/
def IsLine (x : (G.prod (lineSpace de)).Point) : Prop := Sum.isRight x.1 = true

section Average

variable (hdet : q.det ≠ 0) (hdeg : ∀ r s, de r + de s ≠ 0 → q r s = 0)
  (hsymm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r)

include hsymm in
theorem shiftedFactor_mem (hg : g ∈ formalFunctions (G.prod (lineSpace de)) StateRing) :
    shiftedFactor q τ g ∈ formalFunctions (G.prod (lineSpace de)) StateRing :=
  mul_mem (exp_mem (neg_mem (seriesQuadratic_mem hsymm)))
    (comap_mem _ (mul_mem (exp_mem (seriesQuadratic_mem hsymm)) hg))

include hdeg hsymm in
/-- The derivative of the shifted factor along a parameter. -/
theorem insertion_shiftedFactor (hg : g ∈ formalFunctions (G.prod (lineSpace de)) StateRing)
    (x : G.Point) : insertion (parameter de G x) (shiftedFactor q τ g) =
      shiftedFactor q τ (insertion (parameter de G x) g) +
        ∑ r ∈ linesOfDegree de (G.degree x.1), algebraMap ℝ StateRing (τ x.1 r x.2) •
          shiftedFactor q τ (insertion (unitLine de G r) g +
            mul (insertion (unitLine de G r) (seriesQuadratic de q G)) g) := by
  have h0 : ∀ A : List (G.prod (lineSpace de)).Point → StateRing, A = seriesQuadratic de q G ∨
      A = -seriesQuadratic de q G → insertion (parameter de G x) A = 0 := by
    rintro A (rfl | rfl) <;> funext l
    · rfl
    · exact neg_zero
  rw [shiftedFactor, insertion_mul_exp (twist_neg_seriesQuadratic hdeg), h0 _ (Or.inr rfl),
    zero_mul', add_zero,
    insertion_comap_lineShift (mul_mem (exp_mem (seriesQuadratic_mem hsymm)) hg), mul_add',
    insertion_mul_exp (twist_seriesQuadratic de G q hdeg), h0 _ (Or.inl rfl), zero_mul', add_zero,
    mul_finset_sum']
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ => ?_)
  rw [BVBFV.mul_smul', insertion_mul_exp (twist_seriesQuadratic de G q hdeg)]
  rfl

include hdeg in
/-- On lines alone nothing is shifted. -/
theorem shiftedFactor_lines (rs : List (Fin m)) :
    shiftedFactor q τ g (rs.map (unitLine de G)) = g (rs.map (unitLine de G)) := by
  let φ : (lineSpace de).Point → (G.prod (lineSpace de)).Point := fun x => ⟨Sum.inr x.1, x.2⟩
  have hφ : ∀ f : List (G.prod (lineSpace de)).Point → StateRing,
      (fun k : List (lineSpace de).Point => comap (lineShift de τ) f (k.map φ)) =
        fun k => f (k.map φ) := fun f => funext fun k => by
    induction k generalizing f with
    | nil => simp
    | cons x k ih =>
      exact (comap_cons _ f _ _).trans ((add_zero _).trans (ih (insertion (φ x) f)))
  have h := mul_comp_map φ (fun _ => rfl) (exp (-seriesQuadratic de q G))
    (comap (lineShift de τ) (mul (exp (seriesQuadratic de q G)) g)) (rs.map fun r => ⟨r, (1 : ℝ)⟩)
  rw [hφ, ← mul_comp_map φ (fun _ => rfl), mul_exp_neg_mul_exp hdeg] at h
  have hrs : (rs.map fun r => (⟨r, (1 : ℝ)⟩ : (lineSpace de).Point)).map φ =
      rs.map (unitLine de G) := List.map_map
  rw [hrs] at h
  exact h

/-- The coefficients of a real multiple. -/
theorem coeff_algebraMap_mul (K : ℕ) (c : ℝ) (z : StateRing) :
    PowerSeries.coeff K (algebraMap ℝ StateRing c * z) =
      algebraMap ℝ (LaurentPolynomial ℂ) c * PowerSeries.coeff K z := by
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]

/-- Functionals with equal values on lists of lines have equal contractions there. -/
theorem iterate_seriesContraction_lines {f g : List (G.prod (lineSpace de)).Point → StateRing}
    (h : ∀ rs : List (Fin m), f (rs.map (unitLine de G)) = g (rs.map (unitLine de G))) (j : ℕ)
    (rs : List (Fin m)) : (seriesContraction de q G)^[j] f (rs.map (unitLine de G)) =
      (seriesContraction de q G)^[j] g (rs.map (unitLine de G)) := by
  induction j generalizing f g with
  | zero => exact h rs
  | succ j ih =>
    exact ih fun rs => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      congrArg (q⁻¹ r s • ·) (h (r :: s :: rs))

/-- A functional with short lists of lines has few contractions. -/
theorem eventually_coeff_iterate_seriesContraction (hg : HasShortLists IsLine g)
    (l : List (G.prod (lineSpace de)).Point) (K : ℕ) :
    ∀ᶠ j in Filter.atTop, PowerSeries.coeff K ((seriesContraction de q G)^[j] g l) = 0 := by
  obtain ⟨B, hB⟩ := hg K l
  refine Filter.eventually_atTop.2 ⟨B + 1, fun j hj =>
    coeff_iterate_seriesContraction_eq_zero de q G g K j fun rs hrs => hB _ ?_ ?_⟩
  · intro x hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    rfl
  · rw [List.length_map]
    omega

include hdet hdeg hsymm in
/-- **Shifts do not change the truncated averages**, coefficient by coefficient, and after the shift
there are still few contractions. -/
theorem eventually_shiftedFactor (hg : g ∈ formalFunctions (G.prod (lineSpace de)) StateRing)
    (hs : HasShortLists IsLine g) (l : List G.Point) (K : ℕ) :
    (∀ᶠ j in Filter.atTop, PowerSeries.coeff K ((seriesContraction de q G)^[j]
      (shiftedFactor q τ g) (l.map (parameter de G))) = 0) ∧
    ∀ᶠ N in Filter.atTop,
      PowerSeries.coeff K (truncatedExpectation de q G N (shiftedFactor q τ g) l) =
        PowerSeries.coeff K (truncatedExpectation de q G N g l) := by
  induction l generalizing g with
  | nil =>
    have h := fun j => iterate_seriesContraction_lines (q := q)
      (shiftedFactor_lines (g := g) (τ := τ) hdeg) j []
    refine ⟨(eventually_coeff_iterate_seriesContraction (q := q) hs [] K).mono fun j hj =>
      (congrArg _ (h j)).trans hj, Filter.Eventually.of_forall fun N => ?_⟩
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ (h j))
  | cons x l ih =>
    let S := linesOfDegree de (G.degree x.1)
    let g' := fun r => insertion (unitLine de G r) g +
      mul (insertion (unitLine de G r) (seriesQuadratic de q G)) g
    have hg' : ∀ r, g' r ∈ formalFunctions (G.prod (lineSpace de)) StateRing := fun r =>
      add_mem (insertion_mem hg _) (mul_mem (insertion_mem (seriesQuadratic_mem hsymm) _) hg)
    have hs' : ∀ r, HasShortLists IsLine (g' r) := fun r =>
      (hs.insertion hg _).add ((hasShortLists_of_length 1 fun k hk =>
        seriesQuadratic_eq_zero de G q (unitLine de G r :: k) (by simp; omega)).mul hs)
    have h0 := ih (insertion_mem hg (parameter de G x)) (hs.insertion hg _)
    have h1 := fun r => ih (hg' r) (hs' r)
    have hC : ∀ j, (seriesContraction de q G)^[j] (shiftedFactor q τ g)
        ((x :: l).map (parameter de G)) =
        (seriesContraction de q G)^[j] (shiftedFactor q τ (insertion (parameter de G x) g))
          (l.map (parameter de G)) + ∑ r ∈ S, algebraMap ℝ StateRing (τ x.1 r x.2) *
            (seriesContraction de q G)^[j] (shiftedFactor q τ (g' r)) (l.map (parameter de G)) := by
      intro j
      have hlin : ∀ T : Finset (Fin m), (seriesContraction de q G)^[j]
          (∑ r ∈ T, algebraMap ℝ StateRing (τ x.1 r x.2) • shiftedFactor q τ (g' r)) =
          ∑ r ∈ T, algebraMap ℝ StateRing (τ x.1 r x.2) •
            (seriesContraction de q G)^[j] (shiftedFactor q τ (g' r)) := fun T => by
        refine (map_sum (AddMonoidHom.mk' (seriesContraction de q G)^[j] fun a b =>
          iterate_seriesContraction_add a b j) _ T).trans (Finset.sum_congr rfl fun r _ => ?_)
        exact iterate_seriesContraction_smul _ _ j
      refine (congrFun (iterate_seriesContraction_insertion hdet hdeg (shiftedFactor_mem hsymm hg)
        (parameter de G x) j).symm (l.map (parameter de G))).trans ?_
      rw [insertion_shiftedFactor hdeg hsymm hg, iterate_seriesContraction_add, Pi.add_apply, hlin,
        Finset.sum_apply]
      rfl
    refine ⟨?_, ?_⟩
    · refine (h0.1.and ((Finset.eventually_all S).2 fun r _ => (h1 r).1)).mono fun j hj => ?_
      rw [hC, map_add, hj.1, map_sum, Finset.sum_eq_zero fun r hr => by
        rw [coeff_algebraMap_mul, hj.2 r hr, mul_zero], add_zero]
    · have h2 : ∀ r, ∀ᶠ N in Filter.atTop,
          PowerSeries.coeff K (truncatedExpectation de q G N (g' r) l) = 0 := fun r => by
        obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (eventually_coeff_iterate_seriesContraction
          (q := q) (hs.insertion hg (unitLine de G r)) (l.map (parameter de G)) K)
        refine Filter.eventually_atTop.2 ⟨B + 1, fun N hN => ?_⟩
        obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hN)
        rw [truncatedExpectation_stokes hdet hdeg hsymm hg, wickCoefficient, constantCoefficient,
          PowerSeries.coeff_C_mul, hB N (by omega), mul_zero]
      refine (h0.2.and ((Finset.eventually_all S).2 fun r _ => (h1 r).2.and (h2 r))).mono
        fun N hN => ?_
      have e1 : truncatedExpectation de q G N (shiftedFactor q τ g) (x :: l) =
          truncatedExpectation de q G N (shiftedFactor q τ (insertion (parameter de G x) g)) l +
            ∑ r ∈ S, algebraMap ℝ StateRing (τ x.1 r x.2) *
              truncatedExpectation de q G N (shiftedFactor q τ (g' r)) l := by
        simp only [truncatedExpectation, hC, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
          mul_left_comm ..)
      have e2 : truncatedExpectation de q G N g (x :: l) =
          truncatedExpectation de q G N (insertion (parameter de G x) g) l :=
        Finset.sum_congr rfl fun j _ => congrArg _ (congrFun
          (iterate_seriesContraction_insertion hdet hdeg hg (parameter de G x) j) _).symm
      rw [e1, e2, map_add, hN.1, map_sum, Finset.sum_eq_zero fun r hr => by
        rw [coeff_algebraMap_mul, (hN.2 r hr).1, (hN.2 r hr).2, mul_zero], add_zero]

/-- A functional with few contractions whose truncated averages tend to `Ψ` has the average `Ψ`. -/
theorem isSeriesExpectation_of_eventually {Ψ : List G.Point → StateRing}
    (h : ∀ l K, (∀ᶠ j in Filter.atTop, PowerSeries.coeff K
        ((seriesContraction de q G)^[j] g (l.map (parameter de G))) = 0) ∧
      ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ l) =
        PowerSeries.coeff K (truncatedExpectation de q G N g l)) :
    IsSeriesExpectation de q G g Ψ := fun l K => by
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (h l K).1
  obtain ⟨N, hN, hBN⟩ := ((h l K).2.and (Filter.eventually_ge_atTop B)).exists
  refine ⟨(Set.finite_Iio B).subset fun j hj => lt_of_not_ge fun h' => hj (hB j h'), ?_⟩
  rw [hN, truncatedExpectation, map_sum, finsum_eq_finsetSum_of_support_subset _
    (s := Finset.range N) fun j hj => Finset.mem_coe.2 (Finset.mem_range.2
      (lt_of_not_ge fun h' => hj (mul_eq_zero_of_right _ (hB j (hBN.trans h')))))]
  exact Finset.sum_congr rfl fun j _ => PowerSeries.coeff_C_mul _ _ _

include hdet hdeg hsymm in
/-- **Gaussian averages are invariant under shifts** of the lines by functions of the parameters. -/
theorem isSeriesExpectation_lineShift
    (hg : g ∈ formalFunctions (G.prod (lineSpace de)) StateRing) (hs : HasShortLists IsLine g)
    {Ψ : List G.Point → StateRing} (h : IsSeriesExpectation de q G g Ψ) :
    IsSeriesExpectation de q G (shiftedFactor q τ g) Ψ :=
  isSeriesExpectation_of_eventually fun l K =>
    have h' := eventually_shiftedFactor (τ := τ) hdet hdeg hsymm hg hs l K
    ⟨h'.1, ((eventually_coeff_truncatedExpectation h l K).and h'.2).mono fun _ hN =>
      hN.1.trans hN.2.symm⟩

end Average

end FieldTheoryResults.BVBFV
