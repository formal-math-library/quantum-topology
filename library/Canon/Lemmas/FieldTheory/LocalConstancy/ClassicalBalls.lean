/-
Classical observables of a topological theory on nested balls.
-/
import Canon.Lemmas.FieldTheory.BV.ObservableAlgebra
import Canon.Lemmas.FieldTheory.LocalConstancy.Homogeneous
import Canon.Lemmas.FieldTheory.LocalConstancy.InducedAction

/-!
# Classical observables on nested balls

When the linear functionals are constant on balls, an observable on a ball whose differential lives
on a smaller ball does so itself up to a differential: the coefficients are corrected one polynomial
degree after another.  Of the differential only its leading part matters.

## Main results

* `BVTheory.IsConstantOnBalls.exists_sub_mem_observables`: the correction.
* `BVTheory.IsConstantOnBalls.isLocallyConstantOnBalls`: the observables are as constant on balls as
  the linear functionals.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory TopologicalSpace Set Function PrefactorizationAlgebra

noncomputable section

namespace BVTheory

namespace IsConstantOnBalls

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {Q : FieldOp E}
  {d : Jet E → Jet E} (h : IsConstantOnBalls Q) (hQ : IsEllipticComplex Q)
  (hadd : ∀ O O', d (O + O') = d O + d O')
  (hmem : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (O : Jet E),
    IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O →
      IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) (p + 1) (d O))
  (hcongr : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (O O' : Jet E),
    IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O →
      IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O' →
        ∀ k, (∀ j ≤ k, O j = O' j) → d O k = d O' k)
  (hlead : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (O : Jet E),
    IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O →
      ∀ k, (∀ j < k, O j = 0) → d O k = opDerivationSmooth Q (O k))
include h hQ hadd hmem hcongr hlead

/-- **An observable whose differential is already shrunk**, for a differential `d` of the classical
observables with leading part `Q`. -/
theorem exists_sub_mem_observables {c c' : EuclideanSpace ℝ (Fin n)} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hsub : Metric.ball c r ⊆ Metric.ball c' r') {p q : ℤ} (hpq : p + 1 = q)
    (hsq : ∀ P, IsClassicalObservable (Metric.ball c' r') p P → d (d P) = 0)
    {O : Jet E} (hO : IsClassicalObservable (Metric.ball c' r') q O)
    (hdO : IsClassicalObservable (Metric.ball c r) (q + 1) (d O)) :
    ∃ H, IsClassicalObservable (Metric.ball c' r') p H ∧
      IsClassicalObservable (Metric.ball c r) q (O - d H) := by
  classical
  subst hpq
  set B := Metric.ball c r
  set B' := Metric.ball c' r'
  have hB : IsOpen B := Metric.isOpen_ball
  have hB' : IsOpen B' := Metric.isOpen_ball
  have hsub' : ∀ A A', d (A - A') = d A - d A' := fun A A' => by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  let Inv : ℕ → Jet E → Prop := fun m P => IsClassicalObservable B' p P ∧
    (∀ j, m ≤ j → P j = 0) ∧ ∀ j < m, (O - d P) j ∈ observableTerms E j B (p + 1)
  have hzero : Inv 0 0 :=
    ⟨isClassicalObservable_of_coeff fun _ => zero_mem _, fun _ _ => rfl, fun j hj => by omega⟩
  have hstep : ∀ m P, Inv m P → ∃ g, Inv (m + 1) (P + Pi.single m g) := by
    rintro m P ⟨hP, hP0, hlow⟩
    set G := O - d P with hG
    have hGobs : IsClassicalObservable B' (p + 1) G :=
      isClassicalObservable_of_coeff fun j => by
        simpa [hG] using sub_mem (hO.coeff j) ((hmem ⟨B', hB'⟩ p P hP).coeff j)
    let low : Jet E := fun j => if j < m then G j else 0
    have hlowB : IsClassicalObservable B (p + 1) low :=
      isClassicalObservable_of_coeff fun j => by
        by_cases hj : j < m
        · simpa [low, hj] using hlow j hj
        · simp [low, hj]
    have hhigh : IsClassicalObservable B' (p + 1) (G - low) :=
      isClassicalObservable_of_coeff fun j => by
        simpa using sub_mem (hGobs.coeff j) (observableTerms_mono hsub (hlowB.coeff j))
    have hdG : opDerivationSmooth Q (G m) ∈ observableTerms E m B (p + 1 + 1) := by
      have e : (G - low) m = G m := by simp [low]
      rw [← e, ← hlead ⟨B', hB'⟩ (p + 1) _ hhigh m fun j hj => by simp [low, hj], hsub', hG, hsub',
        hsq P hP, sub_zero]
      simpa using sub_mem (hdO.coeff m) ((hmem ⟨B, hB⟩ (p + 1) low hlowB).coeff m)
    obtain ⟨g, hg, hge⟩ := h.exists_sub_mem_observableTerms hQ.isFieldOperator hQ.apply_apply hr hr'
      hsub rfl (hGobs.coeff m) hdG
    have hsingle : IsClassicalObservable B' p (Pi.single m g : Jet E) :=
      isClassicalObservable_single hg
    have hbelow : ∀ j < m, (Pi.single m g : Jet E) j = 0 := fun j hj => Pi.single_eq_of_ne hj.ne g
    refine ⟨g, isClassicalObservable_of_coeff fun j => add_mem (hP.coeff j) (hsingle.coeff j),
      fun j hj => ?_, fun j hj => ?_⟩
    · simp [hP0 j (by omega), Pi.single_eq_of_ne (by omega : j ≠ m)]
    · rw [hadd, ← sub_sub, ← hG, Pi.sub_apply,
        hlead ⟨B', hB'⟩ p _ hsingle j fun i hi => hbelow i (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [hbelow j hj, map_zero, sub_zero]
        exact hlow j hj
      · rw [Pi.single_eq_same]
        exact hge
  choose g hg using hstep
  let seq : (m : ℕ) → {P // Inv m P} := fun m =>
    Nat.rec ⟨0, hzero⟩ (fun m P => ⟨_, hg m P.1 P.2⟩) m
  let H : Jet E := fun j => (seq (j + 1)).1 j
  have hseq : ∀ M j, j < M → (seq M).1 j = H j := by
    intro M j hj
    induction M with
    | zero => omega
    | succ M ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · show ((seq M).1 + Pi.single M (g M (seq M).1 (seq M).2) : Jet E) j = H j
        rw [Pi.add_apply, Pi.single_eq_of_ne hj.ne, add_zero, ih hj]
      · rfl
  have hH : IsClassicalObservable B' p H :=
    isClassicalObservable_of_coeff fun j => (seq (j + 1)).2.1.coeff j
  refine ⟨H, hH, isClassicalObservable_of_coeff fun j => ?_⟩
  rw [Pi.sub_apply, hcongr ⟨B', hB'⟩ p H (seq (j + 1)).1 hH (seq (j + 1)).2.1 j
    fun i hi => (hseq (j + 1) i (by omega)).symm]
  exact (seq (j + 1)).2.2.2 j (by omega)

/-- **The classical observables are locally constant on balls when the linear functionals are.** -/
theorem isLocallyConstantOnBalls {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet E} {one : Jet E} {mul : Jet E → Jet E → Jet E}
    (hF : F.IsAlgebraOfElements e
      (fun U p => {O | IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O}) one mul d) :
    F.IsLocallyConstantOnBalls := by
  intro c c' r r' hr hr' hsub
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro k m l o hkm hml hlo x y hx hxy
  subst hkm hml hlo
  have hel : ∀ U p a, IsClassicalObservable (U : Opens (EuclideanSpace ℝ (Fin n))) p (e U p a) :=
    fun U p a => (hF.range_eq U p).subset ⟨a, rfl⟩
  have hsq : ∀ P, IsClassicalObservable (Metric.ball c' r') k P → d (d P) = 0 := fun P hP => by
    obtain ⟨a, rfl⟩ := (hF.range_eq ⟨_, Metric.isOpen_ball⟩ k).superset hP
    rw [← hF.map_d, ← hF.map_d, ← CategoryTheory.ConcreteCategory.comp_apply,
      HomologicalComplex.d_comp_d]
    exact map_zero _
  have hdy : d (e _ _ y) = e _ _ (-x) := by
    rw [← hF.map_d, map_neg, eq_neg_of_add_eq_zero_right hxy, map_neg, hF.map_extend]
  obtain ⟨K, hK, hKB⟩ := h.exists_sub_mem_observables hQ hadd hmem hcongr hlead hr hr' hsub rfl hsq
    (hel _ _ y) (hdy ▸ hel _ _ (-x))
  obtain ⟨y', hy'⟩ := (hF.range_eq ⟨_, Metric.isOpen_ball⟩ k).superset hK
  obtain ⟨x', hx'⟩ := (hF.range_eq ⟨_, Metric.isOpen_ball⟩ (k + 1)).superset hKB
  refine ⟨x', y', hF.injective _ _ ?_, hF.injective _ _ ?_⟩
  · have hd : ∀ A A', d (A - A') = d A - d A' := fun A A' => by
      rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
    rw [hF.map_d, hx', hd, hsq K hK, sub_zero, hdy]
  · rw [map_add, hF.map_extend, hF.map_d, hx', hy', sub_add_cancel]

end IsConstantOnBalls

end BVTheory
