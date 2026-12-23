/-
The sl(2) reduction is the quotient map for the relations of the letter H.
-/
import Canon.Lemmas.Checks.SlTwoReduction.Cutting
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.LieSuper.SlTwoMultiplicative
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# The sl(2) reduction as a quotient map

The weight system `W` of `sl(2)` sends series of trivalent graphs to power series in `ℏ`.  It is the
quotient map for two relations: a circle counts as `3`, and a portion of a graph shaped like the
letter H is `2 ℏ` times the difference of two parallel and two crossed strands.

## Main definitions

* `Checks.SlTwoReduction.Reduces t g`: the map `g` respects the relations, with `t` for `2 ℏ`.
* `Checks.SlTwoReduction.relations R t`: the relations, for graphs with coefficients in an algebra.
* `Checks.SlTwoReduction.toSeries R`: a combination of graphs as a series.

## Main results

* `Checks.SlTwoReduction.reduces_slWeightSeries_two`: `W` respects the relations.
* `Checks.SlTwoReduction.exists_quotient_equiv`: the quotient by the relations is `ℂ⟦ℏ⟧`, and `W` is
  the quotient map.
* `Checks.SlTwoReduction.eq_slWeightSeries_two_smul`: the same for series of graphs, where maps are
  continuous.
-/

open Jacobi Jacobi.Diagram

open scoped TensorProduct

noncomputable section

namespace Checks.SlTwoReduction

section General

variable {R : Type*} [CommRing R]

/-- The graph closed up has the vertices of both parts. -/
theorem fill_mem_trivalentPart {L : Type*} [Fintype L] [DecidableEq L] (δ : R) {i j : ℕ}
    {x y : Space R L} (hx : x ∈ Space.trivalentPart R L i) (hy : y ∈ Space.trivalentPart R L j) :
    fill R δ x y ∈ Space.trivalentPart R Empty (i + j) := by
  have h := Submodule.apply_mem_map₂ (fill R δ) hx hy
  rw [Space.trivalentPart, Space.trivalentPart, Submodule.map₂_span_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨E, rfl⟩, _, ⟨T, rfl⟩, rfl⟩
  change fill R δ (Space.of R i E) (Space.of R j T) ∈ _
  rw [← Diagram.cls_fin, ← Diagram.cls_fin, fill_cls_cls]
  refine Submodule.smul_mem _ _ ?_
  convert Space.cls_mem_trivalentPart R _ using 2
  simp

/-- The part with `k` vertices of a combination of graphs closed up by a portion with `j`
vertices. -/
theorem vertexProj_fill {L : Type*} [Fintype L] [DecidableEq L] (δ : R) (k : ℕ) {j : ℕ}
    (x : Space R L) {y : Space R L} (hy : y ∈ Space.trivalentPart R L j) :
    Space.vertexProj R Empty k (fill R δ x y) =
      if j ≤ k then fill R δ (Space.vertexProj R L (k - j) x) y else 0 := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => split_ifs at hx hx' ⊢ <;> simp [hx, hx']
  | hsmul r x hx => split_ifs at hx ⊢ <;> simp [hx]
  | hof n E =>
    have h := fill_mem_trivalentPart δ (Space.of_mem_trivalentPart R n E) hy
    rw [Space.vertexProj_of]
    split_ifs with hj hn
    · exact Space.vertexProj_of_mem R _ ((by omega : n + j = k) ▸ h)
    · rw [map_zero, LinearMap.zero_apply]
      exact Space.vertexProj_of_mem_ne R (by omega) h
    · exact Space.vertexProj_of_mem_ne R (by omega) h

/-- A linear map on combinations of trivalent graphs **respects the relations**: a circle counts as
`3`, and a portion shaped like the letter H is `t` times the difference of two parallel strands and
two crossed strands. -/
def Reduces {A M : Type*} [CommRing A] [AddCommGroup M] [Module R M] [Module A M] (t : A)
    (g : Space R Empty →ₗ[R] M) : Prop :=
  ∀ x, g (fill R 3 x (letterH.cls R)) =
    t • (g (fill R 3 x (parallel.cls R)) - g (fill R 3 x (crossed.cls R)))

/-- **The relations reduce every graph to the empty one**: a map that respects them is known when it
is known on the empty graph. -/
theorem Reduces.eq_smul {A M : Type*} [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] {t : A} {w : Space R Empty →ₗ[R] A}
    {g : Space R Empty →ₗ[R] M} (hw : Reduces t w) (hw1 : w 1 = 1) (hg : Reduces t g)
    (z : Space R Empty) : g z = w z • g 1 := by
  have key : ∀ n, ∀ z ∈ Space.trivalentPart R Empty n, g z = w z • g 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_smul]
    | smul r x _ hx => rw [map_smul, map_smul, hx, smul_assoc]
    | mem z hz =>
      obtain ⟨D, rfl⟩ := hz
      obtain rfl | hn := n.eq_zero_or_pos
      · have hD : D = Diagram.nil (Fin 0) Empty := by
          ext x
          exact isEmptyElim x
        rw [hD, ← Diagram.cls_fin, ← Space.one_def, hw1, one_smul]
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        obtain ⟨m, E, ε, hm, hD⟩ := exists_fill_letterH R D
        rw [Fintype.card_fin] at hm
        have hE : ∀ T : Diagram Empty (Fin 4), g (fill R 3 (E.cls R) (T.cls R)) =
            w (fill R 3 (E.cls R) (T.cls R)) • g 1 := fun T => by
          refine ih m (by omega) _ ?_
          have h := fill_mem_trivalentPart (3 : R) (Space.cls_mem_trivalentPart R E)
            (Space.cls_mem_trivalentPart R T)
          rwa [Fintype.card_fin, Fintype.card_eq_zero, add_zero] at h
        rw [← Diagram.cls_fin, hD 3, map_zsmul, map_zsmul, hg, hw, hE, hE, ← sub_smul, smul_smul,
          smul_eq_mul, smul_assoc]
  induction z using Space.induction_on with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
  | hsmul r x hx => rw [map_smul, map_smul, hx, smul_assoc]
  | hof n D => exact key n _ (Space.of_mem_trivalentPart R n D)

/-- The relations between combinations of graphs with coefficients in `A`: a circle counts as `3`,
and the letter H is `t` times the difference of two parallel and two crossed strands. -/
def relations (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A] (t : A) :
    Submodule A (A ⊗[R] Space R Empty) :=
  Submodule.span A (Set.range fun x => 1 ⊗ₜ fill R 3 x (letterH.cls R) -
    t • 1 ⊗ₜ (fill R 3 x (parallel.cls R) - fill R 3 x (crossed.cls R)))

/-- A map that respects the relations and is `1` on the empty graph is the quotient map. -/
theorem Reduces.exists_quotient_equiv {A : Type*} [CommRing A] [Algebra R A] {t : A}
    {w : Space R Empty →ₗ[R] A} (hw : Reduces t w) (hw1 : w 1 = 1) :
    ∃ e : ((A ⊗[R] Space R Empty) ⧸ relations R t) ≃ₗ[A] A,
      ∀ z, e (Submodule.Quotient.mk (1 ⊗ₜ z)) = w z := by
  let N := relations R t
  obtain ⟨f, hf⟩ : ∃ f : ((A ⊗[R] Space R Empty) ⧸ N) →ₗ[A] A,
      ∀ y, f (N.mkQ y) = w.liftBaseChange A y := by
    refine ⟨N.liftQ (w.liftBaseChange A) (Submodule.span_le.2 ?_), fun y => rfl⟩
    rintro _ ⟨x, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
      LinearMap.liftBaseChange_tmul, one_smul]
    exact sub_eq_zero.2 (hw x)
  let g : Space R Empty →ₗ[R] (A ⊗[R] Space R Empty) ⧸ N :=
    (N.mkQ.restrictScalars R).comp (TensorProduct.mk R A _ 1)
  have hg : Reduces t g := fun x => by
    have h := (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨x, rfl⟩)
    rw [← map_sub]
    exact sub_eq_zero.1 h
  refine ⟨LinearEquiv.ofLinearMap f (LinearMap.toSpanSingleton _ _ (g 1)) ?_ ?_, fun z => ?_⟩
  · refine LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul]
    exact (hf _).trans ((LinearMap.liftBaseChange_tmul _ _ _ _).trans (by rw [hw1, one_smul]; rfl))
  · refine LinearMap.ext fun q => ?_
    obtain ⟨y, rfl⟩ := N.mkQ_surjective q
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' h h' => simp only [map_add, h, h']
    | tmul a z =>
      rw [LinearMap.comp_apply, hf, LinearMap.liftBaseChange_tmul, LinearMap.toSpanSingleton_apply,
        smul_assoc, ← hw.eq_smul hw1 hg z, LinearMap.id_apply]
      refine (map_smul N.mkQ a _).symm.trans (congrArg _ ?_)
      rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · exact (hf _).trans ((LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _))

variable (R) in
/-- A combination of trivalent graphs as a series: the term of degree `d` is the part with `2 d`
vertices. -/
def toSeries : Space R Empty →ₗ[R] Space.Completed R where
  toFun z := GradedCompletion.mk _ fun d =>
    ⟨Space.vertexProj R Empty (2 * d) z, Space.vertexProj_mem R (2 * d) z⟩
  map_add' x y := GradedCompletion.ext fun d => by
    simp only [map_add, GradedCompletion.component_mk]
  map_smul' r x := GradedCompletion.ext fun d => by
    simp only [map_smul, GradedCompletion.component_mk, RingHom.id_apply]

/-- The terms of a combination of graphs. -/
theorem component_toSeries (z : Space R Empty) (d : ℕ) :
    GradedCompletion.component (Space.degreePart R) d (toSeries R z) =
      Space.vertexProj R Empty (2 * d) z :=
  GradedCompletion.component_mk _ d

/-- The empty graph as a series. -/
theorem toSeries_one : toSeries R 1 = 1 := GradedCompletion.ext fun d => by
  rw [component_toSeries, GradedCompletion.component_one]
  split_ifs with h
  · exact Space.vertexProj_of_mem R _ (h ▸ Space.one_mem_trivalentPart R)
  · exact Space.vertexProj_of_mem_ne R (by omega) (Space.one_mem_trivalentPart R)

end General

open PowerSeries

/-- **The sl(2) reduction respects the relations**, with `2 ℏ` for the letter H. -/
theorem reduces_slWeightSeries_two :
    Reduces (2 * X : ℂ⟦X⟧) ((slWeightSeries ℂ 2).comp (toSeries ℂ)) := by
  have hT : ∀ T : Diagram Empty (Fin 4), T.cls ℂ ∈ Space.trivalentPart ℂ (Fin 4) 0 := fun T => by
    simpa using Space.cls_mem_trivalentPart ℂ T
  have hH : letterH.cls ℂ ∈ Space.trivalentPart ℂ (Fin 4) 2 := by
    simpa using Space.cls_mem_trivalentPart ℂ letterH
  intro x
  ext d
  rw [smul_eq_mul, mul_comm (2 : ℂ⟦X⟧), mul_assoc, two_mul]
  simp only [LinearMap.comp_apply]
  rw [coeff_slWeightSeries_two, component_toSeries, vertexProj_fill _ _ _ hH]
  cases d with
  | zero => simp
  | succ d =>
    rw [if_pos (by omega), epsilonWeight_fill_letterH, coeff_succ_X_mul, map_add, map_sub,
      coeff_slWeightSeries_two, coeff_slWeightSeries_two, component_toSeries, component_toSeries,
      vertexProj_fill _ _ _ (hT _), vertexProj_fill _ _ _ (hT _), if_pos (Nat.zero_le _),
      if_pos (Nat.zero_le _), Nat.sub_zero, show 2 * (d + 1) - 2 = 2 * d by omega]
    ring

/-- The sl(2) reduction of the empty graph is `1`. -/
theorem slWeightSeries_two_toSeries_one : slWeightSeries ℂ 2 (toSeries ℂ 1) = 1 := by
  rw [toSeries_one, slWeightSeries_two_one]

/-- **The sl(2) reduction is the quotient map**: the quotient by the relations is the ring of power
series in `ℏ`, and the class of a graph is its reduction. -/
theorem exists_quotient_equiv :
    ∃ e : ((ℂ⟦X⟧ ⊗[ℂ] Space ℂ Empty) ⧸ relations ℂ (2 * X : ℂ⟦X⟧)) ≃ₗ[ℂ⟦X⟧] ℂ⟦X⟧,
      ∀ z, e (Submodule.Quotient.mk (1 ⊗ₜ z)) = slWeightSeries ℂ 2 (toSeries ℂ z) :=
  reduces_slWeightSeries_two.exists_quotient_equiv slWeightSeries_two_toSeries_one

/-- The sl(2) reduction is continuous: it sends the terms of degree at least `n` to multiples of
`ℏ ^ n`. -/
theorem X_pow_dvd_slWeightSeries_two {n : ℕ} {x : Space.Completed ℂ}
    (hx : x ∈ GradedCompletion.degreeGE (Space.degreePart ℂ) n) :
    (X : ℂ⟦X⟧) ^ n ∣ slWeightSeries ℂ 2 x :=
  X_pow_dvd_iff.2 fun d hd => by
    rw [coeff_slWeightSeries_two, GradedCompletion.mem_degreeGE.1 hx d hd, map_zero, mul_zero]

/-- **The sl(2) reduction of series is the quotient map**: a continuous map that respects the
relations is a multiple of it. -/
theorem eq_slWeightSeries_two_smul {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℂ⟦X⟧ M]
    [IsScalarTower ℂ ℂ⟦X⟧ M] [IsHausdorff (Ideal.span {(X : ℂ⟦X⟧)}) M]
    {g : Space.Completed ℂ →ₗ[ℂ] M}
    (hg : ∀ n, ∀ x ∈ GradedCompletion.degreeGE (Space.degreePart ℂ) n,
      g x ∈ (Ideal.span {(X : ℂ⟦X⟧)} ^ n • ⊤ : Submodule ℂ⟦X⟧ M))
    (h : Reduces (2 * X : ℂ⟦X⟧) (g.comp (toSeries ℂ))) (x : Space.Completed ℂ) :
    g x = slWeightSeries ℂ 2 x • g 1 := by
  refine sub_eq_zero.1 (IsHausdorff.haus ‹_› _ fun n => SModEq.zero.2 ?_)
  let z := ∑ d ∈ Finset.range n, GradedCompletion.component (Space.degreePart ℂ) d x
  have hz : x - toSeries ℂ z ∈ GradedCompletion.degreeGE (Space.degreePart ℂ) n := by
    refine GradedCompletion.mem_degreeGE.2 fun d hd => ?_
    rw [map_sub, component_toSeries, map_sum, Finset.sum_eq_single_of_mem d (Finset.mem_range.2 hd)
      fun e _ he => Space.vertexProj_of_mem_ne ℂ (by omega) (GradedCompletion.component_mem e x),
      Space.vertexProj_of_mem ℂ _ (GradedCompletion.component_mem d x), sub_self]
  have key := reduces_slWeightSeries_two.eq_smul slWeightSeries_two_toSeries_one h z
  simp only [LinearMap.comp_apply, toSeries_one] at key
  have hx : g x - slWeightSeries ℂ 2 x • g 1 =
      g (x - toSeries ℂ z) - slWeightSeries ℂ 2 (x - toSeries ℂ z) • g 1 := by
    rw [map_sub, map_sub, sub_smul, key]
    abel
  rw [hx]
  refine sub_mem (hg n _ hz) (Submodule.smul_mem_smul ?_ trivial)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact X_pow_dvd_slWeightSeries_two hz

end Checks.SlTwoReduction

end
