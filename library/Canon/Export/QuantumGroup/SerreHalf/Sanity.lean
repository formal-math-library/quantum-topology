/-
Tests of the algebra presented by the quantum Serre relations.
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.GradedAlgebra.Basic
import Canon.Export.QuantumGroup.SerreHalf
import Canon.Lemmas.Export.QuantumGroup.LusztigFormRadical
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The negative half presented by the quantum Serre relations, tested

It has the universal property of the presentation; commuting generators for `a i j = 0`, the cubic
relation for `a i j = -1`; and for the type `A₂` the two generators are non-zero and do not
commute, as their images among the upper triangular three by three matrices show.

As in the source, the ideal of the relations is the radical of Lusztig's form, the algebra is graded
by the sums of indices, and it embeds in the quantum group by `θ_i ↦ E_i` and by `θ_i ↦ F_i`.
-/

namespace Export.SerreHalfSanity

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The quotient map is onto. -/
theorem mk_surjective : Function.Surjective (SerreHalf.mk C) :=
  RingQuot.mkAlgHom_surjective _ _

/-- The quotient map sends the free generators to the generators. -/
theorem mk_generator (i : I) :
    SerreHalf.mk C (FreeAlgebra.ι (RatFunc ℚ) i) = SerreHalf.theta C i :=
  rfl

/-- The free generators' quantum Serre elements go to zero under the quotient map. -/
theorem mk_qSerre {i j : I} (hij : i ≠ j) :
    SerreHalf.mk C (qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j)
      (FreeAlgebra.ι (RatFunc ℚ) i) (FreeAlgebra.ι (RatFunc ℚ) j)) = 0 := by
  rw [map_qSerre]
  exact Uq.qSerre_serreGen (k := RatFunc ℚ) (q := genericParameter ℚ) hij

/-- The generators satisfy the quantum Serre relations. -/
theorem qSerre_theta {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j) (SerreHalf.theta C i)
      (SerreHalf.theta C j) = 0 :=
  Uq.qSerre_serreGen (k := RatFunc ℚ) (q := genericParameter ℚ) hij

/-- The universal property: elements of an algebra that satisfy the quantum Serre relations are
the images of the generators under exactly one algebra map. -/
theorem existsUnique_lift {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B] (g : I → B)
    (hg : ∀ i j, i ≠ j → qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j)
      (g i) (g j) = 0) :
    ∃! f : SerreHalf C →ₐ[RatFunc ℚ] B, ∀ i, f (SerreHalf.theta C i) = g i := by
  let f : SerreHalf C →ₐ[RatFunc ℚ] B := RingQuot.liftAlgHom (RatFunc ℚ)
    ⟨FreeAlgebra.lift (RatFunc ℚ) g, fun x y ⟨i, j, hij, hx, hy⟩ => by
      rw [hx, hy, map_qSerre, map_zero, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact hg i j hij⟩
  have hf : ∀ i, f (SerreHalf.theta C i) = g i := fun i => by
    exact (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ _).trans
      (FreeAlgebra.lift_ι_apply g i)
  refine ⟨f, hf, fun f' hf' => ?_⟩
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  exact (hf' i).trans (hf i).symm

/-- Generators with `a i j = 0` commute. -/
theorem theta_commute {i j : I} (hij : i ≠ j) (h : C.cartan i j = 0) :
    SerreHalf.theta C i * SerreHalf.theta C j = SerreHalf.theta C j * SerreHalf.theta C i := by
  have hn : C.serreExp i j = 1 := by simp [CartanDatum.serreExp, h]
  have e := qSerre_theta C hij
  rw [hn, qSerre, Finset.sum_range_succ, Finset.sum_range_one, qBinomial_zero_right,
    qBinomial_self] at e
  simpa [← sub_eq_add_neg, sub_eq_zero] using e

/-- For `a i j = -1` the relation is `θ_i² θ_j - (q_i + q_i⁻¹) θ_i θ_j θ_i + θ_j θ_i² = 0`. -/
theorem theta_cubic {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) :
    SerreHalf.theta C i ^ 2 * SerreHalf.theta C j +
        (-((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          (((genericParameter ℚ ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
          (SerreHalf.theta C i * SerreHalf.theta C j * SerreHalf.theta C i) +
        SerreHalf.theta C j * SerreHalf.theta C i ^ 2 = 0 := by
  have hn : C.serreExp i j = 2 := by simp [CartanDatum.serreExp, h]
  have e := qSerre_theta C hij
  rw [hn, qSerre, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    qBinomial_zero_right, qBinomial_one_right, qBinomial_self, Nat.cast_ofNat, qInt_two] at e
  simpa [sub_eq_add_neg, neg_add_rev, add_comm] using e

/-- In type `A₂` the generators are non-zero and do not commute. -/
theorem theta_typeA_two :
    SerreHalf.theta (CartanDatum.typeA 2) 0 ≠ 0 ∧ SerreHalf.theta (CartanDatum.typeA 2) 1 ≠ 0 ∧
      SerreHalf.theta (CartanDatum.typeA 2) 0 * SerreHalf.theta (CartanDatum.typeA 2) 1 ≠
        SerreHalf.theta (CartanDatum.typeA 2) 1 * SerreHalf.theta (CartanDatum.typeA 2) 0 := by
  let g : Fin 2 → Matrix (Fin 3) (Fin 3) (RatFunc ℚ) :=
    fun i => Matrix.single i.castSucc i.succ 1
  have hg : ∀ i j : Fin 2, i ≠ j → qSerre (RatFunc ℚ)
      (genericParameter ℚ ^ (CartanDatum.typeA 2).d i) ((CartanDatum.typeA 2).serreExp i j)
      (g i) (g j) = 0 := by
    intro i j hij
    have hn : (CartanDatum.typeA 2).serreExp i j = 2 := by
      revert i j
      decide
    rw [hn, qSerre, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [g, pow_two]
  obtain ⟨f, hf, -⟩ := existsUnique_lift (CartanDatum.typeA 2) g hg
  have h01 : g 0 * g 1 ≠ g 1 * g 0 := fun h => by
    have := congrFun (congrFun h 0) 2
    simp [g] at this
  refine ⟨fun h => ?_, fun h => ?_, fun h => h01 ?_⟩
  · have h' := congrArg f h
    rw [hf, map_zero] at h'
    exact h01 (by rw [h', zero_mul, mul_zero])
  · have h' := congrArg f h
    rw [hf, map_zero] at h'
    exact h01 (by rw [h', zero_mul, mul_zero])
  · simpa only [map_mul, hf] using congrArg f h

/-- **The ideal of the relations is the radical of Lusztig's form.** -/
theorem mk_eq_zero_iff (x : FreeAlgebra (RatFunc ℚ) I) :
    SerreHalf.mk C x = 0 ↔ ∀ y, lusztigBilinearForm C x y = 0 :=
  (forall_lusztigBilinearForm_eq_zero_iff C x).symm

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- **The algebra embeds in the quantum group** by `θ_i ↦ E_i`. -/
theorem existsUnique_injective_E :
    ∃! f : SerreHalf C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R,
      Function.Injective f ∧ ∀ i, f (SerreHalf.theta C i) = Uq.E _ _ R i := by
  refine ⟨Uq.serreToE _ _ R, ⟨Uq.serreToE_injective _ _ R, Uq.serreToE_serreGen _ _ R⟩,
    fun f hf => ?_⟩
  refine (existsUnique_lift C (fun i => Uq.E _ _ R i) fun i j hij => Uq.qSerre_E hij).unique hf.2
    (Uq.serreToE_serreGen _ _ R)

/-- **The algebra embeds in the quantum group** by `θ_i ↦ F_i`. -/
theorem existsUnique_injective_F :
    ∃! f : SerreHalf C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R,
      Function.Injective f ∧ ∀ i, f (SerreHalf.theta C i) = Uq.F _ _ R i := by
  refine ⟨Uq.serreToF _ _ R, ⟨Uq.serreToF_injective _ _ R, Uq.serreToF_serreGen _ _ R⟩,
    fun f hf => ?_⟩
  refine (existsUnique_lift C (fun i => Uq.F _ _ R i) fun i j hij => Uq.qSerre_F hij).unique hf.2
    (Uq.serreToF_serreGen _ _ R)

/-- The span of the products of generators in which every `θ_i` occurs `ν i` times. -/
noncomputable def degreePart (ν : I →₀ ℕ) : Submodule (RatFunc ℚ) (SerreHalf C) :=
  Submodule.span _ {x | ∃ w : List I, (w.map fun i => Finsupp.single i 1).sum = ν ∧
    (w.map (SerreHalf.theta C)).prod = x}

theorem prod_mem_degreePart (w : List I) :
    (w.map (SerreHalf.theta C)).prod ∈ degreePart C (w.map fun i => Finsupp.single i 1).sum :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

theorem gradedMonoid_degreePart : SetLike.GradedMonoid (degreePart C) where
  one_mem := prod_mem_degreePart C []
  mul_mem ν μ x y hx hy := by
    have h : degreePart C ν * degreePart C μ ≤ degreePart C (ν + μ) := by
      rw [degreePart, degreePart, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, rfl, rfl⟩, _, ⟨w, rfl, rfl⟩, rfl⟩
      have h := prod_mem_degreePart C (v ++ w)
      rwa [List.map_append, List.map_append, List.sum_append, List.prod_append] at h
    exact h (Submodule.mul_mem_mul hx hy)

theorem theta_mem_degreePart (i : I) :
    SerreHalf.theta C i ∈ degreePart C (Finsupp.single i 1) := by
  have h := prod_mem_degreePart C [i]
  rwa [List.map_singleton, List.map_singleton, List.sum_singleton, List.prod_singleton] at h

/-- **The algebra is graded by the sums of indices**, with `θ_i` in degree `i`. -/
theorem nonempty_gradedAlgebra [DecidableEq I] : Nonempty (GradedAlgebra (degreePart C)) := by
  have := gradedMonoid_degreePart C
  let g : I → DirectSum (I →₀ ℕ) fun ν => degreePart C ν := fun i =>
    DirectSum.of (fun ν => degreePart C ν) _ ⟨SerreHalf.theta C i, theta_mem_degreePart C i⟩
  have hw : ∀ w : List I, (w.map g).prod = DirectSum.of (fun ν => degreePart C ν) _
      ⟨(w.map (SerreHalf.theta C)).prod, prod_mem_degreePart C w⟩ := fun w => by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, ih, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl rfl)
  have hg : ∀ i j, i ≠ j → qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j)
      (g i) (g j) = 0 := fun i j hij => by
    obtain ⟨x, hx⟩ : qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j) (g i) (g j) ∈
        LinearMap.range (DirectSum.lof (RatFunc ℚ) (I →₀ ℕ) (fun ν => degreePart C ν)
          (C.serreExp i j • Finsupp.single i 1 + Finsupp.single j 1)) := by
      refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_
      have e := hw (List.replicate (C.serreExp i j - l) i ++ j :: List.replicate l i)
      have hν : ((List.replicate (C.serreExp i j - l) i ++ j :: List.replicate l i).map
          fun i => (Finsupp.single i 1 : I →₀ ℕ)).sum =
            C.serreExp i j • Finsupp.single i 1 + Finsupp.single j 1 := by
        rw [List.map_append, List.map_cons, List.map_replicate, List.map_replicate,
          List.sum_append, List.sum_cons, List.sum_replicate, List.sum_replicate, add_left_comm,
          ← add_smul, Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hl), add_comm]
      rw [List.map_append, List.map_cons, List.map_replicate, List.map_replicate,
        List.prod_append, List.prod_cons, List.prod_replicate, List.prod_replicate,
        ← mul_assoc] at e
      rw [← hν, e]
      exact ⟨_, rfl⟩
    have h := congrArg (DirectSum.coeAlgHom (degreePart C)) hx
    have h0 := qSerre_theta C hij
    simp only [qSerre, map_sum, map_smul, map_mul, map_pow, DirectSum.lof_eq_of,
      DirectSum.coeAlgHom_of, g] at h h0
    rw [h0] at h
    rw [← hx, show x = 0 from Subtype.ext h, map_zero]
  obtain ⟨f, hf, -⟩ := existsUnique_lift C g hg
  refine ⟨GradedAlgebra.ofAlgHom _ f ?_ fun ν x => ?_⟩
  · refine (existsUnique_lift C _ fun i j => qSerre_theta C).unique (fun i => ?_) fun i => rfl
    rw [AlgHom.comp_apply, hf, DirectSum.coeAlgHom_of]
  · obtain ⟨x, hx⟩ := x
    refine Submodule.span_induction (p := fun x hx => f x =
      DirectSum.of (fun ν => degreePart C ν) ν ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨w, rfl, rfl⟩
      rw [map_list_prod, List.map_map, ← hw]
      exact congrArg (fun u => (w.map u).prod) (funext hf)
    · exact (map_zero f).trans (map_zero _).symm
    · intro x y hx hy h h'
      rw [map_add, h, h', ← map_add]
      rfl
    · intro c x hx h
      rw [map_smul, h, ← DirectSum.lof_eq_of (RatFunc ℚ), ← map_smul]
      rfl

end Export.SerreHalfSanity
