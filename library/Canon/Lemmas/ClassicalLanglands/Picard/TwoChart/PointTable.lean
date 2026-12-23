import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.PointClass
import Canon.Lemmas.ClassicalLanglands.Picard.TablePoints
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.InjectiveCosection

/-!
# The sum of disjoint points of a curve

Points of the overlap over any algebra are disjoint if finitely many functions have an invertible
matrix of values at them.  The bundle of the sum of these points has a canonical section, with the
table of the values at the points.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Cosection.exists_prod_ofSection`: the product of the
  ideals of finitely many points.
* `ClassicalLanglands.Picard.TwoChartCurve.exists_isDivisorSection_of_points`: the section.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

namespace Cosection

variable (C R) in
/-- The identity of the structure bundle. -/
def trivial : Cosection (Bundle.trivial C R) where
  map₀ := LinearMap.id
  map₁ := LinearMap.id
  map := LinearMap.id
  map_ι₀ _ := rfl
  map_ι₁ _ := rfl

variable [IsAlgClosed k]

/-- The functions that vanish at a point, as functions. -/
def ofSection (e : C.A₁ →ₐ[k] R) : Cosection (Bundle.ofSection C e) where
  map₀ := Submodule.subtype _
  map₁ := Submodule.subtype _
  map := Submodule.subtype _
  map_ι₀ _ := rfl
  map_ι₁ _ := rfl

theorem avoidsBoundary_ofSection (x : C.A →ₐ[k] R) :
    (ofSection (x.comp C.i₁)).AvoidsBoundary where
  sup₀ := by
    refine (congrArg (· ⊔ _) (Submodule.range_subtype _)).trans ((Ideal.eq_top_iff_one _).2
      (Submodule.mem_sup.2 ⟨1 - x (C.i₁ C.s) ⊗ₜ C.t, ?_, x (C.i₁ C.s) ⊗ₜ C.t,
        Ideal.mem_span_singleton'.2 ⟨x (C.i₁ C.s) ⊗ₜ 1, by simp⟩, sub_add_cancel _ _⟩))
    rw [sectionIdeal₀_comp, RingHom.mem_ker]
    simp [evalOverlap, ← map_mul, mul_comm, C.mul_eq_one]
  sup₁ := by
    refine (congrArg (· ⊔ _) (Submodule.range_subtype _)).trans ((Ideal.eq_top_iff_one _).2
      (Submodule.mem_sup.2 ⟨1 - x (C.i₀ C.t) ⊗ₜ C.s, ?_, x (C.i₀ C.t) ⊗ₜ C.s,
        Ideal.mem_span_singleton'.2 ⟨x (C.i₀ C.t) ⊗ₜ 1, by simp⟩, sub_add_cancel _ _⟩))
    rw [sectionIdeal₁_comp, RingHom.mem_ker]
    simp [evalOverlap, ← map_mul, C.mul_eq_one]

/-- **The product of the ideals of points** is a bundle with an injective map to the structure
bundle. -/
theorem exists_prod_ofSection {ι : Type*} (x : ι → C.A →ₐ[k] R) (S : Finset ι) :
    ∃ (N : C.Bundle R) (ψ : Cosection N), BundleClass.mk N =
      ∏ i ∈ S, BundleClass.mk (Bundle.ofSection C ((x i).comp C.i₁)) ∧ ψ.AvoidsBoundary ∧
        Function.Injective ψ.map ∧
          LinearMap.range ψ.map = ∏ i ∈ S, RingHom.ker (C.evalOverlap (x i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Bundle.trivial C R, trivial C R, rfl,
      ⟨(congrArg (· ⊔ _) LinearMap.range_id).trans (top_sup_eq _),
        (congrArg (· ⊔ _) LinearMap.range_id).trans (top_sup_eq _)⟩, Function.injective_id,
      LinearMap.range_id.trans Ideal.one_eq_top.symm⟩
  | insert i S hi h =>
    obtain ⟨N, ψ, hN, hψ, hinj, hr⟩ := h
    refine ⟨(Bundle.ofSection C ((x i).comp C.i₁)).tensor N, (ofSection _).tensor ψ, ?_,
      (avoidsBoundary_ofSection (x i)).tensor hψ,
      injective_dualDistrib (Submodule.injective_subtype _) hinj, ?_⟩
    · rw [Finset.prod_insert hi, ← hN]
      rfl
    · rw [Finset.prod_insert hi, ← hr, ← sectionIdeal_comp]
      exact (range_dualDistrib _ _).trans (congrArg (· * _) (Submodule.range_subtype _))

end Cosection

variable {ι : Type u} [Fintype ι] {b : ι → C.A} {x : ι → C.A →ₐ[k] R}

theorem evalOverlap_sum (x : C.A →ₐ[k] R) (c : ι → R) :
    C.evalOverlap x (∑ l, c l ⊗ₜ b l) = ∑ l, c l * x (b l) := by
  simp [evalOverlap]

variable [DecidableEq ι]

/-- Points at which some functions have an invertible matrix of values are disjoint. -/
theorem isCoprime_ker_evalOverlap (hx : IsUnit (Matrix.of fun i l ↦ x i (b l)).det) {i j : ι}
    (hij : i ≠ j) :
    IsCoprime (RingHom.ker (C.evalOverlap (x i))) (RingHom.ker (C.evalOverlap (x j))) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  set I := RingHom.ker (C.evalOverlap (x i)) ⊔ RingHom.ker (C.evalOverlap (x j))
  let q : R →+* (R ⊗[k] C.A) ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap R _)
  have hq (l : ι) (hl : RingHom.ker (C.evalOverlap (x l)) ≤ I) (a : C.A) :
      q (x l a) = Ideal.Quotient.mk I (1 ⊗ₜ a) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (hl (by simp [RingHom.mem_ker, evalOverlap]))
  have h0 : q (Matrix.of fun i l ↦ x i (b l)).det = 0 := by
    rw [RingHom.map_det]
    exact Matrix.det_zero_of_row_eq hij (funext fun l ↦
      (hq i le_sup_left _).trans (hq j le_sup_right _).symm)
  have h1 := hx.map q
  rw [h0, isUnit_zero_iff] at h1
  exact (Ideal.eq_top_iff_one I).2 (Ideal.Quotient.eq_zero_iff_mem.1 h1.symm)

/-- **The sum of disjoint points has a canonical section**, with the table of the values at the
points. -/
theorem exists_isDivisorSection_of_points [IsAlgClosed k] (x : ι → C.A →ₐ[k] R)
    (hx : IsUnit (Matrix.of fun i l ↦ x i (b l)).det) :
    ∃ (L : C.Bundle R) (c : L.M₀ × L.M₁) (h : L.IsDivisorSection c b),
      BundleClass.mk L = ∏ i, BundleClass.ofPoint C (.inl ((x i).comp C.i₁)) ∧
        h.table.IsAt x := by
  obtain ⟨N, ψ, hN, hψ, hi, hr⟩ := Cosection.exists_prod_ofSection x Finset.univ
  have hmem (y : R ⊗[k] C.A) : y ∈ LinearMap.range ψ.map ↔ ∀ i, C.evalOverlap (x i) y = 0 := by
    rw [hr, Ideal.prod_eq_iInf_of_pairwise_isCoprime fun i _ j _ h ↦ isCoprime_ker_evalOverlap hx h]
    simp [Submodule.mem_iInf, RingHom.mem_ker]
  let A := Matrix.of fun i l ↦ x i (b l)
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).2 hx
  have he (c : ι → R) (i : ι) : C.evalOverlap (x i) (∑ l, c l ⊗ₜ b l) = A.mulVec c i :=
    (evalOverlap_sum _ c).trans (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _)
  have hb : Function.Bijective (combination b (LinearMap.range ψ.map)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun y ↦ ?_⟩
    · rw [combination_apply, Ideal.Quotient.eq_zero_iff_mem, hmem] at hc
      exact Matrix.mulVec_injective_of_isUnit hA
        ((funext fun i ↦ (he c i).symm.trans (hc i)).trans (Matrix.mulVec_zero A).symm)
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hA fun i ↦ C.evalOverlap (x i) y
      refine ⟨c, ?_⟩
      rw [combination_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hmem]
      exact fun i ↦ by rw [map_sub, he, hc, sub_self]
  have h := hψ.isDivisorSection hi hb
  refine ⟨N.dual, _, h, ?_, hx, fun a i ↦ ?_⟩
  · rw [BundleClass.mk_dual, hN, ← Finset.prod_inv_distrib]
    rfl
  · have ha := h.table.relation_mem a
    rw [h.ideal_table, ψ.dual_ι₀] at ha
    have := (hmem _).1 ((range_eval ψ.map).le ha) i
    rw [CoordTable.relation, map_sub, evalOverlap_sum, sub_eq_zero] at this
    exact this.symm.trans (by simp [evalOverlap])

end ClassicalLanglands.Picard.TwoChartCurve
