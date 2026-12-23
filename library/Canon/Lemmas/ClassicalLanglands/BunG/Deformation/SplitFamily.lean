/-
Split first-order lifts of families of torsors on a two-chart curve.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.AdjointRows
import Canon.Lemmas.AffineGroup.TorsorLifting.SplitForms
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Classification
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Split first-order lifts

For a torsor `T` on a two-chart curve over `k` and a space `M` the split lift over `k ⊕ M` is the
base change of `T`.  In it the adjoint forms with values in the kernels are `M ⊗` the sections of
the adjoint bundle on the charts, and their Čech difference is that of the bundle.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.SplitLift`: the split lift, unique up to isomorphism.
* `ClassicalLanglands.BunG.TwoChartTorsor.SplitLift.formClass`: the class in
  `M ⊗ coker (cech c' 0)` of a form on the overlap.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_splitLift`.
* `ClassicalLanglands.BunG.TwoChartTorsor.SplitLift.formClass_eq_zero_iff`: the forms of class
  zero are the Čech differences.
-/

noncomputable section

open HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {n : ℕ}
  (b : Module.Basis (Fin n) k (PointDerivation k H)) {a : Fin n → Fin n → H}
  (ha : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ a i j)

/-- The adjoint forms of a torsor as the sections of its adjoint bundle. -/
def adjointRowsEquiv (T : AffineTorsor k H B) :
    T.rows (fun i l ↦ antipode k (a l i)) ≃ₗ[k] adjointForms T.coaction ⊤ :=
  RightComodule.IsAlgebraCoaction.IsTorsor.adjointFormsEquivEquivariantRows b T.isTorsor ha

/-- The forms of sections are natural. -/
theorem Hom.mapForms_adjointRowsEquiv {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B}
    {T' : AffineTorsor k H B'} (g : Hom ψ T T') (v : T.rows (fun i l ↦ antipode k (a l i))) :
    g.mapForms (I := ⊤) (J := ⊤) (fun _ _ ↦ trivial) (T.adjointRowsEquiv b ha v) =
      T'.adjointRowsEquiv b ha (g.mapRows v) :=
  Subtype.ext (RightComodule.comp_formOfRow b g.toAlgHom _)

end HopfAlgebra.AffineTorsor

namespace LinearMap

variable {k : Type u} [Field k] {N P : Type u} [AddCommGroup N] [Module k N] [AddCommGroup P]
  [Module k P]

/-- The kernel of the tensored projection to a cokernel is the range of the tensored map. -/
theorem lTensor_mkQ_range_eq_zero_iff (f : N →ₗ[k] P) (M : Type u) [AddCommGroup M] [Module k M]
    (t : M ⊗[k] P) : (LinearMap.range f).mkQ.lTensor M t = 0 ↔ ∃ u, f.lTensor M u = t :=
  _root_.lTensor_exact M f.exact_map_mkQ_range (Submodule.mkQ_surjective _) t

end LinearMap

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]

/-- The inclusion of `M` into the functions on a chart over `k ⊕ M`. -/
def chartInr (A : Type u) [CommRing A] [Algebra k A] : M →ₗ[k] TrivSqZeroExt k M ⊗[k] A :=
  (TensorProduct.mk k (TrivSqZeroExt k M) A).flip 1 ∘ₗ TrivSqZeroExt.inrHom k M

omit [Module kᵐᵒᵖ M] [IsCentralScalar k M] in
/-- The values of `chartInr`. -/
@[simp]
theorem chartInr_apply (A : Type u) [CommRing A] [Algebra k A] (m : M) :
    chartInr (k := k) M A m = TrivSqZeroExt.inr m ⊗ₜ 1 :=
  rfl

/-- The inclusion of `M` vanishes on the closed fibre. -/
theorem map_fst_chartInr (A : Type u) [CommRing A] [Algebra k A] (m : M) :
    Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k M) (AlgHom.id k A)
      (chartInr (k := k) M A m) = 0 := by
  simp

/-- The square of the kernel of `k ⊕ M → k` vanishes. -/
theorem ker_fstHom_sq : RingHom.ker (TrivSqZeroExt.fstHom k k M).toRingHom ^ 2 = ⊥ :=
  TrivSqZeroExt.kerIdeal_sq k M

/-- A split lift over `k ⊕ M`: a lift with a section. -/
structure SplitLift (T : TwoChartTorsor H C k) where
  /-- The lift. -/
  obj : TwoChartTorsor H C (TrivSqZeroExt k M)
  /-- The base change map. -/
  incl : Hom (Algebra.ofId k (TrivSqZeroExt k M)) T obj
  /-- The map to the closed fibre. -/
  proj : Hom (TrivSqZeroExt.fstHom k k M) obj T
  proj_incl₀ : ∀ a, proj.map₀ (incl.map₀ a) = a
  proj_incl₁ : ∀ a, proj.map₁ (incl.map₁ a) = a
  proj_incl : ∀ a, proj.map (incl.map a) = a

/-- Split lifts exist. -/
theorem exists_splitLift (T : TwoChartTorsor H C k) : Nonempty (SplitLift M T) := by
  obtain ⟨E, ⟨c⟩⟩ := T.exists_hom (Algebra.ofId k (TrivSqZeroExt k M))
  obtain ⟨q, ⟨h₀, h₁, h⟩, -⟩ := c.existsUnique_factor (χ := TrivSqZeroExt.fstHom k k M)
    (χ' := AlgHom.id k k) (fun r ↦ ((TrivSqZeroExt.fstHom k k M).commutes r).symm) (Hom.id T)
  exact ⟨⟨E, c, q, DFunLike.congr_fun h₀, DFunLike.congr_fun h₁, DFunLike.congr_fun h⟩⟩

variable {M}

omit [Module kᵐᵒᵖ M] [IsCentralScalar k M] in
/-- The untwisted Čech map is the difference of the restrictions. -/
theorem lTensor_cech_zero {T : TwoChartTorsor H C k} {n : ℕ} {c : Fin n → Fin n → H}
    (u : M ⊗[k] (T.P₀.rows c × T.P₁.rows c)) :
    (T.cech c 0).lTensor M u =
      T.ι₀.mapRows.lTensor M ((LinearMap.fst k _ _).lTensor M u) -
        T.ι₁.mapRows.lTensor M ((LinearMap.snd k _ _).lTensor M u) := by
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, ← LinearMap.sub_apply,
    ← LinearMap.lTensor_sub]
  refine congrArg (fun l ↦ LinearMap.lTensor M l u) (LinearMap.ext fun v ↦ ?_)
  show T.ι₀.mapRows v.1 - _ • T.ι₁.mapRows v.2 = _
  rw [zpow_zero, Units.val_one, one_smul]
  rfl

/-- The forms in the kernel of a split lift on one chart. -/
theorem bijective_splitForms_chart [Module.Finite k M] {A : Type u} [CommRing A] [Algebra k A]
    {T₀ : AffineTorsor k H (k ⊗[k] A)} {E₀ : AffineTorsor k H (TrivSqZeroExt k M ⊗[k] A)}
    (c : AffineTorsor.Hom
      (Algebra.TensorProduct.map (Algebra.ofId k (TrivSqZeroExt k M)) (AlgHom.id k A)) T₀ E₀)
    (q : AffineTorsor.Hom
      (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k M) (AlgHom.id k A)) E₀ T₀)
    (hqc : ∀ a, q.toAlgHom (c.toAlgHom a) = a) :
    Function.Bijective (c.splitForms q (chartInr M A) (map_fst_chartInr M A)) := by
  classical
  let b := Module.finBasis k M
  refine AffineTorsor.Hom.bijective_splitForms (q := q) (ν := chartInr M A)
    (hν := map_fst_chartInr M A) c hqc b
    (fun i ↦ (b.coord i ∘ₗ TrivSqZeroExt.sndHom k M).rTensor A) (fun i y x ↦ ?_)
    (fun i j ↦ ?_) fun x ↦ ?_
  · induction x with
    | zero => simp
    | add x x' hx hx' => simp only [mul_add, map_add, hx, hx']
    | tmul r a =>
      induction y with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, add_mul, hy, hy']
      | tmul s a' =>
        simp [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul, Algebra.ofId_apply]
  · rw [chartInr_apply, LinearMap.rTensor_tmul]
    by_cases h : i = j
    · simp [h, Algebra.TensorProduct.one_def]
    · simp [h]
  · induction x with
    | zero => simp
    | add x x' hx hx' =>
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      rw [add_add_add_comm, ← hx, ← hx']
    | tmul r a =>
      simp only [Algebra.TensorProduct.map_tmul, TrivSqZeroExt.fstHom_apply, AlgHom.id_apply,
        LinearMap.rTensor_tmul, chartInr_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        ← sum_tmul, ← add_tmul, LinearMap.comp_apply, Algebra.ofId_apply]
      refine congrArg (· ⊗ₜ[k] a) ?_
      have hr := b.sum_repr r.snd
      conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r, ← hr, TrivSqZeroExt.inr_sum]
      simp [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inr_mul_inl]

namespace SplitLift

variable {T : TwoChartTorsor H C k} [Algebra.FiniteType k H] {n : ℕ}
  (b : Module.Basis (Fin n) k (PointDerivation k H)) {a : Fin n → Fin n → H}
  (ha : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ a i j) (S : SplitLift M T)

/-- The forms on the first chart of sections of the adjoint bundle. -/
def rowForms₀ : M ⊗[k] T.P₀.rows (fun i l ↦ antipode k (a l i)) →ₗ[k]
    adjointForms S.obj.P₀.coaction S.proj.hom₀.ker :=
  S.incl.hom₀.splitForms S.proj.hom₀ (chartInr M C.A₀) (map_fst_chartInr M C.A₀) ∘ₗ
    (T.P₀.adjointRowsEquiv b ha).toLinearMap.lTensor M

/-- The forms on the second chart of sections of the adjoint bundle. -/
def rowForms₁ : M ⊗[k] T.P₁.rows (fun i l ↦ antipode k (a l i)) →ₗ[k]
    adjointForms S.obj.P₁.coaction S.proj.hom₁.ker :=
  S.incl.hom₁.splitForms S.proj.hom₁ (chartInr M C.A₁) (map_fst_chartInr M C.A₁) ∘ₗ
    (T.P₁.adjointRowsEquiv b ha).toLinearMap.lTensor M

/-- The forms on the overlap of sections of the adjoint bundle. -/
def rowForms : M ⊗[k] T.P.rows (fun i l ↦ antipode k (a l i)) →ₗ[k]
    adjointForms S.obj.P.coaction S.proj.homOverlap.ker :=
  S.incl.homOverlap.splitForms S.proj.homOverlap (chartInr M C.A) (map_fst_chartInr M C.A) ∘ₗ
    (T.P.adjointRowsEquiv b ha).toLinearMap.lTensor M

/-- Every form on the first chart comes from exactly one tensor of sections. -/
theorem bijective_rowForms₀ [Module.Finite k M] : Function.Bijective (S.rowForms₀ b ha) :=
  (bijective_splitForms_chart S.incl.hom₀ S.proj.hom₀ S.proj_incl₀).comp
    (LinearEquiv.lTensor M (T.P₀.adjointRowsEquiv b ha)).bijective

/-- Every form on the second chart comes from exactly one tensor of sections. -/
theorem bijective_rowForms₁ [Module.Finite k M] : Function.Bijective (S.rowForms₁ b ha) :=
  (bijective_splitForms_chart S.incl.hom₁ S.proj.hom₁ S.proj_incl₁).comp
    (LinearEquiv.lTensor M (T.P₁.adjointRowsEquiv b ha)).bijective

/-- Every form on the overlap comes from exactly one tensor of sections. -/
theorem bijective_rowForms [Module.Finite k M] : Function.Bijective (S.rowForms b ha) :=
  (bijective_splitForms_chart S.incl.homOverlap S.proj.homOverlap S.proj_incl).comp
    (LinearEquiv.lTensor M (T.P.adjointRowsEquiv b ha)).bijective

/-- Restriction of forms from the first chart is that of sections. -/
theorem mapForms_rowForms₀ (t : M ⊗[k] T.P₀.rows (fun i l ↦ antipode k (a l i))) :
    S.obj.ι₀.mapForms S.proj.ι₀_mem_ker (S.rowForms₀ b ha t) =
      S.rowForms b ha (T.ι₀.mapRows.lTensor M t) := by
  induction t with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m v =>
    refine Subtype.ext (LinearMap.ext fun h ↦ ?_)
    show S.obj.ι₀.toAlgHom (algebraMap _ S.obj.P₀.A (chartInr M C.A₀ m) *
        S.incl.map₀ ((T.P₀.adjointRowsEquiv b ha v).1 h)) =
      algebraMap _ S.obj.P.A (chartInr M C.A m) *
        S.incl.map ((T.P.adjointRowsEquiv b ha (T.ι₀.mapRows v)).1 h)
    rw [map_mul, S.obj.ι₀.map_algebraMap, ← S.incl.map_ι₀,
      ← T.ι₀.mapForms_adjointRowsEquiv b ha v]
    congr 2
    simp [TwoChartCurve.res₀]

/-- Restriction of forms from the second chart is that of sections. -/
theorem mapForms_rowForms₁ (t : M ⊗[k] T.P₁.rows (fun i l ↦ antipode k (a l i))) :
    S.obj.ι₁.mapForms S.proj.ι₁_mem_ker (S.rowForms₁ b ha t) =
      S.rowForms b ha (T.ι₁.mapRows.lTensor M t) := by
  induction t with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m v =>
    refine Subtype.ext (LinearMap.ext fun h ↦ ?_)
    show S.obj.ι₁.toAlgHom (algebraMap _ S.obj.P₁.A (chartInr M C.A₁ m) *
        S.incl.map₁ ((T.P₁.adjointRowsEquiv b ha v).1 h)) =
      algebraMap _ S.obj.P.A (chartInr M C.A m) *
        S.incl.map ((T.P.adjointRowsEquiv b ha (T.ι₁.mapRows v)).1 h)
    rw [map_mul, S.obj.ι₁.map_algebraMap, ← S.incl.map_ι₁,
      ← T.ι₁.mapForms_adjointRowsEquiv b ha v]
    congr 2
    simp [TwoChartCurve.res₁]

/-- The Čech difference of forms is that of the adjoint bundle. -/
theorem formsCech_rowForms (t₀ : M ⊗[k] T.P₀.rows (fun i l ↦ antipode k (a l i)))
    (t₁ : M ⊗[k] T.P₁.rows (fun i l ↦ antipode k (a l i))) :
    S.proj.formsCech (S.rowForms₀ b ha t₀, S.rowForms₁ b ha t₁) =
      S.rowForms b ha (T.ι₀.mapRows.lTensor M t₀ - T.ι₁.mapRows.lTensor M t₁) :=
  (congrArg₂ (· - ·) (S.mapForms_rowForms₀ b ha t₀) (S.mapForms_rowForms₁ b ha t₁)).trans
    (map_sub (S.rowForms b ha) _ _).symm

variable [Module.Finite k M]

/-- The class in `M ⊗ coker (cech c' 0)` of a form on the overlap. -/
def formClass : adjointForms S.obj.P.coaction S.proj.homOverlap.ker →ₗ[k]
    M ⊗[k] (T.P.rows (fun i l ↦ antipode k (a l i)) ⧸
      LinearMap.range (T.cech (fun i l ↦ antipode k (a l i)) 0)) :=
  (LinearMap.range (T.cech (fun i l ↦ antipode k (a l i)) 0)).mkQ.lTensor M ∘ₗ
    (LinearEquiv.ofBijective (S.rowForms b ha) (S.bijective_rowForms b ha)).symm.toLinearMap

/-- The class of the form of a tensor of sections. -/
theorem formClass_rowForms (t : M ⊗[k] T.P.rows (fun i l ↦ antipode k (a l i))) :
    S.formClass b ha (S.rowForms b ha t) =
      (LinearMap.range (T.cech (fun i l ↦ antipode k (a l i)) 0)).mkQ.lTensor M t :=
  congrArg ((LinearMap.range (T.cech (fun i l ↦ antipode k (a l i)) 0)).mkQ.lTensor M)
    ((LinearEquiv.ofBijective (S.rowForms b ha) (S.bijective_rowForms b ha)).symm_apply_apply t)

/-- Every element is the class of a form. -/
theorem formClass_surjective : Function.Surjective (S.formClass b ha) := fun y ↦ by
  obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective M (Submodule.mkQ_surjective _) y
  exact ⟨_, S.formClass_rowForms b ha t⟩

/-- A form is a Čech difference when its tensor of sections is one. -/
theorem rowForms_mem_range_formsCech_iff (t : M ⊗[k] T.P.rows (fun i l ↦ antipode k (a l i))) :
    S.rowForms b ha t ∈ LinearMap.range S.proj.formsCech ↔
      ∃ u, (T.cech (fun i l ↦ antipode k (a l i)) 0).lTensor M u = t := by
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨(S.rowForms₀ b ha ((LinearMap.fst k _ _).lTensor M u),
    S.rowForms₁ b ha ((LinearMap.snd k _ _).lTensor M u)),
    (S.formsCech_rowForms b ha _ _).trans
      (congrArg (S.rowForms b ha) ((lTensor_cech_zero u).symm.trans hu))⟩⟩
  rintro ⟨⟨ε₀, ε₁⟩, h⟩
  obtain ⟨t₀, rfl⟩ := (S.bijective_rowForms₀ b ha).2 ε₀
  obtain ⟨t₁, rfl⟩ := (S.bijective_rowForms₁ b ha).2 ε₁
  refine ⟨(LinearMap.inl k _ _).lTensor M t₀ + (LinearMap.inr k _ _).lTensor M t₁, ?_⟩
  refine Eq.trans ?_ ((S.bijective_rowForms b ha).1
    ((S.formsCech_rowForms b ha t₀ t₁).symm.trans h))
  rw [lTensor_cech_zero]
  simp [map_add, ← LinearMap.lTensor_comp_apply]

/-- The forms of class zero are the Čech differences. -/
theorem formClass_eq_zero_iff (δ : adjointForms S.obj.P.coaction S.proj.homOverlap.ker) :
    S.formClass b ha δ = 0 ↔ δ ∈ LinearMap.range S.proj.formsCech := by
  obtain ⟨t, rfl⟩ := (S.bijective_rowForms b ha).2 δ
  rw [rowForms_mem_range_formsCech_iff, formClass_rowForms]
  exact LinearMap.lTensor_mkQ_range_eq_zero_iff _ M t

end SplitLift

end ClassicalLanglands.BunG.TwoChartTorsor
