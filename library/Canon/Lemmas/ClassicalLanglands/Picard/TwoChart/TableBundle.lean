import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSectionBaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.DualIso

/-!
# The bundle of a table and its canonical section

A table on a family `b` in the functions of the overlap is a family of divisors away from the
boundary. The dual of its ideal sheaf has a canonical section, which is a chart section as soon as
it generates the sections; conversely a bundle with a chart section is the bundle of its table.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

/-- Evaluation of the double dual of an ideal at the inclusion has the ideal as image. -/
theorem range_eval_subtype {B : Type u} [CommRing B] (I : Ideal B) [Module.IsReflexive B I] :
    LinearMap.range (Module.Dual.eval B (Module.Dual B I) I.subtype) = I := by
  ext x
  simp only [LinearMap.mem_range, Module.Dual.eval_apply]
  constructor
  · rintro ⟨Φ, rfl⟩
    obtain ⟨y, rfl⟩ := (Module.evalEquiv B I).surjective Φ
    exact y.2
  · exact fun hx ↦ ⟨Module.evalEquiv B I ⟨x, hx⟩, rfl⟩

namespace TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {ι : Type u} [Fintype ι]

/-- Every family on the overlap is a unit multiple of one from the first chart, and that one of one
from the second chart. -/
theorem exists_family (b : ι → C.A) :
    ∃ (u v : C.Aˣ) (b₀ : ι → C.A₀) (b₁ : ι → C.A₁),
      (∀ j, C.i₀ (b₀ j) = (u : C.A) * b j) ∧
        ∀ j, C.i₁ (b₁ j) = (v : C.A) * C.i₀ (b₀ j) := by
  classical
  let w : C.Aˣ := ⟨C.i₀ C.t, C.i₁ C.s, C.mul_eq_one, mul_comm (C.i₀ C.t) _ ▸ C.mul_eq_one⟩
  have key₀ : ∀ j, ∃ n, ∀ m, n ≤ m → (w : C.A) ^ m * b j ∈ C.i₀.range := fun j ↦ by
    obtain ⟨n, hn⟩ := C.exists_pow₀ (b j)
    refine ⟨n, fun m hm ↦ ?_⟩
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc]
    exact mul_mem (pow_mem (show (w : C.A) ∈ C.i₀.range from ⟨C.t, rfl⟩) _) hn
  choose n₀ hn₀ using key₀
  choose b₀ hb₀ using fun j ↦ hn₀ j (Finset.univ.sup n₀) (Finset.le_sup (Finset.mem_univ j))
  have key₁ : ∀ j, ∃ n, ∀ m, n ≤ m → (↑w⁻¹ : C.A) ^ m * C.i₀ (b₀ j) ∈ C.i₁.range := fun j ↦ by
    obtain ⟨n, hn⟩ := C.exists_pow₁ (C.i₀ (b₀ j))
    refine ⟨n, fun m hm ↦ ?_⟩
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc]
    exact mul_mem (pow_mem (show (↑w⁻¹ : C.A) ∈ C.i₁.range from ⟨C.s, rfl⟩) _) hn
  choose n₁ hn₁ using key₁
  choose b₁ hb₁ using fun j ↦ hn₁ j (Finset.univ.sup n₁) (Finset.le_sup (Finset.mem_univ j))
  exact ⟨w ^ Finset.univ.sup n₀, w⁻¹ ^ Finset.univ.sup n₁, b₀, b₁, fun j ↦ by simpa using hb₀ j,
    fun j ↦ by rw [Units.val_pow_eq_pow_val]; exact hb₁ j⟩

/-- A unit carrying a family into the first chart. -/
noncomputable def familyUnit₀ (b : ι → C.A) : C.Aˣ := (exists_family b).choose

/-- A unit carrying the family of the first chart into the second. -/
noncomputable def familyUnit₁ (b : ι → C.A) : C.Aˣ := (exists_family b).choose_spec.choose

/-- The family on the first chart. -/
noncomputable def family₀ (b : ι → C.A) : ι → C.A₀ :=
  (exists_family b).choose_spec.choose_spec.choose

/-- The family on the second chart. -/
noncomputable def family₁ (b : ι → C.A) : ι → C.A₁ :=
  (exists_family b).choose_spec.choose_spec.choose_spec.choose

theorem i₀_family₀ (b : ι → C.A) (j : ι) :
    C.i₀ (family₀ b j) = (familyUnit₀ b : C.A) * b j :=
  (exists_family b).choose_spec.choose_spec.choose_spec.choose_spec.1 j

theorem i₁_family₁ (b : ι → C.A) (j : ι) :
    C.i₁ (family₁ b j) = (familyUnit₁ b : C.A) * C.i₀ (family₀ b j) :=
  (exists_family b).choose_spec.choose_spec.choose_spec.choose_spec.2 j

variable [DecidableEq ι]

/-- The table on the family coming from the first chart. -/
noncomputable def chartTable {b : ι → C.A} (φ : CoordTable (k := k) b R) :
    CoordTable (k := k) (fun j ↦ C.i₀ (family₀ b j)) R :=
  (FreeQuotient.tableEquiv _).symm ⟨φ.ideal, by
    rw [funext fun j ↦ i₀_family₀ b j]
    exact (FreeQuotient.tableEquiv b φ).bijective_rebase (familyUnit₀ b)⟩

theorem ideal_chartTable {b : ι → C.A} (φ : CoordTable (k := k) b R) :
    (chartTable φ).ideal = φ.ideal :=
  congrArg Subtype.val ((FreeQuotient.tableEquiv _).apply_symm_apply _)

variable [IsAlgClosed k] {b : ι → C.A} (φ : CoordTable (k := k) b R)

/-- The ideal sheaf of a table. -/
noncomputable def idealBundle : C.Bundle R :=
  Bundle.ofTable (chartTable φ) (family₁ b) (familyUnit₁ b) (i₁_family₁ b)

/-- The bundle of a table: the dual of its ideal sheaf. -/
noncomputable def divisorBundle : C.Bundle R :=
  (idealBundle φ).dual

/-- The canonical section of the bundle of a table, the inclusion of the ideal. The map `cech` adds
the restrictions of the two components to the overlap, so a global section is a pair whose second
component is minus the section over the second chart: here minus the inclusion. -/
noncomputable def divisorSection : (divisorBundle φ).M₀ × (divisorBundle φ).M₁ :=
  (Submodule.subtype ((chartTable φ).comap C.i₀ fun _ ↦ rfl).ideal,
    -Submodule.subtype (((chartTable φ).rebase (familyUnit₁ b)).comap C.i₁ (i₁_family₁ b)).ideal)

/-- The first component of the canonical section restricts to the inclusion of the ideal. -/
theorem divisorBundle_ι₀_section :
    (divisorBundle φ).ι₀ (divisorSection φ).1 = Submodule.subtype (chartTable φ).ideal :=
  (idealBundle φ).isLocalChart₀.hom_ext fun p ↦
    ((idealBundle φ).isLocalChart₀.dualMap_apply _ p).trans rfl

/-- The second component of the canonical section restricts to minus the inclusion of the ideal. -/
theorem divisorBundle_ι₁_section :
    (divisorBundle φ).ι₁ (divisorSection φ).2 = -Submodule.subtype (chartTable φ).ideal :=
  (idealBundle φ).isLocalChart₁.hom_ext fun p ↦
    ((idealBundle φ).isLocalChart₁.dualMap_apply _ p).trans (map_neg (C.res₁ R) _)

/-- The canonical section is a global section: with the sign of the second component changed, the
two components have the same restriction to the overlap. -/
theorem cech_divisorSection : (divisorBundle φ).cech (divisorSection φ) = 0 := by
  change (divisorBundle φ).ι₀ (divisorSection φ).1 +
    (divisorBundle φ).ι₁ (divisorSection φ).2 = 0
  rw [divisorBundle_ι₀_section, divisorBundle_ι₁_section]
  exact add_neg_cancel _

/-- The canonical section is a divisor section. -/
theorem isDivisorSection_divisorSection :
    (divisorBundle φ).IsDivisorSection (divisorSection φ) b := by
  let ψ := chartTable φ
  let φ₀ := ψ.comap C.i₀ (b' := family₀ b) fun _ ↦ rfl
  let φ₁ := (ψ.rebase (familyUnit₁ b)).comap C.i₁ (i₁_family₁ b)
  have := C.finiteType₀
  have := C.finiteType₁
  have := C.finiteType
  have := φ₀.invertible_ideal C.not_finite₀
  have := φ₁.invertible_ideal C.not_finite₁
  have := ψ.invertible_ideal C.not_finite
  refine ⟨cech_divisorSection φ, ?_, ?_, ?_⟩
  · rw [show LinearMap.range (Module.Dual.eval _ _ (divisorSection φ).1) = φ₀.ideal from
      range_eval_subtype φ₀.ideal, Ideal.eq_top_iff_one]
    obtain ⟨c, hc⟩ := (FreeQuotient.bijective_combination _ ψ).2
      (Ideal.Quotient.mk ψ.ideal ((1 : R) ⊗ₜ C.i₁ C.s))
    rw [combination_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hc
    let y : R ⊗[k] C.A₀ := ∑ j, c j ⊗ₜ family₀ b j
    refine Submodule.mem_sup.2 ⟨1 - y * ((1 : R) ⊗ₜ C.t), ?_, y * ((1 : R) ⊗ₜ C.t),
      Ideal.mem_span_singleton'.2 ⟨y, rfl⟩, sub_add_cancel _ _⟩
    rw [CoordTable.ideal_comap, Ideal.mem_comap, map_sub, map_one, map_mul]
    have hy : C.res₀ R y = ∑ j, c j ⊗ₜ C.i₀ (family₀ b j) := by simp [y]
    rw [show Algebra.TensorProduct.map (AlgHom.id k R) C.i₀ y = C.res₀ R y from rfl, hy]
    have hts : ((1 : R) ⊗ₜ[k] C.i₁ C.s) * ((1 : R) ⊗ₜ[k] C.i₀ C.t) = 1 := by
      simp [mul_comm, C.mul_eq_one, Algebra.TensorProduct.one_def]
    convert neg_mem (ψ.ideal.mul_mem_right ((1 : R) ⊗ₜ[k] C.i₀ C.t) hc) using 1
    rw [sub_mul, hts]
    simp
  · rw [show LinearMap.range (Module.Dual.eval _ _ (divisorSection φ).2) = φ₁.ideal from by
      refine ((congrArg LinearMap.range (map_neg _ (Submodule.subtype φ₁.ideal))).trans
        (LinearMap.range_neg _)).trans (range_eval_subtype φ₁.ideal), Ideal.eq_top_iff_one]
    obtain ⟨c, hc⟩ := (FreeQuotient.bijective_combination _ (ψ.rebase (familyUnit₁ b))).2
      (Ideal.Quotient.mk _ ((1 : R) ⊗ₜ C.i₀ C.t))
    rw [combination_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hc
    let y : R ⊗[k] C.A₁ := ∑ j, c j ⊗ₜ family₁ b j
    refine Submodule.mem_sup.2 ⟨1 - y * ((1 : R) ⊗ₜ C.s), ?_, y * ((1 : R) ⊗ₜ C.s),
      Ideal.mem_span_singleton'.2 ⟨y, rfl⟩, sub_add_cancel _ _⟩
    rw [CoordTable.ideal_comap, Ideal.mem_comap, map_sub, map_one, map_mul]
    have hy : C.res₁ R y = ∑ j, c j ⊗ₜ ((familyUnit₁ b : C.A) * C.i₀ (family₀ b j)) := by
      simp [y, i₁_family₁]
    rw [show Algebra.TensorProduct.map (AlgHom.id k R) C.i₁ y = C.res₁ R y from rfl, hy]
    have hts : ((1 : R) ⊗ₜ[k] C.i₀ C.t) * ((1 : R) ⊗ₜ[k] C.i₁ C.s) = 1 := by
      simp [C.mul_eq_one, Algebra.TensorProduct.one_def]
    convert neg_mem ((ψ.rebase (familyUnit₁ b)).ideal.mul_mem_right
      ((1 : R) ⊗ₜ[k] C.i₁ C.s) hc) using 1
    rw [sub_mul, hts]
    simp
  · have hrange : LinearMap.range (Module.Dual.eval _ (Module.Dual (R ⊗[k] C.A) ψ.ideal)
        (Submodule.subtype ψ.ideal)) = φ.ideal :=
      (range_eval_subtype ψ.ideal).trans (ideal_chartTable φ)
    have hb := FreeQuotient.bijective_combination b φ
    suffices hgoal : Function.Bijective (combinationEval (k := k) (R := R) b
        (M := Module.Dual (R ⊗[k] C.A) ψ.ideal) (Submodule.subtype ψ.ideal)) by
      rw [divisorBundle_ι₀_section]
      exact hgoal
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨a, f⟩ hz
      rw [combinationEval_apply] at hz
      have ha : a = 0 := hb.1 (by
        rw [map_zero, combination_apply, Ideal.Quotient.eq_zero_iff_mem,
          eq_neg_of_add_eq_zero_left hz]
        exact neg_mem (hrange.le ⟨f, rfl⟩))
      subst ha
      obtain ⟨y, rfl⟩ := (Module.evalEquiv (R ⊗[k] C.A) ψ.ideal).surjective f
      have : y = 0 := Subtype.ext (by simpa using hz)
      rw [this, map_zero]
      rfl
    · intro x
      obtain ⟨a, ha⟩ := hb.2 (Ideal.Quotient.mk _ x)
      rw [combination_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ha
      obtain ⟨f, hf⟩ := hrange.ge ha
      refine ⟨(a, -f), ?_⟩
      rw [combinationEval_apply, LinearMap.neg_apply, show f _ = _ from hf]
      abel

/-- A generating canonical section is a chart section. -/
theorem isChartSection_divisorSection
    (h : (divisorBundle φ).IsGeneratingSection (divisorSection φ)) :
    (divisorBundle φ).IsChartSection (divisorSection φ) b :=
  have hd := isDivisorSection_divisorSection φ
  ⟨h, hd.sup₀, hd.sup₁, hd.bijective⟩

/-- The table of the canonical section is the table. -/
theorem table_divisorSection (h : (divisorBundle φ).IsDivisorSection (divisorSection φ) b) :
    h.table = φ := by
  have := C.finiteType
  have := (chartTable φ).invertible_ideal C.not_finite
  refine (FreeQuotient.tableEquiv b).injective (Subtype.ext ?_)
  change h.table.ideal = φ.ideal
  rw [h.ideal_table, divisorBundle_ι₀_section]
  exact (range_eval_subtype (chartTable φ).ideal).trans (ideal_chartTable φ)

namespace Bundle.IsDivisorSection

variable {L : C.Bundle R} {c : L.M₀ × L.M₁}

/-- Evaluation at a divisor section identifies the dual bundle with the ideal sheaf of the table. -/
theorem exists_iso_idealBundle (h : L.IsDivisorSection c b) :
    ∃ e : Iso L.dual (idealBundle h.table),
      (∀ f : Module.Dual (R ⊗[k] C.A₀) L.M₀, (e.equiv₀ f).1 = f c.1) ∧
        ∀ f : Module.Dual (R ⊗[k] C.A₁) L.M₁, (e.equiv₁ f).1 = f (-c.2) := by
  let ev := L.evalCosection c h.cech_eq_zero
  let ψ := chartTable h.table
  let φ₀ := ψ.comap C.i₀ (b' := family₀ b) fun _ ↦ rfl
  let φ₁ := (ψ.rebase (familyUnit₁ b)).comap C.i₁ (i₁_family₁ b)
  have hψ : ψ.ideal = LinearMap.range ev.map := (ideal_chartTable h.table).trans h.ideal_table
  have h₀ : φ₀.ideal = LinearMap.range ev.map₀ := Ideal.ext fun x ↦ by
    rw [CoordTable.ideal_comap, Ideal.mem_comap, hψ]
    exact (h.avoidsBoundary.range₀ x).symm
  have h₁ : φ₁.ideal = LinearMap.range ev.map₁ := Ideal.ext fun x ↦ by
    rw [CoordTable.ideal_comap, Ideal.mem_comap, CoordTable.ideal_rebase, hψ]
    exact (h.avoidsBoundary.range₁ x).symm
  have i := h.injective_map
  have i₀ : Function.Injective ev.map₀ := fun p q hpq ↦
    L.dual.injective₀ (i (by rw [ev.map_ι₀, ev.map_ι₀, hpq]))
  have i₁ : Function.Injective ev.map₁ := fun p q hpq ↦
    L.dual.injective₁ (i (by rw [ev.map_ι₁, ev.map_ι₁, hpq]))
  exact ⟨{
    equiv₀ := LinearEquiv.ofInjective ev.map₀ i₀ ≪≫ₗ LinearEquiv.ofEq _ _ h₀.symm
    equiv₁ := LinearEquiv.ofInjective ev.map₁ i₁ ≪≫ₗ LinearEquiv.ofEq _ _ h₁.symm
    equiv := LinearEquiv.ofInjective ev.map i ≪≫ₗ LinearEquiv.ofEq _ _ hψ.symm
    equiv_ι₀ := fun p ↦ Subtype.ext (ev.map_ι₀ p)
    equiv_ι₁ := fun p ↦ Subtype.ext (ev.map_ι₁ p) }, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A bundle with a divisor section is the bundle of its table, with its canonical section. -/
theorem exists_iso_divisorBundle (h : L.IsDivisorSection c b) :
    ∃ e : Iso L (divisorBundle h.table),
      (e.equiv₀ c.1, e.equiv₁ c.2) = divisorSection h.table := by
  obtain ⟨e, he₀, he₁⟩ := h.exists_iso_idealBundle
  refine ⟨L.dualDualIso.trans e.symm.dual, Prod.ext ?_ ?_⟩
  · refine LinearMap.ext fun x ↦ ?_
    change (show Module.Dual (R ⊗[k] C.A₀) L.M₀ from e.equiv₀.symm x) c.1 = x.1
    rw [← he₀, LinearEquiv.apply_symm_apply]
  · refine LinearMap.ext fun x ↦ ?_
    change (show Module.Dual (R ⊗[k] C.A₁) L.M₁ from e.equiv₁.symm x) c.2 = -x.1
    rw [← neg_eq_iff_eq_neg, ← map_neg, ← he₁, LinearEquiv.apply_symm_apply]

end Bundle.IsDivisorSection

end TwoChartCurve

end ClassicalLanglands.Picard
