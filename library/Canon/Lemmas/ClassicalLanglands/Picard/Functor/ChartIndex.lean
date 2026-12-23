import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ChartClass
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.CoverClass
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.EulerClass

/-!
# A small family of charts covering each degree

A chart of degree `d` is given by lists of points `E`, `E'` with `|E| - |E'| = d - g`, a family of
`g` functions and an element of the ring of their tables where the canonical section generates.
Over a field a class of degree `d` is in one of them, and a class in one of them has degree `d`.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.ChartIndex`, `ChartIndex.ring`, `ChartIndex.twist`,
  `ChartIndex.cls`.

## Main results

* `TwoChartCurve.euler_of_inChartClass`, `TwoChartCurve.exists_chartIndex`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k}

/-- A class of a table with generating section has, untwisted, degree the size of the table when
that is the genus. -/
theorem euler_of_inChartClass {ι : Type u} [Fintype ι] [DecidableEq ι] {b : ι → C.A}
    {f : CoordRing k b} (hf : IsGeneratingLocus f) {ξ : C.BundleClass k} {K : Type u} [Field K]
    [Algebra k K] {a : C.BundleClass K} (h : InChartClass f ξ a) :
    a.euler = ξ.euler + (Bundle.trivial C k).h1 := by
  obtain ⟨φ, hu, rfl⟩ := h
  have hg := hf K φ hu
  have h0 : (divisorBundle φ).h0 = 1 := by
    refine (finrank_eq_one_iff_of_nonzero' (⟨divisorSection φ, hg.cech_eq_zero⟩ :
      LinearMap.ker (divisorBundle φ).cech) fun h ↦ one_ne_zero (hg.injective (1 : K) ?_)).2
        fun z ↦ ?_
    · rw [one_smul]
      exact congrArg Subtype.val h
    · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hg.ker_le z.2)
      exact ⟨r, Subtype.ext hr⟩
  have h1 : (divisorBundle φ).h1 = 0 := Bundle.h1_eq_zero_iff.2 hg.surjective
  rw [BundleClass.euler_mul, BundleClass.euler_baseChange, BundleClass.euler_mk,
    BundleClass.euler_one, Bundle.euler_trivial, Bundle.euler_eq, h0, h1]
  ring

variable (C) in
/-- The data of a chart of degree `d`. -/
structure ChartIndex (d : ℤ) : Type u where
  /-- The points added. -/
  E : List (C.A →ₐ[k] k)
  /-- The points removed. -/
  E' : List (C.A →ₐ[k] k)
  length_sub : (E.length : ℤ) - E'.length = d - (Bundle.trivial C k).h1
  /-- The functions giving bases of the functions on the divisors. -/
  b : ULift.{u} (Fin (Bundle.trivial C k).h1) → C.A
  /-- An element of the ring of tables cutting out the chart. -/
  f : CoordRing k b
  isGeneratingLocus : IsGeneratingLocus f

namespace ChartIndex

variable {d : ℤ} (i : ChartIndex C d)

/-- The ring of a chart. -/
abbrev ring : Type u :=
  Localization.Away i.f

/-- The twist of a chart, a class over the ground field. -/
noncomputable def twist : C.BundleClass k :=
  BundleClass.mk (((Bundle.trivial C k).addPoints i.E).removePoints i.E')

/-- The class over a chart. -/
noncomputable def cls : C.BundleClass i.ring :=
  chartClass i.f i.twist

theorem euler_twist :
    i.twist.euler = (1 : C.BundleClass k).euler + (d - (Bundle.trivial C k).h1) := by
  rw [twist, BundleClass.euler_mk, Bundle.euler_removePoints, Bundle.euler_addPoints,
    BundleClass.euler_one, ← i.length_sub]
  ring

/-- A point of a chart of degree `d` has degree `d`. -/
theorem euler_baseChange_cls {K : Type u} [Field K] [Algebra k K] [Algebra i.ring K]
    [IsScalarTower k i.ring K] :
    (BundleClass.baseChange K i.cls).euler = (1 : C.BundleClass K).euler + d := by
  rw [cls, euler_of_inChartClass i.isGeneratingLocus (ξ := i.twist)
    ⟨_, isUnit_lift_map_chartUniversalTable _, baseChange_chartClass i.isGeneratingLocus⟩,
    euler_twist, BundleClass.euler_one, BundleClass.euler_one, Bundle.euler_trivial,
    Bundle.euler_trivial]
  ring

end ChartIndex

/-- **Covering**: a class of degree `d` over a field is in a chart of degree `d`. -/
theorem exists_chartIndex {K : Type u} [Field K] [Algebra k K] (d : ℤ) {a : C.BundleClass K}
    (ha : a.euler = (1 : C.BundleClass K).euler + d) :
    ∃ i : ChartIndex C d, InChartClass i.f i.twist a := by
  obtain ⟨L, rfl⟩ := BundleClass.mk_surjective a
  obtain ⟨E, E', hlen, c, b, hc⟩ := L.exists_tensor_isChartSection d ha
  obtain ⟨f, hf, h⟩ := exists_inChartClass
    (ξ := BundleClass.mk (((Bundle.trivial C k).addPoints E).removePoints E')) hc
    (a := BundleClass.mk L) (by
      rw [BundleClass.mk_tensor, ← BundleClass.baseChange_mk, BundleClass.mk_dual, map_inv,
        inv_mul_cancel_right])
  exact ⟨⟨E, E', hlen, b, f, hf⟩, h⟩

end ClassicalLanglands.Picard.TwoChartCurve
