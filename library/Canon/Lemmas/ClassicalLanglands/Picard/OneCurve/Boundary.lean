import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Rescale
import Mathlib.RingTheory.Artinian.Module

/-!
# Sections at the zeros and poles of the coordinate

The sections of a bundle generate it at the boundary of the overlap when at every maximal ideal of
a chart containing its coordinate some section does not vanish. This holds when the first
cohomology of the rescaled bundle is zero, and it is kept by removing a point of the overlap
outside a finite set.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.GeneratesAtBoundary`.

## Main results

* `exists_removePoints`: removing generic points leaves one section, non-zero at the boundary.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K]

/-- The sections generate the bundle at the zeros and poles of the coordinate. -/
structure GeneratesAtBoundary (L : C.Bundle K) : Prop where
  /-- A section non-zero at each zero of the coordinate on the first chart. -/
  exists₀ : ∀ P : Ideal (K ⊗[k] C.A₀), P.IsMaximal → (1 : K) ⊗ₜ[k] C.t ∈ P →
    ∃ (p : L.M₀) (φ : Module.Dual (K ⊗[k] C.A₀) L.M₀), L.ι₀ p ∈ L.sections ∧ φ p ∉ P
  /-- A section non-zero at each zero of the coordinate on the second chart. -/
  exists₁ : ∀ P : Ideal (K ⊗[k] C.A₁), P.IsMaximal → (1 : K) ⊗ₜ[k] C.s ∈ P →
    ∃ (p : L.M₁) (φ : Module.Dual (K ⊗[k] C.A₁) L.M₁), L.ι₁ p ∈ L.sections ∧ φ p ∉ P

variable {L : C.Bundle K}

omit [IsAlgClosed k] in
/-- The sections generate the bundle at the boundary when the Čech maps of the two rescaled bundles
are onto. -/
theorem generatesAtBoundary_of_surjective
    (h₀ : Function.Surjective (L.rescale (C.coord K) 1).cech)
    (h₁ : Function.Surjective (L.rescale 1 (C.coord K)⁻¹).cech) : L.GeneratesAtBoundary := by
  constructor
  · intro P hP ht
    obtain ⟨φ, r, hr⟩ := exists_dual_apply_notMem (M := L.M₀) hP.ne_top
    obtain ⟨⟨(p : L.M₀), (q : L.M₁)⟩, hpq⟩ := h₀ (L.ι₀ r)
    replace hpq : (C.coord K : K ⊗[k] C.A) • L.ι₀ p + ((1 : (K ⊗[k] C.A)ˣ) : K ⊗[k] C.A) • L.ι₁ q =
        L.ι₀ r := hpq
    rw [Units.val_one, one_smul, ← C.res₀_tmul_t, ← L.map_smul₀] at hpq
    refine ⟨r - ((1 : K) ⊗ₜ[k] C.t) • p, φ, ⟨⟨_, rfl⟩, q, ?_⟩, fun h ↦ hr ?_⟩
    · rw [map_sub]
      exact eq_sub_of_add_eq' hpq
    · rw [map_sub, map_smul, smul_eq_mul] at h
      simpa using P.add_mem h (P.mul_mem_right (φ p) ht)
  · intro P hP hs
    obtain ⟨φ, r, hr⟩ := exists_dual_apply_notMem (M := L.M₁) hP.ne_top
    obtain ⟨⟨(p : L.M₀), (q : L.M₁)⟩, hpq⟩ := h₁ (L.ι₁ r)
    replace hpq : ((1 : (K ⊗[k] C.A)ˣ) : K ⊗[k] C.A) • L.ι₀ p +
        (↑(C.coord K)⁻¹ : K ⊗[k] C.A) • L.ι₁ q = L.ι₁ r := hpq
    rw [Units.val_one, one_smul, ← C.res₁_tmul_s, ← L.map_smul₁] at hpq
    refine ⟨r - ((1 : K) ⊗ₜ[k] C.s) • q, φ, ⟨⟨p, ?_⟩, _, rfl⟩, fun h ↦ hr ?_⟩
    · rw [map_sub]
      exact eq_sub_of_add_eq hpq
    · rw [map_sub, map_smul, smul_eq_mul] at h
      simpa using P.add_mem h (P.mul_mem_right (φ q) hs)

/-- A non-zero element of the overlap module lies in the image of the removal of finitely many
points only. -/
theorem finite_setOf_mem_range_removeHom {y : L.M} (hy : y ≠ 0) :
    {e : C.A →ₐ[k] k | y ∈ LinearMap.range (L.removeHom e).map}.Finite := by
  obtain ⟨φ, hφ⟩ := exists_dual_apply_ne_zero (B := K ⊗[k] C.A) hy
  refine (C.finite_setOf_evalAt_eq_zero hφ).subset fun e he ↦ ?_
  rw [Set.mem_ofPred_eq, (L.isTwist_removeHom e).range_map] at he
  refine Submodule.smul_induction_on (p := fun z ↦ C.evalAt (K := K) e (φ z) = 0) he
    (fun b hb z _ ↦ ?_) fun z w hz hw ↦ by rw [map_add, map_add, hz, hw, add_zero]
  rw [map_smul, smul_eq_mul, map_mul, show C.evalAt (K := K) e b = 0 from hb, zero_mul]

/-- A removed point lowers the dimension of the space of sections, outside a finite set. -/
theorem finite_setOf_h0_removePoint (h : L.h0 ≠ 0) :
    {e : C.A →ₐ[k] k | (L.removePoint e).h0 + 1 ≠ L.h0}.Finite := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt sections_eq_bot_iff.1 h)
  exact (finite_setOf_mem_range_removeHom hy0).subset fun e he ↦ by_contra fun hne ↦
    he ((L.isTwist_removeHom e).h0_eq_add_one hy hne).symm

/-- If a section is non-zero at an ideal of a chart, the same holds after removing a point outside
a finite set. -/
theorem finite_setOf_forall_dual_mem {B₀ M₀ : Type u} [CommRing B₀] [Algebra K B₀]
    [AddCommGroup M₀] [Module B₀ M₀] [Module K M₀] [IsScalarTower K B₀ M₀] (ι : M₀ →ₗ[K] L.M)
    (hsec : L.sections ≤ LinearMap.range ι) (hL : 2 ≤ L.h0)
    (P : Ideal B₀) (hgood : ∃ (p : M₀) (φ : Module.Dual B₀ M₀), ι p ∈ L.sections ∧ φ p ∉ P) :
    {e : C.A →ₐ[k] k | ∀ p, ι p ∈ L.sections → ι p ∈ LinearMap.range (L.removeHom e).map →
      ∀ φ : Module.Dual B₀ M₀, φ p ∈ P}.Finite := by
  obtain ⟨p, φ, hp, hφ⟩ := hgood
  by_cases H : ∃ p₀ : M₀, ι p₀ ≠ 0 ∧ ι p₀ ∈ L.sections ∧ ∀ ψ : Module.Dual B₀ M₀, ψ p₀ ∈ P
  · obtain ⟨p₀, h0, hsp₀, hall⟩ := H
    refine (finite_setOf_mem_range_removeHom h0).subset fun e he ↦ by_contra fun hne ↦ hφ ?_
    have := C.isDomain (K := K)
    obtain ⟨ε, hε, hsmul⟩ := exists_fibreForm L.M (C.evalAt (K := K) e)
    have hε₀ : ε (ι p₀) ≠ 0 := fun hz ↦
      hne (((L.isTwist_removeHom e).mem_range_iff hε hsmul _).2 hz)
    set a := ε (ι p) / ε (ι p₀) with ha
    have := he (p - a • p₀)
      (by rw [map_sub, map_smul]; exact sub_mem hp (L.sections.smul_mem _ hsp₀))
      (((L.isTwist_removeHom e).mem_range_iff hε hsmul _).2 (by
        rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, ha, div_mul_cancel₀ _ hε₀,
          sub_self])) φ
    rw [map_sub, LinearMap.map_smul_of_tower] at this
    simpa using P.add_mem this (Submodule.smul_of_tower_mem P a (hall φ))
  · refine Set.finite_empty.subset fun e he ↦ H ?_
    have hle := (L.isTwist_removeHom e).h0_le_add_one
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt sections_eq_bot_iff.1 (show (L.removePoint e).h0 ≠ 0 by omega))
    have hzs := (L.removeHom e).map_mem_sections hz
    obtain ⟨p₀, hp₀⟩ := hsec hzs
    refine ⟨p₀, fun h0 ↦ hz0 ((L.isTwist_removeHom e).injective ?_), hp₀ ▸ hzs, fun ψ ↦ ?_⟩
    · rw [← hp₀, h0, map_zero]
    · exact he p₀ (hp₀ ▸ hzs) (hp₀ ▸ LinearMap.mem_range_self _ z) ψ

/-- Finitely many maximal ideals contain an element with finite dimensional zero locus. -/
theorem finite_setOf_isMaximal_mem {B : Type u} [CommRing B] [Algebra K B] (x : B)
    [Module.Finite K (B ⧸ Ideal.span {x})] : {P : Ideal B | P.IsMaximal ∧ x ∈ P}.Finite := by
  have : IsArtinianRing (B ⧸ Ideal.span {x}) := .of_finite K _
  refine (Set.finite_range fun m : MaximalSpectrum (B ⧸ Ideal.span {x}) ↦
    m.asIdeal.comap (Ideal.Quotient.mk _)).subset fun P ⟨hP, hx⟩ ↦ ?_
  have hle : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hx
  have hm : (P.map (Ideal.Quotient.mk (Ideal.span {x}))).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
  refine ⟨⟨_, hm⟩, ?_⟩
  change (P.map _).comap _ = P
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 hle]

omit [IsAlgClosed k] in
/-- The coordinate on the first chart over `K` is not zero. -/
theorem tmul_t_ne_zero (C : TwoChartCurve k) [Nontrivial (K ⊗[k] C.A)] :
    (1 : K) ⊗ₜ[k] C.t ≠ (0 : K ⊗[k] C.A₀) := fun h ↦
  (C.coord K).isUnit.ne_zero (by rw [← C.res₀_tmul_t, h, map_zero])

omit [IsAlgClosed k] in
/-- The coordinate on the second chart over `K` is not zero. -/
theorem tmul_s_ne_zero (C : TwoChartCurve k) [Nontrivial (K ⊗[k] C.A)] :
    (1 : K) ⊗ₜ[k] C.s ≠ (0 : K ⊗[k] C.A₁) := fun h ↦
  (C.coord K)⁻¹.isUnit.ne_zero (by rw [← C.res₁_tmul_s, h, map_zero])

/-- One can remove a point keeping the sections generating at the boundary while one is lost. -/
theorem GeneratesAtBoundary.exists_removePoint (hL : L.GeneratesAtBoundary) (h : 2 ≤ L.h0) :
    ∃ e, (L.removePoint e).GeneratesAtBoundary ∧ (L.removePoint e).h0 + 1 = L.h0 := by
  have := C.isDomain (K := K)
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  have := C.infinite_point
  have := C.finite_quotient₀ (tmul_t_ne_zero (K := K) C)
  have := C.finite_quotient₁ (tmul_s_ne_zero (K := K) C)
  have f₀ : Set.Finite (⋃ P ∈ {P : Ideal (K ⊗[k] C.A₀) | P.IsMaximal ∧ (1 : K) ⊗ₜ[k] C.t ∈ P},
      {e : C.A →ₐ[k] k | ∀ p, L.ι₀ p ∈ L.sections →
        L.ι₀ p ∈ LinearMap.range (L.removeHom e).map →
        ∀ φ : Module.Dual (K ⊗[k] C.A₀) L.M₀, φ p ∈ P}) :=
    (finite_setOf_isMaximal_mem (K := K) _).biUnion fun P hP ↦
      finite_setOf_forall_dual_mem L.ι₀ inf_le_left h P (hL.exists₀ P hP.1 hP.2)
  have f₁ : Set.Finite (⋃ P ∈ {P : Ideal (K ⊗[k] C.A₁) | P.IsMaximal ∧ (1 : K) ⊗ₜ[k] C.s ∈ P},
      {e : C.A →ₐ[k] k | ∀ p, L.ι₁ p ∈ L.sections →
        L.ι₁ p ∈ LinearMap.range (L.removeHom e).map →
        ∀ φ : Module.Dual (K ⊗[k] C.A₁) L.M₁, φ p ∈ P}) :=
    (finite_setOf_isMaximal_mem (K := K) _).biUnion fun P hP ↦
      finite_setOf_forall_dual_mem L.ι₁ inf_le_right h P (hL.exists₁ P hP.1 hP.2)
  obtain ⟨e, he⟩ :=
    ((f₀.union f₁).union (finite_setOf_h0_removePoint (L := L) (by omega))).exists_notMem
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_forall, not_not] at he
  obtain ⟨⟨he₀, he₁⟩, hdim⟩ := he
  have htw := L.isTwist_removeHom e
  refine ⟨e, ⟨fun P hP ht ↦ ?_, fun P hP hs ↦ ?_⟩, hdim⟩
  · obtain ⟨p, hp, hr, φ, hφ⟩ := he₀ P ⟨hP, ht⟩
    obtain ⟨p', rfl⟩ := (htw.ι₀_mem_range_iff p).1 hr
    refine ⟨p', φ.comp (L.removeHom e).map₀, ?_, hφ⟩
    obtain ⟨z, hz, hzp⟩ := htw.map_sections.ge ⟨hp, hr⟩
    rwa [htw.injective (((L.removeHom e).map_ι₀ p').trans hzp.symm)]
  · obtain ⟨p, hp, hr, φ, hφ⟩ := he₁ P ⟨hP, hs⟩
    obtain ⟨p', rfl⟩ := (htw.ι₁_mem_range_iff p).1 hr
    refine ⟨p', φ.comp (L.removeHom e).map₁, ?_, hφ⟩
    obtain ⟨z, hz, hzp⟩ := htw.map_sections.ge ⟨hp, hr⟩
    rwa [htw.injective (((L.removeHom e).map_ι₁ p').trans hzp.symm)]

/-- Removing well chosen points leaves a single section, still non-zero at the boundary, and does
not create first cohomology. -/
theorem GeneratesAtBoundary.exists_removePoints (n : ℕ) (hL : L.GeneratesAtBoundary)
    (h0 : L.h0 = n + 1) (h1 : L.h1 = 0) :
    ∃ E : List (C.A →ₐ[k] k), E.length = n ∧ (L.removePoints E).GeneratesAtBoundary ∧
      (L.removePoints E).h0 = 1 ∧ (L.removePoints E).h1 = 0 := by
  induction n generalizing L with
  | zero => exact ⟨[], rfl, hL, h0, h1⟩
  | succ n ih =>
    obtain ⟨e, he, hdim⟩ := hL.exists_removePoint (by omega)
    have h1' : (L.removePoint e).h1 = 0 := by
      have := (L.isTwist_removeHom e).euler_eq
      have := L.euler_eq
      have := (L.removePoint e).euler_eq
      omega
    obtain ⟨E, hE, h⟩ := ih he (by omega) h1'
    exact ⟨e :: E, by rw [List.length_cons, hE], h⟩

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
