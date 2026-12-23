import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Twist
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.PointEvaluation

/-!
# Sections vanishing at a finite set of points

Over a field the sections of a bundle vanishing at a finite set of distinct points of the overlap
are the sections of a subbundle whose Euler characteristic is lower by the number of points.
An injective morphism does not lower the Euler characteristic.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_subbundle_vanishing`.
* `finrank_fibreAt`: the fibre at a point is a line.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K] {L L' : C.Bundle K}

/-- An injective morphism does not lower the Euler characteristic. -/
theorem Hom.euler_le (f : Hom L L') (hf : Function.Injective f.map) : L.euler ≤ L'.euler := by
  have := f.finite_coker_map hf
  have := f.finite_coker_map₀ hf
  have := f.finite_coker_map₁ hf
  have hadd := euler_eq_add L L' f hf
  have le₀ : Module.finrank K (L'.M ⧸ LinearMap.range (f.map.restrictScalars K)) ≤
      Module.finrank K (L'.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars K)) := by
    refine LinearMap.finrank_le_finrank_of_surjective (f := Submodule.mapQ _ _ L'.ι₀ ?_) fun q ↦ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨L.ι₀ p, f.map_ι₀ p⟩
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨p, hp⟩ := f.exists_sub_ι₀_mem_range hf y
      exact ⟨Submodule.Quotient.mk p, ((Submodule.Quotient.eq _).2 hp).symm⟩
  omega

/-- A bundle with a non-zero section has degree at least zero. -/
theorem euler_trivial_le (h : L.h0 ≠ 0) : (trivial C K).euler ≤ L.euler := by
  have := C.isDomain (K := K)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt sections_eq_bot_iff.1 h)
  obtain ⟨f, hf⟩ := exists_hom_trivial hy
  have hmap : ∀ b : K ⊗[k] C.A, f.map b = b • y := fun b ↦ by
    rw [← hf]
    exact (congrArg f.map (mul_one b).symm).trans (f.map.map_smul b (1 : K ⊗[k] C.A))
  refine f.euler_le ((injective_iff_map_eq_zero f.map).2 fun b hb ↦ ?_)
  by_contra hb0
  exact hy0 (eq_zero_of_smul_eq_zero hb0 ((hmap b).symm.trans hb))

omit [IsAlgClosed k] in
/-- Vanishing at a point is membership of the maximal ideal times the module. -/
theorem mem_vanishingAt_iff (e : C.A →ₐ[k] k) (y : L.M) :
    y ∈ L.vanishingAt e ↔
      y ∈ RingHom.ker (C.evalAt (K := K) e).toRingHom • (⊤ : Submodule (K ⊗[k] C.A) L.M) := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · refine (Submodule.span_le (p := (RingHom.ker (C.evalAt (K := K) e).toRingHom •
      (⊤ : Submodule (K ⊗[k] C.A) L.M)).restrictScalars K)).2 ?_ hy
    rintro _ ⟨⟨a, m⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem,
      ← algebraMap_smul (K ⊗[k] C.A) (algebraMap k K (e a)) m, ← sub_smul]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    change C.evalAt (K := K) e _ = 0
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.ofId_apply]
  · refine Submodule.smul_induction_on hy (fun x hx m _ ↦ ?_) fun a b ha hb ↦ add_mem ha hb
    have := L.smul_sub_smul_mem_vanishingAt e x m
    rwa [show Algebra.TensorProduct.lift (Algebra.ofId K K) ((Algebra.ofId k K).comp e)
      (fun _ _ ↦ Commute.all _ _) x = 0 from hx, zero_smul, sub_zero] at this

variable (L) in
/-- The fibre at a point is a line. -/
theorem finrank_fibreAt (e : C.A →ₐ[k] k) : Module.finrank K (L.fibreAt e) = 1 := by
  have := C.isDomain (K := K)
  obtain ⟨ε, hε, hsmul⟩ := exists_fibreForm L.M (C.evalAt (K := K) e)
  have h : L.vanishingAt e = LinearMap.ker ε := Submodule.ext fun y ↦ by
    rw [mem_vanishingAt_iff, ← fibreForm_eq_zero_iff hε hsmul, LinearMap.mem_ker]
  exact (Submodule.quotEquivOfEq _ _ h).finrank_eq.trans
    (Hom.IsTwist.finrank_quotient_ker_eq_one hε)

/-- The sections vanishing at finitely many points form a subbundle of degree lower by their
number. -/
theorem exists_subbundle_vanishing (L : C.Bundle K) (t : Finset (C.A →ₐ[k] k)) :
    ∃ (N : C.Bundle K) (f : Hom N L), Function.Injective f.map ∧
      N.euler + t.card = L.euler ∧
      N.sections.map (f.map.restrictScalars K) =
        L.sections ⊓ ⨅ e ∈ t, L.vanishingAt e ∧
      ∀ e ∉ t, ∃ b : K ⊗[k] C.A, C.evalAt (K := K) e b ≠ 0 ∧
        ∀ y, b • y ∈ LinearMap.range f.map := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨L, ⟨LinearMap.id, LinearMap.id, LinearMap.id, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Function.injective_id, by simp, by simp [Submodule.map_id],
      fun e _ ↦ ⟨1, by simp, fun y ↦ ⟨y, (one_smul _ y).symm⟩⟩⟩
  | insert e t het ih =>
    obtain ⟨N, f, hf, heul, hsec, hunit⟩ := ih
    obtain ⟨b, hb, hbm⟩ := hunit e het
    have h := N.isTwist_removeHom e
    have := C.isDomain (K := K)
    -- at `e` the inclusion of `N` is an isomorphism
    have hvan : ∀ x, x ∈ LinearMap.range (N.removeHom e).map ↔ f.map x ∈ L.vanishingAt e := by
      intro x
      rw [h.range_map, mem_vanishingAt_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · refine Submodule.smul_induction_on hx (fun a ha m _ ↦ ?_) fun a c ha hc ↦ by
          rw [map_add]; exact add_mem ha hc
        rw [map_smul]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      · have hbx : b • x ∈ RingHom.ker (C.evalAt (K := K) e).toRingHom •
            (⊤ : Submodule (K ⊗[k] C.A) N.M) := by
          suffices h' : ∀ z ∈ RingHom.ker (C.evalAt (K := K) e).toRingHom •
              (⊤ : Submodule (K ⊗[k] C.A) L.M), ∃ w ∈ RingHom.ker (C.evalAt (K := K) e).toRingHom •
              (⊤ : Submodule (K ⊗[k] C.A) N.M), f.map w = b • z by
            obtain ⟨w, hw, hwx⟩ := h' _ hx
            rwa [← hf (hwx.trans (map_smul f.map b x).symm)]
          refine fun z hz ↦ Submodule.smul_induction_on hz (fun a ha m _ ↦ ?_) ?_
          · obtain ⟨w, hw⟩ := hbm m
            exact ⟨a • w, Submodule.smul_mem_smul ha Submodule.mem_top,
              by rw [map_smul, hw, smul_comm]⟩
          · rintro z z' ⟨w, hw, hwz⟩ ⟨w', hw', hwz'⟩
            exact ⟨w + w', add_mem hw hw', by rw [map_add, hwz, hwz', smul_add]⟩
        obtain ⟨ε, hε, hsmul⟩ := exists_fibreForm N.M (C.evalAt (K := K) e)
        rw [← fibreForm_eq_zero_iff hε hsmul] at hbx ⊢
        exact (mul_eq_zero.1 ((hsmul b x).symm.trans hbx)).resolve_left hb
    refine ⟨N.removePoint e, (N.removeHom e).comp f, hf.comp h.injective, ?_, ?_, fun e' he' ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem het, Nat.cast_add_one, ← heul, h.euler_eq]
      ring
    · rw [show ((N.removeHom e).comp f).map.restrictScalars K =
          (f.map.restrictScalars K).comp ((N.removeHom e).map.restrictScalars K) from rfl,
        Submodule.map_comp, h.map_sections]
      refine Submodule.ext fun y ↦ ?_
      simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert,
        forall_eq_or_imp]
      constructor
      · rintro ⟨x, ⟨hxs, hxr⟩, rfl⟩
        have hmem : f.map.restrictScalars K x ∈ L.sections ⊓ ⨅ c ∈ t, L.vanishingAt c :=
          hsec ▸ Submodule.mem_map_of_mem hxs
        simp only [Submodule.mem_inf, Submodule.mem_iInf] at hmem
        exact ⟨hmem.1, (hvan x).1 hxr, hmem.2⟩
      · rintro ⟨hys, hye, hyt⟩
        obtain ⟨x, hxs, rfl⟩ : y ∈ N.sections.map (f.map.restrictScalars K) := by
          rw [hsec]
          simpa using ⟨hys, hyt⟩
        exact ⟨x, ⟨hxs, (hvan x).2 hye⟩, rfl⟩
    · rw [Finset.mem_insert, not_or] at he'
      obtain ⟨c, hc, hcm⟩ := hunit e' he'.2
      obtain ⟨a, hae, hae'⟩ := C.exists_evalAt_eq_zero_and_ne_zero K (Ne.symm he'.1)
      refine ⟨a * c, by rw [map_mul]; exact mul_ne_zero hae' hc, fun y ↦ ?_⟩
      obtain ⟨x, hx⟩ := hcm y
      have hax : a • x ∈ LinearMap.range (N.removeHom e).map :=
        h.range_map ▸ Submodule.smul_mem_smul hae Submodule.mem_top
      obtain ⟨w, hw⟩ := hax
      exact ⟨w, (congrArg f.map hw).trans (by rw [map_smul, hx, mul_smul])⟩

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
