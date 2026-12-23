import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Point
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Euler

/-!
# Sections of bundles on one curve

Over a field the sections of a bundle are the elements of the overlap module reached from both
charts. An injective morphism has finite cokernels, spanned on the overlap by those on either
chart; hence between bundles of equal Euler characteristic it is an isomorphism.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K]
  {L L' L'' : C.Bundle K}

variable (L) in
/-- The sections of a bundle over the field, inside the module of the overlap. -/
def sections : Submodule K L.M :=
  LinearMap.range L.ι₀ ⊓ LinearMap.range L.ι₁

omit [IsAlgClosed k] in
/-- The kernel of the Čech map is the space of sections. -/
theorem exists_equiv_sections : Nonempty (LinearMap.ker L.cech ≃ₗ[K] L.sections) := by
  have hker : ∀ p : LinearMap.ker L.cech, L.ι₀ p.1.1 = -L.ι₁ p.1.2 := fun p ↦
    eq_neg_of_add_eq_zero_left p.2
  refine ⟨LinearEquiv.ofBijective ((L.ι₀.comp ((LinearMap.fst K _ _).comp
    (LinearMap.ker L.cech).subtype)).codRestrict L.sections fun p ↦
      ⟨⟨p.1.1, rfl⟩, -p.1.2, by rw [map_neg, ← hker p]; rfl⟩) ⟨fun p q hpq ↦ ?_, fun y ↦ ?_⟩⟩
  · have h : L.ι₀ p.1.1 = L.ι₀ q.1.1 := congrArg Subtype.val hpq
    have h' : L.ι₁ p.1.2 = L.ι₁ q.1.2 := neg_injective (by rw [← hker, ← hker, h])
    exact Subtype.ext (Prod.ext (L.injective₀ h) (L.injective₁ h'))
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := y.2
    exact ⟨⟨(a, -b), by simp [cech, ha, hb]⟩, Subtype.ext ha⟩

omit [IsAlgClosed k] in
/-- The dimension of the space of sections. -/
theorem h0_eq : L.h0 = Module.finrank K L.sections :=
  L.exists_equiv_sections.some.finrank_eq

variable (L) in
omit [IsAlgClosed k] in
/-- The space of sections is finite dimensional. -/
theorem finite_sections : Module.Finite K L.sections :=
  have := L.finite_ker
  Module.Finite.equiv L.exists_equiv_sections.some

omit [IsAlgClosed k] in
theorem sections_eq_bot_iff : L.sections = ⊥ ↔ L.h0 = 0 := by
  have := L.finite_sections
  rw [h0_eq, Submodule.finrank_eq_zero]

omit [IsAlgClosed k] in
/-- The first cohomology vanishes exactly when the Čech map is onto. -/
theorem h1_eq_zero_iff : L.h1 = 0 ↔ Function.Surjective L.cech := by
  have := L.finite_coker
  rw [h1, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]

variable (L) in
/-- The overlap module of a bundle over a field is not zero. -/
theorem exists_ne_zero : ∃ x : L.M, x ≠ 0 := by
  have := C.isDomain (K := K)
  obtain ⟨φ, m, hm⟩ := exists_dual_apply_notMem (M := L.M)
    (bot_ne_top : (⊥ : Ideal (K ⊗[k] C.A)) ≠ ⊤)
  exact ⟨m, fun h ↦ hm (by rw [h, map_zero]; exact zero_mem _)⟩

namespace Hom

variable (f : Hom L L')

omit [IsAlgClosed k] in
/-- Morphisms carry sections to sections. -/
theorem map_mem_sections {y : L.M} (hy : y ∈ L.sections) : f.map y ∈ L'.sections := by
  obtain ⟨⟨a, rfl⟩, b, hb⟩ := hy
  exact ⟨⟨_, (f.map_ι₀ a).symm⟩, f.map₁ b, by rw [← f.map_ι₁, hb]⟩

omit [IsAlgClosed k] in
/-- An injective morphism does not lower the dimension of the space of sections. -/
theorem h0_le (hf : Function.Injective f.map) : L.h0 ≤ L'.h0 := by
  have := L'.finite_sections
  rw [h0_eq, h0_eq]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (f.map.restrictScalars K).restrict fun y ↦ f.map_mem_sections (y := y))
    fun y z h ↦ Subtype.ext (hf (congrArg Subtype.val h))

/-- An injective morphism has finite dimensional cokernel on the overlap. -/
theorem finite_coker_map (hf : Function.Injective f.map) :
    Module.Finite K (L'.M ⧸ LinearMap.range (f.map.restrictScalars K)) := by
  have := C.isDomain (K := K)
  obtain ⟨x, hx⟩ := L.exists_ne_zero
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_smul_mem_span (B := K ⊗[k] C.A)
    fun hfx ↦ hx (hf (hfx.trans (map_zero f.map).symm))
  have := C.finite_quotient ha
  exact finite_quotient_of_forall_smul_mem (LinearMap.range f.map) a fun m ↦
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (LinearMap.mem_range_self f.map x)) (h m)

/-- An injective morphism has finite dimensional cokernel on the first chart. -/
theorem finite_coker_map₀ (hf : Function.Injective f.map) :
    Module.Finite K (L'.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars K)) := by
  have := C.isDomain₀ (K := K)
  obtain ⟨φ, x, hx⟩ := exists_dual_apply_notMem (M := L.M₀)
    (bot_ne_top : (⊥ : Ideal (K ⊗[k] C.A₀)) ≠ ⊤)
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_smul_mem_span (B := K ⊗[k] C.A₀)
    fun hfx ↦ hx (by
      rw [show x = 0 from f.injective_map₀ hf (hfx.trans (map_zero f.map₀).symm), map_zero]
      exact zero_mem _)
  have := C.finite_quotient₀ ha
  exact finite_quotient_of_forall_smul_mem (LinearMap.range f.map₀) a fun m ↦
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (LinearMap.mem_range_self f.map₀ x)) (h m)

/-- An injective morphism has finite dimensional cokernel on the second chart. -/
theorem finite_coker_map₁ (hf : Function.Injective f.map) :
    Module.Finite K (L'.M₁ ⧸ LinearMap.range (f.map₁.restrictScalars K)) := by
  have := C.isDomain₁ (K := K)
  obtain ⟨φ, x, hx⟩ := exists_dual_apply_notMem (M := L.M₁)
    (bot_ne_top : (⊥ : Ideal (K ⊗[k] C.A₁)) ≠ ⊤)
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_smul_mem_span (B := K ⊗[k] C.A₁)
    fun hfx ↦ hx (by
      rw [show x = 0 from f.injective_map₁ hf (hfx.trans (map_zero f.map₁).symm), map_zero]
      exact zero_mem _)
  have := C.finite_quotient₁ ha
  exact finite_quotient_of_forall_smul_mem (LinearMap.range f.map₁) a fun m ↦
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (LinearMap.mem_range_self f.map₁ x)) (h m)

/-- A finite dimensional quotient of the overlap is spanned by a chart. -/
theorem exists_sub_mem_range_of_chart (hf : Function.Injective f.map) {M₀ : Type u}
    [AddCommGroup M₀] [Module K M₀] (ι : M₀ →ₗ[K] L'.M) (v : (K ⊗[k] C.A)ˣ)
    (hv : ∀ p, (v : K ⊗[k] C.A) • ι p ∈ LinearMap.range ι)
    (hpow : ∀ m, ∃ n : ℕ, (v : K ⊗[k] C.A) ^ n • m ∈ LinearMap.range ι) (y : L'.M) :
    ∃ p, y - ι p ∈ LinearMap.range f.map := by
  let N := LinearMap.range f.map
  have : Module.Finite K (L'.M ⧸ N.restrictScalars K) := f.finite_coker_map hf
  have : Module.Finite K (L'.M ⧸ N) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv K N)
  let mk : L'.M →ₗ[K] L'.M ⧸ N := N.mkQ.restrictScalars K
  let T : (L'.M ⧸ N) →ₗ[K] L'.M ⧸ N :=
    (LinearMap.lsmul (K ⊗[k] C.A) (L'.M ⧸ N) (v : K ⊗[k] C.A)).restrictScalars K
  have hT : ∀ (n : ℕ) q, T^[n] q = (v : K ⊗[k] C.A) ^ n • q := fun n q ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact smul_smul (v : K ⊗[k] C.A) ((v : K ⊗[k] C.A) ^ n) q
  have htop : LinearMap.range (mk.comp ι) = ⊤ :=
    eq_top_of_forall_exists_iterate_mem _ T
      (fun a b hab ↦ v.isUnit.smul_left_cancel.1 hab)
      (fun q ⟨p, hp⟩ ↦ by
        obtain ⟨p', hp'⟩ := hv p
        exact ⟨p', by rw [LinearMap.comp_apply, hp', ← hp]; rfl⟩)
      fun q ↦ by
        obtain ⟨m, rfl⟩ := N.mkQ_surjective q
        obtain ⟨n, p, hp⟩ := hpow m
        exact ⟨n, p, by rw [hT, LinearMap.comp_apply, hp]; rfl⟩
  obtain ⟨p, hp⟩ := LinearMap.range_eq_top.1 htop (mk y)
  exact ⟨p, (Submodule.Quotient.eq N).1 hp.symm⟩

/-- Modulo an injective morphism the overlap comes from the first chart. -/
theorem exists_sub_ι₀_mem_range (hf : Function.Injective f.map) (y : L'.M) :
    ∃ p, y - L'.ι₀ p ∈ LinearMap.range f.map :=
  f.exists_sub_mem_range_of_chart hf L'.ι₀ (C.coord K)
    (fun p ↦ ⟨((1 : K) ⊗ₜ[k] C.t) • p, by rw [L'.map_smul₀, C.res₀_tmul_t]⟩) L'.exists_pow₀ y

/-- Modulo an injective morphism the overlap comes from the second chart. -/
theorem exists_sub_ι₁_mem_range (hf : Function.Injective f.map) (y : L'.M) :
    ∃ p, y - L'.ι₁ p ∈ LinearMap.range f.map :=
  f.exists_sub_mem_range_of_chart hf L'.ι₁ (C.coord K)⁻¹
    (fun p ↦ ⟨((1 : K) ⊗ₜ[k] C.s) • p, by rw [L'.map_smul₁, C.res₁_tmul_s]⟩) L'.exists_pow₁ y

/-- A morphism is an isomorphism if it is bijective on the three modules. -/
structure IsIso : Prop where
  bijective : Function.Bijective f.map
  bijective₀ : Function.Bijective f.map₀
  bijective₁ : Function.Bijective f.map₁

variable {f}

/-- Isomorphic bundles have the same Euler characteristic. -/
theorem IsIso.euler_eq (h : f.IsIso) : L'.euler = L.euler := by
  have := f.finite_coker_map h.bijective.1
  have := f.finite_coker_map₀ h.bijective.1
  have := f.finite_coker_map₁ h.bijective.1
  have := Submodule.Quotient.subsingleton_iff.2
    (LinearMap.range_eq_top.2 h.bijective.2 : LinearMap.range (f.map.restrictScalars K) = ⊤)
  have := Submodule.Quotient.subsingleton_iff.2
    (LinearMap.range_eq_top.2 h.bijective₀.2 : LinearMap.range (f.map₀.restrictScalars K) = ⊤)
  have := Submodule.Quotient.subsingleton_iff.2
    (LinearMap.range_eq_top.2 h.bijective₁.2 : LinearMap.range (f.map₁.restrictScalars K) = ⊤)
  rw [euler_eq_add L L' f h.bijective.1]
  simp [Module.finrank_zero_of_subsingleton]

omit [IsAlgClosed k] in
/-- Isomorphic bundles have spaces of sections of the same dimension. -/
theorem IsIso.h0_eq (h : f.IsIso) : L'.h0 = L.h0 := by
  refine le_antisymm ?_ (f.h0_le h.bijective.1)
  have := L.finite_sections
  rw [Bundle.h0_eq, Bundle.h0_eq]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := ((LinearEquiv.ofBijective (f.map.restrictScalars K) h.bijective).symm.toLinearMap.comp
      L'.sections.subtype).codRestrict L.sections fun y ↦ ?_)
    fun y z hyz ↦ Subtype.ext ((LinearEquiv.ofBijective (f.map.restrictScalars K)
      h.bijective).symm.injective (congrArg Subtype.val hyz))
  obtain ⟨⟨p, hp⟩, q, hq⟩ := y.2
  obtain ⟨p, rfl⟩ := h.bijective₀.2 p
  obtain ⟨q, rfl⟩ := h.bijective₁.2 q
  rw [← f.map_ι₀] at hp
  rw [← f.map_ι₁] at hq
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe]
  exact ⟨⟨p, ((LinearEquiv.eq_symm_apply _).2 hp)⟩, q, (LinearEquiv.eq_symm_apply _).2 hq⟩

/-- Isomorphic bundles have first cohomology of the same dimension. -/
theorem IsIso.h1_eq (h : f.IsIso) : L'.h1 = L.h1 := by
  have := L.euler_eq
  have := L'.euler_eq
  have := h.euler_eq
  have := h.h0_eq
  omega

variable (f) in
/-- An injective morphism between bundles of the same Euler characteristic is an isomorphism. -/
theorem isIso_of_euler_eq (hf : Function.Injective f.map) (he : L'.euler = L.euler) : f.IsIso := by
  have hc := f.finite_coker_map hf
  have h₀ := f.finite_coker_map₀ hf
  have h₁ := f.finite_coker_map₁ hf
  have hadd := euler_eq_add L L' f hf
  have le₀ : Module.finrank K (L'.M ⧸ LinearMap.range (f.map.restrictScalars K)) ≤
      Module.finrank K (L'.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars K)) := by
    refine LinearMap.finrank_le_finrank_of_surjective (f := Submodule.mapQ _ _ L'.ι₀ ?_) fun q ↦ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨L.ι₀ p, f.map_ι₀ p⟩
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨p, hp⟩ := f.exists_sub_ι₀_mem_range hf y
      exact ⟨Submodule.Quotient.mk p, ((Submodule.Quotient.eq _).2 hp).symm⟩
  have le₁ : Module.finrank K (L'.M ⧸ LinearMap.range (f.map.restrictScalars K)) ≤
      Module.finrank K (L'.M₁ ⧸ LinearMap.range (f.map₁.restrictScalars K)) := by
    refine LinearMap.finrank_le_finrank_of_surjective (f := Submodule.mapQ _ _ L'.ι₁ ?_) fun q ↦ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨L.ι₁ p, f.map_ι₁ p⟩
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨p, hp⟩ := f.exists_sub_ι₁_mem_range hf y
      exact ⟨Submodule.Quotient.mk p, ((Submodule.Quotient.eq _).2 hp).symm⟩
  refine ⟨⟨hf, ?_⟩, ⟨f.injective_map₀ hf, ?_⟩, f.injective_map₁ hf, ?_⟩
  · change Function.Surjective (f.map.restrictScalars K)
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
      ← Module.finrank_zero_iff (R := K)]
    omega
  · change Function.Surjective (f.map₀.restrictScalars K)
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
      ← Module.finrank_zero_iff (R := K)]
    omega
  · change Function.Surjective (f.map₁.restrictScalars K)
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
      ← Module.finrank_zero_iff (R := K)]
    omega

end Hom

omit [IsAlgClosed k] in
/-- A section gives a morphism from the structure bundle. -/
theorem exists_hom_trivial {y : L.M} (hy : y ∈ L.sections) :
    ∃ f : Hom (trivial C K) L, f.map (1 : K ⊗[k] C.A) = y := by
  obtain ⟨⟨p, hp⟩, q, hq⟩ := hy
  refine ⟨⟨LinearMap.toSpanSingleton (K ⊗[k] C.A₀) L.M₀ p,
    LinearMap.toSpanSingleton (K ⊗[k] C.A₁) L.M₁ q,
    LinearMap.toSpanSingleton (K ⊗[k] C.A) L.M y, fun (a : K ⊗[k] C.A₀) ↦ ?_,
    fun (a : K ⊗[k] C.A₁) ↦ ?_⟩, one_smul _ _⟩
  · change C.res₀ K a • y = L.ι₀ (a • p)
    rw [L.map_smul₀, hp]
  · change C.res₁ K a • y = L.ι₁ (a • q)
    rw [L.map_smul₁, hq]

/-- A bundle of degree zero with a section is trivial. -/
theorem exists_isIso_of_euler_eq (he : L.euler = (trivial C K).euler) (h : L.h0 ≠ 0) :
    ∃ f : Hom (trivial C K) L, f.IsIso := by
  have := C.isDomain (K := K)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt sections_eq_bot_iff.1 h)
  obtain ⟨f, hf⟩ := exists_hom_trivial hy
  have hmap : ∀ b : K ⊗[k] C.A, f.map b = b • y := fun b ↦ by
    rw [← hf]
    exact (congrArg f.map (mul_one b).symm).trans (f.map.map_smul b (1 : K ⊗[k] C.A))
  refine ⟨f, f.isIso_of_euler_eq ((injective_iff_map_eq_zero f.map).2 fun b hb ↦ ?_) he⟩
  by_contra hb0
  exact hy0 (eq_zero_of_smul_eq_zero hb0 ((hmap b).symm.trans hb))

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
