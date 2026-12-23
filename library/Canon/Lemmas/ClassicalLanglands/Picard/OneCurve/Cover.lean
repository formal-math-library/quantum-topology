import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Boundary
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Constants
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Degree
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartSection

/-!
# A translate with a chart section

A bundle of degree the genus has a translate by points of the overlap with a chart section: after
adding many points the sections generate at the boundary, and removing generic ones leaves a single
section, non-zero at the boundary, whose divisor has a basis of functions of the curve.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_translate_isChartSection`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

namespace TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {K : Type u} [Field K] [Algebra k K]

/-- Functions of the curve give a basis of every finite dimensional quotient over `K`. -/
theorem exists_basis_quotient (I : Submodule K (K ⊗[k] C.A))
    [Module.Finite K ((K ⊗[k] C.A) ⧸ I)] {n : ℕ} (hn : Module.finrank K ((K ⊗[k] C.A) ⧸ I) = n) :
    ∃ (b : ULift.{u} (Fin n) → C.A) (β : Module.Basis (ULift.{u} (Fin n)) K ((K ⊗[k] C.A) ⧸ I)),
      ∀ j, β j = Submodule.Quotient.mk ((1 : K) ⊗ₜ[k] b j) := by
  let v : C.A → (K ⊗[k] C.A) ⧸ I := fun a ↦ Submodule.Quotient.mk ((1 : K) ⊗ₜ[k] a)
  have hv : ⊤ ≤ Submodule.span K (Set.range v) := fun q _ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I q
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
    | tmul r a =>
      rw [show r ⊗ₜ[k] a = r • ((1 : K) ⊗ₜ[k] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent K (Set.range v)
  let β₀ := Module.Basis.mk hli (by rw [Subtype.range_coe]; exact hspan.symm ▸ hv)
  let := FiniteDimensional.fintypeBasisIndex β₀
  have hc : Fintype.card s = Fintype.card (ULift.{u} (Fin n)) := by
    rw [← Module.finrank_eq_card_basis β₀, hn, Fintype.card_ulift, Fintype.card_fin]
  let σ := Fintype.equivOfCardEq hc
  choose a ha using fun j ↦ hs (σ.symm j).2
  exact ⟨a, β₀.reindex σ, fun j ↦ by
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact (ha j).symm⟩

namespace Bundle

variable [IsAlgClosed k] {L : C.Bundle K}

/-- A bundle of degree the genus without higher cohomology and with one section, non-zero at the
boundary, has a chart section for some family of functions. -/
theorem GeneratesAtBoundary.exists_isChartSection (hL : L.GeneratesAtBoundary) (h0 : L.h0 = 1)
    (h1 : L.h1 = 0) (he : L.euler = (trivial C K).euler + (trivial C K).h1) :
    ∃ (c : L.M₀ × L.M₁) (b : ULift.{u} (Fin (trivial C K).h1) → C.A), L.IsChartSection c b := by
  classical
  have := C.isDomain (K := K)
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt sections_eq_bot_iff.1 (show L.h0 ≠ 0 by omega))
  have hline : ∀ z ∈ L.sections, ∃ r : K, r • y = z := fun z hz ↦ by
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨y, hy⟩ : L.sections)
      fun h ↦ hy0 (congrArg Subtype.val h)).1 (h0_eq.symm.trans h0) ⟨z, hz⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  obtain ⟨⟨p, hp⟩, q, hq⟩ := hy
  have hc : L.cech (p, -q) = 0 := by simp [cech, hp, hq]
  let ψ := L.evalCosection (p, -q) hc
  have hψ : ψ.AvoidsBoundary := by
    constructor
    · by_contra hne
      obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨p', φ, hp', hφ⟩ := hL.exists₀ P hP
        (hle (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)))
      obtain ⟨r, hr⟩ := hline _ hp'
      rw [← hp, ← map_smul] at hr
      rw [← L.injective₀ hr, LinearMap.map_smul_of_tower] at hφ
      exact hφ (Submodule.smul_of_tower_mem P r (hle (Submodule.mem_sup_left ⟨φ, rfl⟩)))
    · by_contra hne
      obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨p', φ, hp', hφ⟩ := hL.exists₁ P hP
        (hle (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)))
      obtain ⟨r, hr⟩ := hline _ hp'
      rw [← hq, ← map_smul] at hr
      rw [← L.injective₁ hr, LinearMap.map_smul_of_tower] at hφ
      exact hφ (Submodule.smul_of_tower_mem P r (hle (Submodule.mem_sup_left
        ⟨φ, congrArg φ (neg_neg q)⟩)))
  have hinj : Function.Injective ψ.map := (injective_iff_map_eq_zero ψ.map).2
    fun (φ : Module.Dual (K ⊗[k] C.A) L.M) hφ ↦ LinearMap.ext fun m ↦ by
      by_contra hm
      refine hy0 (eq_zero_of_smul_eq_zero hm ?_)
      rw [← hp, ← dual_apply_smul_comm φ (L.ι₀ p) m, show φ (L.ι₀ p) = 0 from hφ, zero_smul]
  let I : Submodule K (K ⊗[k] C.A) := LinearMap.range (ψ.map.restrictScalars K)
  let e := Submodule.Quotient.restrictScalarsEquiv K (LinearMap.range ψ.map)
  have hfin : Module.Finite K ((K ⊗[k] C.A) ⧸ LinearMap.range ψ.map) := hψ.finite_quotient
  have hbij₀ : Function.Bijective (Submodule.mapQ
      ((LinearMap.range ψ.map₀).restrictScalars K) ((LinearMap.range ψ.map).restrictScalars K)
      (C.res₀ K).toLinearMap fun x hx ↦ (hψ.range₀ x).1 hx) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      exact (Submodule.Quotient.mk_eq_zero _).2
        ((hψ.range₀ x).2 ((Submodule.Quotient.mk_eq_zero _).1 hz))
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨a, ha⟩ := ψ.toHom.exists_sub_ι₀_mem_range hinj x
      exact ⟨Submodule.Quotient.mk a, ((Submodule.Quotient.eq _).2 ha).symm⟩
  have hbij₁ : Function.Bijective (Submodule.mapQ
      ((LinearMap.range ψ.map₁).restrictScalars K) ((LinearMap.range ψ.map).restrictScalars K)
      (C.res₁ K).toLinearMap fun x hx ↦ (hψ.range₁ x).1 hx) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      exact (Submodule.Quotient.mk_eq_zero _).2
        ((hψ.range₁ x).2 ((Submodule.Quotient.mk_eq_zero _).1 hz))
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨a, ha⟩ := ψ.toHom.exists_sub_ι₁_mem_range hinj x
      exact ⟨Submodule.Quotient.mk a, ((Submodule.Quotient.eq _).2 ha).symm⟩
  let e₀ := (Submodule.Quotient.restrictScalarsEquiv K (LinearMap.range ψ.map₀)).symm ≪≫ₗ
    LinearEquiv.ofBijective _ hbij₀ ≪≫ₗ e
  let e₁ := (Submodule.Quotient.restrictScalarsEquiv K (LinearMap.range ψ.map₁)).symm ≪≫ₗ
    LinearEquiv.ofBijective _ hbij₁ ≪≫ₗ e
  obtain ⟨f, hf⟩ := exists_hom_trivial (L := L) (y := y) ⟨⟨p, hp⟩, q, hq⟩
  have hmap : ∀ b : K ⊗[k] C.A, f.map b = b • y := fun b ↦ by
    rw [← hf]
    exact (congrArg f.map (mul_one b).symm).trans (f.map.map_smul b (1 : K ⊗[k] C.A))
  have hfinj : Function.Injective f.map := (injective_iff_map_eq_zero f.map).2 fun b hb ↦ by
    by_contra hb0
    exact hy0 (eq_zero_of_smul_eq_zero hb0 ((hmap b).symm.trans hb))
  have hmap₀ : ∀ a : K ⊗[k] C.A₀, f.map₀ a = a • p := fun a ↦ L.injective₀ <|
    ((f.map_ι₀ a).symm.trans (hmap _)).trans
      ((congrArg (C.res₀ K a • ·) hp.symm).trans (L.map_smul₀ a p).symm)
  have hmap₁ : ∀ a : K ⊗[k] C.A₁, f.map₁ a = a • q := fun a ↦ L.injective₁ <|
    ((f.map_ι₁ a).symm.trans (hmap _)).trans
      ((congrArg (C.res₁ K a • ·) hq.symm).trans (L.map_smul₁ a q).symm)
  have d₂ : Module.finrank K (L.M ⧸ LinearMap.range (f.map.restrictScalars K)) =
      Module.finrank K ((K ⊗[k] C.A) ⧸ LinearMap.range ψ.map) := by
    have : Module.Finite K
        ((K ⊗[k] C.A) ⧸ LinearMap.range (Module.Dual.eval (K ⊗[k] C.A) L.M (L.ι₀ p))) := hfin
    refine Eq.trans ?_ (finrank_quotient_smul_top (M := L.M)
      (LinearMap.range (Module.Dual.eval (K ⊗[k] C.A) L.M (L.ι₀ p))))
    refine (Submodule.quotEquivOfEq _ _ ?_).finrank_eq
    rw [range_eval_smul_top, hp]
    ext z
    exact ⟨fun ⟨b, hb⟩ ↦ Submodule.mem_span_singleton.2 ⟨b, (hmap b).symm.trans hb⟩,
      fun hz ↦ let ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hz
        ⟨b, (hmap b).trans hb⟩⟩
  have d₀ : Module.finrank K (L.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars K)) =
      Module.finrank K ((K ⊗[k] C.A) ⧸ LinearMap.range ψ.map) := by
    have : Module.Finite K
        ((K ⊗[k] C.A₀) ⧸ LinearMap.range (Module.Dual.eval (K ⊗[k] C.A₀) L.M₀ p)) :=
      Module.Finite.equiv e₀.symm
    refine Eq.trans ?_ ((finrank_quotient_smul_top (M := L.M₀)
      (LinearMap.range (Module.Dual.eval (K ⊗[k] C.A₀) L.M₀ p))).trans e₀.finrank_eq)
    refine (Submodule.quotEquivOfEq _ _ ?_).finrank_eq
    rw [range_eval_smul_top]
    ext z
    exact ⟨fun ⟨b, hb⟩ ↦ Submodule.mem_span_singleton.2 ⟨b, (hmap₀ b).symm.trans hb⟩,
      fun hz ↦ let ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hz
        ⟨b, (hmap₀ b).trans hb⟩⟩
  have d₁ : Module.finrank K (L.M₁ ⧸ LinearMap.range (f.map₁.restrictScalars K)) =
      Module.finrank K ((K ⊗[k] C.A) ⧸ LinearMap.range ψ.map) := by
    have : Module.Finite K
        ((K ⊗[k] C.A₁) ⧸ LinearMap.range (Module.Dual.eval (K ⊗[k] C.A₁) L.M₁ (- -q))) :=
      Module.Finite.equiv e₁.symm
    refine Eq.trans ?_ ((finrank_quotient_smul_top (M := L.M₁)
      (LinearMap.range (Module.Dual.eval (K ⊗[k] C.A₁) L.M₁ (- -q)))).trans e₁.finrank_eq)
    refine (Submodule.quotEquivOfEq _ _ ?_).finrank_eq
    rw [range_eval_smul_top, neg_neg]
    ext z
    exact ⟨fun ⟨b, hb⟩ ↦ Submodule.mem_span_singleton.2 ⟨b, (hmap₁ b).symm.trans hb⟩,
      fun hz ↦ let ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hz
        ⟨b, (hmap₁ b).trans hb⟩⟩
  have := f.finite_coker_map hfinj
  have := f.finite_coker_map₀ hfinj
  have := f.finite_coker_map₁ hfinj
  have hadd := euler_eq_add (trivial C K) L f hfinj
  rw [d₀, d₁, d₂] at hadd
  have : Module.Finite K ((K ⊗[k] C.A) ⧸ I) := Module.Finite.equiv e.symm
  obtain ⟨b, β, hβ⟩ := exists_basis_quotient I (n := (trivial C K).h1)
    (e.finrank_eq.trans (by omega))
  have hsum : ∀ a : ULift.{u} (Fin (trivial C K).h1) → K,
      I.mkQ (∑ j, a j ⊗ₜ[k] b j) = ∑ j, a j • β j := fun a ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hβ, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  refine ⟨(p, -q), b, ⟨⟨hc, h1_eq_zero_iff.1 h1, fun r hr ↦ ?_, fun z hz ↦ ?_⟩, ?_, ?_, ?_⟩⟩
  · by_contra hr0
    refine hy0 ?_
    rw [← hp, show p = 0 from (smul_eq_zero.1 (congrArg Prod.fst hr)).resolve_left hr0, map_zero]
  · have hz' : L.ι₀ z.1 = -L.ι₁ z.2 := eq_neg_of_add_eq_zero_left hz
    obtain ⟨r, hr⟩ := hline (L.ι₀ z.1) ⟨⟨_, rfl⟩, -z.2, (map_neg L.ι₁ z.2).trans hz'.symm⟩
    refine Submodule.mem_span_singleton.2 ⟨r, Prod.ext (L.injective₀ ?_) (L.injective₁ ?_)⟩
    · simp [hp, hr]
    · simp [hq, hr, hz']
  · exact hψ.sup₀
  · convert hψ.sup₁ using 2
    exact ((congrArg LinearMap.range (map_neg _ (-q))).trans (LinearMap.range_neg _)).symm
  · refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨a, φ⟩ h ↦ ?_, fun x ↦ ?_⟩
    · rw [combinationEval_apply] at h
      have h' := congrArg I.mkQ h
      have hφ : I.mkQ (φ (L.ι₀ p)) = 0 := (Submodule.Quotient.mk_eq_zero I).2 ⟨φ, rfl⟩
      rw [map_add, hsum, hφ, add_zero, map_zero] at h'
      obtain rfl : a = 0 := funext (Fintype.linearIndependent_iff.1 β.linearIndependent a h')
      simp only [Pi.zero_apply, TensorProduct.zero_tmul, Finset.sum_const_zero, zero_add] at h
      exact Prod.ext rfl (hinj (h.trans (map_zero ψ.map).symm))
    · obtain ⟨(φ : Module.Dual (K ⊗[k] C.A) L.M), hφ⟩ :
          x - ∑ j, β.repr (I.mkQ x) j ⊗ₜ[k] b j ∈ I := by
        refine (Submodule.Quotient.mk_eq_zero I).1 ?_
        change I.mkQ _ = 0
        rw [map_sub, hsum, β.sum_repr, sub_self]
      refine ⟨(fun j ↦ β.repr (I.mkQ x) j, φ), ?_⟩
      rw [combinationEval_apply, show φ (L.ι₀ (p, -q).1) = _ from hφ]
      abel

/-- A bundle of degree the genus has a translate by points of the overlap with a chart section. -/
theorem exists_translate_isChartSection
    (he : L.euler = (trivial C K).euler + (trivial C K).h1) :
    ∃ (E E' : List (C.A →ₐ[k] k)), E.length = E'.length ∧
      ∃ (c : ((L.addPoints E).removePoints E').M₀ × ((L.addPoints E).removePoints E').M₁)
        (b : ULift.{u} (Fin (trivial C K).h1) → C.A),
        ((L.addPoints E).removePoints E').IsChartSection c b := by
  have := C.infinite_point
  set g := (trivial C K).h1 with hg
  set n := g + 1 + (L.rescale (C.coord K) 1).euler.natAbs +
    (L.rescale 1 (C.coord K)⁻¹).euler.natAbs with hn
  let E : List (C.A →ₐ[k] k) := List.replicate n (Classical.arbitrary _)
  have hlen : E.length = n := List.length_replicate
  have heN := L.euler_addPoints E
  have hsurj : ∀ v w : (K ⊗[k] C.A)ˣ, (g : ℤ) < (L.rescale v w).euler + n →
      Function.Surjective ((L.addPoints E).rescale v w).cech := fun v w hlt ↦
    h1_eq_zero_iff.1 (h1_eq_zero_of_lt_euler (by rw [euler_rescale_addPoints, hlen]; omega))
  have hgen := generatesAtBoundary_of_surjective
    (hsurj (C.coord K) 1 (by omega)) (hsurj 1 (C.coord K)⁻¹ (by omega))
  have htriv := (trivial C K).euler_eq
  have h0 : (trivial C K).h0 = 1 := h0_trivial
  have h1N : (L.addPoints E).h1 = 0 := h1_eq_zero_of_lt_euler (by omega)
  have h0N : (L.addPoints E).h0 = n + 1 := by
    have := (L.addPoints E).euler_eq
    omega
  obtain ⟨E', hE', hgen', h0', h1'⟩ := hgen.exists_removePoints n h0N h1N
  refine ⟨E, E', hlen.trans hE'.symm, hgen'.exists_isChartSection h0' h1' ?_⟩
  rw [euler_removePoints, heN, hlen, hE', he]
  ring

end Bundle

end TwoChartCurve

end ClassicalLanglands.Picard
