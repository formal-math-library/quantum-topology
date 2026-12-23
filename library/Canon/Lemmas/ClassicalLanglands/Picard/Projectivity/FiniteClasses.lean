import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.Effective
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.VanishingSubbundle
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.TensorIso

/-!
# Bundles of bounded degree with a section vanishing in a given finite set

Up to isomorphism finitely many bundles of a given degree have a non-zero section whose zeros on
the overlap lie in a given finite set: such a section loses one zero at a time, at one of
finitely many points.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_finite_classes`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k}

/-- The second chart has finitely many points off the overlap. -/
theorem finite_setOf_apply_s_eq_zero : {e : C.A₁ →ₐ[k] k | e C.s = 0}.Finite := by
  have hs : C.s ≠ 0 := fun h ↦ by
    have h1 := C.mul_eq_one
    rw [h, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  have := finite_quotient_span_of_finite_aeval C.finite₁ hs
  have : Finite ((C.A₁ ⧸ Ideal.span {C.s}) →ₐ[k] k) :=
    Cardinal.lt_aleph0_iff_finite.1 ((cardinalMk_algHom k _ k).trans_lt Cardinal.natCast_lt_aleph0)
  refine (Set.finite_range fun φ : (C.A₁ ⧸ Ideal.span {C.s}) →ₐ[k] k ↦
    φ.comp (Ideal.Quotient.mkₐ k _)).subset fun e he ↦ ?_
  refine ⟨Ideal.Quotient.liftₐ _ e fun y hy ↦ ?_, Ideal.Quotient.liftₐ_comp _ _ _⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  rw [map_mul, show e C.s = 0 from he, mul_zero]

namespace Bundle

variable [IsAlgClosed k]

/-- A bijective morphism as an isomorphism. -/
noncomputable def Hom.IsIso.toIso {L L' : C.Bundle k} {f : Hom L L'} (h : f.IsIso) :
    Iso L L' where
  equiv₀ := LinearEquiv.ofBijective f.map₀ h.bijective₀
  equiv₁ := LinearEquiv.ofBijective f.map₁ h.bijective₁
  equiv := LinearEquiv.ofBijective f.map h.bijective
  equiv_ι₀ := f.map_ι₀
  equiv_ι₁ := f.map_ι₁

omit [IsAlgClosed k] in
/-- A morphism carries sections vanishing at a point to such sections. -/
theorem Hom.map_mem_vanishingAt {L L' : C.Bundle k} (f : Hom L L') {g : C.A →ₐ[k] k} {z : L.M}
    (hz : z ∈ L.vanishingAt g) : f.map z ∈ L'.vanishingAt g := by
  rw [mem_vanishingAt_iff] at hz ⊢
  refine Submodule.smul_induction_on hz (fun a ha m _ ↦ ?_) fun a b ha hb ↦ ?_
  · rw [map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · rw [map_add]
    exact add_mem ha hb

/-- A zero on the second chart of a section with zeros on the overlap in `T` lies over `T` or off
the overlap, and removing it keeps the property. -/
theorem exists_section_tensor_ofSection {T : Set (C.A →ₐ[k] k)} {L : C.Bundle k}
    (f : Hom (trivial C k) L) (hf : Function.Injective f.map) (h₁ : ¬ Function.Surjective f.map₁)
    (hT : ∀ g, f.map (1 : k ⊗[k] C.A) ∈ L.vanishingAt g → g ∈ T) :
    ∃ e : C.A₁ →ₐ[k] k, e ∈ (fun g : C.A →ₐ[k] k ↦ g.comp C.i₁) '' T ∪ {e | e C.s = 0} ∧
      ∃ z ∈ (L.tensor (ofSection C e)).sections, z ≠ 0 ∧
        ∀ g, z ∈ (L.tensor (ofSection C e)).vanishingAt g → g ∈ T := by
  have := C.isDomain (K := k)
  obtain ⟨e, hmem⟩ := exists_mem_sectionIdeal₁_smul_top f h₁
  obtain ⟨z, hz, hzy⟩ := exists_mem_sections_removeSectionHom_eq f hmem
  refine ⟨e, ?_, z, hz, fun h0 ↦ ?_,
    fun g hg ↦ hT g (hzy ▸ (L.removeSectionHom e).map_mem_vanishingAt hg)⟩
  · by_cases hs : e C.s = 0
    · exact Or.inr hs
    refine Or.inl ?_
    let ψ : k ≃ₐ[k] Localization.Away (e C.s) :=
      IsLocalization.atUnit k (Localization.Away (e C.s)) _ (isUnit_iff_ne_zero.2 hs)
    let g : C.A →ₐ[k] k := ψ.symm.toAlgHom.comp (C.sectionOverlap e)
    have hg : g.comp C.i₁ = e := AlgHom.ext fun a ↦ ψ.injective (by
      change ψ (ψ.symm _) = ψ (e a)
      rw [ψ.apply_symm_apply]
      exact (C.sectionOverlap_i₁ e a).trans (ψ.commutes (e a)).symm)
    have he : C.evalOverlap g = C.evalAt (K := k) g :=
      Algebra.TensorProduct.ext' fun r a ↦ by simp [evalOverlap, evalAt]
    rw [← hg] at hmem
    refine ⟨g, hT g ?_, hg⟩
    have hy : f.map (1 : k ⊗[k] C.A) = L.ι₁ (f.map₁ (1 : k ⊗[k] C.A₁)) :=
      (congrArg f.map (map_one (C.res₁ k)).symm).trans (f.map_ι₁ (1 : k ⊗[k] C.A₁))
    rw [hy, mem_vanishingAt_iff]
    refine Submodule.smul_induction_on hmem (fun a ha m _ ↦ ?_) fun a b ha hb ↦ ?_
    · rw [L.map_smul₁]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      rw [sectionIdeal₁_comp, he] at ha
      exact ha
    · rw [map_add]
      exact add_mem ha hb
  · rw [h0, map_zero] at hzy
    have h10 : (1 : k ⊗[k] C.A) = 0 := hf (hzy.symm.trans (map_zero f.map).symm)
    exact one_ne_zero h10

/-- Up to isomorphism finitely many bundles of degree `m` have a non-zero section with zeros on
the overlap only in a given finite set. -/
theorem exists_finite_classes {T : Set (C.A →ₐ[k] k)} (hT : T.Finite) (m : ℕ) :
    ∃ S : Set (C.Bundle k), S.Finite ∧ ∀ L : C.Bundle k,
      L.euler = (trivial C k).euler + m → ∀ y ∈ L.sections, y ≠ 0 →
        (∀ g, y ∈ L.vanishingAt g → g ∈ T) → ∃ G ∈ S, Nonempty (Iso L G) := by
  induction m with
  | zero =>
    refine ⟨{trivial C k}, Set.finite_singleton _, fun L he y hy hy0 _ ↦ ?_⟩
    have h0 : L.h0 ≠ 0 := fun h ↦ hy0 (by
      rw [← Submodule.mem_bot (R := k), ← sections_eq_bot_iff.2 h]
      exact hy)
    obtain ⟨f, hf⟩ := exists_isIso_of_euler_eq (by simpa using he) h0
    exact ⟨_, rfl, ⟨hf.toIso.symm⟩⟩
  | succ m ih =>
    obtain ⟨S, hS, hSL⟩ := ih
    let B₁ : Set (C.A₁ →ₐ[k] k) := (fun g : C.A →ₐ[k] k ↦ g.comp C.i₁) '' T ∪ {e | e C.s = 0}
    let B₀ : Set (C.A₀ →ₐ[k] k) := (fun g : C.A →ₐ[k] k ↦ g.comp C.i₀) '' T ∪ {e | e C.t = 0}
    let B : Set ((C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)) := Sum.inl '' B₁ ∪ Sum.inr '' B₀
    have hB : B.Finite :=
      (((hT.image _).union C.finite_setOf_apply_s_eq_zero).image _).union
        (((hT.image _).union C.swap.finite_setOf_apply_s_eq_zero).image _)
    refine ⟨Set.image2 (fun G p ↦ G.tensor (ofPoint C p).dual) S B, hS.image2 _ hB,
      fun L he y hy hy0 hzero ↦ ?_⟩
    obtain ⟨f, hfy⟩ := exists_hom_trivial hy
    have := C.isDomain (K := k)
    have hmap : ∀ b : k ⊗[k] C.A, f.map b = b • y := fun b ↦ by
      rw [← hfy]
      exact (congrArg f.map (mul_one b).symm).trans (f.map.map_smul b (1 : k ⊗[k] C.A))
    have hf : Function.Injective f.map := (injective_iff_map_eq_zero f.map).2 fun b hb ↦ by
      by_contra hb0
      exact hy0 (eq_zero_of_smul_eq_zero hb0 ((hmap b).symm.trans hb))
    rw [← hfy] at hzero
    obtain ⟨p, hpB, z, hz, hz0, hzero'⟩ : ∃ p ∈ B, ∃ z ∈ (L.tensor (ofPoint C p)).sections,
        z ≠ 0 ∧ ∀ g, z ∈ (L.tensor (ofPoint C p)).vanishingAt g → g ∈ T := by
      by_cases h₁ : Function.Surjective f.map₁
      · have h₀ : ¬ Function.Surjective f.map₀ := fun h₀ ↦ by
          have := Hom.IsIso.euler_eq (f := f) ⟨⟨hf, fun x ↦ ?_⟩, ⟨f.injective_map₀ hf, h₀⟩,
            f.injective_map₁ hf, h₁⟩
          · omega
          obtain ⟨n, q, hq⟩ := L.exists_pow₀ x
          obtain ⟨q, rfl⟩ := h₀ q
          refine ⟨(↑((C.coord k) ^ n)⁻¹ : k ⊗[k] C.A) • (trivial C k).ι₀ q, ?_⟩
          rw [_root_.map_smul, f.map_ι₀, hq, smul_smul, ← Units.val_pow_eq_pow_val,
            Units.inv_mul, one_smul]
        obtain ⟨e, he', z, hz, hz0, hzT⟩ := exists_section_tensor_ofSection (C := C.swap)
          (L := L.swap) ⟨f.map₁, f.map₀, f.map, f.map_ι₁, f.map_ι₀⟩ hf h₀ hzero
        exact ⟨.inr e, Or.inr ⟨e, he', rfl⟩, z, ⟨hz.2, hz.1⟩, hz0, hzT⟩
      · obtain ⟨e, he', z, hz, hz0, hzT⟩ := exists_section_tensor_ofSection f hf h₁ hzero
        exact ⟨.inl e, Or.inl ⟨e, he', rfl⟩, z, hz, hz0, hzT⟩
    have heul := L.euler_tensor_ofPoint p
    obtain ⟨G, hG, ⟨φ⟩⟩ :=
      hSL (L.tensor (ofPoint C p)) (by push_cast at he ⊢; omega) z hz hz0 hzero'
    exact ⟨_, ⟨G, hG, p, hpB, rfl⟩,
      ⟨(tensorTensorDual (ofPoint C p)).symm.trans (φ.tensor (Iso.refl _))⟩⟩

end Bundle

end ClassicalLanglands.Picard.TwoChartCurve
