import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.Removal

/-!
# Bundles with a section are sums of points

A bundle over `k` with a non-zero section, of Euler characteristic `n` above that of the
structure bundle, becomes trivial when `n` points of the curve are removed from it; the points
may lie on either chart. For `n` the genus this is how every class of degree zero is a sum of
values of the Abel-Jacobi map.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.ofPoint`.
* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_isIso_foldl_tensor_ofPoint`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k}

namespace Bundle

/-- Exchanging the charts does not change the space of sections. -/
theorem h0_unswap (L : C.swap.Bundle k) : L.unswap.h0 = L.h0 := by
  rw [h0_eq, h0_eq]
  exact congrArg (fun S : Submodule k L.M ↦ Module.finrank k S) (inf_comm _ _)

/-- Exchanging the charts does not change the Euler characteristic. -/
theorem euler_unswap (L : C.swap.Bundle k) : L.unswap.euler = L.euler := by
  have hr : LinearMap.range L.unswap.cech = LinearMap.range L.cech := by
    simp only [cech, LinearMap.range_coprod]
    exact sup_comm _ _
  have h1 : L.unswap.h1 = L.h1 :=
    congrArg (fun S : Submodule k L.M ↦ Module.finrank k (L.M ⧸ S)) hr
  rw [euler_eq, euler_eq, h0_unswap, h1]

variable [IsAlgClosed k]

variable (C) in
/-- The ideal bundle of a point of either chart. -/
noncomputable def ofPoint : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k) → C.Bundle k
  | .inl e => ofSection C e
  | .inr e => (ofSection C.swap e).unswap

/-- Removing a point of either chart lowers the Euler characteristic by one. -/
theorem euler_tensor_ofPoint (L : C.Bundle k) (p : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)) :
    L.euler = (L.tensor (ofPoint C p)).euler + 1 := by
  rcases p with e | e
  · exact L.euler_tensor_ofSection e
  · change L.swap.unswap.euler = (L.swap.tensor (ofSection C.swap e)).unswap.euler + 1
    rw [euler_unswap, euler_unswap]
    exact L.swap.euler_tensor_ofSection e

/-- A section which does not generate on the second chart vanishes at a point of it. -/
theorem exists_mem_sectionIdeal₁_smul_top {L : C.Bundle k} (f : Hom (trivial C k) L)
    (h₁ : ¬ Function.Surjective f.map₁) :
    ∃ e : C.A₁ →ₐ[k] k, f.map₁ (1 : k ⊗[k] C.A₁) ∈
      C.sectionIdeal₁ e • (⊤ : Submodule (k ⊗[k] C.A₁) L.M₁) := by
  have := C.isDomain₁ (K := k)
  let y₁ : L.M₁ := f.map₁ (1 : k ⊗[k] C.A₁)
  -- a maximal ideal containing all values of the forms on the section
  let I : Ideal (k ⊗[k] C.A₁) :=
    LinearMap.range (Module.Dual.eval (k ⊗[k] C.A₁) L.M₁ y₁)
  have hI : I ≠ ⊤ := fun hI ↦ by
    obtain ⟨φ, hφ⟩ : (1 : k ⊗[k] C.A₁) ∈ I := hI ▸ Submodule.mem_top
    refine h₁ fun x ↦ ⟨(φ x : k ⊗[k] C.A₁), ?_⟩
    have hx := dual_apply_smul_comm φ y₁ x
    change φ y₁ = 1 at hφ
    rw [hφ, one_smul] at hx
    exact ((congrArg f.map₁ (mul_one (φ x)).symm).trans (map_smul f.map₁ (φ x) _)).trans hx.symm
  obtain ⟨q, hq, hIq⟩ := Ideal.exists_le_maximal I hI
  let _ := Ideal.Quotient.field q
  have := C.finiteType₁
  have : Module.Finite k ((k ⊗[k] C.A₁) ⧸ q) := finite_of_finite_type_of_isJacobsonRing k _
  let χ : k ⊗[k] C.A₁ →ₐ[k] k :=
    ((AlgEquiv.ofBijective (Algebra.ofId k ((k ⊗[k] C.A₁) ⧸ q))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom).comp (Ideal.Quotient.mkₐ k q)
  let e : C.A₁ →ₐ[k] k := χ.comp Algebra.TensorProduct.includeRight
  have he : C.evalSection₁ e = χ := Algebra.TensorProduct.ext' fun r a ↦ by
    simp only [evalSection₁, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]
    change r * χ (1 ⊗ₜ a) = _
    rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hq' : C.sectionIdeal₁ e = q := by
    ext x
    rw [sectionIdeal₁, he, RingHom.mem_ker]
    simp [χ, Ideal.Quotient.eq_zero_iff_mem]
  -- hence the section is a multiple of that ideal
  have hmem : y₁ ∈ C.sectionIdeal₁ e • (⊤ : Submodule (k ⊗[k] C.A₁) L.M₁) := by
    obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := k ⊗[k] C.A₁) (M := L.M₁)).2 1
    rw [← one_smul (k ⊗[k] C.A₁) y₁, ← hz]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact (zero_smul (k ⊗[k] C.A₁) y₁).symm ▸ zero_mem _
    | add z w hz hw => rw [map_add, add_smul]; exact add_mem hz hw
    | tmul φ m =>
      rw [contractLeft_apply, dual_apply_smul_comm φ m y₁, hq']
      exact Submodule.smul_mem_smul (hIq ⟨φ, rfl⟩) Submodule.mem_top
  exact ⟨e, hmem⟩

/-- A section vanishing at a point of the second chart comes from a section of the bundle with
the point removed. -/
theorem exists_mem_sections_removeSectionHom_eq {L : C.Bundle k} (f : Hom (trivial C k) L)
    {e : C.A₁ →ₐ[k] k} (hmem : f.map₁ (1 : k ⊗[k] C.A₁) ∈
      C.sectionIdeal₁ e • (⊤ : Submodule (k ⊗[k] C.A₁) L.M₁)) :
    ∃ z ∈ (L.tensor (ofSection C e)).sections,
      (L.removeSectionHom e).map z = f.map (1 : k ⊗[k] C.A) := by
  let y : L.M := f.map (1 : k ⊗[k] C.A)
  let y₀ : L.M₀ := f.map₀ (1 : k ⊗[k] C.A₀)
  let y₁ : L.M₁ := f.map₁ (1 : k ⊗[k] C.A₁)
  have hy₀ : L.ι₀ y₀ = y :=
    (f.map_ι₀ _).symm.trans (congrArg f.map (map_one (C.res₀ k)))
  have hy₁ : L.ι₁ y₁ = y :=
    (f.map_ι₁ _).symm.trans (congrArg f.map (map_one (C.res₁ k)))
  set g := L.removeSectionHom e
  have hg : Function.Injective g.map := L.injective_removeSectionHom e
  rw [← L.range_removeSectionHom₁ e] at hmem
  obtain ⟨z₁, hz₁⟩ := hmem
  -- it also vanishes there on the first chart
  obtain ⟨n, z, hz⟩ := (L.tensor (ofSection C e)).exists_pow₀
    ((L.tensor (ofSection C e)).ι₁ z₁)
  have hgw : g.map ((L.tensor (ofSection C e)).ι₁ z₁) = y := by
    rw [g.map_ι₁, hz₁, hy₁]
  have htn : ((1 : k) ⊗ₜ[k] C.t) ^ n • y₀ ∈ LinearMap.range g.map₀ :=
    ⟨z, L.injective₀ (by
      rw [← g.map_ι₀, hz, _root_.map_smul, hgw, L.map_smul₀, map_pow, C.res₀_tmul_t, hy₀])⟩
  rw [L.range_removeSectionHom₀ e] at htn
  let a : k ⊗[k] C.A₀ := 1 - (e C.s) ⊗ₜ C.t
  have ha : a ∈ C.sectionIdeal₀ e := by
    rw [sectionIdeal₀, RingHom.mem_ker]
    simp only [a, AlgHom.comp_apply, map_sub, map_one, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, evalSection, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
    rw [mul_comm, sectionOverlap_i₀_mul, sub_self]
  have hy₀mem : y₀ ∈ LinearMap.range g.map₀ := by
    obtain ⟨d, hd⟩ : a ∣ 1 - (((e C.s) ⊗ₜ[k] (1 : C.A₀)) * ((1 : k) ⊗ₜ C.t)) ^ n :=
      dvd_trans (dvd_of_eq (by simp [a])) (one_sub_dvd_one_sub_pow _ n)
    rw [L.range_removeSectionHom₀ e, show y₀ = (a * d) • y₀ +
        ((e C.s) ⊗ₜ[k] (1 : C.A₀)) ^ n • (((1 : k) ⊗ₜ[k] C.t) ^ n • y₀) by
      rw [← hd, smul_smul, ← mul_pow, ← add_smul, sub_add_cancel, one_smul]]
    exact add_mem (Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ ha) Submodule.mem_top)
      (Submodule.smul_mem _ _ htn)
  obtain ⟨z₀, hz₀⟩ := hy₀mem
  have hw : (L.tensor (ofSection C e)).ι₀ z₀ = (L.tensor (ofSection C e)).ι₁ z₁ :=
    hg (by rw [g.map_ι₀, hz₀, hy₀, hgw])
  exact ⟨_, ⟨⟨z₀, hw⟩, z₁, rfl⟩, hgw⟩

/-- A section which does not generate on the second chart survives removing a point of it. -/
theorem exists_h0_tensor_ofSection_ne_zero {L : C.Bundle k} (f : Hom (trivial C k) L)
    (hf : Function.Injective f.map) (h₁ : ¬ Function.Surjective f.map₁) :
    ∃ e : C.A₁ →ₐ[k] k, (L.tensor (ofSection C e)).h0 ≠ 0 := by
  have := C.isDomain (K := k)
  obtain ⟨e, hmem⟩ := exists_mem_sectionIdeal₁_smul_top f h₁
  obtain ⟨z, hz, hzy⟩ := exists_mem_sections_removeSectionHom_eq f hmem
  refine ⟨e, fun h0 ↦ ?_⟩
  rw [sections_eq_bot_iff.2 h0, Submodule.mem_bot] at hz
  rw [hz, map_zero] at hzy
  have h10 : (1 : k ⊗[k] C.A) = 0 := hf (hzy.symm.trans (map_zero f.map).symm)
  exact one_ne_zero h10

/-- A bundle with a section, above the structure bundle, still has a section after removing
some point. -/
theorem exists_h0_tensor_ofPoint_ne_zero {L : C.Bundle k} (h : L.h0 ≠ 0)
    (hne : L.euler ≠ (trivial C k).euler) :
    ∃ p, (L.tensor (ofPoint C p)).h0 ≠ 0 := by
  have := C.isDomain (K := k)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt sections_eq_bot_iff.1 h)
  obtain ⟨f, hfy⟩ := exists_hom_trivial hy
  have hmap : ∀ b : k ⊗[k] C.A, f.map b = b • y := fun b ↦ by
    rw [← hfy]
    exact (congrArg f.map (mul_one b).symm).trans (f.map.map_smul b (1 : k ⊗[k] C.A))
  have hf : Function.Injective f.map := (injective_iff_map_eq_zero f.map).2 fun b hb ↦ by
    by_contra hb0
    exact hy0 (eq_zero_of_smul_eq_zero hb0 ((hmap b).symm.trans hb))
  by_cases h₁ : Function.Surjective f.map₁
  · by_cases h₀ : Function.Surjective f.map₀
    · refine absurd (Hom.IsIso.euler_eq ⟨⟨hf, fun x ↦ ?_⟩, ⟨f.injective_map₀ hf, h₀⟩,
        f.injective_map₁ hf, h₁⟩) hne
      obtain ⟨n, p, hp⟩ := L.exists_pow₀ x
      obtain ⟨p, rfl⟩ := h₀ p
      refine ⟨(↑((C.coord k) ^ n)⁻¹ : k ⊗[k] C.A) • (trivial C k).ι₀ p, ?_⟩
      rw [_root_.map_smul, f.map_ι₀, hp, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul,
        one_smul]
    · obtain ⟨e, he⟩ := exists_h0_tensor_ofSection_ne_zero (C := C.swap) (L := L.swap)
        ⟨f.map₁, f.map₀, f.map, f.map_ι₁, f.map_ι₀⟩ hf h₀
      refine ⟨.inr e, ?_⟩
      change (L.swap.tensor (ofSection C.swap e)).unswap.h0 ≠ 0
      rwa [h0_unswap]
  · obtain ⟨e, he⟩ := exists_h0_tensor_ofSection_ne_zero f hf h₁
    exact ⟨.inl e, he⟩

/-- A bundle with a section becomes trivial after removing as many points as its degree. -/
theorem exists_isIso_foldl_tensor_ofPoint (n : ℕ) {L : C.Bundle k}
    (he : L.euler = (trivial C k).euler + n) (h : L.h0 ≠ 0) :
    ∃ l : List ((C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)), l.length = n ∧
      ∃ f : Hom (trivial C k) (l.foldl (fun M p ↦ M.tensor (ofPoint C p)) L), f.IsIso := by
  induction n generalizing L with
  | zero => exact ⟨[], rfl, exists_isIso_of_euler_eq (by simpa using he) h⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := exists_h0_tensor_ofPoint_ne_zero h (by omega)
    have := L.euler_tensor_ofPoint p
    obtain ⟨l, hl, hiso⟩ := ih (L := L.tensor (ofPoint C p)) (by omega) hp
    exact ⟨p :: l, by simp [hl], hiso⟩

end Bundle

end ClassicalLanglands.Picard.TwoChartCurve
