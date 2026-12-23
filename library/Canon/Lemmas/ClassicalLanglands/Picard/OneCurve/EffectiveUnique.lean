import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.CoverClass

/-!
# Effective classes and their points

A sum of points has a section; when the section is unique up to a scalar, it determines the
points of the overlap, as it vanishes exactly there.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.BundleClass.h0_prod_ofPoint_ne_zero`.
* `ClassicalLanglands.Picard.TwoChartCurve.BundleClass.perm_of_prod_ofPoint_eq`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k}

namespace Bundle

/-- Removing a point of either chart does not add sections. -/
theorem h0_tensor_ofPoint_le (L : C.Bundle k) (p : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)) :
    (L.tensor (ofPoint C p)).h0 ≤ L.h0 := by
  rcases p with e | e
  · exact (L.removeSectionHom e).h0_le (L.injective_removeSectionHom e)
  · change (L.swap.tensor (ofSection C.swap e)).unswap.h0 ≤ L.swap.unswap.h0
    rw [h0_unswap, h0_unswap]
    exact (L.swap.removeSectionHom e).h0_le (L.swap.injective_removeSectionHom e)

/-- A section which does not vanish at a point still does not after adding another one. -/
theorem addHom_notMem_smul_top {L : C.Bundle k} {e e' : C.A →ₐ[k] k} (h : e' ≠ e) {y : L.M}
    (hy : y ∉ RingHom.ker (C.evalAt (K := k) e).toRingHom • (⊤ : Submodule (k ⊗[k] C.A) L.M)) :
    (L.addHom e').map y ∉ RingHom.ker (C.evalAt (K := k) e).toRingHom •
      (⊤ : Submodule (k ⊗[k] C.A) (L.addPoint e').M) := by
  have := C.isDomain (K := k)
  obtain ⟨b, hb', hb⟩ := C.exists_evalAt_eq_zero_and_ne_zero k h
  have htw := L.isTwist_addHom e'
  intro hmem
  obtain ⟨ε, hε, hsmul⟩ := exists_fibreForm L.M (C.evalAt (K := k) e)
  have hlift : ∀ z ∈ RingHom.ker (C.evalAt (K := k) e).toRingHom •
      (⊤ : Submodule (k ⊗[k] C.A) (L.addPoint e').M),
      ∃ w ∈ RingHom.ker (C.evalAt (K := k) e).toRingHom • (⊤ : Submodule (k ⊗[k] C.A) L.M),
        (L.addHom e').map w = b • z := fun z hz ↦ by
    refine Submodule.smul_induction_on hz (fun a ha m _ ↦ ?_) ?_
    · obtain ⟨w, hw⟩ : b • m ∈ LinearMap.range (L.addHom e').map :=
        htw.range_map ▸ Submodule.smul_mem_smul hb' Submodule.mem_top
      exact ⟨a • w, Submodule.smul_mem_smul ha Submodule.mem_top, by rw [map_smul, hw, smul_comm]⟩
    · rintro z z' ⟨w, hw, hwz⟩ ⟨w', hw', hwz'⟩
      exact ⟨w + w', add_mem hw hw', by rw [map_add, hwz, hwz', smul_add]⟩
  obtain ⟨w, hw, hwy⟩ := hlift _ hmem
  rw [← map_smul] at hwy
  rw [htw.injective hwy, ← fibreForm_eq_zero_iff hε hsmul, hsmul] at hw
  exact hy ((fibreForm_eq_zero_iff hε hsmul y).1 ((mul_eq_zero.1 hw).resolve_left hb))

/-- Adding points keeps a section non-zero at every other point. -/
theorem exists_section_addPoints (e : C.A →ₐ[k] k) (l : List (C.A →ₐ[k] k)) (he : e ∉ l)
    (L : C.Bundle k) (h : ∃ y ∈ L.sections,
      y ∉ RingHom.ker (C.evalAt (K := k) e).toRingHom • (⊤ : Submodule (k ⊗[k] C.A) L.M)) :
    ∃ y ∈ (L.addPoints l).sections,
      y ∉ RingHom.ker (C.evalAt (K := k) e).toRingHom •
        (⊤ : Submodule (k ⊗[k] C.A) (L.addPoints l).M) := by
  induction l generalizing L with
  | nil => exact h
  | cons a l ih =>
    rw [List.mem_cons, not_or] at he
    obtain ⟨y, hy, hy'⟩ := h
    exact ih he.2 (L.addPoint a)
      ⟨_, (L.addHom a).map_mem_sections hy, addHom_notMem_smul_top (Ne.symm he.1) hy'⟩

end Bundle

namespace BundleClass

/-- The ideal bundle of a point has the inverse class of the point. -/
theorem mk_point (e : C.A →ₐ[k] k) :
    mk (Bundle.point C k e) = (ofPoint C (.inl (e.comp C.i₁)))⁻¹ := by
  obtain ⟨i⟩ := Bundle.exists_iso_ofSection k e
  have h : ((Algebra.ofId k k).comp e).comp C.i₁ = e.comp C.i₁ := AlgHom.ext fun _ ↦ rfl
  rw [h] at i
  rw [mk_eq_mk_iff.2 ⟨i⟩]
  exact (inv_inv _).symm

/-- The class of a bundle translated by points of the overlap. -/
theorem mk_addPoints_ofPoint (L : C.Bundle k) (l : List (C.A →ₐ[k] k)) :
    mk (L.addPoints l) = mk L * (l.map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod := by
  induction l generalizing L with
  | nil => simp [Bundle.addPoints]
  | cons e l ih =>
    rw [Bundle.addPoints, ih, Bundle.addPoint, mk_tensor, mk_dual, mk_point, inv_inv,
      List.map_cons, List.prod_cons, mul_assoc]

/-- A sum of points has a non-zero section. -/
theorem h0_prod_ofPoint_ne_zero (l : List ((C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k))) {L : C.Bundle k}
    (hL : mk L = (l.map (ofPoint C)).prod) : L.h0 ≠ 0 := by
  induction l generalizing L with
  | nil =>
    obtain ⟨i⟩ := mk_eq_mk_iff.1 (hL.trans (mk_trivial (C := C) (R := k)).symm)
    rw [← i.isIso_toHom.h0_eq, Bundle.h0_trivial]
    exact one_ne_zero
  | cons p l ih =>
    have hp : mk (Bundle.ofPoint C p) = (ofPoint C p)⁻¹ := by
      rcases p with e | e <;> exact (inv_inv _).symm
    have := ih (L := L.tensor (Bundle.ofPoint C p)) (by
      rw [mk_tensor, hL, hp, List.map_cons, List.prod_cons, mul_comm, inv_mul_cancel_left])
    have := L.h0_tensor_ofPoint_le p
    omega

/-- A point occurs in a sum with a unique section if the section stays after removing it. -/
theorem mem_of_h0_tensor_point_ne_zero {L : C.Bundle k} (h0 : L.h0 = 1) {e : C.A →ₐ[k] k}
    {l : List (C.A →ₐ[k] k)} (hl : mk L = (l.map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod)
    (h : (L.removePoint e).h0 ≠ 0) : e ∈ l := by
  by_contra he
  have := C.isDomain (K := k)
  obtain ⟨i⟩ := mk_eq_mk_iff.1
    (show mk ((Bundle.trivial C k).addPoints l) = mk L by
      rw [mk_addPoints_ofPoint, mk_trivial, one_mul, hl])
  obtain ⟨y, hy, hy'⟩ := Bundle.exists_section_addPoints e l he (Bundle.trivial C k)
    ⟨(1 : k ⊗[k] C.A),
      ⟨⟨(1 : k ⊗[k] C.A₀), map_one (C.res₀ k)⟩, (1 : k ⊗[k] C.A₁), map_one (C.res₁ k)⟩, fun hmem ↦
        one_ne_zero (α := k) (by
          have h1 : (1 : k ⊗[k] C.A) ∈ RingHom.ker (C.evalAt (K := k) e).toRingHom :=
            Submodule.smul_induction_on hmem
              (fun a ha (b : k ⊗[k] C.A) _ ↦ Ideal.mul_mem_right b _ ha) fun _ _ ↦ add_mem
          exact (map_one (C.evalAt (K := k) e)).symm.trans h1)⟩
  have hsec : i.toHom.map y ∈ L.sections := i.toHom.map_mem_sections hy
  have hni : i.toHom.map y ∉ LinearMap.range (L.removeHom e).map := fun hr ↦ hy' (by
    rw [(L.isTwist_removeHom e).range_map] at hr
    obtain ⟨w, hw, hwy⟩ : i.toHom.map y ∈ (RingHom.ker (C.evalAt (K := k) e).toRingHom •
        (⊤ : Submodule (k ⊗[k] C.A) ((Bundle.trivial C k).addPoints l).M)).map i.toHom.map := by
      rwa [Submodule.map_smul'', Submodule.map_top,
        LinearMap.range_eq_top.2 i.isIso_toHom.bijective.2]
    rwa [← i.isIso_toHom.bijective.1 hwy])
  have := (L.isTwist_removeHom e).h0_eq_add_one hsec hni
  omega

/-- When the section of a sum of points of the overlap is unique it determines the points. -/
theorem perm_of_prod_ofPoint_eq {l l' : List (C.A →ₐ[k] k)} {L : C.Bundle k}
    (hl : mk L = (l.map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod)
    (hl' : mk L = (l'.map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod) (h0 : L.h0 = 1) :
    l.Perm l' := by
  classical
  have key : ∀ {L : C.Bundle k} {e : C.A →ₐ[k] k} {t l' : List (C.A →ₐ[k] k)},
      mk L = ((e :: t).map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod → L.h0 = 1 →
      mk L = (l'.map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod →
      mk (L.removePoint e) = (t.map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod ∧
        (L.removePoint e).h0 = 1 ∧ e ∈ l' := by
    intro L e t l' hl h0 hl'
    have hcl : mk (L.removePoint e) = (t.map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod := by
      rw [Bundle.removePoint, mk_tensor, mk_point, hl, List.map_cons, List.prod_cons, mul_comm,
        inv_mul_cancel_left]
    have hne : (L.removePoint e).h0 ≠ 0 :=
      h0_prod_ofPoint_ne_zero (t.map fun e ↦ .inl (e.comp C.i₁))
        (by rw [hcl, List.map_map]; rfl)
    have hle : (L.removePoint e).h0 ≤ L.h0 :=
      (L.removeHom e).h0_le (L.isTwist_removeHom e).injective
    exact ⟨hcl, by omega, mem_of_h0_tensor_point_ne_zero h0 hl' hne⟩
  induction l generalizing l' L with
  | nil =>
    rcases l' with _ | ⟨e, t⟩
    · exact .refl []
    · exact absurd (key hl' h0 hl).2.2 List.not_mem_nil
  | cons e t ih =>
    obtain ⟨hcl, h0', he⟩ := key hl h0 hl'
    refine (List.Perm.cons e (ih hcl ?_ h0')).trans (List.perm_cons_erase he).symm
    have hperm : mk L = ((e :: l'.erase e).map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod :=
      hl'.trans ((List.perm_cons_erase he).map _).prod_eq
    exact (key hperm h0 hl).1

end BundleClass

end ClassicalLanglands.Picard.TwoChartCurve
