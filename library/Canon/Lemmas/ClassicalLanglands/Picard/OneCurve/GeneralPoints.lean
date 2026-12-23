import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.EffectiveUnique
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.DivisorChart
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.PointTable

/-!
# General points of a curve

If a bundle on a curve has first cohomology, then adding a point outside a finite set lowers its
dimension. So general points, as many as the genus, have a sum without first cohomology and with
only one section. The section vanishes at the points, and its table is a point of a chart of the
moduli of line bundles.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_addPoints_h1_eq_zero`: **general points
  remove the first cohomology**.
* `ClassicalLanglands.Picard.TwoChartCurve.exists_isGeneratingLocus_isAt`: **general points give a
  point of a chart**.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

/-- Different points have functions that are one at one of them and zero at the others. -/
theorem exists_apply_eq_ite {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Fintype ι]
    [DecidableEq ι] {x : ι → A →ₐ[k] k} (hx : Function.Injective x) :
    ∃ b : ι → A, ∀ i l, x i (b l) = if i = l then 1 else 0 := by
  have key (i l : ι) (h : i ≠ l) : ∃ a, x i a = 0 ∧ x l a = 1 := by
    obtain ⟨a, ha⟩ : ∃ a, x i a ≠ x l a := by
      by_contra! H
      exact h (hx (AlgHom.ext H))
    have ha : x l a - x i a ≠ 0 := fun h ↦ ha (sub_eq_zero.1 h).symm
    refine ⟨(x l a - x i a)⁻¹ • (a - algebraMap k A (x i a)), by simp, ?_⟩
    simp [ha]
  choose! a ha using key
  refine ⟨fun l ↦ ∏ i ∈ Finset.univ.erase l, a i l, fun i l ↦ ?_⟩
  rw [map_prod]
  split_ifs with h
  · exact Finset.prod_eq_one fun j hj ↦ h ▸ (ha j l (Finset.ne_of_mem_erase hj)).2
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩) (ha i l h).1

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k}

namespace Bundle

variable {L : C.Bundle k}

/-- If each of different points adds a section, then they add as many sections as they are. -/
theorem h0_addPoints_of_nodup {l : List (C.A →ₐ[k] k)} (hl : l.Nodup)
    (h : ∀ e ∈ l, (L.addPoint e).h0 ≠ L.h0) : (L.addPoints l).h0 = L.h0 + l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨y, hy, hye⟩ : ∃ y ∈ (L.addPoint e).sections, y ∉ LinearMap.range (L.addHom e).map := by
      by_contra! H
      exact h e List.mem_cons_self ((L.isTwist_addHom e).h0_eq_of_sections_le H)
    rw [(L.isTwist_addHom e).range_map] at hye
    obtain ⟨z, hz, hze⟩ := exists_section_addPoints e l he (L.addPoint e) ⟨y, hy, hye⟩
    have h₁ := (isTwist_removeHom (L.addPoints (e :: l)) e).h0_eq_add_one hz
      (by rwa [(isTwist_removeHom (L.addPoints (e :: l)) e).range_map])
    obtain ⟨i⟩ := BundleClass.mk_eq_mk_iff.1
      (show BundleClass.mk ((L.addPoints (e :: l)).removePoint e) = .mk (L.addPoints l) by
        rw [removePoint, BundleClass.mk_tensor, BundleClass.mk_point,
          BundleClass.mk_addPoints_ofPoint, BundleClass.mk_addPoints_ofPoint, List.map_cons,
          List.prod_cons, mul_left_comm, mul_inv_cancel_comm])
    rw [h₁, ← i.isIso_toHom.h0_eq, ih hl fun e he ↦ h e (List.mem_cons_of_mem _ he),
      List.length_cons, add_assoc]

/-- Adding a point outside a finite set lowers the first cohomology, if there is any. -/
theorem finite_setOf_h0_addPoint (h : L.h1 ≠ 0) :
    {e : C.A →ₐ[k] k | (L.addPoint e).h0 ≠ L.h0}.Finite := by
  by_contra hS
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hS
    ((trivial C k).h1 + 1 - L.euler).toNat
  have h₀ := h0_addPoints_of_nodup t.nodup_toList fun e he ↦ ht (Finset.mem_toList.1 he)
  have h₁ := L.euler_addPoints t.toList
  rw [Finset.length_toList, hcard] at h₀ h₁
  have h₂ := h1_eq_zero_of_lt_euler (L := L.addPoints t.toList) (by omega)
  have := L.euler_eq
  have := (L.addPoints t.toList).euler_eq
  omega

/-- General points outside a finite set, as many as the dimension of the first cohomology, remove
the first cohomology. -/
theorem exists_addPoints_h1_eq_zero (L : C.Bundle k) {F : Set (C.A →ₐ[k] k)} (hF : F.Finite) :
    ∃ l : List (C.A →ₐ[k] k), l.Nodup ∧ l.length = L.h1 ∧ (∀ e ∈ l, e ∉ F) ∧
      (L.addPoints l).h1 = 0 := by
  have := C.infinite_point
  induction h : L.h1 generalizing L F with
  | zero => exact ⟨[], List.nodup_nil, rfl, by simp, h⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := (hF.union (finite_setOf_h0_addPoint (L := L) (by omega))).exists_notMem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at he
    have h₁ := (L.isTwist_addHom e).euler_eq
    have h₂ := L.euler_eq
    have h₃ := (L.addPoint e).euler_eq
    obtain ⟨l, hl, hn, hlF, hl₁⟩ := ih (L.addPoint e) (hF.insert e) (by omega)
    refine ⟨e :: l, List.nodup_cons.2 ⟨fun hel ↦ hlF e hel (Set.mem_insert _ _), hl⟩, by simp [hn],
      fun e' he' ↦ ?_, hl₁⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact he.1
    · exact fun h ↦ hlF e' he' (Set.mem_insert_of_mem _ h)

/-- A section with a divisor generates, if there is no other section and no first cohomology. -/
theorem IsDivisorSection.isChartSection {ι : Type u} [Fintype ι] {b : ι → C.A} {c : L.M₀ × L.M₁}
    (h : L.IsDivisorSection c b) (h₀ : L.h0 = 1) (h₁ : L.h1 = 0) : L.IsChartSection c b := by
  have hc : c ≠ 0 := by
    rintro rfl
    have := C.isDomain (K := k)
    obtain ⟨φ, x, hx⟩ := exists_dual_apply_notMem (M := L.M)
      (bot_ne_top : (⊥ : Ideal (k ⊗[k] C.A)) ≠ ⊤)
    refine hx ?_
    rw [show φ = 0 from h.injective_map ?_]
    · exact zero_mem _
    · show φ (L.ι₀ 0) = (0 : Module.Dual (k ⊗[k] C.A) L.M) (L.ι₀ 0)
      simp
  have hline := (finrank_eq_one_iff_of_nonzero' (⟨c, h.cech_eq_zero⟩ : LinearMap.ker L.cech)
    fun h ↦ hc (congrArg Subtype.val h)).1 h₀
  refine { h with
    surjective := h1_eq_zero_iff.1 h₁
    injective := fun r hr ↦ (smul_eq_zero.1 hr).resolve_right hc
    ker_le := fun z hz ↦ ?_ }
  obtain ⟨r, hr⟩ := hline ⟨z, hz⟩
  exact Submodule.mem_span_singleton.2 ⟨r, congrArg Subtype.val hr⟩

end Bundle

variable (C) in
/-- **There are different points**, as many as the genus and outside a finite set, whose sum has
only one section. -/
theorem exists_isGeneratingLocus_isAt (F : Set (C.A →ₐ[k] k)) (hF : F.Finite) :
    ∃ (b : ULift.{u} (Fin (Bundle.trivial C k).h1) → C.A) (f : CoordRing k b)
      (φ : CoordTable (k := k) b k) (x : ULift.{u} (Fin (Bundle.trivial C k).h1) → C.A →ₐ[k] k),
      IsGeneratingLocus f ∧ IsUnit (CoordRing.lift φ f) ∧ φ.IsAt x ∧ ∀ i, x i ∉ F := by
  obtain ⟨l, hl, hn, hlF, h₁⟩ := (Bundle.trivial C k).exists_addPoints_h1_eq_zero hF
  let x (i : ULift.{u} (Fin (Bundle.trivial C k).h1)) : C.A →ₐ[k] k := l.get (i.down.cast hn.symm)
  have hx : Function.Injective x := fun i j h ↦ by
    have := List.nodup_iff_injective_get.1 hl h
    exact ULift.down_injective (Fin.cast_injective _ this)
  obtain ⟨b, hb⟩ := exists_apply_eq_ite hx
  obtain ⟨L, c, h, hL, hx⟩ := exists_isDivisorSection_of_points (b := b) x (by
    rw [show (Matrix.of fun i l ↦ x i (b l)) = 1 from Matrix.ext fun i l ↦ by
      rw [Matrix.of_apply, hb, Matrix.one_apply], Matrix.det_one]
    exact isUnit_one)
  obtain ⟨i⟩ := BundleClass.mk_eq_mk_iff.1
    (show BundleClass.mk ((Bundle.trivial C k).addPoints l) = .mk L by
      rw [BundleClass.mk_addPoints_ofPoint, BundleClass.mk_trivial, one_mul, hL,
        ← Fin.prod_univ_fun_getElem]
      exact (Fintype.prod_equiv (Equiv.ulift.trans (finCongr hn.symm)) _ _ fun _ ↦ rfl).symm)
  have h₁ : L.h1 = 0 := by rw [← h₁, i.isIso_toHom.h1_eq]
  have hc := h.isChartSection (by
    have := i.isIso_toHom.euler_eq
    have := L.euler_eq
    have := Bundle.euler_addPoints (Bundle.trivial C k) l
    have := (Bundle.trivial C k).euler_eq
    have := Bundle.h0_trivial (C := C) (K := k)
    omega) h₁
  obtain ⟨f, hf, hu⟩ := exists_isGeneratingLocus hc
  exact ⟨b, f, _, x, hf, hu, hx, fun i ↦ hlF _ (List.get_mem _ _)⟩

end ClassicalLanglands.Picard.TwoChartCurve
