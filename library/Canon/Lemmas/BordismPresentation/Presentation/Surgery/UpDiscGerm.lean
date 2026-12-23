/-
Circles inside a set, and injective linear maps of the plane into a cone.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Circles in the positive cone of a form of index one

A form on a space of dimension three which is negative on some vector and positive on the images
of two linear maps of the plane makes the circles of the two maps the same inside its positive
cone: both are pushed along the negative vector into its orthogonal plane, where they differ by
an injective linear map of the plane, and such a map is joined to the identity or to the
conjugation through injective ones.

## Main definitions

* `BordismPresentation.Surgery.discCircle`: the boundary circle of the disc, in the plane.

## Main results

* `BordismPresentation.Surgery.SameCircleOn.of_homotopy`,
  `BordismPresentation.Surgery.SameCircleOn.exists_compact`,
  `BordismPresentation.Surgery.SameCircleOn.map_continuousOn`: tools for circles inside a set.
* `BordismPresentation.Surgery.sameCircleOn_linear`: the circles of two linear maps into the
  positive cone.
-/

open scoped Manifold ComplexConjugate Topology
open Set Filter Metric

noncomputable section

namespace BordismPresentation.Surgery

namespace SameCircleOn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X}
  {σ τ : C(Circle, X)}

/-- A homotopy inside a set shows that its ends are the same inside it. -/
theorem of_homotopy (G : C(unitInterval × Circle, X)) (hG : ∀ q, G q ∈ S) (h0 : ∀ u, G (0, u) = σ u)
    (h1 : ∀ u, G (1, u) = τ u) : SameCircleOn S σ τ := by
  let a : C(Circle, S) := ⟨fun u => ⟨σ u, h0 u ▸ hG (0, u)⟩, σ.continuous.subtype_mk _⟩
  let b : C(Circle, S) := ⟨fun u => ⟨τ u, h1 u ▸ hG (1, u)⟩, τ.continuous.subtype_mk _⟩
  exact ⟨a, b, fun _ => rfl, fun _ => rfl,
    .inl ⟨⟨⟨fun q => ⟨G q, hG q⟩, G.continuous.subtype_mk _⟩, fun u => Subtype.ext (h0 u),
      fun u => Subtype.ext (h1 u)⟩⟩⟩

/-- A circle is the same as its reverse. -/
theorem comp_inv (h : ∀ u, σ u ∈ S) :
    SameCircleOn S (σ.comp (Homeomorph.inv Circle : C(Circle, Circle))) σ :=
  let a : C(Circle, S) := ⟨fun u => ⟨σ u, h u⟩, σ.continuous.subtype_mk _⟩
  ⟨a.comp (Homeomorph.inv Circle : C(Circle, Circle)), a, fun _ => rfl, fun _ => rfl,
    .inr (.refl _)⟩

/-- Circles which are the same inside a set are so inside a compact part of it. -/
theorem exists_compact (h : SameCircleOn S σ τ) :
    ∃ K, IsCompact K ∧ K ⊆ S ∧ SameCircleOn K σ τ := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have key : ∀ b' : C(Circle, S), ∀ G : ContinuousMap.Homotopy a b', ∀ τ' : C(Circle, X),
      (∀ u, (b' u : X) = τ' u) →
      IsCompact (range fun q : unitInterval × Circle => (G q : X)) ∧
      (range fun q : unitInterval × Circle => (G q : X)) ⊆ S ∧
      SameCircleOn (range fun q : unitInterval × Circle => (G q : X)) σ τ' := fun b' G τ' hb' =>
    ⟨isCompact_range (continuous_subtype_val.comp G.continuous),
      range_subset_iff.2 fun q => (G q).2,
      of_homotopy ⟨fun q => (G q : X), continuous_subtype_val.comp G.continuous⟩
        (fun q => mem_range_self q)
        (fun u => (congrArg Subtype.val (G.apply_zero u)).trans (ha u))
        fun u => (congrArg Subtype.val (G.apply_one u)).trans (hb' u)⟩
  rcases hab with ⟨⟨G⟩⟩ | ⟨⟨G⟩⟩
  · exact ⟨_, key b G τ hb⟩
  · obtain ⟨hc, hs, hG⟩ := key _ G (τ.comp (Homeomorph.inv Circle : C(Circle, Circle))) fun u =>
      hb u⁻¹
    refine ⟨_, hc, hs, hG.trans (comp_inv fun u => ?_)⟩
    simpa using hG.mem_right u⁻¹

/-- A map continuous on a set carries the same circles inside it to the same circles. -/
theorem map_continuousOn {T : Set Y} (h : SameCircleOn S σ τ) {g : X → Y}
    (hg : ContinuousOn g S) (hgT : MapsTo g S T) {σ' τ' : C(Circle, Y)}
    (hσ : ∀ u, σ' u = g (σ u)) (hτ : ∀ u, τ' u = g (τ u)) : SameCircleOn T σ' τ' := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  let G : C(S, T) := ⟨hgT.restrict g S T, hg.mapsToRestrict hgT⟩
  exact ⟨G.comp a, G.comp b, fun u => (congrArg g (ha u)).trans (hσ u).symm,
    fun u => (congrArg g (hb u)).trans (hτ u).symm, hab.map G⟩

end SameCircleOn

/-- The boundary circle of the disc in the plane. -/
def discCircle : C(Circle, EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun u => discBoundary u, continuous_subtype_val.comp continuous_discBoundary⟩

@[simp]
theorem discCircle_apply (u : Circle) :
    discCircle u = (discBoundary u : EuclideanSpace ℝ (Fin 2)) :=
  rfl

/-- The points of the boundary circle are not the centre. -/
theorem discCircle_ne_zero (u : Circle) : discCircle u ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_discBoundary u).trans_ne one_ne_zero)

/-- `u ↦ a u + b ū` with `|b| < |a|` is joined to the inclusion of the circle by circles which
avoid the origin. -/
private theorem exists_homotopy_of_norm_lt {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    ∃ Θ : C(unitInterval × Circle, ℂ), (∀ u : Circle, Θ (0, u) = a * u + b * conj (u : ℂ)) ∧
      (∀ u : Circle, Θ (1, u) = u) ∧ ∀ q, Θ q ≠ 0 := by
  have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt h)
  refine ⟨⟨fun q => Complex.exp (((1 - (q.1 : ℝ) : ℝ) : ℂ) * Complex.log a) *
    ((q.2 : ℂ) + ((1 - (q.1 : ℝ) : ℝ) : ℂ) * (b / a) * conj (q.2 : ℂ)), by fun_prop⟩, ?_, ?_, ?_⟩
  · intro u
    simp [Complex.exp_log ha]
    field_simp
  · intro u
    simp
  · rintro ⟨t, u⟩ hq
    rcases mul_eq_zero.1 hq with hq | hq
    · exact Complex.exp_ne_zero _ hq
    · have h1 : ‖((1 - (t : ℝ) : ℝ) : ℂ) * (b / a) * conj (u : ℂ)‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj, Circle.norm_coe, mul_one,
          norm_div, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)]
        calc (1 - (t : ℝ)) * (‖b‖ / ‖a‖) ≤ 1 * (‖b‖ / ‖a‖) := by
              gcongr
              linarith [t.2.1]
          _ < 1 := by rwa [one_mul, div_lt_one (norm_pos_iff.2 ha)]
      rw [eq_neg_of_add_eq_zero_right hq, norm_neg, Circle.norm_coe] at h1
      exact h1.false

/-- An injective linear map of the plane, on the circle, is joined to the inclusion or to the
conjugation by circles which avoid the origin. -/
private theorem exists_homotopy_of_injective (M : ℂ →ₗ[ℝ] ℂ) (hM : Function.Injective M) :
    ∃ Θ : C(unitInterval × Circle, ℂ), (∀ u : Circle, Θ (0, u) = M u) ∧
      ((∀ u : Circle, Θ (1, u) = u) ∨ ∀ u : Circle, Θ (1, u) = (u⁻¹ : Circle)) ∧
      ∀ q, Θ q ≠ 0 := by
  set a := (M 1 - Complex.I * M Complex.I) / 2 with ha
  set b := (M 1 + Complex.I * M Complex.I) / 2 with hb
  have hMz : ∀ z : ℂ, M z = a * z + b * conj z := fun z => by
    conv_lhs => rw [← Complex.re_add_im z, ← mul_one (z.re : ℂ), ← Complex.real_smul,
      ← Complex.real_smul, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im z]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination ((z.im : ℂ) * M Complex.I) * Complex.I_sq
  have hne : ‖a‖ ≠ ‖b‖ := fun he => by
    have hinj : ∀ z : ℂ, a * z + b * conj z = 0 → z = 0 := fun z hz => by
      refine hM ?_
      rw [hMz, hz, map_zero]
    rcases eq_or_ne a 0 with ha0 | ha0
    · exact one_ne_zero (hinj 1 (by simp [ha0, norm_eq_zero.1 (he.symm.trans (by simp [ha0]))]))
    · set w := -b / a with hw
      have hw1 : w * conj w = 1 := by
        rw [Complex.mul_conj', hw, norm_div, norm_neg, ← he, div_self (norm_ne_zero_iff.2 ha0)]
        simp
      have hbw : b = -(w * a) := by rw [hw]; field_simp
      rcases eq_or_ne (1 + w) 0 with hw0 | hw0
      · refine Complex.I_ne_zero (hinj _ ?_)
        rw [hbw, Complex.conj_I]
        linear_combination a * Complex.I * hw0
      · refine hw0 (hinj _ ?_)
        rw [hbw, map_add, map_one]
        linear_combination (-a) * hw1
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨Θ, h0, h1, h2⟩ := exists_homotopy_of_norm_lt h
    refine ⟨Θ.comp ((ContinuousMap.id unitInterval).prodMap
      (Homeomorph.inv Circle : C(Circle, Circle))),
      fun u => ?_, .inr fun u => h1 u⁻¹, fun q => h2 _⟩
    show Θ (0, u⁻¹) = _
    rw [h0, hMz, Circle.coe_inv_eq_conj, Complex.conj_conj, add_comm]
  · obtain ⟨Θ, h0, h1, h2⟩ := exists_homotopy_of_norm_lt h
    exact ⟨Θ, fun u => by rw [h0, hMz], .inl h1, h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : E →L[ℝ] E →L[ℝ] ℝ} {e : E}

/-- Two linear maps of the plane into the positive cone of a symmetric form on a space of
dimension three, negative on some vector, give the same circle inside the cone. -/
theorem sameCircleOn_linear [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (hs : ∀ v w, Q v w = Q w v) (he : Q e e < 0) {A A' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : ∀ v ≠ 0, 0 < Q (A v) (A v)) (hA' : ∀ v ≠ 0, 0 < Q (A' v) (A' v)) :
    SameCircleOn {v | 0 < Q v v} ((A : C(EuclideanSpace ℝ (Fin 2), E)).comp discCircle)
      ((A' : C(EuclideanSpace ℝ (Fin 2), E)).comp discCircle) := by
  let π : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - ((Q e e)⁻¹ • Q e).smulRight e
  have hπ : ∀ v, π v = v - ((Q e e)⁻¹ * Q e v) • e := fun v => rfl
  have hseg : ∀ (v : E) (s : ℝ), 0 ≤ s → s ≤ 1 →
      Q v v ≤ Q (v - (s * ((Q e e)⁻¹ * Q e v)) • e) (v - (s * ((Q e e)⁻¹ * Q e v)) • e) := by
    intro v s hs0 hs1
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hs v e]
    have h1 : 0 ≤ (s ^ 2 - 2 * s) * (Q e v) ^ 2 * (Q e e)⁻¹ := by
      refine mul_nonneg_of_nonpos_of_nonpos ?_ (inv_nonpos.2 he.le)
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
    have h2 : (Q e e)⁻¹ * Q e e = 1 := inv_mul_cancel₀ he.ne
    linear_combination h1 - (s ^ 2 * (Q e v) ^ 2 * (Q e e)⁻¹) * h2
  have hker : ∀ v, π v ∈ LinearMap.ker (Q e : E →ₗ[ℝ] ℝ) := fun v => by
    show Q e (π v) = 0
    rw [hπ, map_sub, map_smul, smul_eq_mul]
    field_simp [he.ne]
    ring
  have hpos : ∀ {B : EuclideanSpace ℝ (Fin 2) →L[ℝ] E}, (∀ v ≠ 0, 0 < Q (B v) (B v)) →
      ∀ v ≠ 0, 0 < Q (π (B v)) (π (B v)) := fun {B} hB v hv => by
    have := hseg (B v) 1 zero_le_one le_rfl
    rw [one_mul, ← hπ] at this
    exact (hB v hv).trans_le this
  have hpush : ∀ {B : EuclideanSpace ℝ (Fin 2) →L[ℝ] E}, (∀ v ≠ 0, 0 < Q (B v) (B v)) →
      SameCircleOn {v | 0 < Q v v} ((B : C(EuclideanSpace ℝ (Fin 2), E)).comp discCircle)
        ((π.comp B : C(EuclideanSpace ℝ (Fin 2), E)).comp discCircle) := by
    intro B hB
    refine SameCircleOn.of_homotopy ⟨fun q => B (discCircle q.2) -
      ((q.1 : ℝ) * ((Q e e)⁻¹ * Q e (B (discCircle q.2)))) • e, by fun_prop⟩
      (fun q => (hB _ (discCircle_ne_zero q.2)).trans_le (hseg _ _ q.1.2.1 q.1.2.2))
      (fun u => ?_) fun u => ?_
    · simp
    · simp [hπ]
  have hinj : ∀ {B : EuclideanSpace ℝ (Fin 2) →L[ℝ] E}, (∀ v ≠ 0, 0 < Q (B v) (B v)) →
      Function.Injective (LinearMap.codRestrict (LinearMap.ker (Q e : E →ₗ[ℝ] ℝ))
        (π.comp B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E) fun v => hker (B v)) := fun {B} hB => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hne => ?_
    have h0 : π (B v) = 0 := congrArg Subtype.val hv
    exact (hpos hB v hne).ne' (by simp [h0])
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (LinearMap.ker (Q e : E →ₗ[ℝ] ℝ)) := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (f := (Q e : E →ₗ[ℝ] ℝ))
      fun h => he.ne (DFunLike.congr_fun h e)
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨L, hL, hLinj⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, π (A' v) = π (A (L v))) ∧ Function.Injective L := by
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 (hinj hA)
    let eA := LinearEquiv.ofBijective _ ⟨hinj hA, hsurj⟩
    refine ⟨eA.symm.toLinearMap ∘ₗ LinearMap.codRestrict _
      (π.comp A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E) (fun v => hker (A' v)),
      fun v => ?_, eA.symm.injective.comp (hinj hA')⟩
    exact (congrArg Subtype.val (eA.apply_symm_apply ⟨π (A' v), hker (A' v)⟩)).symm
  set R := Complex.orthonormalBasisOneI.repr
  obtain ⟨Θ, h0, h1, hΘ⟩ := exists_homotopy_of_injective
    (R.symm.toLinearEquiv.toLinearMap ∘ₗ L ∘ₗ R.toLinearEquiv.toLinearMap)
    (R.symm.injective.comp (hLinj.comp R.injective))
  have hd : ∀ u : Circle, R u = discCircle u := fun u => rfl
  let G : C(unitInterval × Circle, E) := ⟨fun q => π (A (R (Θ q))), by fun_prop⟩
  have hG : ∀ q, G q ∈ {v | 0 < Q v v} := fun q =>
    hpos hA _ fun h => hΘ q (R.injective (h.trans (map_zero R).symm))
  have hG0 : ∀ u, G (0, u) = π (A' (discCircle u)) := fun u => by
    show π (A (R (Θ (0, u)))) = _
    rw [h0, hL, ← hd u]
    simp
  refine (hpush hA).trans (SameCircleOn.trans ?_ (hpush hA').symm)
  rcases h1 with h1 | h1
  · refine SameCircleOn.symm (SameCircleOn.of_homotopy G hG (fun u => hG0 u) fun u => ?_)
    show π (A (R (Θ (1, u)))) = _
    rw [h1, hd]
    rfl
  · refine (SameCircleOn.comp_inv fun u => hpos hA _ (discCircle_ne_zero u)).symm.trans
      (SameCircleOn.symm (SameCircleOn.of_homotopy G hG (fun u => hG0 u) fun u => ?_))
    show π (A (R (Θ (1, u)))) = _
    rw [h1, hd]
    rfl

end BordismPresentation.Surgery
