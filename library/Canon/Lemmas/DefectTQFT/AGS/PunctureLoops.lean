import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.FiniteOrderSimple.CoverHomology

/-!
# Loops at a puncture

An element of the fundamental group is a loop at a point of a larger space when it can be moved into
every neighbourhood of this point.  At a puncture, a point that the space lacks but around which it
is a plane, the loops are the powers of one element, up to conjugation.

## Main definitions

* `DefectTQFT.AGS.IsLoopAt f x p`: `x` is a loop at `p`.

## Main results

* `DefectTQFT.AGS.IsLoopAt.of_plane`: a closed curve in a punctured plane is a loop at the puncture.
* `DefectTQFT.AGS.IsLoopAt.exists_isConj_zpow`: the loops at a puncture are powers of one element.
* `DefectTQFT.AGS.IsLoopAt.map`: maps that extend over the punctures carry loops to loops.
-/

open Set Metric Topology FundamentalGroup Filter

noncomputable section

namespace DefectTQFT.AGS

/-- The plane without the origin. -/
abbrev PuncturedPlane : Type :=
  {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}

/-- The circle of the radius `r` in the plane without the origin. -/
def puncturedCircle {r : ℝ} (hr : 0 < r) : C(Circle, PuncturedPlane) :=
  ⟨fun ζ => ⟨r • Complex.orthonormalBasisOneI.repr ζ, by
    rw [← norm_ne_zero_iff, norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one]
    exact (norm_pos_iff.2 hr.ne').ne'⟩, by fun_prop⟩

/-- A closed curve in the plane without the origin moves into every circle around it. -/
theorem exists_homotopic_puncturedCircle (b : C(Circle, PuncturedPlane)) {r : ℝ} (hr : 0 < r) :
    ∃ θ : C(Circle, Circle), b.Homotopic ((puncturedCircle hr).comp θ) := by
  let L := Complex.orthonormalBasisOneI.repr
  have h0 : ∀ z, 0 < ‖(b z : EuclideanSpace ℝ (Fin 2))‖ := fun z => norm_pos_iff.2 (b z).2
  have hb : Continuous fun z => (b z : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.comp b.continuous
  have hc : Continuous fun z => ‖(b z : EuclideanSpace ℝ (Fin 2))‖⁻¹ :=
    hb.norm.inv₀ fun z => (h0 z).ne'
  refine ⟨⟨fun z => ⟨L.symm (‖(b z : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (b z).1),
    mem_sphere_zero_iff_norm.2 ?_⟩, (L.symm.continuous.comp (hc.smul hb)).subtype_mk _⟩, ⟨{
      toFun := fun x => ⟨(1 - (x.1 : ℝ) + x.1 * (r * ‖(b x.2 : EuclideanSpace ℝ (Fin 2))‖⁻¹)) •
        (b x.2).1, smul_ne_zero ?_ (b x.2).2⟩
      continuous_toFun := Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).add ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.mul
          (hc.comp continuous_snd)))).smul (hb.comp continuous_snd)) _
      map_zero_left := fun z => Subtype.ext (by simp)
      map_one_left := fun z => Subtype.ext ?_ }⟩⟩
  · rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 z).ne']
  · have ht := mul_pos hr (inv_pos.2 (h0 x.2))
    have h1 := lt_min one_pos ht
    refine (h1.trans_le ?_).ne'
    nlinarith [min_le_left 1 (r * ‖(b x.2 : EuclideanSpace ℝ (Fin 2))‖⁻¹), x.1.2.1, x.1.2.2,
      min_le_right 1 (r * ‖(b x.2 : EuclideanSpace ℝ (Fin 2))‖⁻¹)]
  · show (1 - (1 : ℝ) + 1 * (r * ‖(b z : EuclideanSpace ℝ (Fin 2))‖⁻¹)) • (b z).1 =
      r • L (L.symm (‖(b z : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (b z).1))
    rw [L.apply_symm_apply, smul_smul, sub_self, zero_add, one_mul]

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {x₀ : X}

/-- The element `x` of the fundamental group of `X` is a loop at the point `p` of `M`, for the map
`f` of `X` to `M`, if it can be moved into every neighbourhood of `p`. -/
def IsLoopAt (f : X → M) (x : FundamentalGroup X x₀) (p : M) : Prop :=
  ∀ V ∈ 𝓝 p, ∃ b : C(Circle, X), RepresentsLoop x b ∧ ∀ z, f (b z) ∈ V

namespace IsLoopAt

variable {f : X → M} {x y : FundamentalGroup X x₀} {p q : M} {d : EuclideanSpace ℝ (Fin 2) → M}

/-- The part of the space that is a plane without its centre. -/
theorem exists_puncturedPlane (hf : IsEmbedding f) (hd : IsOpenEmbedding d)
    (h : ∀ v ≠ 0, d v ∈ range f) : ∃ δ : C(PuncturedPlane, X), ∀ v, f (δ v) = d v := by
  choose δ hδ using fun v : PuncturedPlane => h v v.2
  exact ⟨⟨δ, hf.isInducing.continuous_iff.2 ((hd.continuous.comp continuous_subtype_val).congr
    fun v => (hδ v).symm)⟩, hδ⟩

/-- A closed curve in the plane without its centre comes from one of the standard plane. -/
theorem exists_lift (hf : IsEmbedding f) (hd : IsOpenEmbedding d) (hp : d 0 ∉ range f)
    {δ : C(PuncturedPlane, X)} (hδ : ∀ v, f (δ v) = d v) {b : C(Circle, X)}
    (hb : ∀ z, f (b z) ∈ range d) : ∃ b' : C(Circle, PuncturedPlane), b = δ.comp b' := by
  choose b' hb' using hb
  have h0 : ∀ z, b' z ≠ 0 := fun z h => hp ⟨b z, by rw [← hb', h]⟩
  refine ⟨⟨fun z => ⟨b' z, h0 z⟩, Continuous.subtype_mk (hd.isInducing.continuous_iff.2
    ((hf.continuous.comp b.continuous).congr fun z => (hb' z).symm)) _⟩, ContinuousMap.ext
      fun z => hf.injective ?_⟩
  exact (hb' z).symm.trans (hδ ⟨b' z, h0 z⟩).symm

/-- **A closed curve in a punctured plane is a loop at the puncture.** -/
theorem of_plane (hf : IsEmbedding f) (hd : IsOpenEmbedding d) (hp : d 0 ∉ range f)
    (h : ∀ v ≠ 0, d v ∈ range f) {b : C(Circle, X)} (hx : RepresentsLoop x b)
    (hb : ∀ z, f (b z) ∈ range d) : IsLoopAt f x (d 0) := by
  intro V hV
  obtain ⟨δ, hδ⟩ := exists_puncturedPlane hf hd h
  obtain ⟨b', rfl⟩ := exists_lift hf hd hp hδ hb
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hd.continuous.continuousAt.preimage_mem_nhds hV)
  obtain ⟨θ, hθ⟩ := exists_homotopic_puncturedCircle b' (half_pos hr)
  refine ⟨_, hx.of_homotopic ((ContinuousMap.Homotopic.refl δ).comp hθ), fun z => ?_⟩
  show f (δ (puncturedCircle (half_pos hr) (θ z))) ∈ V
  rw [hδ]
  refine hrV ?_
  rw [mem_ball_zero_iff]
  show ‖(r / 2) • Complex.orthonormalBasisOneI.repr (θ z : ℂ)‖ < r
  rw [norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (half_pos hr)]
  exact half_lt_self hr

/-- **The loops at a puncture are powers of one element**, up to conjugation. -/
theorem exists_isConj_zpow (hf : IsEmbedding f) (hd : IsOpenEmbedding d) (hp : d 0 ∉ range f)
    (h : ∀ v ≠ 0, d v ∈ range f) (hx : IsLoopAt f x (d 0)) (hy : IsLoopAt f y (d 0)) :
    ∃ (u : FundamentalGroup X x₀) (k l : ℤ), IsConj x (u ^ k) ∧ IsConj y (u ^ l) := by
  obtain ⟨δ, hδ⟩ := exists_puncturedPlane hf hd h
  have key : ∀ {x : FundamentalGroup X x₀}, IsLoopAt f x (d 0) → ∃ (u : FundamentalGroup X x₀)
      (k : ℤ), RepresentsLoop u (δ.comp (puncturedCircle one_pos)) ∧ x = u ^ k := by
    intro x hx
    obtain ⟨b, hxb, hb⟩ := hx _ (hd.isOpen_range.mem_nhds (mem_range_self 0))
    obtain ⟨b', rfl⟩ := exists_lift hf hd hp hδ hb
    obtain ⟨θ, hθ⟩ := exists_homotopic_puncturedCircle b' one_pos
    obtain ⟨u, hu, hxu⟩ := Surface.FiniteOrderSimple.exists_eq_zpow_of_representsLoop_comp
      (δ.comp (puncturedCircle one_pos)) θ
        (hxb.of_homotopic ((ContinuousMap.Homotopic.refl δ).comp hθ))
    exact ⟨u, _, hu, hxu⟩
  obtain ⟨u, k, hu, rfl⟩ := key hx
  obtain ⟨v, l, hv, rfl⟩ := key hy
  obtain ⟨c, hc⟩ := isConj_iff.1 (hv.isConj hu)
  exact ⟨u, k, l, IsConj.refl _, isConj_iff.2 ⟨c, by rw [← conj_zpow, hc]⟩⟩

/-- Maps that extend over the punctures carry loops at one to loops at the other. -/
theorem map {k : C(X, X)} (hk : k x₀ = x₀) (h : Tendsto (f ∘ k) (comap f (𝓝 p)) (𝓝 q))
    (hx : IsLoopAt f x p) : IsLoopAt f (mapOfEq k hk x) q := by
  intro V hV
  obtain ⟨W, hW, hWV⟩ := h hV
  obtain ⟨b, hb, hbW⟩ := hx W hW
  exact ⟨k.comp b, hb.map_of_eq k hk, fun z => hWV (hbW z)⟩

end IsLoopAt

end DefectTQFT.AGS
