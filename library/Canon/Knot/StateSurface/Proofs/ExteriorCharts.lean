/-
Side charts of a flat surface in an adapted exterior.
-/
import Canon.Bridge.Proofs.Manifold3.SideChart
import Canon.Lemmas.SkeinStructure.Sector.HalfSheet
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorManifold
import Canon.Lemmas.SkeinStructure.StateSurface.RadialPush
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Side charts of a flat surface in an adapted exterior

Let `F` be flat away from the link, that is a coordinate plane in a chart at each such point, and
`E` an exterior adapted to `F`. Then `F ∩ E` has a side chart at each of its points. Off the tori
this is the chart of `F`. At a torus the tube gives coordinates in which `E` is `0 ≤ im` and `F`
is `re = 0` below, and the part of `F` above is straightened without moving the part below.

## Main results

* `SkeinStructure.exists_tubeChart`
* `SkeinStructure.exists_sideChart_exterior`
-/

noncomputable section

open scoped Manifold
open Metric Set Topology

namespace SkeinStructure

/-- The coordinates `(im, y, re)` of a point of `ℂ × ℝ`. -/
private def halfSpaceCoord : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.im, p.2, p.1.re]
  invFun v := ((v 2 : ℂ) + (v 0 : ℂ) * Complex.I, v 1)
  left_inv p := by simp
  right_inv v := PiLp.ext fun i => by fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An ambient chart in which a subspace is `0 ≤ im` and, in it, a set is `re = 0` gives a side
chart. -/
private theorem exists_sideChart_of_ambient {Z : Type*} [TopologicalSpace Z] {A F : Set Z}
    (Φ : OpenPartialHomeomorph Z (ℂ × ℝ)) (hA : ∀ z ∈ Φ.source, z ∈ A ↔ 0 ≤ (Φ z).1.im)
    (hF : ∀ z ∈ Φ.source, z ∈ A → (z ∈ F ↔ (Φ z).1.re = 0)) (a : A) (ha : (a : Z) ∈ Φ.source) :
    ∃ e, Manifold3.IsSideChart (Subtype.val ⁻¹' F : Set A) e ∧ a ∈ e.source := by
  let K := Φ.transHomeomorph halfSpaceCoord
  let V : Set A := Subtype.val ⁻¹' Φ.source
  have hK : ∀ z ∈ Φ.source, z ∈ A ↔ 0 ≤ K z 0 := fun z hz => by
    simpa [K, halfSpaceCoord] using hA z hz
  let g : V → EuclideanHalfSpace 3 := fun b => ⟨K b.1.1, (hK _ b.2).1 b.1.2⟩
  have hg : IsOpenEmbedding g := by
    have hi : IsEmbedding fun b : V => (⟨b.1.1, b.2⟩ : Φ.source) :=
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _
    have hc : Continuous fun b : V => K b.1.1 :=
      K.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun b => b.2
    refine ⟨IsEmbedding.of_comp (hc.subtype_mk fun b => (hK _ b.2).1 b.1.2) continuous_subtype_val
      (K.isOpenEmbedding_restrict.isEmbedding.comp hi), ?_⟩
    have hr : range g = Subtype.val ⁻¹' K.target := by
      refine Subset.antisymm ?_ fun v hv => ?_
      · rintro _ ⟨b, rfl⟩
        exact K.map_source b.2
      · exact ⟨⟨⟨K.symm v.1, (hK _ (K.map_target hv)).2 (by rw [K.right_inv hv]; exact v.2)⟩,
          K.map_target hv⟩, Subtype.ext (K.right_inv hv)⟩
    rw [hr]
    exact K.open_target.preimage continuous_subtype_val
  have : Nonempty V := ⟨⟨a, ha⟩⟩
  let ι := (Φ.open_source.preimage (continuous_subtype_val (p := (· ∈ A))))
    |>.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V → A)
  have hι : ∀ b : V, ι.symm b.1 = b := fun b =>
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
  refine ⟨ι.symm.trans (hg.toOpenPartialHomeomorph g), fun b hb => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ : b ∈ range (Subtype.val : V → A) := by simpa [ι] using hb.1
    show (b.1 : Z) ∈ F ↔ (g (ι.symm b.1)).1 2 = 0
    rw [hι, hF _ b.2 b.1.2]
    simp [g, K, halfSpaceCoord]
  · refine ⟨?_, ?_⟩ <;> simp [ι, V, ha]

/-- **Coordinates at a point of a torus** `ν (a, σ a)`: near it the tube is parametrised by
`(w, y)`, `im w` being the logarithm of the distance from the core and `re w` the angle from the
radius `σ`. -/
theorem exists_tubeChart {Z : Type*} [TopologicalSpace Z] {ν : Circle × ℂ → Z}
    (hν : IsOpenEmbedding ν) (σ : C(Circle, Circle)) (a₀ : Circle) :
    ∃ P : OpenPartialHomeomorph (ℂ × ℝ) Z, (0 : ℂ × ℝ) ∈ P.source ∧
      P 0 = ν (a₀, (σ a₀ : ℂ)) ∧ ∀ p ∈ P.source, ∃ (a : Circle) (w : ℂ), P p = ν (a, w) ∧
        ‖w‖ = Real.exp p.1.im ∧ (w = (‖w‖ : ℂ) * (σ a : ℂ) ↔ p.1.re = 0) := by
  let m : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := fun q => (a₀ * q.1, (σ (a₀ * q.1) : ℂ) * q.2)
      invFun := fun q => (a₀⁻¹ * q.1, ((σ q.1)⁻¹ : Circle) * q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp [← mul_assoc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let P₀ : ℂ × ℝ → Z := fun p =>
    ν (m (Circle.exp p.2, Complex.exp ((p.1.im : ℂ) + (p.1.re : ℂ) * Complex.I)))
  let κ : ℂ ≃ₜ ℂ :=
    { toFun := fun z => (z.im : ℂ) + (z.re : ℂ) * Complex.I
      invFun := fun z => (z.im : ℂ) + (z.re : ℂ) * Complex.I
      left_inv := fun z => by apply Complex.ext <;> simp
      right_inv := fun z => by apply Complex.ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hPo : IsOpenMap P₀ := hν.isOpenMap.comp (m.isOpenMap.comp
    ((isLocalHomeomorph_circleExp.isOpenMap.prodMap (Complex.isOpenMap_exp.comp κ.isOpenMap)).comp
      (Homeomorph.prodComm ℂ ℝ).isOpenMap))
  have hPc : Continuous P₀ := by fun_prop (disch := exact hν.continuous)
  let U : Set (ℂ × ℝ) := {p | |p.1.re| < 1 ∧ |p.2| < 1}
  have hUo : IsOpen U := (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.re|) (by fun_prop)
    continuous_const).inter (isOpen_lt (f := fun p : ℂ × ℝ => |p.2|) (by fun_prop) continuous_const)
  have hπ : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hlog : ∀ p ∈ U, ∀ z : ℂ, z = (p.1.im : ℂ) + (p.1.re : ℂ) * Complex.I →
      Complex.log (Complex.exp z) = z := by
    rintro p ⟨hp, -⟩ z rfl
    rw [abs_lt] at hp
    exact Complex.log_exp (by simp; linarith) (by simp; linarith)
  have hPi : InjOn P₀ U := by
    intro p hp q hq h
    have h' := m.injective (hν.injective h)
    simp only [Prod.mk.injEq] at h'
    have hp2 := abs_lt.1 hp.2
    have hq2 := abs_lt.1 hq.2
    have h2 := congrArg (fun z : Circle => Complex.arg z) h'.1
    simp only [Circle.arg_exp (show -Real.pi < p.2 by linarith) (show p.2 ≤ Real.pi by linarith),
      Circle.arg_exp (show -Real.pi < q.2 by linarith) (show q.2 ≤ Real.pi by linarith)] at h2
    have h1 := congrArg Complex.log h'.2
    rw [hlog p hp _ rfl, hlog q hq _ rfl] at h1
    exact Prod.ext (κ.injective h1) h2
  refine ⟨.ofContinuousOpen (hPi.toPartialEquiv P₀ U) hPc.continuousOn hPo hUo, ?_, ?_,
    fun p (hp : p ∈ U) => ⟨_, _, rfl, ?_, ?_⟩⟩
  · show |(0 : ℂ × ℝ).1.re| < 1 ∧ |(0 : ℂ × ℝ).2| < 1
    simp
  · show P₀ 0 = _
    simp [P₀, m]
  · simp [Complex.norm_exp, Circle.norm_coe]
  · show _ = (‖(m (Circle.exp p.2, _)).2‖ : ℂ) * (σ (m (Circle.exp p.2, _)).1 : ℂ) ↔ _
    simp only [m, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, norm_mul, Circle.norm_coe,
      one_mul, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [mul_comm ((Real.exp p.1.im : ℝ) : ℂ), mul_right_inj' (Circle.coe_ne_zero _),
      Complex.ofReal_exp]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have h1 := congrArg (fun z => (Complex.log z).im) h
    simp only [hlog p hp _ rfl] at h1
    rw [Complex.log_exp (by simp; exact Real.pi_pos) (by simp; exact Real.pi_pos.le)] at h1
    simpa using h1

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **The surface in an adapted exterior has side charts.** If `F` is a coordinate plane in a
chart at each of its points off the link, then its part in the exterior has a side chart at each
of its points. -/
theorem exists_sideChart_exterior (h : L.IsExteriorAdaptedTo F E)
    (hflat : ∀ x ∈ F, x ∉ L.carrier →
      ∃ e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ),
        x ∈ e.source ∧ ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) :
    ∀ x ∈ (Subtype.val ⁻¹' F : Set E),
      ∃ e, Manifold3.IsSideChart (Subtype.val ⁻¹' F : Set E) e ∧ x ∈ e.source := by
  intro x hx
  obtain ⟨e, hxe, he⟩ := hflat x hx (exterior_subset_compl_carrier h x.2)
  obtain ⟨ν, hν, -, hdisj, hray, hE⟩ := h
  rcases Tubes.exists_eq_or_mem_compl hν hdisj hE x.2 with ⟨i, ⟨a₀, w₀⟩, hw₀, hi⟩ | hout
  · obtain ⟨σ, hσ⟩ := hray i
    replace hw₀ : ‖w₀‖ = 1 := hw₀
    have hw : w₀ = (σ a₀ : ℂ) := by
      simpa [hw₀] using (hσ a₀ w₀ hw₀.le).1 (hi ▸ hx)
    obtain ⟨P, hP0, hPa, hP⟩ := exists_tubeChart (hν i) σ a₀
    have hPx : P 0 = x := by rw [hPa, ← hw, hi]
    have hmem : ∀ p ∈ P.source, (P p ∈ E ↔ 0 ≤ p.1.im) ∧
        (p.1.im ≤ 0 → (P p ∈ F ↔ p.1.re = 0)) := fun p hp => by
      obtain ⟨a, w, hpw, hn, hr⟩ := hP p hp
      refine ⟨?_, fun hi => ?_⟩
      · rw [hpw, Tubes.mem_exterior_iff hν hdisj hE, hn]
        exact Real.one_le_exp_iff
      · rw [hpw, hσ a w (by rw [hn]; exact Real.exp_le_one_iff.2 hi), hr]
    obtain ⟨Ψ, hΨ0, hΨs, hΨ⟩ := exists_straighten_upper (P.trans e)
      ⟨hP0, by show P 0 ∈ e.source; rw [hPx]; exact hxe⟩ (S := P ⁻¹' F) (fun q hq => he _ hq.2)
      fun q hq hi => (hmem q hq.1).2 hi
    refine exists_sideChart_of_ambient (P.symm.trans Ψ.symm) (fun z hz => ?_) (fun z hz hzE => ?_)
      x ⟨hPx ▸ P.map_source hP0, by
        show P.symm x ∈ Ψ.target; rw [← hPx, P.left_inv hP0]; exact hΨ0⟩
    · obtain ⟨hz1, hz2⟩ : z ∈ P.target ∧ P.symm z ∈ Ψ.target := hz
      obtain ⟨h1, -⟩ := hΨ _ (Ψ.map_target hz2)
      rw [Ψ.right_inv hz2, ← (hmem _ (P.map_target hz1)).1, P.right_inv hz1] at h1
      exact h1
    · obtain ⟨hz1, hz2⟩ : z ∈ P.target ∧ P.symm z ∈ Ψ.target := hz
      obtain ⟨h1, h2⟩ := hΨ _ (Ψ.map_target hz2)
      rw [Ψ.right_inv hz2] at h1 h2
      rw [← (hmem _ (P.map_target hz1)).1, P.right_inv hz1] at h1
      have h3 := h2 (h1.1 hzE)
      rw [mem_preimage, P.right_inv hz1] at h3
      exact h3
  · let W := e.restrOpen _ (Tubes.isClosed_iUnion_image_closedBall hν).isOpen_compl
    let t : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
      { toFun := fun p =>
          ((p.2 : ℂ) + ((p.1.re - (e x).1.re + 1 : ℝ) : ℂ) * Complex.I, p.1.im)
        invFun := fun p => (((p.1.im + (e x).1.re - 1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I, p.1.re)
        left_inv := fun p => Prod.ext (Complex.ext (by simp; ring) (by simp)) (by simp)
        right_inv := fun p => Prod.ext (Complex.ext (by simp) (by simp; ring)) (by simp)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (W.transHomeomorph t).source ∩ W.transHomeomorph t ⁻¹' {p | 0 < p.1.im}
    have hV : IsOpen V := (W.transHomeomorph t).isOpen_inter_preimage
      (isOpen_lt continuous_const (by fun_prop))
    refine exists_sideChart_of_ambient ((W.transHomeomorph t).restrOpen V hV) (fun z hz => ?_)
      (fun z hz _ => ?_) x ⟨⟨hxe, hout⟩, ⟨hxe, hout⟩, ?_⟩
    · exact iff_of_true (Tubes.compl_closedBundle_subset hE hz.1.2) (le_of_lt hz.2.2)
    · rw [he z hz.1.1]
      simp [W, t]
    · show 0 < (t (e x)).1.im
      simp [t]

end SkeinStructure
