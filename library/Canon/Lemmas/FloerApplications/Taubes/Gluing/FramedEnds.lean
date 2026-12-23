/-
The framings of the ends of framed curves as functions on the union of the curves.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.FramedUnion
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearEnds
import Canon.Lemmas.FloerApplications.Taubes.Signs.ReparametrisedFramings
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndSigns

/-!
# Ends of framed curves

In the frames of finitely many framed curves the framing of an end, carried far out, is read on
functions on the union of the curves. These move into the end. In its coordinate they become the
functions on the cylinder, in the frame in which the frame of the curve is given at the puncture.

## Main result

* `FarFloer.Taubes.exists_isNearEnd_frames`
-/

universe u

open Complex EmbeddedContact Filter Function Manifold3
open SingularInstanton (Border)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u : ι → Parametrisation M} {n : ℕ}
  {d : OrientationData α J} {lab : EndLabels u} {e : Fin n ≃ ι} {i : Fin n}
  {p : (u (e i)).Domain}
  (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
include hα hn hJ

/-- Far out in an end the vectors of its framing are forms along the curves. -/
private theorem eventually_carryTarget_mem (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Injective (curveDeriv (u k) z)) (h : lab.IsLabelling d)
    (hp : p ∈ (u (e i)).punctures) (hm : IsEndCover α (lab.orbit (e i) p) (lab.cover (e i) p)) :
    ∀ᶠ t : ℝ in atTop, ∀ j, (lab.endBorder d ⟨e i, p⟩ ((lab.sign (e i) p : ℤ) * t)).ψ j ∈
      normalTargets α J u := by
  obtain ⟨S⟩ := nonempty_sectionModel hα hn hJ hu hi h e
  have hr (k) : IsReparametrisation (u k) (u k) (.refl _) :=
    ⟨contMDiff_id, contMDiff_id, fun _ => Iff.rfl, fun _ _ => rfl⟩
  have hT (k) : T2Space (u k).Domain := (hu k).2.1
  have : T2Space (sumCurve e u).Domain := inferInstanceAs (T2Space (Σ k, (u (e k)).Domain))
  have hst : Tendsto (fun t : ℝ => ((lab.sign (e i) p : ℤ) : ℝ) * ((lab.sign (e i) p : ℤ) * t))
      atTop atTop := tendsto_id.congr fun t => by
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul, id]
  obtain ⟨f, hf, ψ, Q, h1, h2, -⟩ := S.exists_isNearEnd hα hn hJ hu hu hr h (lab' := lab) hp hm rfl
    rfl rfl (c := 0) (j := 0) (t := fun t => (lab.sign (e i) p : ℤ) * t)
    (tendsto_const_nhds.congr fun z => by simp) hst (by simp)
  filter_upwards [hf, h1, eventually_all.2 fun j => (h2 j).eventually_mem hst] with t h3 h4 h5
  rw [h4] at h3
  obtain ⟨Q', h6, -⟩ := h3
  rw [show lab.endBorder d ⟨e i, p⟩ ((lab.sign (e i) p : ℤ) * t) = _ from h6]
  exact fun j => (S.isIdentification_reparametrisation hα hJ hu hu hr).bijOn'.mapsTo
    (mem_decayingSpace_of_mem_surfaceTests (δ := 0) (h5 j)).1

omit hn [CompactSpace M] [T2Space M] in
/-- The values of a form that is carried to an end. -/
private theorem carryTarget_apply (hu : (u (e i)).IsCurve α J)
    (hC : ∀ x, α x (fun _ => d.frame (lab.orbit (e i) p) x) = 0) (t : ℝ) (f : CylinderField)
    {z : (u (e i)).Domain} (hz : z ∈ (u (e i)).interior) (a : ℂ) :
    let ζ := endCoordinate (u (e i)) p (lab.sign (e i) p) z
    z ∈ (chartAt ℂ p).source ∧ lab.carryTarget d ⟨e i, p⟩ t f (e i) z a =
      complexLine α J ((u (e i)).map z).2 (normalPart α J (u (e i)) z
        (0, d.frame (lab.orbit (e i) p) ((u (e i)).map z).2)) (f (ζ.re - t)
          (ζ.im + lab.turn (e i) p) *
            conj (endCoordinateDeriv (u (e i)) p (lab.sign (e i) p) z a)) ∨
    z ∉ (chartAt ℂ p).source ∧ lab.carryTarget d ⟨e i, p⟩ t f (e i) z a = 0 := by
  classical
  have h1 : lab.carryTarget d ⟨e i, p⟩ t f (e i) z a =
      if z ∈ (u (e i)).interior ∧ z ∈ (chartAt ℂ p).source then
        normalPart α J (u (e i)) z (frameMap J (d.frame (lab.orbit (e i) p)) ((u (e i)).map z).2
          (f ((endCoordinate (u (e i)) p (lab.sign (e i) p) z).re - t)
            ((endCoordinate (u (e i)) p (lab.sign (e i) p) z).im + lab.turn (e i) p) *
              conj (endCoordinateDeriv (u (e i)) p (lab.sign (e i) p) z a))) else 0 := by
    simp only [EndLabels.carryTarget, Function.update_self]
    split_ifs <;> rfl
  by_cases hs : z ∈ (chartAt ℂ p).source
  · refine .inl ⟨hs, ?_⟩
    rw [h1, if_pos ⟨hz, hs⟩, frameMap_eq_complexLine (hC _),
      normalPart_complexLine hα hJ (hu.2.2.2.2.2.1 z hz)]
  · exact .inr ⟨hs, h1.trans (if_neg fun h => hs h.2)⟩

omit hn [CompactSpace M] [T2Space M] in
/-- The functions of a framed curve that are read from the forms in an end. -/
private theorem isNearVector_frames {l : (k : ι) → (u k).Domain → ℤ}
    {E : (k : ι) → (u k).Domain → ℝ × Space} {X : (k : ι) → (u k).Domain → ℂ}
    {T : (k : ι) → (u k).Domain → ℂ →L[ℝ] ℂ} {A : (k : ι) → (u k).Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hu : ∀ k, IsFramedCurve α J (u k) (lab.sign k) (l k) (E k) (X k) (T k) (A k))
    {G : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] FormAlong u}
    (hG : ∀ f i z a, G f (e i) z a = complexLine α J ((u (e i)).map z).2 (E (e i) z)
      (f ⟨i, z⟩ * conj ((X (e i) z)⁻¹ * a))) (hp : p ∈ (u (e i)).punctures)
    (hC : ∀ x, α x (fun _ => d.frame (lab.orbit (e i) p) x) = 0)
    {ρ : ℝ → ℂ} (hρ1 : ∀ t, ‖ρ t‖ = 1)
    {W : (u (e i)).Domain → ℂ} (hW : ∀ᶠ z in 𝓝[≠] p, E (e i) z =
      complexLine α J ((u (e i)).map z).2 (normalPart α J (u (e i)) z
        (0, d.frame (lab.orbit (e i) p) ((u (e i)).map z).2)) (W z))
    (hWρ : Tendsto (fun z => W z - ρ (endCoordinate (u (e i)) p (lab.sign (e i) p) z).im) (𝓝[≠] p)
      (𝓝 0)) {f : CylinderField} {B D : ℝ} (hB : ∀ a b, ‖f a b‖ ≤ B)
    (hD : ∀ a b, D < |a| → f a b = 0)
    {ψ : ℝ → (sumCurve e u).Domain → ℂ} {t : ℝ → ℝ} {κ : Filter ℝ}
    (hψ : ∀ᶠ y in κ, ψ y ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign) ∧
      G (ψ y) = lab.carryTarget d ⟨e i, p⟩ (t y) f) :
    IsNearVector (sumCurve e u) ⟨i, p⟩ (lab.sign (e i) p) (l (e i) p) κ t ψ
      fun a b => conj (ρ b) * f a (b + lab.turn (e i) p) where
  contMDiffOn := hψ.mono fun y hy => hy.1.2.1
  exists_support := by
    refine ⟨D, ?_⟩
    filter_upwards [hψ] with y hy
    rintro ⟨k, z⟩ hz
    have h0 : toSum e u k z ∈ (sumCurve e u).interior := fun h => hz (hy.1.1 _ h)
    have hz' : z ∈ (u (e k)).interior := toSum_mem_interior.1 h0
    have h1 := hG (ψ y) k z (X (e k) z)
    rw [inv_mul_cancel₀ ((hu _).isSurfaceField.ne_zero z hz'), map_one, mul_one, hy.2] at h1
    have h2 : complexLine α J ((u (e k)).map z).2 (E (e k) z) (ψ y ⟨k, z⟩) ≠ 0 := fun h => hz <| by
      have h3 := quotientMap_complexLine hα hJ ((u (e k)).map z).2 (E (e k) z) (E (e k) z)
        (ψ y ⟨k, z⟩)
      rwa [h, map_zero, quotientMap_self hα hJ _ ((hu _).ne_zero z hz'), mul_one, eq_comm] at h3
    by_cases hk : k = i
    · subst hk
      rcases carryTarget_apply hα hJ (hu _).isCurve hC (t y) f hz' (X (e k) z) with h3 | h3
      · refine ⟨h0, toSum_mem_source.2 h3.1, ?_⟩
        rw [endCoordinate_sumCurve]
        by_contra! h4
        rw [← h1, h3.2, hD _ _ h4, zero_mul, map_zero] at h2
        exact h2 rfl
      · exact (h2 (h1.symm.trans h3.2)).elim
    · classical
      have h3 : lab.carryTarget d ⟨e i, p⟩ (t y) f (e k) = 0 :=
        Function.update_of_ne (e.injective.ne hk) _ _
      exact (h2 (h1.symm.trans (congrArg (fun η => η z (X (e k) z)) h3))).elim
  tendsto := by
    have : T2Space (u (e i)).Domain := (hu _).isCurve.2.1
    change Tendsto _ (κ ×ˢ 𝓝[≠] toSum e u i p) _
    rw [nhdsNE_toSum, prod_map_right, tendsto_map'_iff]
    have h1 := ((hWρ.norm.const_mul (2 * |B|)).comp (tendsto_snd (f := κ))).trans_eq
      (by rw [norm_zero, mul_zero])
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hψ.prod_inl _, (hW.and ((hWρ.norm.eventually_le_const
      (show ‖(0 : ℂ)‖ < 1 / 2 by norm_num)).and (((hu _).isSurfaceField.eventually_eq p hp).and
        ((eventually_mem_interior p).and (nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds
          (mem_chart_source ℂ p))))))).prod_inr _] with ⟨y, z⟩ hy ⟨h2, h3, h4, h5, h6⟩
    dsimp only at hy h2 h3 h4 h5 h6
    change ‖endTurn (sumCurve e u) ⟨i, p⟩ _ _ ⟨i, z⟩ * ψ y ⟨i, z⟩ -
      conj (ρ (endCoordinate (sumCurve e u) ⟨i, p⟩ _ ⟨i, z⟩).im) *
        f ((endCoordinate (sumCurve e u) ⟨i, p⟩ _ ⟨i, z⟩).re - t y)
          ((endCoordinate (sumCurve e u) ⟨i, p⟩ _ ⟨i, z⟩).im + lab.turn (e i) p)‖ ≤
      2 * |B| * ‖W z - ρ (endCoordinate (u (e i)) p (lab.sign (e i) p) z).im‖
    rw [endTurn_sumCurve, endCoordinate_sumCurve]
    have h7 := hG (ψ y) i z (X (e i) z)
    rcases carryTarget_apply hα hJ (hu _).isCurve hC (t y) f h5 (X (e i) z) with h8 | h8
    swap
    · exact (h8.1 h6).elim
    have h9 := norm_endTurn (v := u (e i)) (p := p) (s := lab.sign (e i) p) (l (e i) p) z
    have h10 := hρ1 (endCoordinate (u (e i)) p (lab.sign (e i) p) z).im
    have h11 := hB ((endCoordinate (u (e i)) p (lab.sign (e i) p) z).re - t y)
      ((endCoordinate (u (e i)) p (lab.sign (e i) p) z).im + lab.turn (e i) p)
    rw [inv_mul_cancel₀ ((hu _).isSurfaceField.ne_zero z h5), map_one, mul_one, hy.2, h8.2, h4, h2,
      complexLine_complexLine hα hJ] at h7
    set b := f ((endCoordinate (u (e i)) p (lab.sign (e i) p) z).re - t y)
      ((endCoordinate (u (e i)) p (lab.sign (e i) p) z).im + lab.turn (e i) p)
    set r := ρ (endCoordinate (u (e i)) p (lab.sign (e i) p) z).im
    set a := endTurn (u (e i)) p (lab.sign (e i) p) (l (e i) p) z
    set N := normalPart α J (u (e i)) z (0, d.frame (lab.orbit (e i) p) ((u (e i)).map z).2)
    have hN : N ≠ 0 := fun h => (hu _).ne_zero z h5 (by rw [h2, h, complexLine_apply]; simp)
    have h12 := congrArg (quotientMap α J ((u (e i)).map z).2 N) h7
    rw [quotientMap_complexLine hα hJ, quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ hN,
      mul_one, mul_one] at h12
    have h13 : 1 / 2 ≤ ‖W z‖ := by
      have h13 := norm_sub_norm_le r (W z)
      rw [norm_sub_rev, h10] at h13
      linarith
    have h14 : W z ≠ 0 := norm_pos_iff.1 (by linarith)
    have h15 : conj r * r = 1 := by
      rw [conj_mul', h10]
      simp
    have h16 : a * conj a = 1 := by
      rw [mul_conj', h9]
      simp
    have h17 : a * ψ y ⟨i, z⟩ - conj r * b = -(conj r * b * (W z)⁻¹ * (W z - r)) := by
      field_simp
      linear_combination b * h16 - a * h12 - b * h15
    rw [h17, norm_neg, norm_mul, norm_mul, norm_mul, norm_conj, h10, one_mul, norm_inv, mul_comm 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (h11.trans (le_abs_self B))
      ((inv_le_comm₀ (by linarith) two_pos).2 (by linarith)) (by positivity) (abs_nonneg B))
      (norm_nonneg _)

/-- The values of functions at points of an end. -/
private theorem isNearForm_frames {E : (k : ι) → (u k).Domain → ℝ × Space}
    {F : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] SectionAlong u}
    (hF : ∀ f i z, F f (e i) z = complexLine α J ((u (e i)).map z).2 (E (e i) z) (f ⟨i, z⟩))
    (hu : (u (e i)).IsCurve α J)
    (hC : (u (e i)).IsEnd α p (lab.sign (e i) p) (lab.orbit (e i) p) (lab.cover (e i) p))
    {ρ : ℝ → ℂ} (hρ : Continuous ρ) (hρp : Periodic ρ 1)
    {W : (u (e i)).Domain → ℂ} (hW : ∀ᶠ z in 𝓝[≠] p, E (e i) z =
      complexLine α J ((u (e i)).map z).2 (normalPart α J (u (e i)) z
        (0, d.frame (lab.orbit (e i) p) ((u (e i)).map z).2)) (W z))
    (hWρ : Tendsto (fun z => W z - ρ (endCoordinate (u (e i)) p (lab.sign (e i) p) z).im) (𝓝[≠] p)
      (𝓝 0)) {q : CylinderField → ℝ} (hq : q ∈ cylinderForms) {t : ℝ → ℝ} {κ : Filter ℝ}
    (ht : Tendsto (fun y => (lab.sign (e i) p : ℤ) * t y) κ atTop) :
    IsNearForm (sumCurve e u) ⟨i, p⟩ (lab.sign (e i) p) κ t
      (fun y f => q (lab.readSection d ⟨e i, p⟩ (t y) (F f)))
      fun f => q fun a b => ρ (b - lab.turn (e i) p) * f a (b - lab.turn (e i) p) := by
  have : T2Space (u (e i)).Domain := hu.2.1
  obtain ⟨a, b, w, rfl⟩ := hq
  obtain ⟨hψ, hψα, hψ1⟩ := d.isFrame _ hC.mem_reebOrbits
  set s := lab.sign (e i) p
  set C := lab.orbit (e i) p
  set τ := lab.turn (e i) p
  let z (y : ℝ) : (u (e i)).Domain := endMap (u (e i)) p s ((a + t y : ℝ) + (b - τ : ℝ) * I)
  have hread (y : ℝ) (η : SectionAlong u) : lab.readSection d ⟨e i, p⟩ (t y) η a b =
      quotientMap α J ((u (e i)).map (z y)).2 (0, d.frame C ((u (e i)).map (z y)).2)
        (η (e i) (z y)) := by
    have h1 : (u (e i)).endPoint p s
        (Real.exp (-((s : ℤ) : ℝ) * (2 * Real.pi) * (a + t y)), b - τ) = z y := by
      refine congrArg ((u (e i)).endPoint p s) (Prod.ext (congrArg Real.exp ?_) ?_)
      · rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
        ring
      · simp
    refine Eq.trans ?_ (frameCoordinate_eq_quotientMap hα hJ (hψα _) _)
    simp only [EndLabels.readSection]
    rw [h1]
  obtain ⟨hz, hz'⟩ := tendsto_endCoordinate_symm (f := .refl (u (e i)).Domain) (c := 0) (θ := 0)
    (tendsto_const_nhds.congr fun z => by simp) ht (tendsto_const_nhds.congr fun y =>
      (sub_self _).symm) a (b - τ) (z := z) fun y => rfl
  rw [sub_zero] at hz'
  let Q (y : ℝ) : ℂ :=
    quotientMap α J ((u (e i)).map (z y)).2 (0, d.frame C ((u (e i)).map (z y)).2) (E (e i) (z y))
  have hQ : Tendsto Q κ (𝓝 (ρ (b - τ))) := by
    have h1 := tendsto_of_tendsto_exp (F := fun ζ => ρ ζ.im) (hρ.comp continuous_im).continuousAt
      (fun w => by simpa using hρp w.im) hz'
    simp only [sub_im, ofReal_im, sub_zero, add_im, im_ofReal_mul, I_im, mul_one, zero_add] at h1
    have h2 := (hWρ.comp hz).add h1
    simp only [comp_apply, sub_add_cancel, zero_add] at h2
    have h3 := (tendsto_frameCoordinate_normalPart hα hn hJ hu hψ hψα hC
      (fun y hy h0 => zero_ne_one ((ContinuousAlternatingMap.map_coord_zero _ 0 h0).symm.trans
        (hψ1 y hy))) 1).comp hz
    have h4 := h2.mul h3
    rw [mul_one] at h4
    refine h4.congr' ?_
    filter_upwards [hz.eventually hW] with y h5
    simp only [comp_apply, Q, h5]
    rw [frameCoordinate_eq_quotientMap hα hJ (hψα _), quotientMap_complexLine hα hJ,
      quotientMap_complexLine hα hJ, one_mul]
  refine ⟨fun y => ⟨i, z y⟩, fun y => w.comp (ContinuousLinearMap.mul ℝ ℂ (Q y)), a, b - τ,
    w.comp (ContinuousLinearMap.mul ℝ ℂ (ρ (b - τ))), fun y => funext fun f => congrArg w ?_, rfl,
    ?_, ?_, ?_⟩
  · rw [hread, hF, quotientMap_complexLine hα hJ]
    exact mul_comm _ _
  · filter_upwards [hz.eventually (eventually_mem_interior p), (hz.mono_right
      nhdsWithin_le_nhds).eventually ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
      with y h1 h2
    exact ⟨toSum_mem_interior.2 h1, toSum_mem_source.2 h2⟩
  · have h1 : Continuous fun c : ℂ => w.comp (ContinuousLinearMap.mul ℝ ℂ c) := by fun_prop
    exact (h1.tendsto _).comp hQ
  · refine hz'.congr fun y => ?_
    exact congrArg (fun ζ : ℂ => exp (2 * Real.pi * (ζ - t y)))
      (endCoordinate_sumCurve i p (z y) s).symm

/-- **The framings of the ends** of framed curves. The frame of the curve at the puncture `p` is the
function `ρ` of the angle in the frame of the data. -/
theorem exists_isNearEnd_frames (h : lab.IsLabelling d) {l : (k : ι) → (u k).Domain → ℤ}
    {E : (k : ι) → (u k).Domain → ℝ × Space} {X : (k : ι) → (u k).Domain → ℂ}
    {T : (k : ι) → (u k).Domain → ℂ →L[ℝ] ℂ} {A : (k : ι) → (u k).Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hu : ∀ k, IsFramedCurve α J (u k) (lab.sign k) (l k) (E k) (X k) (T k) (A k))
    {F : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] SectionAlong u}
    {G : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] FormAlong u}
    (hF : ∀ f i z, F f (e i) z = complexLine α J ((u (e i)).map z).2 (E (e i) z) (f ⟨i, z⟩))
    (hG : ∀ f i z a, G f (e i) z a = complexLine α J ((u (e i)).map z).2 (E (e i) z)
      (f ⟨i, z⟩ * conj ((X (e i) z)⁻¹ * a)))
    (hI : IsIdentification F G (surfaceSpace (sumCurve e u) (onSum e lab.sign))
      (surfaceSpace (sumCurve e u) (onSum e lab.sign)) (surfaceForms (sumCurve e u))
      (normalSections α J u) (normalTargets α J u) (normalForms u))
    (hp : p ∈ (u (e i)).punctures) (hm : IsEndCover α (lab.orbit (e i) p) (lab.cover (e i) p))
    {ρ : ℝ → ℂ} (hρ : Continuous ρ) (hρp : Periodic ρ 1) (hρ1 : ∀ t, ‖ρ t‖ = 1)
    {W : (u (e i)).Domain → ℂ} (hW : ∀ᶠ z in 𝓝[≠] p, E (e i) z =
      complexLine α J ((u (e i)).map z).2 (normalPart α J (u (e i)) z
        (0, d.frame (lab.orbit (e i) p) ((u (e i)).map z).2)) (W z))
    (hWρ : Tendsto (fun z => W z - ρ (endCoordinate (u (e i)) p (lab.sign (e i) p) z).im) (𝓝[≠] p)
      (𝓝 0)) : ∃ f : ℝ → Border ((sumCurve e u).Domain → ℂ) ((sumCurve e u).Domain → ℂ),
      (∀ᶠ t in atTop, IsReading F G (f t)
        (lab.endBorder d ⟨e i, p⟩ ((lab.sign (e i) p : ℤ) * t))) ∧
      IsNearEnd (sumCurve e u) ⟨i, p⟩ (lab.sign (e i) p) (l (e i) p) atTop
        (fun t => (lab.sign (e i) p : ℤ) * t) f (turnedBorder (lab.turn (e i) p) ρ
          (d.framing (lab.orbit (e i) p) (lab.cover (e i) p))) := by
  have hmem := eventually_carryTarget_mem hα hn hJ (fun k => (hu k).isCurve)
    (fun k => (hu k).injective_curveDeriv) h hp hm
  have hC := (h (e i) p hp).1
  obtain ⟨Φ, hΦ, -⟩ := id hn
  obtain ⟨γ, -, -, hγ⟩ := d.isReebOrbit _ hC.mem_reebOrbits
  obtain ⟨⟨hB, hQ, -⟩, -, hD⟩ := d.isFraming _ hC.mem_reebOrbits _ hm Φ hΦ (γ 0) hγ
  have h1 (t : ℝ) (j) : ∃ ψ, (lab.endBorder d ⟨e i, p⟩ ((lab.sign (e i) p : ℤ) * t)).ψ j ∈
      normalTargets α J u → ψ ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign) ∧
        G ψ = (lab.endBorder d ⟨e i, p⟩ ((lab.sign (e i) p : ℤ) * t)).ψ j := by
    by_cases h0 : (lab.endBorder d ⟨e i, p⟩ ((lab.sign (e i) p : ℤ) * t)).ψ j ∈ normalTargets α J u
    · obtain ⟨ψ, h1, h2⟩ := hI.bijOn'.surjOn h0
      exact ⟨ψ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 => (h0 h1).elim⟩
  choose ψ hψ using h1
  refine ⟨fun t => ⟨_, _, ψ t, fun f => (lab.endBorder d ⟨e i, p⟩
    ((lab.sign (e i) p : ℤ) * t)).Q (F f), (lab.endBorder d ⟨e i, p⟩
      ((lab.sign (e i) p : ℤ) * t)).M⟩, ?_, ψ, _, .of_forall fun t => rfl, fun j => ?_, fun k => ?_⟩
  · filter_upwards [hmem] with t ht
    refine ⟨(lab.endBorder d ⟨e i, p⟩ ((lab.sign (e i) p : ℤ) * t)).Q, ?_, fun _ => rfl⟩
    exact congrArg (Sigma.mk _) (congrArg (Sigma.mk _) (congrArg (·, _)
      (funext fun j => ((hψ t j (ht j)).2).symm)))
  · obtain ⟨D, hD⟩ := hD j
    obtain ⟨B, hB⟩ := (isPeriodicField_of_mem (hB j)).exists_bound D
    refine isNearVector_frames hα hJ hu hG hp (d.isFrame _ hC.mem_reebOrbits).2.1 hρ1 hW hWρ
      (B := |B|) (D := D) (fun a b => ?_) hD (hmem.mono fun t ht => hψ t j (ht j))
    rcases le_or_gt |a| D with h1 | h1
    · exact (hB a b h1).trans (le_abs_self B)
    · rw [hD a b h1, norm_zero]
      exact abs_nonneg B
  · refine isNearForm_frames hα hn hJ hF (hu _).isCurve hC hρ hρp hW hWρ (hQ k)
      (tendsto_id.congr fun t => ?_)
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul, id]

end FarFloer.Taubes
