/-
Tests for orientation and lifts on the Farey set of a surface.
-/
import Canon.FareySet.SurfaceSymmetry
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.FareySet.AngleOrder
import Canon.Lemmas.FareySet.DiscCusp
import Canon.Lemmas.FareySet.DiscOrientation
import Canon.Lemmas.FareySet.HyperbolicTorus
import Canon.Lemmas.FareySet.PuncturedDiscModel
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.Topology.DiscInterlaced
import Mathlib.Order.Circular.ZMod
import Mathlib.Topology.Order.ExtendFrom

/-!
# Tests for `FareySet.InducesOrientation` and `FareySet.IsSymmetryOver`

The open disc is its own universal cover, with a cusp at every point of the circle.

* The counterclockwise order of the cusps is counterclockwise for the standard orientation and
  not for the opposite one, for which the clockwise order is.
* Arcs of the cover whose ends alternate in the order of the cusps meet.  So the order `1`, `-1`,
  `i`, `-i` of four cusps of the disc is counterclockwise for no orientation.
* The covering map is constant near no point.
* A rotation induces the translation of the cusps by its angle and no other permutation.
* On the hyperbolic torus with one puncture the order of the rational numbers and infinity is
  counterclockwise for the orientation of the Riemann surface.
* Lifts compose and invert; the lifts of the identity include every deck transformation, and on
  the torus with one puncture one of them moves a cusp.
* On a triangulated surface two lifts of one homeomorphism differ by a deck transformation and
  every lift normalises the deck group.
* The punctured disc with one marked point, covered by the disc, has countably many cusps in the
  counterclockwise order for the standard orientation.  The identity induces exactly the
  translations of the cusps and the conjugation exactly the reflections.
-/

namespace FareySet.SurfaceSymmetryTests

open Filter Topology Set
open scoped Manifold ComplexConjugate

/-- Value: the counterclockwise order is counterclockwise for the standard orientation. -/
theorem inducesOrientation_disc :
    InducesOrientation DiscModel.orientation (id : DiscModel.disc → DiscModel.disc)
      DiscModel.cusp :=
  DiscModel.inducesOrientation

/-- Value: the clockwise order is counterclockwise for the opposite orientation. -/
theorem inducesOrientation_disc_neg :
    InducesOrientation (-DiscModel.orientation) (id : DiscModel.disc → DiscModel.disc)
      (fun c => DiscModel.cusp (-c)) :=
  DiscModel.inducesOrientation_neg

/-- Failure: the counterclockwise order is not counterclockwise for the opposite orientation. -/
theorem not_inducesOrientation_disc_neg :
    ¬ InducesOrientation (-DiscModel.orientation) (id : DiscModel.disc → DiscModel.disc)
      DiscModel.cusp :=
  DiscModel.not_inducesOrientation_neg

/-- Value: on the hyperbolic torus with one puncture, covered by the upper half plane, the cyclic
order of the cusps, the rational numbers and infinity, is counterclockwise for the orientation of
the Riemann surface. -/
theorem inducesOrientation_torus :
    ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) Modular.Torus,
      (∀ x, o.toFun x = (Complex.basisOneI.reindex
        (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      InducesOrientation o Modular.torusProj Modular.horoballs :=
  let ⟨o, ho⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation Modular.Torus
  ⟨o, ho, Modular.inducesOrientation_torus ho⟩

/-- Failure: nothing is counterclockwise when two different points have one neighbourhood filter
and lie in a cyclically ordered triple. -/
theorem not_inducesOrientation_of_cusp_eq {S C E : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) 1 S] [CircularOrder C] [TopologicalSpace E]
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (p : E → S) (cusp : C → Filter E) {a b c : C}
    (h : sbtw a b c) (ha : (cusp a).NeBot) (hab : cusp a = cusp b) :
    ¬ InducesOrientation o p cusp := by
  rintro ⟨g, θ, -, -, -, hlim, hθ, -⟩
  have := (hθ a b c).1 h
  rw [toCircle_coe_injective (tendsto_nhds_unique (hlim a) (hab ▸ hlim b))] at this
  exact sbtw_irrefl_left this

/-- Value: the rotation by `φ` induces the translation of the cusps by `φ` and nothing else. -/
theorem isSymmetryOver_rotate_iff (φ : Real.Angle) (Φ : Equiv.Perm Real.Angle) :
    IsSymmetryOver (id : DiscModel.disc → DiscModel.disc) DiscModel.cusp (DiscModel.rotate φ) Φ ↔
      Φ = Equiv.addLeft φ := by
  constructor
  · rintro ⟨ψ, hψ, hc⟩
    have h : ⇑ψ = ⇑(DiscModel.rotate φ) := funext hψ
    refine Equiv.ext fun c => DiscModel.cusp_injective ?_
    rw [← hc, h, DiscModel.map_rotate_cusp]
    rfl
  · rintro rfl
    exact ⟨DiscModel.rotate φ, fun _ => rfl, fun c => DiscModel.map_rotate_cusp φ c⟩

/-- Value: the quarter turn induces the translation by a quarter turn. -/
theorem isSymmetryOver_quarter_turn :
    IsSymmetryOver (id : DiscModel.disc → DiscModel.disc) DiscModel.cusp
      (DiscModel.rotate ((Real.pi / 2 : ℝ) : Real.Angle))
      (Equiv.addLeft ((Real.pi / 2 : ℝ) : Real.Angle)) :=
  (isSymmetryOver_rotate_iff _ _).2 rfl

/-- Failure: the identity does not induce the half turn. -/
theorem not_isSymmetryOver_half_turn :
    ¬ IsSymmetryOver (id : DiscModel.disc → DiscModel.disc) DiscModel.cusp
      (Homeomorph.refl DiscModel.disc) (Equiv.addLeft ((Real.pi : ℝ) : Real.Angle)) := by
  rintro ⟨ψ, hψ, hc⟩
  have h : ⇑ψ = id := funext hψ
  have h0 := hc 0
  rw [h, map_id] at h0
  refine Real.Angle.pi_ne_zero ?_
  simpa using (DiscModel.cusp_injective h0).symm

variable {S C E : Type*} [TopologicalSpace S] [TopologicalSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- Property: the covering map is constant near no point. -/
theorem exists_ne_of_mem_nhds [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] [CircularOrder C]
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} (h : InducesOrientation o p cusp) {e : E} {U : Set E}
    (hU : U ∈ 𝓝 e) : ∃ e' ∈ U, p e' ≠ p e := by
  obtain ⟨_, _, -, -, -, -, -, hloc⟩ := h
  obtain ⟨σ, a, rfl, hσ, ⟨A, hA, -⟩, -⟩ := hloc e
  by_contra hne
  push Not at hne
  have hc : (fun _ => p (σ a)) =ᶠ[𝓝 a] p ∘ σ := by
    filter_upwards [hσ.self_of_nhds hU] with z hz
    exact (hne _ hz).symm
  have h1 : A (show TangentSpace 𝓘(ℝ, ℂ) a from (1 : ℂ)) = 0 := by
    rw [hA, ← hc.mfderiv_eq, mfderiv_const]
    rfl
  exact one_ne_zero (α := ℂ) (A.injective (h1.trans (map_zero A).symm))

/-- Property: two arcs of the cover whose ends alternate in the cyclic order of the cusps meet. -/
theorem exists_eq_of_alternating [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] [CircularOrder C]
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} (h : InducesOrientation o p cusp) {u v : ℝ → E}
    (hu : ContinuousOn u (Ioo 0 1)) (hv : ContinuousOn v (Ioo 0 1)) {a b c d : C}
    (ha : Tendsto u (𝓝[>] 0) (cusp a)) (hb : Tendsto u (𝓝[<] 1) (cusp b))
    (hc : Tendsto v (𝓝[>] 0) (cusp c)) (hd : Tendsto v (𝓝[<] 1) (cusp d))
    (hcb : sbtw a c b) (hda : sbtw b d a) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, u s = v t := by
  obtain ⟨g, θ, hg, hinj, hlt, hlim, hθ, -⟩ := h
  have ext : ∀ {w : ℝ → E} {x y : C}, ContinuousOn w (Ioo 0 1) → Tendsto w (𝓝[>] 0) (cusp x) →
      Tendsto w (𝓝[<] 1) (cusp y) → ∃ F : unitInterval → ℂ, Continuous F ∧
        F 0 = (θ x).toCircle ∧ F 1 = (θ y).toCircle ∧ ∀ t : unitInterval,
          F t = (θ x).toCircle ∨ F t = (θ y).toCircle ∨ (t : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ F t = g (w t) :=
    fun {w x y} hw h0 h1 => by
      have hc := hg.comp_continuousOn hw
      have e0 := eq_lim_at_left_extendFrom_Ioo (f := g ∘ w) zero_lt_one ((hlim x).comp h0)
      have e1 := eq_lim_at_right_extendFrom_Ioo (f := g ∘ w) zero_lt_one ((hlim y).comp h1)
      refine ⟨fun t => extendFrom (Ioo 0 1) (g ∘ w) t, continuousOn_iff_continuous_domRestrict.1
        (continuousOn_Icc_extendFrom_Ioo hc ((hlim x).comp h0) ((hlim y).comp h1)), e0, e1,
        fun t => ?_⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc t.2 with h | h | h
      · exact Or.inl ((congrArg _ h).trans e0)
      · exact Or.inr (Or.inl ((congrArg _ h).trans e1))
      · exact Or.inr (Or.inr ⟨h, extendFrom_extends hc _ h⟩)
  obtain ⟨F, hF, hF0, hF1, hFt⟩ := ext hu ha hb
  obtain ⟨G, hG, hG0, hG1, hGt⟩ := ext hv hc hd
  have n1 : ∀ x : C, ‖((θ x).toCircle : ℂ)‖ = 1 := fun x => Circle.norm_coe _
  have hac := cross_pos_of_sbtw ((hθ _ _ _).1 hcb)
  have had := cross_pos_of_sbtw ((hθ _ _ _).1 (sbtw_cyclic_right hda))
  obtain ⟨s, t, hst⟩ := Complex.exists_eq_of_interlaced_closedBall hF hG
    (fun t => (hFt t).elim (fun e => e ▸ (n1 _).le) fun h => h.elim (fun e => e ▸ (n1 _).le)
      fun e => e.2 ▸ (hlt _).le)
    (fun t => (hGt t).elim (fun e => e ▸ (n1 _).le) fun h => h.elim (fun e => e ▸ (n1 _).le)
      fun e => e.2 ▸ (hlt _).le)
    (hF0 ▸ n1 _) (hF1 ▸ n1 _) (hG0 ▸ n1 _) (hG1 ▸ n1 _)
    (by
      rw [hF0, hF1, hG0]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hac ⊢
      linarith)
    (by rw [hF0, hF1, hG1]; exact had)
  have hne : ∀ {x y : C}, ((θ x).toCircle : ℂ) = (θ y).toCircle → θ x = θ y :=
    fun h => toCircle_coe_injective h
  have h1 := (hθ _ _ _).1 hcb
  have h2 := (hθ _ _ _).1 hda
  rcases hFt s with hs | hs | ⟨hs, es⟩ <;> rcases hGt t with ht | ht | ⟨ht, et⟩
  · exact absurd h1 (hne (hs.symm.trans (hst.trans ht)) ▸ sbtw_irrefl_left)
  · exact absurd h2 (hne (hs.symm.trans (hst.trans ht)) ▸ sbtw_irrefl_right)
  · exact absurd (hlt (v t)) (by rw [← et, ← hst, hs, n1]; exact lt_irrefl _)
  · exact absurd h1 (hne (hs.symm.trans (hst.trans ht)) ▸ sbtw_irrefl_right)
  · exact absurd h2 (hne (hs.symm.trans (hst.trans ht)) ▸ sbtw_irrefl_left)
  · exact absurd (hlt (v t)) (by rw [← et, ← hst, hs, n1]; exact lt_irrefl _)
  · exact absurd (hlt (u s)) (by rw [← es, hst, ht, n1]; exact lt_irrefl _)
  · exact absurd (hlt (u s)) (by rw [← es, hst, ht, n1]; exact lt_irrefl _)
  · exact ⟨s, hs, t, ht, hinj (es.symm.trans (hst.trans et))⟩

/-- Failure: the cusps of the disc at `1`, `-1`, `i`, `-i` are counterclockwise in this order for no
orientation, since the chords from `1` to `i` and from `-1` to `-i` do not meet. -/
theorem not_inducesOrientation_crossed (o : Manifold.Orientation 𝓘(ℝ, ℂ) DiscModel.disc) :
    ¬ InducesOrientation o (id : DiscModel.disc → DiscModel.disc) fun k : Fin 4 =>
      DiscModel.cusp ((![0, Real.pi, Real.pi / 2, -(Real.pi / 2)] k : ℝ) : Real.Angle) := by
  intro h
  let w : ℝ → ℂ := fun t => ⟨1 - t, t⟩
  have hwc : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hw : ∀ z : ℂ, ‖z‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) 1, z * w t ∈ DiscModel.disc := fun z hz t ht => by
    show z * w t ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, hz, one_mul, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply]
    show (1 - t) * (1 - t) + t * t < 1
    nlinarith [ht.1, ht.2]
  have hc : ∀ z : ℂ, ‖z‖ = 1 → ContinuousOn (fun t => DiscModel.toDisc (z * w t)) (Ioo 0 1) :=
    fun z hz t ht => ((DiscModel.continuousAt_toDisc ⟨_, hw z hz t ht⟩).comp
      (f := fun t => z * w t) (continuous_const.mul hwc).continuousAt).continuousWithinAt
  have hl : ∀ z : ℂ, ‖z‖ = 1 → ∀ {l : Filter ℝ} {x : ℝ} {α : Real.Angle}, l ≤ 𝓝 x →
      (∀ᶠ t in l, t ∈ Ioo (0 : ℝ) 1) → z * w x = α.toCircle →
        Tendsto (fun t => DiscModel.toDisc (z * w t)) l (DiscModel.cusp α) :=
    fun z hz l x α hlx hI e => tendsto_comap_iff.2 <| Tendsto.congr'
      (hI.mono fun t ht => by
        show z * w t = _
        rw [Function.comp_apply, DiscModel.toDisc_of_mem (hw z hz t ht)])
      (((continuous_const.mul hwc).tendsto' x _ e).mono_left hlx)
  have i0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have i1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have n2 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have hp : ∀ {x : ℝ} {z : ℂ}, z.re = Real.cos x → z.im = Real.sin x →
      z = ((x : Real.Angle).toCircle : ℂ) := fun hr hi => by
    refine Complex.ext ?_ ?_ <;> simp [hr, hi]
  obtain ⟨s, hs, t, ht, e⟩ := exists_eq_of_alternating h (hc 1 n1) (hc (-1) n2) (a := 0) (b := 2)
    (c := 1) (d := 3) (hl 1 n1 nhdsWithin_le_nhds i0 (hp (by simp [w]) (by simp [w])))
    (hl 1 n1 nhdsWithin_le_nhds i1 (hp (by simp [w]) (by simp [w])))
    (hl (-1) n2 nhdsWithin_le_nhds i0 (hp (by simp [w]) (by simp [w])))
    (hl (-1) n2 nhdsWithin_le_nhds i1 (hp (by simp [w]) (by simp [w])))
    (Fin.sbtw_iff.2 (by decide)) (Fin.sbtw_iff.2 (by decide))
  have e' := congrArg (fun z : DiscModel.disc => (z : ℂ).im) e
  simp only [DiscModel.toDisc_of_mem (hw 1 n1 s hs),
    DiscModel.toDisc_of_mem (hw (-1) n2 t ht)] at e'
  have e'' : s = -t := by simpa [w] using e'
  linarith [hs.1, ht.1]

/-- Property: the identity induces the identity. -/
theorem isSymmetryOver_refl : IsSymmetryOver p cusp (Homeomorph.refl S) 1 :=
  ⟨Homeomorph.refl E, fun _ => rfl, fun _ => map_id⟩

/-- Property: lifts compose. -/
theorem isSymmetryOver_trans {φ φ' : S ≃ₜ S} {Φ Φ' : Equiv.Perm C}
    (h : IsSymmetryOver p cusp φ Φ) (h' : IsSymmetryOver p cusp φ' Φ') :
    IsSymmetryOver p cusp (φ.trans φ') (Φ' * Φ) := by
  obtain ⟨ψ, hψ, hc⟩ := h
  obtain ⟨ψ', hψ', hc'⟩ := h'
  refine ⟨ψ.trans ψ', fun e => by simp [hψ, hψ'], fun c => ?_⟩
  show map (ψ' ∘ ψ) (cusp c) = _
  rw [← map_map, hc, hc']
  rfl

/-- Property: lifts invert. -/
theorem isSymmetryOver_symm {φ : S ≃ₜ S} {Φ : Equiv.Perm C}
    (h : IsSymmetryOver p cusp φ Φ) : IsSymmetryOver p cusp φ.symm Φ⁻¹ := by
  obtain ⟨ψ, hψ, hc⟩ := h
  refine ⟨ψ.symm, fun e => ?_, fun c => ?_⟩
  · rw [← φ.symm_apply_apply (p (ψ.symm e)), ← hψ, ψ.apply_symm_apply]
  · have h1 := hc (Φ⁻¹ c)
    rw [show Φ (Φ⁻¹ c) = c from Φ.apply_symm_apply c] at h1
    rw [← h1, map_map, ψ.symm_comp_self, map_id]

/-- Property: a deck transformation of a triangulated surface is a lift of the identity. -/
theorem isSymmetryOver_deck {G ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [MulAction G E] [SimplyConnectedSpace E] (T : IdealTriangulation G p cusp ι) (g : G) :
    IsSymmetryOver p cusp (Homeomorph.refl S) (MulAction.toPerm g) := by
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  exact ⟨Homeomorph.smul g,
    fun e => T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩, T.map_smul_cusp g⟩

/-- Value: on the torus with one puncture a lift of the identity moves a cusp. -/
theorem exists_isSymmetryOver_torus_ne_one :
    ∃ Φ : Equiv.Perm Modular.Cusp, Φ ≠ 1 ∧
      IsSymmetryOver (modelProj Modular.torusGroup Modular.Cusp (Fin 3))
        (modelCusp Modular.torusGroup Modular.Cusp (Fin 3))
        (Homeomorph.refl (ModelSurface Modular.torusGroup Modular.Cusp (Fin 3))) Φ := by
  have := Modular.isPretransitive_torusGroup
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Modular.torusGroup Modular.infty (Modular.ofRat 0)
  refine ⟨MulAction.toPerm g, fun h => ?_, isSymmetryOver_deck Modular.puncturedTorus g⟩
  exact Modular.ofRat_ne_infty 0 (hg.symm.trans (congrArg (fun f : Equiv.Perm _ => f _) h))

/-- Property: on a triangulated surface two lifts of one homeomorphism differ by a deck
transformation. -/
theorem exists_smul_of_isSymmetryOver {G ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [MulAction G E] [SimplyConnectedSpace E] (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    {Φ Φ' : Equiv.Perm C} (h : IsSymmetryOver p cusp φ Φ) (h' : IsSymmetryOver p cusp φ Φ') :
    ∃ g : G, ∀ c, Φ' c = g • Φ c := by
  obtain ⟨ψ, hψ, hc⟩ := h
  obtain ⟨ψ', hψ', hc'⟩ := h'
  have hq := T.isQuotientCoveringMap
  have := hq.toContinuousConstSMul
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
    (hq.apply_eq_iff_mem_orbit.1 ((hψ' e₀).trans (hψ e₀).symm))
  have hp : ∀ e, p (g • e) = p e := fun e => hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have heq : (fun e => g • ψ e) = ψ' :=
    hq.isCoveringMap.eq_of_comp_eq ((continuous_const_smul g).comp ψ.continuous) ψ'.continuous
      (funext fun e => by simp [Function.comp, hp, hψ, hψ']) e₀ hg
  refine ⟨g, fun c => ?_⟩
  by_contra hne
  have heqc : cusp (Φ' c) = cusp (g • Φ c) := by
    rw [← hc', ← T.map_smul_cusp, ← hc, map_map, ← heq]
    rfl
  have hd := T.disjoint_cusp _ _ hne
  rw [heqc, disjoint_self] at hd
  exact (T.cusp_neBot _).ne hd

/-- Property: on a triangulated surface every induced permutation normalises the deck group. -/
theorem exists_smul_apply_smul {G ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [MulAction G E] [SimplyConnectedSpace E] (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    {Φ : Equiv.Perm C} (h : IsSymmetryOver p cusp φ Φ) (g : G) :
    ∃ g' : G, ∀ c, Φ (g • c) = g' • Φ c := by
  have h' := isSymmetryOver_trans (isSymmetryOver_deck T g) h
  rw [show (Homeomorph.refl S).trans φ = φ from Homeomorph.ext fun _ => rfl] at h'
  exact exists_smul_of_isSymmetryOver T h h'

/-- Value: on the punctured disc with one marked point the counterclockwise order of the cusps of
the cover is counterclockwise for the standard orientation. -/
theorem inducesOrientation_monogon :
    InducesOrientation PuncturedDiscModel.orientation PuncturedDiscModel.proj
      PuncturedDiscModel.cusp :=
  ⟨Subtype.val, fun c => (PuncturedDiscModel.angle c : Real.Angle), continuous_subtype_val,
    Subtype.val_injective, DiscModel.norm_lt_one, PuncturedDiscModel.tendsto_cusp,
    PuncturedDiscModel.sbtw_angle_iff, fun e => ⟨DiscModel.toDisc, e,
      DiscModel.toDisc_of_mem e.2,
      Filter.eventually_of_mem (DiscModel.disc.2.mem_nhds e.2) fun z hz =>
        DiscModel.continuousAt_toDisc ⟨z, hz⟩,
      PuncturedDiscModel.preservesAt_proj e,
      (isOrientationPreservingAt_id (e : ℂ)).congr
        ((DiscModel.eventually_coe_toDisc e).mono fun _ h => h.symm)⟩⟩

/-- Value: so is the order of all the points of the circle, for the covering of the punctured
disc. -/
theorem inducesOrientation_puncturedDisc :
    InducesOrientation PuncturedDiscModel.orientation PuncturedDiscModel.proj DiscModel.cusp :=
  ⟨Subtype.val, id, continuous_subtype_val, Subtype.val_injective, DiscModel.norm_lt_one,
    fun _ => tendsto_comap, fun _ _ _ => Iff.rfl, fun e => ⟨DiscModel.toDisc, e,
      DiscModel.toDisc_of_mem e.2,
      Filter.eventually_of_mem (DiscModel.disc.2.mem_nhds e.2) fun z hz =>
        DiscModel.continuousAt_toDisc ⟨z, hz⟩,
      PuncturedDiscModel.preservesAt_proj e,
      (isOrientationPreservingAt_id (e : ℂ)).congr
        ((DiscModel.eventually_coe_toDisc e).mono fun _ h => h.symm)⟩⟩

/-- Failure: for the covering of the punctured disc that order is not counterclockwise for the
opposite orientation. -/
theorem not_inducesOrientation_puncturedDisc_neg :
    ¬ InducesOrientation (-PuncturedDiscModel.orientation) PuncturedDiscModel.proj
      DiscModel.cusp := by
  rintro ⟨h, θ, h1, h2, h3, h4, h5, hloc⟩
  refine DiscModel.not_inducesOrientation_neg ⟨h, θ, h1, h2, h3, h4, h5, fun e => ?_⟩
  obtain ⟨σ, a, ha, hev, hor, hop⟩ := hloc e
  exact ⟨σ, a, ha, hev, PuncturedDiscModel.preservesAt_neg_of_proj hev.self_of_nhds hor, hop⟩

/-- Value: on the punctured monogon the identity induces the translations of the cusps and nothing
else. -/
theorem isSymmetryOver_monogon_refl_iff (Φ : Equiv.Perm (PuncturedPolygon.Cusp 1)) :
    IsSymmetryOver PuncturedDiscModel.proj PuncturedDiscModel.cusp
        (Homeomorph.refl PuncturedDiscModel.surface) Φ ↔
      ∃ k : ℤ, Φ = MulAction.toPerm (Multiplicative.ofAdd k) := by
  constructor
  · rintro ⟨ψ, hψ, hc⟩
    obtain ⟨k, hk⟩ := PuncturedDiscModel.exists_deck_of_lift ψ.continuous hψ
    refine ⟨k, Equiv.ext fun c => PuncturedDiscModel.cusp_injective ?_⟩
    rw [← hc, hk, PuncturedDiscModel.map_deck_cusp]
    rfl
  · rintro ⟨k, rfl⟩
    exact ⟨PuncturedDiscModel.deck k, PuncturedDiscModel.proj_deck k,
      PuncturedDiscModel.map_deck_cusp k⟩

/-- Value: on the punctured monogon the conjugation, which is not the identity, induces the
reflections of the cusps and nothing else. -/
theorem isSymmetryOver_monogon_conj_iff (Φ : Equiv.Perm (PuncturedPolygon.Cusp 1)) :
    IsSymmetryOver PuncturedDiscModel.proj PuncturedDiscModel.cusp
        PuncturedDiscModel.conjSurface Φ ↔
      ∃ k : ℤ, Φ = MulAction.toPerm (Multiplicative.ofAdd k) * PuncturedDiscModel.reflect := by
  constructor
  · rintro ⟨ψ, hψ, hc⟩
    obtain ⟨k, hk⟩ := PuncturedDiscModel.exists_deck_of_lift_conj ψ.continuous hψ
    refine ⟨k, Equiv.ext fun c => PuncturedDiscModel.cusp_injective ?_⟩
    rw [← hc, hk, ← map_map, PuncturedDiscModel.map_conjDisc_cusp,
      PuncturedDiscModel.map_deck_cusp]
    rfl
  · rintro ⟨k, rfl⟩
    refine ⟨PuncturedDiscModel.conjDisc.trans (PuncturedDiscModel.deck k), fun e => ?_,
      fun c => ?_⟩
    · exact (PuncturedDiscModel.proj_deck k _).trans (PuncturedDiscModel.proj_conjDisc e)
    · show map (PuncturedDiscModel.deck k ∘ PuncturedDiscModel.conjDisc) _ = _
      rw [← map_map, PuncturedDiscModel.map_conjDisc_cusp, PuncturedDiscModel.map_deck_cusp]
      rfl

/-- Failure: on the punctured monogon the identity does not exchange two lifts of the marked
point, although they lie over the same marked point. -/
theorem not_isSymmetryOver_monogon_swap :
    ¬ IsSymmetryOver PuncturedDiscModel.proj PuncturedDiscModel.cusp
      (Homeomorph.refl PuncturedDiscModel.surface)
      (Equiv.swap (PuncturedPolygon.vertex 1 0) (PuncturedPolygon.vertex 1 1)) := by
  intro h
  obtain ⟨k, hk⟩ := (isSymmetryOver_monogon_refl_iff _).1 h
  have h0 := congrArg (fun f : Equiv.Perm _ => f (PuncturedPolygon.vertex 1 0)) hk
  have h2 := congrArg (fun f : Equiv.Perm _ => f (PuncturedPolygon.vertex 1 2)) hk
  simp only [Equiv.swap_apply_left, MulAction.toPerm_apply, PuncturedPolygon.smul_vertex] at h0 h2
  rw [Equiv.swap_apply_of_ne_of_ne
    (fun e => by simpa using PuncturedPolygon.vertex_injective 1 e)
    (fun e => by simpa using PuncturedPolygon.vertex_injective 1 e)] at h2
  have e0 := PuncturedPolygon.vertex_injective 1 h0
  have e2 := PuncturedPolygon.vertex_injective 1 h2
  simp at e0 e2
  omega

end FareySet.SurfaceSymmetryTests
