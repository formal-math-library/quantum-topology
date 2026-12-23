import Canon.Lemmas.Checks.CellulationBalls
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Knot.SumPrinciple.HalfSphere
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.MiddleCharts
import Canon.Lemmas.Surface.FirstCohomologyRank

/-!
# Cellulations are the plaquette curves that glue a three-manifold

A cone over a closed surface is a manifold at its vertex only if the surface is a sphere: every map
of the surface to the circle extends along the rays to a punctured ball round the vertex, where it
has a logarithm.  So plaquette curves with connected links are a cellulation exactly when the space
glued from their flags is a manifold.

## Main results

* `Checks.CellulationManifold.isNull_of_chart`: maps from the link to the circle have logarithms.
* `Checks.CellulationManifold.isCellulation_iff_forall_exists_chart`: the criterion.
-/

namespace Checks.CellulationManifold

open Function LatticeConjectures LatticeConjectures.PlaquetteCurves LatticeConjectures.SimplexGluing
  Metric Set Surface Topology

noncomputable section

variable {Φ : Type*} {c : Fin 4 → Φ → Φ} {K : Quotient (changeSetoid c {i | i ≠ 3})}
  (φ : C(Link c K, Circle))

open Classical in
/-- The value of a map from the link to the circle at the base of a point, times a factor that is
zero at the vertex and on the link, and the last coordinate; zero off the class. -/
def rayValue (a : Σ _ : Φ, stdSimplex ℝ (Fin 4)) : ℂ × ℝ :=
  if ha : Quotient.mk _ a.1 = K then
    (if ht : a.2.1 3 < 1 then
      ((a.2.1 3 * (1 - a.2.1 3) : ℝ) : ℂ) * φ (mk _ ⟨a.1, ha⟩ (coneBase a.2 ht))
    else 0, a.2.1 3)
  else (0, 0)

/-- The values agree on points that are glued. -/
theorem rayValue_glued (a b : Σ _ : Φ, stdSimplex ℝ (Fin 4))
    (h : ∃ i, b.1 = c i a.1 ∧ a.2 = b.2 ∧ (a.2 : Fin 4 → ℝ) i = 0) :
    rayValue φ a = rayValue φ b := by
  classical
  obtain ⟨f, t⟩ := a
  obtain ⟨g, t'⟩ := b
  obtain ⟨i, rfl, rfl, hi⟩ := h
  induction i using Fin.lastCases with
  | last =>
    change t.1 3 = 0 at hi
    simp only [rayValue, hi, zero_mul, Complex.ofReal_zero, ite_self, dite_eq_ite]
  | cast j =>
    have hmk : Quotient.mk (changeSetoid c {i | i ≠ 3}) (c j.castSucc f) = Quotient.mk _ f :=
      (Quotient.sound (changeSetoid_change c (castSucc_ne_three j) f)).symm
    simp only [rayValue]
    by_cases hf : Quotient.mk _ f = K
    · rw [dif_pos hf, dif_pos (hmk.trans hf)]
      split_ifs with ht
      · refine congrArg (fun y => (((t.1 3 * (1 - t.1 3) : ℝ) : ℂ) * φ y, t.1 3))
          (Quot.sound ⟨j, Subtype.ext rfl, rfl, ?_⟩)
        change t.1 j.castSucc / _ = 0
        rw [show t.1 j.castSucc = 0 from hi, zero_div]
      · rfl
    · rw [dif_neg hf, dif_neg fun h => hf (hmk.symm.trans h)]

/-- The values are continuous on each tetrahedron. -/
theorem continuous_rayValue (f : Φ) : Continuous fun t => rayValue φ ⟨f, t⟩ := by
  classical
  by_cases hf : Quotient.mk _ f = K
  swap
  · simp only [rayValue, dif_neg hf]
    exact continuous_const
  have h3 : Continuous fun t : stdSimplex ℝ (Fin 4) => t.1 3 := continuous_simplexCoord 3
  simp only [rayValue, dif_pos hf]
  refine Continuous.prodMk ?_ h3
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t.1 3 < 1
  · let U : Set (stdSimplex ℝ (Fin 4)) := {t | t.1 3 < 1}
    have hU : IsOpen U := isOpen_lt h3 continuous_const
    have hbase : Continuous fun t : U => coneBase t.1 t.2 := by
      refine Continuous.subtype_mk (continuous_pi fun i => Continuous.div ?_ ?_ ?_) _
      · exact (continuous_simplexCoord i.castSucc).comp continuous_subtype_val
      · exact continuous_const.sub (h3.comp continuous_subtype_val)
      · exact fun t => (sub_pos.2 t.2).ne'
    have hon : ContinuousOn (fun t : stdSimplex ℝ (Fin 4) => if ht : t.1 3 < 1 then
        ((t.1 3 * (1 - t.1 3) : ℝ) : ℂ) * φ (mk _ ⟨f, hf⟩ (coneBase t ht)) else 0) U := by
      refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr (f := fun t : U =>
        ((t.1.1 3 * (1 - t.1.1 3) : ℝ) : ℂ) * φ (mk _ ⟨f, hf⟩ (coneBase t.1 t.2)))
        ((Complex.continuous_ofReal.comp ((h3.comp continuous_subtype_val).mul
          (continuous_const.sub (h3.comp continuous_subtype_val)))).mul
          (continuous_subtype_val.comp
            (φ.continuous.comp ((continuous_mk _ _).comp hbase)))) fun t => ?_)
      rw [domRestrict_apply, dif_pos (show t.1.1 3 < 1 from t.2)]
    exact hon.continuousAt (hU.mem_nhds ht)
  · rw [ContinuousAt, dif_neg ht]
    have h1 : t.1 3 = 1 := le_antisymm (stdSimplex.le_one t 3) (not_lt.1 ht)
    refine squeeze_zero_norm (a := fun t : stdSimplex ℝ (Fin 4) => t.1 3 * (1 - t.1 3))
      (fun t => ?_) ?_
    · split_ifs with ht
      · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (t.2.1 3) (sub_nonneg.2 ht.le))]
      · rw [norm_zero]
        exact mul_nonneg (t.2.1 3) (sub_nonneg.2 (stdSimplex.le_one t 3))
    · have h := (h3.mul ((continuous_const (y := (1 : ℝ))).sub h3)).tendsto t
      simpa [h1, Pi.mul_def, Pi.sub_def] using h

/-- **The link of a point with a chart.** If the vertex of a class of tetrahedra has an open
neighbourhood homeomorphic to `ℝ³`, every map from its link to the circle has a logarithm. -/
theorem isNull_of_chart [Finite Φ] {b : EuclideanSpace ℝ (Fin 3) → Space c}
    (hb : IsOpenEmbedding b) {f₀ : Φ} (hf₀ : Quotient.mk _ f₀ = K)
    {t₀ : stdSimplex ℝ (Fin 4)} (ht₀ : t₀.1 3 = 1) (hv : mk c f₀ t₀ ∈ range b) :
    Bruschlinsky.IsNull φ := by
  classical
  let H : Space c → ℂ × ℝ := Quot.lift (rayValue φ) (rayValue_glued φ)
  have hH : Continuous H :=
    continuous_quot_lift _ (continuous_sigma fun f => continuous_rayValue φ f)
  obtain ⟨x₀, hx₀⟩ := hv
  have hclass : ∀ f t, 0 < (H (mk c f t)).2 → Quotient.mk _ f = K := fun f t h => by
    by_contra hf
    change 0 < (rayValue φ ⟨f, t⟩).2 at h
    rw [rayValue, dif_neg hf] at h
    exact lt_irrefl _ h
  have hval : ∀ f t, Quotient.mk _ f = K → (H (mk c f t)).2 = t.1 3 := fun f t hf => by
    change (rayValue φ ⟨f, t⟩).2 = _
    rw [rayValue, dif_pos hf]
  have hvertex : ∀ y, (H y).2 = 1 → y = b x₀ := fun y hy => by
    obtain ⟨f, t, rfl⟩ := exists_mk_eq c y
    have hf := hclass f t (hy ▸ one_pos)
    have ht : t.1 3 = 1 := (hval f t hf).symm.trans hy
    rw [hx₀]
    refine (mk_eq_iff c f f₀ t t₀).2 ⟨Subtype.ext (funext fun i => ?_), changeSetoid_mono c
      (fun i hi => eq_zero_of_last_eq_one ht hi) (Quotient.exact (hf.trans hf₀.symm))⟩
    by_cases hi : i = 3
    · subst hi
      exact ht.trans ht₀.symm
    · rw [eq_zero_of_last_eq_one ht hi, eq_zero_of_last_eq_one ht₀ hi]
  have hone : (H (b x₀)).2 = 1 := by rw [hx₀, hval _ _ hf₀, ht₀]
  have hne : ∀ y, 0 < (H y).2 → y ≠ b x₀ → (H y).1 ≠ 0 := fun y hy hyx => by
    have h1 : (H y).2 ≠ 1 := fun h => hyx (hvertex y h)
    obtain ⟨f, t, rfl⟩ := exists_mk_eq c y
    have hf := hclass f t hy
    rw [hval f t hf] at hy h1
    have ht : t.1 3 < 1 := lt_of_le_of_ne (stdSimplex.le_one t 3) h1
    change (rayValue φ ⟨f, t⟩).1 ≠ 0
    rw [rayValue, dif_pos hf]
    simp only [dif_pos ht]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hy (sub_pos.2 ht)).ne')
      (Circle.coe_ne_zero _)
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ x, ‖x‖ ≤ ρ → 0 < (H (b (x₀ + x))).2 := by
    have hcont : Continuous fun x => (H (b (x₀ + x))).2 :=
      continuous_snd.comp (hH.comp (hb.continuous.comp (continuous_const.add continuous_id)))
    have hmem : {x | 0 < (H (b (x₀ + x))).2} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) :=
      (isOpen_lt continuous_const hcont).mem_nhds (by simp [hone])
    obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hmem
    exact ⟨ρ, hρ, fun x hx => h (mem_closedBall_zero_iff.2 hx)⟩
  obtain ⟨s, hs0, hs1, hstar⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ y, s ≤ (H y).2 →
      ∃ x, ‖x‖ < ρ ∧ b (x₀ + x) = y := by
    let V : Set (Space c) := b '' ball x₀ ρ
    have hV : IsOpen V := hb.isOpenMap _ isOpen_ball
    have hVx : ∀ y ∈ V, ∃ x, ‖x‖ < ρ ∧ b (x₀ + x) = y := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x - x₀, by rwa [← mem_ball_iff_norm], by rw [add_sub_cancel]⟩
    rcases (Vᶜ).eq_empty_or_nonempty with h | h
    · exact ⟨1 / 2, by norm_num, by norm_num, fun y _ => hVx y (by
        by_contra hy
        exact (h ▸ (show y ∈ Vᶜ from hy) : y ∈ (∅ : Set (Space c))))⟩
    · obtain ⟨m, hm, hmax⟩ := hV.isClosed_compl.isCompact.exists_isMaxOn h
        (continuous_snd.comp hH).continuousOn
      have hm1 : (H m).2 < 1 := by
        obtain ⟨f, t, rfl⟩ := exists_mk_eq c m
        refine lt_of_le_of_ne ?_ fun h1 => hm ?_
        · rcases le_or_gt (H (mk c f t)).2 0 with h0 | h0
          · exact h0.trans zero_le_one
          · rw [hval f t (hclass f t h0)]
            exact stdSimplex.le_one t 3
        · rw [hvertex (mk c f t) h1]
          exact ⟨x₀, mem_ball_self hρ, rfl⟩
      refine ⟨(max (H m).2 0 + 1) / 2, by positivity, ?_, fun y hy => hVx y ?_⟩
      · have := max_lt hm1 one_pos
        linarith
      · by_contra hyV
        have h1 : (H y).2 ≤ (H m).2 := hmax hyV
        have h2 := le_max_left (H m).2 0
        have h3 := max_lt hm1 one_pos
        linarith
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  let σ : Link c K → Space c := Quot.lift
    (fun a => mk c a.1.1 (coneSimplex a.2 s hs)) (by
      rintro ⟨f, u⟩ ⟨g, u'⟩ ⟨i, rfl, rfl, hi⟩
      refine Quot.sound ⟨i.castSucc, rfl, rfl, ?_⟩
      change (coneSimplex u s hs).1 i.castSucc = 0
      rw [coneSimplex_castSucc, show u.1 i = 0 from hi, mul_zero])
  have hσ : Continuous σ := by
    refine continuous_quot_lift _ (continuous_sigma fun f => (continuous_mk c f.1).comp ?_)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_const
    · simp only [Fin.snoc_castSucc]
      exact continuous_const.mul (continuous_simplexCoord j)
  have hσH : ∀ z, H (σ z) = (((s * (1 - s) : ℝ) : ℂ) * φ z, s) := fun z => by
    obtain ⟨f, u, rfl⟩ := exists_mk_eq _ z
    change rayValue φ ⟨f.1, coneSimplex u s hs⟩ = _
    have h3 := coneSimplex_last u s hs
    have hlt : (coneSimplex u s hs).1 3 < 1 := by rwa [h3]
    rw [rayValue, dif_pos f.2]
    simp only [dif_pos hlt]
    rw [coneBase_coneSimplex, h3]
  choose w hwρ hw using fun z => hstar (σ z) (by rw [hσH])
  have hwc : Continuous w := by
    have h : Continuous fun z => x₀ + w z := by
      rw [hb.isEmbedding.continuous_iff]
      exact hσ.congr fun z => (hw z).symm
    exact (h.sub (continuous_const (y := x₀))).congr fun z => add_sub_cancel_left x₀ (w z)
  have hw0 : ∀ z, w z ≠ 0 := fun z h => by
    have h1 : (H (σ z)).2 = 1 := by rw [← hw z, h, add_zero, hone]
    rw [hσH] at h1
    exact hs1.ne h1
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => (H (b (x₀ + x))).1
  have hg : Continuous g :=
    continuous_fst.comp (hH.comp (hb.continuous.comp (continuous_const.add continuous_id)))
  have hg0 : ∀ x, x ≠ 0 → ‖x‖ ≤ ρ → g x ≠ 0 := fun x hx hxρ =>
    hne _ (hball x hxρ) fun h => hx (by simpa using hb.injective h)
  have hdir : ContinuousOn (fun x => Jordan.dir (g x)) {x | x ≠ 0 ∧ ‖x‖ ≤ ρ} :=
    Jordan.continuousOn_dir.comp hg.continuousOn fun x hx => hg0 x hx.1 hx.2
  let u : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle) :=
    ⟨fun v => Jordan.dir (g (ρ • (v : EuclideanSpace ℝ (Fin 3)))),
      hdir.comp_continuous (continuous_subtype_val.const_smul ρ)
        fun v => ⟨smul_ne_zero hρ.ne' (ne_zero_of_mem_unit_sphere v), by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.le]⟩⟩
  have hu : Bruschlinsky.IsNull u := by
    have := Knot.subsingleton_H1_unitSphere
    exact Bruschlinsky.cls_eq_zero_iff.1 (Subsingleton.elim _ _)
  have hπ : ∀ z, ‖w z‖⁻¹ • w z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 z))]
  have hπc : Continuous fun z => ‖w z‖⁻¹ • w z :=
    (hwc.norm.inv₀ fun z => norm_ne_zero_iff.2 (hw0 z)).smul hwc
  let π : C(Link c K, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun z => ⟨‖w z‖⁻¹ • w z, hπ z⟩, hπc.subtype_mk hπ⟩
  let r : unitInterval × Link c K → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (ρ * ‖w p.2‖⁻¹) + p.1
  have hr : ∀ p, 0 < r p ∧ r p * ‖w p.2‖ ≤ ρ := fun p => by
    have h0 := norm_pos_iff.2 (hw0 p.2)
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    have h3 : 1 ≤ ρ * ‖w p.2‖⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div h0]
      exact (hwρ p.2).le
    constructor
    · have := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h2)
      simp only [r]
      linarith
    · have h4 : r p * ‖w p.2‖ = (1 - (p.1 : ℝ)) * ρ + p.1 * ‖w p.2‖ := by
        simp only [r]
        field_simp
      have := mul_le_mul_of_nonneg_left (hwρ p.2).le h1
      rw [h4]
      linarith
  have hrc : Continuous r :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (continuous_const.mul
      ((hwc.comp continuous_snd).norm.inv₀ fun p => norm_ne_zero_iff.2 (hw0 p.2)))).add
      (continuous_subtype_val.comp continuous_fst)
  let k : C(unitInterval × Link c K, Circle) :=
    ⟨fun p => Jordan.dir (g (r p • w p.2)),
      hdir.comp_continuous (hrc.smul (hwc.comp continuous_snd)) fun p =>
      ⟨smul_ne_zero (hr p).1.ne' (hw0 p.2), by
        rw [norm_smul, Real.norm_of_nonneg (hr p).1.le]
        exact (hr p).2⟩⟩
  refine Bruschlinsky.IsNull.of_homotopy k (u := u.comp π) (fun z => ?_) (fun z => ?_) (hu.comp π)
  · change Jordan.dir (g (((1 - (0 : ℝ)) * (ρ * ‖w z‖⁻¹) + 0) • w z)) =
      Jordan.dir (g (ρ • ‖w z‖⁻¹ • w z))
    rw [sub_zero, one_mul, add_zero, mul_smul]
  · change Jordan.dir (g (((1 - (1 : ℝ)) * (ρ * ‖w z‖⁻¹) + 1) • w z)) = φ z
    rw [sub_self, zero_mul, zero_add, one_smul]
    change Jordan.dir (H (b (x₀ + w z))).1 = φ z
    rw [hw, hσH]
    exact Jordan.dir_ofReal_mul (mul_pos hs0 (sub_pos.2 hs1)) _

end

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- **The Euler criterion for a manifold.**  Plaquette curves with connected links are a cellulation
exactly when every point of the space glued from their flags has an open neighbourhood homeomorphic
to `ℝ³`. -/
theorem isCellulation_iff_forall_exists_chart (h : ∀ d, L.HasPassage d) :
    L.IsCellulation ↔ ∀ y : L.cellulatedSpace, ∃ b : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace,
      IsOpenEmbedding b ∧ y ∈ range b := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  have := Fintype.ofSurjective Γ.edge Γ.edge_surjective
  refine ⟨fun hL y => L.exists_chart hL y, fun hb =>
    CellulationBalls.isCellulation_of_forall_genus_eq_zero L h fun K g hg => ?_⟩
  obtain ⟨b, hb, hy⟩ := hb (L.toCellulatedSpace K.out ⟨Pi.single 3 1, single_mem_stdSimplex ℝ 3⟩)
  have hnull : ∀ a : Bruschlinsky.H1 (Link L.change K), a = 0 := fun a => by
    obtain ⟨φ, rfl⟩ := Bruschlinsky.cls_surjective a
    have ht : (⟨Pi.single 3 1, single_mem_stdSimplex ℝ 3⟩ : stdSimplex ℝ (Fin 4)).1 3 = 1 :=
      Pi.single_eq_same (M := fun _ => ℝ) 3 1
    exact Bruschlinsky.cls_eq_zero_iff.2 (isNull_of_chart φ hb K.out_eq ht hy)
  have : Subsingleton (Bruschlinsky.H1 (Link L.change K)) :=
    ⟨fun a b => (hnull a).trans (hnull b).symm⟩
  have h1 := hg.finrank_H1.2.2 rfl
  rw [Module.finrank_zero_of_subsingleton] at h1
  omega

end Checks.CellulationManifold
