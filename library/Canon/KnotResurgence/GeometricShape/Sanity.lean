/-
Tests of the shapes of the complete hyperbolic structure.
-/
import Canon.KnotResurgence.GeometricShape
import Canon.KnotResurgence.GeometricShape.Witnesses.FlatTetrahedron
import Canon.KnotResurgence.GeometricShape.Witnesses.MirrorImage
import Canon.KnotResurgence.CuspLoop.Sanity
import Canon.Skein.Cluster.FockGoncharov.Polygon.Sanity
import Canon.Hyperbolic.StructureHolonomy.Sanity
import Canon.Lemmas.Hyperbolic.IdealCycleVolume
import Canon.Lemmas.StateIntegral.Volume
import Canon.Lemmas.KnotResurgence.SmallTetrahedron
import Canon.Lemmas.KnotResurgence.TwoCopiesShapes
import Canon.Lemmas.FurtherNotions.RegularGluing.Structure
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Gluing

/-!
# Tests: geometric shapes

* The eight tetrahedra that cut two regular ideal octahedra around one cusp have the geometric
  shapes `(1 + i)/2`, with a complete structure of finite volume.
* Shapes with the holonomy of the complete structure are geometric, or their conjugates are, unless
  the volumes of the tetrahedra cancel: no single tetrahedron need have positive volume.
* After a 2–3 move within one octahedron there are nine geometric shapes, one of them real: this
  tetrahedron is flat.
* The geometric shapes of the figure-eight gluing are the regular ones, with the volume of the
  figure-eight knot complement.  Their conjugates solve all equations and are not geometric.
* Real shapes, shapes off the completeness equations and unoriented gluings give none.
* Four regular tetrahedra in two components solve all the equations with positive volume and are
  not geometric, as what is left without the cusp tori is then not connected.
* Geometric shapes are non-degenerate, solve the edge equations and the completeness equation of
  every cusp loop, and their holonomy is faithful on the interior and preserves orientation.
-/

noncomputable section

open scoped MatrixGroups

namespace TuraevViro.GluedTetrahedra.GeometricShapeSanity

open IdealExamples FigureEightCusp

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}

/-- The regular ideal tetrahedron has half the volume of the figure-eight knot complement, and
its mirror image the opposite value. -/
theorem blochWigner_regular :
    2 * Complex.blochWigner ω = Hyperbolic.figureEightVolume 0 ∧
      2 * Complex.blochWigner (starRingEnd ℂ ω) = -Hyperbolic.figureEightVolume 0 := by
  have hω : ω = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    apply Complex.ext <;> simp [ω]
  have hω' : starRingEnd ℂ ω = Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) := by
    rw [hω, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; simp
  have h1 : ‖ω‖ = 1 := by rw [hω, Complex.norm_exp_ofReal_mul_I]
  have h1' : ‖starRingEnd ℂ ω‖ = 1 := by rw [Complex.norm_conj, h1]
  rw [FockGoncharovPolygonSanity.blochWigner_of_norm_eq_one _ h1,
    FockGoncharovPolygonSanity.blochWigner_of_norm_eq_one _ h1', hω', hω,
    Complex.dilog_exp_mul_I_im, Complex.dilog_exp_mul_I_im, Hyperbolic.figureEightVolume_zero,
    show Real.pi / 3 / 2 = Real.pi / 6 by ring, neg_div,
    show Real.pi / 3 / 2 = Real.pi / 6 by ring, Hyperbolic.lobachevsky_neg,
    Hyperbolic.lobachevsky_pi_div_six]
  constructor <;> ring

/-- The Bloch–Wigner function vanishes on the real line. -/
theorem blochWigner_ofReal (x : ℝ) : Complex.blochWigner x = 0 :=
  (le_or_gt x 1).elim (FockGoncharovPolygonSanity.blochWigner_ofReal_of_le_one x)
    (FockGoncharovPolygonSanity.blochWigner_ofReal_of_one_lt x)

/-- Inside the unit circle and above the real line the Bloch–Wigner function is positive. -/
theorem blochWigner_pos_of_norm_lt_one {z : ℂ} (him : 0 < z.im) (hz : ‖z‖ < 1) :
    0 < Complex.blochWigner z := by
  have h0 : z ≠ 0 := fun h => by simp [h] at him
  have harg : (1 - z).arg < 0 := Complex.arg_neg_iff.2 (by simp [him])
  have hlog : Real.log ‖z‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) hz
  refine add_pos_of_nonneg_of_pos ?_ (mul_pos_of_neg_of_neg harg hlog)
  rw [Complex.dilog, Complex.neg_im]
  by_cases hi : IntervalIntegrable (fun t : ℝ => Complex.log (1 - t * z) / t)
      MeasureTheory.volume 0 1
  · have h := Complex.imCLM.intervalIntegral_comp_comm hi
    simp only [Complex.imCLM_apply] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_
    rw [neg_nonneg, Complex.div_ofReal_im, Complex.log_im]
    refine div_nonpos_of_nonpos_of_nonneg ?_ ht.1
    rcases ht.1.eq_or_lt with h | h
    · simp [← h]
    · exact (Complex.arg_neg_iff.2 (by simp; positivity)).le
  · simp [intervalIntegral.integral_undef hi]

/-- **The source's kind of example, built**: two regular ideal octahedra around one cusp, cut
into eight tetrahedra, have the geometric shapes `(1 + i)/2`. -/
theorem isGeometricShape_octahedral :
    FundamentalShadowLink.OneComponent.triangulation.IsGeometricShape
        (fun _ => (1 + Complex.I) / 2) ∧
      Subsingleton FundamentalShadowLink.OneComponent.triangulation.Cusp ∧
      Nonempty FundamentalShadowLink.OneComponent.triangulation.Tet := by
  obtain ⟨F, S, G, hvol, hD, -⟩ := FundamentalShadowLink.OneComponent.exists_development
  have hor := FundamentalShadowLink.OneComponent.isOrientedIdeal
  obtain ⟨x₀, ρ, hρ, hdev⟩ := hD.exists_hasDevelopingHolonomy hor.2
  refine ⟨⟨hD.isCompleteShape hor, ?_, S, x₀, ρ, hvol, hρ, hdev⟩, inferInstance, inferInstance⟩
  refine Finset.sum_pos (fun t _ => blochWigner_pos_of_norm_lt_one (by simp) ?_)
    Finset.univ_nonempty
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm]
  norm_num [Complex.normSq_apply]

open FiniteTypeFoundations in
/-- Off the real line, the Bloch–Wigner function is the volume of the tetrahedron of this shape. -/
theorem blochWigner_eq_wignerShape {w : PreBloch.Shape} (h : w.1.im ≠ 0) :
    Complex.blochWigner w.1 = wignerShape w := by
  rw [wignerShape_eq_dilog w (Complex.mem_slitPlane_iff.2 (.inr (by simpa using h))),
    Complex.log_re, Complex.log_im, Complex.blochWigner, mul_comm]

/-- The Bloch–Wigner function changes its sign under complex conjugation. -/
theorem blochWigner_conj (w : ℂ) :
    Complex.blochWigner (starRingEnd ℂ w) = -Complex.blochWigner w := by
  by_cases hw : w.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, Complex.ext rfl hw.symm⟩
    rw [Complex.conj_ofReal, blochWigner_ofReal, neg_zero]
  have h : ∀ u : ℂ, u.im ≠ 0 → u ≠ 0 ∧ u ≠ 1 := fun u hu =>
    ⟨fun e => hu (by simp [e]), fun e => hu (by simp [e])⟩
  have hc : (starRingEnd ℂ w).im ≠ 0 := by simpa using hw
  have e := blochWigner_eq_wignerShape (w := ⟨w, h w hw⟩) hw
  rw [e, ← FiniteTypeFoundations.wignerShape_of_eq_conj (w := ⟨_, h _ hc⟩)
    (Complex.mem_slitPlane_iff.2 (.inr (by simpa using hw))) rfl]
  exact blochWigner_eq_wignerShape (w := ⟨_, h _ hc⟩) hc

/-- The Bloch–Wigner function is negative below the real line. -/
theorem blochWigner_neg {w : ℂ} (h : w.im < 0) : Complex.blochWigner w < 0 := by
  have h0 : w ≠ 0 ∧ w ≠ 1 := ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  have h1 := Hyperbolic.sign_blochWignerHom_symbol ⟨w, h0⟩
  rwa [FiniteTypeFoundations.blochWignerHom_symbol,
    ← blochWigner_eq_wignerShape (w := ⟨w, h0⟩) h.ne, sign_neg h, sign_eq_neg_one_iff] at h1

/-- **The orientation is the only choice**: shapes that solve the equations and develop with the
holonomy of a complete structure of finite volume are geometric, or their conjugates are, unless
the volumes of the tetrahedra cancel. -/
theorem isGeometricShape_or_conj {S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ}
    {x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hz : T.IsCompleteShape z) (hvol : S.volume < ⊤)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    (hdev : T.HasDevelopingHolonomy z ρ) (h : ∑ t, Complex.blochWigner (z t) ≠ 0) :
    T.IsGeometricShape z ∨ T.IsGeometricShape fun t => starRingEnd ℂ (z t) := by
  rcases h.lt_or_gt with h | h
  · obtain ⟨S', ρ', hS', hρ', hdev'⟩ := exists_holonomy_mirrorImage hρ hdev
    refine .inr ⟨CuspLoopSanity.isCompleteShape_conj (T := T) z hz, ?_, S', x₀, ρ', hS' ▸ hvol, hρ',
      hdev'⟩
    simpa only [blochWigner_conj, Finset.sum_neg_distrib, neg_pos] using h
  · exact .inl ⟨hz, h, S, x₀, ρ, hvol, hρ, hdev⟩

/-- **A flat tetrahedron is allowed**: after a 2–3 move within an octahedron nine tetrahedra have
geometric shapes, just one of which is real. -/
theorem exists_isGeometricShape_flat :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M) (z : T.Tet → ℂ),
      T.IsGeometricShape z ∧ ∃! t, (z t).im = 0 := by
  obtain ⟨z, S, x₀, ρ, hz, hvol, hρ, hdev, him⟩ := FlatTetrahedron.exists_holonomy_im_eq_zero
  have hD : ∀ t, t ≠ .inr 1 → Complex.blochWigner (z t) < 0 := fun t ht =>
    blochWigner_neg ((him t).1.lt_of_ne (mt (him t).2.1 ht))
  have h : ∑ t, Complex.blochWigner (z t) < 0 := by
    refine Finset.sum_neg' (fun t _ => ?_) ⟨.inr 0, Finset.mem_univ _,
      hD _ (Sum.inr_injective.ne (by decide))⟩
    rcases eq_or_ne t (.inr 1) with ht | ht
    · rw [← Complex.re_add_im (z t), (him t).2.2 ht]
      simp [blochWigner_ofReal]
    · exact (hD t ht).le
  rcases isGeometricShape_or_conj hz hvol hρ hdev h.ne with h | h
  · exact ⟨_, _, _, z, h, .inr 1, (him _).2.2 rfl, fun t => (him t).2.1⟩
  · exact ⟨_, _, _, _, h, .inr 1, by simp [(him _).2.2 rfl], fun t ht =>
      (him t).2.1 (by simpa using ht)⟩

/-- The conjugates of the regular shapes solve the gluing and completeness equations of the
figure-eight knot and are not geometric: their volume is negative. -/
theorem not_isGeometricShape_conj_regular :
    figureEight.IsCompleteShape (fun _ => starRingEnd ℂ ω) ∧
      ¬figureEight.IsGeometricShape fun _ => starRingEnd ℂ ω := by
  refine ⟨CuspLoopSanity.isCompleteShape_conj (T := figureEight) (fun _ => ω)
    CuspLoopSanity.isCompleteShape_figureEight,
    fun h => ?_⟩
  have h2 := h.2.1
  rw [Fintype.sum_bool, ← two_mul, blochWigner_regular.2] at h2
  linarith [Hyperbolic.figureEightVolume_zero_bounds.1]

/-- **Uniqueness on the figure-eight gluing**: its only possible geometric shapes are the regular
ones, and their volume is that of the figure-eight knot complement. -/
theorem eq_regular_of_isGeometricShape_figureEight {z : Bool → ℂ}
    (h : figureEight.IsGeometricShape z) :
    z = (fun _ => ω) ∧
      ∑ t, Complex.blochWigner (z t) = Hyperbolic.figureEightVolume 0 := by
  rcases (CuspLoopSanity.isCompleteShape_iff_figureEight z).1 h.1 with rfl | rfl
  · exact ⟨rfl, by rw [Fintype.sum_bool, ← two_mul, blochWigner_regular.1]⟩
  · exact absurd h not_isGeometricShape_conj_regular.2

open FurtherNotions in
/-- **The figure-eight knot complement**: the geometric shapes of its gluing of two tetrahedra are
those of the regular ideal tetrahedron, and no others. -/
theorem isGeometricShape_figureEight_iff (z : Bool → ℂ) :
    figureEight.IsGeometricShape z ↔ z = fun _ => ω := by
  refine ⟨fun h => (eq_regular_of_isGeometricShape_figureEight h).1, ?_⟩
  rintro rfl
  have hr : RegularGluing.IsRegular figureEight := by
    refine ⟨⟨fun _ _ => trivial, by decide⟩, ?_, ?_, ?_⟩ <;>
    · unfold RegularGluing.cross neighbourSide gluingPerm
      decide +kernel
  have hc : ∀ t, t = false ∨ t = (figureEight.neighbourSide false 0).1 := by decide
  obtain ⟨S, G, hvol, hD⟩ := hr.exists_isDevelopment false fun t => by
    obtain rfl | rfl := hc t
    · exact ⟨_, .refl⟩
    · exact ⟨_, .step .refl 0⟩
  obtain ⟨x₀, ρ, hρ, hdev⟩ := hD.exists_hasDevelopingHolonomy hr.oriented.2
  refine ⟨hD.isCompleteShape hr.oriented, ?_, S, x₀, ρ, hvol, hρ, hdev⟩
  rw [Fintype.sum_bool, ← two_mul, blochWigner_regular.1]
  linarith [Hyperbolic.figureEightVolume_zero_bounds.1]

/-- Real shapes are never geometric: flat tetrahedra have no volume. -/
theorem not_isGeometricShape_of_real (x : T.Tet → ℝ) :
    ¬T.IsGeometricShape fun t => (x t : ℂ) := fun h => by
  have h2 := h.2.1
  simp [blochWigner_ofReal] at h2

/-- Shapes `-1` of the figure-eight gluing, off the completeness equation, are not geometric. -/
theorem not_isGeometricShape_neg_one : ¬figureEight.IsGeometricShape fun _ => -1 :=
  fun h => CuspLoopSanity.not_isCompleteShape_neg_one h.1

/-- A gluing that does not respect the orientations has no geometric shapes. -/
theorem not_isGeometricShape_doubled (w : Bool → ℂ) : ¬doubled.IsGeometricShape w :=
  fun h => CuspLoopSanity.not_isOrientedIdeal_doubled h.1.1

/-- Geometric shapes are non-degenerate and solve the edge and completeness equations. -/
theorem equations_of_isGeometricShape (h : T.IsGeometricShape z) :
    T.IsOrientedIdeal ∧ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
      (∀ e, ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ T.edgeCount e t j = 1) ∧
      ∀ L : T.CuspLoop, L.holonomy z = 1 :=
  h.1

/-- **Discrete and faithful**: geometric shapes develop with a holonomy that is injective on the
interior, with values in the orientation-preserving group of a structure of finite volume. -/
theorem exists_faithful_of_isGeometricShape (h : T.IsGeometricShape z) :
    ∃ (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
      (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.Γ ≤ Hyperbolic.orientationPreserving ∧ Hyperbolic.volume ↥(⋃ h, T.cuspTorus h)ᶜ < ⊤ ∧
      T.HasDevelopingHolonomy z ρ ∧
      Function.Injective
        (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) :=
  let ⟨_, _, S, x₀, ρ, hvol, hρ, hdev⟩ := h
  ⟨S, x₀, ρ, Hyperbolic.StructureHolonomySanity.le_orientationPreserving_of_isHolonomy hρ,
    lt_of_le_of_lt (iInf_le _ S) hvol, hdev,
    Hyperbolic.StructureHolonomySanity.injective_of_isHolonomy hρ⟩

/-- The manifold of geometric shapes is connected, as a quotient of hyperbolic space is. -/
theorem preconnectedSpace_of_isGeometricShape (h : T.IsGeometricShape z) :
    PreconnectedSpace ↥(⋃ h, T.cuspTorus h)ᶜ :=
  let ⟨_, _, S, _⟩ := h
  S.homeomorph.symm.surjective.denseRange.preconnectedSpace S.homeomorph.symm.continuous

/-- **All equations and positive volume do not suffice**: four regular tetrahedra that triangulate
two disjoint copies of the figure-eight knot complement are not geometric shapes, there being no
complete structure with their holonomy. -/
theorem not_isGeometricShape_twoCopies :
    TwoCopies.gluing.IsCompleteShape (fun _ => ω) ∧
      0 < ∑ _t : TwoCopies.gluing.Tet, Complex.blochWigner ω ∧
      ¬TwoCopies.gluing.IsGeometricShape fun _ => ω :=
  ⟨TwoCopies.isCompleteShape_regular,
    Finset.sum_pos (fun _ _ => TwoCopies.blochWigner_regular_pos) Finset.univ_nonempty,
    fun h => TwoCopies.not_preconnectedSpace_interior (preconnectedSpace_of_isGeometricShape h)⟩

/-- A space whose interior has no complete structure of finite volume has no geometric shapes. -/
theorem not_isGeometricShape_of_volume_eq_top
    (h : Hyperbolic.volume ↥(⋃ h, T.cuspTorus h)ᶜ = ⊤) : ¬T.IsGeometricShape z :=
  fun ⟨_, _, S, _, _, hvol, _⟩ => (lt_of_le_of_lt (iInf_le _ S) hvol).ne h

end TuraevViro.GluedTetrahedra.GeometricShapeSanity

end
