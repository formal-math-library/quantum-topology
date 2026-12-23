/-
The middle tubes in the cut-open exterior.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingPared
import Canon.Knot.StateSurfaceGuts.Proofs.Model.LiftCut
import Canon.Knot.StateSurfaceGuts.Proofs.Model.NoMonogonGaps
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Strips

/-!
# The middle tubes in the cut-open exterior

The round part of the tube about an undercrossing arc lifts to the cut-open exterior as a strip
from one copy of the seam with the band to the other.  The two copies are on different circles of
the boundary of the surface part, so no path in that boundary joins them.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.exists_tubeLift`
-/

open Set Metric Filter Topology Manifold3 TopManifold
open scoped unitInterval Manifold

noncomputable section

namespace SkeinStructure

/-- Near each point of a manifold there are neighbourhoods with connected interior. -/
theorem exists_nhds_isPreconnected_sdiff_boundary {X : Type*} [TopologicalSpace X]
    (hX : IsTopologicalManifold 3 X) (x : X) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsPreconnected (V \ boundary 3 X) := by
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart x
  obtain ⟨O, hOW, hO, hxO⟩ := _root_.mem_nhds_iff.1 (inter_mem hW (Φ.open_source.mem_nhds hΦ))
  have hT : IsOpen (Φ '' O) := Φ.isOpen_image_of_subset_source hO (hOW.trans inter_subset_right)
  obtain ⟨T, hTo, hTeq⟩ := isOpen_induced_iff.1 hT
  have hxT : (Φ x).1 ∈ T := by
    rw [← mem_preimage, hTeq]; exact mem_image_of_mem _ hxO
  obtain ⟨ε, hε, hball'⟩ := Metric.isOpen_iff.1 hTo (Φ x).1 hxT
  set B : Set (EuclideanHalfSpace 3) := Subtype.val ⁻¹' ball (Φ x).1 ε with hBdef
  have hball : B ⊆ Φ '' O := fun z hz => hTeq.subset (hball' hz)
  have hBo : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  refine ⟨O ∩ Φ ⁻¹' B, Φ.continuousOn.mono (hOW.trans inter_subset_right)
    |>.isOpen_inter_preimage hO hBo, ⟨hxO, mem_ball_self (x := (Φ x).1) hε⟩,
    fun y hy => (hOW hy.1).1, ?_⟩
  have heq : (O ∩ Φ ⁻¹' B) \ boundary 3 X =
      Φ.symm '' (B ∩ {z | 0 < z.1 0}) := by
    ext y
    constructor
    · rintro ⟨⟨hyO, hyb⟩, hy⟩
      have hys := (hOW hyO).2
      refine ⟨Φ y, ⟨hyb, lt_of_le_of_ne (Φ y).2 fun h0 =>
        hy ((mem_boundary_iff_of_mem_source Φ hys).2 h0.symm)⟩, Φ.left_inv hys⟩
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      obtain ⟨y, hyO, rfl⟩ := hball hz
      have hys := (hOW hyO).2
      rw [Φ.left_inv hys]
      exact ⟨⟨hyO, hz⟩, fun hb => (ne_of_gt hz0) ((mem_boundary_iff_of_mem_source Φ hys).1 hb)⟩
  rw [heq]
  refine IsPreconnected.image ?_ _ (Φ.continuousOn_symm.mono ?_)
  · have hi : IsInducing (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :=
      IsInducing.subtypeVal
    rw [← hi.isPreconnected_image]
    have : (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) ''
        (B ∩ {z | 0 < z.1 0}) = ball (Φ x).1 ε ∩ {w | 0 < w 0} := by
      ext w
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hw => ⟨⟨w, hw.2.le⟩, hw, rfl⟩⟩
    refine this ▸ ((convex_ball _ _).inter (convex_halfSpace_gt
      (EuclideanSpace.proj (0 : Fin 3)).toLinearMap.isLinear 0)).isPreconnected
  · rintro z ⟨hz, -⟩
    obtain ⟨y, hyO, rfl⟩ := hball hz
    exact Φ.map_source (hOW hyO).2

/-- An order convex part of an interval is connected. -/
theorem isPreconnected_subtype_preimage {a b : ℝ} {J : Set ℝ} (hJ : J.OrdConnected) :
    IsPreconnected (Subtype.val ⁻¹' J : Set (Icc a b)) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
  exact (ordConnected_Icc.inter hJ).isPreconnected

namespace StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- **The middle tube in the cut-open exterior.** -/
theorem exists_tubeLift (S : X.StateDiscs)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    {Y : Type} [TopologicalSpace Y] {π : Y → E}
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    {r : ℝ} (hr : r ∈ Ioo 0 outer)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (x : D.crossings) :
    ∃ Γ : C(Icc (-(crossingWidth / 2)) (crossingWidth / 2) × I, Y),
      (∀ a, (π (Γ a) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv (X.boxSpace x
        (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile a.1) a.1 r (2 * Real.pi * a.2)))) ∧
      (∀ a, Γ a ∈ TopManifold.boundary 3 Y) ∧
      (∀ a, Γ a ∈ π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ↔
        a.2 = 0 ∨ a.2 = 1) ∧
      ∀ p q, ¬ JoinedIn
        (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ∩
          Guts.parabolic (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))))
        (Γ (p, 0)) (Γ (q, 1)) := by
  set F := S.canSurface (1 / 4) one_pos with hFdef
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  set Z : Set E := Subtype.val ⁻¹' (Knot.stereoInv '' F)
  have hZ : IsClosed Z := isClosed_exterior_allAStateSurface hF
  have hflat := exists_sideChart_allAStateSurface hF hE
  obtain ⟨hcpt, hY, hcont, -, hinj, hsub, -, -⟩ := id hπ
  have := hY.t2Space
  have hcw := isHeight_bandProfile.pos
  have hcw4 := isHeight_bandProfile.le_quarter_self
  have hac : ∀ p : Icc (-(crossingWidth / 2)) (crossingWidth / 2), |(p : ℝ)| < crossingWidth :=
    fun p => (abs_le.2 p.2).trans_lt (by linarith)
  have hab : ∀ p : Icc (-(crossingWidth / 2)) (crossingWidth / 2), |(p : ℝ)| ≤ 1 / 2 := fun p =>
    (hac p).le.trans (by linarith)
  have hin : ∀ a : Icc (-(crossingWidth / 2)) (crossingWidth / 2) × I, Knot.stereoInv (X.boxSpace x
      (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile a.1) a.1 r
        (2 * Real.pi * a.2))) ∈ E := by
    intro a
    have h1 := X.sectionCircle_mem_frontier (x := x) hr hround (hab a.1) (2 * Real.pi * a.2)
    obtain ⟨ν, hν, -, -, -, hEq⟩ := hE
    exact (Tubes.isClosed_exterior hν hEq).frontier_subset h1
  have hτ : ∀ v : I, 2 * Real.pi * (v : ℝ) ∈ Icc 0 (2 * Real.pi) := fun v =>
    ⟨by have := v.2.1; positivity, by nlinarith [v.2.2, Real.pi_pos]⟩
  have hmem : ∀ a : Icc (-(crossingWidth / 2)) (crossingWidth / 2) × I,
      (⟨_, hin a⟩ : E) ∈ Z ↔ a.2 = 0 ∨ a.2 = 1 := by
    intro a
    rw [mem_preimage, Knot.stereoInv_injective.mem_set_image, hFdef,
      X.sectionCircle_mem_canSurface_iff S hr (hac a.1) (hτ a.2)]
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext ((mul_eq_zero.1 h).resolve_left (by positivity)))
      · exact Or.inr (Subtype.ext (mul_left_cancel₀ (by positivity) (h.trans (mul_one _).symm)))
    · rintro (h | h) <;> simp [h]
  let Φ : Icc (-(crossingWidth / 2)) (crossingWidth / 2) × I → E := fun a => ⟨_, hin a⟩
  have hΦ : Continuous Φ := by
    refine Continuous.subtype_mk (Knot.isOpenEmbedding_stereoInv.continuous.comp
      ((X.continuous_boxSpace x).comp ?_)) _
    have := isHeight_bandProfile.continuous
    simp only [SkeinStructure.Guts.BoxLeaf.sectionPoint]
    fun_prop
  set K₀ : Set (Icc (-(crossingWidth / 2)) (crossingWidth / 2) × I) :=
    univ ×ˢ (Subtype.val ⁻¹' Ioo 0 1) with hK₀
  have hd : Dense K₀ := by
    refine dense_univ.prod ?_
    rw [Dense]
    intro v
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
      Subtype.image_preimage_coe, inter_eq_right.2 Ioo_subset_Icc_self, closure_Ioo zero_ne_one]
    exact v.2
  have hoff : ∀ a ∈ K₀, Φ a ∉ Z := fun a ha h => by
    rcases (hmem a).1 h with h0 | h0
    · exact ha.2.1.ne' (congrArg Subtype.val h0)
    · exact ha.2.2.ne (congrArg Subtype.val h0)
  obtain ⟨Γ, hΓ⟩ := exists_lift_cut_of_preconnected hM hZ hflat hπ hΦ hd hoff fun a _ W hW => by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW
    refine ⟨ball a δ, ball_mem_nhds _ hδ, hball, ?_⟩
    rw [← ball_prod_same, hK₀, prod_inter_prod, inter_univ]
    refine IsPreconnected.prod ?_ ?_
    · rw [show ball a.1 δ = Subtype.val ⁻¹' ball (a.1 : ℝ) δ from rfl, Real.ball_eq_Ioo]
      exact isPreconnected_subtype_preimage ordConnected_Ioo
    · rw [show ball a.2 δ = Subtype.val ⁻¹' ball (a.2 : ℝ) δ from rfl, Real.ball_eq_Ioo,
        ← preimage_inter]
      exact isPreconnected_subtype_preimage (ordConnected_Ioo.inter ordConnected_Ioo)
  have hP : ∀ a, Γ a ∈ π ⁻¹' Z ↔ a.2 = 0 ∨ a.2 = 1 := fun a => by
    rw [mem_preimage, hΓ]
    exact hmem a
  have hbd : ∀ a, π (Γ a) ∈ TopManifold.boundary 3 E := fun a => by
    rw [hΓ, mem_boundary_exterior_iff hE]
    exact (X.sectionCircle_mem_frontier hr hround (hab a.1) _).2
  have hB := StateSurface.boundary_eq_of_isCutAlongSurface hM hZ hflat hπ
  have hΓb : ∀ a, Γ a ∈ TopManifold.boundary 3 Y := fun a => hB ▸ Or.inr (hbd a)
  refine ⟨Γ, fun a => congrArg Subtype.val (hΓ a), hΓb, hP, ?_⟩
  let z₀ : Icc (-(crossingWidth / 2)) (crossingWidth / 2) := ⟨0, by linarith, by linarith⟩
  -- the lifts over the middle of the seam are on the two sides of the band
  have hne : Γ (z₀, 0) ≠ Γ (z₀, 1) := by
    intro he
    set y := Γ (z₀, 0)
    have hh := isHeight_bandProfile
    let g : ℝ × ℝ × ℝ → ℝ := fun P => P.1 * P.2.2 - bandProfile P.1 * P.2.1
    have hgc : Continuous g := by
      have := hh.continuous
      fun_prop
    set O : Set (ℝ × ℝ × ℝ) := {P | |P.1| < 1 / 2 ∧ |P.2.1| < 2 ∧
      0 < (sectionCoord bandProfile P).re ∧ ‖sectionCoord bandProfile P‖ < 2} with hOdef
    have hsc : Continuous fun Q => sectionCoord bandProfile Q := by
      have := hh.continuous
      have hmk : ∀ {f g : ℝ × ℝ × ℝ → ℝ}, Continuous f → Continuous g →
          Continuous fun Q => (⟨f Q, g Q⟩ : ℂ) := fun hf hg =>
        Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
      exact (hmk (by fun_prop) (by fun_prop)).div (hmk (by fun_prop) (by fun_prop))
        fun Q => hh.mk_ne_zero Q.1
    have hO : IsOpen O := by
      refine IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_))
      · exact isOpen_lt (by fun_prop) continuous_const
      · exact isOpen_lt (by fun_prop) continuous_const
      · exact isOpen_lt continuous_const (Complex.continuous_re.comp hsc)
      · exact isOpen_lt hsc.norm continuous_const
    let φ : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Knot.stereoInv ∘ X.boxSpace x
    have hφi : InjOn φ O := fun A hA B hB e => X.boxSpace_inj
      ⟨by linarith [hA.1], hA.2.1.le⟩ ⟨by linarith [hB.1], hB.2.1.le⟩ (Knot.stereoInv_injective e)
    have hopen : ∀ {U : Set (ℝ × ℝ × ℝ)}, IsOpen U → U ⊆ O → IsOpen (φ '' U) := fun {U} hU hUO => by
      rw [image_comp]
      exact Knot.isOpenEmbedding_stereoInv.isOpenMap _ (Brouwer.isOpen_image_of_injOn_of_finrank_eq
        (by simp) hU (X.continuous_boxSpace x).continuousOn
        fun A hA B hB e => hφi (hUO hA) (hUO hB) (congrArg Knot.stereoInv e))
    let pt : I → ℝ × ℝ × ℝ := fun v =>
      SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile 0) 0 r (2 * Real.pi * v)
    have hφpt : ∀ v, φ (pt v) = (π (Γ (z₀, v)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      fun v => (congrArg Subtype.val (hΓ (z₀, v))).symm
    have hη : 0 < bandProfile 0 :=
      hh.pos.trans_le (hh.le_self 0 (by simpa using hh.pos.le))
    have hgpt : ∀ v, g (pt v) = r * bandProfile 0 ^ 2 * Real.sin (2 * Real.pi * v) := fun v => by
      simp [g, pt, SkeinStructure.Guts.BoxLeaf.sectionPoint]
      ring
    have hptO : pt 0 ∈ O := by
      have hc : sectionCoord bandProfile (pt 0) = r := by
        refine mul_right_cancel₀ (hh.mk_ne_zero (pt 0).1) ((sectionCoord_mul hh (pt 0)).trans ?_)
        simp [pt, SkeinStructure.Guts.BoxLeaf.sectionPoint, Complex.ext_iff]
      have : r < 1 / 4 := hr.2
      refine ⟨by simp [pt, SkeinStructure.Guts.BoxLeaf.sectionPoint],
        by simp [pt, SkeinStructure.Guts.BoxLeaf.sectionPoint], ?_, ?_⟩ <;>
        simp [hc, hr.1, abs_of_pos hr.1]
      linarith
    set f : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun w => π w
    have hfc : Continuous f := continuous_subtype_val.comp hcont
    obtain ⟨V, hV, hyV, hVsub, hVc⟩ := exists_nhds_isPreconnected_sdiff_boundary hY y
      ((hopen hO subset_rfl).preimage hfc |>.mem_nhds ⟨pt 0, hptO, hφpt 0⟩)
    have hVd : V \ π ⁻¹' Z ⊆ closure (V \ TopManifold.boundary 3 Y) := by
      intro w hw
      have := (TopManifold.dense_compl_boundary_of_forall_exists_chart
        hY.exists_halfSpace_chart).open_subset_closure_inter hV
      exact (this hw.1 : _)
    have hW : IsPreconnected (V \ π ⁻¹' Z) := hVc.subset_closure
      (fun w hw => ⟨hw.1, fun h => hw.2 (hsub h)⟩) hVd
    set Ap := f ⁻¹' (φ '' (O ∩ {P | 0 < g P}))
    set An := f ⁻¹' (φ '' (O ∩ {P | g P < 0}))
    have hAp : IsOpen Ap :=
      (hopen (hO.inter (isOpen_lt continuous_const hgc)) inter_subset_left).preimage hfc
    have hAn : IsOpen An :=
      (hopen (hO.inter (isOpen_lt hgc continuous_const)) inter_subset_left).preimage hfc
    have hdis : Disjoint Ap An := by
      refine disjoint_left.2 ?_
      rintro w ⟨A, ⟨hA, hA'⟩, eA⟩ ⟨B, ⟨hB, hB'⟩, eB⟩
      obtain rfl := hφi hA hB (eA.trans eB.symm)
      exact lt_asymm (show 0 < g A from hA') (show g A < 0 from hB')
    have hcov : V \ π ⁻¹' Z ⊆ Ap ∪ An := by
      rintro w ⟨hwV, hwZ⟩
      obtain ⟨P, hP', eP⟩ := hVsub hwV
      rcases lt_trichotomy (g P) 0 with h | h | h
      · exact Or.inr ⟨P, ⟨hP', h⟩, eP⟩
      · refine absurd ?_ hwZ
        obtain ⟨h1, -, h3, h4⟩ := hP'
        obtain ⟨p, q, z⟩ := P
        have hp0 : bandProfile p ≠ 0 := (mul_pos (by norm_num)
          (profile_pos (h1.trans (by norm_num)))).ne'
        have him : (sectionCoord bandProfile (p, q, z)).im = 0 := by
          have := sectionCoord_im hh (p, q, z)
          rw [show (p, q, z).1 * (p, q, z).2.2 - bandProfile (p, q, z).1 * (p, q, z).2.1 = 0
            from h] at this
          exact (mul_eq_zero.1 this).resolve_right (by simp only; positivity)
        obtain ⟨e1, e2⟩ := Complex.ext_iff.1 (sectionCoord_mul hh (p, q, z))
        simp only [Complex.mul_re, Complex.mul_im, him, zero_mul, sub_zero, add_zero] at e1 e2
        set a := (sectionCoord bandProfile (p, q, z)).re
        have ha : a < 2 := (Complex.re_le_norm _).trans_lt h4
        refine ⟨X.boxSpace x (p, q, z), (S.mem_canSurface_iff one_pos).2 (Or.inr (Or.inr ⟨x, ?_⟩)),
          eP⟩
        have e : ((p, q, z) : ℝ × ℝ × ℝ) = (p, (a - 1) * p, (a - 1) * bandProfile p) := by
          refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> linarith
        show X.boxSpace x (p, q, z) ∈ _
        rw [e]
        exact X.boxSpace_mem_band x ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
          ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨P, ⟨hP', h⟩, eP⟩
    have hc2 : Continuous fun v : I => Γ (z₀, v) := by fun_prop
    have hpt : Continuous pt := by
      simp only [pt, SkeinStructure.Guts.BoxLeaf.sectionPoint]
      fun_prop
    have hside : ∀ v₀ : I, (v₀ = 0 ∨ v₀ = 1) → Γ (z₀, v₀) = y →
        ∀ᶠ v in 𝓝 v₀, Γ (z₀, v) ∈ V ∧ pt v ∈ O := by
      intro v₀ hv₀ hv
      refine Filter.Eventually.and
        (hc2.continuousAt.preimage_mem_nhds (hV.mem_nhds (hv ▸ hyV : Γ (z₀, v₀) ∈ V)))
        (hpt.continuousAt.preimage_mem_nhds (hO.mem_nhds ?_))
      rcases hv₀ with rfl | rfl
      · exact hptO
      · convert hptO using 1
        simp [pt, SkeinStructure.Guts.BoxLeaf.sectionPoint]
    obtain ⟨ε, hε, hε0⟩ := Metric.eventually_nhds_iff.1 (hside 0 (Or.inl rfl) rfl)
    obtain ⟨ε', hε', hε1⟩ := Metric.eventually_nhds_iff.1 (hside 1 (Or.inr rfl) he.symm)
    set d := min (min ε ε' / 2) (1 / 4) with hddef
    have hd0 : 0 < d := lt_min (half_pos (lt_min hε hε')) (by norm_num)
    have hd1 : d ≤ 1 / 4 := min_le_right _ _
    have hd2 : d < ε ∧ d < ε' := by
      have : d ≤ min ε ε' / 2 := min_le_left _ _
      constructor <;> linarith [min_le_left ε ε', min_le_right ε ε', lt_min hε hε']
    let u : I := ⟨d, hd0.le, by linarith⟩
    let w : I := ⟨1 - d, by linarith, by linarith⟩
    obtain ⟨huV, huO⟩ := @hε0 u (by
      rw [Subtype.dist_eq, Real.dist_eq]; simpa [u, abs_of_pos hd0] using hd2.1)
    obtain ⟨hwV, hwO⟩ := @hε1 w (by
      rw [Subtype.dist_eq, Real.dist_eq]; simpa [w, abs_of_pos hd0] using hd2.2)
    have hnu : Γ (z₀, u) ∈ V \ π ⁻¹' Z := ⟨huV, fun h => by
      rcases (hP _).1 h with h | h <;> have := congrArg Subtype.val h <;> simp [u] at this <;>
        linarith⟩
    have hnw : Γ (z₀, w) ∈ V \ π ⁻¹' Z := ⟨hwV, fun h => by
      rcases (hP _).1 h with h | h <;> have := congrArg Subtype.val h <;> simp [w] at this <;>
        linarith⟩
    have hrη : 0 < r * bandProfile 0 ^ 2 := mul_pos hr.1 (pow_pos hη 2)
    have hsu : 0 < Real.sin (2 * Real.pi * d) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hu : Γ (z₀, u) ∈ Ap := ⟨pt u, ⟨huO, show 0 < g (pt u) by
      rw [hgpt]; exact mul_pos hrη hsu⟩, hφpt u⟩
    have hw : Γ (z₀, w) ∈ An := ⟨pt w, ⟨hwO, show g (pt w) < 0 by
      rw [hgpt, show 2 * Real.pi * ((w : I) : ℝ) = 2 * Real.pi - 2 * Real.pi * d by
        simp [w]; ring, Real.sin_two_pi_sub]
      exact mul_neg_of_pos_of_neg hrη (neg_neg_of_pos hsu)⟩, hφpt w⟩
    obtain ⟨v, -, hv⟩ := hW Ap An hAp hAn hcov ⟨_, hnu, hu⟩ ⟨_, hnw, hw⟩
    exact disjoint_left.1 hdis hv.1 hv.2
  obtain ⟨ν, u, T, hν, -, hdisj, -, hEeq, hT, hTinj, hgraph⟩ := exists_boundaryTori hE
  have hB' := Tubes.boundary_eq_iUnion_range hν hdisj hEeq hT
  obtain ⟨A, hA, hAr, hAd, hπA, hAP⟩ := Guts.exists_parabolicAnnuli hM hZ hflat hπ T u hTinj hB'
    hgraph
  set P : Set Y := π ⁻¹' Z
  have hK : ∀ a, Γ a ∈ Guts.parabolic P := by
    intro a
    refine map_mem_closure Γ.continuous (hd a) fun b hb => ⟨hΓb b, fun hbP => ?_⟩
    exact hoff b hb (by rwa [mem_preimage, hΓ] at hbP)
  have hseg : ∀ (e : I), (e = 0 ∨ e = 1) → ∀ p q : Icc (-(crossingWidth / 2)) (crossingWidth / 2),
      JoinedIn (P ∩ Guts.parabolic P) (Γ (p, e)) (Γ (q, e)) := by
    intro e he p q
    have : PathConnectedSpace (Icc (-(crossingWidth / 2)) (crossingWidth / 2)) :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc _ _).isPathConnected
        (nonempty_Icc.2 (by linarith)))
    exact ⟨(PathConnectedSpace.somePath p q).map (f := fun s => Γ (s, e)) (by fun_prop),
      fun t => ⟨(hP _).2 he, hK _⟩⟩
  intro p q hj
  have hj0 := ((hseg 0 (Or.inl rfl) z₀ p).trans hj).trans (hseg 1 (Or.inr rfl) q z₀)
  -- the part of the boundary of the surface is made of circles, injective over the exterior
  obtain ⟨γ, hγ⟩ := hj0
  have hc : range γ ⊆ connectedComponentIn (P ∩ Guts.parabolic P) (Γ (z₀, 0)) :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (range_subset_iff.2 hγ)
  have hpar : Guts.parabolic P = ⋃ i, range (A i) := by
    show closure (TopManifold.boundary 3 Y \ P) = _
    simp only [hAr]
    rw [← preimage_iUnion, ← hB', hB, union_sdiff_left, ← preimage_sdiff]
    exact Subset.antisymm (closure_minimal (preimage_mono sdiff_subset)
      ((hB' ▸ isClosed_iUnion_of_finite fun i => (isCompact_range (T i).continuous).isClosed
        : IsClosed (TopManifold.boundary 3 E)).preimage hcont))
      (StateSurface.preimage_boundary_subset_closure hM hZ hflat hπ)
  obtain ⟨i, ⟨z, e⟩, hi⟩ := mem_iUnion.1 (hpar.subset (hK (z₀, 0)))
  obtain ⟨i', ⟨z', e'⟩, hi'⟩ := mem_iUnion.1 (hpar.subset (hK (z₀, 1)))
  have heq : π (A i (z, e)) = π (A i' (z', e')) := by
    rw [hi, hi', hΓ, hΓ]
    refine Subtype.ext (congrArg Knot.stereoInv (congrArg (X.boxSpace x) ?_))
    simp [SkeinStructure.Guts.BoxLeaf.sectionPoint]
  have he : e = 0 ∨ e = 1 := (hAP i _).1 (hi ▸ (hP _).2 (Or.inl rfl))
  have he' : e' = 0 ∨ e' = 1 := (hAP i' _).1 (hi' ▸ (hP _).2 (Or.inr rfl))
  have hexp : ∀ {e : I}, e = 0 ∨ e = 1 → Circle.exp (2 * Real.pi * e) = 1 := fun h => by
    rcases h with rfl | rfl <;> simp
  rw [hπA, hπA, hexp he, hexp he', mul_one, mul_one] at heq
  obtain ⟨rfl, hzu⟩ := Prod.ext_iff.1 (hTinj (a₁ := (i, z, u i z)) (a₂ := (i', z', u i' z')) heq)
  obtain rfl : z = z' := (Prod.ext_iff.1 hzu).1
  have hmem' := hc ⟨1, γ.target⟩
  let A' : Fin n → C(Circle × I, Y) := fun j => ⟨A j, (hA j).continuous⟩
  have key := Guts.notMem_connectedComponentIn_of_annuli (A := A') hA hAd hpar hAP i z z
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact hne (hi.symm.trans hi')
  · exact key (show A i (z, 1) ∈ connectedComponentIn _ (A i (z, 0)) by rw [hi, hi']; exact hmem')
  · refine key (show A i (z, 1) ∈ connectedComponentIn _ (A i (z, 0)) from ?_)
    rw [hi, hi', ← connectedComponentIn_eq hmem']
    exact mem_connectedComponentIn ⟨(hP _).2 (Or.inl rfl), hK _⟩
  · exact hne (hi.symm.trans hi')

end StateSurface.BoxSystem

end SkeinStructure

end
