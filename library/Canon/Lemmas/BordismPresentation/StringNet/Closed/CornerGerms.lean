import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Numbering
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerRays
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualExit

/-!
# A square at a vertex in the polygons round it

The rim of a square at a vertex leaves each ray straight in the cone over the side on either
side of it, and near the vertex the polygons there are small neighbourhoods of their corners, one
for every dart at the vertex.

## Main results

* `BordismPresentation.StringNets.IsVertexSquare.exists_rim_germ`: the rim next to a ray.
* `BordismPresentation.StringNets.exists_corner_nhds`: the corners near the vertex.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- A plane chart carries open parts of its domain to open sets. -/
theorem isOpen_image_of_isPlaneChart {Ψ : ℂ → S} {O W : Set ℂ} (hΨ : IsPlaneChart σ Ψ O)
    (hW : IsOpen W) (hWO : W ⊆ O) : IsOpen (Ψ '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨r, A, -, hd, -, -, hA⟩ := exists_square_disc hΨ (hWO hz)
  have hc : A squareCentre = z := by simpa using hA 0
  refine mem_of_superset ((isOpen_image_disc hd ((hW.preimage
    A.continuous_of_finiteDimensional).inter isOpen_openUnitSquare) inter_subset_right).mem_nhds
      ⟨squareCentre, ⟨mem_preimage.2 (by rwa [hc]), squareCentre_mem⟩, congrArg Ψ hc⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact mem_image_of_mem Ψ hw.1

/-- The inverse of a plane chart is continuous. -/
theorem continuousOn_invFunOn_isPlaneChart {Ψ : ℂ → S} {O : Set ℂ} (hΨ : IsPlaneChart σ Ψ O) :
    ContinuousOn (invFunOn Ψ O) (Ψ '' O) := by
  rw [continuousOn_iff']
  intro W hW
  refine ⟨Ψ '' (O ∩ W), isOpen_image_of_isPlaneChart hΨ (hΨ.isOpen.inter hW) inter_subset_left, ?_⟩
  ext y
  constructor
  · rintro ⟨hyW, hy⟩
    exact ⟨⟨_, ⟨invFunOn_mem hy, hyW⟩, invFunOn_eq hy⟩, hy⟩
  · rintro ⟨⟨z, ⟨hzO, hzW⟩, rfl⟩, hy⟩
    refine ⟨?_, hy⟩
    show invFunOn Ψ O (Ψ z) ∈ W
    rwa [hΨ.injOn.leftInvOn_invFunOn hzO]

/-- The velocity of the rim on a quarter. -/
noncomputable def rimVelocity (m : Fin 4) : ℂ :=
  ![4, 4 * Complex.I, -4, -(4 * Complex.I)] m

/-- Inside a quarter the rim is straight and runs counterclockwise round the centre. -/
theorem rim_add {m : Fin 4} {τ e : ℝ} (hτ : τ ∈ Icc ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4))
    (he : τ + e ∈ Icc ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4)) :
    rim (τ + e) = rim τ + e • rimVelocity m ∧
      0 < cross (rim τ - squareCentre) (rimVelocity m) := by
  rw [rim_quarter m hτ, rim_quarter m he]
  fin_cases m <;> refine ⟨?_, ?_⟩ <;>
    first
      | (apply Complex.ext <;> simp [rimVelocity] <;> ring)
      | (simp [rimVelocity, cross, squareCentre] <;> norm_num)

/-- Points between the centre and the rim are inside the square. -/
theorem lineMap_rim_mem {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1) :
    AffineMap.lineMap squareCentre (rim t) u ∈ openUnitSquare := by
  obtain ⟨⟨⟨a, b⟩, c, d⟩, -⟩ := rim_mem ht
  rw [AffineMap.lineMap_apply_module]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [squareCentre] <;> nlinarith [hu.1, hu.2]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **A segment upwards from a side.**  In a disc whose middle line runs forwards along a dart,
the upper half of the vertical middle starts straight in the cone over the side. -/
theorem exists_side_germ {U : Set S} (Δ : CellDecomposition σ M base) {g : ℂ → S}
    (hg : IsEmbeddedDisc σ U g) {d : D} {a c : ℝ} (hc : 0 < c) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hlo : 0 ≤ a - c / 2) (hhi : a + c / 2 ≤ 1)
    (hmid : ∀ u ∈ Icc (0 : ℝ) 1, g ⟨u, 1 / 2⟩ = Δ.arc d (a + c * (u - 1 / 2))) :
    ∃ δ > 0, ∃ v : ℂ, 0 < v.im ∧ ∀ r ∈ Icc (0 : ℝ) δ, (a : ℂ) + r • v ∈ coneTriangle ∧
      g ⟨1 / 2, 1 / 2 + r⟩ = Δ.cell (M.face d) (sideCone base d ((a : ℂ) + r • v)) := by
  classical
  have hΨ := isPlaneChart_edgeKite Δ d
  have haO : ((a : ℝ) : ℂ) ∈ edgeRhombus := ⟨by simpa using ha.1, by simpa using ha.2⟩
  obtain ⟨ρ, A, hρ, hkd, hAO, -, hA⟩ := exists_square_disc hΨ haO
  let P : ℝ →ᵃ[ℝ] ℂ := (LinearMap.toSpanSingleton ℝ ℂ Complex.I).toAffineMap +
    AffineMap.const ℝ ℝ ((1 / 2 : ℝ) : ℂ)
  have hP : ∀ t, P t = ⟨1 / 2, t⟩ := fun t => by apply Complex.ext <;> simp [P]
  have hpath : IsPLPath (g ∘ P) := isPLPath_comp hg
    (RimLoop.isPLMap_plane (P.continuous_of_finiteDimensional.comp continuous_subtype_val)
      fun _ => PL.isAffineSelectionAt_of_eventually_eq_affine P
        (Eventually.of_forall fun _ => rfl))
    fun t ht => by rw [hP]; exact ⟨⟨by norm_num, by norm_num⟩, ht⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hcross : g ⟨1 / 2, 1 / 2⟩ = edgeKite Δ d a := by
    rw [hmid _ hhalf, edgeKite_real Δ d (Ioo_subset_Icc_self ha)]; norm_num
  obtain ⟨ε, ⟨hε, hε1⟩, w, hw⟩ := exists_straight_path hkd hpath (t := 1 / 2) (d := 1 / 2)
    (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) (by norm_num))
    squareCentre_mem (by
      rw [comp_apply, comp_apply, hP, show A squareCentre = a by simpa using hA 0, hcross])
  set v : ℂ := (2 * ρ) • w with hv
  have hline : ∀ r ∈ Icc (0 : ℝ) (ε / 2), (a : ℂ) + r • v ∈ edgeRhombus ∧
      g ⟨1 / 2, 1 / 2 + r⟩ = edgeKite Δ d ((a : ℂ) + r • v) := by
    intro r hr
    obtain ⟨hm, he⟩ := hw (2 * r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hA' : A (squareCentre + (2 * r) • w) = a + r • v := by
      rw [hA, hv, smul_smul, smul_smul]; ring_nf
    refine ⟨hA' ▸ hAO (mem_image_of_mem A (openUnitSquare_subset hm)), ?_⟩
    rw [comp_apply, hP, comp_apply, hA', show (1 / 2 : ℝ) + 2 * r * (1 / 2) = 1 / 2 + r by ring]
      at he
    exact he
  have hφI : MapsTo (fun u => a + c * (u - 1 / 2)) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hup := eventually_upper_of_middle hΨ hg (φ := fun u => a + c * (u - 1 / 2))
    (fun x _ y _ hxy => by simp only; gcongr) (by fun_prop) (by simpa using haO)
    fun u hu _ => by rw [edgeKite_real Δ d (hφI hu), hmid u hu]
  obtain ⟨u, ⟨z, hzO, hz0, hze⟩, hu⟩ := (hup.and (Ioo_mem_nhdsLT
    (show 1 / 2 - ε / 2 < (1 / 2 : ℝ) by linarith))).exists
  obtain ⟨hO', he'⟩ := hline (1 / 2 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [show (1 / 2 : ℝ) + (1 / 2 - u) = 1 - u by ring, hze] at he'
  have hvim : 0 < v.im := by
    rw [hΨ.injOn hzO hO' he'] at hz0
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.smul_im, smul_eq_mul] at hz0
    exact pos_of_mul_pos_right hz0 (by linarith [hu.2])
  refine ⟨ε / 2, half_pos hε, v, hvim, fun r hr => ?_⟩
  have him : 0 ≤ ((a : ℂ) + r • v).im := by simpa using mul_nonneg hr.1 hvim.le
  exact ⟨mem_coneTriangle (hline r hr).1 him,
    (hline r hr).2.trans (edgeKite_eq_sideCone Δ d him)⟩

variable {Δ : CellDecomposition σ M base} {p : V} {h : ℂ → S} {time place : D → ℝ}

/-- The rim of a square at a vertex next to a ray, on either side of it. -/
theorem IsVertexSquare.exists_rim_germ (H : IsVertexSquare Δ p h time place) {x d : D}
    (hx : M.vert x = p) {ς a : ℝ} (hς : ς = 1 ∨ ς = -1) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hlo : place x / 4 ≤ a) (hhi : a ≤ 1 - place x / 4)
    (hd : ∀ r ∈ Icc (0 : ℝ) 2, Δ.arc d (a + ς * (place x * (r - 1))) = Δ.arc x (place x * r)) :
    ∃ δ > 0, ∃ v : ℂ, 0 < v.im ∧ ∀ r ∈ Icc (0 : ℝ) δ, time x + ς * r ∈ Ioo (0 : ℝ) 1 ∧
      (a : ℂ) + r • v ∈ coneTriangle ∧
      h (rim (time x + ς * r)) = Δ.cell (M.face d) (sideCone base d ((a : ℂ) + r • v)) := by
  obtain ⟨m, hm⟩ := H.time_mem x hx
  have hp := H.place_mem x hx
  have hm4 : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
  have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
  set τ := time x
  set ε := min (1 / 4) (min (τ - (m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4 - τ)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith [hm.1]) (by linarith [hm.2]))
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε ≤ τ - (m.1 : ℝ) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ ((m.1 : ℝ) + 1) / 4 - τ := (min_le_right _ _).trans (min_le_right _ _)
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hstep : ∀ r ∈ Icc (0 : ℝ) (1 / 2), τ + ς * (ε * r) ∈
      Ioo ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4) := fun r hr => by
    rcases hς with rfl | rfl <;> constructor <;> nlinarith [hr.1, hr.2]
  set R := rim τ - squareCentre with hR
  set T := rimVelocity m
  obtain ⟨-, hRT⟩ := rim_add (e := 0) (Ioo_subset_Icc_self hm)
    (by rw [add_zero]; exact Ioo_subset_Icc_self hm)
  set k := ς * ε with hk
  let A : ℂ →ᵃ[ℝ] ℂ := ((k • Complex.reLm).smulRight R +
      (k • Complex.imLm).smulRight T).toAffineMap +
    AffineMap.const ℝ ℂ (rim τ - (k / 2) • R - (k / 2) • T)
  have hA : ∀ w : ℂ, A w = rim τ + (k * (w.re - 1 / 2)) • R + (k * (w.im - 1 / 2)) • T :=
    fun w => by apply Complex.ext <;> simp [A] <;> ring
  have hdet : 0 < LinearMap.det A.linear := by
    have h1 : A.linear 1 = k • R := by simp [A]
    have h2 : A.linear Complex.I = k • T := by simp [A]
    rw [det_eq_cross, h1, h2, cross_smul_left, cross_smul_right, ← mul_assoc]
    have : k * k = ε * ε := by rw [hk]; linear_combination ε * ε * hς2
    rw [this]
    exact mul_pos (mul_pos hε hε) hRT
  have hkε : |k| = ε := by rcases hς with rfl | rfl <;> simp [hk, abs_of_pos hε]
  have hball : MapsTo A unitSquare (Metric.ball squareCentre 2) := fun w ⟨⟨a1, a2⟩, a3, a4⟩ => by
    obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, -⟩ := rim_mem (t := τ) ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hRn : ‖R‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h1 : |R.re| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> simp [hR, squareCentre] <;> linarith
      have h2 : |R.im| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> simp [hR, squareCentre] <;> linarith
      linarith
    have hTn : ‖T‖ ≤ 4 := by fin_cases m <;> simp [T, rimVelocity]
    have hw1 : |k * (w.re - 1 / 2)| ≤ 1 / 8 := by
      rw [abs_mul, hkε]
      have : |w.re - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (w.re - 1 / 2)]
    have hw2 : |k * (w.im - 1 / 2)| ≤ 1 / 8 := by
      rw [abs_mul, hkε]
      have : |w.im - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (w.im - 1 / 2)]
    rw [Metric.mem_ball, dist_eq_norm, hA,
      show rim τ + (k * (w.re - 1 / 2)) • R + (k * (w.im - 1 / 2)) • T - squareCentre =
        R + (k * (w.re - 1 / 2)) • R + (k * (w.im - 1 / 2)) • T by rw [hR]; module]
    refine lt_of_le_of_lt (norm_add₃_le) ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_nonneg R, norm_nonneg T, abs_nonneg (k * (w.re - 1 / 2)),
      abs_nonneg (k * (w.im - 1 / 2))]
  have hc : 0 < place x * ε := mul_pos hp.1 hε
  obtain ⟨δ, hδ, v, hv, hgerm⟩ := exists_side_germ Δ (H.disc_comp A hdet hball) (d := d) (a := a)
    hc ha (by nlinarith [hp.1]) (by nlinarith [hp.1]) fun u hu => by
      have hr : 1 + k * (u - 1 / 2) ∈ Icc (0 : ℝ) 2 := by
        rcases hς with rfl | rfl <;> constructor <;> nlinarith [hu.1, hu.2]
      rw [comp_apply, show A ⟨u, 1 / 2⟩ = AffineMap.lineMap squareCentre (rim τ)
          (1 + k * (u - 1 / 2)) by
        rw [hA, AffineMap.lineMap_apply_module', ← hR]
        simp [hR]; ring,
        ← H.ray x hx _ hr, ← hd _ hr]
      congr 1
      rw [hk]
      linear_combination (place x * ε * (u - 1 / 2)) * hς2
  refine ⟨ε * min δ (1 / 2), mul_pos hε (lt_min hδ (by norm_num)), ε⁻¹ • v,
    by simpa using mul_pos (inv_pos.2 hε) hv, fun r hr => ?_⟩
  have hr' : r / ε ∈ Icc (0 : ℝ) (min δ (1 / 2)) :=
    ⟨div_nonneg hr.1 hε.le, (div_le_iff₀ hε).2 (by linarith [hr.2])⟩
  obtain ⟨hs1, hs2⟩ := hstep (r / ε) ⟨hr'.1, hr'.2.trans (min_le_right _ _)⟩
  rw [show ε * (r / ε) = r by field_simp] at hs1 hs2
  obtain ⟨hg1, hg2⟩ := hgerm (r / ε) ⟨hr'.1, hr'.2.trans (min_le_left _ _)⟩
  have e : (a : ℂ) + r • ε⁻¹ • v = a + (r / ε) • v := by rw [smul_smul, div_eq_mul_inv]
  refine ⟨⟨by linarith, by linarith⟩, e ▸ hg1, ?_⟩
  rw [e, ← hg2, comp_apply, hA, (rim_add (Ioo_subset_Icc_self hm) ⟨hs1.le, hs2.le⟩).1]
  congr 1
  simp only [hk, T]
  simp
  left
  field_simp [Complex.ofReal_ne_zero.2 hε.ne']

/-- The corner at the start of the side of a dart. -/
theorem sideCone_ofReal (d : D) (r : ℝ) :
    sideCone base d r = rim (sideStart base d + sideDuration base d * r) := by
  rw [sideCone, rimCone_real, add_sub_cancel_left]

/-- A side ends where the next one starts. -/
theorem rim_sideEnd (d : D) :
    rim (sideStart base d + sideDuration base d) = rim (sideStart base (nextDart M d)) := by
  classical
  have hidx : ∀ d, (sideIndex base d : ℕ) =
      (_root_.StringNet.walk M (base.1 (M.face d))).idxOf d := fun d => by
    have e := (_root_.StringNet.nodup_walk M (base.1 (M.face d))).idxOf_getElem
      (sideIndex base d).1 (sideIndex base d).2
    rw [show (_root_.StringNet.walk M (base.1 (M.face d)))[(sideIndex base d).1] = d from
      get_sideIndex d] at e
    exact e.symm
  have hstep := (isNumbering_walk M base (M.face d)).step d rfl
  simp only [face_nextDart] at hstep
  rw [sideStart, sideDuration, sideStart, hidx, hidx, face_nextDart, ← add_div, hstep]
  set n := (_root_.StringNet.walk M (base.1 (M.face d))).length
  have hlt : (_root_.StringNet.walk M (base.1 (M.face d))).idxOf d < n :=
    (hidx d) ▸ (sideIndex base d).2
  rcases Nat.lt_or_ge ((_root_.StringNet.walk M (base.1 (M.face d))).idxOf d + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]; push_cast; ring_nf
  · rw [show (_root_.StringNet.walk M (base.1 (M.face d))).idxOf d + 1 = n by omega,
      Nat.mod_self, Nat.cast_zero, zero_div]
    have : ((_root_.StringNet.walk M (base.1 (M.face d))).idxOf d : ℝ) + 1 = n := by
      exact_mod_cast (show _ + 1 = n by omega)
    rw [this, div_self (by exact_mod_cast (show n ≠ 0 by omega))]
    norm_num [rim]

/-- **Near a vertex the polygons there are near their corners.** -/
theorem exists_corner_nhds [T2Space S] (Δ : CellDecomposition σ M base) (p : V) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ B : D → Set ℂ, ∃ O ∈ 𝓝 (Δ.point p),
      (∀ x, IsOpen (B x) ∧ rim (sideStart base x) ∈ B x ∧
        B x ⊆ Metric.ball (rim (sideStart base x)) ε) ∧
      (∀ x y, M.face x = M.face y → x ≠ y → Disjoint (B x) (B y)) ∧
      ∀ f, ∀ z ∈ unitSquare, Δ.cell f z ∈ O → ∃ x, M.vert x = p ∧ M.face x = f ∧ z ∈ B x := by
  have hne : ∀ x y, M.face x = M.face y → x ≠ y →
      rim (sideStart base x) ≠ rim (sideStart base y) := by
    intro x y hf hxy e
    obtain ⟨a0, a1, a2⟩ := sideStart_mem (base := base) x
    obtain ⟨b0, b1, b2⟩ := sideStart_mem (base := base) y
    have e' : sideStart base x = sideStart base y :=
      rim_injOn ⟨a0, a1.trans_le a2⟩ ⟨b0, b1.trans_le b2⟩ e
    have hlen : (_root_.StringNet.walk M (base.1 (M.face x))).length =
        (_root_.StringNet.walk M (base.1 (M.face y))).length := by rw [hf]
    simp only [sideStart] at e'
    replace e' : (sideIndex base x : ℕ) = (sideIndex base y : ℕ) := by
      generalize (sideIndex base x : ℕ) = i, (sideIndex base y : ℕ) = i' at e' ⊢
      rwa [hlen, div_left_inj'
        (by exact_mod_cast (length_walk_pos (base := base) (M.face y)).ne'), Nat.cast_inj] at e'
    have h1 := get_sideIndex (base := base) x
    have h2 := get_sideIndex (base := base) y
    refine hxy ?_
    generalize sideIndex base x = i, sideIndex base y = j at e' h1 h2
    revert i
    rw [hf]
    intro i e' h1
    obtain rfl : i = j := Fin.ext e'
    exact h1.symm.trans h2
  have hrad : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x y, M.face x = M.face y → x ≠ y →
      ρ + ρ ≤ dist (rim (sideStart base x)) (rim (sideStart base y)) :=
    eventually_all.2 fun x => eventually_all.2 fun y => by
      by_cases hxy : M.face x = M.face y ∧ x ≠ y
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 (hne x y hxy.1 hxy.2)))] with ρ hρ _ _
        linarith [hρ.2]
      · exact Eventually.of_forall fun ρ h1 h2 => absurd ⟨h1, h2⟩ hxy
  obtain ⟨ρ, hρd, hρ, hρε⟩ := (hrad.and (Ioo_mem_nhdsGT hε)).exists
  let B : D → Set ℂ := fun x => Metric.ball (rim (sideStart base x)) ρ
  have hdisj : ∀ x y, M.face x = M.face y → x ≠ y → Disjoint (B x) (B y) := fun x y hf hxy =>
    Metric.ball_disjoint_ball (hρd x y hf hxy)
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let W : F → Set ℂ := fun f => ⋃ x ∈ {x | M.vert x = p ∧ M.face x = f}, B x
  have hclosed : IsClosed (⋃ f, Δ.cell f '' (unitSquare \ W f)) :=
    isClosed_iUnion_of_finite fun f => ((isCompact_unitSquare.diff
      (isOpen_biUnion fun x _ => Metric.isOpen_ball)).image_of_continuousOn
        ((continuousOn_cell Δ f).mono sdiff_subset)).isClosed
  refine ⟨B, _, hclosed.isOpen_compl.mem_nhds ?_,
    fun x => ⟨Metric.isOpen_ball, Metric.mem_ball_self hρ, Metric.ball_subset_ball hρε.le⟩, hdisj,
    fun f z hz hzO => ?_⟩
  · intro hmem
    obtain ⟨f, z, ⟨hz, hzW⟩, he⟩ := mem_iUnion.1 hmem
    obtain ⟨t, ht, rfl⟩ := exists_rim_eq ⟨hz, fun hzo =>
      Δ.cell_notMem f z hzo (.inl ⟨p, he.symm⟩)⟩
    obtain ⟨j, u, hu, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) ht
    rw [Δ.cell_rim f j u (Ico_subset_Icc_self hu)] at he
    set x := (_root_.StringNet.walk M (base.1 f)).get j with hx
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · have hxf : M.face x = f := face_side f j
      have hxp : M.vert x = p := Δ.point_injective (by rw [← Δ.arc_zero, he])
      refine hzW (mem_biUnion (t := B) ⟨hxp, hxf⟩ ?_)
      have hidx : (sideIndex base x : ℕ) = j := by
        obtain ⟨i, hi⟩ : ∃ i, i = sideIndex base x := ⟨_, rfl⟩
        have h1 := get_sideIndex (base := base) x
        rw [← hi] at h1 ⊢
        clear hi
        revert i
        rw [hxf]
        intro i h1
        exact congrArg Fin.val (side_injective f h1)
      show _ ∈ Metric.ball _ _
      rw [sideStart, hidx, hxf, add_zero]
      exact Metric.mem_ball_self hρ
    · exact Δ.arc_notMem x u ⟨hu0, hu.2⟩ ⟨p, he.symm⟩
  · have hzW : z ∈ W f := by_contra fun hW => hzO (mem_iUnion.2 ⟨f, z, ⟨hz, hW⟩, rfl⟩)
    obtain ⟨x, ⟨hx1, hx2⟩, hzx⟩ := mem_iUnion₂.1 hzW
    exact ⟨x, hx1, hx2, hzx⟩

end BordismPresentation.StringNets
