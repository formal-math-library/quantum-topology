import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowPieces
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscInverse
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossLoop
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegSquare

/-!
# Squares round a marked point in a disc

A small copy of the square of a disc with its centre at a marked point is a square round this point
in the sense of `IsLegSquare` when the edge from the marked point starts along a ray of the disc and
no dart starts along a diagonal. The second condition fails for finitely many discs of a family.

## Main results

* `BordismPresentation.StringNets.exists_finite_skeleton_rays`: most rays avoid the skeleton.
* `BordismPresentation.StringNets.eventually_isLegSquare`: small copies of the square of a disc.
* `BordismPresentation.StringNets.exists_isLegSquare_box`: small upright rectangles.
* `BordismPresentation.StringNets.exists_disc_leg_up`: discs in which the edge runs straight up.
-/

namespace BordismPresentation.StringNets

open CategoryTheory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Φ : Set F}

/-- Read in a disc with its centre at a vertex the darts there start along segments. -/
theorem exists_disc_germs (Δ : CellDecomposition σ M base) {p : V} {g : ℂ → S} {U : Set S}
    (hg : IsEmbeddedDisc σ U g) (hgp : g squareCentre = Δ.point p) :
    ∃ (δ : D → ℝ) (u : D → ℂ), ∀ x, M.vert x = p → δ x ∈ Ioc (0 : ℝ) 1 ∧ u x ≠ 0 ∧
      ∀ r ∈ Icc (0 : ℝ) (δ x), squareCentre + r • u x ∈ openUnitSquare ∧
        Δ.arc x r = g (squareCentre + r • u x) := by
  have key : ∀ x, ∃ (δ : ℝ) (u : ℂ), M.vert x = p → δ ∈ Ioc (0 : ℝ) 1 ∧ u ≠ 0 ∧
      ∀ r ∈ Icc (0 : ℝ) δ, squareCentre + r • u ∈ openUnitSquare ∧
        Δ.arc x r = g (squareCentre + r • u) := fun x => by
    by_cases hx : M.vert x = p
    · obtain ⟨δ, hδ, u, hu⟩ := exists_straight_path hg (Δ.isPLPath x) (t := 0) (d := 1)
        (by simp [uIcc_of_le]) squareCentre_mem ((Δ.arc_zero x).trans (hx ▸ hgp.symm))
      simp only [mul_one, zero_add] at hu
      refine ⟨δ, u, fun _ => ⟨hδ, fun hu0 => ?_, hu⟩⟩
      have h1 := (hu (δ / 2) ⟨by linarith [hδ.1], by linarith [hδ.1]⟩).2
      rw [hu0, smul_zero, add_zero, hgp] at h1
      exact Δ.arc_notMem x _ ⟨half_pos hδ.1, by linarith [hδ.1, hδ.2]⟩ ⟨p, h1.symm⟩
    · exact ⟨1, 0, fun h => absurd h hx⟩
  choose δ u hu using key
  exact ⟨δ, u, hu⟩

/-- **All but finitely many rays of a disc leave its centre off the skeleton.** -/
theorem exists_finite_skeleton_rays [T2Space S] (Δ : CellDecomposition σ M base) {p : V}
    {g : ℂ → S} {U : Set S} (hg : IsEmbeddedDisc σ U g) (hgp : g squareCentre = Δ.point p) :
    ∃ W : Set ℂ, W.Finite ∧ 0 ∉ W ∧ ∀ z ≠ 0, (∀ w ∈ W, ¬ SameRay ℝ w z) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), g (squareCentre + r • z) ∉ Δ.skeleton := by
  obtain ⟨δ, u, hu⟩ := exists_disc_germs Δ hg hgp
  obtain ⟨O, hO, hsk⟩ := exists_skeleton_nhds Δ p (δ := δ) fun x hx => (hu x hx).1.1
  refine ⟨u '' {x | M.vert x = p}, toFinite _, fun ⟨x, hx, h⟩ => (hu x hx).2.1 h,
    fun z hz hW => ?_⟩
  have hc : Tendsto (fun r : ℝ => squareCentre + r • z) (𝓝[>] 0) (𝓝 squareCentre) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have hsq : openUnitSquare ∈ 𝓝 squareCentre := isOpen_openUnitSquare.mem_nhds squareCentre_mem
  have hgc : ContinuousAt g squareCentre := (continuousOn_disc hg).continuousAt
    (mem_of_superset hsq openUnitSquare_subset)
  filter_upwards [hc (inter_mem hsq (hgc (hgp ▸ hO))), self_mem_nhdsWithin]
    with r ⟨hr, hrO⟩ (hr0 : 0 < r) hrs
  have hinj : ∀ {w}, w ∈ openUnitSquare → g (squareCentre + r • z) = g w →
      squareCentre + r • z = w := fun hw e =>
    hg.injOn (openUnitSquare_subset hr) (openUnitSquare_subset hw) e
  rcases hsk _ hrO hrs with h | ⟨x, hx, s, hs, h⟩
  · have := hinj squareCentre_mem (h.trans hgp.symm)
    simp [hr0.ne', hz] at this
  · obtain ⟨h1, h2⟩ := (hu x hx).2.2 s (Ioo_subset_Icc_self hs)
    have h3 := add_left_cancel (hinj h1 (h.trans h2))
    refine hW _ (mem_image_of_mem u hx) ?_
    have h4 : z = (r⁻¹ * s) • u x := by
      rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    rw [h4]
    exact SameRay.sameRay_nonneg_smul_right _ (mul_nonneg (inv_nonneg.2 hr0.le) hs.1.le)

/-- The affine copy with the identity is the homothety. -/
theorem comp_scaledMap_id {S : Type s} (g : ℂ → S) (ρ : ℝ) :
    g ∘ scaledMap squareCentre LinearMap.id ρ = shrunkDisc g ρ := by
  refine funext fun z => congrArg g ?_
  obtain ⟨w, rfl⟩ : ∃ w, z = squareCentre + w := ⟨z - squareCentre, by ring⟩
  rw [scaledMap_apply, AffineMap.homothety_apply, vsub_eq_sub, add_sub_cancel_left, vadd_eq_add,
    add_comm, LinearMap.id_apply]

/-- A time inside a side of the square is one inside the rim. -/
theorem mem_Ioo_of_side {τ : ℝ}
    (h : ∃ m : Fin 4, τ ∈ Ioo ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4)) : τ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨m, hm⟩ := h
  have h4 : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
  exact ⟨(by positivity : (0 : ℝ) ≤ m.1 / 4).trans_lt hm.1, hm.2.trans_le (by linarith)⟩

/-- **Small copies of a disc round a marked point** are squares round it when the edge from the
marked point starts along a ray of the disc and no dart starts along a diagonal. -/
theorem eventually_isLegSquare [T2Space S] (Δ : CellDecomposition σ M base) (f : Φ) {g : ℂ → S}
    (hg : IsEmbeddedDisc σ univ g) (hgp : g squareCentre = Δ.point (M.vert (base.1 f)))
    (hdiag : ∀ z : ℂ, |z.re| = |z.im| → z ≠ 0 →
      ∃ᶠ r in 𝓝[>] (0 : ℝ), g (squareCentre + r • z) ∉ Δ.skeleton) {τ : ℝ}
    (hτ : ∃ m : Fin 4, τ ∈ Ioo ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4))
    (hleg : ∃ᶠ t in 𝓝[>] (0 : ℝ), markedArc Δ f t ∈ g '' segment ℝ squareCentre (rim τ)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ time place q, IsLegSquare Δ f (shrunkDisc g ρ) time place τ q := by
  obtain ⟨δ, u, hu⟩ := exists_disc_germs Δ hg hgp
  have hsq : openUnitSquare ∈ 𝓝 squareCentre := isOpen_openUnitSquare.mem_nhds squareCentre_mem
  have hdet : 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by simp
  have hV := eventually_isVertexSquare Δ _ hsq (hg.injOn.mono openUnitSquare_subset)
    ((continuousOn_disc hg).continuousAt (mem_of_superset hsq openUnitSquare_subset)) hgp
    (fun A hA hm => isEmbeddedDisc_comp_affine hg A hA fun z hz => openUnitSquare_subset (hm hz))
    hdet fun x hx => ⟨(hu x hx).1, fun he => by
      obtain ⟨r, hr, hr'⟩ := ((hdiag _ he (hu x hx).2.1).and_eventually
        (Ioc_mem_nhdsGT (hu x hx).1.1)).exists
      exact hr (((hu x hx).2.2 r (Ioc_subset_Icc_self hr')).2 ▸ .inr (mem_iUnion.2
        ⟨x, r, ⟨hr'.1.le, hr'.2.trans (hu x hx).1.2⟩, rfl⟩)), (hu x hx).2.2⟩
  -- the edge from the marked point
  obtain ⟨ε, hε, w, hw⟩ := exists_straight_path hg (isPLPath_markedArc Δ f) (t := 0) (d := 1)
    (by simp [uIcc_of_le]) squareCentre_mem ((markedArc_zero Δ f).trans hgp.symm)
  simp only [mul_one, zero_add] at hw
  obtain ⟨l, hl, hrim⟩ : ∃ l : ℝ, 0 < l ∧ rim τ = squareCentre + l • w := by
    obtain ⟨t, ⟨z, hz, hzt⟩, ht⟩ := (hleg.and_eventually (Ioc_mem_nhdsGT hε.1)).exists
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := hw t (Ioc_subset_Icc_self ht)
    have hτI := Ioo_subset_Icc_self (mem_Ioo_of_side hτ)
    have h3 : s • (rim τ - squareCentre) = t • w := by
      have := hg.injOn (isPiece_unitSquare.convex.lineMap_mem
        (openUnitSquare_subset squareCentre_mem) (rim_mem hτI).1 hs) (openUnitSquare_subset h1)
        (hzt.trans h2)
      rw [AffineMap.lineMap_apply_module', add_comm] at this
      exact add_left_cancel this
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [← h3, zero_smul, add_zero, hgp] at h2
      exact Δ.cell_notMem f _ (smul_squareCentre_mem (s := t) ⟨ht.1, by linarith [ht.2, hε.2]⟩)
        (.inl ⟨_, h2.symm⟩)
    refine ⟨t / s, div_pos ht.1 (hs.1.lt_of_ne' hs0), ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hs0, one_smul,
      add_sub_cancel]
  have hR := eventually_ray_scaledMap (κ := g) (T := LinearMap.id) hε.1 (fun r hr => (hw r hr).2) hl
    hrim (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hV, hR] with ρ ⟨time, place, H⟩ ⟨hq, hr⟩
  rw [comp_scaledMap_id] at H
  exact ⟨time, place, ρ * l, H, hτ, hq, fun r h => (hr r h).trans
    (congrFun (comp_scaledMap_id g ρ) _)⟩

/-- Vectors of finitely many slopes can be stretched so that they avoid finitely many rays. -/
theorem exists_stretch_not_sameRay {W : Set ℂ} (hW : W.Finite) (hW0 : 0 ∉ W) {T : Set ℝ}
    (hT : T.Finite) {a₁ a₂ : ℝ} (h0 : 0 ≤ a₁) (h : a₁ < a₂) :
    ∃ a ∈ Ioo a₁ a₂, ∀ w ∈ W, ∀ z : ℂ, z.re ≠ 0 → z.im ≠ 0 → |z.im| / |z.re| ∈ T →
      ¬ SameRay ℝ w ⟨a * z.re, z.im⟩ := by
  obtain ⟨a, ha, hbad⟩ := ((Ioo_infinite h).sdiff
    (hW.image2 (fun w t => |w.re| / |w.im| * t) hT)).nonempty
  refine ⟨a, ha, fun w hw z hre him hz hs => hbad ⟨w, hw, _, hz, ?_⟩⟩
  obtain h1 | h1 | ⟨r₁, r₂, h₁, h₂, h1⟩ := hs
  · exact absurd (h1 ▸ hw) hW0
  · exact absurd (congrArg Complex.im h1) him
  have e1 : r₁ * w.re = r₂ * (a * z.re) := by simpa using congrArg Complex.re h1
  have e2 : r₁ * w.im = r₂ * z.im := by simpa using congrArg Complex.im h1
  have hw0 : w.im ≠ 0 := fun h0 => mul_ne_zero h₂.ne' him (by rw [← e2, h0, mul_zero])
  have e3 := congrArg abs e1
  have e4 := congrArg abs e2
  rw [abs_mul, abs_mul, abs_of_pos h₁, abs_of_pos h₂] at e3 e4
  rw [abs_mul, abs_of_pos (h0.trans_lt ha.1)] at e3
  have hw1 := abs_ne_zero.2 hw0
  have hz1 := abs_ne_zero.2 hre
  show |w.re| / |w.im| * (|z.im| / |z.re|) = a
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hw1 hz1)]
  refine mul_left_cancel₀ h₁.ne' ?_
  linear_combination |z.im| * e3 - a * |z.re| * e4

/-- **Small upright rectangles round a marked point**, in a disc in which the edge from the marked
point starts straight up, are such squares, but for finitely many ratios of their sides. -/
theorem exists_isLegSquare_box [T2Space S] (Δ : CellDecomposition σ M base) (f : Φ) {g : ℂ → S}
    (hg : IsEmbeddedDisc σ univ g) (hgp : g squareCentre = Δ.point (M.vert (base.1 f)))
    (hleg : ∃ᶠ t in 𝓝[>] (0 : ℝ), markedArc Δ f t ∈ g '' segment ℝ squareCentre ⟨1 / 2, 1⟩)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ < a₂) (ha₂ : a₂ ≤ 1 / 2) (hb₁ : 0 ≤ b₁)
    (hb : b₁ < b₂) (hb₂ : b₁ + b₂ = 1) :
    ∃ a ∈ Ioo a₁ a₂, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ time place q, IsLegSquare Δ f
      (shrunkDisc (g ∘ boxMap (1 / 2 - a) (1 / 2 + a) b₁ b₂) ρ) time place (5 / 8) q := by
  obtain ⟨W, hW, hW0, hsk⟩ := exists_finite_skeleton_rays Δ hg hgp
  obtain ⟨a, ha, haW⟩ := exists_stretch_not_sameRay hW hW0 (finite_singleton ((b₂ - b₁) / 2)) ha₁ ha
  have ha0 := ha₁.trans_lt ha.1
  have hbox : ∀ (r : ℝ) (z : ℂ), boxMap (1 / 2 - a) (1 / 2 + a) b₁ b₂ (squareCentre + r • z) =
      squareCentre + r • ⟨a * (2 * z.re), (b₂ - b₁) * z.im⟩ := fun r z => by
    rw [boxMap_apply]
    apply Complex.ext
    · simp [squareCentre]
      ring
    · simp [squareCentre]
      linear_combination hb₂ / 2
  have hd : IsEmbeddedDisc σ univ (g ∘ boxMap (1 / 2 - a) (1 / 2 + a) b₁ b₂) := by
    refine isEmbeddedDisc_comp_affine hg _ ?_ (mapsTo_iff_image_subset.2 ?_)
    · rw [det_boxMap]
      exact mul_pos (by linarith) (by linarith)
    · rw [image_boxMap (by linarith) hb]
      exact fun z hz => ⟨⟨by linarith [hz.1.1, ha.2], by linarith [hz.1.2, ha.2]⟩,
        by linarith [hz.2.1], by linarith [hz.2.2]⟩
  -- near the marked point the edge is in the rectangle
  have hO : IsOpen (g '' (openUnitSquare ∩ {z | z.im < 1 / 2 + (b₂ - b₁) / 2})) :=
    isOpen_image_disc hg (isOpen_openUnitSquare.inter
      (isOpen_lt Complex.continuous_im continuous_const)) inter_subset_left
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), markedArc Δ f t ∈
      g '' (openUnitSquare ∩ {z | z.im < 1 / 2 + (b₂ - b₁) / 2}) := by
    have hc := (continuousOn_iff_continuous_domRestrict.2 (isPLPath_markedArc Δ f).1) 0
      ⟨le_rfl, zero_le_one⟩
    refine (hc.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT one_pos)
      Ioc_subset_Icc_self))).eventually (hO.mem_nhds ⟨squareCentre, ⟨squareCentre_mem, ?_⟩,
        hgp.trans (markedArc_zero Δ f).symm⟩)
    show (1 / 2 : ℝ) < 1 / 2 + (b₂ - b₁) / 2
    linarith
  refine ⟨a, ha, eventually_isLegSquare Δ f hd ?_ (fun z hz hz0 => ?_) ⟨2, by norm_num⟩
    ((hleg.and_eventually hnear).mono ?_)⟩
  · rw [← hgp, Function.comp_apply]
    simpa using congrArg g (hbox 0 0)
  · have him : z.im ≠ 0 := fun h => hz0 (Complex.ext (by simpa [h] using hz) h)
    have hre : z.re ≠ 0 := fun h => him (by simpa [h] using hz.symm)
    have hb0 : 0 < b₂ - b₁ := sub_pos.2 hb
    refine (hsk ⟨a * (2 * z.re), (b₂ - b₁) * z.im⟩ (fun h => mul_ne_zero hb0.ne' him
      (congrArg Complex.im h)) fun w hw => haW w hw ⟨2 * z.re, (b₂ - b₁) * z.im⟩
        (mul_ne_zero two_ne_zero hre) (mul_ne_zero hb0.ne' him) ?_).frequently.mono fun r hr => by
          rwa [Function.comp_apply, hbox]
    rw [mem_singleton_iff, abs_mul, abs_mul, hz, abs_of_pos hb0, abs_two,
      mul_div_mul_right _ _ (abs_ne_zero.2 him)]
  · rintro t ⟨⟨z, hz, e⟩, z', hz', e'⟩
    have hrim : rim (5 / 8) = squareCentre + ⟨0, 1 / 2⟩ := by
      rw [rim_quarter 2 (by norm_num)]
      show (⟨3 - 4 * (5 / 8), 1⟩ : ℂ) = _
      apply Complex.ext <;> norm_num [squareCentre]
    have hzs : z ∈ unitSquare := isPiece_unitSquare.convex.segment_subset
      (openUnitSquare_subset squareCentre_mem) (by constructor <;> constructor <;> norm_num) hz
    obtain rfl := hg.injOn hzs (openUnitSquare_subset hz'.1) (e.trans e'.symm)
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have hb0 : 0 < b₂ - b₁ := sub_pos.2 hb
    have hline : AffineMap.lineMap squareCentre (⟨1 / 2, 1⟩ : ℂ) s =
        squareCentre + s • ⟨0, 1 / 2⟩ := by
      rw [AffineMap.lineMap_apply_module', add_comm]
      congr 2
      apply Complex.ext <;> norm_num [squareCentre]
    have hsb : s ≤ b₂ - b₁ := by
      have h2 : (AffineMap.lineMap squareCentre (⟨1 / 2, 1⟩ : ℂ) s).im < _ := hz'.2
      rw [hline, Complex.add_im, Complex.smul_im, smul_eq_mul] at h2
      linarith
    refine ⟨AffineMap.lineMap squareCentre (rim (5 / 8)) (s / (b₂ - b₁)), ?_, ?_⟩
    · rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨div_nonneg hs.1 hb0.le, (div_le_one hb0).2 hsb⟩
    · rw [← e, hline, Function.comp_apply, AffineMap.lineMap_apply_module', hrim,
        add_sub_cancel_left, add_comm _ squareCentre, hbox,
        show (⟨a * (2 * 0), (b₂ - b₁) * (1 / 2)⟩ : ℂ) = (b₂ - b₁) • ⟨0, 1 / 2⟩ by
          apply Complex.ext <;> simp, smul_smul, div_mul_cancel₀ _ hb0.ne']

/-- **Every neighbourhood of a marked point holds a disc** in which the edge from the marked point
runs straight up. -/
theorem exists_disc_leg_up [T2Space S] (Δ : CellDecomposition σ M base) (f : Φ) {O : Set S}
    (hO : O ∈ 𝓝 (Δ.point (M.vert (base.1 f)))) :
    ∃ g, IsEmbeddedDisc σ univ g ∧ g squareCentre = Δ.point (M.vert (base.1 f)) ∧
      MapsTo g unitSquare O ∧ ∃ q ∈ Ioo (0 : ℝ) (1 / 2), ∀ r ∈ Icc (0 : ℝ) 1,
        markedArc Δ f (q * r) = g (AffineMap.lineMap squareCentre ⟨1 / 2, 1⟩ r) := by
  obtain ⟨h, time, place, τ, q, H, hO⟩ := exists_isLegSquare Δ f hO
  set d : ℂ := (rim τ - squareCentre) / ⟨0, 1 / 2⟩ with hd
  set A := scaledMap squareCentre (LinearMap.mulLeft ℝ d) (1 / 2) with hAdef
  have hA : ∀ z, A (squareCentre + z) = squareCentre + (1 / 2 : ℝ) • (d * z) :=
    scaledMap_apply _ _ _
  have hτI := Ioo_subset_Icc_self (mem_Ioo_of_side H.leg_time)
  have hi : (⟨0, 1 / 2⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hd0 : d ≠ 0 := div_ne_zero (sub_ne_zero.2 fun h => (rim_mem hτI).2 (h ▸ squareCentre_mem)) hi
  have hdet : 0 < LinearMap.det A.linear := by
    have h1 : A.linear = (1 / 2 : ℝ) • LinearMap.mulLeft ℝ d := by simp [hAdef, scaledMap]
    have h2 : 0 < LinearMap.det (LinearMap.mulLeft ℝ d) := by
      simpa [similarity] using det_similarity_linear_pos hd0 0
    rw [h1, LinearMap.det_smul]
    positivity
  have hnorm : ∀ z ∈ unitSquare, ‖z - squareCentre‖ ≤ 1 := fun z ⟨⟨a, b⟩, c, e⟩ => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |(z - squareCentre).re| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> simp [squareCentre] <;> linarith
    have h2 : |(z - squareCentre).im| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> simp [squareCentre] <;> linarith
    linarith
  have hmaps : MapsTo A unitSquare (Metric.ball squareCentre 2) := fun z hz => by
    have h1 := hnorm _ (rim_mem hτI).1
    have h2 := hnorm z hz
    have h3 : ‖d‖ * (1 / 2) ≤ 1 := by
      have : ‖(⟨0, 1 / 2⟩ : ℂ)‖ = 1 / 2 := by
        rw [show (⟨0, 1 / 2⟩ : ℂ) = (1 / 2 : ℝ) • Complex.I by apply Complex.ext <;> simp,
          norm_smul, Complex.norm_I]
        norm_num
      rw [← this, ← norm_mul, hd, div_mul_cancel₀ _ hi]
      exact h1
    obtain ⟨w, rfl⟩ : ∃ w, z = squareCentre + w := ⟨z - squareCentre, by ring⟩
    rw [add_sub_cancel_left] at h2
    rw [Metric.mem_ball, dist_eq_norm, hA, add_sub_cancel_left, norm_smul, norm_mul,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_nonneg d, norm_nonneg w]
  refine ⟨h ∘ A, H.disc_comp A hdet hmaps, ?_, fun z hz => hO (Metric.ball_subset_closedBall
    (hmaps hz)), q * (1 / 2), ⟨by linarith [H.leg_place.1], by linarith [H.leg_place.2,
      H.leg_place.1]⟩, fun r hr => ?_⟩
  · rw [← H.centre, Function.comp_apply]
    simpa using congrArg h (hA 0)
  · rw [mul_assoc, H.leg (1 / 2 * r) ⟨by linarith [hr.1], by linarith [hr.2]⟩, Function.comp_apply,
      AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', add_comm _ squareCentre,
      add_comm _ squareCentre, hA, mul_smul_comm,
      show (⟨1 / 2, 1⟩ : ℂ) - squareCentre = ⟨0, 1 / 2⟩ by
        apply Complex.ext <;> norm_num [squareCentre], hd, div_mul_cancel₀ _ hi, smul_smul]

/-- In a disc round a marked point in which a graph has, near the centre, points straight above it
only, the edge from the marked point starts straight up. -/
theorem IsMarkedGraph.eventually_mem_leg {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [RightRigidCategory C] {I : Type w} {P : Set S} {v : I → ℝ → S} {V : I → C}
    {U : Set S} {G : ColouredGraph C σ U} (hG : IsMarkedGraph P v V G.toGraphData) {i : I}
    {g : ℂ → S} {U' : Set S} (hg : IsEmbeddedDisc σ U' g) (hgi : g squareCentre = v i 0) {K : Set ℂ}
    (hK : IsClosed K) (hKs : K ⊆ unitSquare) (hcK : squareCentre ∉ K)
    (hs : G.support ∩ g '' unitSquare ⊆ g '' (segment ℝ squareCentre ⟨1 / 2, 1⟩ ∪ K)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), v i t ∈ g '' segment ℝ squareCentre ⟨1 / 2, 1⟩ := by
  obtain ⟨-, e, -, -, -, -, ε, hε, ψ, -, -, hψc, hψI, hψ⟩ := hG.leg i
  have hc : ContinuousOn (v i) (Icc 0 ε) :=
    ((continuousOn_graph_edge G e).comp hψc hψI).congr fun t ht => (hψ t ht).symm
  have ht : Tendsto (v i) (𝓝[>] 0) (𝓝 (v i 0)) :=
    (hc 0 ⟨le_rfl, hε.1.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioc_mem_nhdsGT hε.1) Ioc_subset_Icc_self))
  have hO : IsOpen (g '' (openUnitSquare ∩ Kᶜ)) :=
    isOpen_image_disc hg (isOpen_openUnitSquare.inter hK.isOpen_compl) inter_subset_left
  filter_upwards [ht (hO.mem_nhds (hgi ▸ mem_image_of_mem g ⟨squareCentre_mem, hcK⟩)),
    Ioc_mem_nhdsGT hε.1] with t ⟨z, hz, hzt⟩ htε
  have hzs := openUnitSquare_subset hz.1
  have hG' : v i t ∈ G.support := hψ t (Ioc_subset_Icc_self htε) ▸
    edge_mem_support _ e (hψI (Ioc_subset_Icc_self htε))
  obtain ⟨z', h | h, e'⟩ := hs ⟨hG', z, hzs, hzt⟩
  · exact ⟨z', h, e'⟩
  · exact absurd (hg.injOn hzs (hKs h) (hzt.trans e'.symm) ▸ h) hz.2

end BordismPresentation.StringNets
