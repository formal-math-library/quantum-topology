import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Discs
import Canon.Lemmas.BordismPresentation.StringNet.Value.Straight

/-!
# Heights at which a graph crosses the bands

In the coordinates of the two cones at an edge the top of a band is a line at the height `η` and
the bottom the same line of the reversed dart.  For all small heights a graph off the corners
misses the ends of the bands and crosses their tops straight, off its vertices, so that it passes
there from the band into the shrunk polygon.

## Main definitions and results

* `BordismPresentation.StringNets.sideLinePoint`, `topPoint`, `lowPoint`: the points over a line.
* `BordismPresentation.StringNets.IsFaceClearAt`, `IsClearAt`, `eventually_isClearAt`: the good
  heights.
* `BordismPresentation.StringNets.IsFaceClearAt.sides`: the graph near the top of a band.
-/

namespace BordismPresentation.StringNets

open CategoryTheory Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base) {η : ℝ}

/-- The point of the line of a dart at the abscissa `u` on the rim of the square of the polygon
shrunk by `η` on its left. -/
noncomputable def sideLinePoint (base : {b : F → D // ∀ f, M.face (b f) = f}) (η : ℝ) (d : D)
    (u : ℝ) : ℂ :=
  rim (sideStart base d + sideDuration base d * ((u - η) / (1 - 2 * η)))

/-- The point at the abscissa `u` on the top of the square of a band. -/
noncomputable def topPoint (η u : ℝ) : ℂ :=
  ⟨(u - 2 * η) / (1 - 4 * η), 1⟩

/-- The point at the abscissa `u` of the reversed dart on the bottom of the square of a band. -/
noncomputable def lowPoint (η u : ℝ) : ℂ :=
  ⟨1, 1⟩ - topPoint η u

/-- The side of a dart among those of a polygon. -/
theorem sideStart_get {f : F} {d : D} (j : Fin (_root_.StringNet.walk M (base.1 f)).length)
    (hj : (_root_.StringNet.walk M (base.1 f)).get j = d) :
    sideStart base d = (j : ℝ) / (_root_.StringNet.walk M (base.1 f)).length ∧
      sideDuration base d = 1 / (_root_.StringNet.walk M (base.1 f)).length := by
  have hf : M.face d = f := hj ▸ face_side f j
  subst hf
  have e : sideIndex base d = j := side_injective _ ((get_sideIndex d).trans hj.symm)
  exact ⟨by rw [sideStart, e], rfl⟩

/-- The times of a side. -/
theorem side_range (d : D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sideStart base d + sideDuration base d * s ∈ Icc (0 : ℝ) 1 := by
  rw [show sideStart base d + sideDuration base d * s = ((sideIndex base d : ℝ) + s) /
    (_root_.StringNet.walk M (base.1 (M.face d))).length by rw [sideStart, sideDuration]; ring]
  exact side_time_mem _ hs

/-- On the rim a polygon runs along the arc of the side. -/
theorem cell_side (d : D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Δ.cell (M.face d) (rim (sideStart base d + sideDuration base d * s)) = Δ.arc d s := by
  rw [show sideStart base d + sideDuration base d * s = ((sideIndex base d : ℝ) + s) /
    (_root_.StringNet.walk M (base.1 (M.face d))).length by rw [sideStart, sideDuration]; ring,
    Δ.cell_rim _ _ s hs, get_sideIndex]

/-- The upper half of a kite is made of the rims of the shrunk polygons on the left. -/
theorem edgeKite_eq_faceDisc (d : D) {v : ℝ} (hv : 0 ≤ v) (u : ℝ) :
    edgeKite Δ d ⟨u, v⟩ = faceDisc Δ v (M.face d) (sideLinePoint base v d u) := by
  rw [edgeKite, edgeMap, if_pos hv, faceDisc, Function.comp_apply, AffineMap.homothety_apply,
    vsub_eq_sub, vadd_eq_add, add_comm _ squareCentre, rimCone, coneTime, sideLinePoint, sideStart,
    sideDuration]
  congr 5
  ring

/-- The line of the reversed dart is the other line. -/
theorem edgeKite_flip (d : D) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 4)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    edgeKite Δ (M.flip d) ⟨u, v⟩ = edgeKite Δ d ⟨1 - u, -v⟩ := by
  rcases hv.1.eq_or_lt with rfl | h0
  · have hz : ∀ x : ℝ, (⟨x, 0⟩ : ℂ) = (x : ℂ) := fun x => Complex.ext (by simp) (by simp)
    rw [neg_zero, hz, hz, edgeKite, edgeKite, edgeMap_real Δ (get_sideIndex _) hu,
      edgeMap_real Δ (get_sideIndex _) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      Δ.arc_flip d u hu]
  · rw [← faceDisc_rim Δ ⟨h0, hv.2⟩ (M.flip d) u, ← faceDisc_rim_flip Δ ⟨h0, hv.2⟩ d (1 - u),
      sub_sub_cancel]

/-- The top of the square goes to the line above the interval. -/
theorem bandAffine_topPoint (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (u : ℝ) :
    bandAffine η (topPoint η u) = ⟨u, η⟩ := by
  rw [bandAffine_apply]
  apply Complex.ext <;> simp [topPoint]
  · rw [mul_div_cancel₀ _ (by linarith [hη.2])]
    ring
  · ring

/-- The bottom of the square goes to the line below the interval, read backwards. -/
theorem bandAffine_lowPoint (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (u : ℝ) :
    bandAffine η (lowPoint η u) = ⟨1 - u, -η⟩ := by
  rw [bandAffine_apply]
  apply Complex.ext <;> simp [lowPoint, topPoint]
  rw [mul_sub, mul_div_cancel₀ _ (by linarith [hη.2])]
  ring

/-- The top of a band is the line of its dart. -/
theorem bandDisc_topPoint (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) (u : ℝ) :
    bandDisc Δ η d (topPoint η u) = edgeKite Δ d ⟨u, η⟩ := by
  rw [bandDisc, Function.comp_apply, bandAffine_topPoint hη]

/-- The bottom of a band is the line of the reversed dart. -/
theorem bandDisc_lowPoint (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    bandDisc Δ η d (lowPoint η u) = edgeKite Δ (M.flip d) ⟨u, η⟩ := by
  rw [bandDisc, Function.comp_apply, bandAffine_lowPoint hη,
    edgeKite_flip Δ d ⟨hη.1.le, hη.2⟩ hu]

/-- The rim of a shrunk polygon along a side is the line of the dart of the side. -/
theorem faceDisc_sidePoint (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) (u : ℝ) :
    faceDisc Δ η (M.face d) (sideLinePoint base η d u) = edgeKite Δ d ⟨u, η⟩ :=
  faceDisc_rim Δ hη d u

/-- A band of the reversed dart is the band turned by a half turn. -/
theorem bandDisc_flip (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) {w : ℂ} (hw : w ∈ unitSquare) :
    bandDisc Δ η (M.flip d) w = bandDisc Δ η d (⟨1, 1⟩ - w) := by
  obtain ⟨⟨a, b⟩, c, c'⟩ := hw
  obtain ⟨h0, h1⟩ := hη
  have e : ∀ x : ℝ, (1 : ℝ) - (2 * η + (1 - 4 * η) * x) = 2 * η + (1 - 4 * η) * (1 - x) :=
    fun x => by ring
  simp only [bandDisc, Function.comp_apply, bandAffine_apply, Complex.sub_re, Complex.sub_im]
  rcases le_total (1 / 2) w.im with hi | hi
  · rw [edgeKite_flip Δ d ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩, e,
      show -(η * (2 * w.im - 1)) = η * (2 * (1 - w.im) - 1) by ring]
  · have := edgeKite_flip Δ (M.flip d) (u := 2 * η + (1 - 4 * η) * (1 - w.re))
      (v := η * (2 * (1 - w.im) - 1)) ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    rw [M.flip_flip, e, sub_sub_cancel,
      show -(η * (2 * (1 - w.im) - 1)) = η * (2 * w.im - 1) by ring] at this
    exact this.symm

/-- The two darts of an edge have the same band. -/
theorem image_bandDisc_flip (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) :
    bandDisc Δ η (M.flip d) '' unitSquare = bandDisc Δ η d '' unitSquare := by
  have hm : ∀ w ∈ unitSquare, (⟨1, 1⟩ - w : ℂ) ∈ unitSquare := fun w hw => by
    obtain ⟨⟨a, b⟩, c, c'⟩ := hw
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨w, hw, rfl⟩
  · exact ⟨_, hm w hw, (bandDisc_flip Δ hη d hw).symm⟩
  · exact ⟨_, hm w hw, by rw [bandDisc_flip Δ hη d (hm w hw), sub_sub_cancel]⟩

/-- Above the line the kite is inside the shrunk polygon on the left. -/
theorem edgeKite_mem_faceDisc (hη : 0 ≤ η) (d : D) {z : ℂ} (hz : z ∈ edgeRhombus)
    (h : η < z.im) : edgeKite Δ d z ∈ faceDisc Δ η (M.face d) '' openUnitSquare := by
  obtain ⟨h1, h2⟩ := hz
  rw [abs_of_pos (hη.trans_lt h)] at h1 h2
  rw [show z = ⟨z.re, z.im⟩ from rfl, edgeKite_eq_faceDisc Δ d (hη.trans h.le)]
  have hm : sideLinePoint base z.im d z.re ∈ unitSquare := (rim_mem (side_range d
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩)).1
  refine ⟨AffineMap.homothety squareCentre ((1 - 2 * z.im) / (1 - 2 * η)) (sideLinePoint base z.im d
    z.re), homothety_mem_openUnitSquare ⟨div_nonneg (by linarith) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith)⟩ hm, ?_⟩
  simp only [faceDisc, Function.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  congr 1
  rw [add_sub_cancel_right, smul_smul, mul_div_cancel₀ _ (by linarith)]

/-- Between the lines the kite is off the shrunk polygons. -/
theorem edgeKite_notMem_faceDisc (hη : η < 1 / 2) (d : D) {z : ℂ} (hz : z ∈ edgeRhombus)
    (h0 : 0 < z.im) (h : z.im < η) (f : F) :
    edgeKite Δ d z ∉ faceDisc Δ η f '' unitSquare := by
  obtain ⟨h1, h2⟩ := hz
  rw [abs_of_pos h0] at h1 h2
  rintro ⟨w, hw, he⟩
  rw [show z = ⟨z.re, z.im⟩ from rfl, edgeKite_eq_faceDisc Δ d h0.le] at he
  have ht := rim_mem (side_range (base := base) d
    (show (z.re - z.im) / (1 - 2 * z.im) ∈ Icc (0 : ℝ) 1 from
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩))
  change sideLinePoint base z.im d z.re ∈ unitSquare \ openUnitSquare at ht
  simp only [faceDisc, Function.comp_apply] at he
  have hA := homothety_mem_openUnitSquare (r := 1 - 2 * η) ⟨by linarith, by linarith⟩ hw
  have hB := homothety_mem_openUnitSquare (r := 1 - 2 * z.im) ⟨by linarith, by linarith⟩ ht.1
  obtain rfl : f = M.face d := by
    by_contra hne
    exact Δ.cell_disjoint _ _ hne _ hA _ hB he
  replace he := Δ.cell_injOn _ hA hB he
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_left_inj] at he
  refine ht.2 ?_
  have hmem := homothety_mem_openUnitSquare (r := (1 - 2 * η) / (1 - 2 * z.im))
    ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩ hw
  convert hmem using 1
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, div_eq_inv_mul, ← smul_smul, he,
    smul_smul, inv_mul_cancel₀ (by linarith), one_smul, sub_add_cancel]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- At the height `η` the graph crosses the tops of the bands straight, off its vertices, and meets
the rims of the shrunk polygons there alone. -/
structure IsFaceClearAt (G : GraphData C S) (η : ℝ) : Prop where
  mem : η ∈ Ioo (0 : ℝ) (1 / 4)
  gap : ∀ d, ∀ u ∈ Icc η (2 * η) ∪ Icc (1 - 2 * η) (1 - η), edgeKite Δ d ⟨u, η⟩ ∉ G.support
  vertex_ne : ∀ d, ∀ u ∈ Icc η (1 - η), ∀ v, G.vertex v ≠ edgeKite Δ d ⟨u, η⟩
  cross : ∀ d, ∀ u ∈ Ioo (2 * η) (1 - 2 * η), ∀ e, ∀ τ ∈ Ioo (0 : ℝ) 1,
    G.edge e τ = edgeKite Δ d ⟨u, η⟩ → ∃ q : ℂ, q.im ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), G.edge e (τ + s) = edgeKite Δ d (⟨u, η⟩ + s • q)

/-- At the height `η` the graph also misses the ends of the bands. -/
structure IsClearAt (G : GraphData C S) (η : ℝ) : Prop extends IsFaceClearAt Δ G η where
  side : ∀ d, ∀ v ∈ Icc (-η) η,
    edgeKite Δ d ⟨2 * η, v⟩ ∉ G.support ∧ edgeKite Δ d ⟨1 - 2 * η, v⟩ ∉ G.support

variable [T2Space S] {G : ColouredGraph C σ (range Δ.point)ᶜ}

/-- Near the corners the polygons carry nothing of the graph. -/
theorem exists_gap (G : ColouredGraph C σ (range Δ.point)ᶜ) :
    ∃ ρ > (0 : ℝ), ∀ d, ∀ v ∈ Ico (0 : ℝ) ρ, ∀ s ∈ Icc (0 : ℝ) 1, s < ρ ∨ 1 - ρ < s →
      faceDisc Δ v (M.face d) (rim (sideStart base d + sideDuration base d * s)) ∉ G.support := by
  have hcorner : ∀ d, ∀ x : ℝ, x = 0 ∨ x = 1 → Δ.arc d x ∉ G.support := fun d x hx hmem => by
    refine (disjoint_support_of_compl G).le_bot ⟨hmem, ?_⟩
    rcases hx with rfl | rfl
    · exact ⟨_, (Δ.arc_zero d).symm⟩
    · refine ⟨M.vert (M.flip d), ?_⟩
      rw [← Δ.arc_zero, Δ.arc_flip d 0 ⟨le_rfl, zero_le_one⟩, sub_zero]
  let g : D → ℝ × ℝ → ℂ := fun d p => AffineMap.homothety squareCentre (1 - 2 * p.1)
    (rim (sideStart base d + sideDuration base d * p.2))
  have hg : ∀ d, Continuous (g d) := fun d => by
    simp only [g, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    have := continuous_rim
    fun_prop
  have key : ∀ d : D, ∀ x : ℝ, x = 0 ∨ x = 1 → ∀ᶠ p in 𝓝 ((0, x) : ℝ × ℝ),
      g d p ∈ unitSquare → Δ.cell (M.face d) (g d p) ∉ G.support := fun d x hx => by
    have hK : IsClosed (unitSquare ∩ Δ.cell (M.face d) ⁻¹' G.support) :=
      (continuousOn_cell Δ _).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed
        (isClosed_support G)
    have h0 : g d (0, x) ∉ unitSquare ∩ Δ.cell (M.face d) ⁻¹' G.support := fun hmem => by
      refine hcorner d x hx ?_
      have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num
      have e : g d (0, x) = rim (sideStart base d + sideDuration base d * x) := by simp [g]
      have hc : Δ.cell (M.face d) (g d (0, x)) ∈ G.support := hmem.2
      rwa [e, cell_side Δ d hx'] at hc
    filter_upwards [(hg d).continuousAt (hK.isOpen_compl.mem_nhds h0)] with p hp hp' hp''
    exact hp ⟨hp', hp''⟩
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > (0 : ℝ), ∀ p : ℝ × ℝ, ∀ d,
      (dist p (0, 0) < ρ ∨ dist p (0, 1) < ρ) →
        g d p ∈ unitSquare → Δ.cell (M.face d) (g d p) ∉ G.support := by
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1
      (eventually_all.2 fun d => key d 0 (.inl rfl))
    obtain ⟨r', hr', h2⟩ := Metric.eventually_nhds_iff.1
      (eventually_all.2 fun d => key d 1 (.inr rfl))
    exact ⟨min r r', lt_min hr hr', fun p d h => h.elim
      (fun h => h1 (h.trans_le (min_le_left _ _)) d)
      (fun h => h2 (h.trans_le (min_le_right _ _)) d)⟩
  refine ⟨min ρ (1 / 4), lt_min hρ (by norm_num), fun d v hv s hs h => ?_⟩
  have hv4 : v < 1 / 4 := hv.2.trans_le (min_le_right _ _)
  have hrim : rim (sideStart base d + sideDuration base d * s) ∈ unitSquare :=
    (rim_mem (side_range d hs)).1
  refine hball (v, s) d ?_ ?_
  · have hvρ := hv.2.trans_le (min_le_left _ _)
    rcases h with h | h
    · refine .inl ?_
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg hv.1, abs_of_nonneg hs.1]
      exact ⟨hvρ, h.trans_le (min_le_left _ _)⟩
    · refine .inr ?_
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg hv.1,
        abs_of_nonpos (sub_nonpos.2 hs.2)]
      exact ⟨hvρ, by linarith [min_le_left ρ (1 / 4 : ℝ)]⟩
  · rcases hv.1.eq_or_lt with rfl | h0
    · simpa [g] using hrim
    · exact openUnitSquare_subset
        (homothety_mem_openUnitSquare ⟨by linarith, by linarith⟩ hrim)

/-- Over the middle of the edges a graph crosses the lines at all small heights straight, off its
vertices. -/
theorem eventually_cross {U : Set S} (G : ColouredGraph C σ U) {η₁ : ℝ}
    (hη₁ : η₁ ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, ∀ u ∈ Ioo (2 * η₁) (1 - 2 * η₁),
      (∀ v, G.vertex v ≠ edgeKite Δ d ⟨u, η⟩) ∧ ∀ e, ∀ τ ∈ Ioo (0 : ℝ) 1,
        G.edge e τ = edgeKite Δ d ⟨u, η⟩ → ∃ q : ℂ, q.im ≠ 0 ∧
          ∀ᶠ s in 𝓝 (0 : ℝ), G.edge e (τ + s) = edgeKite Δ d (⟨u, η⟩ + s • q) := by
  choose T hT using fun d => exists_isCuts G (isEmbeddedDisc_bandDisc Δ hη₁ d)
  have hlevels : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, ∀ b ∈ badPoints G.toGraphData (bandDisc Δ η₁ d) (T d),
      η₁ * (2 * b.im - 1) ≠ η := eventually_all.2 fun d =>
    (eventually_all_finite (finite_badPoints (isEmbeddedDisc_bandDisc Δ hη₁ d).injOn (T d))).2
      fun b _ => by
      rcases eq_or_ne (η₁ * (2 * b.im - 1)) 0 with e | e
      · filter_upwards [self_mem_nhdsWithin] with η hη
        rw [e]
        exact (mem_Ioi.1 hη).ne
      · exact ((eventually_ne_nhds e.symm).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm
  filter_upwards [hlevels, Ioo_mem_nhdsGT hη₁.1] with η hlev hη d u hu
  -- the point in the coordinates of the great band
  obtain ⟨z, hz, hze⟩ : ∃ z ∈ openUnitSquare, bandAffine η₁ z = ⟨u, η⟩ := by
    have hd' : 0 < 1 - 4 * η₁ := by linarith [hη₁.2]
    have hq : η / η₁ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hη.1 hη₁.1, (div_lt_one hη₁.1).2 hη.2⟩
    refine ⟨⟨(u - 2 * η₁) / (1 - 4 * η₁), (1 + η / η₁) / 2⟩, ⟨⟨div_pos (by linarith [hu.1]) hd',
      (div_lt_one hd').2 (by linarith [hu.2])⟩, ?_, ?_⟩, ?_⟩
    · show 0 < (1 + η / η₁) / 2
      linarith [hq.1]
    · show (1 + η / η₁) / 2 < 1
      linarith [hq.2]
    · rw [bandAffine_apply]
      apply Complex.ext <;> simp
      · rw [mul_div_cancel₀ _ hd'.ne']
        ring
      · have := mul_div_cancel₀ η hη₁.1.ne'
        linear_combination this
  have hzB : z ∉ badPoints G.toGraphData (bandDisc Δ η₁ d) (T d) := fun hzB => hlev d z hzB (by
    simpa [bandAffine_apply] using congrArg Complex.im hze)
  refine ⟨fun w hw => hzB ⟨openUnitSquare_subset hz, .inl ⟨w, ?_⟩⟩, fun e τ hτ he => ?_⟩
  · rw [hw, bandDisc, Function.comp_apply, hze]
  have hzh : G.edge e τ = bandDisc Δ η₁ d z := by rw [he, bandDisc, Function.comp_apply, hze]
  obtain ⟨a, c, hac, hτac, p, q, -, hpz, hpq⟩ := exists_stretch_through G
    (isEmbeddedDisc_bandDisc Δ hη₁ d) (hT d) hz hzB (Ioo_subset_Icc_self hτ) hzh
  have hq : q.im ≠ 0 := fun e0 => by
    have ha : p + a • q ∈ badPoints G.toGraphData (bandDisc Δ η₁ d) (T d) :=
      ⟨(hpq a (left_mem_Icc.2 hac.2.2.1.le)).1,
        .inr (mem_iUnion.2 ⟨e, a, hac.1, (hpq a (left_mem_Icc.2 hac.2.2.1.le)).2⟩)⟩
    refine hlev d _ ha ?_
    have : (p + a • q).im = z.im := by simp [← hpz, e0]
    rw [this]
    simpa [bandAffine_apply] using congrArg Complex.im hze
  refine ⟨⟨(1 - 4 * η₁) * q.re, 2 * η₁ * q.im⟩,
    mul_ne_zero (mul_ne_zero two_ne_zero hη₁.1.ne') hq, ?_⟩
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), τ + s ∈ Ioo a c :=
    ((continuous_const.add continuous_id).tendsto' (0 : ℝ) τ (by simp)).eventually
      (Ioo_mem_nhds hτac.1 hτac.2)
  filter_upwards [hev] with s hs
  rw [(hpq _ (Ioo_subset_Icc_self hs)).2, bandDisc, Function.comp_apply, ← hze]
  congr 1
  rw [bandAffine_apply, bandAffine_apply, ← hpz]
  apply Complex.ext <;> simp <;> ring

/-- The upper half of every kite carries nothing of the graph near its ends. -/
theorem exists_kite_gap (G : ColouredGraph C σ (range Δ.point)ᶜ) :
    ∃ η₁ ∈ Ioo (0 : ℝ) (1 / 8), ∀ d, ∀ v ∈ Icc (0 : ℝ) η₁,
      ∀ u, u ∈ Icc v (2 * η₁) ∪ Icc (1 - 2 * η₁) (1 - v) → edgeKite Δ d ⟨u, v⟩ ∉ G.support := by
  obtain ⟨ρ, hρ, hgap⟩ := exists_gap Δ G
  have h1 : min (ρ / 8) (1 / 16) ≤ ρ / 8 := min_le_left _ _
  have h2 : min (ρ / 8) (1 / 16) ≤ 1 / 16 := min_le_right _ _
  refine ⟨min (ρ / 8) (1 / 16), ⟨lt_min (by linarith) (by norm_num), by linarith⟩,
    fun d v hv u hu => ?_⟩
  generalize min (ρ / 8) (1 / 16) = η₁ at h1 h2 hv hu
  rw [edgeKite_eq_faceDisc Δ d hv.1]
  have hden : 0 < 1 - 2 * v := by linarith [hv.2]
  refine hgap d v ⟨hv.1, by linarith [hv.2]⟩ _ ?_ ?_
  · rcases hu with hu | hu <;>
      exact ⟨div_nonneg (by linarith [hu.1, hv.2]) hden.le,
        (div_le_one hden).2 (by linarith [hu.2, hv.2])⟩
  · rcases hu with hu | hu
    · exact .inl ((div_lt_iff₀ hden).2 (by nlinarith [hu.2, hv.1, hv.2]))
    · exact .inr ((lt_div_iff₀ hden).2 (by nlinarith [hu.1, hv.1, hv.2]))

/-- **All small heights are good.** -/
theorem eventually_isClearAt (G : ColouredGraph C σ (range Δ.point)ᶜ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsClearAt Δ G.toGraphData η := by
  obtain ⟨η₁, hη₁, hnear⟩ := exists_kite_gap Δ G
  filter_upwards [eventually_cross Δ G ⟨hη₁.1, by linarith [hη₁.2]⟩, Ioo_mem_nhdsGT hη₁.1]
    with η hcross hη
  have hη' : η ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hη.1, by linarith [hη.2, hη₁.2]⟩
  have hmid : ∀ d, ∀ u ∈ Icc η (1 - η), edgeKite Δ d ⟨u, η⟩ ∈ G.support →
      u ∈ Ioo (2 * η₁) (1 - 2 * η₁) := by
    intro d u hu hs
    refine ⟨?_, ?_⟩ <;> by_contra hc <;> refine hnear d η ⟨hη.1.le, hη.2.le⟩ u ?_ hs
    · exact .inl ⟨hu.1, not_lt.1 hc⟩
    · exact .inr ⟨not_lt.1 hc, hu.2⟩
  refine ⟨⟨hη', fun d u hu => hnear d η ⟨hη.1.le, hη.2.le⟩ u ?_, fun d u hu w hw => ?_,
    fun d u hu e τ hτ he => ?_⟩, fun d v hv => ?_⟩
  · rcases hu with hu | hu
    · exact .inl ⟨hu.1, hu.2.trans (by linarith [hη.2])⟩
    · exact .inr ⟨le_trans (by linarith [hη.2]) hu.1, hu.2⟩
  · exact (hcross d u (hmid d u hu (hw ▸ .inl (mem_range_self w)))).1 w hw
  · exact (hcross d u (hmid d u ⟨by linarith [hu.1, hη.1], by linarith [hu.2, hη.1]⟩
      (he ▸ .inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, rfl⟩)))).2 e τ hτ he
  · rcases le_total 0 v with h0 | h0
    · exact ⟨hnear d v ⟨h0, hv.2.trans hη.2.le⟩ _
          (.inl ⟨by linarith [hv.2, hη.1], by linarith [hη.2]⟩),
        hnear d v ⟨h0, hv.2.trans hη.2.le⟩ _
          (.inr ⟨by linarith [hη.2], by linarith [hv.2, hη.1]⟩)⟩
    · have hv' : -v ∈ Ico (0 : ℝ) (1 / 4) :=
        ⟨by linarith, by linarith [hv.1, hη'.2]⟩
      have e₁ := edgeKite_flip Δ d hv' (u := 1 - 2 * η) ⟨by linarith [hη'.2], by linarith [hη.1]⟩
      have e₂ := edgeKite_flip Δ d hv' (u := 2 * η) ⟨by linarith [hη.1], by linarith [hη'.2]⟩
      rw [sub_sub_cancel, neg_neg] at e₁
      rw [neg_neg] at e₂
      rw [← e₁, ← e₂]
      have hv'' : -v ∈ Icc (0 : ℝ) η₁ := ⟨hv'.1, by linarith [hv.1, hη.2]⟩
      exact ⟨hnear _ _ hv'' _ (.inr ⟨by linarith [hη.2], by linarith [hv.1, hη.1]⟩),
        hnear _ _ hv'' _ (.inl ⟨by linarith [hv.1, hη.1], by linarith [hη.2]⟩)⟩

variable {Δ}

omit [T2Space S] in
/-- **Near the top of a band the graph passes from the band into the polygon.** -/
theorem IsFaceClearAt.sides {U : Set S} {G : ColouredGraph C σ U}
    (H : IsFaceClearAt Δ G.toGraphData η) (d : D) {u : ℝ}
    (hu : u ∈ Ioo (2 * η) (1 - 2 * η)) {e : Fin G.numEdges} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (he : G.edge e τ = edgeKite Δ d ⟨u, η⟩) :
    ∃ m : ℝ, m ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] τ,
      0 < (t - τ) * m ∧ G.edge e t ∈ faceDisc Δ η (M.face d) '' openUnitSquare ∧
          G.edge e t ∉ bandDisc Δ η d '' unitSquare ∨
        (t - τ) * m < 0 ∧ G.edge e t ∈ bandDisc Δ η d '' openUnitSquare ∧
          G.edge e t ∉ faceDisc Δ η (M.face d) '' unitSquare := by
  obtain ⟨h0, h4⟩ := H.mem
  obtain ⟨q, hq, hev⟩ := H.cross d u hu e τ hτ he
  refine ⟨q.im, hq, ?_⟩
  have hto : Tendsto (fun t : ℝ => t - τ) (𝓝 τ) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' τ 0 (sub_self τ)
  have hpt : Tendsto (fun t : ℝ => (⟨u, η⟩ : ℂ) + (t - τ) • q) (𝓝 τ) (𝓝 ⟨u, η⟩) :=
    (Continuous.tendsto' (by fun_prop) τ _ (by simp))
  have hO : IsOpen {z : ℂ | z ∈ edgeRhombus ∧ z.re ∈ Ioo (2 * η) (1 - 2 * η) ∧ 0 < z.im} :=
    isOpen_edgeRhombus.inter ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im))
  have hz₀ : (⟨u, η⟩ : ℂ) ∈ {z : ℂ | z ∈ edgeRhombus ∧ z.re ∈ Ioo (2 * η) (1 - 2 * η) ∧
      0 < z.im} :=
    ⟨⟨by rw [abs_of_pos h0]; linarith [hu.1], by rw [abs_of_pos h0]; linarith [hu.2]⟩, hu, h0⟩
  filter_upwards [nhdsWithin_le_nhds (hto.eventually hev),
    nhdsWithin_le_nhds (hpt.eventually (hO.mem_nhds hz₀)), self_mem_nhdsWithin] with t ht hz htτ
  rw [add_sub_cancel] at ht
  obtain ⟨hzR, hzre, hzim⟩ := hz
  set z := (⟨u, η⟩ : ℂ) + (t - τ) • q with hzdef
  have hzi : z.im = η + (t - τ) * q.im := by simp [hzdef]
  rw [ht]
  rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 htτ) hq) with hlt | hgt
  · refine .inr ⟨hlt, ⟨⟨(z.re - 2 * η) / (1 - 4 * η), (z.im / η + 1) / 2⟩,
      ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩,
      edgeKite_notMem_faceDisc Δ (by linarith) d hzR hzim (by linarith) _⟩
    · exact div_pos (by linarith [hzre.1]) (by linarith)
    · exact (div_lt_one (by linarith)).2 (by linarith [hzre.2])
    · show 0 < (z.im / η + 1) / 2
      positivity
    · show (z.im / η + 1) / 2 < 1
      have : z.im / η < 1 := (div_lt_one h0).2 (by linarith)
      linarith
    · rw [bandDisc, Function.comp_apply, bandAffine_apply]
      have h1 : 1 - 4 * η ≠ 0 := by linarith
      congr 1
      apply Complex.ext <;> simp
      · rw [mul_div_cancel₀ _ h1]
        ring
      · field_simp
        ring
  · refine .inl ⟨hgt, edgeKite_mem_faceDisc Δ h0.le d hzR (by linarith), ?_⟩
    rintro ⟨w, hw, hwe⟩
    have := (isPlaneChart_edgeKite Δ d).injOn (bandAffine_mem H.mem hw) hzR hwe
    have him := congrArg Complex.im this
    rw [bandAffine_apply] at him
    simp only at him
    nlinarith [hw.2.2]

end BordismPresentation.StringNets
