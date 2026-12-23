import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryFan
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundarySide
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftEdge
import Canon.Lemmas.Analysis.HalfPolar

/-!
# The order of the corners at a marked point, in a box

In a box at a marked point the corners that follow a given corner lie at larger angles than any
graph over the radii inside the given corner. So turning about the point in the sense of
`Canon.TriangleGluing.NextCorner` is anticlockwise in the coordinates of the box.

## Main results

* `Canon.MarkedSurface.BoundaryBox.exists_halfPlaneChart`: the half plane squeezed into a box;
* `Canon.IdealTriangulation.transGen_or_transGen_of_vertex_eq`: two corners at a boundary point
  follow one another;
* `Canon.IdealTriangulation.exists_slope_gt_of_transGen`: the corner that follows lies above.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon

open Skein

namespace MarkedSurface.BoundaryBox

variable {S : MarkedSurface} {p : S.carrier} (B : BoundaryBox S p)

/-- The plane squeezed into the square of half side `1`. -/
private def squeeze (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.arctan (v 0) / 2, Real.arctan (v 1) / 2]

private lemma squeeze_mem {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) :
    squeeze v ∈ B.coord '' B.nbhd := by
  refine B.mem_image _ (div_nonneg (Real.arctan_nonneg.2 hv) two_pos.le) fun i => ?_
  have h := Real.arctan_mem_Ioo (v 0)
  have h' := Real.arctan_mem_Ioo (v 1)
  have := Real.pi_le_four
  fin_cases i <;> simp [squeeze, abs_le] <;> constructor <;>
    linarith [h.1, h.2, h'.1, h'.2]

private lemma squeeze_injective : Injective squeeze := fun v w h => by
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
  simp [squeeze] at h0 h1
  ext i
  fin_cases i
  exacts [h0, h1]

private lemma hasFDerivAt_squeeze (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ HasFDerivAt squeeze
      ((a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
        (b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1))
      v := by
  have e : squeeze = fun u => (Real.arctan (u 0) / 2) • EuclideanSpace.single (0 : Fin 2) 1 +
      (Real.arctan (u 1) / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext fun u => by
    ext i
    fin_cases i <;> simp [squeeze]
  have hp := fun i : Fin 2 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)
  refine ⟨1 / (1 + v 0 ^ 2) / 2, 1 / (1 + v 1 ^ 2) / 2, by positivity, by positivity, ?_⟩
  rw [e]
  have h₀ := ((Real.hasDerivAt_arctan (v 0)).div_const 2).comp_hasFDerivAt v (hp 0)
  have h₁ := ((Real.hasDerivAt_arctan (v 1)).div_const 2).comp_hasFDerivAt v (hp 1)
  exact (h₀.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (h₁.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

private lemma contDiff_squeeze : ContDiff ℝ ∞ squeeze := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simpa [squeeze] using
    ((Real.contDiff_arctan.comp (contDiff_piLp_apply 2)).div_const 2)

/-- The half plane squeezed into a box is a positive half plane chart at its point. -/
theorem exists_halfPlaneChart :
    ∃ ψ : EuclideanHalfSpace 2 → S.carrier, IsPositiveHalfPlaneChart S.orientation ψ ∧
      ψ (halfPlanePoint 0) = p ∧ ∀ q, ψ q ∈ B.nbhd ∧
        B.coord (ψ q) = !₂[Real.arctan (q.1 0) / 2, Real.arctan (q.1 1) / 2] := by
  set φ : EuclideanHalfSpace 2 → S.carrier := fun q => B.point (squeeze q.1)
  have hmem : ∀ q : EuclideanHalfSpace 2, φ q ∈ B.nbhd ∧ B.coord (φ q) = squeeze q.1 :=
    fun q => B.point_mem (B.squeeze_mem q.2)
  have hg : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun q : EuclideanHalfSpace 2 => squeeze q.1 := by
    refine contMDiff_iff.2 ⟨contDiff_squeeze.continuous.comp continuous_subtype_val,
      fun a b => ?_⟩
    simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    refine contDiff_squeeze.contDiffOn.congr fun x hx => ?_
    obtain ⟨q, rfl⟩ := hx
    simp only [Function.comp_apply, (𝓡∂ 2).left_inv]
    rfl
  have hφ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ :=
    B.contMDiffOn_point.comp_contMDiff hg fun q => B.squeeze_mem q.2
  have hinj : Injective φ := fun q q' e => Subtype.ext <| squeeze_injective <| by
    rw [← (hmem q).2, ← (hmem q').2, e]
  have hb : ∀ q : EuclideanHalfSpace 2, (𝓡∂ 2).IsBoundaryPoint q →
      (𝓡∂ 2).IsBoundaryPoint (φ q) := fun q hq => by
    refine (B.coord_zero_iff _ (hmem q).1).1 ?_
    rw [(hmem q).2]
    simp [squeeze, (isBoundaryPoint_halfPlane q).1 hq]
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  have hp0 : φ (halfPlanePoint 0) = p := by
    have e : squeeze (halfPlanePoint 0).1 = B.coord p := by
      rw [B.coord_self]
      ext i
      fin_cases i <;> simp [squeeze, halfPlanePoint]
    rw [show φ (halfPlanePoint 0) = B.point (squeeze (halfPlanePoint 0).1) from rfl, e,
      B.point_coord p B.mem_nbhd]
  refine ⟨φ, ⟨.of_continuous_injective_isOpenMap hφ.continuous hinj fun U hU =>
    isOpen_image_of_boundary hU hφ.continuous.continuousOn hinj.injOn fun x _ hx => hb x hx,
    hφ, fun q => ?_⟩, hp0, hmem⟩
  obtain ⟨a, b, ha, hb', hd⟩ := hasFDerivAt_squeeze q.1
  set L := (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    (b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hgd : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (fun q : EuclideanHalfSpace 2 => squeeze q.1) q L := by
    refine ⟨hg.continuous.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      mfld_simps]
    refine hd.hasFDerivWithinAt.congr' (fun x hx => ?_) ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := hx
    simp only [Function.comp_apply, (𝓡∂ 2).left_inv]
    rfl
  set D := differential (𝓡∂ 2) (𝓡∂ 2) φ q with hD
  have hDL : ∀ u, differential (𝓡∂ 2) (𝓡 2) B.coord (φ q) (D u) = L u := fun u => by
    have e : B.coord ∘ φ = fun q : EuclideanHalfSpace 2 => squeeze q.1 :=
      funext fun r => (hmem r).2
    have h := mfderiv_comp q ((B.contMDiffOn_coord.contMDiffAt
      (B.isOpen_nbhd.mem_nhds (hmem q).1)).mdifferentiableAt (by simp))
      ((hφ q).mdifferentiableAt (by simp))
    rw [e, hgd.mfderiv] at h
    exact (DFunLike.congr_fun h u).symm
  have hfr : MarkedSurface.IsPositiveFrame (φ q) (D (EuclideanSpace.single 0 1))
      (D (EuclideanSpace.single 1 1)) := by
    rw [B.isPositiveFrame_iff _ (hmem q).1, hDL, hDL]
    simp [L]
    positivity
  refine (congrArg (Canon.IsPositiveFrame _) (funext fun j => ?_)).mpr hfr
  have hk : ∀ k : Fin 2, D (EuclideanSpace.single k (1 : ℝ)) =
      ![D (EuclideanSpace.single 0 1), D (EuclideanSpace.single 1 1)] k := fun k => by
    fin_cases k <;> rfl
  exact hk (Fin.cast finrank_euclideanSpace_fin j)

end MarkedSurface.BoundaryBox

namespace IdealTriangulation

open Relation

variable {S : MarkedSurface} (T : IdealTriangulation S) {p : S.carrier}

/-- The far end of a boundary side is a last corner. -/
private lemma not_nextCorner_of_isBoundary {h : Fin T.numFaces × Fin 3}
    (hb : (T.edge (T.side h.1 h.2)).IsBoundary) (e : Fin T.numFaces × Fin 3) :
    ¬T.gluing.NextCorner h e := fun he => by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((T.gluing_isBoundaryEdge_iff _).2 hb)
  exact he.2 ((ha.subset (show (e.1, e.2 + 1) ∈ T.gluing.incidences _ from he.1)).trans
    (ha.subset (show h ∈ T.gluing.incidences (T.side h.1 h.2) from rfl)).symm)

/-- Only a vertex of a corner is mapped to its marked point. -/
private lemma face_ne_of_coord_lt (hp : p ∈ S.marked) {f : Fin T.numFaces} {n : Fin 3}
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ stdTriangle) (h₁ : 1 / 2 < stdTriangleCoord n y)
    (h₂ : stdTriangleCoord n y < 1) : T.face f y ≠ p := fun h => by
  rcases mem_stdTriangle_cases hy with hi | ⟨k, hk⟩ | ⟨j, rfl⟩
  · exact T.notMem_marked f y hi (h ▸ hp)
  · obtain ⟨u, hu, hue⟩ := (T.face_side f k).mapsTo hk
    exact (T.edge (T.side f k)).notMem_marked u hu (by rw [hue, h]; exact hp)
  · rw [stdTriangleCoord_vertex] at h₁ h₂
    split_ifs at h₁ h₂ <;> linarith

/-- Next corners share points of their common side near the vertex. -/
private lemma exists_shared_point {e e' : Fin T.numFaces × Fin 3}
    (h : T.gluing.NextCorner e e') {η : ℝ} (hη : 0 < η) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, 1 - η < s ∧ t < η ∧
      T.face e.1 (sidePath e.2 s) = T.face e'.1 (sidePath (e'.2 + 1) t) := by
  obtain ⟨hside, hne⟩ := h
  replace hside : T.side e'.1 (e'.2 + 1) = T.side e.1 e.2 := hside
  obtain ⟨f, k⟩ := e
  obtain ⟨g, l⟩ := e'
  set l' := l + 1 with hl'
  have hsucc : ∀ k : Fin 3, k + 1 ≠ k := by decide
  obtain ⟨-, e₁, -⟩ := T.sideEnd_opposite (p := (f, k)) (q := (g, l')) (Ne.symm hne) hside.symm
  simp only [sideEnd, if_neg (hsucc k), if_pos] at e₁
  obtain ⟨hbij, hends⟩ := T.sideParam_bijOn_and_ends f k
  set s₀ : ℝ := max (1 / 2) (1 - η / 2) with hs₀def
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩
  set P := T.sideParam f k
  have hP0 : P s₀ ∈ Ioo (0 : ℝ) 1 := hbij.mapsTo hs₀
  have hcl : Tendsto (T.sideParam g l') (𝓝[>] 0) (𝓝 (P 1)) := by
    rw [e₁]
    exact ((T.continuousOn_sideParam g l') 0 (left_mem_Icc.2 zero_le_one)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (Icc_mem_nhdsGT one_pos)))
  have hnear : ∀ᶠ u in 𝓝 (P 1), u ∈ Ioo (0 : ℝ) 1 → u ∈ uIcc (P s₀) (P 1) := by
    rcases hends with ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b]
    · filter_upwards [Ioi_mem_nhds hP0.2] with u hu h'
      exact mem_uIcc_of_le (le_of_lt hu) h'.2.le
    · filter_upwards [Iio_mem_nhds hP0.1] with u hu h'
      exact mem_uIcc_of_ge h'.1.le (le_of_lt hu)
  obtain ⟨t, ⟨ht₁, htη⟩, ht⟩ :=
      ((((hcl.eventually hnear).and ((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds)).and
    (Ioo_mem_nhdsGT one_pos))).exists
  have hu : T.sideParam g l' t ∈ Ioo (0 : ℝ) 1 := (T.sideParam_bijOn_and_ends g l').1.mapsTo ht
  obtain ⟨s, hs, hse⟩ := intermediate_value_uIcc
    ((T.continuousOn_sideParam f k).mono (uIcc_subset_Icc (Ioo_subset_Icc_self hs₀)
      (right_mem_Icc.2 zero_le_one))) (ht₁ hu)
  rw [uIcc_of_le hs₀.2.le] at hs
  have hs1 : s ≠ 1 := fun e => by
    rw [e] at hse
    rcases hends with ⟨-, b⟩ | ⟨-, b⟩ <;> rw [show T.sideParam f k 1 = _ from b] at hse <;>
      linarith [hu.1, hu.2]
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.1.trans_le hs.1, lt_of_le_of_ne hs.2 hs1⟩
  refine ⟨s, hs', t, ht, ?_, htη, ?_⟩
  · linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2), hs.1]
  · show T.face f (sidePath k s) = T.face g (sidePath l' t)
    rw [← T.edge_sideParam f k (Ioo_subset_Icc_self hs'),
      ← T.edge_sideParam g l' (Ioo_subset_Icc_self ht), hside, hse]

/-- Two corners at one point of a box follow one another. -/
theorem transGen_or_transGen_of_vertex_eq (hp : p ∈ S.marked) (B : MarkedSurface.BoundaryBox S p)
    (hm : ∀ x ∈ B.nbhd, x ∈ S.marked → x = p) {c d : Fin T.numFaces × Fin 3}
    (hc : T.face c.1 (stdTriangleVertex (c.2 + 1)) = p)
    (hd : T.face d.1 (stdTriangleVertex (d.2 + 1)) = p) (hne : c ≠ d) :
    TransGen T.gluing.NextCorner c d ∨ TransGen T.gluing.NextCorner d c := by
  obtain ⟨ψ, hψ, h0, hmem⟩ := B.exists_halfPlaneChart
  obtain ⟨F, k, hF, hFb, -⟩ := T.exists_boundary_side_stop hp hψ h0
    fun x hx => hm _ (hmem x).1 hx
  have hlast := T.not_nextCorner_of_isBoundary (h := (F, k)) hFb
  have key : ∀ {a b : Fin T.numFaces × Fin 3}, ReflTransGen T.gluing.NextCorner a (F, k) →
      ReflTransGen T.gluing.NextCorner b (F, k) → ReflTransGen T.gluing.NextCorner a b ∨
        ReflTransGen T.gluing.NextCorner b a := fun {a b} ha hb => by
    induction ha using ReflTransGen.head_induction_on with
    | refl => exact .inr hb
    | @head a a' haa' _ ih =>
      rcases ih with h | h
      · exact .inl (h.head haa')
      · rcases h.cases_tail with rfl | ⟨z, hbz, hza'⟩
        · exact .inl (.single haa')
        · exact .inr (T.gluing.nextCorner_leftUnique hza' haa' ▸ hbz)
  rcases key (T.reflTransGen_last hlast (hc.trans hF.symm))
      (T.reflTransGen_last hlast (hd.trans hF.symm)) with h | h
  · exact .inl ((reflTransGen_iff_eq_or_transGen.1 h).resolve_left (Ne.symm hne))
  · exact .inr ((reflTransGen_iff_eq_or_transGen.1 h).resolve_left hne)

/-- In a box at a marked point, a corner that follows another lies above every graph over the
radii inside that other corner. -/
theorem exists_slope_gt_of_transGen (hp : p ∈ S.marked) (B : MarkedSurface.BoundaryBox S p)
    (hm : ∀ x ∈ B.nbhd, x ∈ S.marked → x = p) {c d : Fin T.numFaces × Fin 3}
    (hc : T.face c.1 (stdTriangleVertex (c.2 + 1)) = p)
    (hcd : TransGen T.gluing.NextCorner c d) {G : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ContinuousOn G (Ioc 0 ρ))
    (hgraph : ∀ r ∈ Ioc 0 ρ, ∃ z ∈ stdTriangleInterior, 1 / 2 < stdTriangleCoord (c.2 + 1) z ∧
      T.face c.1 z ∈ B.nbhd ∧ B.coord (T.face c.1 z) = HalfPolar.point r (G r)) :
    ∃ η > 0, ∀ y ∈ stdTriangle, 1 - η < stdTriangleCoord (d.2 + 1) y →
      stdTriangleCoord (d.2 + 1) y < 1 →
        T.face d.1 y ∈ B.nbhd ∧ B.coord (T.face d.1 y) ≠ 0 ∧
          ‖B.coord (T.face d.1 y)‖ < ρ ∧
          G ‖B.coord (T.face d.1 y)‖ < HalfPolar.slope (B.coord (T.face d.1 y)) := by
  classical
  have hpb : p ∈ S.boundary :=
    (B.coord_zero_iff p B.mem_nbhd).1 (by rw [B.coord_self]; simp)
  -- small corners
  have hWm : B.nbhd ∩ {x | ‖B.coord x‖ < ρ} ∈ 𝓝 p := by
    refine inter_mem (B.isOpen_nbhd.mem_nhds B.mem_nbhd) ?_
    have hcont := B.contMDiffOn_coord.continuousOn.continuousAt (B.isOpen_nbhd.mem_nhds B.mem_nbhd)
    exact (continuous_norm.continuousAt.comp hcont).eventually_lt continuousAt_const
      (by simp [Function.comp_apply, B.coord_self, hρ])
  have hsmall : ∀ e : Fin T.numFaces × Fin 3,
      T.face e.1 (stdTriangleVertex (e.2 + 1)) = p → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ stdTriangle,
        1 - η < stdTriangleCoord (e.2 + 1) y → T.face e.1 y ∈ B.nbhd ∩ {x | ‖B.coord x‖ < ρ} := by
    intro e he
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((T.face_continuousOn e.1 _ (stdTriangleVertex_mem _)).preimage_mem_nhdsWithin
        (t := B.nbhd ∩ {x | ‖B.coord x‖ < ρ}) (by rw [he]; exact hWm))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with η hη y hy hyη
    refine hsub ⟨?_, hy⟩
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hε]
    obtain ⟨a, b, c'⟩ := hy
    generalize e.2 + 1 = n at *
    fin_cases n <;> simp [stdTriangleCoord, stdTriangleVertex, Real.dist_eq] at hyη ⊢ <;>
      nlinarith [hη.1, hη.2]
  obtain ⟨η, hη, hη2, hηW⟩ : ∃ η > 0, η < 1 / 2 ∧ ∀ e : Fin T.numFaces × Fin 3,
      T.face e.1 (stdTriangleVertex (e.2 + 1)) = p → ∀ y ∈ stdTriangle,
        1 - η < stdTriangleCoord (e.2 + 1) y → T.face e.1 y ∈ B.nbhd ∩ {x | ‖B.coord x‖ < ρ} := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e : Fin T.numFaces × Fin 3,
        T.face e.1 (stdTriangleVertex (e.2 + 1)) = p → ∀ y ∈ stdTriangle,
          1 - η < stdTriangleCoord (e.2 + 1) y → T.face e.1 y ∈ B.nbhd ∩ {x | ‖B.coord x‖ < ρ} :=
      eventually_all.2 fun e => eventually_imp_distrib_left.2 (hsmall e)
    obtain ⟨η, h, hη⟩ := (this.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨η, hη.1, hη.2, h⟩
  set K : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun n =>
    {y | y ∈ stdTriangle ∧ stdTriangleCoord n y ∈ Ioo (1 - η) 1}
  have hK : ∀ n, Convex ℝ (K n) := fun n y hy w hw a b ha hb hab => by
    refine ⟨convex_stdTriangle hy.1 hw.1 ha hb hab, ?_⟩
    have e : stdTriangleCoord n (a • y + b • w) =
        a • stdTriangleCoord n y + b • stdTriangleCoord n w := by
      fin_cases n <;> simp [stdTriangleCoord]; linear_combination (-1 : ℝ) * hab
    rw [e]
    exact convex_Ioo (1 - η) 1 hy.2 hw.2 ha hb hab
  set w : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun f y => B.coord (T.face f y)
  have hw : ∀ e : Fin T.numFaces × Fin 3, T.face e.1 (stdTriangleVertex (e.2 + 1)) = p →
      ∀ y ∈ K (e.2 + 1), T.face e.1 y ∈ B.nbhd ∧ w e.1 y ≠ 0 ∧ ‖w e.1 y‖ ∈ Ioc 0 ρ ∧
        w e.1 y ∈ HalfPolar.domain ∧ ‖w e.1 y‖ < ρ := by
    rintro e he y ⟨hy, hy₁, hy₂⟩
    obtain ⟨hn, hr⟩ := hηW e he y hy hy₁
    have h0 : w e.1 y ≠ 0 := fun h => T.face_ne_of_coord_lt hp hy (by linarith) hy₂ <| by
      rw [← B.point_coord _ hn, show B.coord (T.face e.1 y) = B.coord p from
        h.trans B.coord_self.symm, B.point_coord p B.mem_nbhd]
    exact ⟨hn, h0, ⟨norm_pos_iff.2 h0, le_of_lt hr⟩,
      HalfPolar.mem_domain (B.coord_nonneg _ hn) h0, hr⟩
  set Φ : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → ℝ := fun f y =>
    HalfPolar.slope (w f y) - G ‖w f y‖
  -- the graph misses the other corners
  have hne : ∀ e : Fin T.numFaces × Fin 3, T.face e.1 (stdTriangleVertex (e.2 + 1)) = p →
      e ≠ c → ∀ y ∈ K (e.2 + 1), Φ e.1 y ≠ 0 := by
    intro e he hec y hy h
    obtain ⟨hn, -, hr, hdom, -⟩ := hw e he y hy
    obtain ⟨z, hz, hz₁, hzn, hze⟩ := hgraph _ hr
    rw [← sub_eq_zero.1 h, HalfPolar.point_norm_slope hdom] at hze
    have hface : T.face e.1 y = T.face c.1 z := by
      rw [← B.point_coord _ hn, ← B.point_coord _ hzn, hze]
    obtain ⟨hf, rfl⟩ := T.eq_of_face_eq_interior hy.1 hz hface
    exact hec (Prod.ext hf (add_right_cancel
      (eq_of_half_lt_stdTriangleCoord hy.1 (by linarith [hy.2.1]) hz₁)))
  have hsign : ∀ e : Fin T.numFaces × Fin 3, T.face e.1 (stdTriangleVertex (e.2 + 1)) = p →
      e ≠ c → ∀ y₀ ∈ K (e.2 + 1), 0 < Φ e.1 y₀ → ∀ y ∈ K (e.2 + 1), 0 < Φ e.1 y := by
    intro e he hec y₀ hy₀ hpos y hy
    by_contra hle
    have hwc : ContinuousOn (w e.1) (K (e.2 + 1)) :=
      B.contMDiffOn_coord.continuousOn.comp ((T.face_continuousOn e.1).mono fun _ h => h.1)
        fun y' hy' => (hw e he y' hy').1
    have hΦ : ContinuousOn (Φ e.1) (K (e.2 + 1)) :=
      (HalfPolar.contDiffOn_slope.continuousOn.comp hwc fun y' hy' =>
        (hw e he y' hy').2.2.2.1).sub
      (hG.comp hwc.norm fun y' hy' => (hw e he y' hy').2.2.1)
    obtain ⟨y', hy', h0⟩ :=
      (hK (e.2 + 1)).isPreconnected.intermediate_value hy hy₀ hΦ ⟨le_of_not_gt hle, hpos.le⟩
    exact hne e he hec y' hy' h0
  -- the last corner is above
  obtain ⟨ψ, hψ, h0, hmem⟩ := B.exists_halfPlaneChart
  obtain ⟨F, k, hF, hFb, hside⟩ := T.exists_boundary_side_stop hp hψ h0
    fun x hx => hm _ (hmem x).1 hx
  have hlast := T.not_nextCorner_of_isBoundary (h := (F, k)) hFb
  have hFc : TransGen T.gluing.NextCorner c (F, k) :=
    hcd.trans_left <| T.reflTransGen_last hlast <|
      (T.face_vertex_eq_of_reflTransGen hcd.to_reflTransGen).symm.trans (hc.trans hF.symm)
  have hac : ∀ e, TransGen T.gluing.NextCorner c e →
      T.face e.1 (stdTriangleVertex (e.2 + 1)) = p ∧ e ≠ c := fun e he =>
    ⟨(T.face_vertex_eq_of_reflTransGen he.to_reflTransGen).symm.trans hc, fun h =>
      T.not_transGen_nextCorner_of_mem_boundary (c := c) (hc ▸ hpb) (h ▸ he)⟩
  have hsk : ∀ s ∈ Ioo (1 - η) 1, ∀ n : Fin 3, sidePath n s ∈ K (n + 1) := fun s hs n =>
    ⟨sidePath_mem_stdTriangle n ⟨by linarith [hs.1], hs.2.le⟩, by
      rw [stdTriangleCoord_sidePath, if_neg ((by decide : ∀ k : Fin 3, k + 1 ≠ k) n), if_pos rfl]
      exact hs⟩
  have htop : ∀ y ∈ K (k + 1), 0 < Φ F y := by
    obtain ⟨r, ⟨s, hs, hsη, hsψ⟩, hr⟩ := ((hside η hη).and (eventually_mem_nhdsWithin
      (s := Ioi (0 : ℝ)) (a := 0))).exists
    have hy : sidePath k s ∈ K (k + 1) := hsk s ⟨hsη, hs.2⟩ k
    refine hsign (F, k) (hac _ hFc).1 (hac _ hFc).2 _ hy
      (lt_of_le_of_ne ?_ (hne (F, k) (hac _ hFc).1 (hac _ hFc).2 _ hy).symm)
    have hpos : (0 : ℝ) < Real.arctan r / 2 := div_pos (Real.arctan_pos.2 hr) two_pos
    have hwv : w F (sidePath k s) = !₂[(0 : ℝ), Real.arctan r / 2] := by
      show B.coord _ = _
      rw [hsψ, (hmem _).2, val_halfPlanePoint (by simp)]
      simp
    have hnorm : ‖w F (sidePath k s)‖ = Real.arctan r / 2 := by
      rw [hwv, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [abs_of_pos (Real.arctan_pos.2 hr), Real.sqrt_sq hpos.le]
    have hslope : HalfPolar.slope (w F (sidePath k s)) = 1 := by
      rw [HalfPolar.slope, hnorm, hwv]
      simp [hpos.ne']
    obtain ⟨-, -, hr', -, -⟩ := hw (F, k) (hac _ hFc).1 _ hy
    obtain ⟨z, -, -, hzn, hze⟩ := hgraph _ hr'
    have := HalfPolar.abs_slope_le (B.coord_nonneg _ hzn)
    rw [hze, HalfPolar.slope_point hr'.1] at this
    show 0 ≤ HalfPolar.slope _ - G _
    linarith [(abs_le.1 this).2]
  have key : ∀ e, ReflTransGen T.gluing.NextCorner e (F, k) → TransGen T.gluing.NextCorner c e →
      ∀ y ∈ K (e.2 + 1), 0 < Φ e.1 y := by
    intro e he
    induction he using ReflTransGen.head_induction_on with
    | refl => exact fun _ => htop
    | @head e e' hee' _ ih =>
      intro hce
      obtain ⟨s, hs, t, ht, hsη, htη, heq⟩ := T.exists_shared_point hee' hη
      have hy : sidePath e.2 s ∈ K (e.2 + 1) := hsk s ⟨hsη, hs.2⟩ e.2
      have hy' : sidePath (e'.2 + 1) t ∈ K (e'.2 + 1) :=
        ⟨sidePath_mem_stdTriangle _ (Ioo_subset_Icc_self ht), by
          rw [stdTriangleCoord_sidePath, if_pos rfl]
          exact ⟨by linarith, by linarith [ht.1]⟩⟩
      refine hsign e (hac e hce).1 (hac e hce).2 _ hy ?_
      have := ih (hce.tail hee') _ hy'
      simpa only [Φ, w, heq] using this
  refine ⟨η, hη, fun y hy h₁ h₂ => ?_⟩
  obtain ⟨hn, h0', -, -, hr⟩ := hw d (hac d hcd).1 y ⟨hy, h₁, h₂⟩
  exact ⟨hn, h0', hr, sub_pos.1 (key d (T.reflTransGen_last hlast
    ((hac d hcd).1.trans hF.symm)) hcd y ⟨hy, h₁, h₂⟩)⟩

end IdealTriangulation

end Canon
