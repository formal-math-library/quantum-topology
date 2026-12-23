import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualExit
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants

/-!
# The margin of a dual graph

Near the rims of the polygons a dual graph is made of the straight segments by which its
half-edges exit; away from them it stays at a distance from the rims.

## Main definitions and results

* `BordismPresentation.StringNets.IsExitFamily`: the exits of all half-edges.
* `BordismPresentation.StringNets.exists_isExitFamily`: a dual graph has them.
* `BordismPresentation.StringNets.exists_margin`: the part of the graph near the rims.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

/-- The points of the shrunk open square. -/
theorem mem_shrunk_iff {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) {z : ℂ} :
    z ∈ AffineMap.homothety squareCentre (1 - 2 * η) '' openUnitSquare ↔
      z.re ∈ Ioo η (1 - η) ∧ z.im ∈ Ioo η (1 - η) := by
  have h0 : 0 < 1 - 2 * η := by linarith [hη.2]
  constructor
  · rintro ⟨w, ⟨⟨a, b⟩, c, d⟩, rfl⟩
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [squareCentre] <;> nlinarith
  · rintro ⟨⟨a, b⟩, c, d⟩
    have key : ∀ x : ℝ, η < x → x < 1 - η →
        1 / 2 + (1 - 2 * η)⁻¹ * (x - 1 / 2) ∈ Ioo (0 : ℝ) 1 := fun x hx hx' => by
      have h1 : (1 - 2 * η)⁻¹ * (x - 1 / 2) * (1 - 2 * η) = x - 1 / 2 := by field_simp
      constructor <;> nlinarith
    refine ⟨squareCentre + (1 - 2 * η)⁻¹ • (z - squareCentre),
      ⟨by simpa [squareCentre, -Complex.ofReal_inv, Complex.smul_re] using key _ a b,
        by simpa [squareCentre, -Complex.ofReal_inv, Complex.smul_im] using key _ c d⟩, ?_⟩
    · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
        mul_inv_cancel₀ h0.ne', one_smul, sub_add_cancel]

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The number of a side in the list of sides. -/
theorem getElem?_sideIdx (d : D) :
    (_root_.StringNet.walk M (base.1 (M.face d)))[(sideIndex base d : ℕ)]? = some d := by
  rw [List.getElem?_eq_getElem (sideIndex base d).2]
  exact congrArg some (get_sideIndex d)

/-- Different sides of one polygon have cones with different points. -/
theorem eq_of_sideCone_eq {d d' : D} (hf : M.face d = M.face d') {z z' : ℂ}
    (hz : z ∈ coneTriangle) (hz' : z' ∈ coneTriangle)
    (h : sideCone base d z = sideCone base d' z') : d = d' ∧ z = z' := by
  obtain ⟨a0, a1, a2⟩ := sideStart_mem (base := base) d
  obtain ⟨b0, b1, b2⟩ := sideStart_mem (base := base) d'
  obtain ⟨-, ht⟩ := rimCone_eq_rimCone squareCentre_mem a0 a1 a2 b0 b1 b2 hz hz' h
  simp only [add_sub_cancel_left] at ht
  obtain ⟨c0, c1⟩ := coneTime_mem hz
  obtain ⟨e0, e1⟩ := coneTime_mem hz'
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 (M.face d'))).length := by
    exact_mod_cast length_walk_pos (base := base) (M.face d')
  have hidx : (sideIndex base d : ℕ) = (sideIndex base d' : ℕ) := by
    rw [sideStart, sideDuration, sideStart, sideDuration] at ht
    have hlen : (_root_.StringNet.walk M (base.1 (M.face d))).length =
      (_root_.StringNet.walk M (base.1 (M.face d'))).length := by rw [hf]
    generalize (sideIndex base d : ℕ) = i, (sideIndex base d' : ℕ) = i' at ht ⊢
    rw [hlen] at ht
    field_simp at ht
    have h1 : (i : ℝ) < (i' : ℕ) + 1 := by linarith
    have h2 : (i' : ℝ) < (i : ℕ) + 1 := by linarith
    norm_cast at h1 h2
    omega
  have hdd : d = d' := by
    have h1 := getElem?_sideIdx (base := base) d
    have h2 := getElem?_sideIdx (base := base) d'
    rw [hidx, hf, h2] at h1
    exact (Option.some_injective _ h1).symm
  subst hdd
  exact ⟨rfl, injOn_rimCone squareCentre_mem a0 a1 a2 hz hz' h⟩

/-- A real number inside the unit interval is in the triangle. -/
theorem ofReal_mem_coneTriangle {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : (x : ℂ) ∈ coneTriangle :=
  ⟨by simp, by simpa using hx.1, by simpa using hx.2⟩

/-- The cone of a side on the interval is the side. -/
theorem cell_sideCone_real (Δ : CellDecomposition σ M base) (d : D) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : Δ.cell (M.face d) (sideCone base d x) = Δ.arc d x := by
  rw [← edgeKite_eq_sideCone Δ d (by simp), edgeKite_real Δ d hx]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U : Set S}

/-- The exits of all the half-edges of a graph with one vertex in every polygon and one edge
across every edge. -/
structure IsExitFamily (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)
    (G : GraphData C S) (vf : F ≃ Fin G.numVertices) (ve : E ≃ Fin G.numEdges)
    (place time len : D → ℝ) (dir : D → ℂ) : Prop where
  vertex_mem : ∀ f, G.vertex (vf f) ∈ Δ.cell f '' openUnitSquare
  exit : ∀ d, IsExit Δ G d (ve (M.edge d), o.1 d) (place d) (time d) (len d) (dir d)

/-- **A dual graph has exits.** -/
theorem exists_isExitFamily {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}
    {X : E → C} {ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f}
    {G : ColouredGraph C σ (range Δ.point)ᶜ} (hG : IsDualGraph Δ o X ψ G) :
    ∃ (vf : F ≃ Fin G.numVertices) (ve : E ≃ Fin G.numEdges) (place time len : D → ℝ)
      (dir : D → ℂ), IsExitFamily Δ o G.toGraphData vf ve place time len dir ∧
        (∀ e, G.colour (ve e) = X e) ∧
        ∀ f, G.halfEdges (vf f) =
            (_root_.StringNet.walk M (base.1 f)).map (fun d => (ve (M.edge d), o.1 d)) ∧
          ∃ h : lineObj (G.ends (vf f)) = _root_.StringNet.boundaryWord M o base.1 X f,
            G.vertexColour (vf f) ≫ eqToHom h = ψ f := by
  obtain ⟨vf, ve, hv, hc, hcross, hhe⟩ := hG
  have key : ∀ d, ∃ p τ δ : ℝ, ∃ v : ℂ,
      IsExit Δ G.toGraphData d (ve (M.edge d), o.1 d) p τ δ v := by
    intro d
    cases hd : o.1 d
    · -- the reversed dart
      have hd' : o.1 (M.flip d) = true := by rw [o.2, hd]; rfl
      have he : M.edge (M.flip d) = M.edge d := (M.edge_eq_iff _ _).2 (.inr (by rw [M.flip_flip]))
      obtain ⟨h, φ, χ, hh, hφ, hφc, hφI, hχ, hχc, hχI, hon, hsk⟩ := hcross _ hd'
      rw [he] at hon hsk
      set R : ℂ →ᵃ[ℝ] ℂ := similarity (-1) ⟨1, 1⟩ with hR
      have hRS : MapsTo R unitSquare unitSquare := by
        rintro z ⟨⟨a, b⟩, c, e⟩
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hR] <;> linarith
      have hRo : MapsTo R openUnitSquare openUnitSquare := by
        rintro z ⟨⟨a, b⟩, c, e⟩
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hR] <;> linarith
      have hh' : IsEmbeddedDisc σ (range Δ.point)ᶜ (h ∘ R) :=
        isEmbeddedDisc_comp hh R.continuous_of_finiteDimensional
          (fun x y e => by simpa [hR] using e) hRS hRo fun w =>
            ⟨univ, univ_mem, {R}, fun T hT => by
              rw [Finset.mem_singleton] at hT
              subst hT
              simpa using det_similarity_linear_pos (by norm_num : (-1 : ℂ) ≠ 0) _,
              fun y _ => ⟨R, Finset.mem_singleton_self _, rfl⟩⟩
      have hI : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 - x ∈ Icc (0 : ℝ) 1 := fun hx =>
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      obtain ⟨δ, v, H⟩ := exists_isExit Δ G (d := d) (a := (ve (M.edge d), false)) hh'
        (φ := fun u => 1 - φ (1 - u)) (χ := fun u => 1 - χ (1 - u))
        (fun x hx y hy hxy => by linarith [hφ (hI hy) (hI hx) (by linarith : 1 - y < 1 - x)])
        (continuousOn_const.sub (hφc.comp (by fun_prop) fun x hx => hI hx))
        (fun x hx => hI (hφI (hI hx)))
        (fun x hx y hy hxy => by linarith [hχ (hI hy) (hI hx) (by linarith : 1 - y < 1 - x)])
        (continuousOn_const.sub (hχc.comp (by fun_prop) fun x hx => hI hx))
        (fun x hx => hI (hχI (hI hx)))
        (fun u hu => by
          obtain ⟨e1, e2⟩ := hon (1 - u) (hI hu)
          have r1 : R ⟨u, 1 / 2⟩ = ⟨1 - u, 1 / 2⟩ := by
            apply Complex.ext <;> simp [hR] <;> ring
          have r2 : R ⟨1 / 2, 1 - u⟩ = ⟨1 / 2, 1 - (1 - u)⟩ := by
            apply Complex.ext <;> simp [hR]; ring
          refine ⟨?_, ?_⟩
          · rw [Function.comp_apply, r1, ← e1, Δ.arc_flip d _ (hφI (hI hu))]
          · rw [Function.comp_apply, r2, ← e2]
            simp [GraphData.germ])
        (fun x hx => by
          refine (iff_of_eq (congrArg (· ∈ Δ.skeleton) ?_)).trans ((hsk (1 - x) (hI hx)).trans ?_)
          · simp [GraphData.germ]
          · constructor <;> intro h' <;> norm_num at h' ⊢ <;> linarith)
      exact ⟨_, _, δ, v, H⟩
    · obtain ⟨h, φ, χ, hh, hφ, hφc, hφI, hχ, hχc, hχI, hon, hsk⟩ := hcross d hd
      obtain ⟨δ, v, H⟩ := exists_isExit Δ G (d := d) (a := (ve (M.edge d), true)) hh hφ hφc hφI
        hχ hχc hχI hon hsk
      exact ⟨_, _, δ, v, H⟩
  choose place time len dir hex using key
  exact ⟨vf, ve, place, time, len, dir, ⟨hv, hex⟩, hc, hhe⟩

variable {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}
  {G : ColouredGraph C σ U} {vf : F ≃ Fin G.numVertices} {ve : E ≃ Fin G.numEdges}
  {place time len : D → ℝ} {dir : D → ℂ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The two half-edges of an edge are one path run in the two directions. -/
theorem germ_not (G : GraphData C S) (i : Fin G.numEdges) (b : Bool) (x : ℝ) :
    G.germ (i, !b) x = G.germ (i, b) (1 - x) := by
  cases b <;> simp [GraphData.germ]

/-- The exits of the two sides of an edge are at one point. -/
theorem IsExitFamily.flip (H : IsExitFamily Δ o G.toGraphData vf ve place time len dir) (d : D) :
    time (M.flip d) = 1 - time d ∧ place (M.flip d) = 1 - place d ∧
      ∀ x, G.germ (ve (M.edge (M.flip d)), o.1 (M.flip d)) x =
        G.germ (ve (M.edge d), o.1 d) (1 - x) := by
  have he : M.edge (M.flip d) = M.edge d := (M.edge_eq_iff _ _).2 (.inr (by rw [M.flip_flip]))
  have hgerm : ∀ x, G.germ (ve (M.edge (M.flip d)), o.1 (M.flip d)) x =
      G.germ (ve (M.edge d), o.1 d) (1 - x) := fun x => by rw [he, o.2, germ_not]
  have h1 := H.exit d
  have h2 := H.exit (M.flip d)
  have hτ : time d ∈ Ioo (0 : ℝ) 1 := ⟨h1.pos.trans_le h1.le_time, h1.time_lt⟩
  have ht : 1 - time d = time (M.flip d) := by
    refine (h2.mem_skeleton_iff (1 - time d) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).1 ?_
    rw [hgerm, sub_sub_cancel]
    exact (h1.mem_skeleton_iff _ (Ioo_subset_Icc_self hτ)).2 rfl
  refine ⟨ht.symm, ?_, hgerm⟩
  have e1 := h1.germ_eq 0 ⟨le_rfl, h1.pos.le⟩
  have e2 := h2.germ_eq 0 ⟨le_rfl, h2.pos.le⟩
  rw [zero_smul, add_zero, sub_zero, cell_sideCone_real Δ _ (Ioo_subset_Icc_self h1.place_mem)]
    at e1
  rw [zero_smul, add_zero, sub_zero, cell_sideCone_real Δ _ (Ioo_subset_Icc_self h2.place_mem),
    hgerm, ← ht, sub_sub_cancel, e1, Δ.arc_flip d _ (Ioo_subset_Icc_self h2.place_mem)] at e2
  have := Δ.arc_injOn d h1.place_mem
    (show 1 - place (M.flip d) ∈ Ioo (0 : ℝ) 1 from
      ⟨by linarith [h2.place_mem.2], by linarith [h2.place_mem.1]⟩) e2
  linarith

/-- The exits with shorter segments. -/
theorem IsExitFamily.mono (H : IsExitFamily Δ o G.toGraphData vf ve place time len dir)
    {len' : D → ℝ} (h0 : ∀ d, 0 < len' d) (hle : ∀ d, len' d ≤ len d) :
    IsExitFamily Δ o G.toGraphData vf ve place time len' dir :=
  ⟨H.vertex_mem, fun d => (H.exit d).mono (h0 d) (hle d)⟩

/-- The graph meets the skeleton only at the exits. -/
theorem IsExitFamily.exists_of_mem_skeleton
    (H : IsExitFamily Δ o G.toGraphData vf ve place time len dir) {y : S}
    (hy : y ∈ G.support) (hsk : y ∈ Δ.skeleton) :
    ∃ d, y = Δ.arc d (place d) := by
  rcases hy with ⟨w, rfl⟩ | hy
  · obtain ⟨z, hz, hze⟩ := H.vertex_mem (vf.symm w)
    rw [Equiv.apply_symm_apply] at hze
    exact absurd (hze.symm ▸ hsk) (Δ.cell_notMem _ z hz)
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨d, hd⟩ := M.edge_surjective (ve.symm i)
    obtain ⟨d, hd, hpos⟩ : ∃ d, M.edge d = ve.symm i ∧ o.1 d = true := by
      cases ho : o.1 d
      · exact ⟨M.flip d, ((M.edge_eq_iff _ _).2 (.inr (by rw [M.flip_flip]))).trans hd,
          by rw [o.2, ho]; rfl⟩
      · exact ⟨d, hd, ho⟩
    have hg : G.germ (ve (M.edge d), o.1 d) x = G.edge i x := by simp [GraphData.germ, hd, hpos]
    refine ⟨d, ?_⟩
    have h1 := H.exit d
    rw [← hg] at hsk ⊢
    obtain rfl := (h1.mem_skeleton_iff x hx).1 hsk
    rw [← cell_sideCone_real Δ _ (Ioo_subset_Icc_self h1.place_mem)]
    simpa using h1.germ_eq 0 ⟨le_rfl, h1.pos.le⟩

variable [T2Space S]

/-- **Near the rims a dual graph consists of its exits.** -/
theorem exists_margin (H : IsExitFamily Δ o G.toGraphData vf ve place time len dir) :
    ∃ η₀ ∈ Ioo (0 : ℝ) (1 / 4), ∃ len' : D → ℝ,
      IsExitFamily Δ o G.toGraphData vf ve place time len' dir ∧
      ∀ f, ∀ z ∈ unitSquare, Δ.cell f z ∈ G.support →
        z ∈ AffineMap.homothety squareCentre (1 - 2 * η₀) '' openUnitSquare ∨
        ∃ d, M.face d = f ∧ ∃ x ∈ Icc (0 : ℝ) (len' d),
          z = sideCone base d ((place d : ℂ) + x • dir d) := by
  classical
  set q : D → ℂ := fun d => sideCone base d (place d) with hqdef
  have hqmem : ∀ d, q d ∈ unitSquare := fun d =>
    (rimCone_mem squareCentre_mem (sideStart_mem d).1 (sideStart_mem d).2.1 (sideStart_mem d).2.2
      (ofReal_mem_coneTriangle (H.exit d).place_mem)).1
  -- the radii round the exits
  have hrad : ∀ d, ∃ ρ > 0, InjOn (Δ.cell (M.face d)) (Metric.ball (q d) ρ ∩ unitSquare) ∧
      (M.face (M.flip d) = M.face d → 2 * ρ ≤ dist (q d) (q (M.flip d))) := by
    intro d
    obtain ⟨ρ, hρ, hinj⟩ := exists_injOn_cell_near_side Δ (M.face d) (sideIndex base d)
      (H.exit d).place_mem
    have hq : q d = rim (((sideIndex base d : ℕ) + place d) /
        (_root_.StringNet.walk M (base.1 (M.face d))).length) := by
      rw [hqdef]
      simp only [sideCone, rimCone_real, sideStart, sideDuration]
      congr 1
      ring
    by_cases hf : M.face (M.flip d) = M.face d
    · have hne : 0 < dist (q d) (q (M.flip d)) := dist_pos.2 fun e => M.flip_ne d
        (eq_of_sideCone_eq hf (ofReal_mem_coneTriangle (H.exit _).place_mem)
          (ofReal_mem_coneTriangle (H.exit _).place_mem) e.symm).1
      refine ⟨min ρ (dist (q d) (q (M.flip d)) / 2), lt_min hρ (half_pos hne),
        hinj.mono (inter_subset_inter_left _ ?_), fun _ => ?_⟩
      · rw [hq]; exact Metric.ball_subset_ball (min_le_left _ _)
      · linarith [min_le_right ρ (dist (q d) (q (M.flip d)) / 2)]
    · exact ⟨ρ, hρ, by rwa [hq], fun h => absurd h hf⟩
  choose ρ hρ hρinj hρd using hrad
  -- the segments inside them
  have hlen : ∀ d, ∃ l > 0, l ≤ len d ∧ ∀ x ∈ Icc (0 : ℝ) l,
      sideCone base d ((place d : ℂ) + x • dir d) ∈ Metric.ball (q d) (ρ d) := by
    intro d
    have hc : ContinuousWithinAt (fun x : ℝ => sideCone base d ((place d : ℂ) + x • dir d))
        (Icc 0 (len d)) 0 :=
      ((continuousOn_rimCone _ _ _).comp (by fun_prop) fun x hx =>
        (H.exit d).mem_triangle x hx) 0 ⟨le_rfl, (H.exit d).pos.le⟩
    obtain ⟨l, hl, hl'⟩ := Metric.mem_nhdsWithin_iff.1
      (hc (Metric.isOpen_ball.mem_nhds (show sideCone base d ((place d : ℂ) + (0 : ℝ) • dir d) ∈
        Metric.ball (q d) (ρ d) by simp [hqdef, hρ d])))
    refine ⟨min (len d) (l / 2), lt_min (H.exit d).pos (half_pos hl), min_le_left _ _,
      fun x hx => hl' ⟨?_, hx.1, hx.2.trans (min_le_left _ _)⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith [hx.2, min_le_right (len d) (l / 2)]
  choose l hl hlle hlball using hlen
  have H' := H.mono hl hlle
  have hsupp : IsCompact G.support :=
    ((finite_range G.vertex).isCompact).union (isCompact_iUnion fun e =>
      isCompact_Icc.image_of_continuousOn (continuousOn_iff_continuous_domRestrict.2
        (G.isPLPath e).1))
  -- round an exit only its segment
  have hnear : ∀ d, ∃ r > 0, ∀ z ∈ Metric.ball (q d) r ∩ unitSquare,
      Δ.cell (M.face d) z ∈ G.support →
        ∃ x ∈ Icc (0 : ℝ) (l d), z = sideCone base d ((place d : ℂ) + x • dir d) := by
    intro d
    have h1 := H'.exit d
    have h2 := H'.exit (M.flip d)
    obtain ⟨hτ', -, hgerm⟩ := H'.flip d
    set a := (ve (M.edge d), o.1 d) with ha
    set T := Icc (0 : ℝ) 1 \ Ioo (time d - l d) (time d + l (M.flip d)) with hT
    set K := range G.vertex ∪ ((⋃ i ∈ ({a.1}ᶜ : Set (Fin G.numEdges)), G.edge i '' Icc 0 1) ∪
      G.germ a '' T) with hK
    have hKc : IsClosed K := by
      refine (finite_range G.vertex).isClosed.union (.union ?_ ?_)
      · exact (Set.toFinite _).isClosed_biUnion fun i _ =>
          (isCompact_Icc.image_of_continuousOn (continuousOn_iff_continuous_domRestrict.2
            (G.isPLPath i).1)).isClosed
      · exact ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
          ((continuousOn_iff_continuous_domRestrict.2 (isPLPath_germ G a).1).mono
            sdiff_subset)).isClosed
    have hcq : Δ.cell (M.face d) (q d) = G.germ a (time d) := by
      simpa [hqdef] using (h1.germ_eq 0 ⟨le_rfl, h1.pos.le⟩).symm
    have htd : time d ∈ Ioo (0 : ℝ) 1 := ⟨h1.pos.trans_le h1.le_time, h1.time_lt⟩
    have hcond : ∀ y ∈ Icc (0 : ℝ) 1, cond a.2 y (1 - y) ∈ Icc (0 : ℝ) 1 := fun y hy => by
      cases a.2 <;> simp <;> constructor <;> linarith [hy.1, hy.2]
    have hcond' : cond a.2 (time d) (1 - time d) ∈ Ioo (0 : ℝ) 1 := by
      cases a.2 <;> simp <;> constructor <;> linarith [htd.1, htd.2]
    have hqK : Δ.cell (M.face d) (q d) ∉ K := by
      rw [hcq]
      rintro (⟨w, hw⟩ | hw | ⟨y, hy, hye⟩)
      · exact (G.edge_mem a.1 _ hcond').2 ⟨w, hw⟩
      · obtain ⟨i, hi, y, hy, hye⟩ := mem_iUnion₂.1 hw
        exact hi (eq_of_edge_eq G hcond' hy hye.symm).1
      · have := (eq_of_edge_eq G hcond' (hcond y hy.1) hye.symm).2
        have hyt : y = time d := by
          revert this
          cases a.2 <;> simp
        exact hy.2 ⟨by linarith [hl d], by linarith [hl (M.flip d)]⟩
    have hev : ∀ᶠ z in 𝓝[unitSquare] q d, Δ.cell (M.face d) z ∈ Kᶜ ∧
        z ∈ Metric.ball (q d) (ρ d) :=
      (((continuousOn_cell Δ _) _ (hqmem d)).eventually (hKc.isOpen_compl.mem_nhds hqK)).and
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (hρ d)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨r, hr, fun z hz hzs => ?_⟩
    obtain ⟨hzK, hzρ⟩ := hball hz
    obtain ⟨y, hy, hye⟩ : ∃ y ∈ Ioo (time d - l d) (time d + l (M.flip d)),
        G.germ a y = Δ.cell (M.face d) z := by
      rcases hzs with hv | he
      · exact absurd (.inl hv) hzK
      · obtain ⟨i, y, hy, hye⟩ := mem_iUnion.1 he
        by_cases hi : i = a.1
        · subst hi
          have hg : G.germ a (cond a.2 y (1 - y)) = Δ.cell (M.face d) z := by
            rw [← hye]
            show G.edge a.1 (cond a.2 (cond a.2 y (1 - y)) (1 - cond a.2 y (1 - y))) = _
            cases a.2 <;> simp
          refine ⟨_, by_contra fun hn => ?_, hg⟩
          exact hzK (.inr (.inr ⟨_, ⟨hcond y hy, hn⟩, hg⟩))
        · exact absurd (.inr (.inl (mem_biUnion (t := fun i => G.edge i '' Icc (0 : ℝ) 1) hi
            ⟨y, hy, hye⟩))) hzK
    rcases le_or_gt y (time d) with hyt | hyt
    · have hx : time d - y ∈ Icc (0 : ℝ) (l d) := ⟨by linarith, by linarith [hy.1]⟩
      refine ⟨_, hx, hρinj d ⟨hzρ, hz.2⟩ ⟨hlball d _ hx, ?_⟩ ?_⟩
      · exact (rimCone_mem squareCentre_mem (sideStart_mem d).1 (sideStart_mem d).2.1
          (sideStart_mem d).2.2 (h1.mem_triangle _ hx)).1
      · rw [← h1.germ_eq _ hx, sub_sub_cancel, hye]
    · exfalso
      have hx : y - time d ∈ Icc (0 : ℝ) (l (M.flip d)) := ⟨by linarith, by linarith [hy.2]⟩
      have hg := h2.germ_eq _ hx
      rw [hgerm, hτ', show 1 - (1 - time d - (y - time d)) = y by ring, hye] at hg
      set w := sideCone base (M.flip d) ((place (M.flip d) : ℂ) + (y - time d) • dir (M.flip d))
      have hwo : w ∈ openUnitSquare :=
        (rimCone_mem squareCentre_mem (sideStart_mem _).1 (sideStart_mem _).2.1
          (sideStart_mem _).2.2 (h2.mem_triangle _ hx)).2
          (by simpa using mul_pos (sub_pos.2 hyt) h2.im_pos)
      have hzo : z ∈ openUnitSquare := by
        by_contra hzo
        obtain ⟨s, hs, rfl⟩ := exists_rim_eq ⟨hz.2, hzo⟩
        obtain ⟨j, u, hu, rfl⟩ := exists_part_time (length_walk_pos (base := base) (M.face d)) hs
        refine Δ.cell_notMem (M.face (M.flip d)) w hwo ?_
        rw [← hg, Δ.cell_rim _ j u (Ico_subset_Icc_self hu)]
        exact .inr (mem_iUnion.2 ⟨_, u, Ico_subset_Icc_self hu, rfl⟩)
      have hf : M.face (M.flip d) = M.face d := by
        by_contra hf
        exact Δ.cell_disjoint _ _ hf w hwo z hzo hg.symm
      rw [hf] at hg
      have hzw : z = w := Δ.cell_injOn _ hzo hwo hg
      have h3 := hρd d hf
      have h4 := hρd (M.flip d) (by rw [M.flip_flip]; exact hf.symm)
      rw [M.flip_flip, dist_comm (q (M.flip d))] at h4
      have h5 := hlball (M.flip d) _ hx
      rw [Metric.mem_ball] at h5 hzρ
      have := dist_triangle (q d) z (q (M.flip d))
      rw [hzw] at hzρ this
      rw [dist_comm] at hzρ
      linarith
  choose r hr hnear using hnear
  -- the rest is inside
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hη : ∀ f, ∃ η ∈ Ioo (0 : ℝ) (1 / 4), ∀ z ∈ unitSquare, Δ.cell f z ∈ G.support →
      (∀ d, M.face d = f → z ∉ Metric.ball (q d) (r d)) →
        z.re ∈ Ioo η (1 - η) ∧ z.im ∈ Ioo η (1 - η) := by
    intro f
    set P := {z ∈ unitSquare | Δ.cell f z ∈ G.support} \
      ⋃ d ∈ {d | M.face d = f}, Metric.ball (q d) (r d) with hP
    have hPc : IsCompact P :=
      (isCompact_unitSquare.of_isClosed_subset
        ((continuousOn_cell Δ f).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed
          hsupp.isClosed) fun z hz => hz.1).diff (isOpen_biUnion fun d _ => Metric.isOpen_ball)
    have hPo : P ⊆ openUnitSquare := by
      rintro z ⟨⟨hz, hzs⟩, hzb⟩
      by_contra hzo
      obtain ⟨s, hs, rfl⟩ := exists_rim_eq ⟨hz, hzo⟩
      obtain ⟨j, u, hu, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) hs
      obtain ⟨d, hd⟩ := H'.exists_of_mem_skeleton hzs (by
        rw [Δ.cell_rim f j u (Ico_subset_Icc_self hu)]
        exact .inr (mem_iUnion.2 ⟨_, u, Ico_subset_Icc_self hu, rfl⟩))
      obtain ⟨j', u', he, hj⟩ := eq_side_of_cell_eq_arc Δ hz (H.exit d).place_mem hd
      obtain ⟨d', hd', hu'⟩ : ∃ d', (_root_.StringNet.walk M (base.1 f)).get j' = d' ∧
          u' = place d' := by
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨d, h1, h2⟩
        · exact ⟨M.flip d, h1, h2.trans (H'.flip d).2.1.symm⟩
      have hf : M.face d' = f := hd' ▸ face_side f j'
      refine hzb (mem_biUnion (t := fun d => Metric.ball (q d) (r d)) hf ?_)
      suffices h : q d' = rim (((j : ℕ) + u) /
          (_root_.StringNet.walk M (base.1 f)).length) by
        rw [← h]; exact Metric.mem_ball_self (hr d')
      rw [he]
      have hidx : (sideIndex base d' : ℕ) = j' := by
        subst hf
        exact congrArg Fin.val (side_injective _ ((get_sideIndex d').trans hd'.symm))
      simp only [hqdef, sideCone, rimCone_real, sideStart, sideDuration, hidx, hf, hu']
      congr 1
      ring
    rcases P.eq_empty_or_nonempty with hne | hne
    · exact ⟨1 / 8, by constructor <;> norm_num, fun z hz hzs hzb => absurd
        (show z ∈ P from ⟨⟨hz, hzs⟩, by simpa using hzb⟩) (by simp [hne])⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hPc.exists_isMinOn hne
      (show Continuous fun z : ℂ => min (min z.re (1 - z.re)) (min z.im (1 - z.im))
        by fun_prop).continuousOn
    set m := min (min z₀.re (1 - z₀.re)) (min z₀.im (1 - z₀.im)) with hm
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hPo hz₀
    have hm0 : 0 < m := lt_min (lt_min a1 (by linarith)) (lt_min a3 (by linarith))
    refine ⟨min (m / 2) (1 / 8), ⟨lt_min (half_pos hm0) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun z hz hzs hzb => ?_⟩
    have hz' : m ≤ min (min z.re (1 - z.re)) (min z.im (1 - z.im)) :=
      hmin (show z ∈ P from ⟨⟨hz, hzs⟩, by simpa using hzb⟩)
    simp only [le_min_iff] at hz'
    have := min_le_left (m / 2) (1 / 8 : ℝ)
    exact ⟨⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩,
      by linarith [hz'.2.1], by linarith [hz'.2.2]⟩
  choose η hη hin using hη
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ ∈ Ioo (0 : ℝ) (1 / 4), ∀ f, η₀ ≤ η f := by
    have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ f, x ≤ η f := eventually_all.2 fun f =>
      by filter_upwards [Ioo_mem_nhdsGT (hη f).1] with x hx using hx.2.le
    obtain ⟨x, hx, hx'⟩ := (hpos.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
    exact ⟨x, hx', hx⟩
  refine ⟨η₀, hη₀, l, H', fun f z hz hzs => ?_⟩
  by_cases hzb : ∀ d, M.face d = f → z ∉ Metric.ball (q d) (r d)
  · left
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hin f z hz hzs hzb
    rw [mem_shrunk_iff ⟨hη₀.1, by linarith [hη₀.2]⟩]
    have := hle f
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · push Not at hzb
    obtain ⟨d, rfl, hd⟩ := hzb
    exact .inr ⟨d, rfl, hnear d z ⟨hd, hz⟩ hzs⟩

end BordismPresentation.StringNets
