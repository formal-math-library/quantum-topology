import Canon.BordismPresentation.StringNet.Decomposition
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Layout
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscMove

/-!
# Moving the centres of the cells

The cone map of the square from one inner point to another fixes the rim and carries the rays from
the first point to those from the second. The polygons of a cell decomposition may be read through
such moves, and moves of finitely many disjoint discs are made by one automorphism of the surface.

## Main results

* `BordismPresentation.StringNets.exists_apexMove`: the move from one inner point to another.
* `BordismPresentation.StringNets.exists_recell`: a cell decomposition read through moves.
* `BordismPresentation.StringNets.exists_multiDiscMove`: the moves of finitely many discs at once.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function
open BordismPresentation.StringNet
open scoped Manifold

/-- The corners of the unit square, counterclockwise from `0`. -/
noncomputable def squareCorner : Fin 4 → ℂ :=
  ![0, 1, 1 + Complex.I, Complex.I]

/-- The heights over the four sides of the square. -/
theorem sideHeight_squareCorner (i : Fin 4) (z : ℂ) :
    sideHeight (· + 1) squareCorner i z = ![z.im, 1 - z.re, 1 - z.im, z.re] i := by
  fin_cases i <;> simp [sideHeight, squareCorner, cross]

/-- The corners of the unit square are those of a polygon. -/
theorem isPolygon_squareCorner : IsPolygon univ (· + 1) squareCorner where
  finite := finite_univ
  nonempty := univ_nonempty
  mapsTo := mapsTo_univ _ _
  injOn_next := (add_left_injective 1).injOn
  injOn := by
    intro i _ j _ h
    fin_cases i <;> fin_cases j <;> simp [squareCorner, Complex.ext_iff] at h ⊢
  weak i _ j _ := by
    rw [sideHeight_squareCorner]
    fin_cases i <;> fin_cases j <;> simp [squareCorner]
  strict i _ := by
    refine ⟨i + 2, mem_univ _, ?_⟩
    rw [sideHeight_squareCorner]
    fin_cases i <;> simp [squareCorner]

/-- The square is the polygon of its corners. -/
theorem polygon_squareCorner : polygon univ (· + 1) squareCorner = unitSquare := by
  ext z
  simp [polygon, sideHeight_squareCorner, Fin.forall_fin_succ, unitSquare, Complex.mem_reProdIm]
  tauto

/-- The open square is the inside of the polygon. -/
theorem openPolygon_squareCorner : openPolygon univ (· + 1) squareCorner = openUnitSquare := by
  ext z
  simp [openPolygon, sideHeight_squareCorner, Fin.forall_fin_succ, openUnitSquare,
    Complex.mem_reProdIm]
  tauto

/-- The cone map between two inner points of a polygon carries the ray from the first to a boundary
point to the ray from the second. -/
theorem IsPolygon.coneMap_ray {ι : Type*} {s : Set ι} {next : ι → ι} {pos : ι → ℂ} {c c' z : ℂ}
    (h : IsPolygon s next pos) (hc : c ∈ openPolygon s next pos) (hz : z ∈ polygon s next pos)
    (hz' : z ∉ openPolygon s next pos) {t : ℝ} (ht : 0 ≤ t) :
    coneMap s next pos c pos c' ((1 - t) • c + t • z) = (1 - t) • c' + t • z := by
  obtain ⟨i, hi, hzi⟩ := h.exists_inSector hc z
  obtain ⟨a, b, ha, hb, rfl⟩ := (IsPolygon.inSector_iff hc hi).1 hzi
  have hab : b = 1 - a := by
    have h1 := (h.mem_polygon_iff hc hi ha hb).1.1 hz
    have h2 := mt (h.mem_polygon_iff hc hi ha hb).2.2 hz'
    linarith
  have e : (1 - t) • c + t • (c + a • (pos i - c) + b • (pos (next i) - c)) =
      c + (t * a) • (pos i - c) + (t * b) • (pos (next i) - c) := by module
  rw [e, h.coneMap_combination hc hi (mul_nonneg ht ha) (mul_nonneg ht hb), hab]
  module

/-- **The move of the apex**: a move of the square which fixes the rim and carries the rays from one
inner point to those from another one. -/
theorem exists_apexMove {m m' : ℂ} (hm : m ∈ openUnitSquare) (hm' : m' ∈ openUnitSquare) :
    ∃ g : ℂ ≃ₜ ℂ, IsSquareMove g ∧ IsSquareMove g.symm ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ unitSquare \ openUnitSquare,
        g ((1 - t) • m + t • z) = (1 - t) • m' + t • z := by
  classical
  let F : ℂ → ℂ → ℂ → ℂ := fun c c' z =>
    if z ∈ unitSquare then coneMap univ (· + 1) squareCorner c squareCorner c' z else z
  have hP := isPolygon_squareCorner
  have hray : ∀ {c c' : ℂ}, c ∈ openUnitSquare → ∀ {z : ℂ}, z ∈ unitSquare → z ∉ openUnitSquare →
      ∀ {t : ℝ}, 0 ≤ t → coneMap univ (· + 1) squareCorner c squareCorner c'
        ((1 - t) • c + t • z) = (1 - t) • c' + t • z := fun hc _ hz hz' _ ht =>
    hP.coneMap_ray (openPolygon_squareCorner ▸ hc) (polygon_squareCorner ▸ hz)
      (openPolygon_squareCorner ▸ hz') ht
  have hfix : ∀ {c c' : ℂ}, c ∈ openUnitSquare → ∀ {z : ℂ}, z ∉ openUnitSquare → F c c' z = z := by
    intro c c' hc z hz
    by_cases h : z ∈ unitSquare
    · simpa [F, h] using hray (c' := c') hc h hz zero_le_one
    · simp [F, h]
  have hmem : ∀ {c c' : ℂ}, c ∈ openUnitSquare → c' ∈ openUnitSquare → ∀ {z : ℂ}, z ∈ unitSquare →
      F c c' z ∈ unitSquare := by
    intro c c' hc hc' z hz
    simp only [F, if_pos hz]
    rw [← polygon_squareCorner] at hz ⊢
    exact (hP.coneMap_mem_iff (openPolygon_squareCorner ▸ hc) (openPolygon_squareCorner ▸ hc')
      hP z).1.2 hz
  have hinv : ∀ {c c' : ℂ}, c ∈ openUnitSquare → c' ∈ openUnitSquare → ∀ z,
      F c' c (F c c' z) = z := by
    intro c c' hc hc' z
    by_cases h : z ∈ unitSquare
    · have h' := hmem hc hc' h
      simp only [F, if_pos h] at h' ⊢
      rw [if_pos h']
      exact hP.coneMap_coneMap (openPolygon_squareCorner ▸ hc) (openPolygon_squareCorner ▸ hc') hP z
    · simp [F, h]
  have hcont : ∀ {c c' : ℂ}, c ∈ openUnitSquare → Continuous (F c c') := by
    intro c c' hc
    refine Continuous.if (fun z hz => ?_) (hP.continuous_coneMap (openPolygon_squareCorner ▸ hc))
      continuous_id
    have hz1 : z ∈ unitSquare := isCompact_unitSquare.isClosed.frontier_subset hz
    have hz2 : z ∉ openUnitSquare := fun h => hz.2 (by rwa [← interior_unitSquare] at h)
    simpa using hray (c' := c') hc hz1 hz2 zero_le_one
  have hmove : ∀ {c c' : ℂ}, c ∈ openUnitSquare → c' ∈ openUnitSquare → IsSquareMove (F c c') := by
    intro c c' hc hc'
    refine ⟨fun z hz => hfix hc hz, fun z _ => ⟨1, one_pos,
      Finset.univ.image (sectorMap (· + 1) squareCorner c squareCorner c'), fun a ha => ?_,
      fun w hw => ?_⟩⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact IsPolygon.det_sectorMap_pos (openPolygon_squareCorner ▸ hc)
        (openPolygon_squareCorner ▸ hc') (mem_univ i)
    · obtain ⟨i, -, e⟩ := hP.exists_coneMap_eq (openPolygon_squareCorner ▸ hc)
        (pos' := squareCorner) (c' := c') w
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), (if_pos hw.1).trans e⟩
  refine ⟨⟨⟨F m m', F m' m, hinv hm hm', hinv hm' hm⟩, hcont hm, hcont hm'⟩, hmove hm hm',
    hmove hm' hm, fun t ht z hz => ?_⟩
  have hin : (1 - t) • m + t • z ∈ unitSquare := isPiece_unitSquare.convex
    (openUnitSquare_subset hm) hz.1 (by linarith [ht.2]) ht.1 (by ring)
  exact (if_pos hin).trans (hray hm hz.1 hz.2 ht.1)

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- A piecewise-linear map of the square after a move of the square is piecewise linear. -/
theorem isPLMap_comp_squareMove {h : ℂ → S} (hh : PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict h))
    {g : ℂ ≃ₜ ℂ} (hg : IsSquareMove g) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict fun z => h (g z)) := by
  have hm := (hg.mapsTo g.injective).2
  have hc : Continuous fun p : unitSquare => (⟨g p, hm p.2⟩ : unitSquare) :=
    (g.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨hh.1.comp hc, fun e he p hp => ?_⟩
  obtain ⟨r, hr, A, -, hA⟩ := hg.2 p p.2
  exact PL.IsAffineSelectionAt.comp (κ := (Subtype.val : unitSquare → ℂ))
    (f' := fun p : unitSquare => (⟨g p, hm p.2⟩ : unitSquare))
    (g := fun y : unitSquare => (𝓘(ℝ, ℂ)) (e (h y))) (hh.2 e he ⟨g p, hm p.2⟩ hp)
    ⟨Subtype.val ⁻¹' Metric.ball p.1 r,
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr), A,
      fun y hy => hA y ⟨y.2, hy⟩⟩ hc.continuousAt

/-- Near a point of the open square a move is a selection among affine maps of positive
determinant. -/
theorem IsSquareMove.isSignedAffineSelectionAt {g : ℂ → ℂ} (hg : IsSquareMove g) {z : ℂ}
    (hz : z ∈ openUnitSquare) : PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) g z := by
  obtain ⟨r, hr, A, hdet, hA⟩ := hg.2 z (openUnitSquare_subset hz)
  refine ⟨openUnitSquare ∩ Metric.ball z r, inter_mem (isOpen_openUnitSquare.mem_nhds hz)
    (Metric.ball_mem_nhds z hr), A, fun a ha => by simpa using hdet a ha,
    fun w hw => hA w ⟨openUnitSquare_subset hw.1, hw.2⟩⟩

/-- **A cell decomposition read through moves**: the polygons of the faces may be composed with
moves of the square. -/
theorem exists_recell {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
    {g : F → ℂ ≃ₜ ℂ} (hg : ∀ f, IsSquareMove (g f)) :
    ∃ Δ' : CellDecomposition σ M base, Δ'.point = Δ.point ∧ Δ'.arc = Δ.arc ∧
      ∀ f z, Δ'.cell f z = Δ.cell f (g f z) := by
  have hm := fun f => ((hg f).mapsTo (g f).injective).1
  exact ⟨{ Δ with
    cell := fun f z => Δ.cell f (g f z)
    isPLMap_cell := fun f => isPLMap_comp_squareMove (Δ.isPLMap_cell f) (hg f)
    cell_injOn := fun f => (Δ.cell_injOn f).comp (g f).injective.injOn (hm f)
    cell_positive := fun f z hz => isPositiveAt_comp (Δ.cell_positive f _ (hm f hz))
      (g f).continuous.continuousAt ((hg f).isSignedAffineSelectionAt hz)
    cell_rim := fun f j t ht => by
      have hj : (j.1 : ℝ) + 1 ≤ (_root_.StringNet.walk M (base.1 f)).length := by
        exact_mod_cast j.2
      have h0 : (0 : ℝ) < (_root_.StringNet.walk M (base.1 f)).length :=
        (by positivity : (0 : ℝ) < j.1 + 1).trans_le hj
      rw [(hg f).1 _ (rim_mem ⟨by have := ht.1; positivity,
        (div_le_one h0).2 (by linarith [ht.2])⟩).2]
      exact Δ.cell_rim f j t ht
    cell_notMem := fun f z hz => Δ.cell_notMem f _ (hm f hz)
    cell_disjoint := fun f f' h z hz z' hz' => Δ.cell_disjoint f f' h _ (hm f hz) _ (hm f' hz')
    cover := fun x => (Δ.cover x).imp_right fun hx => by
      obtain ⟨f, z, hz, rfl⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨f, (g f).symm z, ?_, by simp⟩
      by_contra h
      have := (hg f).1 _ h
      rw [(g f).apply_symm_apply] at this
      exact h (this ▸ hz) }, rfl, rfl, fun _ _ => rfl⟩

/-- **Moves of finitely many discs**: moves of the square carried to the surface by finitely many
disjoint discs are made by one automorphism of the surface. -/
theorem exists_multiDiscMove [T2Space S] {A : Type*} [Finite A] {h : A → ℂ → S}
    (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
    (hdisj : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare))
    {g : A → ℂ ≃ₜ ℂ} (hg : ∀ a, IsSquareMove (g a)) (hg' : ∀ a, IsSquareMove (g a).symm) :
    ∃ φ : S ≃ₜ S, IsSurfaceAut σ φ ∧ (∀ a, ∀ z ∈ unitSquare, φ (h a z) = h a (g a z)) ∧
      ∀ x, (∀ a, x ∉ h a '' openUnitSquare) → φ x = x := by
  classical
  cases nonempty_fintype A
  suffices H : ∀ B : Finset A, ∃ φ : S ≃ₜ S, IsSurfaceAut σ φ ∧
      (∀ a ∈ B, ∀ z ∈ unitSquare, φ (h a z) = h a (g a z)) ∧
      ∀ x, (∀ a ∈ B, x ∉ h a '' openUnitSquare) → φ x = x by
    obtain ⟨φ, hφ, h1, h2⟩ := H Finset.univ
    exact ⟨φ, hφ, fun a => h1 a (Finset.mem_univ a), fun x hx => h2 x fun a _ => hx a⟩
  intro B
  induction B using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl S, IsSurfaceAut.refl, by simp, fun _ _ => rfl⟩
  | insert b B hb ih =>
    obtain ⟨φ, hφ, h1, h2⟩ := ih
    obtain ⟨ψ, hψ, h3, h4⟩ := exists_discMove (hd b) (hg b) (hg' b)
    refine ⟨φ.trans ψ, hφ.trans hψ, fun a ha z hz => ?_, fun x hx => ?_⟩
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [h2 _ fun a' ha' h' => disjoint_left.1 (hdisj (show a ≠ a' from fun e => hb (e ▸ ha')))
          (mem_image_of_mem (h a) hz) (image_mono openUnitSquare_subset h'), h3 z hz]
      · rw [h1 a ha z hz, h4 _ fun h' => disjoint_left.1 (hdisj (show a ≠ b from fun e =>
          hb (e ▸ ha))) (mem_image_of_mem (h a) (((hg a).mapsTo (g a).injective).2 hz))
          (image_mono openUnitSquare_subset h')]
    · rw [Homeomorph.trans_apply, h2 x fun a ha => hx a (Finset.mem_insert_of_mem ha),
        h4 x (hx b (Finset.mem_insert_self b B))]

end BordismPresentation.StringNets
