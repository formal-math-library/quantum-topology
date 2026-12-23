/-
Maps of the cube onto the boxes of the balls.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Balls
import Canon.Lemmas.DefectTQFT.Gray.Cells.Turned
import Canon.Lemmas.DefectTQFT.Gray.Drawing.CrossingMovie
import Canon.Lemmas.DefectTQFT.Gray.Engine.KeepsMarks
import Canon.Lemmas.DefectTQFT.Gray.Frame.VCompForm
import Canon.Lemmas.DefectTQFT.Gray.Lanes.BoxNormal
import Canon.Lemmas.DefectTQFT.Gray.Rigid.StraightCells
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Identity

/-!
# Maps of the cube onto the boxes of the balls

For each ball of a presentation a map carries the cube onto its box, keeping the faces and, on
the faces of the last two coordinates, the lines along the first axis, so that near the boundary
the picture of the box comes from a flat picture with the sphere of the ball on the boundary.
A collar on a sphere, pushed along such a map, is the collar of the ball.

## Main definitions and results

* `DefectTQFT.IsCollarFrame`, `DefectTQFT.IsBallFrame`,
  `DefectTQFT.IsCellFrame.exists_isBallFrame`.
* `DefectTQFT.exists_isBallFrame_idBall`, `DefectTQFT.exists_isBallFrame_vcomp`,
  `DefectTQFT.exists_isBallFrame_hcomp`, `DefectTQFT.exists_isBallFrame_box`,
  `DefectTQFT.exists_isBallFrame_crossing`.
* `DefectTQFT.exists_isBallFrame_evBall`, `DefectTQFT.exists_isBallFrame_coevBall`,
  `DefectTQFT.exists_isCollarFrame_straightening`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u}

/-- The map `F` carries the cube onto the box of the given size, face to face; in the margin of
width `2 δ` it keeps the marks from the flat picture `ν`, which is `ν₀` on the boundary, to
`μ`. -/
structure IsCollarFrame (ν₀ : (Fin 3 → ℝ) → Mark L) (size : Fin 3 → ℝ)
    (μ : (Fin 3 → ℝ) → Mark L) (F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (δ : ℝ)
    (ν : (Fin 3 → ℝ) → Mark L) : Prop where
  image_cube : F '' Icc 0 1 = Icc 0 size
  face : ∀ q ∈ cubeBoundary, ∀ i, (q i = 0 → F q i = 0) ∧ (q i = 1 → F q i = size i)
  pos : 0 < δ
  le : δ ≤ 1 / 8
  flat : IsFlat δ ν
  eqOn : EqOn ν ν₀ cubeBoundary
  keeps : KeepsMarks F {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ} ν μ
  volume : IsVolume {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ} (markLabel ν)
    (markVolume ν fun _ => [])

/-- A collar frame that on the faces of the last two coordinates carries lines along the first
axis to such lines. -/
structure IsBallFrame (ν₀ : (Fin 3 → ℝ) → Mark L) (size : Fin 3 → ℝ)
    (μ : (Fin 3 → ℝ) → Mark L) (F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (δ : ℝ)
    (ν : (Fin 3 → ℝ) → Mark L) : Prop extends IsCollarFrame ν₀ size μ F δ ν where
  lines : ∀ k : Fin 2 × Bool, ∀ q ∈ cubeFacet (k.1.succ, k.2), ∀ q' ∈ cubeFacet (k.1.succ, k.2),
    (∀ j, j ≠ 0 → q' j = q j) → ∀ j, j ≠ 0 → F q' j = F q j

/-- A frame around the holes of a picture that carries the cube onto the box is a map of the balls if
the picture is flat along it with the sphere `ν₀` on the boundary. -/
theorem IsCellFrame.exists_isBallFrame_of_eq {ν₀ μ : (Fin 3 → ℝ) → Mark L}
    {size : Fin 3 → ℝ} {holes : List (Fin 3 → ℝ)} {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    {lo hi : Fin 3 → ℝ} (hF : IsCellFrame F lo hi) (e0 : F 0 = 0) (e1 : F 1 = size)
    (hholes : ∀ p ∈ holes, ∀ i, lo i ≤ p i + 1 / 4 ∧ p i + 3 / 4 ≤ hi i)
    (hμ : IsBentPicture μ (boxWithHoles size holes)) {δ : ℝ} (h0 : 0 < δ) (h8 : δ ≤ 1 / 8)
    (hflat : IsFlat δ fun q => μ (F q)) (hbd : EqOn (fun q => μ (F q)) ν₀ cubeBoundary) :
    ∃ δ', IsBallFrame ν₀ size μ F δ' fun q => μ (F q) := by
  obtain ⟨ε, hε, hdepth⟩ := hF.exists_depth
  have hcube : ∀ q, q ∈ Icc (0 : Fin 3 → ℝ) 1 ↔ F q ∈ Icc (0 : Fin 3 → ℝ) size := fun q => by
    constructor
    · exact fun h => ⟨fun i =>
          (congrFun e0 i).symm.le.trans ((hF.zero_apply_le_iff q i).2 (h.1 i)),
        fun i => ((hF.apply_le_one_iff q i).2 (h.2 i)).trans (congrFun e1 i).le⟩
    · exact fun h => ⟨fun i => (hF.zero_apply_le_iff q i).1 ((congrFun e0 i).le.trans (h.1 i)),
        fun i => (hF.apply_le_one_iff q i).1 ((h.2 i).trans (congrFun e1 i).symm.le)⟩
  refine ⟨min δ (ε / 4), ?_⟩
  have hsub : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * min δ (ε / 4)} ⊆
      F ⁻¹' boxWithHoles size holes := fun q ⟨hq, hd⟩ => by
    have hout : F q ∉ Icc lo hi := fun h => by
      linarith [hdepth q h, min_le_right δ (ε / 4)]
    have hb := (hcube q).1 ⟨fun i => (hq i).1, fun i => (hq i).2⟩
    refine ⟨fun i => ⟨hb.1 i, hb.2 i⟩, fun p hp => ?_⟩
    by_contra hn
    simp only [not_exists, not_or, not_le] at hn
    exact hout ⟨fun i => by linarith [(hholes p hp i).1, (hn i).1],
      fun i => by linarith [(hholes p hp i).2, (hn i).2]⟩
  exact
    { image_cube := by
        ext r
        refine ⟨?_, fun h => ⟨F.symm r, (hcube _).2 ?_, F.apply_symm_apply r⟩⟩
        · rintro ⟨q, hq, rfl⟩
          exact (hcube q).1 hq
        · rwa [F.apply_symm_apply]
      face := fun q _ i => ⟨fun h => (hF.apply_zero q i h).trans (congrFun e0 i),
        fun h => (hF.apply_one q i h).trans (congrFun e1 i)⟩
      lines := fun _ _ _ _ _ e => hF.toIsTriangular.apply_eq_of_line e
      pos := lt_min h0 (by linarith)
      le := (min_le_left _ _).trans h8
      flat := hflat.mono (le_min h0.le (by linarith)) (min_le_left _ _) (by linarith)
      eqOn := hbd
      keeps := hF.toIsTriangular.keepsMarks fun _ _ => rfl
      volume := (hμ.comp_triangular hF.toIsTriangular (mapsTo_preimage _ _)
        subset_rfl).isTame.isVolume.mono hsub }

/-- A frame around the holes of a picture that does not see beyond their core, along which it is
flat with the sphere `ν₀` on the boundary, gives a map of the cube onto the box. -/
theorem IsCellFrame.exists_isBallFrame {ν₀ μ : (Fin 3 → ℝ) → Mark L}
    {size : Fin 3 → ℝ} {holes : List (Fin 3 → ℝ)} {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    {lo hi : Fin 3 → ℝ} (hF : IsCellFrame F lo hi) (hlo : ∀ i, 0 < lo i)
    (hhi : ∀ i, hi i < size i)
    (hholes : ∀ p ∈ holes, ∀ i, lo i ≤ p i + 1 / 4 ∧ p i + 3 / 4 ≤ hi i)
    (hclamp : ∀ r, μ (boxClamp lo hi r) = μ r)
    (hμ : IsBentPicture μ (boxWithHoles size holes)) {δ : ℝ} (h0 : 0 < δ) (h8 : δ ≤ 1 / 8)
    (hflat : IsFlat δ fun q => μ (F q)) (hbd : EqOn (fun q => μ (F q)) ν₀ cubeBoundary) :
    ∃ (F' : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (δ' : ℝ),
      IsBallFrame ν₀ size μ F' δ' fun q => μ (F' q) := by
  obtain ⟨F', hF', e0, e1, hcl, -, -⟩ := hF.exists_renormalise hlo hhi
  have hμF : (fun q => μ (F' q)) = fun q => μ (F q) := funext fun q => by
    rw [← hclamp (F' q), hcl, hclamp]
  exact ⟨F', hF'.exists_isBallFrame_of_eq e0 e1 hholes hμ h0 h8 (hμF ▸ hflat) (hμF ▸ hbd)⟩

/-- A flat picture with the sphere `ν₀` on the boundary of the cube is its own frame. -/
theorem isBallFrame_refl {ν₀ μ : (Fin 3 → ℝ) → Mark L} {δ : ℝ} (h0 : 0 < δ) (h8 : δ ≤ 1 / 8)
    (hμ : IsBentPicture μ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}) (hflat : IsFlat δ μ)
    (hbd : EqOn μ ν₀ cubeBoundary) :
    IsBallFrame ν₀ ![1, 1, 1] μ (Homeomorph.refl _) δ μ where
  image_cube := by
    rw [show (![1, 1, 1] : Fin 3 → ℝ) = 1 from funext fun i => by fin_cases i <;> rfl]
    exact image_id _
  face q _ i := ⟨id, fun h => h.trans (by fin_cases i <;> rfl)⟩
  lines _ _ _ _ _ e := e
  pos := h0
  le := h8
  flat := hflat
  eqOn := hbd
  keeps := KeepsMarks.refl fun _ _ => rfl
  volume := hμ.isTame.isVolume.mono fun _ hq => hq.1

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G}

/-- The ball of an identity has a frame. -/
theorem exists_isBallFrame_idBall (hglyph : glyph.IsLineOrTurn) {f g : SurfaceWord A.data a b}
    (X : StepSequence G f g) :
    ∃ δ, IsBallFrame (sphereMark glyph X X) ![1, 1, 1] (productMark glyph X) (Homeomorph.refl _) δ
      (productMark glyph X) := by
  obtain ⟨η, hη, hη₄, hX⟩ := X.exists_margin glyph
  refine ⟨η / 2, isBallFrame_refl (half_pos hη) (by linarith)
    ((X.isRegularPicture glyph hglyph).mono (subset_univ _)).isBent
    (StepSequence.HasMargin.isFlat (hX η le_rfl) (by linarith)) fun q hq => ?_⟩
  have h := eqOn_heightSwitch (hX η le_rfl) (hX η le_rfl) hη.le (by linarith)
    (le_refl (0 : ℝ)) one_pos hq
  rwa [heightSwitch_self] at h

/-- The ball of vertical composition has a frame. -/
theorem exists_isBallFrame_vcomp (hglyph : glyph.IsLineOrTurn) {f g : SurfaceWord A.data a b}
    (X Y W : StepSequence G f g) :
    ∃ F δ, IsBallFrame (sphereMark glyph X W) ![1, 1, 2] (vcompMark glyph X Y W) F δ
      fun q => vcompMark glyph X Y W (F q) := by
  obtain ⟨η, hη, hη₄, hX⟩ := X.exists_margin glyph
  obtain ⟨η', hη', -, hW⟩ := W.exists_margin glyph
  set ξ := min η η'
  have hξ : 0 < ξ := lt_min hη hη'
  have hξ₄ : ξ ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  obtain ⟨F₀, hF, hFq⟩ := exists_gridFrame (n := 0) one_pos three_pos
    (isLineCoord_cellCoord hξ hξ₄) (isColumnTime_cellCoord hξ hξ₄) isLineCoord_rows
  obtain ⟨δ, h0, h32, hflat, hbd⟩ := exists_flat_vcompCells (Y := Y) glyph hξ hξ₄
    (hX _ (min_le_left _ _)) (hW _ (min_le_right _ _)) hFq
  obtain ⟨κ, hκA, hκ⟩ := exists_cellScale
  have hFκ := hF.trans_axisBox hκA (lo' := fun _ => 1 / 4) (hi' := ![3 / 4, 3 / 4, 7 / 4])
    (funext fun i => by simp [hκ]; norm_num)
    (funext fun i => by fin_cases i <;> simp [hκ] <;> norm_num)
  have hmark : (fun q => vcompMark glyph X Y W ((F₀.trans κ) q)) =
      fun q => besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W) (F₀ q) :=
    funext fun q => vcompMark_cellScale glyph X Y W hκ (F₀ q)
  exact hFκ.exists_isBallFrame (fun _ => by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun p hp i => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> fin_cases i <;> simp <;> norm_num)
    (vcompMark_boxClamp glyph X Y W) (isRegularPicture_vcompMark glyph hglyph X Y W _).isBent h0
    (by linarith) (hmark.symm ▸ hflat) (hmark.symm ▸ hbd)

/-- The ball of horizontal composition has a frame. -/
theorem exists_isBallFrame_hcomp (hglyph : glyph.IsLineOrTurn) {f g h : SurfaceWord A.data a b}
    (X X' : StepSequence G f g) (Y Y' : StepSequence G g h) :
    ∃ F δ, IsBallFrame (sphereMark glyph (X.comp Y) (X'.comp Y')) ![1, 2, 1]
      (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y')) F δ
        fun q => hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') (F q) := by
  obtain ⟨η₁, hη₁, hη₁₄, hX⟩ := X.exists_margin glyph
  obtain ⟨η₂, hη₂, -, hX'⟩ := X'.exists_margin glyph
  obtain ⟨η₃, hη₃, -, hY⟩ := Y.exists_margin glyph
  obtain ⟨η₄, hη₄, -, hY'⟩ := Y'.exists_margin glyph
  set ξ := min (min η₁ η₂) (min η₃ η₄)
  have hξ : 0 < ξ := lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄)
  have hξ₄ : ξ ≤ 1 / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans hη₁₄
  obtain ⟨τ, hτ, bottom, top, hτz, -, y₀, hy₀, hτy⟩ :=
    StepSequence.exists_hcompTime glyph X X' Y Y'
  have ha := isLineCoord_cellCoord hξ hξ₄
  obtain ⟨F₀, hF, hFq⟩ := exists_gridFrame one_pos one_pos ha hτ ha
  obtain ⟨δ, h0, h8, hflat, hbd⟩ := exists_flat_hcompCells glyph hξ hξ₄
    (hX _ ((min_le_left _ _).trans (min_le_left _ _)))
    (hX' _ ((min_le_left _ _).trans (min_le_right _ _)))
    (hY _ ((min_le_right _ _).trans (min_le_left _ _)))
    (hY' _ ((min_le_right _ _).trans (min_le_right _ _))) hτ bottom top hτz hy₀ hτy hFq
  obtain ⟨κ, hκA, hκ⟩ := exists_cellScale
  have hFκ := hF.trans_axisBox hκA (lo' := fun _ => 1 / 4) (hi' := ![3 / 4, 7 / 4, 3 / 4])
    (funext fun i => by simp [hκ]; norm_num)
    (funext fun i => by fin_cases i <;> simp [hκ] <;> norm_num)
  have hmark :
      (fun q => hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') ((F₀.trans κ) q)) =
      fun q => besideMark 1 0 (sphereCell glyph Y Y') (sphereCell glyph X X') (F₀ q) :=
    funext fun q => hcompMark_cellScale glyph X X' Y Y' hκ (F₀ q)
  exact hFκ.exists_isBallFrame (fun _ => by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun p hp i => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> fin_cases i <;> simp <;> norm_num)
    (hcompMark_boxClamp glyph X X' Y Y')
    (isRegularPicture_hcompMark glyph hglyph X X' Y Y' _).isBent h0 h8
    (hmark.symm ▸ hflat) (hmark.symm ▸ hbd)

section Box

variable {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- The ball of a Gray product has a frame. -/
theorem exists_isBallFrame_box (hglyph : glyph.IsLineOrTurn) (X X' : StepSequence G f f')
    (Y Y' : StepSequence G g g') :
    ∃ F δ, IsBallFrame (sphereMark glyph (X.box Y) (X'.box Y')) ![2, 2, 1]
      (boxMark glyph X X' Y Y') F δ fun q => boxMark glyph X X' Y Y' (F q) := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, hVS⟩ := exists_isBoxChart glyph hB X Y
  obtain ⟨V', S', hVS'⟩ := exists_isBoxChart glyph hB X' Y'
  obtain ⟨Φ, hΦ, -, -, -, below, above, hex⟩ := hVS.exists_frame glyph hB hVS'
  obtain ⟨c₀, hc₀, hc₈, hm⟩ := exists_stretch_margin glyph (X.box Y) (X'.box Y')
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := c₀) (by linarith)
  obtain ⟨hF, hd, hbd, -⟩ := isCellFrame_stretch (lo := ![1 / 4, 1 / 4, 1 / 4])
    (hi := ![7 / 4, 7 / 4, 3 / 4]) glyph hglyph (fun i => by fin_cases i <;> norm_num) hΦ below
    above hex hc₀ (by linarith) hσA hσ (hm c₀ hc₀.le le_rfl)
  exact hF.exists_isBallFrame (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun p hp i => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> fin_cases i <;> norm_num)
    (boxMark_boxClamp glyph X X' Y Y') (isRegularPicture_boxMark glyph hglyph X X' Y Y' _).isBent
    (half_pos hc₀) (by linarith) hd.flat hbd

/-- The crossing cube has a frame. -/
theorem exists_isBallFrame_crossing (hglyph : glyph.IsLineOrTurn) (X : StepSequence G f f')
    (Y : StepSequence G g g') :
    ∃ F δ ν, IsBallFrame
      (sphereMark glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))))
      ![2, 2, 1] (crossingMark glyph X Y) F δ ν := by
  obtain ⟨δ₀, h0, h16, hδ₀⟩ := exists_crossingMovie glyph hglyph X Y
  obtain ⟨ha, E, T, -, hreg, hflat, hbd, -, -, -, hkeep, hbox, U, hU, hUs⟩ := hδ₀ δ₀ h0 le_rfl
  set ν := movieMark 1 (crossCells glyph X Y) crossTime ha E
  set s : Fin 3 → ℝ := ![2, 2, 1]
  have hFU : ∀ q, T.symm q = s * U.symm q := fun q => by
    rw [T.symm_apply_eq, ← hU, U.apply_symm_apply]
  have hIcc : boxWithHoles s [] = Icc 0 s := by
    ext r
    simp [boxWithHoles, Pi.le_def, forall_and]
  refine ⟨T.symm, δ₀, ν, ?_⟩
  exact
    { image_cube := by
        rw [← hbox, ← hIcc, ← image_comp, T.symm_comp_self, image_id]
      face := fun q hq i => by
        obtain ⟨π, hπ⟩ := mem_iUnion.1 (mem_cubeBoundary_iff_mem_cubeFrontier.1 hq)
        constructor <;> intro e <;> rw [hFU, Pi.mul_apply]
        · rw [((hUs.facetPair π).inv_mem (i, false) ⟨hπ, hπ.1, e⟩).2]
          simp
        · rw [((hUs.facetPair π).inv_mem (i, true) ⟨hπ, hπ.1, e⟩).2]
          simp
      lines := fun k q hq q' hq' hl j hj => by
        obtain ⟨α, β, hst, hαβ⟩ := hUs.exists_stripSymmetry k
          (lab := fun _ => (⟨3, a⟩ : Σ i, D.Label i)) (fun _ _ => rfl) fun _ _ _ => rfl
        have hp : ∀ {r}, r ∈ cubeFacet (k.1.succ, k.2) →
            U.symm r ∈ cubeFacet (k.1.succ, k.2) := fun hr =>
          (hUs.facetPair (k.1.succ, k.2)).inv_mem _ ⟨hr, hr⟩
        have hb : ∀ {r}, r ∈ cubeFacet (k.1.succ, k.2) →
            β (U.symm r (levelCoord k)) = r (levelCoord k) := fun {r} hr => by
          rw [← (hαβ _ (hp hr)).2, U.apply_symm_apply]
        have key : U.symm q' j = U.symm q j := by
          by_cases hjl : j = levelCoord k
          · subst hjl
            exact hst.strictMono_snd.injective (by rw [hb hq', hb hq, hl _ hj])
          · have e := facePoint_self (hp hq')
            have e' := facePoint_self (hp hq)
            rw [← e, ← e']
            simp [facePoint, hj, hjl]
        rw [hFU, hFU, Pi.mul_apply, Pi.mul_apply, key]
      pos := h0
      le := by linarith
      flat := hflat
      eqOn := hbd
      keeps := (hkeep.symm (isTame_crossingMark glyph hglyph X Y _) hbox).mono
        fun q hq => ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩
      volume := hreg.isTame.isVolume.mono fun q hq => ⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩ }

end Box

section Bends

variable {f g : SurfaceWord A.data a b} (X : FoldedSequence f g)

/-- The arch has a frame. -/
theorem exists_isBallFrame_evBall :
    ∃ δ, IsBallFrame
      (sphereMark FoldedLabel.glyph (StepSequence.comp X (FoldedSequence.dagger X)) .nil)
      ![1, 1, 1] (evMark X) (Homeomorph.refl _) δ (evMark X) := by
  obtain ⟨ξ, hξ, hξ₄, hX⟩ := X.exists_margin FoldedLabel.glyph
  set η := min (1 / 8) (ξ / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hξ)
  have hη₈ : η ≤ 1 / 8 := min_le_left _ _
  have hinv := evMark_marginClamp X (η := η) (hX _ (by linarith [min_le_right (1 / 8) (ξ / 2)]))
    hη.le hη₈
  refine ⟨η / 2, isBallFrame_refl (half_pos hη) (by linarith) (isBentPicture_evMark X)
    (fun q _ => ?_) (eqOn_evMark X)⟩
  rw [← hinv, ← hinv (flatPoint (η / 2) q)]
  exact congrArg _ (funext fun i => by simp only [flatPoint, marginClamp]; grind)

/-- The valley has a frame. -/
theorem exists_isBallFrame_coevBall :
    ∃ δ, IsBallFrame
      (sphereMark FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X))
      ![1, 1, 1] (coevMark X) (Homeomorph.refl _) δ (coevMark X) := by
  obtain ⟨ξ, hξ, hξ₄, hX⟩ := X.exists_margin FoldedLabel.glyph
  set η := min (1 / 8) (ξ / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hξ)
  have hη₈ : η ≤ 1 / 8 := min_le_left _ _
  have hinv := coevMark_marginClamp X (η := η) (hX _ (by linarith [min_le_right (1 / 8) (ξ / 2)]))
    hη.le hη₈
  refine ⟨η / 2, isBallFrame_refl (half_pos hη) (by linarith) (isBentPicture_coevMark X)
    (fun q _ => ?_) (eqOn_coevMark X)⟩
  rw [← hinv, ← hinv (flatPoint (η / 2) q)]
  exact congrArg _ (funext fun i => by simp only [flatPoint, marginClamp]; grind)

end Bends

/-- The straight cube of a triangulator has a frame that pulls the Z on the bottom straight and
fixes the rest of the boundary. -/
theorem exists_isCollarFrame_straightening (f : SurfaceWord A.data a b) :
    ∃ F δ ν, IsCollarFrame
        (sphereMark FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f))
        ![1, 1, 1] (productMark FoldedLabel.glyph (FoldedSequence.straight f)) F δ ν ∧
      ∀ q ∈ cubeBoundary, OnTopOrEnds q → F q = q := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  obtain ⟨θ, -, -, hθ⟩ := exists_isDiagramMap_zorro_straight f
  obtain ⟨η, hη, hη₄, hm⟩ := exists_hasMargin (glyph := FoldedLabel.glyph)
    [FoldedSequence.zorro f, FoldedSequence.straight f]
  -- pulled straight inside the margins
  set k := marginSqueeze η (1 / 2) with hk
  have hk0 : k 0 = η / 2 := by simp only [hk, marginSqueeze, marginClamp]; grind
  have hk1 : k 1 = 1 - η / 2 := by simp only [hk, marginSqueeze, marginClamp]; grind
  have hsame : ∀ {f' g' : SurfaceWord A.data a b} {Z : FoldedSequence f' g'},
      Z.HasMargin FoldedLabel.glyph η → ∀ x y,
        Z.drawing FoldedLabel.glyph (k x) (k y) = Z.drawing FoldedLabel.glyph x y :=
    fun hZ x y => by
      rw [hZ, hk, marginClamp_marginSqueeze (by linarith) (by norm_num),
        marginClamp_marginSqueeze (by linarith) (by norm_num), ← hZ]
  obtain ⟨θ', hθ', hout, -⟩ := hθ.exists_conj (isPiecewiseAffine_marginSqueeze η (1 / 2))
    (strictMono_marginSqueeze (by norm_num)) (surjective_marginSqueeze (by linarith) (by norm_num))
    (by rw [← hk, hk0]; linarith) (by rw [← hk, hk1]; linarith)
    (hsame (hm η le_rfl (FoldedSequence.zorro f) (by simp)))
    (hsame (hm η le_rfl (FoldedSequence.straight f) (by simp)))
    ((FoldedSequence.zorro f).isRegularPicture FoldedLabel.glyph hglyph).isTame
    ((FoldedSequence.straight f).isRegularPicture FoldedLabel.glyph hglyph).isTame
  rw [← hk, hk0, hk1] at hout
  obtain ⟨F, δ, ν, -, -, himg, h0, h4, hflat, hbd, hreg, hkeep, hturn⟩ :=
    exists_turnedFrame (half_pos hη) hθ' hout
  have htop : ∀ q, turnFace true (Homeomorph.refl (ℝ × ℝ)) q = q := fun q => by
    funext i
    fin_cases i <;> simp [turnFace] <;> split_ifs <;> simp
  have hsub : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * min (δ / 2) (1 / 8)} ⊆
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} :=
    fun q hq => ⟨hq.1, hq.2.trans (by linarith [min_le_left (δ / 2) (1 / 8)])⟩
  have hone : (![1, 1, 1] : Fin 3 → ℝ) = 1 := funext fun i => by fin_cases i <;> rfl
  have hI : Icc (0 : Fin 3 → ℝ) 1 = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
    ext q; simp [Pi.le_def, forall_and]
  refine ⟨F, min (δ / 2) (1 / 8), ν, ?_, fun q _ ht => ?_⟩
  · exact
      { image_cube := by rw [hone, hI, himg]
        face := fun q hq i => by
          obtain ⟨π, hπ⟩ := mem_iUnion.1 (mem_cubeBoundary_iff_mem_cubeFrontier.1 hq)
          have hP := facetPair_turnFace (isPiecewiseAffine_of_prismMap hθ'.keeps.isPiecewiseAffine)
            (isPiecewiseAffine_of_prismMap (θ := θ'.symm) hθ'.keeps.isPiecewiseAffine_symm)
            hθ'.outside π
          rw [hturn q hq, htop, hone]
          exact ⟨fun e => (hP.map_mem (i, false) ⟨hπ, hπ.1, e⟩).2,
            fun e => (hP.map_mem (i, true) ⟨hπ, hπ.1, e⟩).2⟩
        pos := lt_min (half_pos h0) (by norm_num)
        le := min_le_right _ _
        flat := hflat.mono (le_min (by linarith) (by norm_num))
          ((min_le_left _ _).trans (by linarith)) h4
        eqOn := hbd
        keeps := hkeep.mono hsub
        volume := hreg.isTame.isVolume.mono hsub }
  · rw [hturn q ‹_›, htop, turnFace_eq_self hθ'.outside]
    rcases ht with h | h | h
    · exact .inl (.inr fun hm => hm.1.ne' h)
    · exact .inl (.inr fun hm => hm.2.ne h)
    · exact .inr (by rw [h]; norm_num)

end DefectTQFT

end
