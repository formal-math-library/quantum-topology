/-
Cylinders drawn in the cube less its inner cube.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.BallCharts
import Canon.Lemmas.DefectTQFT.Gray.Realise.SphereTransfer

/-!
# Cylinders drawn in the cube less its inner cube

The cube less its inner cube, on every concentric cube of which the sphere of two sequences is
drawn, is the cylinder on this sphere. Between any two surfaces that represent the sphere there is
a bordism with this picture, the first surface inside and the second outside, and it is the
transfer between them.

## Main results

* `DefectTQFT.exists_isFrameNormal_cylinder`: identities are in normal form in this picture.
* `DefectTQFT.exists_picturedCylinder`: the cylinders exist between any charts.
* `DefectTQFT.isSphereTransfer_picturedCylinder`: they are the transfers.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

open StratifiedComplex

universe u

/-- A picture that agrees in the margin of the cube with a flat one is flat. -/
theorem IsFlat.congr_margin {α : Type*} {μ μ' : (Fin 3 → ℝ) → α} {δ : ℝ} (h : IsFlat δ μ)
    (h0 : 0 < δ) (h1 : δ ≤ 1 / 4)
    (e : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → cubeDepth q ≤ 2 * δ → μ' q = μ q) :
    IsFlat δ μ' := fun q hq => by
  by_cases hd : ∀ i, q i ∈ Icc (2 * δ) (1 - 2 * δ)
  · rw [show flatPoint δ q = q from funext fun i => by
      rw [flatPoint, min_eq_right (hd i).2, max_eq_right (hd i).1]]
  · obtain ⟨i, hi⟩ := not_forall.1 hd
    have hm : ∀ j, flatPoint δ q j ∈ Icc (0 : ℝ) 1 := fun j =>
      ⟨le_max_of_le_left (by linarith), max_le (by linarith) (min_le_of_left_le (by linarith))⟩
    have hdepth : ∀ r : Fin 3 → ℝ, endDist (r i) ≤ 2 * δ → cubeDepth r ≤ 2 * δ :=
      fun r => (cubeDepth_le r i).trans
    rw [e q hq (hdepth q ?_), e _ hm (hdepth _ ?_)]
    · exact h q hq
    · simp only [endDist, flatPoint, mem_Icc, not_and_or, not_le] at hi ⊢
      rcases hi with hi | hi
      · exact min_le_of_left_le (max_le le_rfl (min_le_of_right_le hi.le))
      · refine min_le_of_right_le ?_
        have := le_max_right (2 * δ) (min (1 - 2 * δ) (q i))
        rw [min_eq_left hi.le] at this ⊢
        linarith
    · simp only [endDist, mem_Icc, not_and_or, not_le] at hi ⊢
      rcases hi with hi | hi
      · exact min_le_of_left_le hi.le
      · exact min_le_of_right_le (by linarith)

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b} {X Y : StepSequence G f g}

/-- The picture of a cube with a hole only sees the nearest point of the inner cube. -/
theorem cellMark_boxClamp (X Y : StepSequence G f g) (r : Fin 3 → ℝ) :
    cellMark glyph X Y (boxClamp (fun _ => 1 / 4) (fun _ => 3 / 4) r) = cellMark glyph X Y r :=
  congrArg (sphereMark glyph X Y) (funext fun i => by
    have hm : Monotone innerCoord := fun x y h => by simp only [innerCoord]; linarith
    simp only [innerClamp, boxClamp, hm.map_max, hm.map_min,
      show innerCoord (1 / 4) = 0 by norm_num [innerCoord],
      show innerCoord (3 / 4) = 1 by norm_num [innerCoord]]
    grind)

/-- The picture of a cube with a hole is bent. -/
theorem isBentPicture_cellMark (hglyph : glyph.IsLineOrTurn) (X Y : StepSequence G f g)
    (size : Fin 3 → ℝ) : IsBentPicture (cellMark glyph X Y) (boxWithHoles size [0]) := by
  obtain ⟨κ, hκA, hκ⟩ := exists_cellScale
  have hinv : ∀ q i, κ.symm q i = innerCoord (q i) := fun q i => by
    have := hκ (κ.symm q) i
    rw [κ.apply_symm_apply] at this
    rw [innerCoord]
    linarith
  have h := ((isRegularPicture_sphereCell glyph hglyph X Y).mono
    (show κ ⁻¹' boxWithHoles size [0] ⊆ {r | ∃ i, r i ≤ 0 ∨ 1 ≤ r i} from fun r hr => by
      obtain ⟨i, hi⟩ := hr.2 0 (by simp)
      refine ⟨i, ?_⟩
      simp only [hκ, Pi.zero_apply, sub_zero] at hi
      rcases hi with hi | hi
      exacts [.inl (by linarith), .inr (by linarith)])).isBent.comp_triangular
    (IsTriangular.of_axisBox hκA).symm (S := boxWithHoles size [0])
    (fun q hq => by rwa [mem_preimage, κ.apply_symm_apply])
    fun q hq => by simpa using hq
  exact h.congr fun q _ => (cellMark_eq _ _ _ _).trans
    (congrArg (sphereCell glyph X Y) (funext fun i => (hinv q i).symm))

/-- The identities on the spheres of two sequences are in normal form around the hole in the picture
of the cylinder, along a frame that carries the cube onto itself. -/
theorem exists_isFrameNormal_cylinder (hglyph : glyph.IsLineOrTurn) (X Y : StepSequence G f g) :
    ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), F 0 = 0 ∧ F 1 = ![1, 1, 1] ∧ ∀ {S : DefectObj D}
      (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]),
      IsFrameNormal (𝟙 S) (fun x => (ψ.toHomeomorph x).1) (sphereMark glyph X Y) F (fun _ => 1 / 4)
        (fun _ => 3 / 4) (cellMark glyph X Y) (holesComplement [0])
        fun x => holePlace 0 (ψ.toHomeomorph x).1 := by
  obtain ⟨c, hc, hc8, h⟩ := exists_isFrameNormal_id glyph hglyph X Y
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (by linarith : c ≤ 1 / 4)
  obtain ⟨κ, hκA, hκ⟩ := exists_cellScale
  set H := heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph Y)
  have elo : κ 0 = fun _ => 1 / 4 := funext fun i => by norm_num [hκ]
  have ehi : κ 1 = fun _ => 3 / 4 := funext fun i => by norm_num [hκ]
  have hκσ := (isCellFrame_stretch_cube hc (by linarith) hσA hσ).trans_axisBox hκA elo ehi
  obtain ⟨F, hF, e0, e1, hcl, -, -⟩ := hκσ.exists_renormalise (L := 0) (U := ![1, 1, 1])
    (fun i => by norm_num) fun i => by fin_cases i <;> norm_num
  refine ⟨F, e0, e1, fun {S} ψ => ?_⟩
  have hk := (h c hc le_rfl σ hσA hσ ψ).axis (G' := fun q => H (κ.symm q))
    (R' := holesComplement [0]) (π' := fun x => holePlace 0 (ψ.toHomeomorph x).1) hκA elo ehi
    (fun r => by simp) (fun r => ?_) fun x => funext fun i => by
      simp only [hκ, holePlace, Pi.zero_apply]; ring
  · have hR : ∀ r ∉ holesComplement [0], r ∈ Icc (fun _ => 1 / 4) (fun _ => 3 / 4 : Fin 3 → ℝ) :=
      fun r hr => by
        simp only [holesComplement, mem_ofPred_eq, List.mem_singleton, forall_eq, Pi.zero_apply,
          sub_zero, not_exists, not_or, not_le] at hr
        exact ⟨fun i => (hr i).1.le, fun i => (hr i).2.le⟩
    have hclamp : ∀ r, H (κ.symm (boxClamp (fun _ => 1 / 4) (fun _ => 3 / 4) r)) = H (κ.symm r) :=
      fun r => by
        obtain ⟨s, rfl⟩ := κ.surjective r
        rw [show boxClamp (fun _ => 1 / 4) (fun _ => 3 / 4) (κ s) = κ (boxClamp 0 1 s) from
          funext fun i => by simp [boxClamp, hκ]; grind, κ.symm_apply_apply, κ.symm_apply_apply]
        exact heightSwitch_diagramCell_clamp glyph X Y s
    have hmark : EqOn (cellMark glyph X Y) (fun q => H (κ.symm q)) (holesComplement [0]) := by
      intro q hq
      obtain ⟨s, rfl⟩ := κ.surjective q
      obtain ⟨i, hi⟩ := hq 0 (by simp)
      simp only [hκ, Pi.zero_apply, sub_zero] at hi
      simp only [κ.symm_apply_apply]
      refine Eq.trans ?_ (heightSwitch_diagramCell_outside glyph X Y ⟨i, ?_⟩).symm
      · rw [cellMark_eq]
        exact congrArg (sphereCell glyph X Y) (funext fun j => by simp only [hκ, innerCoord]; ring)
      · rcases hi with hi | hi
        exacts [.inl (by linarith), .inr (by linarith)]
    have hsame : ∀ q, H (κ.symm (F q)) = H (κ.symm ((σ.trans κ) q)) := fun q => by
      rw [← hclamp (F q), hcl, hclamp]
    obtain ⟨δ, hδ⟩ := hk.normal
    obtain ⟨ε, hε, hεd⟩ := hF.exists_depth
    have h0 : 0 < min δ (ε / 3) := lt_min hδ.margin_pos (by linarith)
    have h4 : min δ (ε / 3) ≤ 1 / 4 := (min_le_left _ _).trans hδ.margin_le
    have hmargin : ∀ q, cubeDepth q ≤ 2 * min δ (ε / 3) →
        cellMark glyph X Y (F q) = H (κ.symm ((σ.trans κ) q)) := fun q hq =>
      (hmark (by_contra fun hn => by
        linarith [hεd q (hR _ hn), min_le_right δ (ε / 3)])).trans (hsame q)
    have hbd : EqOn (fun q => cellMark glyph X Y (F q)) (sphereMark glyph X Y) cubeBoundary :=
      fun q hq => (hmargin q (by
        rw [(mem_cubeBoundary_iff.1 ⟨⟨fun i => (hq.1 i).1, fun i => (hq.1 i).2⟩, hq.2⟩).2]
        linarith)).trans (hk.boundary hq)
    refine IsFramedNormal.reframe ⟨_, hk⟩ hF hclamp hR
      (fun x => holePlace_mem_Icc (fun i => by norm_num) (ψ.toHomeomorph x).2.1) hmark h0 h4
      (isSphereDiagram_of_eqOn glyph hglyph ?_ hbd) hbd
    exact (hδ.isDiagram.flat.mono h0.le (min_le_left _ _) hδ.margin_le).congr_margin h0 h4
      fun q _ => hmargin q
  · simp only [holesComplement, mem_ofPred_eq, List.mem_singleton, forall_eq, Pi.zero_apply,
      sub_zero, hκ]
    exact exists_congr fun i => or_congr ⟨fun h => by linarith, fun h => by linarith⟩
      ⟨fun h => by linarith, fun h => by linarith⟩

variable {S N : DefectObj D}
  {ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]}
  {ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]}

/-- A cylinder drawn in the cube less its inner cube is the transfer between its two ends. -/
theorem isSphereTransfer_picturedCylinder (hglyph : glyph.IsLineOrFold) {C : DefectBordism S N}
    {φ : C.complex.PictureIso (boxWithHoles ![1, 1, 1] [0]) (cellMark glyph X Y) fun _ => []}
    (hin : φ.FillsHole ψS C.inMap 0) (hout : φ.IsOuterBoundary ψ C.outMap ![1, 1, 1]) :
    IsSphereTransfer (sphereMark glyph X Y) (fun x => (ψS.toHomeomorph x).1)
      (fun x => (ψ.toHomeomorph x).1) C.toHom := by
  obtain ⟨u, hu⟩ := exists_sphereTransfer hglyph ψS ψ
  obtain ⟨F, -, -, hn⟩ := exists_isFrameNormal_cylinder hglyph.isLineOrTurn X Y
  have hμ := isBentPicture_cellMark hglyph.isLineOrTurn X Y ![1, 1, 1]
  have hun := hu.isFrameNormal (hn ψS)
  obtain ⟨δ, hδ⟩ := hun.normal
  obtain ⟨e, e', he, hstr, huniq⟩ := hout.exists_seat fun i => by fin_cases i <;> norm_num
  obtain ⟨Q, hQ⟩ := φ.exists_spaceChart hμ.isTame
  have hC := DefectBordism.isFrameNormal_of_isPictured he hstr
    (π := fun x => holePlace 0 (ψS.toHomeomorph x).1)
    ⟨Q, fun x y hy => by
      obtain ⟨z, hz, hr⟩ := hin x
      obtain rfl : y = z := Subtype.ext (hy.trans ((markPoint_support _ _ _).symm.trans hz.symm))
      rw [hQ]
      exact hr, fun x y hy => by
      rw [hQ]
      exact huniq x _ ⟨y, hy.trans (markPoint_support _ _ _).symm, rfl⟩⟩ hμ hun.frame
    (fun i => by norm_num) (fun i => by fin_cases i <;> norm_num) (fun p hp i => by
      rw [List.mem_singleton.1 hp]; norm_num)
    (fun x => holePlace_mem_Icc (fun i => by norm_num) (ψS.toHomeomorph x).2.1)
    (cellMark_boxClamp X Y) hδ.margin_pos hδ.margin_le hδ.isDiagram hun.boundary
  obtain ⟨δ', hδ'⟩ := hC.normal
  rwa [show C.toHom = u by simpa using hδ'.pictured.unique hδ.pictured]

/-- Between any two spheres of the same sequences there is a cylinder drawn in the cube less its
inner cube. -/
theorem exists_picturedCylinder (hglyph : glyph.IsLineOrFold)
    (ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q])
    (ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]) :
    ∃ (C : DefectBordism S N)
      (φ : C.complex.PictureIso (boxWithHoles ![1, 1, 1] [0]) (cellMark glyph X Y) fun _ => []),
      φ.FillsHole ψS C.inMap 0 ∧ φ.IsOuterBoundary ψ C.outMap ![1, 1, 1] := by
  obtain ⟨u, hu⟩ := exists_sphereTransfer hglyph ψS ψ
  obtain ⟨F, e0, e1, hn⟩ := exists_isFrameNormal_cylinder hglyph.isLineOrTurn X Y
  have hμ := isBentPicture_cellMark hglyph.isLineOrTurn X Y ![1, 1, 1]
  have hun := hu.isFrameNormal (hn ψS)
  obtain ⟨δ, hδ⟩ := hun.normal
  obtain ⟨C, -, hC⟩ := hδ.pictured
  obtain ⟨δ', hB⟩ := hun.frame.exists_isBallFrame_of_eq e0 e1 (holes := [0]) (fun p hp i => by
      rw [List.mem_singleton.1 hp]; norm_num) hμ (lt_min hδ.margin_pos (by norm_num))
    (min_le_right δ (1 / 8)) (hδ.isDiagram.flat.mono (le_min hδ.margin_pos.le (by norm_num))
      (min_le_left _ _) hδ.margin_le) hun.boundary
  have himage : F '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ holesComplement [0]} =
      boxWithHoles ![1, 1, 1] [0] := by
    rw [show {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ holesComplement [0]} =
      Icc 0 1 ∩ F ⁻¹' holesComplement [0] from Set.ext fun q => and_congr_left' (by
        simp [Pi.le_def, forall_and]), image_inter_preimage, hB.image_cube]
    exact Set.ext fun q => and_congr_left' (by simp [Pi.le_def, forall_and])
  obtain ⟨Q, hi, ho⟩ := hC.push (hun.frame.toIsTriangular.keepsMarks fun _ _ => rfl) himage
    hμ.isTame.isVolume
  obtain ⟨φ, hφ⟩ := Q.exists_chart hμ.isTame
  refine ⟨C, φ, fun x => ?_, isOuterBoundary_of_isBallFrame hB φ ψ fun x y hy => by
    rw [hφ]; exact ho x y hy⟩
  obtain ⟨y, hy⟩ := (Prebordism.isDecorated_toPrebordism C).toHasEnds.exists_inPoint x
  refine ⟨y, hy.trans (markPoint_support _ _ _).symm, ?_⟩
  rw [hφ]
  exact (hi x y hy).trans (F.apply_symm_apply _)

end DefectTQFT

end
