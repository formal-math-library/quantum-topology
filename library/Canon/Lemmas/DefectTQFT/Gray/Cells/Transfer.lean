/-
Cells moved to the sphere of another presentation.
-/
import Canon.Lemmas.DefectTQFT.Gray.Cells.Collar
import Canon.Lemmas.DefectTQFT.Gray.Drawing.SphereFlat
import Canon.Lemmas.DefectTQFT.Gray.Rigid.StraightCells
import Canon.Lemmas.DefectTQFT.Gray.Realise.PresentationIndependence

/-!
# Transfers of cells

A transfer between the spheres of two presentations carries a product cell to a product cell: the
cell, shrunk into the middle of the cube with its collar, has the transfer drawn in the shell
around it.

## Main results

* `DefectTQFT.DualPresentation.IsProductCell.comp_transfer`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X X' X₀ : FoldedSequence f g}

/-- Every point of the boundary is the turn of one. -/
theorem exists_turnFace_eq {φ φ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hφ : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → φ p = p)
    (hφ' : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → φ' p = p) {v : Fin 3 → ℝ}
    (hv : v ∈ cubeBoundary) :
    ∃ p ∈ cubeBoundary, turnFace true φ' (turnFace false φ p) = v := by
  refine ⟨turnFace true φ'.symm (turnFace false φ.symm v),
    turnFace_mem_cubeBoundary (fun p hp => φ'.symm_apply_eq.2 (hφ' p hp).symm) _
      (turnFace_mem_cubeBoundary (fun p hp => φ.symm_apply_eq.2 (hφ p hp).symm) _ hv), ?_⟩
  rcases eq_or_ne (v 2) 0 with h0 | h0
  · funext i
    fin_cases i <;> simp [turnFace, h0]
  rcases eq_or_ne (v 2) 1 with h1 | h1
  · funext i
    fin_cases i <;> simp [turnFace, h1]
  · simp [turnFace, h0, h1]

/-- A transfer carries a product cell to a product cell. -/
theorem DualPresentation.IsProductCell.comp_transfer {P P' : DualPresentation A}
    {s : DefectObj.empty D ⟶ P.sphere X X'} {θ θ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (h : P.IsProductCell s X₀ θ θ') {t : P.sphere X X' ⟶ P'.sphere X X'}
    (ht : P.toPresentation.IsTransfer P'.toPresentation X X' t) :
    ∃ φ φ', P'.IsProductCell (s ≫ t) X₀ φ φ' := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  have hreg : ∀ Z : FoldedSequence f g, IsRegularPicture (productMark FoldedLabel.glyph Z) univ :=
    fun Z => Z.isRegularPicture FoldedLabel.glyph hglyph
  have htame : ∀ Z : FoldedSequence f g,
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0 := fun Z => (hreg Z).isTame
  have hν := isTame_sphereMark FoldedLabel.glyph hglyph X X'
  have hst := (isRegularPicture_sphereMark FoldedLabel.glyph hglyph X X').steady
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [X, X', X₀]
  have hX := hm η le_rfl X (by simp)
  have hX' := hm η le_rfl X' (by simp)
  have hX₀ := hm η le_rfl X₀ (by simp)
  set δ := η / 2 with hδ
  have hδ₀ : 0 < δ := half_pos hη₀
  have hδ4 : δ ≤ 1 / 4 := by linarith
  obtain ⟨φ, φ', hφ, hφ', -, -, -, -, W, I₁, B₁, κ, rfl, u₁, i₁, d₁, p₁, c₁⟩ :=
    h.exists_collar hX hX' hX₀ (by linarith) hδ₀ (by linarith) hreg hν hst
  -- shrunk into the middle once more
  have hk : IsPiecewiseAffine (shellCoord δ) :=
    isPiecewiseAffine_shellCoord.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const δ))
  have hkm := strictMono_shellCoord δ
  have k0 : shellCoord δ 0 = δ := shellCoord_zero hδ₀.le
  have k1 : shellCoord δ 1 = 1 - δ := shellCoord_one hδ₀.le hδ4
  have hdraw : ∀ {Z : FoldedSequence f g}, Z.HasMargin FoldedLabel.glyph η → ∀ x y,
      Z.drawing FoldedLabel.glyph (shellCoord δ x) (shellCoord δ y) =
        Z.drawing FoldedLabel.glyph x y := fun {Z} hZ x y => by
    rw [hZ, marginClamp_shellCoord (by linarith) (by linarith),
      marginClamp_shellCoord (by linarith) (by linarith), ← hZ]
  obtain ⟨χ, hχ, hχf, hχk⟩ := hφ.exists_conj hk hkm (surjective_shellCoord δ) (by linarith)
    (by linarith) (hdraw hX) (hdraw hX₀) (htame _) (htame _)
  obtain ⟨χ', hχ', hχf', hχk'⟩ := hφ'.exists_conj hk hkm (surjective_shellCoord δ) (by linarith)
    (by linarith) (hdraw hX') (hdraw hX₀) (htame _) (htame _)
  rw [k0, k1] at hχf hχf'
  obtain ⟨T, -, -, -, hlo, hhi, hfix, hturn, hTB, hregμ, kT⟩ :=
    exists_shellTurn hχ hχ' hX hX' hX₀ (by linarith) hδ₀ (by linarith) hχf hχf' hreg
  obtain ⟨K, hK, hK', hKk⟩ := exists_axisMap (g := fun _ : Fin 3 => shellCoord δ) (fun _ => hk)
    (fun _ => hkm) fun _ => surjective_shellCoord δ
  obtain ⟨hcube, hfill⟩ := shellCoord_cube hδ₀ hδ4 hKk
  set B : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} with hB
  set C : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} with hC
  have hvol : ∀ U : Set (Fin 3 → ℝ), IsVolume U (markLabel (productMark FoldedLabel.glyph X₀))
      (markVolume (productMark FoldedLabel.glyph X₀) fun _ => []) :=
    fun U => IsVolume.mono (htame X₀).isVolume (subset_univ U)
  have hsub : I₁ ⊆ C ∧ B₁ ⊆ C := ⟨u₁ ▸ subset_union_left, u₁ ▸ subset_union_right⟩
  have kK : KeepsMarks K C (productMark FoldedLabel.glyph X₀)
      (productMark FoldedLabel.glyph X₀) := keepsMarks_axisMap hK hK' hKk (fun _ => hkm)
    fun q _ => by simp only [productMark, hKk]; exact hdraw hX₀ (q 0) (q 1)
  have q₁ := (p₁.push (kK.mono hsub.1) rfl (hvol _)).congr_places (ρ₁ := fun _ => 0)
    (fun x => isEmpty_empty.elim x) fun _ => rfl
  have q₂ := c₁.push (kK.mono hsub.2) rfl (hvol _)
  -- the transfer in the shell
  set ψ := fun x => ((P.sphereChart X X').toHomeomorph x).1 with hψ
  set μ := heightSwitch (1 / 2) (productMark FoldedLabel.glyph X)
    (productMark FoldedLabel.glyph X') with hμ
  have hflat : ∀ d, 2 * d ≤ η → IsFlat d μ := fun d hd =>
    (hX.isFlat hd).heightSwitch (hX'.isFlat hd) (by linarith) (by linarith)
  have hbd : EqOn μ (sphereMark FoldedLabel.glyph X X') cubeBoundary := fun q hq =>
    sphereMark_eq_heightSwitch hη₀.le (by linarith) hX hX' hq rfl rfl
      (fun e => by rw [e]; norm_num) fun e => by rw [e]; norm_num
  have hid := isNormal_id (δ := δ / 2) (μ := μ) (P.sphereChart X X') hν hst (half_pos hδ₀)
    (by linarith) (hflat _ (by linarith))
    (isSphereDiagram_of_eqOn FoldedLabel.glyph hglyph (hflat _ (by linarith)) hbd) hbd
    (by rw [show 2 * (δ / 2) = δ by ring]; exact hregμ.isBent)
  obtain ⟨V, hV, hVp⟩ := (ht _ _ _ _ _ hid hbd).pictured
  simp only [show 2 * (δ / 2) = δ by ring] at hVp
  have q₃ := (hVp.push kT hTB (hvol _)).congr_places
    (ρ₁ := fun x => K (turnFace true φ' (turnFace false φ (ψ x))))
    (σ₁ := fun x => turnFace true χ'
      (turnFace false χ ((P'.sphereChart X X').toHomeomorph x).1))
    (fun x => shellTurn_shellMap hδ₀ hδ4 hKk hlo hhi hfix hχk hχk'
      ((P.sphereChart X X').toHomeomorph x).2)
    fun x => hturn _ ((P'.sphereChart X X').toHomeomorph x).2
  refine ⟨χ, χ', hχ, hχ', W.comp V, ?_, ?_⟩
  · exact (DefectBordism.toHom_comp W V).trans
      (congrArg (W.toHom ≫ ·) (hV.trans (Category.id_comp t)))
  have hbound : ∀ v ∈ C, K v ∈ B → v ∈ cubeBoundary := fun v hv hq =>
    (hcube v hv).2.2.2 hq.2
  have meet₁ : K '' I₁ ∩ K '' B₁ ⊆ range fun x => K (κ x) := by
    rw [← image_inter K.injective]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, rfl⟩ := i₁ hv
    exact ⟨x, rfl⟩
  have meet₂ : K '' B₁ ∩ B ⊆ range fun x => K (turnFace true φ' (turnFace false φ (ψ x))) := by
    rintro _ ⟨⟨v, hv, rfl⟩, hq⟩
    obtain ⟨p, hp, rfl⟩ :=
      exists_turnFace_eq hφ.outside hφ'.outside (hbound v (hsub.2 hv) hq)
    obtain ⟨x, hx⟩ := (P.sphereChart X X').toHomeomorph.surjective ⟨p, hp⟩
    exact ⟨x, by simp only [hψ, hx]⟩
  have apart : Disjoint (K '' I₁) B := disjoint_left.2 fun q hq hq' => by
    obtain ⟨v, hv, rfl⟩ := hq
    have hb := hbound v (hsub.1 hv) hq'
    linarith [d₁ v hv, (mem_cubeBoundary_iff.1
      ⟨⟨fun i => (hb.1 i).1, fun i => (hb.1 i).2⟩, hb.2⟩).2]
  have hcomp : (W.comp V).toPrebordism.IsPictured (K '' I₁ ∪ K '' B₁ ∪ B)
      (productMark FoldedLabel.glyph X₀) _ _ :=
    Prebordism.IsDrawn.comp W.hasEnds V.hasEnds (hvol _) (hvol _) (hvol _) q₁ q₂ q₃ meet₁ meet₂
      apart
  rw [← image_union, u₁, hfill] at hcomp
  exact hcomp

end DefectTQFT

end
