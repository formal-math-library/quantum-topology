import Canon.Lemmas.DefectTQFT.Gray.Cells.TurnOver
import Canon.Lemmas.DefectTQFT.Gray.Cells.VComp
import Canon.Lemmas.DefectTQFT.Gray.Cells.Equations
import Canon.Lemmas.DefectTQFT.Gray.Cells.IdBall
import Canon.Lemmas.DefectTQFT.Gray.Engine.ShellCube
import Canon.Lemmas.DefectTQFT.Gray.Slide.Mate

/-!
# The mate of a cell is a cell

A cell turned over lies in the middle of the cube under the shell of the turned sphere, with a map
of diagrams at its bottom. So when the mate is such a shell the mate of a cell is a cell.

## Main results

* `DefectTQFT.DualPresentation.IsTurnedShell`.
* `DefectTQFT.DualPresentation.IsCell.comp_turnedShell`.
* `DefectTQFT.DualPresentation.isCell_mate_of`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

section Flat

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X Y : FoldedSequence f g} {η d : ℝ}

/-- In a shell the switch of two products shows their sphere. -/
theorem heightSwitch_shellMap_eq (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hX : X.HasMargin FoldedLabel.glyph η) (hY : Y.HasMargin FoldedLabel.glyph η)
    {p : Fin 3 → ℝ} (hp : p ∈ cubeBoundary) (hd₀ : 0 ≤ d) (hd : 2 * d ≤ η) (t : ℝ) :
    heightSwitch (1 / 2) (productMark FoldedLabel.glyph X) (productMark FoldedLabel.glyph Y)
      (shellMap d (p, t)) = sphereMark FoldedLabel.glyph X Y p := by
  have hc := shellPush_mem hd₀ t
  refine sphereMark_eq_heightSwitch hη₀ (by linarith) hX hY hp ?_ ?_ (fun e => ?_) fun e => ?_
  · exact marginClamp_shellCoord (by linarith [hc.2]) (by linarith) _
  · exact marginClamp_shellCoord (by linarith [hc.2]) (by linarith) _
  · show shellCoord _ (p 2) ≤ _
    rw [e, shellCoord_zero hc.1]; linarith [hc.2]
  · show _ < shellCoord _ (p 2)
    rw [e, shellCoord_one hc.1 (hc.2.trans (by linarith))]; linarith [hc.2]

/-- A flat picture of the sphere of two diagrams is their switched product in a thin shell. -/
theorem IsFlat.eqOn_heightSwitch {μ : (Fin 3 → ℝ) → Mark D.Label} (h : IsFlat d μ)
    (hbd : EqOn μ (sphereMark FoldedLabel.glyph X Y) cubeBoundary)
    (hX : X.HasMargin FoldedLabel.glyph η) (hY : Y.HasMargin FoldedLabel.glyph η) (hd₀ : 0 < d)
    (hd : 2 * d ≤ η) (hη : η ≤ 1 / 4) :
    EqOn μ (DefectTQFT.heightSwitch (1 / 2) (productMark FoldedLabel.glyph X)
      (productMark FoldedLabel.glyph Y)) {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} :=
  fun q hq => by
    obtain ⟨p, t, hp, hpd, -, rfl⟩ := exists_eq_shellMap hd₀ (by linarith) hq.1 hq.2
    have hpb : p ∈ cubeBoundary := ⟨hp, (mem_cubeBoundary_iff.2 ⟨hp, hpd⟩).2⟩
    rw [h.shellMap_eq hd₀.le (by linarith) hp, hbd hpb,
      heightSwitch_shellMap_eq (by linarith) hη hX hY hpb hd₀.le hd]

end Flat

namespace DualPresentation

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {P : DualPresentation A} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X Y : FoldedSequence f g}

/-- A morphism is the shell of a turned sphere. -/
def IsTurnedShell (P : DualPresentation A) {X Y : FoldedSequence f g}
    (m : P.sphere X Y ⟶ P.sphere (FoldedSequence.dagger Y) (FoldedSequence.dagger X)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ μ, δ ≤ η ∧ IsFlat (2 * δ) μ ∧
    EqOn μ (sphereMark FoldedLabel.glyph (FoldedSequence.dagger Y) (FoldedSequence.dagger X))
      cubeBoundary ∧
    IsNormal m δ
      (fun x => ((P.sphereChart (FoldedSequence.dagger Y)
        (FoldedSequence.dagger X)).toHomeomorph x).1)
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ} μ
      fun x => shellMap (2 * δ) (turnOver ((P.sphereChart X Y).toHomeomorph x).1, 0)

/-- A cell followed by the shell of the turned sphere, with the cube turned over inside it, is a
cell. -/
theorem IsCell.comp_turnedShell {s : DefectObj.empty D ⟶ P.sphere X Y}
    {m : P.sphere X Y ⟶ P.sphere (FoldedSequence.dagger Y) (FoldedSequence.dagger X)}
    (hm : P.IsTurnedShell m)
    (hs : P.IsCell s) : P.IsCell (s ≫ m) := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  have hreg : ∀ {f g : SurfaceWord A.data a b} (Z : FoldedSequence f g),
      IsRegularPicture (productMark FoldedLabel.glyph Z) univ :=
    fun Z => Z.isRegularPicture FoldedLabel.glyph hglyph
  have htame : ∀ {f g : SurfaceWord A.data a b} (Z : FoldedSequence f g),
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0 := fun Z => (hreg Z).isTame
  obtain ⟨η₁, hη₁, hη₁', hm₁⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [X, Y]
  obtain ⟨η₂, hη₂, hη₂', hm₂⟩ := exists_hasMargin (glyph := FoldedLabel.glyph)
    [FoldedSequence.dagger Y, FoldedSequence.dagger X]
  set η := min η₁ η₂ with hη
  have hη₀ : 0 < η := lt_min hη₁ hη₂
  have hηle : η ≤ 1 / 4 := (min_le_left _ _).trans hη₁'
  obtain ⟨hX, hY⟩ : X.HasMargin FoldedLabel.glyph η ∧ Y.HasMargin FoldedLabel.glyph η :=
    ⟨hm₁ η (min_le_left _ _) X (by simp), hm₁ η (min_le_left _ _) Y (by simp)⟩
  obtain ⟨hY', hX'⟩ : (FoldedSequence.dagger Y).HasMargin FoldedLabel.glyph η ∧
      (FoldedSequence.dagger X).HasMargin FoldedLabel.glyph η :=
    ⟨hm₂ η (min_le_right _ _) _ (by simp), hm₂ η (min_le_right _ _) _ (by simp)⟩
  obtain ⟨δ, μ, hδη, hflat, hbd, hn⟩ := hm (η / 4) (by linarith)
  obtain ⟨V, rfl, hV⟩ := hn.pictured
  set d := 2 * δ with hd
  have hd₀ : 0 < d := by linarith [hn.margin_pos]
  have hdη : 2 * d ≤ η := by linarith
  have hd4 : d ≤ 1 / 4 := by linarith
  -- the cell with its collar
  obtain ⟨τ, hτ⟩ := hs
  obtain ⟨φ₀, φ₁, -, hφ₁, -, hφ₁f, hφ₀k, hφ₁k, W, I₁, B₁, κ, rfl, u₁, i₁, d₁, p₁, c₁⟩ :=
    hτ.exists_collar hX hY hX (by linarith) hd₀ hdη hreg
      (isTame_sphereMark FoldedLabel.glyph hglyph X Y)
      (isRegularPicture_sphereMark FoldedLabel.glyph hglyph X Y).steady
  obtain rfl : φ₀ = Homeomorph.refl _ := Homeomorph.ext fun p => by
    obtain ⟨x, hx⟩ := surjective_shellCoord d p.1
    obtain ⟨y, hy⟩ := surjective_shellCoord d p.2
    simpa [hx, hy] using hφ₀k x y
  -- the shell turned at the bottom
  have hk : IsPiecewiseAffine (shellCoord d) :=
    isPiecewiseAffine_shellCoord.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const d))
  have hkm := strictMono_shellCoord d
  have k0 : shellCoord d 0 = d := shellCoord_zero hd₀.le
  have k1 : shellCoord d 1 = 1 - d := shellCoord_one hd₀.le hd4
  have hdraw : ∀ {Z : FoldedSequence g f}, Z.HasMargin FoldedLabel.glyph η → ∀ x y,
      Z.drawing FoldedLabel.glyph (shellCoord d x) (shellCoord d y) =
        Z.drawing FoldedLabel.glyph x y := fun {Z} hZ x y => by
    rw [hZ, marginClamp_shellCoord hdη (by linarith), marginClamp_shellCoord hdη (by linarith),
      ← hZ]
  obtain ⟨φ', hφ', hφ'a⟩ := hφ₁.dagger
  obtain ⟨φ, hφ, hφf, hφk⟩ := hφ'.exists_conj hk hkm (surjective_shellCoord d)
    (by linarith) (by linarith) (hdraw hY') (hdraw hX') (htame _) (htame _)
  rw [k0, k1] at hφf
  obtain ⟨T, -, -, -, hlo, hhi, hfix, hturn, hTB, hregμ, kT⟩ :=
    exists_shellTurn (φ' := Homeomorph.refl _) hφ (IsDiagramMap.refl fun _ _ => rfl) hY' hX' hX'
      (by linarith) hd₀ hdη hφf (fun _ _ => rfl) hreg
  set B : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} with hB
  set C : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} with hC
  have hvol : ∀ U : Set (Fin 3 → ℝ),
      IsVolume U (markLabel (productMark FoldedLabel.glyph (FoldedSequence.dagger X)))
        (markVolume (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) fun _ => []) :=
    fun U => IsVolume.mono (htame _).isVolume (subset_univ U)
  have hμ := IsFlat.eqOn_heightSwitch hflat hbd hY' hX' hd₀ hdη (by linarith)
  have q₃ := (hV.congr hμ hregμ.isTame.isVolume).push kT hTB (hvol _)
  -- the cell turned over into the middle
  obtain ⟨K, hK, hK', hKk⟩ := exists_axisMap (g := fun _ => shellCoord d) (fun _ => hk)
    (fun _ => hkm) fun _ => surjective_shellCoord d
  have kK : KeepsMarks K univ (productMark FoldedLabel.glyph (FoldedSequence.dagger X))
      (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) :=
    keepsMarks_axisMap hK hK' hKk (fun _ => hkm) fun q _ => by
      simp only [productMark, hKk]; exact hdraw hX' (q 0) (q 1)
  have kO := keepsMarks_turnOver X
  have q₁ := (p₁.push (kO.mono (subset_univ _)) rfl (hvol _)).push (kK.mono (subset_univ _)) rfl
    (hvol _)
  have q₂ := (c₁.push (kO.mono (subset_univ _)) rfl (hvol _)).push (kK.mono (subset_univ _)) rfl
    (hvol _)
  have h3 : ∀ r : Fin 3 → ℝ,
      K r = ![shellCoord d (r 0), shellCoord d (r 1), shellCoord d (r 2)] :=
    fun r => funext fun i => by rw [hKk]; fin_cases i <;> rfl
  have inner : ∀ p ∈ cubeBoundary, T (shellMap d (turnOver p, 0)) =
      K (turnOver (turnFace true φ₁ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p))) := by
    intro p hp
    rw [turnFace_refl, show shellMap d (turnOver p, 0) = K (turnOver p) from
      funext fun i => by simp [shellMap, hKk, shellPush]]
    rcases eq_or_ne (p 2) 1 with h1 | h1
    · rw [hlo _ (by rw [hKk]; simp [turnOver_apply, h1, k0]), h3, h3]
      simp [turnFace, prismMap, turnOver_apply, h1, hφk, hφ'a]
    rcases eq_or_ne (p 2) 0 with h0 | h0
    · rw [hhi _ (by rw [hKk]; simp [turnOver_apply, h0, k1]), prismMap_refl]
      simp [turnFace, h0]
    have hedge : ∀ x : ℝ, (x = 0 ∨ x = 1) → shellCoord d x ∉ Ioo d (1 - d) := by
      rintro x (rfl | rfl)
      exacts [k0.symm ▸ fun h => h.1.false, k1.symm ▸ fun h => h.2.false]
    have hside : (p 0 = 0 ∨ p 0 = 1) ∨ 1 - p 1 = 0 ∨ 1 - p 1 = 1 := by
      obtain ⟨i, hi⟩ := hp.2
      fin_cases i
      exacts [.inl hi, .inr (hi.symm.imp (by intro h; simp at h; simp [h])
        (by intro h; simp at h; simp [h])), absurd hi (not_or.2 ⟨h0, h1⟩)]
    rw [hfix _ (hside.imp (fun e => by rw [hKk]; simpa [turnOver_apply] using hedge _ e)
      fun e => by rw [hKk]; simpa [turnOver_apply] using hedge _ e)]
    simp [turnFace, h1]
  have hO : ∀ q, q ∈ C → turnOver q ∈ C := fun q => (turnOver_cube_iff q).2
  obtain ⟨hcube, hKfill⟩ := shellCoord_cube hd₀ hd4 hKk
  have hbound : ∀ v ∈ C, K (turnOver v) ∈ B → v ∈ cubeBoundary := fun v hv hq =>
    (show turnOver (turnOver v) = v from turnOver.symm_apply_apply v) ▸
      turnOver_mem_cubeBoundary ((hcube _ (hO v hv)).2.2.2 hq.2)
  have hsub : I₁ ⊆ C ∧ B₁ ⊆ C := ⟨u₁ ▸ subset_union_left, u₁ ▸ subset_union_right⟩
  have meet₁ : K '' (turnOver '' I₁) ∩ K '' (turnOver '' B₁) ⊆
      range fun x => K (turnOver (κ x)) := by
    rw [← image_inter K.injective, ← image_inter turnOver.injective]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := i₁ hv
    exact ⟨x, rfl⟩
  have meet₂ : K '' (turnOver '' B₁) ∩ B ⊆
      range fun x => T (shellMap d (turnOver ((P.sphereChart X Y).toHomeomorph x).1, 0)) := by
    rintro _ ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, hq⟩
    have hvb := hbound v (hsub.2 hv) hq
    obtain ⟨p, hp, e⟩ : ∃ p ∈ cubeBoundary,
        turnFace true φ₁ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p) = v := by
      refine ⟨turnFace true φ₁.symm v, ?_, ?_⟩
      · rcases eq_or_ne (v 2) 1 with h1 | h1
        · have hsq := (mem_square_of_fixed (θ := φ₁.symm)
            (fun p hp => φ₁.symm_apply_eq.2 (hφ₁.outside p hp).symm) (p := (v 0, v 1))).2
            ⟨hvb.1 0, hvb.1 1⟩
          refine ⟨fun i => ?_, 2, .inr (by simp [turnFace, h1])⟩
          fin_cases i <;> simp [turnFace, h1, hsq.1, hsq.2]
        · simpa [turnFace, h1] using hvb
      · rw [turnFace_refl]
        rcases eq_or_ne (v 2) 1 with h1 | h1
        · funext i; fin_cases i <;> simp [turnFace, h1]
        · simp [turnFace, h1]
    obtain ⟨x, hx⟩ := (P.sphereChart X Y).toHomeomorph.surjective ⟨p, hp⟩
    exact ⟨x, by simp only [hx]; rw [inner p hp, e]⟩
  have apart : Disjoint (K '' (turnOver '' I₁)) B := disjoint_left.2 fun q hq hq' => by
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hq
    have hb := hbound v (hsub.1 hv) hq'
    linarith [d₁ v hv, (mem_cubeBoundary_iff.1
      ⟨⟨fun i => (hb.1 i).1, fun i => (hb.1 i).2⟩, hb.2⟩).2]
  have hfill : K '' (turnOver '' I₁) ∪ K '' (turnOver '' B₁) ∪ B = C := by
    rw [← image_union, ← image_union, u₁]
    rw [show turnOver '' C = C from subset_antisymm (image_subset_iff.2 fun q hq => hO q hq)
      fun q hq => ⟨_, hO q hq, turnOver.symm_apply_apply q⟩]
    exact hKfill
  refine IsProductCell.isCell (X₀ := FoldedSequence.dagger X) (θ := φ) (θ' := Homeomorph.refl _)
    ⟨hφ, IsDiagramMap.refl fun _ _ => rfl, W.comp V, rfl, ?_⟩ (htame _) (htame _)
  have hcomp : (W.comp V).toPrebordism.IsPictured
      (K '' (turnOver '' I₁) ∪ K '' (turnOver '' B₁) ∪ B)
      (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) _ _ :=
    Prebordism.IsDrawn.comp W.hasEnds V.hasEnds (hvol _) (hvol _) (hvol _) q₁
    (q₂.congr_places (fun _ => rfl) fun x => (inner _ ((P.sphereChart X Y).toHomeomorph x).2).symm)
    q₃ meet₁ meet₂ apart
  rw [hfill] at hcomp
  exact hcomp.congr_places (fun x => isEmpty_empty.elim x) fun x =>
    hturn _ ((P.sphereChart _ _).toHomeomorph x).2

/-- The rule of cells for mates, when the mate is the shell of the turned sphere. -/
theorem isCell_mate_of
    (hm : ∀ (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent) {a b : A.data.D3}
      {f g : SurfaceWord A.data a b} (X Y : FoldedSequence f g),
      P.IsTurnedShell (P.dualGrayBordisms.mate hB X Y))
    (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent) (h : P.dualGrayBordisms.IsDualCoherent)
    {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y : FoldedSequence f g)
    {s : DefectObj.empty D ⟶ P.sphere X Y}
    {r : DefectObj.empty D ⟶ P.sphere (FoldedSequence.dagger Y) (FoldedSequence.dagger X)}
    (hs : P.IsCell s)
    (hr : s ≫ P.dualGrayBordisms.hcompStripLeft (P.dualGrayBordisms.dagger X) ≫
        P.dualGrayBordisms.before (P.dualGrayBordisms.coevBall X) =
      r ≫ P.dualGrayBordisms.hcompStripRight Y ≫
        P.dualGrayBordisms.before (P.dualGrayBordisms.coevBall Y)) : P.IsCell r := by
  have e : r = s ≫ P.dualGrayBordisms.mate hB X Y := by
    refine P.dualGrayBordisms.stripRight_before_coev_cancel hB h Y _ _ (hr.symm.trans ?_)
    exact (congrArg (s ≫ ·) (P.dualGrayBordisms.stripLeft_before_coev hB X Y (h.zigzag Y))).trans
      (Category.assoc _ _ _).symm
  exact e ▸ hs.comp_turnedShell (hm hB X Y)

end DualPresentation

end DefectTQFT

end
