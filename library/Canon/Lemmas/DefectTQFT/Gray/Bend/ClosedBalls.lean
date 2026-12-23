/-
Closed balls side by side and stacked, in normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Balls
import Canon.Lemmas.DefectTQFT.Gray.Cells.Basic
import Canon.Lemmas.DefectTQFT.Gray.Frame.HCompForm
import Canon.Lemmas.DefectTQFT.Gray.Frame.Atoms
import Canon.Lemmas.DefectTQFT.Gray.Frame.Renaming
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Laws

/-!
# Closed balls side by side and stacked

Two closed balls in normal form along margin frames of the unit cube, put side by side, are in
framed normal form in their pictures in two columns. Two closed balls in normal form on the cube,
stacked in two squeezed boxes, are in normal form in any picture that shows the middle sequences
between the boxes and the two pictures inside.

## Main results

* `DefectTQFT.Presentation.isFrameNormal_idBall_margin`.
* `DefectTQFT.Presentation.isFramedNormal_hcompBalls_columns`,
  `DefectTQFT.Presentation.isFramedNormal_hcompBalls`.
* `DefectTQFT.Presentation.exists_isNormal_vcompBalls`.
* `DefectTQFT.exists_cellFrame`, `DefectTQFT.IsFramedNormal.exists_isNormal`: framed normal forms
  read along a chosen frame.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3}

/-- Grid coordinates with a middle coordinate that is constant at both ends are a frame. -/
theorem exists_cellFrame {A W C c₀ c₁ : ℝ} {a b : ℝ → ℝ} {t : ℝ × ℝ → ℝ} (hA : 0 < A) (hW : 0 < W)
    (hC : 0 < C) (ha : IsLineCoord A a) (hb : IsLineCoord C b) (ht : IsPiecewiseAffine t)
    (hmono : ∀ z, StrictMono fun y => t (y, z)) (hsurj : ∀ z, Function.Surjective fun y => t (y, z))
    (h₀ : ∀ z, t (0, z) = c₀) (h₁ : ∀ z, t (1, z) = c₁) (hc₀ : c₀ < 0) (hc₁ : W < c₁) :
    ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 ![A, W, C] ∧
      ∀ q, F q = gridPoint a t b q := by
  obtain ⟨F, hF, hFq⟩ := exists_triangular (a := fun p => a p.1) (b := t) (c := b)
    (ha.pa.comp IsPiecewiseAffine.fst) (fun _ _ => ha.mono) (fun _ _ => ha.surj) ht hmono
    hsurj hb.pa hb.mono hb.surj
  refine ⟨F, ⟨hF, fun q i hq => ?_, fun q i hq => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩, hFq⟩
  · fin_cases i <;> simp [hFq] at hq ⊢ <;> simp [hq, h₀]
  · fin_cases i <;> simp [hFq] at hq ⊢ <;> simp [hq, h₁]
  · fin_cases i <;> simp [hFq, h₀]
    exacts [ha.zero_lt, hc₀, hb.zero_lt]
  · fin_cases i <;> simp [hFq, h₁]
    exacts [ha.lt_one, hc₁, hb.lt_one]
  · fin_cases i <;> simp <;> assumption

variable {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g h : SurfaceWord A.data a b}

/-- A framed normal form of a closed ball, read along a chosen frame along which its picture is
flat and shows the sphere, is a normal form on the cube. -/
theorem IsFramedNormal.exists_isNormal {X Y : StepSequence G f g} {N : DefectObj D}
    {u : DefectObj.empty D ⟶ N} {ψ : N.complex.Space → Fin 3 → ℝ} {lo hi : Fin 3 → ℝ}
    {Γ : (Fin 3 → ℝ) → Mark D.Label}
    (h : IsFramedNormal u ψ (sphereMark glyph X Y) lo hi Γ univ fun _ => 0)
    (hglyph : glyph.IsLineOrTurn) (hΓ : ∀ r, Γ (boxClamp lo hi r) = Γ r)
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hF : IsCellFrame F lo hi) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1 / 4) (hflat : IsFlat δ fun q => Γ (F q))
    (hbd : EqOn (fun q => Γ (F q)) (sphereMark glyph X Y) cubeBoundary) :
    ∃ δ', IsNormal u δ' ψ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} (fun q => Γ (F q)) fun _ => 0 := by
  obtain ⟨-, ⟨δ', hn⟩, -⟩ := h.reframe hF hΓ (fun r hr => absurd (mem_univ r) hr)
    (fun x => isEmpty_empty.elim x) (G' := Γ) (eqOn_refl _ _) h0 h1
    (isSphereDiagram_of_eqOn glyph hglyph hflat hbd) hbd
  refine ⟨δ', ?_⟩
  have e : (fun x : (DefectObj.empty D).complex.Space => F.symm ((fun _ => 0) x)) =
      fun _ => 0 := funext fun x => isEmpty_empty.elim x
  simpa only [mem_univ, and_true, e] using hn

namespace Presentation

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The ball of an identity is in normal form in its product along every margin frame. -/
theorem isFrameNormal_idBall_margin (X : StepSequence G f g) {η : ℝ} (hη₀ : 0 < η)
    (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hF : IsCellFrame F 0 1) (hFη : ∀ q i, marginClamp η (F q i) = marginClamp η (q i))
    (π : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsFrameNormal (P.idBall X).toHom (fun x => ((P.sphereChart X X).toHomeomorph x).1)
      (sphereMark glyph X X) F 0 1 (productMark glyph X) univ π := by
  refine (P.idBall_isBall X).isFrameNormal hglyph
    ((X.isRegularPicture glyph hglyph).mono (subset_univ _)).isBent ?_ hη₀ hη (fun r => ?_)
    hF hFη π
  · have := eqOn_heightSwitch hX hX hη₀.le (by linarith : η ≤ 1 / 2) (le_refl (0 : ℝ)) one_pos
    rwa [heightSwitch_self] at this
  · exact (hX _ _).trans ((congrArg₂ (X.drawing glyph) (by simp only [marginClamp]; grind)
      (by simp only [marginClamp]; grind)).trans (hX _ _).symm)

include hglyph in
/-- A closed ball in normal form along margin frames, beside and above one in normal form in
columns, is in framed normal form in all the columns. -/
theorem isFramedNormal_hcompBalls_columns {X X' : StepSequence G f g} {Y Y' : StepSequence G g h}
    {η : ℝ} (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hX' : X'.HasMargin glyph η)
    (hY : Y.HasMargin glyph η) (hY' : Y'.HasMargin glyph η) {n : ℕ} {τ : ℝ × ℝ → ℝ}
    {u : DefectObj.empty D ⟶ P.sphere X X'} {v : DefectObj.empty D ⟶ P.sphere Y Y'}
    {Γu Γv : (Fin 3 → ℝ) → Mark D.Label} (cu : ∀ r, Γu (boxClamp 0 1 r) = Γu r)
    (cv : ∀ r, Γv (boxClamp 0 ![1, 2 * n + 1, 1] r) = Γv r)
    (hu : ∀ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 1 →
      (∀ q i, marginClamp η (F q i) = marginClamp η (q i)) →
        IsFrameNormal u (fun x => ((P.sphereChart X X').toHomeomorph x).1)
          (sphereMark glyph X X') F 0 1 Γu univ fun _ => 0)
    (hτ : IsColumnTime n τ) {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hFq : ∀ q, F q = gridPoint (cellCoord η) τ (cellCoord η) q)
    (hv : IsFrameNormal v (fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
      (sphereMark glyph Y Y') F 0 ![1, 2 * n + 1, 1] Γv univ fun _ => 0) :
    IsFramedNormal ((λ_ (𝟙_ (DefectObj D))).inv ≫ (u ⊗ₘ v) ≫ (P.hcomp X X' Y Y').toHom)
      (fun x => ((P.sphereChart (X.comp Y) (X'.comp Y')).toHomeomorph x).1)
      (sphereMark glyph (X.comp Y) (X'.comp Y')) 0 ![1, 2 * (n + 1) + 1, 1]
      (besideMark 1 n Γv Γu) univ fun _ => 0 := by
  obtain ⟨-, F₂, -, -, -, -, hg⟩ := exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη hX hX' hY hY'
  have ha := isLineCoord_cellCoord hη₀ hη
  have hτ₀ := isColumnTime_cellCoord hη₀ hη
  obtain ⟨F₁, hF₁, hF₁q⟩ := exists_gridFrame one_pos one_pos ha hτ₀ ha
  have e1 : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 := by
    funext i; fin_cases i <;> simp
  rw [e1] at hF₁
  have hmar : ∀ q i, marginClamp η (F₁ q i) = marginClamp η (q i) := fun q i => by
    fin_cases i <;> simp [hF₁q, gridPoint, marginClamp_cellCoord hη₀.le hη]
  have key := IsFrameNormal.fill_columns (isTame_sphereMark glyph hglyph X X')
    (isRegularPicture_sphereMark glyph hglyph X X').steady (isTame_sphereMark glyph hglyph Y Y')
    (isRegularPicture_sphereMark glyph hglyph Y Y').steady one_pos one_pos ha ha
    (by simp only [cellCoord]; grind) (by simp only [cellCoord]; grind) hτ₀ hτ hF₁q hFq hg
    (fun r _ => rfl) (by rw [e1]; exact hu F₁ hF₁ hmar)
    (by rw [e1]; exact ⟨cu, fun r hr => absurd (mem_univ r) hr, fun x => isEmpty_empty.elim x⟩)
    hv ⟨cv, fun r hr => absurd (mem_univ r) hr, fun x => isEmpty_empty.elim x⟩
  have eR : besidePart 1 n (univ : Set (Fin 3 → ℝ)) univ = univ := by
    ext r
    simp only [besidePart, mem_ofPred_eq, mem_univ, and_true, iff_true]
    exact le_or_gt _ _
  rw [eR, show (n : ℝ) + ((0 : ℕ) : ℝ) + 1 = n + 1 by simp] at key
  exact IsFramedNormal.leftUnitor_inv
    (e := fun _ => (Pi.single 1 (2 * (n : ℝ) + 2) : Fin 3 → ℝ)) (by simpa using key :)

include hglyph in
/-- Closed balls in normal form along margin frames, side by side, are in framed normal form in
their pictures in two columns. -/
theorem isFramedNormal_hcompBalls {X X' : StepSequence G f g} {Y Y' : StepSequence G g h} {η : ℝ}
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hX' : X'.HasMargin glyph η)
    (hY : Y.HasMargin glyph η) (hY' : Y'.HasMargin glyph η)
    {u : DefectObj.empty D ⟶ P.sphere X X'} {v : DefectObj.empty D ⟶ P.sphere Y Y'}
    {Γu Γv : (Fin 3 → ℝ) → Mark D.Label} (cu : ∀ r, Γu (boxClamp 0 1 r) = Γu r)
    (cv : ∀ r, Γv (boxClamp 0 1 r) = Γv r)
    (hu : ∀ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 1 →
      (∀ q i, marginClamp η (F q i) = marginClamp η (q i)) →
        IsFrameNormal u (fun x => ((P.sphereChart X X').toHomeomorph x).1)
          (sphereMark glyph X X') F 0 1 Γu univ fun _ => 0)
    (hv : ∀ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsCellFrame F 0 1 →
      (∀ q i, marginClamp η (F q i) = marginClamp η (q i)) →
        IsFrameNormal v (fun x => ((P.sphereChart Y Y').toHomeomorph x).1)
          (sphereMark glyph Y Y') F 0 1 Γv univ fun _ => 0) :
    IsFramedNormal ((λ_ (𝟙_ (DefectObj D))).inv ≫ (u ⊗ₘ v) ≫ (P.hcomp X X' Y Y').toHom)
      (fun x => ((P.sphereChart (X.comp Y) (X'.comp Y')).toHomeomorph x).1)
      (sphereMark glyph (X.comp Y) (X'.comp Y')) 0 ![1, 3, 1] (besideMark 1 0 Γv Γu) univ
      fun _ => 0 := by
  have ha := isLineCoord_cellCoord hη₀ hη
  obtain ⟨F₁, hF₁, hF₁q⟩ := exists_gridFrame one_pos one_pos ha (isColumnTime_cellCoord hη₀ hη) ha
  have e1 : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 := by
    funext i; fin_cases i <;> simp
  rw [e1] at hF₁
  have hmar : ∀ q i, marginClamp η (F₁ q i) = marginClamp η (q i) := fun q i => by
    fin_cases i <;> simp [hF₁q, gridPoint, marginClamp_cellCoord hη₀.le hη]
  have key := P.isFramedNormal_hcompBalls_columns hglyph hη₀ hη hX hX' hY hY' (n := 0) cu
    (by rw [e1]; exact cv) hu (isColumnTime_cellCoord hη₀ hη) hF₁q
    (by rw [e1]; exact hv F₁ hF₁ hmar)
  rwa [show (![1, 2 * (((0 : ℕ) : ℝ) + 1) + 1, 1] : Fin 3 → ℝ) = ![1, 3, 1] by norm_num] at key

include hglyph in
/-- Closed balls in normal form on the cube, stacked in two squeezed boxes, are in normal form in
any picture that shows the sequences outside the boxes and the pictures inside. -/
theorem exists_isNormal_vcompBalls {X Y W : StepSequence G f g} {η : ℝ} (hη₀ : 0 < η)
    (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hY : Y.HasMargin glyph η)
    (hW : W.HasMargin glyph η) {u : DefectObj.empty D ⟶ P.sphere X Y}
    {v : DefectObj.empty D ⟶ P.sphere Y W} {δ₁ δ₂ : ℝ} {μ μ₁ μ₂ : (Fin 3 → ℝ) → Mark D.Label}
    (hu : IsNormal u δ₁ (fun x => ((P.sphereChart X Y).toHomeomorph x).1)
      {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} μ₁ fun _ => 0)
    (hbu : EqOn μ₁ (sphereMark glyph X Y) cubeBoundary)
    (hv : IsNormal v δ₂ (fun x => ((P.sphereChart Y W).toHomeomorph x).1)
      {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} μ₂ fun _ => 0)
    (hbv : EqOn μ₂ (sphereMark glyph Y W) cubeBoundary)
    (low : ∀ q : Fin 3 → ℝ, q 2 ≤ 1 / 20 → μ q = productMark glyph X q)
    (middle : ∀ q : Fin 3 → ℝ, q 2 ∈ Icc (9 / 20 : ℝ) (11 / 20) → μ q = productMark glyph Y q)
    (high : ∀ q : Fin 3 → ℝ, 19 / 20 ≤ q 2 → μ q = productMark glyph W q)
    (side : ∀ q : Fin 3 → ℝ, q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 →
      μ q = productMark glyph X q)
    (e₁ : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      μ (squeezeBox η (1 / 2) (1 / 20) (9 / 20) q) = μ₁ q)
    (e₂ : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      μ (squeezeBox η (1 / 2) (11 / 20) (19 / 20) q) = μ₂ q) :
    ∃ δ, IsNormal ((λ_ (𝟙_ (DefectObj D))).inv ≫ (u ⊗ₘ v) ≫ (P.vcomp X Y W).toHom) δ
      (fun x => ((P.sphereChart X W).toHomeomorph x).1) {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} μ
      fun _ => 0 := by
  set δ := min (η / 8) (1 / 80)
  have hδ₀ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ η / 8 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 80 := min_le_right _ _
  have hη2 : η ≤ 1 / 2 := by linarith
  have tame := fun U V : StepSequence G f g => isTame_sphereMark glyph hglyph U V
  have steady := fun U V : StepSequence G f g =>
    (isRegularPicture_sphereMark glyph hglyph U V).steady
  have hV := isNormal_of_vcompBall hglyph (P.vcomp_isBall X Y W) hX hY hW hη hδ₀
    (a₁ := 1 / 20) (s₁ := 1 / 4) (b₁ := 9 / 20) (a₂ := 11 / 20) (s₂ := 3 / 4) (b₂ := 19 / 20)
    (by linarith) (by linarith) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by linarith)
  rw [← piercedCube_empty] at hu hv
  have key := IsNormal.fill_squeeze (μ' := μ) (tame X Y) (steady X Y) (tame Y W) (steady Y W)
    hη₀.le hη2 ⟨by norm_num, by norm_num⟩ (by linarith) hδ₀.le (by linarith) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) hV hu hbu (empty_subset _) hv hbv (empty_subset _)
    (fun q hq => ?_) (fun q hq => e₁ q hq.1) fun q hq => e₂ q hq.1
  · refine ⟨δ, ?_⟩
    rw [image_empty, image_empty, empty_union, piercedCube_empty] at key
    have := key.leftUnitor_inv
    rwa [show (fun x => squeezeBox η (1 / 2) (11 / 20) (19 / 20)
        ((fun _ : (DefectObj.empty D).complex.Space => (0 : Fin 3 → ℝ)) x)) = fun _ => 0 from
      funext fun x => isEmpty_empty.elim x] at this
  · obtain ⟨h₁, h₂⟩ := not_or.1 hq.2
    have flat : q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 →
        μ q = heightSwitch (1 / 4) (productMark glyph X)
          (heightSwitch (3 / 4) (productMark glyph Y) (productMark glyph W)) q := fun hm => by
      rw [side q hm]
      simp only [heightSwitch]
      split_ifs
      exacts [rfl, productMark_eq_of_margin hη₀.le hη2 hX hY hm,
        productMark_eq_of_margin hη₀.le hη2 hX hW hm]
    rcases le_or_gt (q 2) (1 / 20) with hz | hz
    · rw [low q hz, heightSwitch_of_le (by linarith)]
    rcases lt_or_ge (q 2) (9 / 20) with hz' | hz'
    · exact flat (margin_of_notMem_openBox hη₀.le ⟨hz, hz'⟩ h₁)
    rcases le_or_gt (q 2) (11 / 20) with hz'' | hz''
    · rw [middle q ⟨hz', hz''⟩, heightSwitch_of_lt (by linarith), heightSwitch_of_le (by linarith)]
    rcases lt_or_ge (q 2) (19 / 20) with hz₃ | hz₃
    · exact flat (margin_of_notMem_openBox hη₀.le ⟨hz'', hz₃⟩ h₂)
    · rw [high q hz₃, heightSwitch_of_lt (by linarith), heightSwitch_of_lt (by linarith)]

end Presentation

end DefectTQFT

end
