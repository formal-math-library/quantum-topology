import Canon.Lemmas.DefectTQFT.Gray.Cells.Cell
import Canon.Lemmas.DefectTQFT.Gray.Cells.Collar
import Canon.Lemmas.DefectTQFT.Gray.Engine.SqueezeBox
import Canon.Lemmas.DefectTQFT.Gray.Engine.Structure
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Laws
import Canon.Lemmas.DefectTQFT.Gray.Presented

/-!
# Cells stacked

Two cells stacked by the ball of vertical composition make a cell: each goes, with a collar, into
its hole, and a homeomorphism of space that keeps the heights turns the movie of their three
diagrams around the holes into the product on the lowest one.

## Main results

* `DefectTQFT.IsPicturedHom.leftUnitor_inv`.
* `DefectTQFT.DualPresentation.IsProductCell.vcompBalls_of_isPictured`,
  `DefectTQFT.DualPresentation.IsProductCell.vcompBalls`.
* `DefectTQFT.DualPresentation.IsCell.vcompBalls`.
-/

open Set CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {P : DualPresentation A} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X Y W : FoldedSequence f g} {η : ℝ}

/-- The inverse left unitor drops the places of the empty summand. -/
theorem IsPicturedHom.leftUnitor_inv {S N : DefectObj D} {h : 𝟙_ (DefectObj D) ⊗ S ⟶ N}
    {U : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label}
    {e : (DefectObj.empty D).complex.Space → Fin 3 → ℝ} {ρ : S.complex.Space → Fin 3 → ℝ}
    {σ : N.complex.Space → Fin 3 → ℝ} (hp : IsPicturedHom h U μ (tensorPlace e ρ) σ) :
    IsPicturedHom ((λ_ S).inv ≫ h) U μ ρ σ := by
  obtain ⟨V, rfl, hV⟩ := hp
  obtain ⟨V', hV', e'⟩ := V.exists_twistIn (injOn_two_mul_add_one _)
    (DefectObj.complex_empty_tensor S)
  exact ⟨V', e', hV' ▸ hV.twistIn (injOn_two_mul_add_one _) (DefectObj.complex_empty_tensor S)
    fun x z hz => tensorPlace_right x z hz⟩

/-- A homeomorphism that moves heights not at all and points outside a square not at all keeps a
closed box over the square. -/
theorem switch_mem_box {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {c : ℝ}
    (hfix : ∀ q, q 0 ∉ Ioo c (1 - c) ∨ q 1 ∉ Ioo c (1 - c) → T q = q) {q : Fin 3 → ℝ}
    (h0 : T q 0 ∈ Icc c (1 - c)) (h1 : T q 1 ∈ Icc c (1 - c)) :
    q 0 ∈ Icc c (1 - c) ∧ q 1 ∈ Icc c (1 - c) := by
  by_cases hq : q 0 ∈ Ioo c (1 - c) ∧ q 1 ∈ Ioo c (1 - c)
  · exact ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  · rw [hfix q (not_and_or.1 hq)] at h0 h1
    exact ⟨h0, h1⟩

/-- Product cells stacked in a ball of vertical composition pictured by its movie make a product
cell, turned nowhere if the upper one is not turned at the top. -/
theorem DualPresentation.IsProductCell.vcompBalls_of_isPictured
    {s : DefectObj.empty D ⟶ P.sphere X Y} {t : DefectObj.empty D ⟶ P.sphere Y W}
    {τ τ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hτ : P.IsProductCell s X (Homeomorph.refl _) τ)
    (hτ' : P.IsProductCell t X τ τ')
    (hX : X.HasMargin FoldedLabel.glyph η) (hY : Y.HasMargin FoldedLabel.glyph η)
    (hW : W.HasMargin FoldedLabel.glyph η) (hη₀ : 0 < η) (hη : η ≤ 1 / 4)
    (hreg : ∀ Z : FoldedSequence f g,
      IsRegularPicture (productMark FoldedLabel.glyph Z) univ)
    (hsph : ∀ Z Z' : FoldedSequence f g,
      IsTame cubeBoundary (sphereMark FoldedLabel.glyph Z Z') (fun q => [cubeOutward q]) 1 ∧
        IsSteady cubeBoundary (sphereMark FoldedLabel.glyph Z Z'))
    (hV : IsPicturedHom (P.vcomp X Y W).toHom
      (piercedCube (openBox η (1 / 2) (1 / 8) (3 / 8) ∪ openBox η (1 / 2) (5 / 8) (7 / 8)))
      (heightSwitch (1 / 4) (productMark FoldedLabel.glyph X)
        (heightSwitch (3 / 4) (productMark FoldedLabel.glyph Y) (productMark FoldedLabel.glyph W)))
      (tensorPlace
        (fun x => squeezeBox η (1 / 2) (1 / 8) (3 / 8) ((P.sphereChart X Y).toHomeomorph x).1)
        fun x => squeezeBox η (1 / 2) (5 / 8) (7 / 8) ((P.sphereChart Y W).toHomeomorph x).1)
      fun x => ((P.sphereChart X W).toHomeomorph x).1) :
    ∃ χ, P.IsProductCell (P.dualGrayBordisms.vcompBalls s t) X (Homeomorph.refl _) χ ∧
      (τ' = Homeomorph.refl _ → χ = Homeomorph.refl _) ∧
      ∀ p : ℝ × ℝ, p.1 ∉ Ioo (η / 2) (1 - η / 2) ∨ p.2 ∉ Ioo (η / 2) (1 - η / 2) → χ p = p := by
  have htame : ∀ Z : FoldedSequence f g,
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0 := fun Z => (hreg Z).isTame
  have hvol₀ : ∀ U : Set (Fin 3 → ℝ), IsVolume U (markLabel (productMark FoldedLabel.glyph X))
      (markVolume (productMark FoldedLabel.glyph X) fun _ => []) :=
    fun U => IsVolume.mono (htame X).isVolume (subset_univ U)
  have hη2 : η ≤ 1 / 2 := by linarith
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  -- the two cells with their collars
  set δ := η / 2 with hδ
  have hδ₀ : 0 < δ := half_pos hη₀
  obtain ⟨φ₀, φ₁, -, hφ₁, -, -, hφ₀k, hφ₁k, W₁, I₁, B₁, κ₁, rfl, u₁, i₁, d₁, p₁, c₁⟩ :=
    hτ.exists_collar hX hY hX hη2 hδ₀ (by linarith) hreg (hsph X Y).1 (hsph X Y).2
  obtain ⟨ψ₁, φ₂, hψ₁, hφ₂, -, -, hψ₁k, hφ₂k, W₂, I₂, B₂, κ₂, rfl, u₂, i₂, d₂, p₂, c₂⟩ :=
    hτ'.exists_collar hY hW hX hη2 hδ₀ (by linarith) hreg (hsph Y W).1 (hsph Y W).2
  obtain rfl : φ₀ = Homeomorph.refl _ := Homeomorph.ext fun p => by
    obtain ⟨x, hx⟩ := surjective_shellCoord δ p.1
    obtain ⟨y, hy⟩ := surjective_shellCoord δ p.2
    simpa [hx, hy] using hφ₀k x y
  obtain rfl : ψ₁ = φ₁ := Homeomorph.ext fun p => by
    obtain ⟨x, hx⟩ := surjective_shellCoord δ p.1
    obtain ⟨y, hy⟩ := surjective_shellCoord δ p.2
    have h := (hψ₁k x y).trans (hφ₁k x y).symm
    rwa [hx, hy] at h
  -- the turns squeezed into the holes
  set k := marginSqueeze η (1 / 2) with hkdef
  set c := η / 2 with hcdef
  have hka : IsPiecewiseAffine k := isPiecewiseAffine_marginSqueeze _ _
  have hkm : StrictMono k := strictMono_marginSqueeze hk
  have hks : Function.Surjective k := surjective_marginSqueeze hη2 hk
  have k0 : k 0 = c := by rw [hkdef, marginSqueeze_zero hη₀.le hη2]; ring
  have k1 : k 1 = 1 - c := by rw [hkdef, marginSqueeze_one hη₀.le hη2]; ring
  have hdraw : ∀ {Z : FoldedSequence f g}, Z.HasMargin FoldedLabel.glyph η → ∀ x y,
      Z.drawing FoldedLabel.glyph (k x) (k y) = Z.drawing FoldedLabel.glyph x y :=
    fun {Z} hZ x y => by
      rw [hZ, marginClamp_marginSqueeze hη2 hk, marginClamp_marginSqueeze hη2 hk, ← hZ]
  obtain ⟨χ₁, hχ₁, hχ₁f, hχ₁k⟩ := hφ₁.exists_conj hka hkm hks (by linarith) (by linarith)
    (hdraw hY) (hdraw hX) (htame _) (htame _)
  obtain ⟨χ₂, hχ₂, hχ₂f, hχ₂k⟩ := hφ₂.exists_conj hka hkm hks (by linarith) (by linarith)
    (hdraw hW) (hdraw hX) (htame _) (htame _)
  rw [k0, k1] at hχ₁f hχ₂f
  have hrf : ∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) →
      (Homeomorph.refl (ℝ × ℝ)) p = p := fun _ _ => rfl
  have pa₁ := isPiecewiseAffine_of_prismMap hχ₁.keeps.isPiecewiseAffine
  have pa₁' := isPiecewiseAffine_of_prismMap (θ := χ₁.symm) hχ₁.keeps.isPiecewiseAffine_symm
  have pa₂ := isPiecewiseAffine_of_prismMap hχ₂.keeps.isPiecewiseAffine
  have pa₂' := isPiecewiseAffine_of_prismMap (θ := χ₂.symm) hχ₂.keeps.isPiecewiseAffine_symm
  obtain ⟨S₁, hS₁, hS₁', lev₁, lo₁, hi₁, fix₁⟩ := exists_switch (a := 1 / 8) (b := 3 / 8)
    (φ := Homeomorph.refl _) (φ' := χ₁) IsPiecewiseAffine.id IsPiecewiseAffine.id pa₁ pa₁' hrf
    hχ₁f (by linarith) (by norm_num)
  obtain ⟨S₂, hS₂, hS₂', lev₂, lo₂, hi₂, fix₂⟩ := exists_switch (a := 5 / 8) (b := 7 / 8)
    (φ := Homeomorph.refl _) (φ' := χ₁.symm.trans χ₂) IsPiecewiseAffine.id IsPiecewiseAffine.id
    (pa₂.comp pa₁') (pa₁.comp pa₂') hrf
    (fun p hp => by
      show χ₂ (χ₁.symm p) = p
      rw [χ₁.symm_apply_eq.2 (hχ₁f p hp).symm, hχ₂f p hp]) (by linarith) (by norm_num)
  set T := S₁.trans S₂
  have lev : ∀ q, T q 2 = q 2 := fun q => (lev₂ _).trans (lev₁ q)
  have fixT : ∀ q, q 0 ∉ Ioo c (1 - c) ∨ q 1 ∉ Ioo c (1 - c) → T q = q := fun q hq => by
    show S₂ (S₁ q) = q
    rw [fix₁ q hq, fix₂ q hq]
  have Tlow : ∀ q, q 2 ≤ 1 / 8 → T q = q := fun q hq => by
    show S₂ (S₁ q) = q
    rw [lo₁ q hq, prismMap_refl, lo₂ _ (by simp; linarith), prismMap_refl]
    rfl
  have Tmid : ∀ q, 3 / 8 ≤ q 2 → q 2 ≤ 5 / 8 → T q = prismMap χ₁ q := fun q h h' => by
    show S₂ (S₁ q) = _
    rw [hi₁ q h, lo₂ _ (by simpa [prismMap] using h'), prismMap_refl]
    rfl
  have Thigh : ∀ q, 7 / 8 ≤ q 2 → T q = prismMap χ₂ q := fun q h => by
    show S₂ (S₁ q) = _
    rw [hi₁ q (by linarith), hi₂ _ (by simpa [prismMap] using h)]
    simp [prismMap]
  -- the movie becomes the product
  set U := openBox η (1 / 2) (1 / 8) (3 / 8) ∪ openBox η (1 / 2) (5 / 8) (7 / 8) with hU
  set X₁ := piercedCube U with hX₁
  have hopen : ∀ {a b : ℝ}, a < b → ∀ q : Fin 3 → ℝ, q ∈ openBox η (1 / 2) a b ↔
      (q 0 ∈ Ioo c (1 - c) ∧ q 1 ∈ Ioo c (1 - c)) ∧ q 2 ∈ Ioo a b := fun {a b} hab q => by
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [squeezeBox_apply_zero, ← k1, ← k0]; exact ⟨hkm (hv 0).1, hkm (hv 0).2⟩
      · rw [squeezeBox_apply_one, ← k1, ← k0]; exact ⟨hkm (hv 1).1, hkm (hv 1).2⟩
      · rw [squeezeBox_apply_two]
        constructor <;> nlinarith [(hv 2).1, (hv 2).2]
    · rintro ⟨⟨h0, h1⟩, h2⟩
      obtain ⟨x, hx⟩ := hks (q 0)
      obtain ⟨y, hy⟩ := hks (q 1)
      rw [← hx, ← k1, ← k0, mem_Ioo, hkm.lt_iff_lt, hkm.lt_iff_lt] at h0
      rw [← hy, ← k1, ← k0, mem_Ioo, hkm.lt_iff_lt, hkm.lt_iff_lt] at h1
      have hab' := sub_pos.2 hab
      refine ⟨![x, y, (q 2 - a) / (b - a)], fun i => ?_, ?_⟩
      · fin_cases i
        exacts [h0, h1, ⟨div_pos (sub_pos.2 h2.1) hab', (div_lt_one hab').2 (by linarith [h2.2])⟩]
      · funext i
        fin_cases i
        exacts [hx, hy, by simp [squeezeBox]; field_simp; ring]
  have Tmem : ∀ q, T q ∈ X₁ ↔ q ∈ X₁ := fun q => by
    simp only [hX₁, hU, piercedCube, Set.mem_sdiff, mem_ofPred_eq, mem_union,
      hopen (show (1 : ℝ) / 8 < 3 / 8 by norm_num), hopen (show (5 : ℝ) / 8 < 7 / 8 by norm_num),
      switch_cube_iff fixT lev (by linarith : (0 : ℝ) ≤ c), switch_square_iff fixT, lev]
  have hTX : T '' X₁ = X₁ := Set.ext fun q => ⟨fun ⟨r, hr, e⟩ => e ▸ (Tmem r).2 hr, fun hq =>
    ⟨T.symm q, (Tmem _).1 ((T.apply_symm_apply q).symm ▸ hq), T.apply_symm_apply q⟩⟩
  set ν := heightSwitch (3 / 4) (productMark FoldedLabel.glyph Y)
    (productMark FoldedLabel.glyph W) with hνdef
  set μ := heightSwitch (1 / 4) (productMark FoldedLabel.glyph X) ν with hμdef
  have hout : ∀ {a b : ℝ}, a < b → openBox η (1 / 2) a b ⊆ U → ∀ q ∈ X₁, q 2 ∈ Ioo a b →
      ¬(q 0 ∈ Ioo c (1 - c) ∧ q 1 ∈ Ioo c (1 - c)) :=
    fun {a b} hab hsub q hq hz h => hq.2 (hsub ((hopen hab q).2 ⟨h, hz⟩))
  have hmargin : ∀ q : Fin 3 → ℝ, ¬(q 0 ∈ Ioo c (1 - c) ∧ q 1 ∈ Ioo c (1 - c)) →
      q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 := fun q hq => by
    simp only [mem_Ioo, not_and_or, not_lt] at hq
    rcases hq with (h | h) | (h | h)
    exacts [.inl (by linarith), .inr (.inl (by linarith)), .inr (.inr (.inl (by linarith))),
      .inr (.inr (.inr (by linarith)))]
  have hclosed : IsClosed X₁ := isClosed_piercedCube
    ((isOpen_openBox hη2 hk (by norm_num)).union (isOpen_openBox hη2 hk (by norm_num)))
  have hregμ : IsRegularPicture μ X₁ := by
    have margin₁ : ∀ q ∈ X₁, q 2 = 1 / 4 → q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 :=
      fun q hq e => hmargin q (hout (by norm_num) subset_union_left q hq (by rw [e]; norm_num))
    have margin₂ : ∀ q ∈ X₁, q 2 = 3 / 4 → q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 :=
      fun q hq e => hmargin q (hout (by norm_num) subset_union_right q hq (by rw [e]; norm_num))
    refine ((hreg X).mono (subset_univ _)).heightSwitch hclosed
      (((hreg Y).mono (subset_univ _)).heightSwitch hclosed ((hreg W).mono (subset_univ _))
        (fun q hq e => productMark_eq_of_margin hη₀.le hη2 hY hW (margin₂ q hq e))
        fun q hq e => productMark_ne_crease_of_margin hη₀.le hη2 hY (margin₂ q hq e))
      (fun q hq e => ?_) fun q hq e => productMark_ne_crease_of_margin hη₀.le hη2
        hX (margin₁ q hq e)
    rw [hνdef, heightSwitch_of_le (by rw [e]; norm_num)]
    exact productMark_eq_of_margin hη₀.le hη2 hX hY (margin₁ q hq e)
  have same : ∀ q : Fin 3 → ℝ, ¬(q 0 ∈ Ioo c (1 - c) ∧ q 1 ∈ Ioo c (1 - c)) →
      μ q = productMark FoldedLabel.glyph X q := fun q hq => by
    simp only [hμdef, hνdef, heightSwitch]
    split_ifs
    exacts [rfl, productMark_eq_of_margin hη₀.le hη2 hY hX (hmargin q hq),
      productMark_eq_of_margin hη₀.le hη2 hW hX (hmargin q hq)]
  have kT : KeepsMarks T X₁ μ (productMark FoldedLabel.glyph X) := by
    refine KeepsMarks.of_slab (hS₂.comp hS₁) (hS₁'.comp hS₂') (hout (by norm_num)
      subset_union_left) hregμ.isTame.isVolume (hvol₀ _) ?_ ?_ ?_
    · exact ⟨Homeomorph.refl _, KeepsMarks.refl fun q hq =>
        heightSwitch_of_le (le_trans hq.2 (by norm_num)), fun q _ hq => Tlow q hq⟩
    · exact ⟨Homeomorph.refl _, KeepsMarks.refl fun q hq => same q (slabSide_eq_zero.1 hq.2).2,
        fun q _ hq => fixT q (not_and_or.1 (slabSide_eq_zero.1 hq).2)⟩
    refine ⟨T, ?_, fun _ _ _ => rfl⟩
    set X₂ := X₁ ∩ {q : Fin 3 → ℝ | 3 / 8 ≤ q 2}
    have hμν : EqOn μ ν X₂ := fun q hq =>
      heightSwitch_of_lt (lt_of_lt_of_le (by norm_num) hq.2)
    refine KeepsMarks.of_slab (hS₂.comp hS₁) (hS₁'.comp hS₂') (fun q hq => hout (by norm_num)
      subset_union_right q hq.1) (IsVolume.mono hregμ.isTame.isVolume inter_subset_left)
      (hvol₀ _) ?_ ?_ ?_
    · exact ⟨prismMap χ₁, (hχ₁.keeps.mono (subset_univ _)).congr_left fun q hq =>
        (hμν hq.1).trans (heightSwitch_of_le (le_trans hq.2 (by norm_num))),
        fun q hq h => Tmid q hq.2 h⟩
    · exact ⟨Homeomorph.refl _, KeepsMarks.refl fun q hq => same q (slabSide_eq_zero.1 hq.2).2,
        fun q _ hq => fixT q (not_and_or.1 (slabSide_eq_zero.1 hq).2)⟩
    · exact ⟨prismMap χ₂, (hχ₂.keeps.mono (subset_univ _)).congr_left fun q hq =>
        (hμν hq.1).trans (heightSwitch_of_lt (lt_of_lt_of_le (by norm_num) hq.2)),
        fun q _ h => Thigh q h⟩
  obtain ⟨V, hVh, hVp⟩ := hV
  have hVT := hVp.push kT hTX (hvol₀ _)
  -- the holes
  obtain ⟨H₁, hH₁, e₁⟩ := exists_squeezeBox (η := η) (k := 1 / 2) (a := 1 / 8) (b := 3 / 8) hη2 hk
    (by norm_num)
  obtain ⟨H₂, hH₂, e₂⟩ := exists_squeezeBox (η := η) (k := 1 / 2) (a := 5 / 8) (b := 7 / 8) hη2 hk
    (by norm_num)
  have keepH : ∀ {H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {a b : ℝ}, IsAxisBox H →
      (∀ q, H q = squeezeBox η (1 / 2) a b q) → ∀ S,
      KeepsMarks H S (productMark FoldedLabel.glyph X) (productMark FoldedLabel.glyph X) :=
    fun {H a b} ⟨h, h', gs, hm, hg⟩ e S => keepsMarks_axisMap h h' hg hm fun q _ => by
      rw [e]; exact hdraw hX (q 0) (q 1)
  have inbox : ∀ {a b : ℝ} {v : Fin 3 → ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ i, v i ∈ Icc (0 : ℝ) 1) → (∀ i, squeezeBox η (1 / 2) a b v i ∈ Icc (0 : ℝ) 1) ∧
        squeezeBox η (1 / 2) a b v 2 ∈ Icc a b := fun {a b v} ha hab hb hv =>
    ⟨(squeezeBox_deep hη₀.le hη2 hk (by norm_num) ha hab hb hv (d := 0) (by linarith) ha
      (by linarith)).1, (squeezeBox_mem hη₀.le hη2 hk hab hv).2⟩
  set C : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} with hC
  have sub₁ : I₁ ⊆ C ∧ B₁ ⊆ C := ⟨u₁ ▸ subset_union_left, u₁ ▸ subset_union_right⟩
  have sub₂ : I₂ ⊆ C ∧ B₂ ⊆ C := ⟨u₂ ▸ subset_union_left, u₂ ▸ subset_union_right⟩
  have disj : Disjoint (H₁ '' C) (H₂ '' C) := disjoint_left.2 fun q hq hq' => by
    obtain ⟨v, hv, rfl⟩ := hq
    obtain ⟨w, hw, e⟩ := hq'
    have h₁ := (inbox (a := 1 / 8) (b := 3 / 8) (by norm_num) (by norm_num) (by norm_num) hv).2
    have h₂ := (inbox (a := 5 / 8) (b := 7 / 8) (by norm_num) (by norm_num) (by norm_num) hw).2
    rw [← e₁] at h₁
    rw [← e₂, e] at h₂
    linarith [h₁.2, h₂.1]
  -- a point of a closed hole in the pierced cube is a place of the sphere
  have meet : ∀ {Z Z' : FoldedSequence f g} {H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {a b : ℝ}, a < b →
      openBox η (1 / 2) a b ⊆ U → (∀ q, H q = squeezeBox η (1 / 2) a b q) →
      ∀ q ∈ H '' C, q ∈ X₁ → ∃ x, T (squeezeBox η (1 / 2) a b
        ((P.sphereChart Z Z').toHomeomorph x).1) = q := by
    intro Z Z' H a b hab hsub e q hq hqX
    obtain ⟨v, hv, rfl⟩ := hq
    obtain ⟨hs', hs2⟩ := squeezeBox_mem (k := 1 / 2) hη₀.le hη2 hk hab.le hv
    rw [show η * (1 - 1 / 2) = c by rw [hcdef]; ring] at hs'
    have hu := switch_mem_box fixT (q := T.symm (H v))
      ((T.apply_symm_apply (H v)).symm ▸ e v ▸ hs' 0 (by decide))
      ((T.apply_symm_apply (H v)).symm ▸ e v ▸ hs' 1 (by decide))
    have hu2 : T.symm (H v) 2 ∈ Icc a b := by
      rw [← lev (T.symm (H v)), T.apply_symm_apply, e]; exact hs2
    obtain ⟨x, hx⟩ := hks (T.symm (H v) 0)
    obtain ⟨y, hy⟩ := hks (T.symm (H v) 1)
    rw [← hx, ← hy, ← k1, ← k0, mem_Icc, mem_Icc, hkm.le_iff_le, hkm.le_iff_le, hkm.le_iff_le,
      hkm.le_iff_le] at hu
    have hab' := sub_pos.2 hab
    set r : Fin 3 → ℝ := ![x, y, (T.symm (H v) 2 - a) / (b - a)]
    have hr : ∀ i, r i ∈ Icc (0 : ℝ) 1 := fun i => by
      fin_cases i
      exacts [hu.1, hu.2, ⟨div_nonneg (sub_nonneg.2 hu2.1) hab'.le,
        (div_le_one hab').2 (by linarith [hu2.2])⟩]
    have hre : squeezeBox η (1 / 2) a b r = T.symm (H v) := funext fun i => by
      fin_cases i
      exacts [hx, hy, by simp [squeezeBox, r]; field_simp; ring]
    have hrb : r ∈ cubeBoundary := mem_cubeBoundary_of_squeezeBox hsub hr
      (hre ▸ (Tmem _).1 ((T.apply_symm_apply (H v)).symm ▸ hqX))
    obtain ⟨z, hz⟩ := (P.sphereChart Z Z').toHomeomorph.surjective ⟨r, hrb⟩
    exact ⟨z, by rw [hz]; show T (squeezeBox η (1 / 2) a b r) = _; rw [hre, T.apply_symm_apply]⟩
  -- the places of the holes and of the end
  have hedge : ∀ x : ℝ, (x = 0 ∨ x = 1) → k x ∉ Ioo c (1 - c) ∧ x ∉ Ioo c (1 - c) := by
    rintro x (rfl | rfl)
    · exact ⟨k0.symm ▸ fun h => h.1.false, fun h => by linarith [h.1]⟩
    · exact ⟨k1.symm ▸ fun h => h.2.false, fun h => by linarith [h.2]⟩
  have side : ∀ {p : Fin 3 → ℝ}, p ∈ cubeBoundary → p 2 ≠ 0 → p 2 ≠ 1 →
      (p 0 = 0 ∨ p 0 = 1) ∨ p 1 = 0 ∨ p 1 = 1 := fun {p} hp h0 h1 => by
    obtain ⟨i, hi⟩ := hp.2
    fin_cases i
    exacts [.inl hi, .inr hi, absurd hi (not_or.2 ⟨h0, h1⟩)]
  have hχ₁k' : ∀ x y, χ₁ (marginSqueeze η 2⁻¹ x, marginSqueeze η 2⁻¹ y) =
      (marginSqueeze η 2⁻¹ (ψ₁ (x, y)).1, marginSqueeze η 2⁻¹ (ψ₁ (x, y)).2) := by
    simpa [hkdef] using hχ₁k
  have hχ₂k' : ∀ x y, χ₂ (marginSqueeze η 2⁻¹ x, marginSqueeze η 2⁻¹ y) =
      (marginSqueeze η 2⁻¹ (φ₂ (x, y)).1, marginSqueeze η 2⁻¹ (φ₂ (x, y)).2) := by
    simpa [hkdef] using hχ₂k
  have place₁ : ∀ p ∈ cubeBoundary, T (squeezeBox η (1 / 2) (1 / 8) (3 / 8) p) =
      H₁ (turnFace true ψ₁ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p)) := by
    intro p hp
    rw [e₁]
    rcases eq_or_ne (p 2) 0 with h0 | h0
    · rw [Tlow _ (by simp [squeezeBox, h0])]
      simp [turnFace, squeezeBox, h0]
    rcases eq_or_ne (p 2) 1 with h1 | h1
    · rw [Tmid _ (by simp [squeezeBox, h1]) (by simp [squeezeBox, h1]; norm_num)]
      funext i
      fin_cases i <;> simp [turnFace, squeezeBox, prismMap, h1, hχ₁k']
    rw [fixT _ ((side hp h0 h1).imp (fun e => (hedge _ e).1) fun e => (hedge _ e).1)]
    simp [turnFace, h0, h1]
  have place₂ : ∀ p ∈ cubeBoundary, T (squeezeBox η (1 / 2) (5 / 8) (7 / 8) p) =
      H₂ (turnFace true φ₂ (turnFace false ψ₁ p)) := by
    intro p hp
    rw [e₂]
    rcases eq_or_ne (p 2) 0 with h0 | h0
    · rw [Tmid _ (by simp [squeezeBox, h0]; norm_num) (by simp [squeezeBox, h0])]
      funext i
      fin_cases i <;> simp [turnFace, squeezeBox, prismMap, h0, hχ₁k']
    rcases eq_or_ne (p 2) 1 with h1 | h1
    · rw [Thigh _ (by simp [squeezeBox, h1])]
      funext i
      fin_cases i <;> simp [turnFace, squeezeBox, prismMap, h1, hχ₂k']
    rw [fixT _ ((side hp h0 h1).imp (fun e => (hedge _ e).1) fun e => (hedge _ e).1)]
    simp [turnFace, h0, h1]
  -- the parts drawn
  have q₁ := p₁.push (keepH hH₁ e₁ I₁) rfl (hvol₀ _)
  have q₂ := p₂.push (keepH hH₂ e₂ I₂) rfl (hvol₀ _)
  have r₁ := c₁.push (keepH hH₁ e₁ B₁) rfl (hvol₀ _)
  have r₂ := c₂.push (keepH hH₂ e₂ B₂) rfl (hvol₀ _)
  set ρ := tensorPlace (fun _ : (DefectObj.empty D).complex.Space => H₁ 0)
    fun _ : (DefectObj.empty D).complex.Space => H₂ 0
  set κ := tensorPlace (fun x => H₁ (κ₁ x)) fun x => H₂ (κ₂ x)
  set κ' := fun z => T (tensorPlace
    (fun x => squeezeBox η (1 / 2) (1 / 8) (3 / 8) ((P.sphereChart X Y).toHomeomorph x).1)
    (fun x => squeezeBox η (1 / 2) (5 / 8) (7 / 8) ((P.sphereChart Y W).toHomeomorph x).1) z)
    with hκ'
  have hA : (W₁.tensor W₂).toPrebordism.IsPictured (H₁ '' I₁ ∪ H₂ '' I₂)
      (productMark FoldedLabel.glyph X) ρ κ :=
    Prebordism.IsDrawn.tensor W₁.hasEnds W₂.hasEnds (hvol₀ _) (hvol₀ _) q₁ q₂
      (disj.mono (image_mono sub₁.1) (image_mono sub₂.1)) tensorPlace_left tensorPlace_right
      tensorPlace_left tensorPlace_right
  have hB : (Prebordism.cylinder ((P.sphere X Y).tensor (P.sphere Y W))).IsPictured
      (H₁ '' B₁ ∪ H₂ '' B₂) (productMark FoldedLabel.glyph X) κ κ' := by
    refine Prebordism.IsPictured.of_isoRelEnds
      ((Prebordism.hasEnds_cylinder _).tensor (Prebordism.hasEnds_cylinder _)) ?_
      (Prebordism.isoRelEnds_tensor_cylinder _ _) (hvol₀ _)
    refine Prebordism.IsDrawn.tensor (Prebordism.hasEnds_cylinder _)
      (Prebordism.hasEnds_cylinder _) (hvol₀ _) (hvol₀ _) r₁ r₂
      (disj.mono (image_mono sub₁.2) (image_mono sub₂.2)) tensorPlace_left tensorPlace_right
      (fun x z hz => ?_) fun x z hz => ?_
    · simp only [hκ', tensorPlace_left x z hz]
      exact place₁ _ ((P.sphereChart X Y).toHomeomorph x).2
    · simp only [hκ', tensorPlace_right x z hz]
      exact place₂ _ ((P.sphereChart Y W).toHomeomorph x).2
  have inl : ∀ {α : (P.sphere X Y).complex.Space → Fin 3 → ℝ}
      {β : (P.sphere Y W).complex.Space → Fin 3 → ℝ} x, α x ∈ range (tensorPlace α β) :=
    fun x => let ⟨z, hz⟩ := exists_left_point x; ⟨z, tensorPlace_left x z hz⟩
  have inr : ∀ {α : (P.sphere X Y).complex.Space → Fin 3 → ℝ}
      {β : (P.sphere Y W).complex.Space → Fin 3 → ℝ} x, β x ∈ range (tensorPlace α β) :=
    fun x => let ⟨z, hz⟩ := exists_right_point x; ⟨z, tensorPlace_right x z hz⟩
  have meet₁ : (H₁ '' I₁ ∪ H₂ '' I₂) ∩ (H₁ '' B₁ ∪ H₂ '' B₂) ⊆ range κ := by
    rintro q ⟨hp | hp, hp' | hp'⟩
    · obtain ⟨v, hv, rfl⟩ := hp
      obtain ⟨x, hx⟩ := i₁ ⟨hv, (H₁.injective.mem_set_image).1 hp'⟩
      exact hx ▸ inl x
    · exact absurd (image_mono sub₂.2 hp') (disjoint_left.1 disj (image_mono sub₁.1 hp))
    · exact absurd (image_mono sub₂.1 hp) (disjoint_left.1 disj (image_mono sub₁.2 hp'))
    · obtain ⟨v, hv, rfl⟩ := hp
      obtain ⟨x, hx⟩ := i₂ ⟨hv, (H₂.injective.mem_set_image).1 hp'⟩
      exact hx ▸ inr x
  have meet₂ : (H₁ '' B₁ ∪ H₂ '' B₂) ∩ X₁ ⊆ range κ' := by
    rintro q ⟨hp | hp, hq⟩
    · obtain ⟨x, hx⟩ := meet (Z := X) (Z' := Y) (by norm_num) subset_union_left e₁ q
        (image_mono sub₁.2 hp) hq
      obtain ⟨z, hz⟩ := exists_left_point (P := P.sphere Y W) x
      exact ⟨z, by simp only [hκ', tensorPlace_left x z hz]; exact hx⟩
    · obtain ⟨x, hx⟩ := meet (Z := Y) (Z' := W) (by norm_num) subset_union_right e₂ q
        (image_mono sub₂.2 hp) hq
      obtain ⟨z, hz⟩ := exists_right_point (M := P.sphere X Y) x
      exact ⟨z, by simp only [hκ', tensorPlace_right x z hz]; exact hx⟩
  have apart : Disjoint (H₁ '' I₁ ∪ H₂ '' I₂) X₁ := disjoint_left.2 fun q hp hq => by
    have deep : ∀ v : Fin 3 → ℝ, δ ≤ cubeDepth v → v ∈ cubeBoundary → False := fun v hv hb => by
      have := (mem_cubeBoundary_iff.1 ⟨⟨fun i => (hb.1 i).1, fun i => (hb.1 i).2⟩, hb.2⟩).2
      linarith
    rcases hp with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact deep v (d₁ v hv) (mem_cubeBoundary_of_squeezeBox subset_union_left (sub₁.1 hv)
        (e₁ v ▸ hq))
    · exact deep v (d₂ v hv) (mem_cubeBoundary_of_squeezeBox subset_union_right (sub₂.1 hv)
        (e₂ v ▸ hq))
  have hfill : H₁ '' I₁ ∪ H₂ '' I₂ ∪ (H₁ '' B₁ ∪ H₂ '' B₂) ∪ X₁ = C := by
    have v₁ : H₁ '' I₁ ∪ H₁ '' B₁ = H₁ '' C := by rw [← image_union, u₁]
    have v₂ : H₂ '' I₂ ∪ H₂ '' B₂ = H₂ '' C := by rw [← image_union, u₂]
    rw [union_union_union_comm, v₁, v₂]
    have hf := piercedCube_fill (Z₁ := ∅) (Z₂ := ∅) H₁.injective H₂.injective
      (fun v hv => e₁ v ▸ (inbox (by norm_num) (by norm_num) (by norm_num) hv).1)
      (fun v hv => e₂ v ▸ (inbox (by norm_num) (by norm_num) (by norm_num) hv).1)
      (fun p q hp hq h => disjoint_left.1 disj ⟨p, hp, rfl⟩ ⟨q, hq, h.symm⟩) (empty_subset _)
      (empty_subset _)
    rw [image_empty, image_empty, union_empty, piercedCube_empty] at hf
    refine Eq.trans ?_ hf
    simp only [hX₁, hU, openBox, ← funext e₁, ← funext e₂]
    ac_rfl
  have hsum : IsPicturedHom ((W₁.toHom ⊗ₘ W₂.toHom) ≫ (P.vcomp X Y W).toHom) C
      (productMark FoldedLabel.glyph X) ρ
      fun x => T ((P.sphereChart X W).toHomeomorph x).1 := by
    refine ⟨(W₁.tensor W₂).comp V, ?_, hfill ▸ Prebordism.IsDrawn.comp (W₁.tensor W₂).hasEnds
      V.hasEnds (hvol₀ _) (hvol₀ _) (hvol₀ _) hA hB hVT meet₁ meet₂ apart⟩
    rw [← hVh]
    rfl
  refine ⟨χ₂, ⟨IsDiagramMap.refl fun _ _ => rfl, hχ₂, ?_⟩, fun e => ?_, hχ₂f⟩
  swap
  · have hid : ∀ p, φ₂ p = p := fun p => by
      obtain ⟨x, hx⟩ := surjective_shellCoord δ p.1
      obtain ⟨y, hy⟩ := surjective_shellCoord δ p.2
      simpa [e, hx, hy] using hφ₂k x y
    refine Homeomorph.ext fun p => ?_
    obtain ⟨x, hx⟩ := hks p.1
    obtain ⟨y, hy⟩ := hks p.2
    simpa [hid, hx, hy] using hχ₂k x y
  obtain ⟨V', hV', hVp'⟩ := hsum.leftUnitor_inv
  refine ⟨V', hV', hVp'.congr_places (fun x => isEmpty_empty.elim x) fun x => ?_⟩
  have hp := ((P.sphereChart X W).toHomeomorph x).2
  generalize ((P.sphereChart X W).toHomeomorph x).1 = p at hp ⊢
  rcases eq_or_ne (p 2) 0 with h0 | h0
  · rw [Tlow _ (by rw [h0]; norm_num)]
    simp [turnFace, h0]
    funext i; fin_cases i <;> simp [h0]
  rcases eq_or_ne (p 2) 1 with h1 | h1
  · rw [Thigh _ (by rw [h1]; norm_num)]
    simp [turnFace, prismMap, h1]
  rw [fixT _ ((side hp h0 h1).imp (fun e => (hedge _ e).2) fun e => (hedge _ e).2)]
  simp [turnFace, h0, h1]

/-- Stacked product cells make a product cell, turned nowhere if the upper one is not turned at
the top. -/
theorem DualPresentation.IsProductCell.vcompBalls {s : DefectObj.empty D ⟶ P.sphere X Y}
    {t : DefectObj.empty D ⟶ P.sphere Y W} {τ τ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hs : P.IsProductCell s X (Homeomorph.refl _) τ) (ht : P.IsProductCell t X τ τ') :
    ∃ χ, P.IsProductCell (P.dualGrayBordisms.vcompBalls s t) X (Homeomorph.refl _) χ ∧
      (τ' = Homeomorph.refl _ → χ = Homeomorph.refl _) ∧ ∃ c, 0 < c ∧
        ∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) → χ p = p := by
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [X, Y, W]
  have hδ : min (η / 4) (1 / 16) ≤ η / 4 := min_le_left _ _
  have hδ' : min (η / 4) (1 / 16) ≤ (1 : ℝ) / 16 := min_le_right _ _
  obtain ⟨χ, h, e, hf⟩ := hs.vcompBalls_of_isPictured ht (hm η le_rfl X (by simp))
    (hm η le_rfl Y (by simp)) (hm η le_rfl W (by simp)) hη₀ hη
    (fun Z => Z.isRegularPicture FoldedLabel.glyph hglyph)
    (fun Z Z' => ⟨isTame_sphereMark FoldedLabel.glyph hglyph Z Z',
      (isRegularPicture_sphereMark FoldedLabel.glyph hglyph Z Z').steady⟩)
    (isNormal_of_vcompBall (δ := min (η / 4) (1 / 16)) hglyph (P.vcomp_isBall X Y W)
      (hm η le_rfl X (by simp)) (hm η le_rfl Y (by simp)) (hm η le_rfl W (by simp)) hη
      (lt_min (by linarith) (by norm_num)) (by linarith) (by linarith)
      ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨by norm_num, by norm_num⟩ (by linarith)).pictured
  exact ⟨χ, h, e, η / 2, half_pos hη₀, hf⟩

/-- Stacked cells make a cell. -/
theorem DualPresentation.IsCell.vcompBalls {s : DefectObj.empty D ⟶ P.sphere X Y}
    {t : DefectObj.empty D ⟶ P.sphere Y W} (hs : P.IsCell s) (ht : P.IsCell t) :
    P.IsCell (P.dualGrayBordisms.vcompBalls s t) := by
  have htame : ∀ Z : FoldedSequence f g,
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0 :=
    fun Z => (Z.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph).isTame
  obtain ⟨τ, hτ⟩ := hs
  obtain ⟨τ', hτ'⟩ := ht.exists_isProductCell hτ.top (htame _) (htame _) (htame _)
  obtain ⟨χ, hχ, -⟩ := hτ.vcompBalls hτ'
  exact ⟨χ, hχ⟩

end DefectTQFT

end
