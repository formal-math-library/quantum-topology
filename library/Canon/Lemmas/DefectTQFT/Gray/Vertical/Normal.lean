/-
The ball of vertical composition in normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.AxisNodes
import Canon.Lemmas.DefectTQFT.Gray.Engine.SqueezeBox
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereNormal
import Canon.Lemmas.DefectTQFT.Gray.Drawing.HeightSwitch

/-!
# Vertical composition in normal form

The ball of vertical composition is in normal form with both holes squeezed boxes at any two
intervals of heights: off the holes it shows the movie of the three sequences, switched inside
the intervals.

## Main results

* `DefectTQFT.isNormal_of_vcompBall`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

/-- The map that contracts the margins of the box of a cell onto those of the unit cube. -/
theorem exists_cellAxis {η : ℝ} (hη₀ : 0 < η) (hη : η ≤ 1 / 4) :
    ∃ g : ℝ → ℝ, IsPiecewiseAffine g ∧ StrictMono g ∧ Function.Surjective g ∧ g 0 = 0 ∧ g 1 = 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, marginClamp η (g x) = marginClamp η (max 0 (min 1 (innerCoord x)))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, g (1 / 4 + u / 2) = marginSqueeze η (1 / 2) u := by
  obtain ⟨g, hg, hm, hs, hn, hseg⟩ := exists_axisThrough 5
    (fun | 0 => 0 | 1 => 1 / 4 | 2 => 1 / 4 + η / 2 | 3 => 3 / 4 - η / 2 | 4 => 3 / 4 | _ => 1)
    (fun | 0 => 0 | 1 => η / 2 | 2 => η | 3 => 1 - η | 4 => 1 - η / 2 | _ => 1)
    (fun j hj => by interval_cases j <;> simp <;> linarith)
    (fun j hj => by interval_cases j <;> simp <;> linarith)
  have h1 : g (1 / 4) = η / 2 := by simpa using hn 1 (by norm_num)
  have h2 : g (1 / 4 + η / 2) = η := by simpa using hn 2 (by norm_num)
  have h3 : g (3 / 4 - η / 2) = 1 - η := by simpa using hn 3 (by norm_num)
  have s1 : ∀ x ∈ Icc (1 / 4) (1 / 4 + η / 2), g x = η / 2 + (x - 1 / 4) := fun x hx => by
    have h := hseg 1 (by norm_num) x (by simpa using hx)
    simp only [show η - η / 2 = η / 2 by ring, add_sub_cancel_left,
      div_self (half_pos hη₀).ne', one_mul] at h
    exact h
  have s2 : ∀ x ∈ Icc (1 / 4 + η / 2) (3 / 4 - η / 2), g x = innerCoord x := fun x hx => by
    have h := hseg 2 (by norm_num) x (by simpa using hx)
    have hslope : (1 - η - η) / (3 / 4 - η / 2 - (1 / 4 + η / 2)) = 2 := by
      rw [div_eq_iff (by linarith)]
      ring
    simp only [hslope] at h
    rw [h, innerCoord]
    ring
  have s3 : ∀ x ∈ Icc (3 / 4 - η / 2) (3 / 4), g x = 1 - η + (x - (3 / 4 - η / 2)) := fun x hx => by
    have h := hseg 3 (by norm_num) x (by simpa using hx)
    simp only [show 1 - η / 2 - (1 - η) = η / 2 by ring,
      show (3 : ℝ) / 4 - (3 / 4 - η / 2) = η / 2 by ring, div_self (half_pos hη₀).ne', one_mul] at h
    exact h
  refine ⟨g, hg, hm, hs, by simpa using hn 0 (by norm_num), by simpa using hn 5 le_rfl,
    fun x hx => ?_, fun u hu => ?_⟩
  · rcases le_total x (1 / 4 + η / 2) with h | h
    · have := (hm.monotone h).trans_eq h2
      simp only [marginClamp, innerCoord]
      grind
    rcases le_total (3 / 4 - η / 2) x with h' | h'
    · have := h3.symm.trans_le (hm.monotone h')
      simp only [marginClamp, innerCoord]
      grind
    · rw [s2 x ⟨h, h'⟩]
      simp only [marginClamp, innerCoord]
      grind
  · rcases le_total u η with h | h
    · rw [s1 _ ⟨by linarith [hu.1], by linarith⟩, marginSqueeze, marginClamp,
        min_eq_right (by linarith), max_eq_left h]
      ring
    rcases le_total (1 - η) u with h' | h'
    · rw [s3 _ ⟨by linarith, by linarith [hu.2]⟩, marginSqueeze, marginClamp, min_eq_left h',
        max_eq_right (by linarith)]
      ring
    · rw [s2 _ ⟨by linarith, by linarith⟩, marginSqueeze_of_mem ⟨h, h'⟩]
      simp [innerCoord]
      ring

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b} {X Y W : StepSequence G f g}
  {η δ a₁ s₁ b₁ a₂ s₂ b₂ : ℝ}

/-- The movie of three sequences with two switches is a sphere diagram. -/
theorem isSphereDiagram_vcompMovie
    (hglyph : glyph.IsLineOrTurn)
    (hX : X.HasMargin glyph η) (hY : Y.HasMargin glyph η) (hW : W.HasMargin glyph η)
    (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hδ₀ : 0 ≤ δ) (hδ : 2 * δ ≤ η) (h₁ : 2 * δ ≤ s₁)
    (h₁₂ : s₁ ≤ s₂) (h₂ : s₂ < 1 - 2 * δ) :
    IsSphereDiagram δ (heightSwitch s₁ (productMark glyph X)
        (heightSwitch s₂ (productMark glyph Y) (productMark glyph W))) ∧
      EqOn (heightSwitch s₁ (productMark glyph X)
        (heightSwitch s₂ (productMark glyph Y) (productMark glyph W)))
        (sphereMark glyph X W) cubeBoundary := by
  have e : EqOn (heightSwitch s₁ (productMark glyph X)
      (heightSwitch s₂ (productMark glyph Y) (productMark glyph W)))
      (sphereMark glyph X W) cubeBoundary := by
    intro p hp
    rw [← sphereMark_eq_heightSwitch hη₀ hη hX hW hp rfl rfl (s := s₁) (fun h => by linarith)
      (fun h => by linarith)]
    by_cases h : p 2 ≤ s₁
    · rw [heightSwitch_of_le h, heightSwitch_of_le h]
    rw [heightSwitch_of_lt (not_le.1 h), heightSwitch_of_lt (not_le.1 h)]
    by_cases h' : p 2 ≤ s₂
    · rw [heightSwitch_of_le h']
      refine productMark_eq_of_margin hη₀ hη hY hW ?_
      obtain ⟨i, hi⟩ := hp.2
      fin_cases i <;> simp at hi
      · rcases hi with hi | hi <;> simp [hi, hη₀]
      · rcases hi with hi | hi <;> simp [hi, hη₀]
      · rcases hi with hi | hi <;> linarith
    · rw [heightSwitch_of_lt (not_le.1 h')]
  exact ⟨isSphereDiagram_of_eqOn glyph hglyph ((hX.isFlat hδ).heightSwitch
    ((hY.isFlat hδ).heightSwitch (hW.isFlat hδ) (h₁.trans h₁₂) h₂) h₁ (h₁₂.trans_lt h₂)) e, e⟩

/-- A ball of vertical composition is in normal form with its holes at any two intervals of
heights. -/
theorem isNormal_of_vcompBall
    (hglyph : glyph.IsLineOrTurn)
    {M S T : DefectObj D} {V : DefectBordism (S.tensor T) M}
    {ψ : M.complex.PictureIso cubeBoundary (sphereMark glyph X W) fun q => [cubeOutward q]}
    {ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]}
    {ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph Y W) fun q => [cubeOutward q]}
    (hV : V.IsBallWithHoles (vcompMark glyph X Y W) ![1, 1, 2] ψ ψS 0 ψT (Pi.single 2 1))
    (hX : X.HasMargin glyph η) (hY : Y.HasMargin glyph η) (hW : W.HasMargin glyph η)
    (hη : η ≤ 1 / 4) (hδ₀ : 0 < δ) (hδ : 2 * δ ≤ η / 2) (hδa : 2 * δ ≤ a₁)
    (hs₁ : s₁ ∈ Ioo a₁ b₁) (h₁₂ : b₁ < a₂) (hs₂ : s₂ ∈ Ioo a₂ b₂) (hδb : 2 * δ ≤ 1 - b₂) :
    IsNormal V.toHom δ (fun x => (ψ.toHomeomorph x).1)
      (piercedCube (openBox η (1 / 2) a₁ b₁ ∪ openBox η (1 / 2) a₂ b₂))
      (heightSwitch s₁ (productMark glyph X)
        (heightSwitch s₂ (productMark glyph Y) (productMark glyph W)))
      (tensorPlace (fun x => squeezeBox η (1 / 2) a₁ b₁ (ψS.toHomeomorph x).1)
        fun x => squeezeBox η (1 / 2) a₂ b₂ (ψT.toHomeomorph x).1) := by
  have hη₀ : 0 < η := by linarith
  have hη2 : η ≤ 1 / 2 := by linarith
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  have hab₁ : a₁ < b₁ := hs₁.1.trans hs₁.2
  have hab₂ : a₂ < b₂ := hs₂.1.trans hs₂.2
  set size : Fin 3 → ℝ := ![1, 1, 2] with hsize
  set ν := heightSwitch s₁ (productMark glyph X)
    (heightSwitch s₂ (productMark glyph Y) (productMark glyph W))
  obtain ⟨hd, hbd⟩ := isSphereDiagram_vcompMovie hglyph hX hY hW hη₀.le hη2 hδ₀.le
    (by linarith : 2 * δ ≤ η) (by linarith [hs₁.1] : 2 * δ ≤ s₁)
    (by linarith [hs₁.2, hs₂.1] : s₁ ≤ s₂) (by linarith [hs₂.2])
  obtain ⟨e, e', he, hstr, hpic⟩ := hV.exists_isPictured
    (fun i => by fin_cases i <;> simp [hsize]) (isTame_vcompMark glyph hglyph X Y W _)
  -- the axis map
  have hsz : ∀ i, 0 < size i := fun i => by fin_cases i <;> simp [hsize]
  obtain ⟨gx, gxa, gxm, gxs, gx0, gx1, gxc, gxh⟩ := exists_cellAxis hη₀ hη
  obtain ⟨gz, gza, gzm, gzs, gzn, gzseg⟩ := exists_axisThrough 5
    (fun | 0 => 0 | 1 => 1 / 4 | 2 => 3 / 4 | 3 => 5 / 4 | 4 => 7 / 4 | _ => 2)
    (fun | 0 => 0 | 1 => a₁ | 2 => b₁ | 3 => a₂ | 4 => b₂ | _ => 1)
    (fun j hj => by interval_cases j <;> norm_num)
    (fun j hj => by interval_cases j <;> simp <;> linarith)
  have z0 : gz 0 = 0 := by simpa using gzn 0 (by norm_num)
  have z2 : gz (3 / 4) = b₁ := by simpa using gzn 2 (by norm_num)
  have z1 : gz (1 / 4) = a₁ := by simpa using gzn 1 (by norm_num)
  have z3 : gz (5 / 4) = a₂ := by simpa using gzn 3 (by norm_num)
  have z4 : gz (7 / 4) = b₂ := by simpa using gzn 4 (by norm_num)
  have z5 : gz 2 = 1 := by simpa using gzn 5 le_rfl
  have zh₁ : ∀ u ∈ Icc (0 : ℝ) 1, gz (1 / 4 + u / 2) = a₁ + (b₁ - a₁) * u := fun u hu => by
    refine (gzseg 1 (by norm_num) _ ?_).trans ?_
    · simp only
      constructor <;> linarith [hu.1, hu.2]
    · simp only
      ring
  have zh₂ : ∀ u ∈ Icc (0 : ℝ) 1, gz (5 / 4 + u / 2) = a₂ + (b₂ - a₂) * u := fun u hu => by
    refine (gzseg 3 (by norm_num) _ ?_).trans ?_
    · simp only
      constructor <;> linarith [hu.1, hu.2]
    · simp only
      ring
  set gs : Fin 3 → ℝ → ℝ := ![gx, gx, gz] with hgs
  have gm : ∀ i, StrictMono (gs i) := fun i => by fin_cases i <;> simpa [hgs]
  obtain ⟨R, hR, hR', hRg⟩ := exists_axisMap (g := gs)
    (fun i => by fin_cases i <;> simpa [hgs]) gm (fun i => by fin_cases i <;> simpa [hgs])
  obtain ⟨Q, hQ, hQ', hQg⟩ := exists_axisMap (g := fun i x => gs i (size i * x))
    (fun i => by
      fin_cases i <;> simp [hgs, hsize]
      exacts [gxa, gxa, gza.comp (IsPiecewiseAffine.id.const_mul 2)])
    (fun i x y h => gm i (mul_lt_mul_of_pos_left h (hsz i)))
    (fun i => by
      fin_cases i <;> simp [hgs, hsize]
      exacts [gxs, gxs, gzs.comp fun y => ⟨y / 2, by ring⟩])
  have hQbox : IsAxisBox Q :=
    ⟨hQ, hQ', fun i x => gs i (size i * x), fun i x y h => gm i (mul_lt_mul_of_pos_left h (hsz i)),
      hQg⟩
  have hRQ : ∀ p, R (fun i => size i * p i) = Q p := fun p => funext fun i => by rw [hRg, hQg]
  have Q0 : Q 0 = 0 := funext fun i => by
    fin_cases i <;> simp [hQg, hgs, hsize, gx0, z0]
  have Q1 : Q 1 = 1 := funext fun i => by
    fin_cases i <;> simp [hQg, hgs, hsize, gx1, z5]
  -- the holes
  have hhole : ∀ (o : Fin 3 → ℝ) (a b : ℝ), o 0 = 0 → o 1 = 0 →
      (∀ u ∈ Icc (0 : ℝ) 1, gz (o 2 + 1 / 4 + u / 2) = a + (b - a) * u) →
      ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) →
        R (holePlace o q) = squeezeBox η (1 / 2) a b q := fun o a b o0 o1 ho q hq => by
    funext i
    fin_cases i <;> simp [hRg, hgs, holePlace, squeezeBox, o0, o1]
    exacts [by simpa using gxh _ (hq 0), by simpa using gxh _ (hq 1), by simpa using ho _ (hq 2)]
  have hole₁ := hhole 0 a₁ b₁ rfl rfl fun u hu => by simpa using zh₁ u hu
  have hole₂ := hhole (Pi.single 2 1) a₂ b₂ (by simp) (by simp) fun u hu => by
    simpa [show (1 : ℝ) + 4⁻¹ = 5 / 4 by norm_num] using zh₂ u hu
  have hopen : ∀ (o : Fin 3 → ℝ) (a b : ℝ),
      (∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) →
        R (holePlace o q) = squeezeBox η (1 / 2) a b q) →
      ∀ q : Fin 3 → ℝ, R q ∈ openBox η (1 / 2) a b ↔
        ∀ i, q i - o i ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun o a b ho q => by
    constructor
    · rintro ⟨u, hu, h⟩ i
      rw [← ho u fun i => ⟨(hu i).1.le, (hu i).2.le⟩] at h
      rw [← R.injective h]
      simp only [holePlace]
      constructor <;> linarith [(hu i).1, (hu i).2]
    · intro h
      refine ⟨fun i => 2 * (q i - o i - 1 / 4),
        fun i => ⟨by linarith [(h i).1], by linarith [(h i).2]⟩, ?_⟩
      rw [← ho _ fun i => ⟨by linarith [(h i).1], by linarith [(h i).2]⟩]
      refine congrArg R (funext fun i => ?_)
      simp only [holePlace]
      ring
  have hcube : ∀ q : Fin 3 → ℝ, (∀ i, R q i ∈ Icc (0 : ℝ) 1) ↔ ∀ i,
    q i ∈ Icc 0 (size i) := fun q => by
    refine forall_congr' fun i => ?_
    have h0 : gs i 0 = 0 := by fin_cases i <;> simp [hgs, gx0, z0]
    have h1 : gs i (size i) = 1 := by fin_cases i <;> simp [hgs, hsize, gx1, z5]
    conv_lhs => rw [hRg, mem_Icc, ← h0, ← h1, (gm i).le_iff_le, (gm i).le_iff_le]
    rfl
  have houter : ∀ (o : Fin 3 → ℝ) (q : Fin 3 → ℝ), (¬∀ i, q i - o i ∈ Ioo (1 / 4 : ℝ) (3 / 4)) ↔
      ∃ i, q i - o i ≤ 1 / 4 ∨ 3 / 4 ≤ q i - o i := fun o q => by
    simp only [mem_Ioo, not_forall, not_and_or, not_lt]
  have hmem : ∀ q, R q ∈ piercedCube (openBox η (1 / 2) a₁ b₁ ∪ openBox η (1 / 2) a₂ b₂) ↔
      q ∈ boxWithHoles size [0, Pi.single 2 1] := fun q => by
    simp only [piercedCube, boxWithHoles, Set.mem_sdiff, mem_ofPred_eq, mem_union,
      hcube, hopen 0 a₁ b₁ hole₁, hopen (Pi.single 2 1) a₂ b₂ hole₂, not_or, houter,
      List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  -- the marks
  have hmark : ∀ q ∈ boxWithHoles size [0, Pi.single 2 1], ν (R q) = vcompMark glyph X Y W q := by
    rintro q ⟨hq, hqo⟩
    have hx : ∀ i, i ≠ 2 → marginClamp η (R q i) =
      marginClamp η (max 0 (min 1 (innerCoord (q i)))) :=
      fun i hi => by
        have := hq i
        fin_cases i <;> simp [hRg, hgs, hsize] at this ⊢
        exacts [gxc _ this, gxc _ this, absurd rfl hi]
    have hR2 : R q 2 = gz (q 2) := by simp [hRg, hgs]
    have hclamp : ∀ (o : Fin 3 → ℝ), (∃ i, q i - o i ≤ 1 / 4 ∨ 3 / 4 ≤ q i - o i) →
        innerClamp (q - o) ∈ cubeBoundary := fun o ⟨i, hi⟩ => by
      refine ⟨fun j => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, i, ?_⟩
      simp only [innerClamp, innerCoord, Pi.sub_apply]
      rcases hi with hi | hi
      · exact .inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
      · exact .inr (by rw [min_eq_left (by linarith), max_eq_right zero_le_one])
    have sub01 : ∀ i, i ≠ 2 → (q - (Pi.single 2 1 : Fin 3 → ℝ)) i = q i := fun i hi => by
      simp [Pi.single_eq_of_ne hi]
    by_cases h : q 2 ≤ 1
    · have hp : innerClamp q ∈ cubeBoundary := by simpa using hclamp 0 (hqo 0 (by simp))
      rw [vcompMark, if_pos h, cellMark,
        ← sphereMark_eq_heightSwitch hη₀.le hη2 hX hY hp (r := R q) (s := s₁) (hx 0 (by decide))
          (hx 1 (by decide)) (fun h0 => ?_) fun h1 => ?_]
      · have : R q 2 ≤ s₂ := by
          rw [hR2]
          exact ((gzm.monotone (h.trans (by norm_num : (1 : ℝ) ≤ 5 / 4))).trans_eq
            z3).trans hs₂.1.le
        by_cases h' : R q 2 ≤ s₁
        · simp only [ν, heightSwitch_of_le h']
        · simp only [ν, heightSwitch_of_lt (not_le.1 h'), heightSwitch_of_le this]
      · rw [hR2]
        refine ((gzm.monotone ?_).trans_eq z1).trans hs₁.1.le
        simp only [innerClamp, innerCoord] at h0
        grind
      · rw [hR2]
        refine hs₁.2.trans_le (z2.symm.trans_le (gzm.monotone ?_))
        simp only [innerClamp, innerCoord] at h1
        grind
    · have hp := hclamp (Pi.single 2 1) (hqo _ (by simp))
      rw [vcompMark, if_neg h, cellMark,
        ← sphereMark_eq_heightSwitch hη₀.le hη2 hY hW hp (r := R q) (s := s₂) ?_ ?_ (fun h0 => ?_)
          fun h1 => ?_]
      · have : s₁ < R q 2 := by
          rw [hR2]
          exact hs₁.2.trans_le (z2.symm.trans_le (gzm.monotone (by linarith)))
        simp only [ν, heightSwitch_of_lt this]
      · rw [hx 0 (by decide), innerClamp, sub01 0 (by decide)]
      · rw [hx 1 (by decide), innerClamp, sub01 1 (by decide)]
      · rw [hR2]
        refine ((gzm.monotone ?_).trans_eq z3).trans hs₂.1.le
        simp [innerClamp, innerCoord] at h0
        grind
      · rw [hR2]
        refine hs₂.2.trans_le (z4.symm.trans_le (gzm.monotone ?_))
        simp [innerClamp, innerCoord] at h1
        grind
  -- regularity
  have hclosed : IsClosed (piercedCube (openBox η (1 / 2) a₁ b₁ ∪ openBox η (1 / 2) a₂ b₂)) :=
    isClosed_piercedCube ((isOpen_openBox hη2 hk hab₁).union (isOpen_openBox hη2 hk hab₂))
  have hprod : ∀ (Z : StepSequence G f g) (U : Set (Fin 3 → ℝ)),
      IsRegularPicture (productMark glyph Z) U := fun Z U =>
    (Z.isRegularPicture glyph hglyph).mono (subset_univ _)
  have hreg : IsRegularPicture ν
      (piercedCube (openBox η (1 / 2) a₁ b₁ ∪ openBox η (1 / 2) a₂ b₂)) := by
    have margin₁ : ∀ q ∈ piercedCube (openBox η (1 / 2) a₁ b₁ ∪ openBox η (1 / 2) a₂ b₂),
        q 2 = s₁ → q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 := fun q hq e =>
      margin_of_notMem_openBox hη₀.le (e ▸ hs₁) fun hm => hq.2 (.inl hm)
    have margin₂ : ∀ q ∈ piercedCube (openBox η (1 / 2) a₁ b₁ ∪ openBox η (1 / 2) a₂ b₂),
        q 2 = s₂ → q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 := fun q hq e =>
      margin_of_notMem_openBox hη₀.le (e ▸ hs₂) fun hm => hq.2 (.inr hm)
    refine (hprod X _).heightSwitch hclosed ((hprod Y _).heightSwitch hclosed (hprod W _)
      (fun q hq e => productMark_eq_of_margin hη₀.le hη2 hY hW (margin₂ q hq e))
      fun q hq e => productMark_ne_crease_of_margin hη₀.le hη2 hY (margin₂ q hq e))
      (fun q hq e => ?_) fun q hq e =>
        productMark_ne_crease_of_margin hη₀.le hη2 hX (margin₁ q hq e)
    rw [heightSwitch_of_le (show q 2 ≤ s₂ by linarith [hs₁.2, hs₂.1])]
    exact productMark_eq_of_margin hη₀.le hη2 hX hY (margin₁ q hq e)
  have hplaces : (fun z => R (tensorPlace (fun x => holePlace 0 (ψS.toHomeomorph x).1)
        (fun x => holePlace (Pi.single 2 1) (ψT.toHomeomorph x).1) z)) =
      tensorPlace (fun x => squeezeBox η (1 / 2) a₁ b₁ (ψS.toHomeomorph x).1)
        fun x => squeezeBox η (1 / 2) a₂ b₂ (ψT.toHomeomorph x).1 := funext fun z => by
    rcases exists_tensor_point S T z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
      exact hole₁ _ (ψS.toHomeomorph x).2.1
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
      exact hole₂ _ (ψT.toHomeomorph x).2.1
  rw [← hplaces]
  refine V.isNormal_of_push hpic (T := R)
    (keepsMarks_axisMap hR hR' hRg gm hmark) (Set.ext fun q => ?_) (he.comp_axisBox hQbox Q0 Q1)
    (fun x => hRQ _) hδ₀ (by linarith) (fun q hq => hq.1) (fun q hq hqd => ⟨hq, ?_⟩) hreg.isBent hd
    (fun p hp => ?_) (fun x => mem_cubeBoundary_iff_mem_cubeFrontier.1 (ψ.toHomeomorph x).2)
    fun z => ?_
  · exact ⟨fun ⟨r, hr, e⟩ => e ▸ (hmem r).2 hr, fun hq =>
      ⟨R.symm q, (hmem _).1 ((R.apply_symm_apply q).symm ▸ hq), R.apply_symm_apply q⟩⟩
  · rintro (hm | hm)
    · exact notMem_openBox_of_depth hη₀.le hη2 hk hab₁ (by linarith) hδa (by linarith) hqd hm
    · exact notMem_openBox_of_depth hη₀.le hη2 hk hab₂ (by linarith) (by linarith) hδb hqd hm
  · have hpb := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    obtain ⟨hp', -⟩ := mem_cubeFrontier.1 hp
    obtain ⟨π, hπ⟩ := mem_iUnion.1 hp
    have hm := (he.facetPair π).map_mem π ⟨hπ, hπ⟩
    have hin : (fun i => size i * e p i) ∈ boxWithHoles size [0, Pi.single 2 1] := by
      obtain ⟨j, c⟩ := π
      have hmj := hm.2
      refine ⟨fun i => ⟨mul_nonneg (by fin_cases i <;> simp [hsize]) (hm.1.1 i),
        mul_le_of_le_one_right (by fin_cases i <;> simp [hsize]) (hm.1.2 i)⟩, fun o ho => ?_⟩
      refine ⟨j, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      fin_cases j <;> rcases ho with rfl | rfl <;> cases c <;> simp [hsize] at hmj ⊢ <;>
        simp [hmj] <;> norm_num
    show (ν (Q (e p))).stratum = (ν p).stratum
    rw [← hRQ, hmark _ hin]
    exact (hstr p hpb).trans (congrArg Mark.stratum (hbd hpb)).symm
  · rcases exists_tensor_point S T z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, hole₁ _ (ψS.toHomeomorph x).2.1]
      exact squeezeBox_deep hη₀.le hη2 hk (by norm_num) (by linarith) hab₁.le (by linarith)
        (ψS.toHomeomorph x).2.1 (by linarith) hδa (by linarith)
    · rw [tensorPlace_right x z hx, hole₂ _ (ψT.toHomeomorph x).2.1]
      exact squeezeBox_deep hη₀.le hη2 hk (by norm_num) (by linarith) hab₂.le (by linarith)
        (ψT.toHomeomorph x).2.1 (by linarith) (by linarith) hδb

end DefectTQFT

end
