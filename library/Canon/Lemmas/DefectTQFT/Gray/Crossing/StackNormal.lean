/-
Normal forms one above the other.
-/
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Laws

/-!
# Normal forms one above the other

The vertical composite of two normal forms, whatever their holes, is in normal form in any picture
that shows the first below the middle level and the second above it, each at the level of its
quarter.

## Main definitions and results

* `DefectTQFT.holeLevel`, `DefectTQFT.levelPoint`.
* `DefectTQFT.Presentation.isNormal_vcomp_stack`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G}

/-- The level of a hole over the heights from `r` to `r + 1 / 4`. -/
def holeLevel (r z : ℝ) : ℝ := max 0 (min 1 ((z - r) * 4))

/-- The point over the heights from `r` to `r + 1 / 4` above a point of the cube. -/
def levelPoint (r : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ := ![q 0, q 1, r + q 2 / 4]

/-- Squeezing does not move a point deeper than the margin along the two first axes. -/
theorem squeezeBox_eq_levelPoint {η δ r : ℝ} (hη : η ≤ 2 * δ) {p : Fin 3 → ℝ}
    (hd : 2 * δ ≤ cubeDepth p) : squeezeBox η (1 / 2) r (r + 1 / 4) p = levelPoint r p := by
  simp only [cubeDepth, endDist, le_min_iff] at hd
  funext i
  fin_cases i <;>
    simp [squeezeBox_apply_zero, squeezeBox_apply_one, squeezeBox_apply_two, levelPoint,
      marginSqueeze, marginClamp] <;> grind

/-- A flat picture with a sphere on the boundary, read beside its hole. -/
theorem eq_heightSwitch_of_hole {d e : D.Label 3} {F F' : SurfaceWord A.data d e}
    {U V : StepSequence G F F'} {μ : (Fin 3 → ℝ) → Mark D.Label} {δ η k r₀ r₁ s w : ℝ}
    (hU : U.HasMargin glyph η) (hV : V.HasMargin glyph η) (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hμ : IsFlat δ μ) (hδ : η ≤ 2 * δ) (hδ' : δ ≤ 1 / 4)
    (hb : EqOn μ (sphereMark glyph U V) cubeBoundary) {q : Fin 3 → ℝ}
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (hbox : q ∉ openBox η k r₀ r₁) (hw : w ∈ Icc (0 : ℝ) 1)
    (h0 : w = 0 → q 2 ≤ s) (h1 : w = 1 → s < q 2) (hin : w ∈ Ioo (0 : ℝ) 1 → q 2 ∈ Ioo r₀ r₁) :
    μ ![q 0, q 1, w] = heightSwitch s (productMark glyph U) (productMark glyph V) q := by
  set pc : ℝ → ℝ := fun x => if x ≤ η then 0 else if 1 - η ≤ x then 1 else x with hpc
  set p : Fin 3 → ℝ := ![pc (q 0), pc (q 1), w] with hp
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, pc x ∈ Icc (0 : ℝ) 1 := fun x hx => by
    simp only [hpc, mem_Icc] at hx ⊢; grind
  have hclamp : ∀ ξ, η ≤ ξ → ξ ≤ 1 / 2 → ∀ x, marginClamp ξ (pc x) = marginClamp ξ x :=
    fun ξ h h' x => by simp only [hpc, marginClamp]; grind
  have hpb : p ∈ cubeBoundary := by
    refine ⟨fun i => by fin_cases i <;> simp [hp] <;>
      first | exact hw | exact hmem _ (hq 0) | exact hmem _ (hq 1), ?_⟩
    by_cases hwm : w ∈ Ioo (0 : ℝ) 1
    · rcases margin_of_notMem_openBox hη₀ (hin hwm) hbox with h | h | h | h
      · exact ⟨0, .inl (by simp [hp, hpc, h])⟩
      · exact ⟨0, .inr (by simp only [hp, hpc, Matrix.cons_val_zero]; grind)⟩
      · exact ⟨1, .inl (by simp [hp, hpc, h])⟩
      · exact ⟨1, .inr (by simp only [hp, hpc, Matrix.cons_val_one, Matrix.cons_val_zero]; grind)⟩
    · refine ⟨2, ?_⟩
      simp only [mem_Ioo, not_and, not_lt] at hwm
      rcases hw.1.eq_or_lt with h | h
      · exact .inl (by simp [hp, ← h])
      · exact .inr (by simp [hp, le_antisymm hw.2 (hwm h)])
  rw [hμ.eq_of_flatPoint_eq (q := p)
    (fun i => by fin_cases i <;> simp [hw.1, hw.2, (hq 0).1, (hq 0).2, (hq 1).1, (hq 1).2])
    hpb.1 (funext fun i => ?_), hb hpb]
  · exact (sphereMark_eq_heightSwitch hη₀ (by linarith) hU hV hpb
      (by simp [hp, hclamp η le_rfl (by linarith)]) (by simp [hp, hclamp η le_rfl (by linarith)])
      (fun h => h0 (by simpa [hp] using h)) fun h => h1 (by simpa [hp] using h)).symm
  · rw [flatPoint_apply, flatPoint_apply]
    fin_cases i <;> simp [hp, hclamp (2 * δ) hδ (by linarith)]

namespace Presentation

variable {P : Presentation glyph} {d e : D.Label 3} {F F' : SurfaceWord A.data d e}
  {U V W : StepSequence G F F'} {M M' : DefectObj D} {f₁ : M ⟶ P.sphere U V}
  {f₂ : M' ⟶ P.sphere V W} {δ₁ δ₂ : ℝ} {μ₁ μ₂ μ : (Fin 3 → ℝ) → Mark D.Label}
  {Z₁ Z₂ : Set (Fin 3 → ℝ)} {ρ₁ : M.complex.Space → Fin 3 → ℝ}
  {ρ₂ : M'.complex.Space → Fin 3 → ℝ}

/-- The vertical composite of two normal forms is in normal form in a picture that shows the first
below the middle level and the second above it. -/
theorem isNormal_vcomp_stack (hglyph : glyph.IsLineOrTurn)
    (hn₁ : IsNormal f₁ δ₁ (fun x => ((P.sphereChart U V).toHomeomorph x).1) (piercedCube Z₁) μ₁ ρ₁)
    (hb₁ : EqOn μ₁ (sphereMark glyph U V) cubeBoundary)
    (hZ₁ : Z₁ ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1})
    (hn₂ : IsNormal f₂ δ₂ (fun x => ((P.sphereChart V W).toHomeomorph x).1) (piercedCube Z₂) μ₂ ρ₂)
    (hb₂ : EqOn μ₂ (sphereMark glyph V W) cubeBoundary)
    (hZ₂ : Z₂ ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1})
    (hmark : ∀ q : Fin 3 → ℝ, q 1 ∈ Icc (0 : ℝ) 1 → μ q = if q 2 ≤ 1 / 2
      then μ₁ ![q 0, q 1, holeLevel (1 / 8) (q 2)] else μ₂ ![q 0, q 1, holeLevel (5 / 8) (q 2)]) :
    ∃ δ, IsNormal ((f₁ ⊗ₘ f₂) ≫ (P.vcomp U V W).toHom) δ
        (fun x => ((P.sphereChart U W).toHomeomorph x).1)
        (piercedCube (levelPoint (1 / 8) '' Z₁ ∪ levelPoint (5 / 8) '' Z₂)) μ
        (tensorPlace (fun x => levelPoint (1 / 8) (ρ₁ x)) fun x => levelPoint (5 / 8) (ρ₂ x)) ∧
      EqOn μ (sphereMark glyph U W) cubeBoundary := by
  obtain ⟨η₀, hη₀, hη₁, hm⟩ := exists_hasMargin (glyph := glyph) [U, V, W]
  have hδ₁ := hn₁.margin_pos
  have hδ₂ := hn₂.margin_pos
  have hd₁ := hn₁.margin_le
  have hd₂ := hn₂.margin_le
  set η := min η₀ (min (2 * δ₁) (2 * δ₂)) with hηdef
  have hη : 0 < η := lt_min hη₀ (lt_min (by linarith) (by linarith))
  have hη4 : η ≤ 1 / 4 := (min_le_left _ _).trans hη₁
  have he₁ : η ≤ 2 * δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have he₂ : η ≤ 2 * δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hU := hm η (min_le_left _ _) U (by simp)
  have hV := hm η (min_le_left _ _) V (by simp)
  have hW := hm η (min_le_left _ _) W (by simp)
  set δ := min (η / 8) (1 / 32)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδη : δ ≤ η / 8 := min_le_left _ _
  have hδn : δ ≤ 1 / 32 := min_le_right _ _
  have hg := isNormal_of_vcompBall hglyph (P.vcomp_isBall U V W) hU hV hW hη4 hδ (by linarith)
    (a₁ := 1 / 8) (s₁ := 1 / 4) (b₁ := 3 / 8) (a₂ := 5 / 8) (s₂ := 3 / 4) (b₂ := 7 / 8)
    (by linarith) ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨by norm_num, by norm_num⟩ (by linarith)
  have below : ∀ q ∈ piercedCube (openBox η (1 / 2) (1 / 8) (3 / 8) ∪
      openBox η (1 / 2) (5 / 8) (7 / 8)),
      μ q = heightSwitch (1 / 4) (productMark glyph U)
        (heightSwitch (3 / 4) (productMark glyph V) (productMark glyph W)) q := by
    rintro q ⟨hq, hn⟩
    rw [hmark q (hq 1)]
    have hw : ∀ t : ℝ, holeLevel t (q 2) ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    by_cases hz : q 2 ≤ 1 / 2
    · rw [if_pos hz]
      refine (eq_heightSwitch_of_hole hU hV hη.le hη4 hn₁.isDiagram.flat he₁ hd₁ hb₁ hq
        (s := 1 / 4) (fun hb => hn (.inl hb)) (hw _) ?_ ?_ ?_).trans ?_
      · simp only [holeLevel]; grind
      · simp only [holeLevel]; grind
      · simp only [holeLevel, mem_Ioo]; grind
      · simp only [heightSwitch]; grind
    · rw [if_neg hz]
      refine (eq_heightSwitch_of_hole hV hW hη.le hη4 hn₂.isDiagram.flat he₂ hd₂ hb₂ hq
        (s := 3 / 4) (fun hb => hn (.inr hb)) (hw _) ?_ ?_ ?_).trans ?_
      · simp only [holeLevel]; grind
      · simp only [holeLevel]; grind
      · simp only [holeLevel, mem_Ioo]; grind
      · simp only [heightSwitch]; grind
  have inside : ∀ {δ' : ℝ} {ν : (Fin 3 → ℝ) → Mark D.Label}, IsFlat δ' ν → η ≤ 2 * δ' → δ' ≤ 1 / 4 →
      ∀ (r₀ r₁ : ℝ), ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ν ![squeezeBox η (1 / 2) r₀ r₁ p 0, squeezeBox η (1 / 2) r₀ r₁ p 1, p 2] = ν p := by
    intro δ' ν hν hle hle' r₀ r₁ p hp
    have hm := strictMono_marginSqueeze (η := η) (k := 1 / 2) (by norm_num)
    have m : ∀ x ∈ Icc (0 : ℝ) 1, marginSqueeze η (1 / 2) x ∈ Icc (0 : ℝ) 1 := fun x hx => by
      have a₀ := hm.monotone hx.1
      have a₁ := hm.monotone hx.2
      rw [marginSqueeze_zero hη.le (by linarith)] at a₀
      rw [marginSqueeze_one hη.le (by linarith)] at a₁
      constructor <;> linarith
    refine hν.eq_of_flatPoint_eq (fun i => ?_) hp (funext fun i => ?_)
    · fin_cases i <;> simp [squeezeBox_apply_zero, squeezeBox_apply_one]
      exacts [by simpa using m _ (hp 0), by simpa using m _ (hp 1), hp 2]
    · have key : ∀ x, marginClamp (2 * δ') (marginSqueeze η (1 / 2) x) = marginClamp (2 * δ') x :=
        fun x => by simp only [marginSqueeze, marginClamp]; grind
      rw [flatPoint_apply, flatPoint_apply]
      fin_cases i <;> simp [squeezeBox_apply_zero, squeezeBox_apply_one]
      exacts [by simpa using key (p 0), by simpa using key (p 1)]
  have hfill := IsNormal.fill_squeeze (μ' := μ) (isTame_sphereMark glyph hglyph U V)
    (isRegularPicture_sphereMark glyph hglyph U V).steady (isTame_sphereMark glyph hglyph V W)
    (isRegularPicture_sphereMark glyph hglyph V W).steady hη.le (by linarith)
    ⟨by norm_num, by norm_num⟩ (by linarith) hδ.le (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) hg hn₁ hb₁ hZ₁ hn₂ hb₂ hZ₂ below
    (fun p hp => by
      have h2 : p 2 ∈ Icc (0 : ℝ) 1 := hp.1 2
      have hlev : holeLevel (1 / 8) (squeezeBox η (1 / 2) (1 / 8) (3 / 8) p 2) = p 2 := by
        simp only [squeezeBox_apply_two, holeLevel, mem_Icc] at h2 ⊢; grind
      rw [hmark _ ?_, if_pos (by rw [squeezeBox_apply_two]; linarith [h2.2]), hlev]
      · exact inside hn₁.isDiagram.flat he₁ hd₁ _ _ p hp.1
      · exact (squeezeBox_deep hη.le (by linarith) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hp.1 (d := 0) (by linarith) (by norm_num) (by norm_num)).1 1)
    (fun p hp => by
      have h2 : p 2 ∈ Icc (0 : ℝ) 1 := hp.1 2
      have hlev : holeLevel (5 / 8) (squeezeBox η (1 / 2) (5 / 8) (7 / 8) p 2) = p 2 := by
        simp only [squeezeBox_apply_two, holeLevel, mem_Icc] at h2 ⊢; grind
      rw [hmark _ ?_, if_neg (by rw [squeezeBox_apply_two]; linarith [h2.1]), hlev]
      · exact inside hn₂.isDiagram.flat he₂ hd₂ _ _ p hp.1
      · exact (squeezeBox_deep hη.le (by linarith) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hp.1 (d := 0) (by linarith) (by norm_num) (by norm_num)).1 1)
  refine ⟨δ, ?_, fun p hp => ?_⟩
  · have im : ∀ {Z : Set (Fin 3 → ℝ)} {δ' : ℝ}, η ≤ 2 * δ' →
        (∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → cubeDepth q ≤ 2 * δ' → q ∈ piercedCube Z) →
        Z ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1} → ∀ r,
        squeezeBox η (1 / 2) r (r + 1 / 4) '' Z = levelPoint r '' Z := fun he hd hZ r =>
      image_congr fun p hp => squeezeBox_eq_levelPoint he (le_of_not_ge fun h =>
        (hd p (fun i => Ioo_subset_Icc_self (hZ hp i)) h).2 hp)
    have e₁ : ∀ x, squeezeBox η (1 / 2) (1 / 8) (1 / 8 + 1 / 4) (ρ₁ x) =
        levelPoint (1 / 8) (ρ₁ x) := fun x => squeezeBox_eq_levelPoint he₁ (hn₁.depth_le x).2
    have e₂ : ∀ x, squeezeBox η (1 / 2) (5 / 8) (5 / 8 + 1 / 4) (ρ₂ x) =
        levelPoint (5 / 8) (ρ₂ x) := fun x => squeezeBox_eq_levelPoint he₂ (hn₂.depth_le x).2
    rw [← im he₁ hn₁.mem_of_depth hZ₁, ← im he₂ hn₂.mem_of_depth hZ₂, ← funext e₁, ← funext e₂]
    norm_num at hfill ⊢
    exact hfill
  · have hp' : p ∈ piercedCube (openBox η (1 / 2) (1 / 8) (3 / 8) ∪
        openBox η (1 / 2) (5 / 8) (7 / 8)) := by
      obtain ⟨hpc, hpd⟩ := mem_cubeBoundary_iff.1 (mem_cubeFrontier.1
        (mem_cubeBoundary_iff_mem_cubeFrontier.1 hp))
      exact hg.mem_of_depth p hpc (hpd.trans_le (by linarith))
    refine (below p hp').trans ?_
    exact (isSphereDiagram_vcompMovie hglyph hU hV hW hη.le (by linarith) hδ.le (by linarith)
      (by linarith) (by norm_num) (by linarith)).2 hp

end Presentation

end DefectTQFT

end
