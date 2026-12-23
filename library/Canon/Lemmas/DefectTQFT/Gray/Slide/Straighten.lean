/-
The mate is the shell of a turned sphere.
-/
import Canon.Lemmas.DefectTQFT.Gray.Cells.Mate
import Canon.Lemmas.DefectTQFT.Gray.Frame.Atoms
import Canon.Lemmas.DefectTQFT.Gray.Frame.Reframe
import Canon.Lemmas.DefectTQFT.Gray.Slide.TurnLevels

/-!
# The mate is the shell of a turned sphere

A morphism in normal form in the picture of the mate around its hole, with its incoming sphere at
the hole, is the shell of the turned sphere: the straightened picture carries its cube to the
shell, for every small margin.

## Main results

* `DefectTQFT.mateMark_clamp_height`: the picture of the mate only sees a smaller box.
* `DefectTQFT.keepsBox_planePrism`: a prism over a map of the strip keeps the box face by face.
* `DefectTQFT.DualPresentation.isTurnedShell_of_mateMark`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

/-- A frame and a renormalised one meet a part inside the core at the same points. -/
theorem mem_iff_of_exact_on {F F' : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ}
    (hex : ∀ q, F q ∈ Icc lo hi → F' q = F q) (hin : ∀ q, F' q ∈ Icc lo hi → F q ∈ Icc lo hi)
    {R : Set (Fin 3 → ℝ)} (hR : ∀ r ∉ R, r ∈ Icc lo hi) (q : Fin 3 → ℝ) : F' q ∈ R ↔ F q ∈ R := by
  by_cases h : F q ∈ Icc lo hi
  · rw [hex q h]
  · exact ⟨fun _ => by_contra fun h' => h (hR _ h'),
      fun _ => by_contra fun h' => h (hin q (hR _ h'))⟩

/-- The points outside the image of the part without the open cube lie in the image of the cube. -/
theorem IsAxisBox.mem_Icc_of_notMem_image {H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hH : IsAxisBox H)
    {r : Fin 3 → ℝ} (hr : r ∉ H '' offCube) : r ∈ Icc (H 0) (H 1) := by
  obtain ⟨-, -, g, hg, hgq⟩ := id hH
  obtain ⟨t, rfl⟩ := H.surjective r
  have ht := notMem_offCube.1 fun h => hr ⟨t, h, rfl⟩
  exact ⟨fun i => by rw [hgq, hgq]; exact (hg i).monotone (ht i).1.le,
    fun i => by rw [hgq, hgq]; exact (hg i).monotone (ht i).2.le⟩

/-- A prism over a map of the plane that keeps a strip and its lines, and fixes what is beside an
interval, keeps the box over the interval and the strip face by face. -/
theorem keepsBox_planePrism {P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {a b c : ℝ} (hc : 0 < c)
    (hfix : ∀ p : ℝ × ℝ, p.1 ≤ a ∨ b ≤ p.1 → P p = p) (h₀ : ∀ v, P (v, 0) = (v, 0))
    (hstrip : ∀ p : ℝ × ℝ, (P p).2 ∈ Icc (0 : ℝ) c ↔ p.2 ∈ Icc (0 : ℝ) c)
    (htop : ∀ v, (P (v, c)).2 = c) (x y : ℝ) (r : Fin 3 → ℝ) :
    ((∀ i, planePrism P r i ∈ Icc (![x, a, 0] i) (![y, b, c] i)) ↔
        ∀ i, r i ∈ Icc (![x, a, 0] i) (![y, b, c] i)) ∧
      ∀ i, (planePrism P r i = ![x, a, 0] i ↔ r i = ![x, a, 0] i) ∧
        (planePrism P r i = ![y, b, c] i ↔ r i = ![y, b, c] i) := by
  -- what is moved stays over the interval
  have back : ∀ p : ℝ × ℝ, (P p).1 ≤ a ∨ b ≤ (P p).1 → P p = p := fun p h => by
    have := P.injective (hfix (P p) h)
    exact this
  have hside : ∀ p : ℝ × ℝ, ((P p).1 ≤ a ↔ p.1 ≤ a) ∧ (b ≤ (P p).1 ↔ b ≤ p.1) ∧
      ((P p).1 = a ↔ p.1 = a) ∧ ((P p).1 = b ↔ p.1 = b) := fun p => by
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
      ⟨fun h => ?_, fun h => ?_⟩⟩
    · rwa [← back p (.inl h)]
    · rwa [hfix p (.inl h)]
    · rwa [← back p (.inr h)]
    · rwa [hfix p (.inr h)]
    · rwa [← back p (.inl h.le)]
    · rwa [hfix p (.inl h.le)]
    · rwa [← back p (.inr h.ge)]
    · rwa [hfix p (.inr h.ge)]
  have hpre : P ⁻¹' (univ ×ˢ Icc 0 c) = univ ×ˢ Icc 0 c := by
    ext p; simpa using hstrip p
  have hint : P ⁻¹' (univ ×ˢ Ioo 0 c) = univ ×ˢ Ioo 0 c := by
    have h := P.preimage_interior (univ ×ˢ Icc (0 : ℝ) c)
    rwa [hpre, interior_prod_eq, interior_univ, interior_Icc] at h
  have hlow : ∀ p : ℝ × ℝ, (P p).2 = 0 ↔ p.2 = 0 := fun p => by
    refine ⟨fun h => ?_, fun h => by rw [show p = (p.1, 0) from Prod.ext rfl h, h₀]⟩
    rw [P.injective ((Prod.ext rfl h : P p = ((P p).1, (0 : ℝ))).trans (h₀ _).symm)]
  have hhigh : ∀ p : ℝ × ℝ, (P p).2 = c ↔ p.2 = c := fun p => by
    refine ⟨fun h => ?_, fun h => by rw [show p = (p.1, c) from Prod.ext rfl h, htop]⟩
    have hp := (hstrip p).1 (by rw [h]; exact right_mem_Icc.2 hc.le)
    by_contra hne
    have hp0 : p.2 ≠ 0 := fun e => hc.ne' (h.symm.trans ((hlow p).2 e))
    have hm : p ∈ P ⁻¹' (univ ×ˢ Ioo 0 c) := hint.symm.subset
      ⟨trivial, lt_of_le_of_ne hp.1 (Ne.symm hp0), lt_of_le_of_ne hp.2 hne⟩
    exact hm.2.2.ne h
  obtain ⟨s₁, s₂, s₃, s₄⟩ := hside (r 1, r 2)
  have la : (P (r 1, r 2)).1 < a ↔ r 1 < a := by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, s₁, ne_eq, s₃]
  have lb : b < (P (r 1, r 2)).1 ↔ b < r 1 := by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, s₂, ne_comm, ne_eq, s₄, ← ne_eq, ne_comm]
  have box : (P (r 1, r 2)).1 ∈ Icc a b ↔ r 1 ∈ Icc a b := by
    simp only [mem_Icc, ← not_lt, la, lb]
  refine ⟨?_, fun i => ?_⟩
  · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    exact and_congr Iff.rfl (and_congr box (hstrip (r 1, r 2)))
  · fin_cases i
    exacts [⟨Iff.rfl, Iff.rfl⟩, ⟨s₃, s₄⟩, ⟨hlow (r 1, r 2), hhigh (r 1, r 2)⟩]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X Y : FoldedSequence f g} {η : ℝ}

/-- The picture of the mate does not change in thin layers at the bottom and at the top. -/
theorem mateMark_clamp_height (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 8)
    (hX : StepSequence.HasMargin FoldedLabel.glyph (2 * η) X)
    (hY : StepSequence.HasMargin FoldedLabel.glyph (2 * η) Y) (r : Fin 3 → ℝ) :
    mateMark X Y (boxClamp ![0, 0, η] ![1, 3, 5 - η] r) = mateMark X Y r := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, r = ![x, y, z] :=
    ⟨r 0, r 1, r 2, by funext i; fin_cases i <;> rfl⟩
  have key : ∀ x y z : ℝ, mateMark X Y ![x, y, max η (min (5 - η) z)] =
      mateMark X Y ![x, y, z] := fun x y z => by
    have hz : max η (min (5 - η) z) ≤ 5 / 2 ↔ z ≤ 5 / 2 := by grind
    have hh : marginClamp (2 * η)
        (zigzagHeight 3 (3 - y) (max 0 (min 5 (max η (min (5 - η) z))))) =
        marginClamp (2 * η) (zigzagHeight 3 (3 - y) (max 0 (min 5 z))) := by
      rw [show max 0 (min 5 (max η (min (5 - η) z))) = max η (min (5 - η) z) by grind]
      have flat : ∀ m m' t : ℝ, m ≤ 2 * η → m' ≤ 2 * η →
          marginClamp (2 * η) (max m t) = marginClamp (2 * η) (max m' t) := fun m m' t h h' => by
        simp only [marginClamp]; grind
      have high : ∀ t, 1 - 2 * η ≤ t → marginClamp (2 * η) t = 1 - 2 * η := fun t ht => by
        rw [marginClamp, min_eq_left ht, max_eq_right (by linarith)]
      rcases le_or_gt z η with h | h
      · rw [min_eq_right (by linarith : z ≤ 5 - η), max_eq_left h,
          zigzagHeight_bottom _ ⟨hη₀, by linarith⟩,
          zigzagHeight_bottom _ ⟨le_max_left _ _, max_le zero_le_one ((min_le_right _ _).trans
            (by linarith))⟩]
        have hz₀ : max 0 (min 5 z) ≤ η := max_le hη₀ ((min_le_right _ _).trans h)
        exact flat _ _ _ ((min_le_right _ _).trans (by linarith [abs_nonneg (3 - y - 1)]))
          ((min_le_right _ _).trans (by linarith [abs_nonneg (3 - y - 1)]))
      rcases le_or_gt (5 - η) z with h' | h'
      · obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Icc (1 - η) 1, max 0 (min 5 z) = 4 + u := by
          have hlow : 5 - η ≤ max 0 (min 5 z) := le_max_of_le_right (le_min (by linarith) h')
          have hupp : max 0 (min 5 z) ≤ 5 := max_le (by norm_num) (min_le_left 5 z)
          exact ⟨max 0 (min 5 z) - 4, ⟨by linarith, by linarith⟩, by ring⟩
        rw [min_eq_left h', max_eq_right (by linarith : η ≤ 5 - η), hu',
          show 5 - η = 4 + (1 - η) by ring,
          zigzagHeight_top _ ⟨by linarith, by linarith⟩,
          zigzagHeight_top _ ⟨by linarith [hu.1], hu.2⟩]
        rcases le_or_gt (3 - y) 1 with hy | hy
        · rw [abs_of_nonpos (sub_nonpos.2 hy), min_eq_left (by linarith),
            max_eq_left (by linarith), min_eq_left (by linarith [hu.1]),
            max_eq_left (by linarith [hu.2])]
        · rw [abs_of_pos (sub_pos.2 hy)]
          have top : ∀ v, 1 - η ≤ v → 1 - 2 * η ≤
              max (min (3 - y) (1 + v - (3 - y - 1))) (3 - y - 2 + v) := fun v hv => by
            rcases le_or_gt (3 - y) 2 with k | k
            · exact le_max_of_le_left (le_min (by linarith) (by linarith))
            · exact le_max_of_le_right (by linarith)
          rw [high _ (top _ le_rfl), high _ (top _ hu.1)]
      · rw [min_eq_right h'.le, max_eq_right h.le, min_eq_right (by linarith : z ≤ 5),
          max_eq_right (by linarith : 0 ≤ z)]
    simp only [mateMark_apply, hz]
    have e : ∀ {Z : FoldedSequence f g}, StepSequence.HasMargin FoldedLabel.glyph (2 * η) Z →
        Z.drawing FoldedLabel.glyph x
            (zigzagHeight 3 (3 - y) (max 0 (min 5 (max η (min (5 - η) z))))) =
          Z.drawing FoldedLabel.glyph x (zigzagHeight 3 (3 - y) (max 0 (min 5 z))) :=
      fun {Z} hZ => by rw [hZ, hh, ← hZ]
    split_ifs <;>
      first | exact e hX | exact e hY | exact congrArg _ (e hX) | exact congrArg _ (e hY)
  have e : boxClamp ![0, 0, η] ![1, 3, 5 - η] ![x, y, z] =
      ![max 0 (min 1 x), max 0 (min 3 y), max η (min (5 - η) z)] := by
    funext i; fin_cases i <;> simp [boxClamp]
  rw [e, key, ← mateMark_clamp (r := ![x, y, z]),
    ← mateMark_clamp (r := ![max 0 (min 1 x), max 0 (min 3 y), z])]
  congr 1
  funext i; fin_cases i <;> simp [boxClamp]

namespace DualPresentation

variable {P : DualPresentation A}

/-- A morphism in normal form in the picture of the mate around its hole is the shell of the
turned sphere. -/
theorem isTurnedShell_of_mateMark
    {k : P.sphere X Y ⟶ P.sphere (FoldedSequence.dagger Y) (FoldedSequence.dagger X)}
    (hη₀ : 0 < η) (hη : η ≤ 1 / 8)
    (hX : StepSequence.HasMargin FoldedLabel.glyph (2 * η) X)
    (hY : StepSequence.HasMargin FoldedLabel.glyph (2 * η) Y)
    {S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hS : ∀ q, S q = ![q 0, slotCoord η (q 1), 2 + q 2])
    (h : IsFramedNormal k
      (fun x => ((P.sphereChart (FoldedSequence.dagger Y)
        (FoldedSequence.dagger X)).toHomeomorph x).1)
      (sphereMark FoldedLabel.glyph (FoldedSequence.dagger Y) (FoldedSequence.dagger X))
      0 ![1, 3, 5] (mateMark X Y) (S '' offCube)
      fun x => S ((P.sphereChart X Y).toHomeomorph x).1) :
    P.IsTurnedShell k := by
  intro η' hη'
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  have hη2 : η ^ 2 ≤ η / 8 := by nlinarith
  have hX' := FoldedSequence.hasMargin_dagger hX (by linarith)
  have hY' := FoldedSequence.hasMargin_dagger hY (by linarith)
  -- the margin and the picture of the turned sphere
  set δ := min η' (η / 4) with hδ
  have hδ₀ : 0 < δ := lt_min hη' (by linarith)
  have hδη : δ ≤ η / 4 := min_le_right _ _
  set μ := heightSwitch (1 / 2) (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
    (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) with hμ
  have hflat : ∀ e, 2 * e ≤ 2 * η → IsFlat e μ := fun e he =>
    (hY'.isFlat he).heightSwitch (hX'.isFlat he) (by linarith) (by linarith)
  have hb : EqOn μ (sphereMark FoldedLabel.glyph (FoldedSequence.dagger Y)
      (FoldedSequence.dagger X)) cubeBoundary := fun q hq =>
    sphereMark_eq_heightSwitch (by linarith) (by linarith) hY' hX' hq rfl rfl
      (fun h => by rw [h]; norm_num) fun h => by rw [h]; norm_num
  set Bd : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ} with hBd
  have hclosed : IsClosed Bd := by
    refine IsClosed.inter ?_ (isClosed_le isPiecewiseAffine_cubeDepth.continuous continuous_const)
    show IsClosed {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  have hmargin : ∀ q ∈ Bd, q 2 = 1 / 2 →
      q 0 ≤ 2 * η ∨ 1 - 2 * η ≤ q 0 ∨ q 1 ≤ 2 * η ∨ 1 - 2 * η ≤ q 1 := fun q hq e => by
    by_contra hn
    simp only [not_or, not_le] at hn
    have : 2 * δ < cubeDepth q := lt_min (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by linarith))
    linarith [hq.2]
  have hbent : IsBentPicture μ Bd :=
    ((((FoldedSequence.dagger Y).isRegularPicture FoldedLabel.glyph hglyph).mono
        (subset_univ _)).heightSwitch hclosed
      (((FoldedSequence.dagger X).isRegularPicture FoldedLabel.glyph hglyph).mono (subset_univ _))
      (fun q hq e => productMark_eq_of_margin (by linarith) (by linarith) hY' hX' (hmargin q hq e))
      fun q hq e => productMark_ne_crease_of_margin (by linarith) (by linarith) hY'
        (hmargin q hq e)).isBent
  refine ⟨δ, μ, min_le_left _ _, hflat _ (by linarith), hb, ?_⟩
  -- the straightened picture and the hole
  obtain ⟨Q, B, s, hQ, hQ', hQfix, hQ₀, hQstrip, hQtop, hB, hBbox, hBS, hclamp, hΓB, hkeepW⟩ :=
    exists_straightened_mate hη₀ hη hX hY hS
  set Γ := heightSwitch s (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
    (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) with hΓ
  have hBoff := fun r (hr : r ∉ B '' offCube) => hB.mem_Icc_of_notMem_image hr
  obtain ⟨-, m₁, -⟩ := gapSqueeze_homeo hη₀ 1
  obtain ⟨-, m₂, -⟩ := gapSqueeze_homeo hη₀ 2
  have hsm : StrictMono (slotCoord η) := fun u t h => m₂ (m₁ (by linarith))
  have hScore : ∀ t : Fin 3 → ℝ, (∀ i, t i ∈ Icc (0 : ℝ) 1) →
      S t ∈ Icc ![0, 0, η] ![1, 3, 5 - η] := fun t ht => by
    have h₀ := hsm.monotone (ht 1).1
    have h₁ := hsm.monotone (ht 1).2
    have up : ∀ c u, gapSqueeze η c u ≤ u := fun c u => max_le (by linarith) (min_le_left _ _)
    have down : ∀ c u, u - 1 ≤ gapSqueeze η c u := fun _ _ => le_max_left _ _
    have e₀ : 0 ≤ slotCoord η 0 :=
      le_trans (by linarith [down 1 (2 + 0)]) (down 2 (gapSqueeze η 1 (2 + 0)))
    have e₁ : slotCoord η 1 ≤ 3 := (up 2 _).trans ((up 1 _).trans (by norm_num))
    constructor <;> intro i <;> fin_cases i <;> simp [hS] <;>
      linarith [(ht 0).1, (ht 0).2, (ht 2).1, (ht 2).2]
  have hSoff : ∀ r ∉ S '' offCube, r ∈ Icc ![0, 0, η] ![1, 3, 5 - η] := fun r hr => by
    obtain ⟨t, rfl⟩ := S.surjective r
    exact hScore t fun i => Ioo_subset_Icc_self (notMem_offCube.1 (fun ht => hr ⟨t, ht, rfl⟩) i)
  -- the frame of the mate
  obtain ⟨F, hF, ⟨δ₀, hN⟩, eF⟩ := h
  have hFc : IsCellFrame F ![0, 0, η] ![1, 3, 5 - η] :=
    { toIsTriangular := hF.toIsTriangular
      apply_zero := hF.apply_zero
      apply_one := hF.apply_one
      zero_lt := fun i => (hF.zero_lt i).trans_le (by fin_cases i <;> simp <;> linarith)
      lt_one := fun i => lt_of_le_of_lt (by fin_cases i <;> simp <;> linarith) (hF.lt_one i)
      lo_lt := fun i => by fin_cases i <;> simp <;> linarith }
  obtain ⟨F', hF', e0, e1, eclamp, eex, ein⟩ := hFc.exists_renormalise
    (L := ![-1, -3, 0]) (U := ![2, 6, 5]) (fun i => by fin_cases i <;> simp <;> linarith)
    fun i => by fin_cases i <;> simp <;> linarith
  have hFmark : ∀ q, mateMark X Y (F' q) = mateMark X Y (F q) := fun q => by
    rw [← mateMark_clamp_height hη₀.le hη hX hY, eclamp,
      mateMark_clamp_height hη₀.le hη hX hY]
  -- the frame of the straightened picture
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := 2 * δ) (by linarith)
  have hσframe := (isCellFrame_stretch_cube (by linarith) (by linarith) hσA hσ).trans_axisBox hB
    rfl rfl
  obtain ⟨G, hG, g0, g1, gclamp, gex, gin⟩ := hσframe.exists_renormalise
    (L := ![-1, -3, 0]) (U := ![2, 6, 5]) (fun i => (hBbox i).1) fun i => (hBbox i).2
  have hGmark : ∀ q, Γ (G q) = μ q := fun q => by
    rw [← hclamp (G q), gclamp, hclamp, Homeomorph.trans_apply, hΓB]
    have hz : σ q 2 ≤ 1 / 2 ↔ q 2 ≤ 1 / 2 := by
      rw [hσ]; simp only [stretchCoord]; grind
    have hc : ∀ x, marginClamp (2 * η) (stretchCoord (2 * δ) x) = marginClamp (2 * η) x :=
      fun x => by
        simp only [marginClamp, stretchCoord]
        clear * - hδ₀ hδη hη hη₀
        grind
    simp only [hμ, heightSwitch, hz,
      productMark_congr hY' (p := σ q) (q := q) (by rw [hσ, hc]) (by rw [hσ, hc]),
      productMark_congr hX' (p := σ q) (q := q) (by rw [hσ, hc]) (by rw [hσ, hc])]
  have hGoff : ∀ q, G q ∈ B '' offCube ↔ cubeDepth q ≤ 2 * δ := fun q => by
    rw [mem_iff_of_exact_on gex gin hBoff, Homeomorph.trans_apply,
      B.injective.mem_set_image]
    exact stretch_mem_outside_iff (by linarith) (by linarith) hσ q
  -- the prism keeps the box and turns the small box onto the hole
  set R := planePrism Q with hR
  have hRbox := keepsBox_planePrism (by norm_num) hQfix hQ₀ hQstrip hQtop (-1) 2
  have hRoff : ∀ r, R r ∈ S '' offCube ↔ r ∈ B '' offCube := fun r => by
    obtain ⟨t, rfl⟩ := B.surjective r
    rw [B.injective.mem_set_image]
    refine not_iff_not.1 ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨u, hu⟩ := S.surjective (R (B t))
      rw [← hu, S.injective.mem_set_image] at hr
      have hu' := notMem_offCube.1 hr
      have hcube : ∀ i, turnOver u i ∈ Icc (0 : ℝ) 1 :=
        (turnOver_cube_iff u).2 fun i => Ioo_subset_Icc_self (hu' i)
      have : B t = B (turnOver u) := R.injective <| by
        rw [hBS _ hcube, show turnOver (turnOver u) = u from turnOver.symm_apply_apply u, hu]
      rw [B.injective this, notMem_offCube]
      intro i
      fin_cases i <;> simp [turnOver_apply] <;> constructor <;>
        linarith [(hu' 0).1, (hu' 0).2, (hu' 1).1, (hu' 1).2, (hu' 2).1, (hu' 2).2]
    · have ht := notMem_offCube.1 hr
      rw [hBS t fun i => Ioo_subset_Icc_self (ht i), S.injective.mem_set_image, notMem_offCube]
      intro i
      fin_cases i <;> simp [turnOver_apply] <;> constructor <;>
        linarith [(ht 0).1, (ht 0).2, (ht 1).1, (ht 1).2, (ht 2).1, (ht 2).2]
  -- the map of the cubes
  set K := (G.trans R).trans F'.symm with hK
  have hKF : ∀ q, F' (K q) = R (G q) := fun q => F'.apply_symm_apply _
  have cube_iff : ∀ {F₁ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ},
      IsCellFrame F₁ lo hi → F₁ 0 = ![-1, -3, 0] → F₁ 1 = ![2, 6, 5] → ∀ q,
      ((∀ i, F₁ q i ∈ Icc (![-1, -3, 0] i) (![2, 6, 5] i)) ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1) ∧
        ∀ i, (F₁ q i = ![-1, -3, 0] i ↔ q i = 0) ∧ (F₁ q i = ![2, 6, 5] i ↔ q i = 1) := by
    intro F₁ lo hi hF₁ h0 h1 q
    refine ⟨forall_congr' fun i => ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [← h0, ← h1, mem_Icc, mem_Icc, hF₁.zero_apply_le_iff, hF₁.apply_le_one_iff]
    · rw [← h0, le_antisymm_iff, le_antisymm_iff, hF₁.apply_le_zero_iff, hF₁.zero_apply_le_iff]
    · rw [← h1, le_antisymm_iff, le_antisymm_iff, hF₁.apply_le_one_iff, hF₁.one_apply_le_iff]
  have key : ∀ q, ((∀ i, K q i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1) ∧
      ∀ i, (K q i = 0 ↔ q i = 0) ∧ (K q i = 1 ↔ q i = 1) := fun q => by
    obtain ⟨bF, fF⟩ := cube_iff hF' e0 e1 (K q)
    obtain ⟨bG, fG⟩ := cube_iff hG g0 g1 q
    obtain ⟨bP, fP⟩ := hRbox (G q)
    rw [hKF] at bF fF
    exact ⟨bF.symm.trans (bP.trans bG), fun i =>
      ⟨(fF i).1.symm.trans ((fP i).1.trans (fG i).1),
        (fF i).2.symm.trans ((fP i).2.trans (fG i).2)⟩⟩
  have hKimg : K '' Bd = {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ S '' offCube} := by
    ext p
    obtain ⟨q, rfl⟩ := K.surjective p
    rw [K.injective.mem_set_image]
    simp only [hBd, mem_ofPred_eq, (key q).1,
      ← mem_iff_of_exact_on eex ein hSoff (K q), hKF, hRoff, hGoff]
  set W := G '' Bd with hW
  have hWhole : ∀ r ∈ W, r 2 ∈ Icc (0 : ℝ) 5 ∧ ∃ i, r i ∉ Ioo (B 0 i) (B 1 i) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨by simpa using ((cube_iff hG g0 g1 q).1.2 hq.1 2), ?_⟩
    obtain ⟨t, ⟨i, hi⟩, ht⟩ := (hGoff q).2 hq.2
    obtain ⟨-, -, gB, hgB, hgq⟩ := id hB
    refine ⟨i, fun hio => ?_⟩
    rw [← ht, hgq, hgq, hgq] at hio
    rcases hi with hi | hi
    · exact hio.1.not_ge ((hgB i).monotone hi)
    · exact hio.2.not_ge ((hgB i).monotone hi)
  have hWbent : IsBentPicture Γ W := hbent.image_triangular hG.toIsTriangular fun q _ => hGmark q
  have himg : F' '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ S '' offCube} = R '' W := by
    rw [← hKimg, hW, ← image_comp, ← image_comp]
    exact image_congr fun q _ => hKF q
  have hRbent : IsBentPicture (mateMark X Y) (R '' W) :=
    himg ▸ hN.isRegular.image_triangular hF'.toIsTriangular fun q _ => hFmark q
  have hvW := hWbent.isTame.isVolume
  have hvR := hRbent.isTame.isVolume
  have kG : KeepsMarks G Bd μ Γ := hG.toIsTriangular.keepsMarks fun q _ => hGmark q
  have kR : KeepsMarks R W Γ (mateMark X Y) := hkeepW W hWhole hvW hvR
  have kF : KeepsMarks F'.symm (R '' W) (mateMark X Y) fun q => mateMark X Y (F q) :=
    hF'.toIsTriangular.symm.keepsMarks fun v _ => by rw [← hFmark, F'.apply_symm_apply]
  have hK₁ : (G.trans R) '' Bd = R '' W := by rw [hW, ← image_comp]; rfl
  have kK : KeepsMarks K Bd μ fun q => mateMark X Y (F q) :=
    (kG.trans kR (mapsTo_image _ _) hbent.isTame.isVolume (hK₁.symm ▸ hvR)).trans kF
      (hK₁ ▸ mapsTo_image _ _) hbent.isTame.isVolume (hKimg.symm ▸ hN.isRegular.isTame.isVolume)
  have kT := kK.symm hbent.isTame hKimg
  -- the symmetry of the sphere
  have key' : ∀ p, ((∀ i, K.symm p i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, p i ∈ Icc (0 : ℝ) 1) ∧
      ∀ i, (K.symm p i = 0 ↔ p i = 0) ∧ (K.symm p i = 1 ↔ p i = 1) := fun p => by
    obtain ⟨h₁, h₂⟩ := key (K.symm p)
    rw [K.apply_symm_apply] at h₁ h₂
    exact ⟨h₁.symm, fun i => ⟨(h₂ i).1.symm, (h₂ i).2.symm⟩⟩
  have hcubeMap : ∀ {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)},
      (∀ q, ((∀ i, T q i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1) ∧
        ∀ i, (T q i = 0 ↔ q i = 0) ∧ (T q i = 1 ↔ q i = 1)) → IsCubeMap T := fun hT =>
    { mapsTo := fun q hq => by
        have := (hT q).1.2 fun i => ⟨hq.1 i, hq.2 i⟩
        exact ⟨fun i => (this i).1, fun i => (this i).2⟩
      face_zero := fun q _ i e => ((hT q).2 i).1.2 e
      face_one := fun q _ i e => ((hT q).2 i).2.2 e }
  have hline : ∀ q q' : Fin 3 → ℝ, (∀ j, j ≠ 0 → q' j = q j) →
      ∀ j, j ≠ 0 → K.symm q' j = K.symm q j := fun q q' e => by
    refine hG.toIsTriangular.symm.apply_eq_of_line fun j hj => ?_
    have l₁ := hF'.toIsTriangular.apply_eq_of_line e
    show R.symm (F' q') j = R.symm (F' q) j
    have e₁ := l₁ 1 (by decide)
    have e₂ := l₁ 2 (by decide)
    fin_cases j
    exacts [absurd rfl hj, by simp [hR, planePrism, e₁, e₂], by simp [hR, planePrism, e₁, e₂]]
  have hsym := IsSphereSymmetry.of_cubeMap kT.isPiecewiseAffine kT.isPiecewiseAffine_symm
    (hcubeMap key') (by simpa using hcubeMap key) fun k q _ q' _ e => hline q q' e
  -- the places
  have hplace : ∀ x, K.symm (F.symm (S ((P.sphereChart X Y).toHomeomorph x).1)) =
      shellMap (2 * δ) (turnOver ((P.sphereChart X Y).toHomeomorph x).1, 0) := fun x => by
    set p := ((P.sphereChart X Y).toHomeomorph x).1
    have hp : p ∈ cubeBoundary := ((P.sphereChart X Y).toHomeomorph x).2
    have ht := turnOver_mem_cubeBoundary hp
    rw [Homeomorph.symm_apply_eq]
    refine (F'.injective ?_).symm
    rw [hKF]
    have hσq : σ (shellMap (2 * δ) (turnOver p, 0)) = turnOver p := funext fun i => by
      rw [hσ, show shellMap (2 * δ) (turnOver p, 0) i =
        shellCoord (shellPush (2 * δ) 0) (turnOver p i) from rfl,
        shellPush_of_mem ⟨le_rfl, zero_le_one⟩, sub_zero, mul_one,
        stretchCoord_shellCoord (by linarith)]
    have hBt : B (turnOver p) ∈ Icc (B 0) (B 1) := by
      obtain ⟨-, -, gB, hgB, hgq⟩ := id hB
      exact ⟨fun i => by rw [hgq, hgq]; exact (hgB i).monotone (ht.1 i).1,
        fun i => by rw [hgq, hgq]; exact (hgB i).monotone (ht.1 i).2⟩
    rw [gex _ (by rw [Homeomorph.trans_apply, hσq]; exact hBt), Homeomorph.trans_apply, hσq,
      hBS _ ht.1, show turnOver (turnOver p) = p from turnOver.symm_apply_apply p,
      eex _ (by rw [F.apply_symm_apply]; exact hScore p hp.1), F.apply_symm_apply]
  obtain ⟨W₀, rfl, hW₀⟩ := hN.pictured
  have hn := DefectBordism.isNormal_of_push (W := W₀) (ν := μ) (δ := δ) hW₀ kT
    (by rw [← hKimg, ← image_comp]; simp) hsym (fun _ => rfl) hδ₀ (by linarith)
    (Y := Bd) (fun q hq => hq.1) (fun q hq hd => ⟨hq, hd⟩) hbent
    (isSphereDiagram_of_eqOn FoldedLabel.glyph hglyph (hflat _ (by linarith)) hb) (fun p hp => ?_)
    hN.mem_frontier fun x => ?_
  · rwa [show (fun x => K.symm (F.symm (S ((P.sphereChart X Y).toHomeomorph x).1))) = _ from
      funext hplace] at hn
  · have hb' := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    rw [hb hb', ← eF hb']
    exact kT.stratum_eq p (hN.frontier_subset hp)
  · have ht := turnOver_mem_cubeBoundary ((P.sphereChart X Y).toHomeomorph x).2
    obtain ⟨hc, hd⟩ := mem_cubeBoundary_iff.1
      ⟨⟨fun i => (ht.1 i).1, fun i => (ht.1 i).2⟩, ht.2⟩
    rw [hplace]
    refine ⟨fun i => ?_, ?_⟩
    · show shellCoord (shellPush (2 * δ) 0) _ ∈ _
      rw [shellPush_of_mem ⟨le_rfl, zero_le_one⟩, sub_zero, mul_one]
      have := shellCoord_mem (by linarith : 0 ≤ 2 * δ) (by linarith) (hc i)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [cubeDepth_shellMap (by linarith) (by linarith) hc hd,
        shellPush_of_mem ⟨le_rfl, zero_le_one⟩, sub_zero, mul_one]

end DualPresentation

end DefectTQFT

end
