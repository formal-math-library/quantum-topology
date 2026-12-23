import Canon.Lemmas.DefectTQFT.Gray.Cells.Switch
import Canon.Lemmas.DefectTQFT.Gray.Engine.KeepsSlab
import Canon.Lemmas.DefectTQFT.Gray.Engine.EndPush
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereNormal
import Canon.Lemmas.DefectTQFT.Gray.Drawing.HeightSwitch

/-!
# Cells in a collar

A product cell is pictured in the middle of the cube with the cylinder on its sphere around it,
both by the product; the turns of the ends become supported in the middle square.

## Main results

* `DefectTQFT.exists_shellTurn`, `DefectTQFT.DualPresentation.IsProductCell.exists_collar`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {P : DualPresentation A} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X X' X₀ : FoldedSequence f g} {η δ : ℝ}

/-- The shell coordinate is not seen through a wider margin. -/
theorem marginClamp_shellCoord (hδ : 2 * δ ≤ η) (hη : η ≤ 1 / 2) (x : ℝ) :
    marginClamp η (shellCoord δ x) = marginClamp η x := by
  have h := flatPoint_shellCoord (c := δ) (δ := η / 2) (by linarith) (by linarith) x
  simpa [marginClamp, mul_div_cancel₀] using h

/-- Two maps of diagrams supported in the middle square turn the switched product of their
sources, in the shell of the cube, into the product of their target. -/
theorem exists_shellTurn {φ φ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hφ : IsDiagramMap φ X X₀)
    (hφ' : IsDiagramMap φ' X' X₀) (hX : X.HasMargin FoldedLabel.glyph η)
    (hX' : X'.HasMargin FoldedLabel.glyph η) (hX₀ : X₀.HasMargin FoldedLabel.glyph η)
    (hη : η ≤ 1 / 2) (hδ₀ : 0 < δ) (hδ : 2 * δ ≤ η)
    (hφf : ∀ p : ℝ × ℝ, p.1 ∉ Ioo δ (1 - δ) ∨ p.2 ∉ Ioo δ (1 - δ) → φ p = p)
    (hφf' : ∀ p : ℝ × ℝ, p.1 ∉ Ioo δ (1 - δ) ∨ p.2 ∉ Ioo δ (1 - δ) → φ' p = p)
    (hreg : ∀ Z : FoldedSequence f g,
      IsRegularPicture (productMark FoldedLabel.glyph Z) univ) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsPiecewiseAffine T ∧ IsPiecewiseAffine T.symm ∧
      (∀ q, T q 2 = q 2) ∧ (∀ q, q 2 ≤ δ → T q = prismMap φ q) ∧
      (∀ q, 1 - δ ≤ q 2 → T q = prismMap φ' q) ∧
      (∀ q, q 0 ∉ Ioo δ (1 - δ) ∨ q 1 ∉ Ioo δ (1 - δ) → T q = q) ∧
      (∀ p ∈ cubeBoundary, T p = turnFace true φ' (turnFace false φ p)) ∧
      T '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} =
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} ∧
      IsRegularPicture (heightSwitch (1 / 2) (productMark FoldedLabel.glyph X)
          (productMark FoldedLabel.glyph X'))
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} ∧
      KeepsMarks T {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ}
        (heightSwitch (1 / 2) (productMark FoldedLabel.glyph X)
          (productMark FoldedLabel.glyph X')) (productMark FoldedLabel.glyph X₀) := by
  have hη₀ : 0 ≤ η := by linarith
  obtain ⟨T, hT, hT', hlev, hlo, hhi, hfix⟩ := exists_switch (a := δ) (b := 1 - δ) (c := δ)
    (isPiecewiseAffine_of_prismMap hφ.keeps.isPiecewiseAffine)
    (isPiecewiseAffine_of_prismMap (θ := φ.symm) hφ.keeps.isPiecewiseAffine_symm)
    (isPiecewiseAffine_of_prismMap hφ'.keeps.isPiecewiseAffine)
    (isPiecewiseAffine_of_prismMap (θ := φ'.symm) hφ'.keeps.isPiecewiseAffine_symm)
    hφf hφf' (by linarith) (by linarith)
  have hvol₀ : ∀ U : Set (Fin 3 → ℝ), IsVolume U (markLabel (productMark FoldedLabel.glyph X₀))
      (markVolume (productMark FoldedLabel.glyph X₀) fun _ => []) :=
    fun U => IsVolume.mono (hreg X₀).isTame.isVolume (subset_univ U)
  set B : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} with hB
  set μ := heightSwitch (1 / 2) (productMark FoldedLabel.glyph X)
    (productMark FoldedLabel.glyph X') with hμ
  have hBc : IsClosed B := by
    simp only [hB, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter
      (isClosed_le isPiecewiseAffine_cubeDepth.continuous continuous_const)
  have hout : ∀ q ∈ B, q 2 ∈ Ioo δ (1 - δ) →
      ¬(q 0 ∈ Ioo δ (1 - δ) ∧ q 1 ∈ Ioo δ (1 - δ)) := fun q hq hz ⟨hx, hy⟩ => by
    refine hq.2.not_gt (lt_min (lt_min ?_ ?_) ?_) <;> refine lt_min ?_ ?_
    all_goals linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
  have hmargin : ∀ q : Fin 3 → ℝ, ¬(q 0 ∈ Ioo δ (1 - δ) ∧ q 1 ∈ Ioo δ (1 - δ)) →
      q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 := fun q hq => by
    simp only [mem_Ioo, not_and_or, not_lt] at hq
    rcases hq with (h | h) | (h | h)
    exacts [.inl (by linarith), .inr (.inl (by linarith)), .inr (.inr (.inl (by linarith))),
      .inr (.inr (.inr (by linarith)))]
  have hregμ : IsRegularPicture μ B :=
    ((hreg X).mono (subset_univ _)).heightSwitch hBc ((hreg X').mono (subset_univ _))
      (fun q hq e => productMark_eq_of_margin hη₀ hη hX hX'
        (hmargin q (hout q hq (by rw [e]; constructor <;> linarith))))
      fun q hq e => productMark_ne_crease_of_margin hη₀ hη hX
        (hmargin q (hout q hq (by rw [e]; constructor <;> linarith)))
  have hTB : T '' B = B := by
    have key : ∀ q, T q ∈ B ↔ q ∈ B := fun q => by
      have hd : ∀ r : Fin 3 → ℝ, δ < cubeDepth r ↔
          (r 0 ∈ Ioo δ (1 - δ) ∧ r 1 ∈ Ioo δ (1 - δ)) ∧ r 2 ∈ Ioo δ (1 - δ) := fun r => by
        simp only [cubeDepth, endDist, lt_min_iff, mem_Ioo, lt_sub_comm]
      simp only [hB, mem_ofPred_eq, switch_cube_iff hfix hlev hδ₀.le, ← not_lt, hd,
        switch_square_iff hfix, hlev]
    ext q
    exact ⟨fun ⟨r, hr, e⟩ => e ▸ (key r).2 hr, fun hq => ⟨T.symm q,
      (key _).1 ((T.apply_symm_apply q).symm ▸ hq), T.apply_symm_apply q⟩⟩
  have kT : KeepsMarks T B μ (productMark FoldedLabel.glyph X₀) := by
    refine KeepsMarks.of_slab hT hT' hout hregμ.isTame.isVolume (hvol₀ _) ?_ ?_ ?_
    · exact ⟨prismMap φ, (hφ.keeps.mono (subset_univ _)).congr_left
        fun q hq => heightSwitch_of_le (hq.2.trans (by linarith)), fun q _ hq => hlo q hq⟩
    · refine ⟨Homeomorph.refl _, KeepsMarks.refl fun q hq => ?_,
        fun q _ hq => hfix q (not_and_or.1 (slabSide_eq_zero.1 hq).2)⟩
      have hm := hmargin q (slabSide_eq_zero.1 hq.2).2
      rcases le_or_gt (q 2) (1 / 2) with hz | hz
      · rw [hμ, heightSwitch_of_le hz, productMark_eq_of_margin hη₀ hη hX hX₀ hm]
      · rw [hμ, heightSwitch_of_lt hz, productMark_eq_of_margin hη₀ hη hX' hX₀ hm]
    · exact ⟨prismMap φ', (hφ'.keeps.mono (subset_univ _)).congr_left
        fun q hq => heightSwitch_of_lt (lt_of_lt_of_le (by linarith) hq.2),
        fun q _ hq => hhi q hq⟩
  refine ⟨T, hT, hT', hlev, hlo, hhi, hfix, fun p hp => ?_, hTB, hregμ, kT⟩
  have hside : ∀ {p : Fin 3 → ℝ}, p ∈ cubeBoundary → p 2 ≠ 0 → p 2 ≠ 1 →
      (p 0 = 0 ∨ p 0 = 1) ∨ p 1 = 0 ∨ p 1 = 1 := fun {p} hp h0 h1 => by
    obtain ⟨i, hi⟩ := hp.2
    fin_cases i
    exacts [.inl hi, .inr hi, absurd hi (not_or.2 ⟨h0, h1⟩)]
  rcases eq_or_ne (p 2) 0 with h0 | h0
  · rw [hlo _ (h0.trans_le hδ₀.le)]
    simp [turnFace, prismMap, h0]
  rcases eq_or_ne (p 2) 1 with h1 | h1
  · rw [hhi _ (by rw [h1]; linarith)]
    simp [turnFace, prismMap, h1]
  have hedge : ∀ x : ℝ, (x = 0 ∨ x = 1) → x ∉ Ioo δ (1 - δ) := by
    rintro x (rfl | rfl)
    exacts [fun h => hδ₀.not_ge h.1.le, fun h => by linarith [h.2]]
  rw [hfix _ ((hside hp h0 h1).imp (fun e => hedge _ e) fun e => hedge _ e)]
  simp [turnFace, h0, h1]

/-- The shell turn carries the inner end of the shell to the turned boundary of the cube, shrunk
into the middle. -/
theorem shellTurn_shellMap {T K : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    {θ θ' φ φ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hδ₀ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hK : ∀ q i, K q i = shellCoord δ (q i)) (hlo : ∀ q, q 2 ≤ δ → T q = prismMap φ q)
    (hhi : ∀ q, 1 - δ ≤ q 2 → T q = prismMap φ' q)
    (hfix : ∀ q, q 0 ∉ Ioo δ (1 - δ) ∨ q 1 ∉ Ioo δ (1 - δ) → T q = q)
    (hφ : ∀ x y, φ (shellCoord δ x, shellCoord δ y) =
      (shellCoord δ (θ (x, y)).1, shellCoord δ (θ (x, y)).2))
    (hφ' : ∀ x y, φ' (shellCoord δ x, shellCoord δ y) =
      (shellCoord δ (θ' (x, y)).1, shellCoord δ (θ' (x, y)).2))
    {p : Fin 3 → ℝ} (hp : p ∈ cubeBoundary) :
    T (shellMap δ (p, 0)) = K (turnFace true θ' (turnFace false θ p)) := by
  have k0 : shellCoord δ 0 = δ := shellCoord_zero hδ₀.le
  have k1 : shellCoord δ 1 = 1 - δ := shellCoord_one hδ₀.le hδ4
  have hedge : ∀ x : ℝ, (x = 0 ∨ x = 1) → shellCoord δ x ∉ Ioo δ (1 - δ) := by
    rintro x (rfl | rfl)
    · exact k0.symm ▸ fun h => h.1.false
    · exact k1.symm ▸ fun h => h.2.false
  have eK : shellMap δ (p, 0) = K p := funext fun i => by simp [shellMap, hK, shellPush]
  have e2 : K p 2 = shellCoord δ (p 2) := hK p 2
  have h3 : ∀ r : Fin 3 → ℝ,
      K r = ![shellCoord δ (r 0), shellCoord δ (r 1), shellCoord δ (r 2)] :=
    fun r => funext fun i => by rw [hK]; fin_cases i <;> rfl
  rw [eK]
  rcases eq_or_ne (p 2) 0 with h0 | h0
  · rw [hlo _ (by rw [e2, h0, k0]), h3, h3]
    simp [turnFace, prismMap, h0, hφ]
  rcases eq_or_ne (p 2) 1 with h1 | h1
  · rw [hhi _ (by rw [e2, h1, k1]), h3, h3]
    simp [turnFace, prismMap, h1, hφ']
  have hside : (p 0 = 0 ∨ p 0 = 1) ∨ p 1 = 0 ∨ p 1 = 1 := by
    obtain ⟨i, hi⟩ := hp.2
    fin_cases i
    exacts [.inl hi, .inr hi, absurd hi (not_or.2 ⟨h0, h1⟩)]
  rw [hfix _ (hside.imp (fun e => hK p 0 ▸ hedge _ e) fun e => hK p 1 ▸ hedge _ e)]
  simp [turnFace, h0, h1]

/-- A product cell in the middle of the cube and the cylinder on its sphere around it. -/
theorem DualPresentation.IsProductCell.exists_collar {s : DefectObj.empty D ⟶ P.sphere X X'}
    {θ θ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (h : P.IsProductCell s X₀ θ θ')
    (hX : X.HasMargin FoldedLabel.glyph η) (hX' : X'.HasMargin FoldedLabel.glyph η)
    (hX₀ : X₀.HasMargin FoldedLabel.glyph η) (hη : η ≤ 1 / 2) (hδ₀ : 0 < δ) (hδ : 2 * δ ≤ η)
    (hreg : ∀ Z : FoldedSequence f g,
      IsRegularPicture (productMark FoldedLabel.glyph Z) univ)
    (hν : IsTame cubeBoundary (sphereMark FoldedLabel.glyph X X') (fun q => [cubeOutward q]) 1)
    (hs : IsSteady cubeBoundary (sphereMark FoldedLabel.glyph X X')) :
    ∃ φ φ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsDiagramMap φ X X₀ ∧ IsDiagramMap φ' X' X₀ ∧
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo δ (1 - δ) ∨ p.2 ∉ Ioo δ (1 - δ) → φ p = p) ∧
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo δ (1 - δ) ∨ p.2 ∉ Ioo δ (1 - δ) → φ' p = p) ∧
      (∀ x y, φ (shellCoord δ x, shellCoord δ y) =
        (shellCoord δ (θ (x, y)).1, shellCoord δ (θ (x, y)).2)) ∧
      (∀ x y, φ' (shellCoord δ x, shellCoord δ y) =
        (shellCoord δ (θ' (x, y)).1, shellCoord δ (θ' (x, y)).2)) ∧
      ∃ (W : DefectBordism (DefectObj.empty D) (P.sphere X X')) (I B : Set (Fin 3 → ℝ))
        (κ : (P.sphere X X').complex.Space → Fin 3 → ℝ),
        W.toHom = s ∧ I ∪ B = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} ∧ I ∩ B ⊆ range κ ∧
        (∀ q ∈ I, δ ≤ cubeDepth q) ∧
        W.toPrebordism.IsPictured I (productMark FoldedLabel.glyph X₀) (fun _ => 0) κ ∧
        (Prebordism.cylinder (P.sphere X X')).IsPictured B (productMark FoldedLabel.glyph X₀) κ
          fun x => turnFace true φ' (turnFace false φ ((P.sphereChart X X').toHomeomorph x).1) := by
  have hη₀ : 0 ≤ η := by linarith
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have htame : ∀ Z : FoldedSequence f g,
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0 := fun Z => (hreg Z).isTame
  have hk : IsPiecewiseAffine (shellCoord δ) :=
    isPiecewiseAffine_shellCoord.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const δ))
  have hkm := strictMono_shellCoord δ
  have k0 : shellCoord δ 0 = δ := shellCoord_zero hδ₀.le
  have k1 : shellCoord δ 1 = 1 - δ := shellCoord_one hδ₀.le hδ4
  have hdraw : ∀ {Z : FoldedSequence f g}, Z.HasMargin FoldedLabel.glyph η → ∀ x y,
      Z.drawing FoldedLabel.glyph (shellCoord δ x) (shellCoord δ y) =
        Z.drawing FoldedLabel.glyph x y := fun {Z} hZ x y => by
    rw [hZ, marginClamp_shellCoord hδ hη, marginClamp_shellCoord hδ hη, ← hZ]
  obtain ⟨φ, hφ, hφf, hφk⟩ := h.bottom.exists_conj hk hkm (surjective_shellCoord δ)
    (by linarith) (by linarith) (hdraw hX) (hdraw hX₀) (htame _) (htame _)
  obtain ⟨φ', hφ', hφf', hφk'⟩ := h.top.exists_conj hk hkm (surjective_shellCoord δ)
    (by linarith) (by linarith) (hdraw hX') (hdraw hX₀) (htame _) (htame _)
  rw [k0, k1] at hφf hφf'
  refine ⟨φ, φ', hφ, hφ', hφf, hφf', hφk, hφk', ?_⟩
  obtain ⟨T, hT, hT', hlev, hlo, hhi, hfix, hturn, hTB, hregμ, kT⟩ :=
    exists_shellTurn hφ hφ' hX hX' hX₀ hη hδ₀ hδ hφf hφf' hreg
  obtain ⟨K, hK, hK', hKk⟩ := exists_axisMap (g := fun _ => shellCoord δ) (fun _ => hk)
    (fun _ => hkm) fun _ => surjective_shellCoord δ
  have hvol₀ : ∀ U : Set (Fin 3 → ℝ), IsVolume U (markLabel (productMark FoldedLabel.glyph X₀))
      (markVolume (productMark FoldedLabel.glyph X₀) fun _ => []) :=
    fun U => IsVolume.mono (htame X₀).isVolume (subset_univ U)
  -- the middle
  have kK : KeepsMarks K {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} (productMark FoldedLabel.glyph X₀)
      (productMark FoldedLabel.glyph X₀) := keepsMarks_axisMap hK hK' hKk (fun _ => hkm)
    fun q _ => by simp only [productMark, hKk]; exact hdraw hX₀ (q 0) (q 1)
  obtain ⟨W, hW, hWp⟩ := h.pictured
  -- the shell
  set B : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} with hB
  set μ := heightSwitch (1 / 2) (productMark FoldedLabel.glyph X)
    (productMark FoldedLabel.glyph X') with hμ
  have hcyl := Prebordism.isPictured_cylinder_shell (μ := μ) (P.sphereChart X X') hν hs hδ₀ hδ4
    (fun p hp t _ => by
      have hc := shellPush_mem hδ₀.le t
      refine sphereMark_eq_heightSwitch hη₀ hη hX hX' hp ?_ ?_ (fun e => ?_) fun e => ?_
      · exact marginClamp_shellCoord (by linarith [hc.2]) hη _
      · exact marginClamp_shellCoord (by linarith [hc.2]) hη _
      · show shellCoord _ (p 2) ≤ _
        rw [e, shellCoord_zero hc.1]; linarith [hc.2]
      · show _ < shellCoord _ (p 2)
        rw [e, shellCoord_one hc.1 (hc.2.trans hδ4)]; linarith [hc.2]) hregμ.isTame.isVolume
  -- the places
  set ψ := fun x => ((P.sphereChart X X').toHomeomorph x).1
  have inner : ∀ x, T (shellMap δ (ψ x, 0)) = K (turnFace true θ' (turnFace false θ (ψ x))) :=
    fun x => shellTurn_shellMap hδ₀ hδ4 hKk hlo hhi hfix hφk hφk'
      ((P.sphereChart X X').toHomeomorph x).2
  have outer : ∀ x, T (shellMap δ (ψ x, 1)) = turnFace true φ' (turnFace false φ (ψ x)) :=
    fun x => by
      have hp := ((P.sphereChart X X').toHomeomorph x).2
      rw [shellMap_one hp.1]
      exact hturn _ hp
  refine ⟨W, K '' {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}, B, fun x => T (shellMap δ (ψ x, 0)), hW,
    ?_, ?_, ?_, ?_, ?_⟩
  · ext q
    refine ⟨?_, fun hq => ?_⟩
    · rintro (⟨p, hp, rfl⟩ | hq)
      · intro i
        rw [hKk]
        exact ⟨hδ₀.le.trans (shellCoord_mem hδ₀.le hδ4 (hp i)).1,
          (shellCoord_mem hδ₀.le hδ4 (hp i)).2.trans (by linarith)⟩
      · exact hq.1
    · by_cases hd : cubeDepth q ≤ δ
      · exact .inr ⟨hq, hd⟩
      refine .inl ⟨K.symm q, fun i => ?_, K.apply_symm_apply q⟩
      have he := hKk (K.symm q) i
      rw [K.apply_symm_apply] at he
      have hi := (not_le.1 hd).le.trans (cubeDepth_le q i)
      simp only [endDist, le_min_iff] at hi
      rw [mem_Icc, ← hkm.le_iff_le, ← hkm.le_iff_le (a := K.symm q i), k0, k1, ← he]
      exact ⟨hi.1, by linarith [hi.2]⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hq⟩
    have hp' : ∀ i, K p i ∈ Icc δ (1 - δ) := fun i => hKk p i ▸ shellCoord_mem hδ₀.le hδ4 (hp i)
    set r := T.symm (K p) with hr
    have hTr : T r = K p := T.apply_symm_apply _
    have hri : ∀ i, r i ∈ Icc δ (1 - δ) := by
      by_cases hsq : r 0 ∈ Ioo δ (1 - δ) ∧ r 1 ∈ Ioo δ (1 - δ)
      · intro i
        fin_cases i
        exacts [Ioo_subset_Icc_self hsq.1, Ioo_subset_Icc_self hsq.2,
          hlev r ▸ hTr.symm ▸ hp' 2]
      · rwa [show r = K p from (hfix r (not_and_or.1 hsq)).symm.trans hTr]
    obtain ⟨u, hu, hu'⟩ : ∃ u, (∀ i, u i ∈ Icc (0 : ℝ) 1) ∧ K u = r := by
      refine ⟨K.symm r, fun i => ?_, K.apply_symm_apply r⟩
      have he := hKk (K.symm r) i
      rw [K.apply_symm_apply] at he
      rw [mem_Icc, ← hkm.le_iff_le, ← hkm.le_iff_le (a := K.symm r i), k0, k1, ← he]
      exact hri i
    obtain ⟨i, hi⟩ : ∃ i, r i = δ ∨ r i = 1 - δ := by
      obtain ⟨r', hr', e'⟩ : K p ∈ T '' B := hTB.symm ▸ hq
      rw [← hTr] at e'
      replace hr' : r ∈ B := T.injective e' ▸ hr'
      obtain ⟨i, c, hc⟩ := exists_cubeDepth_eq r
      have hd := hr'.2
      rw [hc] at hd
      refine ⟨i, ?_⟩
      cases c
      · exact .inl (le_antisymm (by simpa using hd) (hri i).1)
      · exact .inr (le_antisymm (hri i).2 (by simp at hd; linarith))
    have hub : u ∈ cubeBoundary := ⟨hu, i, by
      rw [← hu', hKk] at hi
      exact hi.imp (fun h => hkm.injective (h.trans k0.symm))
        fun h => hkm.injective (h.trans k1.symm)⟩
    obtain ⟨x, hx⟩ := (P.sphereChart X X').toHomeomorph.surjective ⟨u, hub⟩
    refine ⟨x, ?_⟩
    simp only [ψ, hx]
    rw [show shellMap δ (u, 0) = K u from funext fun i => by simp [shellMap, hKk, shellPush],
      hu', hTr]
  · rintro _ ⟨p, hp, rfl⟩
    refine le_cubeDepth fun i => ?_
    have := shellCoord_mem hδ₀.le hδ4 (hp i)
    rw [hKk]
    exact le_min this.1 (by linarith [this.2])
  · exact ((hWp.push kK rfl (hvol₀ _)).congr_places (ρ₁ := fun _ => 0)
      (fun x => isEmpty_empty.elim x) fun x => (inner x).symm)
  · exact (hcyl.push kT hTB (hvol₀ _)).congr_places (fun _ => rfl) outer

end DefectTQFT

end
