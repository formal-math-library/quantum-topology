import Canon.Lemmas.DefectTQFT.Gray.Cells.Mate
import Canon.Lemmas.DefectTQFT.Gray.Engine.ShellCube

/-!
# Shells turned over twice

Two shells glued with a collar between them are pictured in a deeper shell. So the shell of a
turned sphere followed by that of the sphere turned back is pictured as two cylinders are, and is
the identity.

## Main results

* `DefectTQFT.isPicturedHom_comp_shells`, `DefectTQFT.DualPresentation.comp_turnedShell_eq`.
* `DefectTQFT.DualPresentation.mate_mate_of`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

/-- The half turn keeps the depth. -/
theorem cubeDepth_turnOver (q : Fin 3 → ℝ) : cubeDepth (turnOver q) = cubeDepth q := by
  simp [cubeDepth, endDist, turnOver_apply, min_comm (q 1), min_comm (q 2)]

variable {D : DefectData.{u} 3} {M N O : DefectObj D} {μ : (Fin 3 → ℝ) → Mark D.Label}

/-- Two shells glued with a collar between them, pictured in a deeper shell. -/
theorem isPicturedHom_comp_shells {d₁ c d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hc : 0 < c) (hc4 : c ≤ 1 / 4)
    (hd₂ : 0 < d₂) (hd₂4 : d₂ ≤ 1 / 4)
    (hμ : ∀ d, 0 ≤ d → d ≤ max c d₂ → ∀ v : Fin 3 → ℝ,
      (∀ i, v i ∈ Icc (0 : ℝ) 1) → cubeDepth v ≤ d₁ + c → μ (fun i => shellCoord d (v i)) = μ v)
    (hvol : IsVolume {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₁ + c + d₂} (markLabel μ)
      (markVolume μ fun _ => []))
    {K L : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hK : IsPiecewiseAffine K) (hK' : IsPiecewiseAffine K.symm)
    (hKk : ∀ q i, K q i = shellCoord d₂ (q i)) (hL : IsPiecewiseAffine L)
    (hL' : IsPiecewiseAffine L.symm) (hLk : ∀ q i, L q i = shellCoord c (q i))
    {f : M ⟶ N} {g : N ⟶ O} {ρ : M.complex.Space → Fin 3 → ℝ} {e : N.complex.Space → Fin 3 → ℝ}
    {σ : O.complex.Space → Fin 3 → ℝ} (he : range e = cubeBoundary)
    (hf : IsPicturedHom f {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₁} μ ρ e)
    (hmid : (Prebordism.cylinder N).IsPictured {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ c} μ
      (fun x => L (e x)) e)
    (hg : IsPicturedHom g {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₂} μ
      (fun x => K (e x)) σ) :
    IsPicturedHom (f ≫ g)
      (K '' (L '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₁}) ∪
        K '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ c} ∪
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₂}) μ (fun x => K (L (ρ x))) σ := by
  obtain ⟨W, rfl, hW⟩ := hf
  obtain ⟨V, rfl, hV⟩ := hg
  -- a push stays in the cube and deepens by at most its size
  have push : ∀ {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {d : ℝ}, 0 < d → d ≤ 1 / 4 →
      (∀ q i, T q i = shellCoord d (q i)) → ∀ v : Fin 3 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) →
        (∀ i, T v i ∈ Icc (0 : ℝ) 1) ∧ d ≤ cubeDepth (T v) ∧ cubeDepth (T v) ≤ d + cubeDepth v ∧
        (cubeDepth (T v) ≤ d → v ∈ cubeBoundary) :=
    fun hd hd4 hT => (shellCoord_cube hd hd4 hT).1
  have hd₁c : d₁ ≤ d₁ + c := by linarith
  have keep : ∀ {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {d : ℝ}, 0 ≤ d → d ≤ max c d₂ →
      IsPiecewiseAffine T → IsPiecewiseAffine T.symm → (∀ q i, T q i = shellCoord d (q i)) →
      ∀ {S : Set (Fin 3 → ℝ)}, (∀ v ∈ S, (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth v ≤ d₁ + c) →
      KeepsMarks T S μ μ := fun {T d} hd hd' hT hT' hTk {S} hS =>
    keepsMarks_axisMap hT hT' hTk (fun _ => strictMono_shellCoord d) fun v hv => by
      rw [show T v = fun i => shellCoord d (v i) from funext (hTk v)]
      exact hμ d hd hd' v (hS v hv).1 (hS v hv).2
  have vol : ∀ {S : Set (Fin 3 → ℝ)},
      (∀ v ∈ S, (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth v ≤ d₁ + c + d₂) →
      IsVolume S (markLabel μ) (markVolume μ fun _ => []) := fun hS => hvol.mono hS
  have hLB : ∀ v ∈ L '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₁},
      (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth v ≤ d₁ + c := by
    rintro _ ⟨v, hv, rfl⟩
    have h := push hc hc4 hLk v hv.1
    exact ⟨h.1, h.2.2.1.trans (by linarith [hv.2])⟩
  have hKS : ∀ {S : Set (Fin 3 → ℝ)},
      (∀ v ∈ S, (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth v ≤ d₁ + c) → ∀ v ∈ K '' S,
      (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth v ≤ d₁ + c + d₂ := by
    rintro S hS _ ⟨v, hv, rfl⟩
    have h := push hd₂ hd₂4 hKk v (hS v hv).1
    exact ⟨h.1, h.2.2.1.trans (by linarith [(hS v hv).2])⟩
  have hcS : ∀ v ∈ {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ c},
      (∀ i, v i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth v ≤ d₁ + c := fun v hv =>
    ⟨hv.1, hv.2.trans (by linarith)⟩
  have q₁ := (hW.push (keep hc.le (le_max_left _ _) hL hL' hLk fun v hv =>
    ⟨hv.1, hv.2.trans hd₁c⟩) rfl (vol fun v hv => ⟨(hLB v hv).1, by linarith [(hLB v hv).2]⟩)).push
    (keep hd₂.le (le_max_right _ _) hK hK' hKk hLB) rfl (vol (hKS hLB))
  have q₂ := hmid.push (keep hd₂.le (le_max_right _ _) hK hK' hKk hcS) rfl (vol (hKS hcS))
  have meet₁ : K '' (L '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₁}) ∩
      K '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ c} ⊆ range fun x => K (L (e x)) := by
    rw [← image_inter K.injective]
    rintro _ ⟨_, ⟨⟨v, hv, rfl⟩, hv'⟩, rfl⟩
    obtain ⟨x, rfl⟩ := he.symm ▸ (push hc hc4 hLk v hv.1).2.2.2 hv'.2
    exact ⟨x, rfl⟩
  have meet₂ : K '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ c} ∩
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₂} ⊆ range fun x => K (e x) := by
    rintro _ ⟨⟨v, hv, rfl⟩, hv'⟩
    obtain ⟨x, rfl⟩ := he.symm ▸ (push hd₂ hd₂4 hKk v hv.1).2.2.2 hv'.2
    exact ⟨x, rfl⟩
  have apart : Disjoint (K '' (L '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₁}))
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₂} := disjoint_left.2 fun q hq hq' => by
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hq
    have h := push hc hc4 hLk v hv.1
    have hb := (push hd₂ hd₂4 hKk _ h.1).2.2.2 hq'.2
    linarith [h.2.1, (mem_cubeBoundary_iff.1 ⟨⟨fun i => (hb.1 i).1, fun i => (hb.1 i).2⟩, hb.2⟩).2]
  exact ⟨W.comp V, rfl, Prebordism.IsDrawn.comp W.hasEnds V.hasEnds (vol (hKS hLB)) (vol (hKS hcS))
    (vol fun v hv => ⟨hv.1, hv.2.trans (by linarith)⟩) q₁ q₂ hV meet₁ meet₂ apart⟩

variable {A : AdjacencyReading D} {P : DualPresentation A} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- The shell of a turned sphere followed by that of the sphere turned back is the identity. -/
theorem DualPresentation.comp_turnedShell_eq {X Y Z W : FoldedSequence f g} (hZ : Z = X)
    (hW : W = Y)
    {m : P.sphere X Y ⟶ P.sphere (FoldedSequence.dagger Y) (FoldedSequence.dagger X)}
    {m' : P.sphere (FoldedSequence.dagger Y) (FoldedSequence.dagger X) ⟶ P.sphere Z W}
    (hm : P.IsTurnedShell m)
    (hm' : ∀ η : ℝ, 0 < η → ∃ δ μ, δ ≤ η ∧ IsFlat (2 * δ) μ ∧
      EqOn μ (sphereMark FoldedLabel.glyph Z W) cubeBoundary ∧
      IsNormal m' δ (fun x => ((P.sphereChart Z W).toHomeomorph x).1)
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ} μ
        fun x => shellMap (2 * δ) (turnOver
          ((P.sphereChart (FoldedSequence.dagger Y) (FoldedSequence.dagger X)).toHomeomorph x).1,
          0))
    (e : P.sphere X Y = P.sphere Z W) : m ≫ m' = eqToHom e := by
  subst Z W
  rw [eqToHom_refl]
  have hglyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := FoldedLabel.isLineOrTurn_glyph
  obtain ⟨η₁, hη₁, hη₁', hm₁⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [X, Y]
  obtain ⟨η₂, hη₂, hη₂', hm₂⟩ := exists_hasMargin (glyph := FoldedLabel.glyph)
    [FoldedSequence.dagger Y, FoldedSequence.dagger X]
  set η := min η₁ η₂ with hη
  have hη₀ : 0 < η := lt_min hη₁ hη₂
  have hη4 : η ≤ 1 / 4 := (min_le_left _ _).trans hη₁'
  have hX := hm₁ η (min_le_left _ _) X (by simp)
  have hY := hm₁ η (min_le_left _ _) Y (by simp)
  have hY' := hm₂ η (min_le_right _ _) (FoldedSequence.dagger Y) (by simp)
  have hX' := hm₂ η (min_le_right _ _) (FoldedSequence.dagger X) (by simp)
  obtain ⟨δ₁, μ₁, hδ₁, hf₁, hb₁, hn₁⟩ := hm (η / 32) (by linarith)
  obtain ⟨δ₂, μ₂, hδ₂, hf₂, hb₂, hn₂⟩ := hm' (η / 32) (by linarith)
  set d₁ := 2 * δ₁ with hd₁
  set d₂ := 2 * δ₂ with hd₂
  set c := η / 16 with hc
  have p₁ : 0 < d₁ := by linarith [hn₁.margin_pos]
  have p₂ : 0 < d₂ := by linarith [hn₂.margin_pos]
  set ν := heightSwitch (1 / 2) (productMark FoldedLabel.glyph X) (productMark FoldedLabel.glyph Y)
    with hν
  set ν' := heightSwitch (1 / 2) (productMark FoldedLabel.glyph (FoldedSequence.dagger Y))
    (productMark FoldedLabel.glyph (FoldedSequence.dagger X)) with hν'
  -- regular pictures in the shells
  have vol : ∀ {f g : SurfaceWord A.data a b} {X Y : FoldedSequence f g},
      X.HasMargin FoldedLabel.glyph η → Y.HasMargin FoldedLabel.glyph η → ∀ {d : ℝ}, d ≤ η / 2 →
      IsVolume {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d}
        (markLabel (heightSwitch (1 / 2) (productMark FoldedLabel.glyph X)
          (productMark FoldedLabel.glyph Y)))
        (markVolume (heightSwitch (1 / 2) (productMark FoldedLabel.glyph X)
          (productMark FoldedLabel.glyph Y)) fun _ => []) := by
    intro f g X Y hX hY d hd
    have hmarg : ∀ q : Fin 3 → ℝ, q ∈ {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} →
        q 2 = 1 / 2 → q 0 ≤ η ∨ 1 - η ≤ q 0 ∨ q 1 ≤ η ∨ 1 - η ≤ q 1 := fun q hq e => by
      by_contra h
      simp only [not_or, not_le] at h
      refine (lt_min (lt_min ?_ ?_) ?_ : d < cubeDepth q).not_ge hq.2 <;>
        refine lt_min ?_ ?_ <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
    have hcl : IsClosed {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} := by
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter
        (isClosed_le isPiecewiseAffine_cubeDepth.continuous continuous_const)
    exact (((X.isRegularPicture FoldedLabel.glyph hglyph).mono (subset_univ _)).heightSwitch hcl
      ((Y.isRegularPicture FoldedLabel.glyph hglyph).mono (subset_univ _))
      (fun q hq e => productMark_eq_of_margin hη₀.le (by linarith) hX hY (hmarg q hq e))
      fun q hq e => productMark_ne_crease_of_margin hη₀.le (by linarith) hX
        (hmarg q hq e)).isTame.isVolume
  have hO : ∀ {d : ℝ} (q : Fin 3 → ℝ),
      q ∈ {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} →
      turnOver q ∈ {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} := fun q hq =>
    ⟨(turnOver_cube_iff q).2 hq.1, (cubeDepth_turnOver q).trans_le hq.2⟩
  have hOO : ∀ q, turnOver (turnOver q) = q := turnOver.symm_apply_apply
  have hOimg : ∀ {d : ℝ}, turnOver '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} =
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} := fun {d} =>
    subset_antisymm (image_subset_iff.2 fun q hq => hO q hq) fun q hq => ⟨_, hO q hq, hOO q⟩
  -- turning over switches the two pictures
  have kO : ∀ {d : ℝ}, d ≤ η / 2 →
      KeepsMarks turnOver {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} ν' ν := by
    intro d hd
    refine keepsMarks_turnOver_reverseLine fun v hv => ?_
    have flip : ∀ Z : FoldedSequence f g, productMark FoldedLabel.glyph Z (turnOver v) =
        (productMark FoldedLabel.glyph (FoldedSequence.dagger Z) v).reverseLine := fun Z => by
      simp only [productMark, turnOver_apply, FoldedSequence.drawing_dagger_flip]
      cases h : Z.drawing FoldedLabel.glyph (v 0) (1 - v 1) <;> simp [h, Mark.reverseLine]
    rcases lt_trichotomy (v 2) (1 / 2) with h | h | h
    · rw [hν, hν', heightSwitch_of_le h.le,
        heightSwitch_of_lt (by simp [turnOver_apply]; linarith), flip]
    · rw [hν, hν', heightSwitch_of_le h.le,
        heightSwitch_of_le (by simp [turnOver_apply, h]; norm_num)]
      refine (productMark_eq_of_margin hη₀.le (by linarith) hX hY ?_).trans (flip Y)
      have hv2 := (hO v hv).2
      by_contra hn
      simp only [not_or, not_le] at hn
      refine (lt_min (lt_min ?_ ?_) ?_ : d < cubeDepth (turnOver v)).not_ge hv2 <;>
        refine lt_min ?_ ?_
      all_goals first
        | linarith [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
        | (simp [turnOver_apply, h]; linarith)
    · rw [hν, hν', heightSwitch_of_lt h,
        heightSwitch_of_le (by simp [turnOver_apply]; linarith), flip]
  -- the axis maps
  have hk : ∀ d, IsPiecewiseAffine (shellCoord d) := fun d =>
    isPiecewiseAffine_shellCoord.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const d))
  have hax := fun d : ℝ => exists_axisMap (g := fun _ : Fin 3 => shellCoord d) (fun _ => hk d)
    (fun _ => strictMono_shellCoord d) fun _ => surjective_shellCoord d
  obtain ⟨K, hK, hK', hKk⟩ := hax d₂
  obtain ⟨L, hL, hL', hLk⟩ := hax c
  have commute : ∀ {d : ℝ}, d ≤ 1 / 4 → ∀ p : Fin 3 → ℝ,
      shellMap d (turnOver p, 0) = turnOver (shellMap d (p, 0)) :=
    fun {d} hd p => funext fun i => by
    fin_cases i <;> simp [shellMap, turnOver_apply, shellPush, shellCoord_one_sub hd]
  have eK : ∀ p, shellMap d₂ (p, 0) = K p := fun p =>
    funext fun i => by simp [shellMap, hKk, shellPush]
  have eL : ∀ p, shellMap c (p, 0) = L p := fun p =>
    funext fun i => by simp [shellMap, hLk, shellPush]
  have inv : ∀ d, 0 ≤ d → d ≤ max c d₂ → ∀ v : Fin 3 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) →
      cubeDepth v ≤ d₁ + c → ν (fun i => shellCoord d (v i)) = ν v := by
    intro d hd hd' v _ _
    have hdη : 2 * d ≤ η := by
      have := hd'.trans (max_le (by linarith : c ≤ η / 2) (by linarith : d₂ ≤ η / 2))
      linarith
    have hhalf : shellCoord d (1 / 2) = 1 / 2 :=
      shellCoord_of_mem ⟨by linarith, by linarith⟩
    have hiff : shellCoord d (v 2) ≤ 1 / 2 ↔ v 2 ≤ 1 / 2 := by
      conv_lhs => rw [← hhalf]
      exact (strictMono_shellCoord d).le_iff_le
    simp only [hν, heightSwitch, hiff, productMark]
    split_ifs
    · exact productMark_congr hX (p := fun i => shellCoord d (v i)) (q := v)
        (marginClamp_shellCoord hdη (by linarith) _) (marginClamp_shellCoord hdη (by linarith) _)
    · exact productMark_congr hY (p := fun i => shellCoord d (v i)) (q := v)
        (marginClamp_shellCoord hdη (by linarith) _) (marginClamp_shellCoord hdη (by linarith) _)
  -- the parts
  set ψ := fun x => ((P.sphereChart X Y).toHomeomorph x).1
  set ψ' := fun x =>
    ((P.sphereChart (FoldedSequence.dagger Y) (FoldedSequence.dagger X)).toHomeomorph x).1
  have range_chart : ∀ {U V : FoldedSequence f g},
      range (fun x => ((P.sphereChart U V).toHomeomorph x).1) = cubeBoundary := fun {U V} =>
    Set.ext fun q => ⟨fun ⟨x, hx⟩ => hx ▸ ((P.sphereChart U V).toHomeomorph x).2, fun hq =>
      let ⟨x, hx⟩ := (P.sphereChart U V).toHomeomorph.surjective ⟨q, hq⟩
      ⟨x, congrArg Subtype.val hx⟩⟩
  have range_turn : range (fun x => turnOver (ψ' x)) = cubeBoundary :=
    Set.ext fun q => ⟨fun ⟨x, hx⟩ => hx ▸ turnOver_mem_cubeBoundary
      ((P.sphereChart (FoldedSequence.dagger Y) (FoldedSequence.dagger X)).toHomeomorph x).2,
      fun hq => by
        obtain ⟨x, hx⟩ := (P.sphereChart (FoldedSequence.dagger Y)
          (FoldedSequence.dagger X)).toHomeomorph.surjective
            ⟨turnOver q, turnOver_mem_cubeBoundary hq⟩
        exact ⟨x, by simp only [ψ', hx]; exact hOO q⟩⟩
  obtain ⟨V₁, hV₁, hp₁⟩ := hn₁.pictured
  obtain ⟨V₂, hV₂, hp₂⟩ := hn₂.pictured
  have hf : IsPicturedHom m {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₁} ν
      (fun x => shellMap d₁ (ψ x, 0)) fun x => turnOver (ψ' x) :=
    ⟨V₁, hV₁, ((hp₁.congr (IsFlat.eqOn_heightSwitch hf₁ hb₁ hY' hX' p₁ (by linarith) (by linarith))
      (vol hY' hX' (by linarith))).push (kO (by linarith)) hOimg
        (vol hX hY (by linarith))).congr_places
      (fun x => by rw [commute (by linarith), hOO]) fun _ => rfl⟩
  have hg : IsPicturedHom m' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d₂} ν
      (fun x => K (turnOver (ψ' x))) ψ :=
    ⟨V₂, hV₂, (hp₂.congr (IsFlat.eqOn_heightSwitch hf₂ hb₂ hX hY p₂ (by linarith) (by linarith))
      (vol hX hY (by linarith))).congr_places (fun x => eK _) fun _ => rfl⟩
  have cyl : ∀ {f g : SurfaceWord A.data a b} {U V : FoldedSequence f g},
      U.HasMargin FoldedLabel.glyph η → V.HasMargin FoldedLabel.glyph η → ∀ {d : ℝ}, 0 < d →
      d ≤ η / 2 → (Prebordism.cylinder (P.sphere U V)).IsPictured
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d}
        (heightSwitch (1 / 2) (productMark FoldedLabel.glyph U) (productMark FoldedLabel.glyph V))
        (fun x => shellMap d (((P.sphereChart U V).toHomeomorph x).1, 0))
        fun x => ((P.sphereChart U V).toHomeomorph x).1 := by
    intro f g U V hU hV d hd hd'
    exact (Prebordism.isPictured_cylinder_shell (P.sphereChart U V)
      (isTame_sphereMark FoldedLabel.glyph hglyph U V)
      (isRegularPicture_sphereMark FoldedLabel.glyph hglyph U V).steady hd (by linarith)
      (fun p hp t _ => heightSwitch_shellMap_eq hη₀.le (by linarith) hU hV hp hd.le (by linarith) t)
      (vol hU hV hd')).congr_places (fun _ => rfl)
      fun x => shellMap_one ((P.sphereChart U V).toHomeomorph x).2.1
  have hmid := ((cyl hY' hX' (d := c) (by linarith) (by linarith)).push (kO (by linarith)) hOimg
    (vol hX hY (by linarith))).congr_places
      (fun x => show turnOver _ = L (turnOver (ψ' x)) by rw [← eL, commute (by linarith)])
      (fun _ => rfl)
  have h₁ := isPicturedHom_comp_shells p₁.le (by linarith) (by linarith) p₂ (by linarith) inv
    (vol hX hY (by linarith)) hK hK' hKk hL hL' hLk range_turn hf hmid hg
  have hid : ∀ {d : ℝ}, 0 < d → d ≤ η / 2 → IsPicturedHom (𝟙 (P.sphere X Y))
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} ν (fun x => shellMap d (ψ x, 0)) ψ :=
    fun h h' => ⟨DefectBordism.cylinder _, DefectBordism.toHom_cylinder _, cyl hX hY h h'⟩
  obtain ⟨W₂, hW₂, hc₂⟩ := hid p₂ (by linarith)
  have h₂ := isPicturedHom_comp_shells p₁.le (by linarith) (by linarith) p₂ (by linarith) inv
    (vol hX hY (by linarith)) hK hK' hKk hL hL' hLk range_chart (hid p₁ (by linarith))
    ((cyl hX hY (d := c) (by linarith) (by linarith)).congr_places (fun x => eL _) fun _ => rfl)
    ⟨W₂, hW₂, hc₂.congr_places (fun x => eK _) fun _ => rfl⟩
  exact (h₁.unique h₂).trans (Category.id_comp _)

/-- The mate of the mate rewrites the daggers, when mates are shells of turned spheres. -/
theorem DualPresentation.mate_mate_of
    (hm : ∀ (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent) {a b : A.data.D3}
      {f g : SurfaceWord A.data a b} (X Y : FoldedSequence f g),
      P.IsTurnedShell (P.dualGrayBordisms.mate hB X Y))
    (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent) {a b : A.data.D3}
    {f g : SurfaceWord A.data a b} (X Y : FoldedSequence f g)
    (e : P.sphere X Y = P.sphere (FoldedSequence.dagger (FoldedSequence.dagger X))
      (FoldedSequence.dagger (FoldedSequence.dagger Y))) :
    P.dualGrayBordisms.mate hB X Y ≫
      P.dualGrayBordisms.mate hB (FoldedSequence.dagger Y) (FoldedSequence.dagger X) = eqToHom e :=
  DualPresentation.comp_turnedShell_eq (FoldedSequence.dagger_dagger X)
    (FoldedSequence.dagger_dagger Y) (hm hB X Y) (hm hB _ _) e

end DefectTQFT

end
