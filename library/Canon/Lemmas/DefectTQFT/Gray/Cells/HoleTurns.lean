import Canon.Lemmas.DefectTQFT.Gray.Cells.Switch
import Canon.Lemmas.DefectTQFT.Gray.Engine.KeepsSlab

/-!
# The turns of two holes

Over two unit squares apart, the maps of two diagrams, moved there, are a map of space that keeps
the levels and is the identity below; it carries a picture that shows the upper diagrams above
and the lower ones below, and the same beside the two columns, to the picture standing still.

## Main results

* `DefectTQFT.exists_columnTurn`.
* `DefectTQFT.exists_holeTurns`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- The open column over the unit square at a corner. -/
private def openColumn (o : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {r | (r - o) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o) 1 ∈ Ioo (0 : ℝ) 1}

/-- The closed column over the unit square at a corner. -/
private def closedColumn (o : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {r | (r - o) 0 ∈ Icc (0 : ℝ) 1 ∧ (r - o) 1 ∈ Icc (0 : ℝ) 1}

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X X' : FoldedSequence f g} {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {o : Fin 3 → ℝ}

/-- A map of diagrams moved to a corner: below the level `0` the identity, above `1` its prism. -/
theorem exists_columnTurn (ho : o 2 = 0) (hφ : IsDiagramMap φ X' X)
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (hX' : IsTame univ (productMark FoldedLabel.glyph X') (fun _ => []) 0) :
    ∃ S P : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      IsPiecewiseAffine S ∧ IsPiecewiseAffine S.symm ∧
      IsPiecewiseAffine P ∧ IsPiecewiseAffine P.symm ∧
      (∀ r, S r 2 = r 2 ∧ P r 2 = r 2) ∧
      (∀ r, P r = prismMap φ (r - o) + o) ∧
      (∀ r, r 2 ≤ 0 → S r = r) ∧ (∀ r, 1 ≤ r 2 → S r = P r) ∧
      (∀ r, ¬((r - o) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o) 1 ∈ Ioo (0 : ℝ) 1) → S r = r ∧ P r = r) ∧
      (∀ p ∈ cubeBoundary,
        S (p + o) = turnFace true φ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p) + o) ∧
      ∀ {Γ Γ' : (Fin 3 → ℝ) → Mark D.Label} {Z : Set (Fin 3 → ℝ)},
        (∀ r ∈ Z, (r - o) 0 ∈ Icc (0 : ℝ) 1 ∧ (r - o) 1 ∈ Icc (0 : ℝ) 1) →
        (∀ p : Fin 3 → ℝ, p 0 ∈ Icc (0 : ℝ) 1 → p 1 ∈ Icc (0 : ℝ) 1 →
          Γ (p + o) = productMark FoldedLabel.glyph X' p ∧
            Γ' (p + o) = productMark FoldedLabel.glyph X p) →
        IsVolume Z (markLabel Γ) (markVolume Γ fun _ => []) →
        IsVolume (P '' Z) (markLabel Γ') (markVolume Γ' fun _ => []) →
          KeepsMarks P Z Γ Γ' := by
  obtain ⟨L, hL, hL', hLg⟩ := exists_axisMap (g := fun i x => x + o i)
    (fun i => IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _))
    (fun i x y h => by simpa using h) fun i y => ⟨y - o i, sub_add_cancel y _⟩
  have eL : ∀ p, L p = p + o := fun p => funext fun i => hLg p i
  have eL' : ∀ r, L.symm r = r - o := fun r => by
    rw [L.symm_apply_eq, eL, sub_add_cancel]
  have pa := isPiecewiseAffine_of_prismMap hφ.keeps.isPiecewiseAffine
  have pa' := isPiecewiseAffine_of_prismMap (θ := φ.symm) hφ.keeps.isPiecewiseAffine_symm
  obtain ⟨S₀, hS₀, hS₀', lev₀, lo₀, hi₀, fix₀⟩ := exists_switch (a := 0) (b := 1) (c := 0)
    (φ := Homeomorph.refl _) (φ' := φ) IsPiecewiseAffine.id IsPiecewiseAffine.id pa pa'
    (fun _ _ => rfl) (fun p hp => hφ.outside p (by simpa using hp)) (by norm_num) one_pos
  rw [sub_zero] at fix₀
  set S := L.symm.trans (S₀.trans L) with hSdef
  set P := L.symm.trans ((prismMap φ).trans L) with hPdef
  have eS : ∀ r, S r = S₀ (r - o) + o := fun r => by
    show L (S₀ (L.symm r)) = _
    rw [eL', eL]
  have eP : ∀ r, P r = prismMap φ (r - o) + o := fun r => by
    show L (prismMap φ (L.symm r)) = _
    rw [eL', eL]
  have e2 : ∀ r : Fin 3 → ℝ, (r - o) 2 = r 2 := fun r => by simp [ho]
  have pφ : IsPiecewiseAffine (prismMap φ) := hφ.keeps.isPiecewiseAffine
  refine ⟨S, P, hL.comp (hS₀.comp hL'), hL.comp (hS₀'.comp hL'), hL.comp (pφ.comp hL'),
    hL.comp (hφ.keeps.isPiecewiseAffine_symm.comp hL'), fun r => ?_, eP, fun r hr => ?_,
    fun r hr => ?_, fun r hr => ?_, fun p hp => ?_, fun {Γ Γ' Z} hZ hΓ hv hv' => ?_⟩
  · constructor
    · rw [eS, Pi.add_apply, lev₀, ho, e2, add_zero]
    · rw [eP, Pi.add_apply, show prismMap φ (r - o) 2 = (r - o) 2 from rfl, e2, ho, add_zero]
  · rw [eS, lo₀ _ (by rw [e2]; exact hr), prismMap_refl]
    exact sub_add_cancel r o
  · rw [eS, hi₀ _ (by rw [e2]; exact hr), eP]
  · have hout := not_and_or.1 hr
    refine ⟨by rw [eS, fix₀ _ hout, sub_add_cancel], ?_⟩
    rw [eP]
    conv_rhs => rw [← sub_add_cancel r o]
    congr 1
    show ![(φ ((r - o) 0, (r - o) 1)).1, (φ ((r - o) 0, (r - o) 1)).2, (r - o) 2] = r - o
    rw [hφ.outside _ hout]
    funext i; fin_cases i <;> rfl
  · rw [eS, add_sub_cancel_right]
    congr 1
    rcases eq_or_ne (p 2) 0 with h0 | h0
    · rw [lo₀ _ h0.le]
      simp [turnFace, h0]
      funext i; fin_cases i <;> simp [h0]
    rcases eq_or_ne (p 2) 1 with h1 | h1
    · rw [hi₀ _ h1.ge]
      simp [turnFace, prismMap, h1]
    obtain ⟨i, hi⟩ := hp.2
    rw [fix₀ p (by
      fin_cases i
      exacts [.inl (by rcases hi with h | h <;> simp at h <;> simp [h]),
        .inr (by rcases hi with h | h <;> simp at h <;> simp [h]),
        absurd hi (not_or.2 ⟨h0, h1⟩)])]
    simp [turnFace, h0, h1]
  · have vX := fun U => IsVolume.mono hX.isVolume (subset_univ U)
    have vX' := fun U => IsVolume.mono hX'.isVolume (subset_univ U)
    have k₁ : KeepsMarks L.symm Z Γ (productMark FoldedLabel.glyph X') :=
      keepsMarks_axisMap (g := fun i x => x - o i) hL' (by simpa using hL)
        (fun r i => by rw [eL']; rfl) (fun i x y h => by simpa using h) fun r hr => by
          rw [eL', ← (hΓ _ (hZ r hr).1 (hZ r hr).2).1, sub_add_cancel]
    have k₂ : KeepsMarks L {q | q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (0 : ℝ) 1}
        (productMark FoldedLabel.glyph X) Γ' :=
      keepsMarks_axisMap (g := fun i x => x + o i) hL hL' hLg (fun i x y h => by simpa using h)
        fun q hq => by
        rw [eL]; exact (hΓ q hq.1 hq.2).2
    have k₁₂ := k₁.trans hφ.keeps (mapsTo_univ _ _) hv (vX _)
    refine k₁₂.trans k₂ (fun r hr => ?_) hv hv'
    obtain ⟨h0, h1⟩ := hZ r hr
    show (φ ((L.symm r) 0, (L.symm r) 1)).1 ∈ _ ∧ (φ ((L.symm r) 0, (L.symm r) 1)).2 ∈ _
    rw [eL']
    exact (mem_square_of_fixed hφ.outside).2 ⟨h0, h1⟩

variable {a₁ b₁ a₂ b₂ : A.data.D3} {f₁ g₁ : SurfaceWord A.data a₁ b₁}
  {f₂ g₂ : SurfaceWord A.data a₂ b₂} {X₁ X₁' : FoldedSequence f₁ g₁}
  {X₂ X₂' : FoldedSequence f₂ g₂} {φ₁ φ₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {o₁ o₂ : Fin 3 → ℝ}

/-- A distance from the closed column at a corner. -/
private def closedDist (o r : Fin 3 → ℝ) : ℝ :=
  max 0 (max (max (-(r - o) 0) ((r - o) 0 - 1)) (max (-(r - o) 1) ((r - o) 1 - 1)))

/-- A distance from the outside of the open column at a corner. -/
private def openDepth (o r : Fin 3 → ℝ) : ℝ :=
  max 0 (min (min ((r - o) 0) (1 - (r - o) 0)) (min ((r - o) 1) (1 - (r - o) 1)))

private theorem closedDist_eq_zero {o r : Fin 3 → ℝ} :
    closedDist o r = 0 ↔ r ∈ closedColumn o := by
  simp only [closedDist, closedColumn, max_eq_left_iff, max_le_iff, neg_nonpos, sub_nonpos,
    mem_ofPred_eq, mem_Icc]

private theorem openDepth_eq_zero {o r : Fin 3 → ℝ} : openDepth o r = 0 ↔ r ∉ openColumn o := by
  simp only [openDepth, openColumn, max_eq_left_iff, min_le_iff, sub_nonpos, mem_ofPred_eq,
    mem_Ioo, not_and_or, not_lt]

private theorem isPiecewiseAffine_columnDist (o : Fin 3 → ℝ) :
    IsPiecewiseAffine (closedDist o) ∧ IsPiecewiseAffine (openDepth o) := by
  have co : ∀ i, IsPiecewiseAffine fun r : Fin 3 → ℝ => (r - o) i := fun i =>
    (IsPiecewiseAffine.id.apply i).sub (IsPiecewiseAffine.const _)
  have one := fun i => (IsPiecewiseAffine.const (1 : ℝ)).sub (co i)
  have neg := fun i => (IsPiecewiseAffine.const (0 : ℝ)).sub (co i)
  exact ⟨by
    unfold closedDist
    simpa using (IsPiecewiseAffine.const (0 : ℝ)).max
      (((neg 0).max ((co 0).sub (IsPiecewiseAffine.const 1))).max
        ((neg 1).max ((co 1).sub (IsPiecewiseAffine.const 1)))),
    (IsPiecewiseAffine.const 0).max (((co 0).min (one 0)).min ((co 1).min (one 1)))⟩

/-- The turns of two holes apart carry a picture with the diagrams of the holes above and below
to the picture standing still. -/
theorem exists_holeTurns (ho₁ : o₁ 2 = 0) (ho₂ : o₂ 2 = 0)
    (apart : ∃ i, i ≠ 2 ∧ (o₁ i + 1 < o₂ i ∨ o₂ i + 1 < o₁ i))
    (hφ₁ : IsDiagramMap φ₁ X₁' X₁) (hφ₂ : IsDiagramMap φ₂ X₂' X₂)
    (htame₁ : ∀ Z : FoldedSequence f₁ g₁,
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0)
    (htame₂ : ∀ Z : FoldedSequence f₂ g₂,
      IsTame univ (productMark FoldedLabel.glyph Z) (fun _ => []) 0)
    {Γ : (Fin 3 → ℝ) → Mark D.Label}
    (below : ∀ r : Fin 3 → ℝ, r 2 ≤ 0 → Γ r = Γ ![r 0, r 1, 0])
    (above : ∀ r : Fin 3 → ℝ, 1 ≤ r 2 → Γ r = Γ ![r 0, r 1, 1])
    (off : ∀ r : Fin 3 → ℝ, ¬((r - o₁) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₁) 1 ∈ Ioo (0 : ℝ) 1) →
      ¬((r - o₂) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₂) 1 ∈ Ioo (0 : ℝ) 1) → Γ r = Γ ![r 0, r 1, 0])
    (ends₁ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + o₁ 0, y + o₁ 1, 0] = X₁.drawing FoldedLabel.glyph x y ∧
        Γ ![x + o₁ 0, y + o₁ 1, 1] = X₁'.drawing FoldedLabel.glyph x y)
    (ends₂ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + o₂ 0, y + o₂ 1, 0] = X₂.drawing FoldedLabel.glyph x y ∧
        Γ ![x + o₂ 0, y + o₂ 1, 1] = X₂'.drawing FoldedLabel.glyph x y) :
    ∃ S P : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      (∀ r, S r 2 = r 2 ∧ P r 2 = r 2) ∧
      (∀ r r' : Fin 3 → ℝ, r 0 = r' 0 → r 1 = r' 1 → P r 0 = P r' 0 ∧ P r 1 = P r' 1) ∧
      (∀ r, r 2 ≤ 0 → S r = r) ∧ (∀ r, 1 ≤ r 2 → S r = P r) ∧
      (∀ r, ¬((r - o₁) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₁) 1 ∈ Ioo (0 : ℝ) 1) →
        ¬((r - o₂) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₂) 1 ∈ Ioo (0 : ℝ) 1) → S r = r ∧ P r = r) ∧
      (∀ p ∈ cubeBoundary,
        S (p + o₁) = turnFace true φ₁ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p) + o₁ ∧
          S (p + o₂) = turnFace true φ₂ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p) + o₂) ∧
      (∀ {Z : Set (Fin 3 → ℝ)},
        IsVolume Z (markLabel fun r => Γ ![r 0, r 1, 1])
          (markVolume (fun r => Γ ![r 0, r 1, 1]) fun _ => []) →
        IsVolume (P '' Z) (markLabel fun r => Γ ![r 0, r 1, 0])
          (markVolume (fun r => Γ ![r 0, r 1, 0]) fun _ => []) →
        KeepsMarks P Z (fun r => Γ ![r 0, r 1, 1]) fun r => Γ ![r 0, r 1, 0]) ∧
      ∀ {Z : Set (Fin 3 → ℝ)},
        (∀ r ∈ Z, r 2 ∈ Ioo (0 : ℝ) 1 →
          ¬((r - o₁) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₁) 1 ∈ Ioo (0 : ℝ) 1) ∧
          ¬((r - o₂) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₂) 1 ∈ Ioo (0 : ℝ) 1)) →
        IsVolume Z (markLabel Γ) (markVolume Γ fun _ => []) →
        IsVolume Z (markLabel fun r => Γ ![r 0, r 1, 1])
          (markVolume (fun r => Γ ![r 0, r 1, 1]) fun _ => []) →
        IsVolume (S '' Z) (markLabel fun r => Γ ![r 0, r 1, 0])
          (markVolume (fun r => Γ ![r 0, r 1, 0]) fun _ => []) →
        KeepsMarks S Z Γ fun r => Γ ![r 0, r 1, 0] := by
  obtain ⟨S₁, P₁, hS₁, hS₁', hP₁, hP₁', lev₁, eP₁, lo₁, hi₁, fix₁, face₁, keep₁⟩ :=
    exists_columnTurn ho₁ hφ₁ (htame₁ _) (htame₁ _)
  obtain ⟨S₂, P₂, hS₂, hS₂', hP₂, hP₂', lev₂, eP₂, lo₂, hi₂, fix₂, face₂, keep₂⟩ :=
    exists_columnTurn ho₂ hφ₂ (htame₂ _) (htame₂ _)
  have sep₁ : ∀ r ∈ closedColumn o₁, r ∉ openColumn o₂ := fun r hr hr' => by
    obtain ⟨i, hi, h⟩ := apart
    obtain ⟨⟨a0, b0⟩, a1, b1⟩ := hr
    obtain ⟨⟨c0, d0⟩, c1, d1⟩ := hr'
    fin_cases i <;> simp at hi h a0 b0 a1 b1 c0 d0 c1 d1 ⊢ <;> rcases h with h | h <;> linarith
  have sep₂ : ∀ r ∈ closedColumn o₂, r ∉ openColumn o₁ := fun r hr hr' => by
    obtain ⟨i, hi, h⟩ := apart
    obtain ⟨⟨a0, b0⟩, a1, b1⟩ := hr
    obtain ⟨⟨c0, d0⟩, c1, d1⟩ := hr'
    fin_cases i <;> simp at hi h a0 b0 a1 b1 c0 d0 c1 d1 ⊢ <;> rcases h with h | h <;> linarith
  have inside : ∀ r ∈ closedColumn o₁, P₁ r ∈ closedColumn o₁ := fun r hr => by
    rw [eP₁]
    simp only [closedColumn, mem_ofPred_eq, add_sub_cancel_right]
    exact (mem_square_of_fixed hφ₁.outside).2 hr
  set S := S₁.trans S₂
  set P := P₁.trans P₂
  have sfix : ∀ r, r ∉ openColumn o₁ → r ∉ openColumn o₂ → S r = r ∧ P r = r := fun r h h' => by
    show S₂ (S₁ r) = r ∧ P₂ (P₁ r) = r
    rw [(fix₁ r h).1, (fix₁ r h).2]
    exact fix₂ r h'
  have slo : ∀ r, r 2 ≤ 0 → S r = r := fun r hr => by
    show S₂ (S₁ r) = r
    rw [lo₁ r hr, lo₂ r hr]
  have shi : ∀ r, 1 ≤ r 2 → S r = P r := fun r hr => by
    show S₂ (S₁ r) = P₂ (P₁ r)
    rw [hi₁ r hr, hi₂ _ (by rwa [(lev₁ r).2])]
  have flat : ∀ r r' : Fin 3 → ℝ, r 0 = r' 0 → r 1 = r' 1 → P r 0 = P r' 0 ∧ P r 1 = P r' 1 :=
    fun r r' e0 e1 => by
      show P₂ (P₁ r) 0 = P₂ (P₁ r') 0 ∧ P₂ (P₁ r) 1 = P₂ (P₁ r') 1
      simp [eP₁, eP₂, prismMap, e0, e1]
  set Γ₁ := fun r : Fin 3 → ℝ => Γ ![r 0, r 1, 1] with hΓ₁
  set Γ₀ := fun r : Fin 3 → ℝ => Γ ![r 0, r 1, 0] with hΓ₀
  have top : ∀ {Z : Set (Fin 3 → ℝ)}, IsVolume Z (markLabel Γ₁) (markVolume Γ₁ fun _ => []) →
      IsVolume (P '' Z) (markLabel Γ₀) (markVolume Γ₀ fun _ => []) →
      KeepsMarks P Z Γ₁ Γ₀ := fun {Z} hv hv' => by
    refine KeepsMarks.of_cover (hP₂.comp hP₁) (hP₁'.comp hP₂') (κ := Fin 3)
      (g := ![closedDist o₁, closedDist o₂, fun r => openDepth o₁ r + openDepth o₂ r])
      (fun i => ?_) (fun r _ => ?_) (fun i => ?_) hv hv'
    · fin_cases i
      exacts [(isPiecewiseAffine_columnDist o₁).1, (isPiecewiseAffine_columnDist o₂).1,
        (isPiecewiseAffine_columnDist o₁).2.add (isPiecewiseAffine_columnDist o₂).2]
    · by_cases h₁ : r ∈ closedColumn o₁
      · exact ⟨0, closedDist_eq_zero.2 h₁⟩
      by_cases h₂ : r ∈ closedColumn o₂
      · exact ⟨1, closedDist_eq_zero.2 h₂⟩
      have out : ∀ {o : Fin 3 → ℝ}, r ∉ closedColumn o → openDepth o r = 0 := fun h =>
        openDepth_eq_zero.2 fun h' => h ⟨Ioo_subset_Icc_self h'.1, Ioo_subset_Icc_self h'.2⟩
      exact ⟨2, by simp [out h₁, out h₂]⟩
    have ends : ∀ {o : Fin 3 → ℝ} (p : Fin 3 → ℝ),
        Γ₁ (p + o) = Γ ![p 0 + o 0, p 1 + o 1, 1] ∧ Γ₀ (p + o) = Γ ![p 0 + o 0, p 1 + o 1, 0] :=
      fun p => ⟨by simp [hΓ₁], by simp [hΓ₀]⟩
    fin_cases i
    · refine ⟨P₁, keep₁ (fun r hr => closedDist_eq_zero.1 hr.2)
        (fun p h0 h1 =>
          ⟨(ends p).1.trans (ends₁ _ _ h0 h1).2, (ends p).2.trans (ends₁ _ _ h0 h1).1⟩)
        (IsVolume.mono hv inter_subset_left) (IsVolume.mono hv' ?_), fun r _ hr => ?_⟩
      · rintro _ ⟨r, ⟨hr, hc⟩, rfl⟩
        exact ⟨r, hr, (fix₂ _ (sep₁ _ (inside r (closedDist_eq_zero.1 hc)))).2⟩
      · exact (fix₂ _ (sep₁ _ (inside r (closedDist_eq_zero.1 hr)))).2
    · have e : ∀ r, closedDist o₂ r = 0 → P₁ r = r := fun r hr =>
        (fix₁ r (sep₂ r (closedDist_eq_zero.1 hr))).2
      refine ⟨P₂, keep₂ (fun r hr => closedDist_eq_zero.1 hr.2)
        (fun p h0 h1 =>
          ⟨(ends p).1.trans (ends₂ _ _ h0 h1).2, (ends p).2.trans (ends₂ _ _ h0 h1).1⟩)
        (IsVolume.mono hv inter_subset_left) (IsVolume.mono hv' ?_), fun r _ hr => ?_⟩
      · rintro _ ⟨r, ⟨hr, hc⟩, rfl⟩
        exact ⟨r, hr, congrArg P₂ (e r hc)⟩
      · exact congrArg P₂ (e r hr)
    · have zero : ∀ r, openDepth o₁ r + openDepth o₂ r = 0 →
          r ∉ openColumn o₁ ∧ r ∉ openColumn o₂ := fun r hr => by
        have h₁ : 0 ≤ openDepth o₁ r := le_max_left _ _
        have h₂ : 0 ≤ openDepth o₂ r := le_max_left _ _
        exact ⟨openDepth_eq_zero.1 (by linarith), openDepth_eq_zero.1 (by linarith)⟩
      refine ⟨Homeomorph.refl _, KeepsMarks.refl fun r hr => ?_, fun r _ hr => ?_⟩
      · obtain ⟨h₁, h₂⟩ := zero r hr.2
        exact off ![r 0, r 1, 1] (by simpa [openColumn] using h₁) (by simpa [openColumn] using h₂)
      · exact (sfix r (zero r hr).1 (zero r hr).2).2
  refine ⟨S, P, fun r => ⟨?_, ?_⟩, flat, slo, shi, sfix, fun p hp => ⟨?_, ?_⟩, fun {Z} => top,
    fun {Z} hZ hv hv₁ hv' => ?_⟩
  · exact (lev₂ _).1.trans (lev₁ r).1
  · exact (lev₂ _).2.trans (lev₁ r).2
  · show S₂ (S₁ (p + o₁)) = _
    rw [face₁ p hp]
    have hin : turnFace true φ₁ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p) + o₁ ∈
        closedColumn o₁ := by
      simp only [closedColumn, mem_ofPred_eq, add_sub_cancel_right]
      have hsq : p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1 := ⟨hp.1 0, hp.1 1⟩
      rcases eq_or_ne (p 2) 1 with h1 | h1
      · simpa [turnFace, h1] using (mem_square_of_fixed hφ₁.outside (p := (p 0, p 1))).2 hsq
      · by_cases h0 : p 2 = 0 <;> simpa [turnFace, h0, h1] using hsq
    exact (fix₂ _ (sep₁ _ hin)).1
  · show S₂ (S₁ (p + o₂)) = _
    have hin : p + o₂ ∈ closedColumn o₂ := by
      simp only [closedColumn, mem_ofPred_eq, add_sub_cancel_right]
      exact ⟨hp.1 0, hp.1 1⟩
    rw [(fix₁ _ (sep₂ _ hin)).1, face₂ p hp]
  · refine KeepsMarks.of_cover (hS₂.comp hS₁) (hS₁'.comp hS₂') (κ := Fin 3)
      (g := ![fun r => max 0 (r 2), fun r => max 0 (1 - r 2),
        fun r => openDepth o₁ r + openDepth o₂ r]) (fun i => ?_) (fun r hr => ?_) (fun i => ?_)
      hv hv'
    · have h2 : IsPiecewiseAffine fun q : Fin 3 → ℝ => q 2 := IsPiecewiseAffine.id.apply 2
      fin_cases i
      exacts [(IsPiecewiseAffine.const 0).max h2,
        (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).sub h2),
        (isPiecewiseAffine_columnDist o₁).2.add (isPiecewiseAffine_columnDist o₂).2]
    · by_cases h : r 2 ≤ 0
      · exact ⟨0, by simp [h]⟩
      by_cases h' : 1 ≤ r 2
      · exact ⟨1, by simp [h']⟩
      obtain ⟨h₁, h₂⟩ := hZ r hr ⟨not_le.1 h, not_le.1 h'⟩
      exact ⟨2, by simp [openDepth_eq_zero.2 h₁, openDepth_eq_zero.2 h₂]⟩
    fin_cases i
    · exact ⟨Homeomorph.refl _, KeepsMarks.refl fun r hr => below r (max_eq_left_iff.1 hr.2),
        fun r _ hr => slo r (max_eq_left_iff.1 hr)⟩
    · refine ⟨P, (top (IsVolume.mono hv₁ inter_subset_left) ?_).congr_left ?_,
        fun r _ hr => shi r (by simpa using hr)⟩
      · refine IsVolume.mono hv' ?_
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨r, hr.1, shi r (by simpa using hr.2)⟩
      · exact fun r hr => above r (by simpa using hr.2)
    · have zero : ∀ r, openDepth o₁ r + openDepth o₂ r = 0 →
          r ∉ openColumn o₁ ∧ r ∉ openColumn o₂ := fun r hr => by
        have h₁ : 0 ≤ openDepth o₁ r := le_max_left _ _
        have h₂ : 0 ≤ openDepth o₂ r := le_max_left _ _
        exact ⟨openDepth_eq_zero.1 (by linarith), openDepth_eq_zero.1 (by linarith)⟩
      exact ⟨Homeomorph.refl _, KeepsMarks.refl fun r hr => off r (zero r hr.2).1 (zero r hr.2).2,
        fun r _ hr => (sfix r (zero r hr).1 (zero r hr).2).1⟩

end DefectTQFT

end
