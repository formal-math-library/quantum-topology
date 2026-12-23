/-
The relative sign of borders patched from the borders of two pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Patch
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingSign

/-!
# The relative sign of patched borders

Two framings of each of two pieces give two framings of a patched whole.  When the patching is
fine enough their relative sign is the product of the relative signs on the pieces and the sign of
moving the places added to the first block past the second.

## Main definitions

* `FarFloer.Signs.Patching.IsBorderBlock`: vectors and forms of the whole that almost are a border
  of the first piece.

## Main results

* `FarFloer.Signs.Patching.exists_sign_det_appendMinor`: the minor of one block.
* `FarFloer.Signs.Patching.exists_relSign_append`: the relative sign of two patched borders.
* `FarFloer.Signs.exists_relSign_eq_one_of_near`: borders with nearby vectors have one orientation.
-/

open Set SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped Matrix

noncomputable section

namespace FarFloer.Signs

/-- Matrices near one with a determinant that is not zero have determinants of its sign. -/
theorem exists_sign_det_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A₀ : Matrix ι ι ℝ}
    (h : A₀.det ≠ 0) : ∃ δ > 0, ∀ A : Matrix ι ι ℝ, (∀ l k, |A l k - A₀ l k| < δ) →
      SignType.sign A.det = SignType.sign A₀.det := by
  have hdet : Continuous fun A : ι → ι → ℝ => (Matrix.of A).det :=
    Continuous.matrix_det continuous_id
  obtain ⟨δ, hδ, hA⟩ := Metric.continuous_iff.1 hdet (fun l k => A₀ l k) |A₀.det| (abs_pos.2 h)
  refine ⟨δ, hδ, fun A hAA => ?_⟩
  have h' : |A.det - A₀.det| < |A₀.det| :=
    (Real.dist_eq _ _).symm.trans_lt (hA (fun l k => A l k) ((dist_pi_lt_iff hδ).2 fun l =>
      (dist_pi_lt_iff hδ).2 fun k => (Real.dist_eq _ _).trans_lt (hAA l k)))
  rcases lt_or_gt_of_ne h with h0 | h0
  · rw [abs_of_neg h0, abs_lt] at h'
    rw [sign_neg h0, sign_neg (by linarith [h'.2])]
  · rw [abs_of_pos h0, abs_lt] at h'
    rw [sign_pos h0, sign_pos (by linarith [h'.1])]

/-- An affine small quantity gets below a positive bound. -/
theorem exists_pos_forall_mul_lt {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ η > 0, ∀ x ≤ η, K * x < δ :=
  ⟨δ / (K + 1), by positivity, fun x hx => (mul_le_mul_of_nonneg_left hx hK).trans_lt (by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith)⟩

/-- The bordered extension of a framing is a linear homeomorphism. -/
theorem exists_equiv_of_isFraming {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E) {D : U → T} {L : W →L[ℝ] E}
    (hR : R.Realises D L) (hL : L.IsFredholm) {b : Border U T} (hb : b.IsFraming D U0 T0 Q0)
    {ℓ : Fin b.n → W →L[ℝ] ℝ} (hℓ : ∀ i, ∀ u : U0, b.Q u i = ℓ i (R.emb u)) :
    ∃ a : (W × (Fin b.m → ℝ)) ≃L[ℝ] E × (Fin b.n → ℝ),
      ∀ x, a x = bordered L (fun j => R.tgt ⟨b.ψ j, hb.1 j⟩) ℓ b.M x := by
  have h := (R.isFraming_iff hR hL b hb.1 hb.2.1 ℓ hℓ).1 hb
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 h.1)
    (LinearMap.range_eq_top.2 h.2), fun x => rfl⟩

/-- **Borders with nearby vectors have one orientation.** With a bound on the inverse of the
bordered extension, a border with nearby vectors and the same forms has the relative sign one. -/
theorem exists_relSign_eq_one_of_near {U T W E : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (R : Realisation U0 T0 Q0 W E) (C : ℝ) (m : ℕ) :
    ∃ δ₀ > 0, ∀ (D : U → T) (L : W →L[ℝ] E), R.Realises D L →
      ∀ (n : ℕ) (ψ ψ' : Fin m → T) (Q : U → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
        (hf : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
        (hg : Border.IsFraming (⟨m, n, ψ', Q, M⟩ : Border U T) D U0 T0 Q0)
        (ℓ : Fin n → W →L[ℝ] ℝ), (∀ i, ∀ u : U0, Q u i = ℓ i (R.emb u)) →
        ∀ (A : (W × (Fin m → ℝ)) ≃L[ℝ] E × (Fin n → ℝ)),
          (∀ x, A x = bordered L (fun j => R.tgt ⟨ψ' j, hg.1 j⟩) ℓ M x) →
          ‖(A.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ))‖ ≤ C →
          (∀ j, ‖R.tgt ⟨ψ j, hf.1 j⟩ - R.tgt ⟨ψ' j, hg.1 j⟩‖ ≤ δ₀) →
            relSign D (U0 : Set U) T0 Q0 (⟨m, n, ψ, Q, M⟩ : Border U T)
              (⟨m, n, ψ', Q, M⟩ : Border U T) = 1 := by
  obtain ⟨δ, hδ, hdet⟩ := exists_sign_det_eq (A₀ := (1 : Matrix (Fin m) (Fin m) ℝ)) (by simp)
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_pos_forall_mul_lt (abs_nonneg C) hδ
  refine ⟨δ₀, hδ₀, fun D L hR n ψ ψ' Q M hf hg ℓ hℓ A hA hAn hnear => ?_⟩
  have hD := hR.isLinearMap
  rw [relSign_eq_sign_compMatrix hD hf hg]
  set g : Border U T := ⟨m, n, ψ', Q, M⟩
  -- the solution for a vector is short
  have hcol : ∀ j : Fin m, ∀ i : Fin m,
      |(Border.solve D (U0 : Set U) ψ' Q M (ψ j - ψ' j, 0)).2 i| < δ := fun j i => by
    obtain ⟨hu, e⟩ := R.bordered_solve hR (b := g) hg hℓ (T0.sub_mem (hf.1 j) (hg.1 j)) 0
    set z : W × (Fin m → ℝ) :=
      (R.emb ⟨_, hu⟩, (Border.solve D (U0 : Set U) ψ' Q M (ψ j - ψ' j, 0)).2)
    have hz : z = A.symm (R.tgt ⟨ψ j, hf.1 j⟩ - R.tgt ⟨ψ' j, hg.1 j⟩, 0) := by
      rw [A.eq_symm_apply, hA, ← map_sub]
      exact e
    refine lt_of_le_of_lt ((norm_le_pi_norm z.2 i).trans (norm_snd_le z)) ?_
    rw [hz]
    refine ((A.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ)).le_of_opNorm_le
      (hAn.trans (le_abs_self C)) _).trans_lt ?_
    exact hsmall _ (by rw [Prod.norm_def, norm_zero]; exact max_le (hnear j) hδ₀.le)
  have hblock : Border.compMatrix D (U0 : Set U) ψ ψ' Q Q M M = Matrix.fromBlocks
      (Matrix.of fun i j => (1 : Matrix (Fin m) (Fin m) ℝ) i j +
        (Border.solve D (U0 : Set U) ψ' Q M (ψ j - ψ' j, 0)).2 i)
      (Matrix.of fun i k => (Border.solve D (U0 : Set U) ψ' Q M (0, Pi.single k 1)).2 i) 0 1 := by
    ext (i | i) (j | j) <;> simp [Border.compMatrix, Matrix.one_apply]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    hdet _ fun i j => by simpa [add_sub_cancel_left] using hcol j i]
  simp

namespace Patching

variable {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U T U₁ T₁ U₂ T₂ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁] [AddCommGroup U₂] [Module ℝ U₂]
  [AddCommGroup T₂] [Module ℝ T₂] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)}
  {U0₂ : Submodule ℝ U₂} {T0₂ : Submodule ℝ T₂} {Q0₂ : Set (U₂ → ℝ)}

/-- The vectors `Ψ` and forms `ℓG` of the whole almost are the border `g` of the first piece, with
the bounded forms `ℓ`. -/
structure IsBorderBlock (P : Patching X X' W Y Y' E) (R₁ : Realisation U0₁ T0₁ Q0₁ X Y)
    (R : Realisation U0 T0 Q0 W E) {m n : ℕ} (ψ : Fin m → T₁) (ℓ : Fin n → X →L[ℝ] ℝ)
    (Ψ : Fin m → T) (QG : U → Fin n → ℝ) (ℓG : Fin n → W →L[ℝ] ℝ) (δ : ℝ) : Prop where
  mem : ∀ j, ψ j ∈ T0₁
  mem_whole : ∀ j, Ψ j ∈ T0
  mem_forms : ∀ i, (fun u => QG u i) ∈ Q0
  forms_eq : ∀ i, ∀ u : U0, QG u i = ℓG i (R.emb u)
  block : P.IsBlock (fun j => R₁.tgt ⟨ψ j, mem j⟩) ℓ (fun j => R.tgt ⟨Ψ j, mem_whole j⟩) ℓG δ

variable (R₁ : Realisation U0₁ T0₁ Q0₁ X Y) (R₂ : Realisation U0₂ T0₂ Q0₂ X' Y')
  (R : Realisation U0 T0 Q0 W E)

/-- The forms of a block brought to more equations. -/
def padForms {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}
    (ℓ : Fin n → Z →L[ℝ] ℝ) (ν : ℕ) (i : Fin ν) : Z →L[ℝ] ℝ :=
  if h : (i : ℕ) < n then ℓ ⟨i, h⟩ else 0

variable {R₁ R₂ R}

/-- A block brought to a larger level is a block. -/
theorem IsBorderBlock.pad {P : Patching X X' W Y Y' E} (hQ0 : (fun _ => (0 : ℝ)) ∈ Q0)
    {g : Border U₁ T₁} {ℓ : Fin g.n → X →L[ℝ] ℝ} {Ψ : Fin g.m → T} {QG : U → Fin g.n → ℝ}
    {ℓG : Fin g.n → W →L[ℝ] ℝ} {δ : ℝ} (h : P.IsBorderBlock R₁ R g.ψ ℓ Ψ QG ℓG δ) (hδ : 0 ≤ δ)
    (μ ν : ℕ) :
    P.IsBorderBlock R₁ R (g.padψ μ) (padForms ℓ ν)
      (Border.padψ (⟨g.m, g.n, Ψ, QG, g.M⟩ : Border U T) μ)
      (Border.padQ (⟨g.m, g.n, Ψ, QG, g.M⟩ : Border U T) ν) (padForms ℓG ν) δ := by
  have hmem : ∀ j, g.padψ μ j ∈ T0₁ := fun j => by
    unfold Border.padψ; split
    exacts [h.mem _, T0₁.zero_mem]
  have hmem' : ∀ j, Border.padψ (⟨g.m, g.n, Ψ, QG, g.M⟩ : Border U T) μ j ∈ T0 := fun j => by
    unfold Border.padψ; split
    exacts [h.mem_whole _, T0.zero_mem]
  have e₁ : ∀ j, R₁.tgt ⟨_, hmem j⟩ =
      if hj : (j : ℕ) < g.m then R₁.tgt ⟨g.ψ ⟨j, hj⟩, h.mem _⟩ else 0 := fun j => by
    split
    · next hj => exact congrArg R₁.tgt (Subtype.ext (dif_pos hj))
    · next hj => exact (congrArg R₁.tgt (Subtype.ext (dif_neg hj))).trans (map_zero _)
  have e₂ : ∀ j, R.tgt ⟨_, hmem' j⟩ =
      if hj : (j : ℕ) < g.m then R.tgt ⟨Ψ ⟨j, hj⟩, h.mem_whole _⟩ else 0 := fun j => by
    split
    · next hj => exact congrArg R.tgt (Subtype.ext (dif_pos hj))
    · next hj => exact (congrArg R.tgt (Subtype.ext (dif_neg hj))).trans (map_zero _)
  refine ⟨hmem, hmem', fun i => ?_, fun i u => ?_, ⟨fun j => ?_, fun j => ?_, fun j => ?_,
    fun i x => ?_, fun i x => ?_, fun i w => ?_⟩⟩
  · by_cases hi : (i : ℕ) < g.n
    · simpa [Border.padQ, Border.Q, hi] using h.mem_forms ⟨i, hi⟩
    · simpa [Border.padQ, hi] using hQ0
  · by_cases hi : (i : ℕ) < g.n
    · simpa [Border.padQ, Border.Q, padForms, hi] using h.forms_eq ⟨i, hi⟩ u
    · simp [Border.padQ, padForms, hi]
  · simp only [e₁, e₂]; split
    · exact h.block.vec_cut _
    · simpa using hδ
  · simp only [e₁, e₂]; split
    · exact h.block.vec_res _
    · simpa using hδ
  · simp only [e₂]; split
    · exact h.block.vec_other _
    · simpa using hδ
  · simp only [padForms]; split
    · exact h.block.form_cut _ x
    · rfl
  · simp only [padForms]; split
    · exact h.block.form_other _ x
    · rfl
  · simp only [padForms]; split
    · exact h.block.form_res _ w
    · rfl

/-- The forms of a padded border are the padded forms. -/
theorem padQ_eq_padForms {g : Border U₁ T₁} {ℓ : Fin g.n → X →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ u : U0₁, g.Q u i = ℓ i (R₁.emb u)) (ν : ℕ) (i : Fin ν) (u : U0₁) :
    g.padQ ν u i = padForms ℓ ν i (R₁.emb u) := by
  by_cases hi : (i : ℕ) < g.n
  · simpa [Border.padQ, padForms, hi] using hℓ ⟨i, hi⟩ u
  · simp [Border.padQ, padForms, hi]

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace W] [CompleteSpace E]

/-- **The minor of one block.** When the patching is fine, the minor of two borders of one block,
followed by a framed block of the other piece, has the sign of their comparison matrix on the
piece. -/
theorem exists_sign_det_appendMinor {D₁ : U₁ → T₁} {L₁ : X →L[ℝ] Y} (hR₁ : R₁.Realises D₁ L₁)
    (hL₁ : L₁.IsFredholm) {μ ν : ℕ} {ψ ψ' : Fin μ → T₁} {Q Q' : U₁ → Fin ν → ℝ}
    {M M' : Matrix (Fin ν) (Fin μ) ℝ} {ℓ ℓ' : Fin ν → X →L[ℝ] ℝ}
    (hf : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U₁ T₁) D₁ U0₁ T0₁ Q0₁)
    (hg : Border.IsFraming (⟨μ, ν, ψ', Q', M'⟩ : Border U₁ T₁) D₁ U0₁ T0₁ Q0₁)
    (hℓ : ∀ i, ∀ u : U0₁, Q u i = ℓ i (R₁.emb u))
    (hℓ' : ∀ i, ∀ u : U0₁, Q' u i = ℓ' i (R₁.emb u))
    (c M₀ : ℝ) {m₂ n₂ : ℕ} (ℓ₂ : Fin n₂ → X' →L[ℝ] ℝ) :
    ∃ η₀ > 0, ∀ (P : Patching X X' W Y Y' E) (D : U → T) (L : W →L[ℝ] E) (L₂ : X' →L[ℝ] Y')
      (η δ : ℝ), R.Realises D L → L.IsFredholm → P.IsPatched L L₁ L₂ c η → 0 ≤ η → η ≤ η₀ →
      0 ≤ δ → δ ≤ η₀ →
      ∀ (Ψ Ψ' : Fin μ → T) (QG QG' : U → Fin ν → ℝ) (ℓG ℓG' : Fin ν → W →L[ℝ] ℝ),
      P.IsBorderBlock R₁ R ψ ℓ Ψ QG ℓG δ → P.IsBorderBlock R₁ R ψ' ℓ' Ψ' QG' ℓG' δ →
      ∀ (ψ₂ : Fin m₂ → T₂) (M₂ : Matrix (Fin n₂) (Fin m₂) ℝ) (Ψ₂ : Fin m₂ → T)
        (Q₂ : U → Fin n₂ → ℝ) (ℓG₂ : Fin n₂ → W →L[ℝ] ℝ)
        (hb₂ : P.swap.IsBorderBlock R₂ R ψ₂ ℓ₂ Ψ₂ Q₂ ℓG₂ δ)
        (a₂ : (X' × (Fin m₂ → ℝ)) ≃L[ℝ] Y' × (Fin n₂ → ℝ)),
      (∀ x, a₂ x = bordered L₂ (fun j => R₂.tgt ⟨ψ₂ j, hb₂.mem j⟩) ℓ₂ M₂ x) →
      ‖(a₂.symm : Y' × (Fin n₂ → ℝ) →L[ℝ] X' × (Fin m₂ → ℝ))‖ ≤ M₀ →
      SignType.sign (appendMinor D (U0 : Set U) Ψ Ψ' QG QG' M M'
          (⟨m₂, n₂, Ψ₂, Q₂, M₂⟩ : Border U T)).det =
        SignType.sign (Border.compMatrix D₁ (U0₁ : Set U₁) ψ ψ' Q Q' M M').det := by
  have hD₁ := hR₁.isLinearMap
  set A₀ := Border.compMatrix D₁ (U0₁ : Set U₁) ψ ψ' Q Q' M M' with hA₀
  have hU : ∀ {b : Border U₁ T₁}, b.IsFraming D₁ U0₁ T0₁ Q0₁ →
      Border.IsUniquelySolvable D₁ U0₁ T0₁ b.ψ b.Q b.M := fun h =>
    ⟨h.1, ⟨fun u v => h.2.2.1 u u.2 v v.2, fun c u => h.2.2.2.1 c u u.2⟩, h.2.2.2.2⟩
  obtain ⟨δA, hδA, hdet⟩ := exists_sign_det_eq (A₀ := A₀)
    ((hU hf).det_compMatrix_ne_zero hD₁ (hU hg))
  obtain ⟨a, ha⟩ := exists_equiv_of_isFraming R₁ hR₁ hL₁ hg hℓ'
  set M₁ := max M₀ ‖(a.symm : Y × (Fin ν → ℝ) →L[ℝ] X × (Fin μ → ℝ))‖
  obtain ⟨Φ, hΦl, hΦr⟩ := exists_rows ℓ ℓ' (M - M')
  set B := ∑ l, ‖Φ l‖
  set data : Fin μ ⊕ Fin ν → T₁ × (Fin ν → ℝ) := Sum.elim
    (fun j => (ψ j - ψ' j, 0)) fun i => (0, Pi.single i 1) with hdata
  have hdata1 : ∀ k, (data k).1 ∈ T0₁ := by
    rintro (j | i)
    exacts [T0₁.sub_mem (hf.1 j) (hg.1 j), T0₁.zero_mem]
  choose hu₀ hB₀ using fun k => R₁.bordered_solve hR₁ (b := ⟨μ, ν, ψ', Q', M'⟩) hg hℓ' (hdata1 k)
    (data k).2
  set z : Fin μ ⊕ Fin ν → X × (Fin μ → ℝ) := fun k =>
    (R₁.emb ⟨_, hu₀ k⟩, (Border.solve D₁ (U0₁ : Set U₁) ψ' Q' M' (data k)).2)
  set N := ∑ k, ‖z k‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun l _ => norm_nonneg _
  have hN : 0 ≤ N := Finset.sum_nonneg fun l _ => norm_nonneg _
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (le_max_right _ _)
  obtain ⟨η₁, hη₁, hs₁⟩ := exists_pos_forall_mul_lt
    (K := B * |c| * (4 * |c| * |c| * M₁ * ((1 + μ) * N + 2))) (by positivity) hδA
  obtain ⟨η₂, hη₂, hs₂⟩ := exists_pos_forall_mul_lt
    (K := 2 * |c| * M₁ * (1 + μ + m₂)) (by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun P D L L₂ η δ hR hL hP hη hη' hδ hδ' Ψ Ψ' QG QG' ℓG ℓG'
    hb hb' ψ₂ M₂ Ψ₂ Q₂ ℓG₂ hb₂ a₂ ha₂ ha₂n => ?_⟩
  have hc : 0 ≤ c := zero_le_one.trans hP.one_le
  rw [abs_of_nonneg hc] at hs₁ hs₂
  set g : Border U T := ⟨μ, ν, Ψ', QG', M'⟩ with hgdef
  set c₂ : Border U T := ⟨m₂, n₂, Ψ₂, Q₂, M₂⟩ with hc₂def
  have hM : ∀ p p', (g.append c₂).M *ᵥ Fin.append p p' = Fin.append (M' *ᵥ p) (M₂ *ᵥ p') :=
    fun p p' => by obtain ⟨_, _, h⟩ := append_mulVec g c₂ p p'; exact h
  have hsmall : 2 * c * M₁ * (η + ((μ : ℝ) + m₂) * δ) ≤ 1 / 2 := by
    refine le_trans ?_ (hs₂ (max η δ) (max_le (hη'.trans (min_le_right _ _))
      (hδ'.trans (min_le_right _ _)))).le
    rw [show 2 * c * M₁ * (1 + (μ : ℝ) + m₂) * max η δ =
      2 * c * M₁ * (max η δ + ((μ : ℝ) + m₂) * max η δ) by ring]
    gcongr
    exacts [le_max_left _ _, le_max_right _ _]
  obtain ⟨A, hA, hAn⟩ := exists_inverse (MG := (g.append c₂).M) hP hb'.block hb₂.block hM a a₂ ha
    ha₂ (le_max_right M₀ _) (ha₂n.trans (le_max_left _ _)) hη hδ hsmall
  have hG : (g.append c₂).IsFraming D U0 T0 Q0 :=
    isFraming_append R hR hL hP g c₂ hb'.mem_whole hb₂.mem_whole hb'.mem_forms hb₂.mem_forms
      hb'.forms_eq hb₂.forms_eq hb'.block hb₂.block a a₂ ha ha₂ (le_max_right M₀ _)
      (ha₂n.trans (le_max_left _ _)) hη hδ hsmall
  refine hdet _ fun l k => ?_
  -- the solution of the whole
  set dataG : T × (Fin (ν + n₂) → ℝ) := (Sum.elim (fun j => Ψ j - Ψ' j) (fun _ => 0) k,
    Fin.append (Sum.elim (fun _ => 0) (fun i => Pi.single i (1 : ℝ)) k) (0 : Fin n₂ → ℝ))
  have hdataG : dataG.1 ∈ T0 := by
    rcases k with j | i
    exacts [T0.sub_mem (hb.mem_whole j) (hb'.mem_whole j), T0.zero_mem]
  have hℓA : ∀ i, ∀ u : U0, (g.append c₂).Q u i = Fin.append ℓG' ℓG₂ i (R.emb u) := fun i u => by
    show Fin.append (QG' (u : U)) (Q₂ (u : U)) i = _
    induction i using Fin.addCases with
    | left i => simpa using hb'.forms_eq i u
    | right i => simpa using hb₂.forms_eq i u
  obtain ⟨hxu, hxe⟩ := R.bordered_solve hR hG hℓA hdataG dataG.2
  set x := Border.solve D (U0 : Set U) (g.append c₂).ψ (g.append c₂).Q (g.append c₂).M dataG
  set Z : W × (Fin (μ + m₂) → ℝ) := (R.emb ⟨x.1, hxu⟩, x.2)
  set Y₀ : W × (Fin (μ + m₂) → ℝ) := (P.cutW (z k).1, Fin.append (z k).2 0)
  have hZ : A Z = (R.tgt ⟨dataG.1, hdataG⟩, dataG.2) := by
    rw [hA]
    refine Eq.trans (congrArg (fun e => bordered L e (Fin.append ℓG' ℓG₂) (g.append c₂).M Z)
      (funext fun j => ?_)) hxe
    show _ = R.tgt ⟨Fin.append Ψ' Ψ₂ j, _⟩
    induction j using Fin.addCases <;> simp
  have hzk : bordered L₁ (fun j => R₁.tgt ⟨ψ' j, hg.1 j⟩) ℓ' M' (z k) =
      (R₁.tgt ⟨(data k).1, hdata1 k⟩, (data k).2) := hB₀ k
  have hest : ‖A Y₀ - (P.cutE (R₁.tgt ⟨(data k).1, hdata1 k⟩), Fin.append (data k).2 0)‖ ≤
      (η + μ * δ) * N := by
    rw [hA]
    have h := norm_bordered_cut_sub_le hP hb'.block hb₂.block hM (z k)
    rw [show bordered L₁ (fun j => R₁.tgt ⟨ψ' j, hb'.mem j⟩) ℓ' M' (z k) =
      (R₁.tgt ⟨(data k).1, hdata1 k⟩, (data k).2) from hzk] at h
    refine h.trans ?_
    have hk : ‖z k‖ ≤ N :=
      Finset.single_le_sum (f := fun k => ‖z k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hk) hη)
      (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hk) (by positivity))
  have htail : ‖(P.cutE (R₁.tgt ⟨(data k).1, hdata1 k⟩),
      Fin.append (data k).2 (0 : Fin n₂ → ℝ)) - A Z‖ ≤ 2 * δ := by
    rw [hZ, Prod.mk_sub_mk, Prod.norm_def]
    refine max_le ?_ (le_of_eq_of_le (norm_eq_zero.2 ?_) (by linarith))
    · rcases k with j | i
      · show ‖P.cutE (R₁.tgt ⟨ψ j - ψ' j, _⟩) - R.tgt ⟨Ψ j - Ψ' j, _⟩‖ ≤ _
        show ‖P.cutE (R₁.tgt (⟨ψ j, hb.mem j⟩ - ⟨ψ' j, hb'.mem j⟩)) -
          R.tgt (⟨Ψ j, hb.mem_whole j⟩ - ⟨Ψ' j, hb'.mem_whole j⟩)‖ ≤ _
        rw [map_sub, map_sub, map_sub, sub_sub_sub_comm]
        exact (norm_sub_le _ _).trans (by
          rw [norm_sub_rev, norm_sub_rev (P.cutE _) (R.tgt ⟨Ψ' j, _⟩)]
          linarith [hb.block.vec_cut j, hb'.block.vec_cut j])
      · show ‖P.cutE (R₁.tgt ⟨0, _⟩) - R.tgt ⟨0, _⟩‖ ≤ _
        show ‖P.cutE (R₁.tgt 0) - R.tgt 0‖ ≤ _
        simpa using mul_nonneg zero_le_two hδ
    · rcases k with j | i <;> exact sub_self _
  have hXY : ‖Z - Y₀‖ ≤ 4 * c * c * M₁ * ((η + μ * δ) * N + 2 * δ) :=
    norm_sub_le_of_inverse_bound A (by positivity)
      (fun y => ContinuousLinearMap.le_of_opNorm_le _ hAn y) hest htail
  -- reading the row
  set read : W × (Fin (μ + m₂) → ℝ) → X × (Fin μ → ℝ) := fun v =>
    (P.resW v.1, fun j => v.2 (Fin.castAdd m₂ j))
  have hread : ‖read Z - read Y₀‖ ≤ c * ‖Z - Y₀‖ := by
    refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
    · show ‖P.resW Z.1 - P.resW Y₀.1‖ ≤ _
      rw [← map_sub]
      exact (P.resW.le_of_opNorm_le hP.resW_le.1 _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (Z - Y₀)) hc)
    · refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_).trans
        (le_mul_of_one_le_left (norm_nonneg _) hP.one_le)
      exact (norm_le_pi_norm (Z - Y₀).2 (Fin.castAdd m₂ j)).trans (norm_snd_le _)
  have hY : Φ l (read Y₀) = Φ l (z k) := by
    rcases l with j | i
    · simp [read, Y₀, hΦl]
    · simp only [read, Y₀, hΦr, ← hb.block.form_res, ← hb'.block.form_res, hb.block.form_cut,
        hb'.block.form_cut, Fin.append_left]
  have hentry : appendMinor D (U0 : Set U) Ψ Ψ' QG QG' M M' c₂ l k =
      (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k + Φ l (read Z) := by
    refine (appendMinor_apply D (U0 : Set U) Ψ Ψ' QG QG' M M' c₂ l k (x := x) rfl).trans
      (congrArg (_ + ·) ?_)
    rcases l with j | i
    · exact (hΦl j (read Z)).symm
    · refine Eq.trans ?_ (hΦr i _).symm
      simp only [read, Z, ← hb.block.form_res, ← hb'.block.form_res, Sum.elim_inr, Pi.add_apply,
        Pi.sub_apply, hb.forms_eq i ⟨x.1, hxu⟩, hb'.forms_eq i ⟨x.1, hxu⟩]
      rfl
  have hcomp : A₀ l k = (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k + Φ l (z k) := by
    have hs : Sum.elim (Border.solve D₁ (U0₁ : Set U₁) ψ' Q' M' (data k)).2
        (Q (Border.solve D₁ (U0₁ : Set U₁) ψ' Q' M' (data k)).1 -
          Q' (Border.solve D₁ (U0₁ : Set U₁) ψ' Q' M' (data k)).1 +
          (M - M').mulVec (Border.solve D₁ (U0₁ : Set U₁) ψ' Q' M' (data k)).2) l = Φ l (z k) := by
      rcases l with j | i
      · exact (hΦl j (z k)).symm
      · refine Eq.trans ?_ (hΦr i (z k)).symm
        exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (hℓ i ⟨_, hu₀ k⟩) (hℓ' i ⟨_, hu₀ k⟩)) rfl
    rw [← hs]
    rfl
  rw [hentry, hcomp, add_sub_add_left_eq_sub, ← hY, ← map_sub, ← Real.norm_eq_abs]
  have hmax : (η + μ * δ) * N + 2 * δ ≤ ((1 + μ) * N + 2) * max η δ := by
    have h1 : (η + μ * δ) * N ≤ ((1 + μ) * max η δ) * N := mul_le_mul_of_nonneg_right (by
      nlinarith [le_max_left η δ, le_max_right η δ, (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)]) hN
    nlinarith [le_max_right η δ]
  refine lt_of_le_of_lt ?_ (hs₁ (max η δ) (max_le (hη'.trans (min_le_left _ _))
    (hδ'.trans (min_le_left _ _))))
  calc ‖Φ l (read Z - read Y₀)‖ ≤ ‖Φ l‖ * ‖read Z - read Y₀‖ := (Φ l).le_opNorm _
    _ ≤ B * (c * (4 * c * c * M₁ * (((1 + μ) * N + 2) * max η δ))) :=
        mul_le_mul (Finset.single_le_sum (f := fun l => ‖Φ l‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ l)) (hread.trans (mul_le_mul_of_nonneg_left (hXY.trans
            (mul_le_mul_of_nonneg_left hmax (by positivity))) hc)) (norm_nonneg _) hB
    _ = _ := by ring

variable [CompleteSpace X'] [CompleteSpace Y']

/-- **The relative sign of patched borders.** For fine patchings two patched pairs of framings
have the product of the relative signs on the pieces and the sign of reordering as relative
sign. -/
theorem exists_relSign_append (hQ0 : (fun _ => (0 : ℝ)) ∈ Q0)
    (hQ0₁ : (fun _ => (0 : ℝ)) ∈ Q0₁) (hQ0₂ : (fun _ => (0 : ℝ)) ∈ Q0₂)
    {D₁ : U₁ → T₁} {L₁ : X →L[ℝ] Y} (hR₁ : R₁.Realises D₁ L₁) (hL₁ : L₁.IsFredholm)
    {D₂ : U₂ → T₂} {L₂ : X' →L[ℝ] Y'} (hR₂ : R₂.Realises D₂ L₂) (hL₂ : L₂.IsFredholm)
    {f g : Border U₁ T₁} {f' g' : Border U₂ T₂}
    (hf : f.IsFraming D₁ U0₁ T0₁ Q0₁) (hg : g.IsFraming D₁ U0₁ T0₁ Q0₁)
    (hf' : f'.IsFraming D₂ U0₂ T0₂ Q0₂) (hg' : g'.IsFraming D₂ U0₂ T0₂ Q0₂)
    {ℓf : Fin f.n → X →L[ℝ] ℝ} {ℓg : Fin g.n → X →L[ℝ] ℝ}
    {ℓf' : Fin f'.n → X' →L[ℝ] ℝ} {ℓg' : Fin g'.n → X' →L[ℝ] ℝ}
    (hℓf : ∀ i, ∀ u : U0₁, f.Q u i = ℓf i (R₁.emb u))
    (hℓg : ∀ i, ∀ u : U0₁, g.Q u i = ℓg i (R₁.emb u))
    (hℓf' : ∀ i, ∀ u : U0₂, f'.Q u i = ℓf' i (R₂.emb u))
    (hℓg' : ∀ i, ∀ u : U0₂, g'.Q u i = ℓg' i (R₂.emb u)) (c : ℝ) :
    ∃ η₀ > 0, ∀ (P : Patching X X' W Y Y' E) (D : U → T) (L : W →L[ℝ] E) (η δ : ℝ),
      R.Realises D L → L.IsFredholm → P.IsPatched L L₁ L₂ c η → 0 ≤ η → η ≤ η₀ → 0 ≤ δ → δ ≤ η₀ →
      ∀ (Ψf : Fin f.m → T) (Qf : U → Fin f.n → ℝ) (ℓGf : Fin f.n → W →L[ℝ] ℝ)
        (Ψg : Fin g.m → T) (Qg : U → Fin g.n → ℝ) (ℓGg : Fin g.n → W →L[ℝ] ℝ)
        (Ψf' : Fin f'.m → T) (Qf' : U → Fin f'.n → ℝ) (ℓGf' : Fin f'.n → W →L[ℝ] ℝ)
        (Ψg' : Fin g'.m → T) (Qg' : U → Fin g'.n → ℝ) (ℓGg' : Fin g'.n → W →L[ℝ] ℝ),
      P.IsBorderBlock R₁ R f.ψ ℓf Ψf Qf ℓGf δ → P.IsBorderBlock R₁ R g.ψ ℓg Ψg Qg ℓGg δ →
      P.swap.IsBorderBlock R₂ R f'.ψ ℓf' Ψf' Qf' ℓGf' δ →
      P.swap.IsBorderBlock R₂ R g'.ψ ℓg' Ψg' Qg' ℓGg' δ →
      relSign D (U0 : Set U) T0 Q0
          (Border.append (⟨f.m, f.n, Ψf, Qf, f.M⟩ : Border U T) ⟨f'.m, f'.n, Ψf', Qf', f'.M⟩)
          (Border.append (⟨g.m, g.n, Ψg, Qg, g.M⟩ : Border U T) ⟨g'.m, g'.n, Ψg', Qg', g'.M⟩) =
        (-1) ^ ((f.m + g.m) * (f'.m + f'.n)) * relSign D₁ (U0₁ : Set U₁) T0₁ Q0₁ f g *
          relSign D₂ (U0₂ : Set U₂) T0₂ Q0₂ f' g' := by
  obtain ⟨af, haf⟩ := exists_equiv_of_isFraming R₁ hR₁ hL₁ hf hℓf
  obtain ⟨ag, hag⟩ := exists_equiv_of_isFraming R₁ hR₁ hL₁ hg hℓg
  obtain ⟨af', haf'⟩ := exists_equiv_of_isFraming R₂ hR₂ hL₂ hf' hℓf'
  obtain ⟨ag', hag'⟩ := exists_equiv_of_isFraming R₂ hR₂ hL₂ hg' hℓg'
  set M₀ := ‖(af.symm : Y × (Fin f.n → ℝ) →L[ℝ] X × (Fin f.m → ℝ))‖ +
    ‖(ag.symm : Y × (Fin g.n → ℝ) →L[ℝ] X × (Fin g.m → ℝ))‖ +
    ‖(af'.symm : Y' × (Fin f'.n → ℝ) →L[ℝ] X' × (Fin f'.m → ℝ))‖ +
    ‖(ag'.symm : Y' × (Fin g'.n → ℝ) →L[ℝ] X' × (Fin g'.m → ℝ))‖
  have hi : f.n + g.m = g.n + f.m := Border.IsFraming.index_eq hR₁.isLinearMap hf hg
  have hi' : f'.n + g'.m = g'.n + f'.m := Border.IsFraming.index_eq hR₂.isLinearMap hf' hg'
  have hpad : ∀ {b : Border U₁ T₁}, b.IsFraming D₁ U0₁ T0₁ Q0₁ → ∀ {μ ν a : ℕ}, μ = b.m + a →
      ν = b.n + a → Border.IsFraming (⟨μ, ν, b.padψ μ, b.padQ ν, b.padM μ ν⟩ : Border U₁ T₁)
        D₁ U0₁ T0₁ Q0₁ := fun {_} hb {μ ν a} hμ hν =>
    stabilise_eq_pad' _ hμ hν ▸ isFraming_stabilise hQ0₁ hb a
  have hpad' : ∀ {b : Border U₂ T₂}, b.IsFraming D₂ U0₂ T0₂ Q0₂ → ∀ {μ ν a : ℕ}, μ = b.m + a →
      ν = b.n + a → Border.IsFraming (⟨μ, ν, b.padψ μ, b.padQ ν, b.padM μ ν⟩ : Border U₂ T₂)
        D₂ U0₂ T0₂ Q0₂ := fun {_} hb {μ ν a} hμ hν =>
    stabilise_eq_pad' _ hμ hν ▸ isFraming_stabilise hQ0₂ hb a
  obtain ⟨η₁, hη₁, h₁⟩ := exists_sign_det_appendMinor (R₂ := R₂) (R := R) hR₁ hL₁
    (hpad hf (μ := f.m + g.m) (ν := f.n + g.m) (a := g.m) rfl rfl)
    (hpad hg (a := f.m) (add_comm _ _) hi) (padQ_eq_padForms hℓf _) (padQ_eq_padForms hℓg _) c M₀
    (m₂ := f'.m) ℓf'
  obtain ⟨η₂, hη₂, h₂⟩ := exists_sign_det_appendMinor (X := X') (Y := Y') (X' := X) (Y' := Y)
    (R₂ := R₁) (R := R) hR₂ hL₂
    (hpad' hf' (μ := f'.m + g'.m) (ν := f'.n + g'.m) (a := g'.m) rfl rfl)
    (hpad' hg' (a := f'.m) (add_comm _ _) hi') (padQ_eq_padForms hℓf' _)
    (padQ_eq_padForms hℓg' _) c M₀ (m₂ := g.m) ℓg
  obtain ⟨η₃, hη₃, h₃⟩ := exists_pos_forall_mul_lt
    (K := 2 * |c| * M₀ * (1 + f.m + g.m + f'.m + g'.m)) (by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), fun P D L η δ hR hL hP hη hη' hδ hδ'
    Ψf Qf ℓGf Ψg Qg ℓGg Ψf' Qf' ℓGf' Ψg' Qg' ℓGg' bf bg bf' bg' => ?_⟩
  simp only [le_min_iff] at hη' hδ'
  rw [abs_of_nonneg (zero_le_one.trans hP.one_le)] at h₃
  have hc : 0 ≤ c := zero_le_one.trans hP.one_le
  have hsmall : ∀ m m' : ℕ, (m : ℝ) + m' ≤ f.m + g.m + f'.m + g'.m →
      2 * c * M₀ * (η + ((m : ℝ) + m') * δ) ≤ 1 / 2 := fun m m' hm => by
    refine le_trans ?_ (h₃ (max η δ) (max_le hη'.2.2 hδ'.2.2)).le
    rw [show 2 * c * M₀ * (1 + (f.m : ℝ) + g.m + f'.m + g'.m) * max η δ =
      2 * c * M₀ * (max η δ + ((f.m : ℝ) + g.m + f'.m + g'.m) * max η δ) by ring]
    gcongr
    exacts [le_max_left _ _, le_max_right _ _]
  have n1 : ‖(af.symm : Y × (Fin f.n → ℝ) →L[ℝ] X × (Fin f.m → ℝ))‖ ≤ M₀ := le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
    (norm_nonneg _)
  have n2 : ‖(ag.symm : Y × (Fin g.n → ℝ) →L[ℝ] X × (Fin g.m → ℝ))‖ ≤ M₀ := le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
    (norm_nonneg _)
  have n3 : ‖(af'.symm : Y' × (Fin f'.n → ℝ) →L[ℝ] X' × (Fin f'.m → ℝ))‖ ≤ M₀ :=
    le_add_of_le_of_nonneg
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  have n4 : ‖(ag'.symm : Y' × (Fin g'.n → ℝ) →L[ℝ] X' × (Fin g'.m → ℝ))‖ ≤ M₀ :=
    le_add_of_nonneg_left
    (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  set F : Border U T := ⟨f.m, f.n, Ψf, Qf, f.M⟩
  set G : Border U T := ⟨g.m, g.n, Ψg, Qg, g.M⟩
  set F' : Border U T := ⟨f'.m, f'.n, Ψf', Qf', f'.M⟩
  set G' : Border U T := ⟨g'.m, g'.n, Ψg', Qg', g'.M⟩
  have hFF : (F.append F').IsFraming D U0 T0 Q0 := isFraming_append R hR hL hP F F' bf.mem_whole
    bf'.mem_whole bf.mem_forms bf'.mem_forms bf.forms_eq bf'.forms_eq bf.block bf'.block af af'
    haf haf' n1 n3 hη hδ (hsmall f.m f'.m (by linarith [(Nat.cast_nonneg g.m : (0 : ℝ) ≤ g.m),
      (Nat.cast_nonneg g'.m : (0 : ℝ) ≤ g'.m)]))
  have hGF : (G.append F').IsFraming D U0 T0 Q0 := isFraming_append R hR hL hP G F' bg.mem_whole
    bf'.mem_whole bg.mem_forms bf'.mem_forms bg.forms_eq bf'.forms_eq bg.block bf'.block ag af'
    hag haf' n2 n3 hη hδ (hsmall g.m f'.m (by linarith [(Nat.cast_nonneg f.m : (0 : ℝ) ≤ f.m),
      (Nat.cast_nonneg g'.m : (0 : ℝ) ≤ g'.m)]))
  have hGG : (G.append G').IsFraming D U0 T0 Q0 := isFraming_append R hR hL hP G G' bg.mem_whole
    bg'.mem_whole bg.mem_forms bg'.mem_forms bg.forms_eq bg'.forms_eq bg.block bg'.block ag ag'
    hag hag' n2 n4 hη hδ (hsmall g.m g'.m (by linarith [(Nat.cast_nonneg f.m : (0 : ℝ) ≤ f.m),
      (Nat.cast_nonneg f'.m : (0 : ℝ) ≤ f'.m)]))
  have hD := hR.isLinearMap
  have first : relSign D (U0 : Set U) T0 Q0 (F.append F') (G.append F') =
      (-1) ^ ((f.m + g.m) * (f'.m + f'.n)) * relSign D₁ (U0₁ : Set U₁) T0₁ Q0₁ f g := by
    have key := h₁ P D L L₂ η δ hR hL hP hη hη'.1 hδ hδ'.1 _ _ _ _ _ _
      (bf.pad hQ0 hδ (f.m + g.m) (f.n + g.m)) (bg.pad hQ0 hδ (f.m + g.m) (f.n + g.m))
      f'.ψ f'.M Ψf' Qf' ℓGf' bf' af' haf' n3
    rw [relSign_append_eq_minor hD hQ0 hFF hGF (μ := f.m + g.m) (ν := f.n + g.m) (a := g.m)
      (b := f.m) rfl rfl (add_comm _ _) hi,
      relSign_eq hR₁.isLinearMap hf hg (a := g.m) (b := f.m) rfl rfl (add_comm _ _) hi, ← key,
      add_comm g.m f.m]
    rfl
  have second : relSign D (U0 : Set U) T0 Q0 (G.append F') (G.append G') =
      relSign D₂ (U0₂ : Set U₂) T0₂ Q0₂ f' g' := by
    have key := h₂ P.swap D L L₁ η δ hR hL hP.swap hη hη'.2.1 hδ hδ'.2.1 _ _ _ _ _ _
      (bf'.pad hQ0 hδ (f'.m + g'.m) (f'.n + g'.m)) (bg'.pad hQ0 hδ (f'.m + g'.m) (f'.n + g'.m))
      g.ψ g.M Ψg Qg ℓGg bg ag hag n2
    rw [relSign_append_left_eq_minor hD hQ0 hGF hGG (μ := f'.m + g'.m) (ν := f'.n + g'.m)
      (a := g'.m) (b := f'.m) rfl rfl (add_comm _ _) hi',
      relSign_eq hR₂.isLinearMap hf' hg' (a := g'.m) (b := f'.m) rfl rfl (add_comm _ _) hi', ← key]
    rfl
  rw [← relSign_trans hD hFF hGF hGG, first, second]

end Patching

end FarFloer.Signs
