/-
Transport of glued borders along glued fields at an outer end of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Transport
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceGluing
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldMap

/-!
# Transport along glued fields at an outer end

A path of Fredholm fields on the triangle and one on the strip, agreeing with a path of glued
fields where they are seen, give for long necks a transport of the appended borders: the borders of
the triangle stay and those of the strip are read at the end.

## Main definitions

* `FarFloer.Signs.spacedFieldMap`: the operator of two fields on the strip without punctures.
* `FarFloer.Signs.sidePatching`: the patching at an outer end, for all lengths.

## Main results

* `FarFloer.Signs.isLifting_sidePatching`: the liftings of the two pieces.
* `FarFloer.Signs.exists_transportSign_sideFields`: the transport.
-/

open MeasureTheory Set Filter Topology SingularInstanton
open HeegaardFloer (strip stripTargets stripShift stripForms stripSections StripBorder)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleSections triangleTargets triangleForms)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {σ : ℤˣ}

/-- The operator of two fields on the strip without punctures. -/
def spacedFieldMap (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    StripW d →L[ℝ] StripE d :=
  (stripTargetEquiv (d := d) (p := 4)).toContinuousLinearMap.comp
    ((fieldMap (p := 4) A B).comp (stripEquiv (d := d) (p := 4)).toContinuousLinearMap)

/-- **Fredholm fields on the strip** give realised Fredholm maps with their formula. -/
theorem realises_spacedFieldMap {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsFredholmField 4 two_lt_four four_ne_top A B) :
    (stripSpaces d).Realises (fieldOperator A B) (spacedFieldMap A B) ∧
      (spacedFieldMap A B).IsFredholm ∧ IsLeadMap A B (spacedFieldMap A B) := by
  refine ⟨⟨h.realises.isLinearMap, h.realises.mapsTo, fun u => ?_, fun w f hw => ?_⟩,
    (isFredholm_equiv_comp h.isFredholm (stripEquiv (d := d) (p := 4))
      (stripTargetEquiv (d := d) (p := 4))).1, fun η => ?_⟩
  · show stripTargetEquiv (fieldMap (p := 4) A B (stripEquiv ((stripEquiv (d := d) (p := 4)).symm
      ((stripRealisation two_lt_four four_ne_top).emb u)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, h.realises.comm]
    rfl
  · obtain ⟨u, hu⟩ := h.realises.regular (stripEquiv w) f
      ((stripTargetEquiv (d := d) (p := 4)).injective hw)
    exact ⟨u, (congrArg (stripEquiv (d := d) (p := 4)).symm hu).trans
      (ContinuousLinearEquiv.symm_apply_apply _ w)⟩
  · have e := TR.linOperator_ae_eq (J := A) (A := B) h.continuousOn_lead h.continuousOn_zero
      h.exists_bound (stripEquiv η)
    filter_upwards [coeFn_stripTargetEquiv (fieldMap (p := 4) A B (stripEquiv η)),
      ae_empty_iff.2 e, ae_empty_iff.2 (coeFn_mainPart_empty η)] with x e₁ e₂ e₃
    rw [scale_empty, one_smul, ← e₃]
    exact e₁.trans e₂

/-- The maps of Fredholm fields on the strip depend continuously on the fields. -/
theorem continuousOn_spacedFieldMap {A B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {K : Set ℝ} (h : ∀ τ ∈ K, IsFredholmField 4 two_lt_four four_ne_top (A τ) (B τ))
    (hA : IsSupContinuous A K) (hB : IsSupContinuous B K) :
    ContinuousOn (fun τ => spacedFieldMap (A τ) (B τ)) K :=
  continuousOn_conj_equiv (stripEquiv (d := d) (p := 4)) (stripTargetEquiv (d := d) (p := 4))
    (continuousOn_linOperator_of_isSupContinuous (p := 4) (fun τ hτ => (h τ hτ).continuousOn_lead)
      (fun τ hτ => (h τ hτ).continuousOn_zero) (fun τ hτ => (h τ hτ).exists_bound) hA hB)

variable (d σ) in
/-- The patching at the end `σ` for the neck `T`, that of the length four for shorter necks. -/
def sidePatching (T : ℝ) :
    Patching (TriangleW d) (StripW d) (TriangleW d) (TriangleE d) (StripE d) (TriangleE d) :=
  timePatching d 4 σ (le_max_right T 4)

/-- For long necks it is the patching of that length. -/
theorem sidePatching_eq {T : ℝ} (hT : 4 ≤ T) : sidePatching d σ T = timePatching d 4 σ hT := by
  have key : ∀ (S : ℝ) (hS : 4 ≤ S), S = T → timePatching d 4 σ hS = timePatching d 4 σ hT := by
    rintro S hS rfl
    rfl
  exact key _ (le_max_right T 4) (max_eq_left hT)

/-- **The liftings**: borders of the triangle stay and those of the strip are read at the end. -/
theorem isLifting_sidePatching :
    Patching.IsLifting (fun T _ => sidePatching d σ T) (triangleSpaces d) (triangleSpaces d)
        (fun _ _ => id) (fun _ => id) ∧
      Patching.IsLifting (fun T _ => (sidePatching d σ T).swap) (stripSpaces d) (triangleSpaces d)
        (fun T _ => movedTarget σ T) (fun T => stripShift (-sideShift σ T)) := by
  constructor
  · intro m n ψ Q hψ hQ
    choose ℓ hℓ using fun i => exists_clm_of_triangleForm (hQ i)
    refine ⟨ℓ, fun i u => ((hℓ i _).trans
      (congrArg (fun v => Q v i) (rep_triangleSectionEmb two_lt_four four_ne_top u))).symm,
      fun δ hδ => ?_⟩
    obtain ⟨L, hL⟩ := exists_isBorderBlock_small (M := (0 : Matrix (Fin n) (Fin m) ℝ)) hψ hQ hℓ σ hδ
    filter_upwards [eventually_ge_atTop L, eventually_ge_atTop 4] with T hT hT4
    refine ⟨ℓ, fun _ j => (triangleSpaces d).tgt ⟨ψ j, hψ j⟩, continuousOn_const,
      fun τ _ => ⟨?_, fun j _ => rfl⟩⟩
    simp only [id]
    rw [sidePatching_eq hT4]
    exact hL T hT hT4
  · intro m n ψ Q hψ hQ
    choose x l hx hQl using hQ
    obtain ⟨ℓ, -, hℓ, -⟩ := exists_isBorderBlock_side (p := 4) two_lt_four four_ne_top hψ hx
      (fun i u => congrFun (hQl i) u) one_pos
    refine ⟨ℓ, fun i u => ((hℓ i _).trans (congrArg (fun v => Q v i) (rep_stripSpaces_emb u))).symm,
      fun δ hδ => ?_⟩
    obtain ⟨ℓ', L, hℓ', hL⟩ := exists_isBorderBlock_side (p := 4) two_lt_four four_ne_top hψ hx
      (fun i u => congrFun (hQl i) u) hδ
    obtain rfl : ℓ' = ℓ := funext fun i => ContinuousLinearMap.ext fun w =>
      (hℓ' i w).trans (hℓ i w).symm
    filter_upwards [eventually_ge_atTop L, eventually_ge_atTop 4] with T hT hT4
    obtain ⟨ℓG, -, hb⟩ := hL σ T T hT le_rfl hT4
    refine ⟨ℓG, fun _ j => (triangleSpaces d).tgt ⟨_, hb.mem_whole j⟩, continuousOn_const,
      fun τ _ => ⟨?_, fun j _ => rfl⟩⟩
    show (sidePatching d σ T).swap.IsBorderBlock _ _ _ _ _ _ _ _
    rw [sidePatching_eq hT4]
    exact hb

/-- A border is transported by the identities to itself. -/
theorem transport_id_id (f : StripBorder d) : f.transport id id = f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  rfl

variable {A B A' B' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {AT BT : ℝ → ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {r : ℝ}

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Transport along glued fields.**  Both orders of the appended borders; the glued fields need
to be given only for the lengths seen by the filter. -/
theorem exists_transportSign_sideFields {l : Filter ℝ} (hr : 0 ≤ r)
    (hA : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTriangleField (A τ) (B τ) ∧ (triangleFieldMap d (A τ) (B τ)).IsFredholm)
    (hc : ContinuousOn (fun τ => triangleFieldMap d (A τ) (B τ)) (Icc 0 1))
    (hA' : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholmField 4 two_lt_four four_ne_top (A' τ) (B' τ))
    (hcA' : IsSupContinuous A' (Icc 0 1)) (hcB' : IsSupContinuous B' (Icc 0 1))
    (hbd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ interior strip, ∀ v, ‖A τ x v‖ ≤ r * ‖v‖)
    (hbd' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ strip, ∀ v, ‖A' τ x v‖ ≤ r * ‖v‖)
    (hG : ∀ᶠ T in l, (∀ τ ∈ Icc (0 : ℝ) 1,
        IsTriangleField (AT T τ) (BT T τ) ∧ (triangleFieldMap d (AT T τ) (BT T τ)).IsFredholm) ∧
      ContinuousOn (fun τ => triangleFieldMap d (AT T τ) (BT T τ)) (Icc 0 1))
    (hagree : ∀ᶠ T in l, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ interior strip,
      (((σ : ℤ) : ℝ) * x.2 ≤ 3 * T / 2 → AT T τ x = A τ x ∧ BT T τ x = B τ x) ∧
      (T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 → AT T τ x = A' τ (moveTime (sideShift σ T) x) ∧
        BT T τ x = B' τ (moveTime (sideShift σ T) x)))
    {f b f' b' : StripBorder d}
    (hf : f.IsFraming (triangleFieldOperator (A 0) (B 0)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb : b.IsFraming (triangleFieldOperator (A 1) (B 1)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hf' : f'.IsFraming (fieldOperator (A' 0) (B' 0)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb' : b'.IsFraming (fieldOperator (A' 1) (B' 1)) (stripSections d) (stripTargets d)
      (stripForms d))
    {s s' : ℤ}
    (hs : TransportSign (fun τ => triangleFieldOperator (A τ) (B τ)) (triangleSections d)
      (triangleTargets d) (triangleForms d) f b s)
    (hs' : TransportSign (fun τ => fieldOperator (A' τ) (B' τ)) (stripSections d) (stripTargets d)
      (stripForms d) f' b' s') (hl : l ≤ atTop := by exact le_rfl) :
    ∀ᶠ T in l,
      (TransportSign (fun τ => triangleFieldOperator (AT T τ) (BT T τ)) (triangleSections d)
          (triangleTargets d) (triangleForms d) (f.append (sideBorder σ f' T))
          (b.append (sideBorder σ b' T))
          ((-1) ^ (f.m * (f'.m + f'.n) + b.m * (b'.m + b'.n)) * s * s') ∧
        (f.append (sideBorder σ f' T)).IsFraming (triangleFieldOperator (AT T 0) (BT T 0))
          (triangleSections d) (triangleTargets d) (triangleForms d)) ∧
      TransportSign (fun τ => triangleFieldOperator (AT T τ) (BT T τ)) (triangleSections d)
          (triangleTargets d) (triangleForms d) ((sideBorder σ f' T).append f)
          ((sideBorder σ b' T).append b)
          ((-1) ^ (f'.m * (f.m + f.n) + b'.m * (b.m + b.n)) * s' * s) ∧
        ((sideBorder σ f' T).append f).IsFraming (triangleFieldOperator (AT T 0) (BT T 0))
          (triangleSections d) (triangleTargets d) (triangleForms d) := by
  obtain ⟨c, K, -, hK, hpatch⟩ := exists_isPatched_timePatching_lead d 4 hr
  have hR₁ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (triangleSpaces d).Realises (triangleFieldOperator (A τ) (B τ))
          (triangleFieldMap d (A τ) (B τ)) ∧ (triangleFieldMap d (A τ) (B τ)).IsFredholm :=
    fun τ hτ => ⟨(hA τ hτ).1.realises_triangleFieldMap (hA τ hτ).2, (hA τ hτ).2⟩
  have hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (stripSpaces d).Realises (fieldOperator (A' τ) (B' τ)) (spacedFieldMap (A' τ) (B' τ)) ∧
        (spacedFieldMap (A' τ) (B' τ)).IsFredholm := fun τ hτ =>
    ⟨(realises_spacedFieldMap (hA' τ hτ)).1, (realises_spacedFieldMap (hA' τ hτ)).2.1⟩
  have hc₂ := continuousOn_spacedFieldMap hA' hcA' hcB'
  have hR : ∀ᶠ T in l, (∀ τ ∈ Icc (0 : ℝ) 1,
      (triangleSpaces d).Realises (triangleFieldOperator (AT T τ) (BT T τ))
          (triangleFieldMap d (AT T τ) (BT T τ)) ∧
        (triangleFieldMap d (AT T τ) (BT T τ)).IsFredholm) ∧
      ContinuousOn (fun τ => triangleFieldMap d (AT T τ) (BT T τ)) (Icc 0 1) :=
    hG.mono fun T hT =>
      ⟨fun τ hτ => ⟨(hT.1 τ hτ).1.realises_triangleFieldMap (hT.1 τ hτ).2, (hT.1 τ hτ).2⟩, hT.2⟩
  have hP : ∀ ε > 0, ∀ᶠ T in l, ∀ τ ∈ Icc (0 : ℝ) 1,
      (sidePatching d σ T).IsPatched (triangleFieldMap d (AT T τ) (BT T τ))
        (triangleFieldMap d (A τ) (B τ)) (spacedFieldMap (A' τ) (B' τ)) c ε := by
    intro ε hε
    filter_upwards [hG, hagree, (eventually_ge_atTop (4 : ℝ)).filter_mono hl,
      (eventually_ge_atTop (K / ε)).filter_mono hl]
      with T hT hag hT4 hTK τ hτ
    have hKT : K / T ≤ ε := by
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hε] at hTK
      linarith
    rw [sidePatching_eq hT4]
    refine (hpatch σ T hT4 _ _ _ _ _ _ _ _ _ (fun η => (hT.1 τ hτ).1.coeFn_triangleFieldMap η)
      (fun η => (hA τ hτ).1.coeFn_triangleFieldMap η) (realises_spacedFieldMap (hA' τ hτ)).2.2
      (fun x hx v => ⟨?_, hbd τ hτ x hx v, hbd' τ hτ x (interior_subset hx) v⟩)
      (fun x hx h => ((hag τ hτ x hx).1 h).1) (fun x hx h => ((hag τ hτ x hx).2 h).1)
      (fun x hx h => ((hag τ hτ x hx).1 h).2)
      (fun x hx h => ((hag τ hτ x hx).2 h).2)).mono hKT
    rcases le_or_gt (((σ : ℤ) : ℝ) * x.2) (3 * T / 2) with h | h
    · rw [((hag τ hτ x hx).1 h).1]
      exact hbd τ hτ x hx v
    · rw [((hag τ hτ x hx).2 (by linarith)).1]
      exact hbd' τ hτ (moveTime (sideShift σ T) x) ⟨(interior_subset hx).1, mem_univ _⟩ v
  obtain ⟨hl₁, hl₂⟩ := isLifting_sidePatching (d := d) (σ := σ)
  have h₁ := Patching.exists_transportSign_append (R := triangleSpaces d) zero_mem_triangleForms
    zero_mem_triangleForms zero_mem_stripForms hR₁ hc hR₂ hc₂ hR hP hl₁ hl₂ hf hb hf' hb' hs hs' hl
  have h₂ := Patching.exists_transportSign_append (R := triangleSpaces d)
    (P := fun T _ => (sidePatching d σ T).swap) zero_mem_triangleForms
    zero_mem_stripForms zero_mem_triangleForms hR₂ hc₂ hR₁ hc hR
    (fun ε hε => (hP ε hε).mono fun T hT τ hτ => (hT τ hτ).swap) hl₂ hl₁ hf' hb' hf hb hs' hs hl
  filter_upwards [h₁, h₂] with T hT₁ hT₂
  simp only [transport_id_id] at hT₁ hT₂
  exact ⟨⟨hT₁.1, hT₁.2.1⟩, hT₂.1, hT₂.2.1⟩

end FarFloer.Signs
