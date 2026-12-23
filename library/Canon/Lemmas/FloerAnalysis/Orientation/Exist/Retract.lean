/-
Realisations of operators on summands.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmRestriction
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation

/-!
# Realisations of summands

If the good sections of a bundle are a summand of those of another bundle, such that operators of
the larger bundle restrict to the smaller one, then a realisation of the larger bundle gives one of
the smaller bundle: the Banach spaces are the closures of the good sections.

## Main definitions

* `FloerAnalysis.Orientation.IsRetract`: good sections that are a summand.
* `FloerAnalysis.Orientation.Realisation.retract`: the realisation of a summand.

## Main results

* `FloerAnalysis.Orientation.Realisation.Realises.retract`: restrictions of realised Fredholm
  operators are realised by Fredholm operators.
-/

open Set
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T'] {U0 : Submodule ℝ U}
  {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {U1 : Submodule ℝ U'} {T1 : Submodule ℝ T'}

/-- The good unknowns `U1` are by `α` and `β` a summand of `U0` that the forms in `Q0` recognise,
and the good right-hand sides `T1` are by `γ` contained in `T0`. -/
structure IsRetract (Q0 : Set (U → ℝ)) (Q1 : Set (U' → ℝ)) (α : U1 →ₗ[ℝ] U0) (β : U0 →ₗ[ℝ] U1)
    (γ : T1 →ₗ[ℝ] T0) : Prop where
  leftInverse : Function.LeftInverse β α
  injective : Function.Injective γ
  exists_form : ∀ q ∈ Q1, ∃ q' ∈ Q0, ∀ w : U1, q w = q' (α w)
  forms_separate : ∀ w : U1, (∀ q ∈ Q1, q w = 0) → w = 0
  apply_apply : ∀ z : U0, (∀ q ∈ Q0, (∀ w, q (α w) = 0) → q z = 0) → α (β z) = z

variable {Q1 : Set (U' → ℝ)} {α : U1 →ₗ[ℝ] U0} {β : U0 →ₗ[ℝ] U1} {γ : T1 →ₗ[ℝ] T0} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closures of the good sections of a summand realise it. -/
def Realisation.retract (R : Realisation U0 T0 Q0 W E) (h : IsRetract Q0 Q1 α β γ) :
    Realisation U1 T1 Q1 (LinearMap.range (R.emb ∘ₗ α)).topologicalClosure
      (LinearMap.range (R.tgt ∘ₗ γ)).topologicalClosure where
  emb := (R.emb ∘ₗ α).codRestrict _ fun w => subset_closure ⟨w, rfl⟩
  tgt := (R.tgt ∘ₗ γ).codRestrict _ fun f => subset_closure ⟨f, rfl⟩
  emb_injective w w' hw :=
    h.leftInverse.injective (R.emb_injective (congrArg Subtype.val hw))
  tgt_injective f f' hf := h.injective (R.tgt_injective (congrArg Subtype.val hf))
  denseRange_tgt y := closure_subtype.2 (closure_mono
    (range_subset_iff.2 fun f => mem_image_of_mem _ (mem_range_self f)) y.2)
  exists_form q hq := by
    obtain ⟨q', hq', h1⟩ := h.exists_form q hq
    obtain ⟨ℓ, hℓ⟩ := R.exists_form q' hq'
    exact ⟨ℓ.comp (Submodule.subtypeL _), fun w => (h1 w).trans (hℓ _)⟩
  forms_separate := h.forms_separate

variable {R : Realisation U0 T0 Q0 W E} {D : U → T} {L : W →L[ℝ] E} {D' : U' → T'}

/-- An operator that preserves a summand preserves its closure. -/
theorem Realisation.Realises.mapsTo_closure (hR : R.Realises D L)
    (hD : ∀ w : U1, ∃ f : T1, f = D' w ∧ D (α w) = γ f) :
    ∀ x ∈ (LinearMap.range (R.emb ∘ₗ α)).topologicalClosure,
      L x ∈ (LinearMap.range (R.tgt ∘ₗ γ)).topologicalClosure := fun _ hx =>
  map_mem_closure L.continuous hx (by
    rintro _ ⟨w, rfl⟩
    obtain ⟨f, -, hf⟩ := hD w
    exact ⟨f, ((hR.comm (α w)).trans (congrArg R.tgt (Subtype.ext hf))).symm⟩)

/-- **Operators on summands**: if solutions for a right-hand side in the summand give solutions in
the summand, then the operator on the summand is realised by a Fredholm operator. -/
theorem Realisation.Realises.retract [CompleteSpace W] [CompleteSpace E]
    (hR : R.Realises D L) (hL : IsFredholm L) (h : IsRetract Q0 Q1 α β γ)
    (hD : ∀ w : U1, ∃ f : T1, f = D' w ∧ D (α w) = γ f)
    (hβ : ∀ (z : U0) (f : T1), D z = γ f → D (α (β z)) = γ f) :
    (R.retract h).Realises D' (L.restrict (hR.mapsTo_closure hD)) ∧
      IsFredholm (L.restrict (hR.mapsTo_closure hD)) := by
  have hmem (w : U1) : D' w ∈ T1 := by
    obtain ⟨f, hf, -⟩ := hD w
    exact hf ▸ f.2
  have hcomm (w : U1) : D (α w) = γ ⟨D' w, hmem w⟩ := by
    obtain ⟨f, hf, h1⟩ := hD w
    rw [h1]
    congr!
  have hsol (x : W) (f : T1) (hx : L x = R.tgt (γ f)) :
      ∃ z : U0, R.emb z = x ∧ L (R.emb (α (β z))) = L x := by
    obtain ⟨z, hz⟩ := hR.regular x _ hx
    have h1 : D z = γ f := congrArg Subtype.val (R.tgt_injective
      ((hR.comm z).symm.trans ((congrArg L hz).trans hx)))
    exact ⟨z, hz, ((hR.comm _).trans (congrArg R.tgt (Subtype.ext (hβ z f h1)))).trans hx.symm⟩
  refine ⟨⟨⟨fun w w' => ?_, fun a w => ?_⟩, hmem, fun w => Subtype.ext ?_, fun x f hx => ?_⟩,
    isFredholm_restrict hL (Submodule.isClosed_topologicalClosure _) _ fun x ⟨f, hf⟩ => ?_⟩
  · have h1 := hR.isLinearMap.map_add (α w) (α w')
    rw [← map_add, hcomm, hcomm, hcomm] at h1
    exact congrArg Subtype.val (h.injective ((Subtype.ext h1).trans (map_add γ _ _).symm))
  · have h1 := hR.isLinearMap.map_smul a (α w)
    rw [← map_smul, hcomm, hcomm] at h1
    exact congrArg Subtype.val (h.injective ((Subtype.ext h1).trans (map_smul γ _ _).symm))
  · exact (hR.comm (α w)).trans (congrArg R.tgt (Subtype.ext (hcomm w)))
  · obtain ⟨z, hz, -⟩ := hsol x f (congrArg Subtype.val hx)
    refine ⟨β z, Subtype.ext ((congrArg R.emb (h.apply_apply z fun q hq hqα => ?_)).trans hz)⟩
    obtain ⟨ℓ, hℓ⟩ := R.exists_form q hq
    rw [hℓ, hz]
    exact closure_minimal (t := {x | ℓ x = 0}) (by
      rintro _ ⟨w, rfl⟩
      exact (hℓ _).symm.trans (hqα w)) (isClosed_eq ℓ.continuous continuous_const) x.2
  · obtain ⟨z, -, hz⟩ := hsol x f hf.symm
    exact ⟨_, subset_closure ⟨β z, rfl⟩, hz⟩

end FloerAnalysis.Orientation
