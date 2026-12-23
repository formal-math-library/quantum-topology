import Canon.Lemmas.ComplementaryLemmas.MixedStratification.Perverse
import Mathlib.Algebra.GroupWithZero.Idempotent

/-!
# Standard objects of a mixed stratification

The standard objects have scalar endomorphisms, so they are indecomposable, and on a closed stratum
they agree with the costandard objects.

## Main results

* `bijective_smul_id_standard`: the endomorphisms of `Δ_w` are the scalars.
* `standard_hom_tate_eq_zero`: no other map from `Δ_w` to a shift of one of its twists.
* `indecomposable_standard`: `Δ_w` is indecomposable.
* `nonempty_jShriek_iso_jStar`: on a closed stratum, `j_{w!} ≅ j_{w*}`.
-/

open CategoryTheory Limits Triangulated

namespace ComplementaryLemmas.MixedStratification

/-- An object with scalar endomorphisms over a field is indecomposable. -/
theorem indecomposable_of_bijective_smul_id {k C : Type*} [Field k] [Category* C] [Preadditive C]
    [Linear k C] [HasBinaryBiproducts C] {X : C} (hX : Function.Bijective fun c : k => c • 𝟙 X) :
    Indecomposable X := by
  refine ⟨fun h => zero_ne_one (α := k) (hX.1 (h.eq_of_src _ _)), fun Y Z e => ?_⟩
  let p : X ⟶ X := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
  obtain ⟨c, hc⟩ := hX.2 p
  have hp : p ≫ p = p := by simp [p]
  have hc' : c * c = c := hX.1 (by
    simp only at hc ⊢
    rw [← hc, Linear.smul_comp, Category.id_comp, smul_smul] at hp
    exact hp)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hc' with rfl | rfl
  · refine Or.inl ((IsZero.iff_id_eq_zero Y).mpr ?_)
    have h : 𝟙 Y = biprod.inl ≫ e.inv ≫ p ≫ e.hom ≫ biprod.fst := by simp [p]
    simp only [zero_smul] at hc
    rw [h, ← hc, zero_comp, comp_zero, comp_zero]
  · refine Or.inr ((IsZero.iff_id_eq_zero Z).mpr ?_)
    have h : biprod.inr ≫ e.inv ≫ p ≫ e.hom ≫ biprod.snd = (0 : Z ⟶ Z) := by simp [p]
    simp only [one_smul] at hc
    rw [← h, ← hc]
    simp

variable {Λ k D : Type*} [Field k] [Category* D] [Preadditive D] [Linear k D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {S : Λ → Type*} [∀ w, Category* (S w)] [∀ w, Preadditive (S w)] [∀ w, Linear k (S w)]
  [∀ w, HasZeroObject (S w)] [∀ w, HasShift (S w) ℤ]
  [∀ w (n : ℤ), (shiftFunctor (S w) n).Additive] [∀ w, Pretriangulated (S w)]
  {le : Λ → Λ → Prop} (M : MixedStratification k D S le)

/-- The endomorphisms of a standard object are the scalars. -/
theorem bijective_smul_id_standard (w : Λ) :
    Function.Bijective fun c : k => c • 𝟙 (M.standard w) := by
  have := M.isIso_unit w
  have h := ((M.adjShriek w).fullyFaithfulLOfIsIsoUnit.map_bijective (M.E w) (M.E w)).comp
    (M.bijective_smul_id w)
  refine (funext fun c => ?_ : _ = fun c : k => c • 𝟙 (M.standard w)) ▸ h
  exact (Functor.Linear.map_smul _ _).trans (congrArg (c • ·) (CategoryTheory.Functor.map_id _ _))

/-- The standard objects are indecomposable. -/
theorem indecomposable_standard (w : Λ) : Indecomposable (M.standard w) :=
  indecomposable_of_bijective_smul_id (bijective_smul_id_standard M w)

/-- There is no non-zero map from a standard object to a shift of one of its twists. -/
theorem standard_hom_tate_eq_zero (w : Λ) {n m : ℤ} (h : n ≠ 0 ∨ m ≠ 0)
    (f : M.standard w ⟶ ((M.tate n).obj (M.standard w))⟦m⟧) : f = 0 := by
  have := M.isIso_unit w
  let e : (M.jShriek w).obj (((M.tateStratum w n).obj (M.E w))⟦m⟧) ≅
      ((M.tate n).obj (M.standard w))⟦m⟧ :=
    ((M.jShriek w).commShiftIso m).app _ ≪≫
      (shiftFunctor D m).mapIso ((M.jShriekTateIso w n).app (M.E w))
  obtain ⟨g, hg⟩ := ((M.adjShriek w).fullyFaithfulLOfIsIsoUnit.map_bijective (M.E w) _).2
    (f ≫ e.inv)
  have h₁ : f ≫ e.inv = 0 := by
    refine hg.symm.trans ?_
    rw [M.E_hom_eq_zero w n m h g]
    exact Functor.map_zero _ _ _
  exact (cancel_mono e.inv).1 (h₁.trans zero_comp.symm)

/-- On a closed stratum the two extensions agree. -/
theorem nonempty_jShriek_iso_jStar (w : Λ) (hw : ∀ v, le v w → v = w) (X : S w) :
    Nonempty ((M.jShriek w).obj X ≅ (M.jStar w).obj X) := by
  let φ : (M.jShriek w).obj X ⟶ (M.jStar w).obj X :=
    (M.adjStar w).homEquiv _ X ((M.jShriekIStarIso w).hom.app X)
  obtain ⟨C, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle φ
  have hC : IsZero C := M.isZero_of_forall_isZero_iStar C fun v ↦ by
    refine Pretriangulated.Triangle.isZero₃_of_isIso₁ _
      ((M.iStar v).map_distinguished _ hT) ?_
    by_cases hv : v = w
    · subst hv
      have h₁ := ((M.adjStar v).homEquiv _ X).symm_apply_apply ((M.jShriekIStarIso v).hom.app X)
      rw [Adjunction.homEquiv_counit] at h₁
      have h₂ := (NatTrans.isIso_iff_isIso_app _).1 (M.isIso_counit v) X
      have h₃ : IsIso ((M.iStar v).map φ ≫ (M.adjStar v).counit.app X) := h₁ ▸ inferInstance
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₂ h₃
    · exact isIso_of_source_target_iso_zero _ (M.isZero_iStar_jShriek hv X).isoZero
        (isZero_iStar_jStar M (fun h ↦ hv (hw v h)) X).isoZero
  have : IsIso φ := (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 hC
  exact ⟨asIso φ⟩

end ComplementaryLemmas.MixedStratification
