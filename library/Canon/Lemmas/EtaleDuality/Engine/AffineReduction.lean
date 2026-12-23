import Canon.Lemmas.EtaleDuality.Detection
import Canon.Lemmas.EtaleDuality.EtaleBaseChange

/-!
# Base change of geometric points along smooth morphisms of affine schemes

The base change maps for the direct images of complexes on geometric points of locally noetherian
schemes along smooth morphisms are isomorphisms, if they are for affine schemes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ]

/-- All complexes on the empty scheme are zero. -/
theorem isZero_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] (K : EtaleComplex κ Y) : IsZero K :=
  (isZero_iff_pull (I := Empty) (Y := fun _ ↦ Y) (fun _ ↦ 𝟙 Y) fun y ↦ (IsEmpty.false y).elim).2
    fun i ↦ i.elim

/-- The base change maps for geometric points of locally noetherian schemes along smooth morphisms
are isomorphisms, if they are for affine schemes. -/
theorem isIso_baseChange_of_affine {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    (H : ∀ {A A' : CommRingCat.{u}} [IsNoetherianRing A] (_ : Spec A ⟶ S)
      {x : Spec (.of Ω) ⟶ Spec A} {g : Spec A' ⟶ Spec A} [Smooth g] {Z : Scheme.{u}}
      {h : Z ⟶ Spec (.of Ω)} {q : Z ⟶ Spec A'} (sq : IsPullback h q x g)
      (K : EtaleComplex κ (Spec (.of Ω))), IsIso ((baseChange sq.w).app K))
    {X X' Z : Scheme.{u}} [IsLocallyNoetherian X] (s : X ⟶ S) {x : Spec (.of Ω) ⟶ X}
    {g : X' ⟶ X} [Smooth g] {h : Z ⟶ Spec (.of Ω)} {q : Z ⟶ X'} (sq : IsPullback h q x g)
    (K : EtaleComplex κ (Spec (.of Ω))) : IsIso ((baseChange sq.w).app K) := by
  have hV (p : X') : ∃ (A A' : CommRingCat.{u}) (_ : IsNoetherianRing A) (j : Spec A ⟶ X)
      (j' : Spec A' ⟶ X') (g' : Spec A' ⟶ Spec A), IsOpenImmersion j ∧ IsOpenImmersion j' ∧
        p ∈ Set.range j' ∧ Smooth g' ∧ g' ≫ j = j' ≫ g := by
    obtain ⟨V, hV, hp, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := g p) (U := ⊤) trivial
    obtain ⟨V', hV', hp', e⟩ := exists_isAffineOpen_mem_and_subset (X := X') (x := p) (U := g ⁻¹ᵁ V)
      hp
    exact ⟨_, _, IsLocallyNoetherian.component_noetherian ⟨V, hV⟩, hV.fromSpec, hV'.fromSpec,
      Spec.map (g.appLE V V' e), inferInstance, inferInstance, by rwa [hV'.range_fromSpec],
      HasRingHomProperty.Spec_iff.2 (g.smooth_appLE hV hV' e), hV.SpecMap_appLE_fromSpec g hV' e⟩
  choose A A' hA j j' g' hj hj' hp hg' e using hV
  have := jointlyReflectIsomorphisms_pull κ j' fun p ↦ ⟨p, hp p⟩
  refine this.isIso_iff _ |>.2 fun p ↦ ?_
  have sq₂ := IsPullback.of_hasPullback q (j' p)
  have := isIso_baseChange_of_etale sq₂ ((pull κ h).obj K)
  have w : (pullback.fst q (j' p) ≫ h) ≫ x = pullback.snd q (j' p) ≫ j' p ≫ g := by
    rw [Category.assoc, sq.w, pullback.condition_assoc]
  refine (isIso_baseChange_trans_iff rfl rfl sq.w sq₂.w w K).1 ?_
  have sq₃ : IsPullback (pullback.fst q (j' p) ≫ h) (pullback.snd q (j' p)) x (g' p ≫ j p) := by
    rw [e]
    exact sq₂.paste_horiz sq
  by_cases hx : x default ∈ Set.range (j p)
  · have hx' : Set.range x ⊆ Set.range (j p) := by
      rintro _ ⟨y, rfl⟩
      rwa [Subsingleton.elim y default]
    let x' := IsOpenImmersion.lift (j p) x hx'
    have hx'' : x' ≫ j p = x := IsOpenImmersion.lift_fac _ _ _
    have sq₁ : IsPullback (𝟙 _) x' x (j p) := by
      have := (IsPullback.of_vert_isIso (CommSq.mk (by simp)) : IsPullback x' (𝟙 _) (𝟙 _) x')
      simpa [hx''] using (this.paste_horiz (IsKernelPair.id_of_mono (j p))).flip
    have sq₄ : IsPullback (pullback.fst q (j' p) ≫ h) (pullback.snd q (j' p)) x' (g' p) := by
      refine IsPullback.of_right (h₁₂ := 𝟙 _) (by rwa [Category.comp_id]) ?_ sq₁
      rw [← cancel_mono (j p), Category.assoc, hx'', w, Category.assoc, e]
    have := isIso_baseChange_of_etale sq₁ K
    have := H (j p ≫ s) sq₄ ((pull κ (𝟙 _)).obj K)
    exact (isIso_baseChange_trans_iff (Category.comp_id _) (e p) sq₁.w sq₄.w w K).2 inferInstance
  · have sq₁ := IsPullback.of_hasPullback x (j p)
    have : IsEmpty ↥(pullback x (j p)) := ⟨fun y ↦ hx ⟨pullback.snd x (j p) y, by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply,
        Subsingleton.elim (pullback.fst x (j p) y) default]⟩⟩
    have w' : (pullback.fst q (j' p) ≫ h) ≫ x = (pullback.snd q (j' p) ≫ g' p) ≫ j p := by
      rw [w, Category.assoc, e]
    have w₁ := pullback.lift_snd _ _ w'
    have := isIso_baseChange_of_etale sq₁ K
    have hL := isZero_of_isEmpty ((pull κ (pullback.fst x (j p))).obj K)
    have : IsIso ((baseChange w₁).app ((pull κ (pullback.fst x (j p))).obj K)) :=
      IsZero.isIso ((push κ _ ⋙ pull κ _).map_isZero hL) ((pull κ _ ⋙ push κ _).map_isZero hL) _
    exact (isIso_baseChange_trans_iff (pullback.lift_fst _ _ w') (e p) sq₁.w w₁ w K).2 inferInstance

end EtaleDuality.EtaleComplex
