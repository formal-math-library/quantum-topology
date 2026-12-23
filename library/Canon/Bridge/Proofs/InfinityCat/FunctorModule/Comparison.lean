import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Presentability of a left-tensored category compared with another

Let a map of left-tensored infinity-categories over a map of monoidal infinity-categories
preserve and reflect colimits on underlying infinity-categories, as an equivalence does or the
inclusion of a full part closed under colimits, and let the map of monoidal ones preserve them.
If the target is presentably left tensored and the source has a presentable underlying
infinity-category, the source is presentably left tensored.

See more: Lurie, *Higher algebra*, Sections 4.2.3 and 4.8.4.

## Main results

* `InfinityCat.IsPresentablyLeftTensored.of_comparison_of_reflects`,
  `InfinityCat.IsPresentablyLeftTensored.of_comparison`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A functor of two variables that is, after a functor that reflects colimit preservation, one
that preserves colimits in each variable read through colimit-preserving variables preserves
them. -/
theorem PreservesColimitsInEachVariable.of_preserves {A M B Y Z Z' : SSet.{u}}
    [Quasicategory A] [Quasicategory M] [Quasicategory B] [Quasicategory Z] [Quasicategory Z']
    (hZ' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Z')
    {T' : B ⊗ Y ⟶ Z'} (hT' : PreservesColimitsInEachVariable.{w} T') {T : A ⊗ M ⟶ Z}
    {a : A ⟶ B} (ha : SSet.PreservesSmallColimits.{w} a)
    {b : M ⟶ Y} (hb : SSet.PreservesSmallColimits.{w} b) {c : Z ⟶ Z'}
    (hc : ∀ {X : SSet.{u}} [Quasicategory X] (f : X ⟶ Z),
      SSet.PreservesSmallColimits.{w} (f ≫ c) → SSet.PreservesSmallColimits.{w} f)
    (h : AreNaturallyEquivalent (T ≫ c) ((a ⊗ₘ b) ≫ T')) :
    PreservesColimitsInEachVariable.{w} T := by
  refine ⟨fun m => hc _ ?_, fun x => hc _ ?_⟩
  · have e : lift (𝟙 A) (SSet.const m) ≫ (a ⊗ₘ b) ≫ T' =
        a ≫ lift (𝟙 B) (SSet.const (b.app _ m)) ≫ T' := by
      rw [lift_map_assoc, ← Category.assoc a, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    have := h.comp_left (lift (𝟙 A) (SSet.const m))
    rw [e, ← Category.assoc] at this
    exact preservesSmallColimits_of_areNaturallyEquivalent hZ'
      (PresentableObj.preservesSmallColimits_comp ha (hT'.1 _)) this.symm
  · have e : lift (SSet.const x) (𝟙 M) ≫ (a ⊗ₘ b) ≫ T' =
        b ≫ lift (SSet.const (a.app _ x)) (𝟙 Y) ≫ T' := by
      rw [lift_map_assoc, ← Category.assoc b, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    have := h.comp_left (lift (SSet.const x) (𝟙 M))
    rw [e, ← Category.assoc] at this
    exact preservesSmallColimits_of_areNaturallyEquivalent hZ'
      (PresentableObj.preservesSmallColimits_comp hb (hT'.2 _)) this.symm

variable {A A' M M' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {r' : M' ⟶ A'}

/-- A functor associated to `0 ↦ 1` is, with the map to the monoidal category, an equivalence. -/
theorem IsLeftTensored.isEquivalence_lift_one (h : IsLeftTensored p r)
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) F) :
    IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F) := by
  obtain ⟨F₁, hF₁, hE⟩ := h.segal 1
  have hδ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) := by
    ext i; fin_cases i; rfl
  rw [hδ] at hF
  have := hE.2.1
  exact hE.of_areNaturallyEquivalent ((IsAssociatedFunctor.areNaturallyEquivalent
    h.isCoCartesianFibration rfl hF₁ hF).lift _)

/-- **Presentability passes back along comparisons that reflect colimits.** -/
theorem IsPresentablyLeftTensored.of_comparison_of_reflects
    (h : IsPresentablyLeftTensored.{w} p r)
    (h' : IsLeftTensored p' r') (θ : M' ⟶ M) (φ : A' ⟶ A) (hθr : θ ≫ r = r' ≫ φ)
    (hφ : φ ≫ p = p')
    (hθc : ∀ e, IsCoCartesianEdge (r' ≫ p') e → IsCoCartesianEdge (r ≫ p) (θ.app _ e))
    (hθp : θ ≫ r ≫ p = r' ≫ p')
    (hU' : ∃ _ : Quasicategory (tensoredUnderlying p' r' : SSet.{u}),
      IsPresentable.{w} (tensoredUnderlying p' r' : SSet.{u}))
    (hθ₀ : SSet.PreservesSmallColimits.{w}
      (fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋0⦌)))
    (hθ₀' : ∀ {X : SSet.{u}} [Quasicategory X]
      (f : X ⟶ fibre (r' ≫ p') (NDelta.pt fun _ : Fin 1 => ⦋0⦌)),
      SSet.PreservesSmallColimits.{w} (f ≫ fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) →
        SSet.PreservesSmallColimits.{w} f)
    (hφ₁ : SSet.PreservesSmallColimits.{w}
      (fibreMap φ hφ (NDelta.pt fun _ : Fin 1 => ⦋1⦌))) :
    IsPresentablyLeftTensored.{w} p' r' := by
  obtain ⟨hl, ⟨hU, hUp⟩, hT⟩ := h
  refine ⟨h', hU', ?_⟩
  obtain ⟨hU₁, -⟩ := hU'
  have : Quasicategory (fibre (r' ≫ p') (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) := hU₁
  rintro T' ⟨F', D', hF', hD', hFD'⟩
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have := hl.isDeltaMonoidal.isCoCartesianFibration.1
  have := h'.isDeltaMonoidal.isCoCartesianFibration.1
  have := hl.isCoCartesianFibration.1
  have := h'.isCoCartesianFibration.1
  have := quasicategory_fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
  have := quasicategory_fibre p' (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := hU
  have : Quasicategory (tensoredUnderlying p' r' : SSet.{u}) := hU₁
  obtain ⟨F, hF⟩ := hl.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2)))
  obtain ⟨D, hD⟩ := hl.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2)))
  obtain ⟨-, -, G, hG, -⟩ := id (hl.isEquivalence_lift_one hF)
  let T := G ≫ D
  have hTD : AreNaturallyEquivalent D
      (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T) := by
    simpa only [T, Category.assoc, Category.id_comp] using hG.comp_right D
  have hTp := hT T ⟨F, D, hF, hD, hTD⟩
  let t₁ := fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋1⦌)
  let t₀ := fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have key : ∀ {i : Fin 2} {X : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      tensoredUnderlying p r} {X' : (fibre (r' ≫ p') (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      tensoredUnderlying p' r'},
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ i)) X →
      IsAssociatedFunctor (r' ≫ p') (NDelta.edgeOf (SimplexCategory.δ i)) X' →
      AreNaturallyEquivalent (X' ≫ t₀) (t₁ ≫ X) := fun {i X X'} hX hX' => by
    obtain ⟨g, ⟨hgp, hgc⟩, hg₀, hg₁⟩ := hX'
    refine areNaturallyEquivalent_of_areEquivalentMaps
      (hX.areEquivalentMaps_of_transformation hl.isCoCartesianFibration (G := g ≫ θ)
        ⟨?_, fun k => ?_⟩ ?_ ?_)
    · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hθp).trans hgp)
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hθc _ (hgc k)
    · rw [reassoc_of% hg₀]
      exact (Subcomplex.lift_ι _ _).symm
    · rw [reassoc_of% hg₁]
      exact (congrArg (X' ≫ ·) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _).symm
  have hr₁ : t₁ ≫ fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) =
      fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ≫
        fibreMap φ hφ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) := by
    rw [← cancel_mono (fibre p _).ι]
    simp only [t₁, fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hθr]
  refine PreservesColimitsInEachVariable.of_preserves
    (fun K hK => hUp.hasColimitsOfShape hK) hTp hφ₁ hθ₀ hθ₀' ?_
  refine AreNaturallyEquivalent.cancel_isEquivalence_left (h'.isEquivalence_lift_one hF') ?_
  have hT' := (hFD'.comp_right t₀).symm
  replace hT' := (congrArg (AreNaturallyEquivalent · (D' ≫ t₀))
    (Category.assoc (lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F') T' t₀)).mp hT'
  refine hT'.trans ((key hD hD').trans ((hTD.comp_left t₁).trans ?_))
  have h₂ := ((key hF hF').symm.lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ≫
    fibreMap φ hφ (NDelta.pt fun _ : Fin 1 => ⦋1⦌))).comp_right T
  rw [← Category.assoc t₁, comp_lift, hr₁]
  exact (congrArg (AreNaturallyEquivalent _) (lift_map_assoc _ _ _ _ _)).mpr h₂

/-- **Presentability passes back along comparisons.** -/
theorem IsPresentablyLeftTensored.of_comparison (h : IsPresentablyLeftTensored.{w} p r)
    (h' : IsLeftTensored p' r') (θ : M' ⟶ M) (φ : A' ⟶ A) (hθr : θ ≫ r = r' ≫ φ)
    (hφ : φ ≫ p = p')
    (hθc : ∀ e, IsCoCartesianEdge (r' ≫ p') e → IsCoCartesianEdge (r ≫ p) (θ.app _ e))
    (hθp : θ ≫ r ≫ p = r' ≫ p')
    (hθ₀ : IsEquivalence (fibreMap θ hθp (NDelta.pt fun _ : Fin 1 => ⦋0⦌)))
    (hφ₁ : SSet.PreservesSmallColimits.{w}
      (fibreMap φ hφ (NDelta.pt fun _ : Fin 1 => ⦋1⦌))) :
    IsPresentablyLeftTensored.{w} p' r' := by
  obtain ⟨hl, ⟨hU, hUp⟩, hT⟩ := h
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := hU
  have : Quasicategory (fibre (r' ≫ p') (NDelta.pt fun _ : Fin 1 => ⦋0⦌) : SSet.{u}) := hθ₀.1
  exact of_comparison_of_reflects ⟨hl, ⟨hU, hUp⟩, hT⟩ h' θ φ hθr hφ hθc hθp
    ⟨hθ₀.1, hθ₀.isPresentable_iff.2 hUp⟩ hθ₀.preservesSmallColimits
    (fun _ hf => preservesSmallColimits_of_comp_isEquivalence hθ₀ hf) hφ₁

end InfinityCat
