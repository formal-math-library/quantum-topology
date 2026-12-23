import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.RigidifiedFibreContractible
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.StrictPullback
import Canon.FurtherTheorems.NormalTangles.Proofs.ConnectedSections

/-!
# Paths between sections

The paths between two sections of a Kan fibration are the sections of another Kan fibration, whose
fibres are the paths between the values of the two sections. So properties of the map from sections
to their values at a vertex can be proved by induction, on the paths.

The paths between two points of a space are the fibre product of two contractible spaces over it.
Here a section is turned into a fibration from a contractible space, and the fibre product is taken
over the base.

## Main results

* `FurtherTheorems.NormalTangles.isWeakEquivalence_pathsMap_of_fibreProduct`: paths as fibre products.
* `FurtherTheorems.NormalTangles.isPullback_sectionSpaceMap`: sections of a fibre product.
* `FurtherTheorems.NormalTangles.exists_fibration_paths`: paths of sections.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open TangleGeneral.Glued

noncomputable section

namespace FurtherTheorems.NormalTangles

section FibreProduct

variable {E₁ E₂ E : SSet.{0}} [SSet.KanComplex E₁] [SSet.KanComplex E₂] [SSet.KanComplex E]
  {p₁ : E₁ ⟶ E} {p₂ : E₂ ⟶ E}

/-- Paths between the images of two points of contractible spaces are a fibre product. -/
theorem isWeakEquivalence_paths_toHoPullback (h₁ : HigherCat.IsWeakEquivalence (toUnit E₁))
    (h₂ : HigherCat.IsWeakEquivalence (toUnit E₂)) (e₁ : Δ[0] ⟶ E₁) (e₂ : Δ[0] ⟶ E₂) :
    HigherCat.IsWeakEquivalence (hoPullback.map (f := e₁ ≫ p₁) (g := e₂ ≫ p₂) (f' := p₁) (g' := p₂)
      e₁ e₂ (𝟙 E) (Category.comp_id _) (Category.comp_id _)) := by
  have := kanComplex_stdSimplex_zero.{0}
  have hpt {X : SSet.{0}} (e : Δ[0] ⟶ X) (hX : HigherCat.IsWeakEquivalence (toUnit X)) :
      HigherCat.IsWeakEquivalence e := .of_comp_right hX
    ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
      isWeakEquivalence_toUnit_stdSimplex_zero)
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hpt _ h₁) (hpt _ h₂)
    (isWeakEquivalence_id E) _ _

variable [Fibration p₁] {T : SSet.{0}} {a : T ⟶ E₁} {b : T ⟶ E₂}

/-- The fibre product of two contractible spaces is a space of paths. -/
theorem exists_isWeakEquivalence_fibreProduct [SSet.KanComplex T] (sq : IsPullback a b p₁ p₂)
    (h₁ : HigherCat.IsWeakEquivalence (toUnit E₁)) (h₂ : HigherCat.IsWeakEquivalence (toUnit E₂))
    (e₁ : Δ[0] ⟶ E₁) (e₂ : Δ[0] ⟶ E₂) :
    ∃ u : hoPullback (e₁ ≫ p₁) (e₂ ≫ p₂) ⟶ T, HigherCat.IsWeakEquivalence u := by
  have := kanComplex_hoPullback p₁ p₂
  obtain ⟨g, h, h'⟩ :=
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).exists_homotopyInverse
  exact ⟨_, (isWeakEquivalence_paths_toHoPullback h₁ h₂ e₁ e₂).comp
    (isWeakEquivalence_of_homotopyInverse g _ h' h)⟩

variable {E₁' E₂' E' T' : SSet.{0}} [SSet.KanComplex E₁'] [SSet.KanComplex E₂']
  [SSet.KanComplex E'] {p₁' : E₁' ⟶ E'} {p₂' : E₂' ⟶ E'} [Fibration p₁'] {a' : T' ⟶ E₁'}
  {b' : T' ⟶ E₂'}

/-- **Paths between two points as fibre products.** A map of fibre products of contractible spaces
is a weak equivalence on the paths between the images of two points of these spaces. -/
theorem isWeakEquivalence_pathsMap_of_fibreProduct (sq : IsPullback a b p₁ p₂)
    (sq' : IsPullback a' b' p₁' p₂') (h₁ : HigherCat.IsWeakEquivalence (toUnit E₁))
    (h₂ : HigherCat.IsWeakEquivalence (toUnit E₂)) (h₁' : HigherCat.IsWeakEquivalence (toUnit E₁'))
    (h₂' : HigherCat.IsWeakEquivalence (toUnit E₂')) {ω : T ⟶ T'} {α : E₁ ⟶ E₁'} {β : E₂ ⟶ E₂'}
    {γ : E ⟶ E'} (ha : ω ≫ a' = a ≫ α) (hb : ω ≫ b' = b ≫ β) (hp₁ : p₁ ≫ γ = α ≫ p₁')
    (hp₂ : p₂ ≫ γ = β ≫ p₂') (e₁ : Δ[0] ⟶ E₁) (e₂ : Δ[0] ⟶ E₂)
    (h : HigherCat.IsWeakEquivalence ω) :
    HigherCat.IsWeakEquivalence (pathsMap γ (e₁ ≫ p₁) (e₂ ≫ p₂)) := by
  have hγ : HigherCat.IsWeakEquivalence (hoPullback.map α β γ hp₁ hp₂) := by
    refine (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).of_comp_left ?_
    have e : hoPullback.lift sq.w ≫ hoPullback.map α β γ hp₁ hp₂ = ω ≫ hoPullback.lift sq'.w := by
      rw [hoPullback.comp_lift, hoPullback.lift_map]
      exact hoPullback.lift_congr _ ha.symm hb.symm
    exact e ▸ h.comp (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq')
  have w₁ : (e₁ ≫ p₁) ≫ γ = (e₁ ≫ α) ≫ p₁' := by rw [Category.assoc, hp₁, Category.assoc]
  have w₂ : (e₂ ≫ p₂) ≫ γ = (e₂ ≫ β) ≫ p₂' := by rw [Category.assoc, hp₂, Category.assoc]
  have key : HigherCat.IsWeakEquivalence (hoPullback.map (f := (e₁ ≫ p₁) ≫ γ)
      (g := (e₂ ≫ p₂) ≫ γ) (f' := p₁') (g' := p₂') (e₁ ≫ α) (e₂ ≫ β) (𝟙 E')
      ((Category.comp_id _).trans w₁) ((Category.comp_id _).trans w₂)) := by
    convert isWeakEquivalence_paths_toHoPullback (p₁ := p₁') (p₂ := p₂') h₁' h₂' (e₁ ≫ α) (e₂ ≫ β)
      using 2
  refine key.of_comp_right ?_
  have e : pathsMap γ (e₁ ≫ p₁) (e₂ ≫ p₂) ≫ hoPullback.map (f := (e₁ ≫ p₁) ≫ γ)
      (g := (e₂ ≫ p₂) ≫ γ) (f' := p₁') (g' := p₂') (e₁ ≫ α) (e₂ ≫ β) (𝟙 E')
      ((Category.comp_id _).trans w₁) ((Category.comp_id _).trans w₂) =
      hoPullback.map (f := e₁ ≫ p₁) (g := e₂ ≫ p₂) (f' := p₁) (g' := p₂)
        e₁ e₂ (𝟙 E) (Category.comp_id _) (Category.comp_id _) ≫ hoPullback.map α β γ hp₁ hp₂ := by
    apply hoPullback.hom_ext <;> simp [pathsMap]
  exact e ▸ (isWeakEquivalence_paths_toHoPullback h₁ h₂ e₁ e₂).comp hγ

end FibreProduct

/-- The fibre of a trivial fibration over a contractible space is contractible. -/
theorem isWeakEquivalence_toUnit_pullback {X B T : SSet.{0}} [SSet.KanComplex B] (π : X ⟶ B)
    [Fibration π] (h : HigherCat.IsWeakEquivalence π) (v : T ⟶ B)
    (hT : HigherCat.IsWeakEquivalence (toUnit T)) :
    HigherCat.IsWeakEquivalence (toUnit (pullback π v)) := by
  have hπ := MorphismProperty.of_isPullback (IsPullback.of_hasPullback π v)
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 h).rlp_of_fibration
  rw [← toUnit_unique (pullback.snd π v ≫ toUnit T) (toUnit _)]
  exact (isWeakEquivalence_of_rlp_monomorphisms hπ).comp hT

section Sections

variable {B W Y Y' Z : SSet.{0}} {a : W ⟶ Y} {c : W ⟶ Y'} {f : Y ⟶ Z} {g : Y' ⟶ Z} {π : W ⟶ B}
  {ρ : Y ⟶ B} {ρ' : Y' ⟶ B} {ζ : Z ⟶ B}

/-- The sections of maps over the base and their families form a pullback square. -/
theorem isPullback_sectionSpaceι (hf : f ≫ ζ = ρ) :
    IsPullback (sectionSpaceι ρ) (sectionSpaceMap f hf) ((ihom B).map f) (sectionSpaceι ζ) := by
  refine (IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := (ihom B).map ζ) ?_
    (sectionSpaceMap_ι f hf) (IsPullback.of_hasPullback _ _).flip).flip
  rw [sectionSpaceMap, pullback.lift_snd, ← Functor.map_comp, hf]
  exact (IsPullback.of_hasPullback _ _).flip

/-- **Sections of a fibre product** are a fibre product of sections. -/
theorem isPullback_sectionSpaceMap (sq : IsPullback a c f g) (ha : a ≫ ρ = π) (hc : c ≫ ρ' = π)
    (hf : f ≫ ζ = ρ) (hg : g ≫ ζ = ρ') :
    IsPullback (sectionSpaceMap a ha) (sectionSpaceMap c hc) (sectionSpaceMap f hf)
      (sectionSpaceMap g hg) := by
  have h := isPullback_sectionSpace sq ha
  rw [← sectionSpaceMap_ι c hc, ← sectionSpaceMap_ι f hf] at h
  refine (IsPullback.of_right h.flip ?_ (isPullback_sectionSpaceι hg)).flip
  refine (cancel_mono (sectionSpaceι ζ)).1 ?_
  simp only [Category.assoc, sectionSpaceMap_ι, sectionSpaceMap_ι_assoc, ← Functor.map_comp, sq.w]

/-- The values of sections at a vertex are natural. -/
theorem sectionSpaceMap_sectionEval (hf : f ≫ ζ = ρ) (x : B _⦋0⦌) :
    sectionSpaceMap f hf ≫ sectionEval ζ x =
      sectionEval ρ x ≫ SSet.pullbackFibreMap f hf (SSet.const (X := Δ[0]) x) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h : (ihom B).map f ≫ SSet.evalAt Z x = SSet.evalAt Y x ≫ f := by
    rw [comp_evalAt, uncurry_eq, ihom.ev_naturality]
    exact (Category.assoc _ _ _).symm
  rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_fst, sectionEval, sectionEval,
    pullback.lift_fst, pullback.lift_fst_assoc, sectionSpaceMap_ι_assoc, h, Category.assoc]

/-- Every section is the image of the identity. -/
theorem exists_comp_sectionSpaceMap (g : Δ[0] ⟶ sectionSpace ζ) :
    ∃ (s : B ⟶ Z) (hs : s ≫ ζ = 𝟙 B), ∀ e : Δ[0] ⟶ sectionSpace (𝟙 B),
      e ≫ sectionSpaceMap s hs = g := by
  refine ⟨lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B) ≫ uncurry (g ≫ sectionSpaceι ζ),
    by rw [Category.assoc, uncurry_sectionSpaceι_comp, lift_fst], fun e => ?_⟩
  have he := uncurry_sectionSpaceι_comp (𝟙 B) e
  rw [Category.comp_id] at he
  refine (cancel_mono (sectionSpaceι ζ)).1 (uncurry_injective ?_)
  rw [Category.assoc, sectionSpaceMap_ι, ← Category.assoc, uncurry_natural_right, he,
    ← Category.assoc]
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

end Sections

section Paths

variable {B V : SSet.{0}} [SSet.KanComplex B] (ε : V ⟶ B) [Fibration ε] (x : B _⦋0⦌)

/-- The sections of a trivial fibration are contractible. -/
theorem isWeakEquivalence_toUnit_sectionSpace (h : HigherCat.IsWeakEquivalence ε) :
    HigherCat.IsWeakEquivalence (toUnit (sectionSpace ε)) := by
  have : SSet.KanComplex V := isFibrant_of_fibration ε
  exact isWeakEquivalence_toUnit_pullback ((ihom B).map ε)
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_ihom_map B
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 h))) _
    ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique (𝟙 (𝟙_ SSet.{0})) _)).mp
      (isWeakEquivalence_id _))

/-- **Paths of sections are sections.** The paths between two sections of a Kan fibration are the
sections of a Kan fibration, whose fibres are the paths between the values. -/
theorem exists_fibration_paths (g₀ g₁ : Δ[0] ⟶ sectionSpace ε) :
    ∃ (W : SSet.{0}) (π : W ⟶ B) (_ : Fibration π),
      (∃ u : hoPullback g₀ g₁ ⟶ sectionSpace π, HigherCat.IsWeakEquivalence u) ∧
      (∃ u : hoPullback (g₀ ≫ sectionEval ε x) (g₁ ≫ sectionEval ε x) ⟶
        pullback π (SSet.const (X := Δ[0]) x), HigherCat.IsWeakEquivalence u) ∧
      (HigherCat.IsWeakEquivalence (sectionEval π x) →
        HigherCat.IsWeakEquivalence (pathsMap (sectionEval ε x) g₀ g₁)) := by
  obtain ⟨s₀, hs₀, h₀⟩ := exists_comp_sectionSpaceMap g₀
  obtain ⟨s₁, hs₁, h₁⟩ := exists_comp_sectionSpaceMap g₁
  have : SSet.KanComplex V := isFibrant_of_fibration ε
  -- the first section, as a fibration from a contractible space over the base
  let p : hoPullback s₀ (𝟙 V) ⟶ V := hoPullback.snd s₀ (𝟙 V)
  have : Fibration p := fibration_hoPullback_snd s₀ (𝟙 V)
  let i : B ⟶ hoPullback s₀ (𝟙 V) := hoPullback.lift (a := 𝟙 B) (b := s₀) (by simp)
  have hip : i ≫ p = s₀ := hoPullback.lift_snd _
  have hi : i ≫ p ≫ ε = 𝟙 B := by rw [← Category.assoc, hip, hs₀]
  have hi' : HigherCat.IsWeakEquivalence i := isWeakEquivalence_hoPullback_lift_id s₀
  have hπ : HigherCat.IsWeakEquivalence (p ≫ ε) := hi'.of_comp_left (hi ▸ isWeakEquivalence_id B)
  have : Fibration (pullback.snd p s₁) := Canon.fibration_pullback_snd p s₁
  have ha : pullback.fst p s₁ ≫ p ≫ ε = pullback.snd p s₁ := by
    rw [← Category.assoc, pullback.condition, Category.assoc, hs₁, Category.comp_id]
  -- sections and fibres are Kan complexes, and contractible for the two sections
  have := kanComplex_sectionSpace ε
  have := kanComplex_sectionSpace (p ≫ ε)
  have := kanComplex_sectionSpace (𝟙 B)
  have := kanComplex_sectionSpace (pullback.snd p s₁)
  have := kanComplex_stdSimplex_zero.{0}
  let v : (Δ[0] : SSet.{0}) ⟶ B := SSet.const x
  have := SSet.kanComplex_pullback (f := ε) (g := v)
  have := SSet.kanComplex_pullback (f := p ≫ ε) (g := v)
  have := SSet.kanComplex_pullback (f := 𝟙 B) (g := v)
  have := SSet.kanComplex_pullback (f := pullback.snd p s₁) (g := v)
  have c₁ := isWeakEquivalence_toUnit_sectionSpace _ hπ
  have c₂ := isWeakEquivalence_toUnit_sectionSpace _ (isWeakEquivalence_id B)
  have d₁ := isWeakEquivalence_toUnit_pullback _ hπ v isWeakEquivalence_toUnit_stdSimplex_zero
  have d₂ := isWeakEquivalence_toUnit_pullback _ (isWeakEquivalence_id B) v
    isWeakEquivalence_toUnit_stdSimplex_zero
  -- the two fibre products
  have sq := isPullback_sectionSpaceMap (IsPullback.of_hasPullback p s₁) ha (Category.comp_id _)
    (rfl : p ≫ ε = p ≫ ε) hs₁
  have : Fibration (sectionSpaceMap p (rfl : p ≫ ε = p ≫ ε)) :=
    fibration_of_isPullback (isPullback_sectionSpaceι rfl)
  have sqx : IsPullback (SSet.pullbackFibreMap (pullback.fst p s₁) ha v)
      (SSet.pullbackFibreMap (pullback.snd p s₁) (Category.comp_id _) v)
      (SSet.pullbackFibreMap p (rfl : p ≫ ε = p ≫ ε) v) (SSet.pullbackFibreMap s₁ hs₁ v) :=
    InfinityCat.pathFibreProduct.isPullback_pullbackFibreMap
      (P := Over.mk (pullback.snd p s₁)) (X := Over.mk (p ≫ ε)) (Y := Over.mk (𝟙 B))
      (Z := Over.mk ε) (a := Over.homMk (pullback.fst p s₁) ha)
      (c := Over.homMk (pullback.snd p s₁)) (f := Over.homMk p) (g := Over.homMk s₁ hs₁)
      (IsPullback.of_hasPullback p s₁) v
  have : Fibration (SSet.pullbackFibreMap p (rfl : p ≫ ε = p ≫ ε) v) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.pullbackMap
      ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
      ((SSet.modelCategoryQuillen.fibration_iff (𝟙 _)).1 inferInstance) rfl
      (Category.id_comp v).symm)
  -- the two sections are images of points
  obtain ⟨e₂, -⟩ := exists_section_of_family (𝟙 B) (fst B Δ[0]) (Category.comp_id _)
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : Δ[0] ⟶ sectionSpace (p ≫ ε), e₁ ≫ sectionSpaceMap p rfl = g₀ := by
    refine ⟨e₂ ≫ sectionSpaceMap i hi, ?_⟩
    rw [← h₀ e₂]
    refine (cancel_mono (sectionSpaceι ε)).1 ?_
    simp only [Category.assoc, sectionSpaceMap_ι, sectionSpaceMap_ι_assoc, ← Functor.map_comp, hip]
  have q₀ : g₀ ≫ sectionEval ε x = (e₁ ≫ sectionEval _ x) ≫ SSet.pullbackFibreMap p rfl v := by
    rw [← he₁, Category.assoc, sectionSpaceMap_sectionEval, Category.assoc]
  have q₁ : g₁ ≫ sectionEval ε x = (e₂ ≫ sectionEval _ x) ≫ SSet.pullbackFibreMap s₁ hs₁ v := by
    rw [← h₁ e₂, Category.assoc, sectionSpaceMap_sectionEval, Category.assoc]
  refine ⟨_, pullback.snd p s₁, inferInstance, ?_, ?_, fun h => ?_⟩
  · rw [← he₁, ← h₁ e₂]
    exact exists_isWeakEquivalence_fibreProduct sq c₁ c₂ e₁ e₂
  · rw [q₀, q₁]
    exact exists_isWeakEquivalence_fibreProduct sqx d₁ d₂ _ _
  · rw [← he₁, ← h₁ e₂]
    exact isWeakEquivalence_pathsMap_of_fibreProduct sq sqx c₁ c₂ d₁ d₂
      (sectionSpaceMap_sectionEval _ x).symm (sectionSpaceMap_sectionEval _ x).symm
      (sectionSpaceMap_sectionEval _ x) (sectionSpaceMap_sectionEval _ x) e₁ e₂ h

end Paths

end FurtherTheorems.NormalTangles
