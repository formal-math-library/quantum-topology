import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace

universe v u

namespace SegalSpaceModelRegime

open CategoryTheory Limits Simplicial HomotopicalAlgebra

section Model

variable {ℳ : Type u} [Category.{v} ℳ] [ModelCategory ℳ]

/-- Over the fibrations of a model category, `X` is weighted-local for a family `S` of weight
maps exactly when for each `i : A ⟶ B` in `S` the two weighted limits exist and the induced map
`{B, X} ⟶ {A, X}` is a fibration.
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem isWeightedLocal_fibrations_iff {J : Type} [SmallCategory J]
    (S : MorphismProperty (Jᵒᵖ ⥤ Type)) (X : Jᵒᵖ ⥤ ℳ) :
    Functor.IsWeightedLocal (fibrations ℳ) S X ↔
      ∀ ⦃A B : Jᵒᵖ ⥤ Type⦄ (i : A ⟶ B), S i →
        ∃ (_ : HasWeightedLimit A X) (_ : HasWeightedLimit B X),
          Fibration (Functor.weightedLimFlipObjMap i X) := by
  constructor
  · intro h A B i hi
    obtain ⟨a, b, c⟩ := h i hi
    exact ⟨a, b, ⟨c⟩⟩
  · intro h A B i hi
    obtain ⟨a, b, c⟩ := h i hi
    exact ⟨a, b, c.mem⟩

/-- Over the fibrations of a model category, a simplicial object is Reedy fibrant exactly when
for every `m ≥ 0` the weighted limits by `∂Δ[m]` and `Δ[m]` exist and the matching map
`{Δ[m], X} ⟶ {∂Δ[m], X}` is a fibration.
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem isReedyFibrant_fibrations_iff (X : SimplicialObject ℳ) :
    X.IsReedyFibrantFor (fibrations ℳ) ↔
      ∀ m : ℕ, ∃ (_ : HasWeightedLimit (SSet.boundary.{0} m : SSet.{0}) X)
        (_ : HasWeightedLimit (Δ[m] : SSet.{0}) X),
          Fibration (Functor.weightedLimFlipObjMap (SSet.boundary.{0} m).ι X) := by
  constructor
  · intro h m
    obtain ⟨a, b, c⟩ := h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} m)
    exact ⟨a, b, ⟨c⟩⟩
  · rintro h _ _ _ ⟨m⟩
    obtain ⟨a, b, c⟩ := h m
    exact ⟨a, b, c.mem⟩

/-- Over the fibrations and trivial fibrations of a model category, a simplicial object is a
Segal object exactly when it is Reedy fibrant and for all `0 < k < n` the map
`{Δ[n], X} ⟶ {Λ[n, k], X}` exists and is a fibration and a weak equivalence.
Catalogue: ht-def-segal-object-4. -/
theorem isSegalObject_model_iff (X : SimplicialObject ℳ) :
    X.IsSegalObjectFor (fibrations ℳ) (trivialFibrations ℳ) ↔
      X.IsReedyFibrantFor (fibrations ℳ) ∧
        ∀ (n : ℕ) (k : Fin (n + 1)), 0 < k → k < Fin.last n →
          ∃ (_ : HasWeightedLimit (Λ[n, k] : SSet.{0}) X)
            (_ : HasWeightedLimit (Δ[n] : SSet.{0}) X),
              Fibration (Functor.weightedLimFlipObjMap (SSet.horn.{0} n k).ι X) ∧
                WeakEquivalence (Functor.weightedLimFlipObjMap (SSet.horn.{0} n k).ι X) := by
  refine and_congr Iff.rfl ⟨fun h n k h0 hn ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, c⟩ := h _ (SSet.horn_ι_mem_innerHornInclusions h0 hn)
    exact ⟨a, b, (mem_trivialFibrations_iff _).1 c⟩
  · rintro _ _ _ ⟨i, h0, hn⟩
    obtain ⟨a, b, c⟩ := h _ i h0 hn
    exact ⟨a, b, (mem_trivialFibrations_iff _).2 c⟩

/-- Over the fibrations and trivial fibrations of a model category, a simplicial object is a
Rezk object exactly when it is a Segal object and the map `{𝕀, X} ⟶ {Δ[0], X}` induced by the
vertex `x₀ : Δ[0] ⟶ 𝕀` exists and is a fibration and a weak equivalence.
Catalogue: ht-def-rezk-object. -/
theorem isRezkObject_model_iff (X : SimplicialObject ℳ) :
    X.IsRezkObjectFor (fibrations ℳ) (trivialFibrations ℳ) ↔
      X.IsSegalObjectFor (fibrations ℳ) (trivialFibrations ℳ) ∧
        ∃ (_ : HasWeightedLimit (Δ[0] : SSet.{0}) X)
          (_ : HasWeightedLimit SSet.coherentIso.{0} X),
            Fibration (Functor.weightedLimFlipObjMap
              (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) X) ∧
            WeakEquivalence (Functor.weightedLimFlipObjMap
              (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) X) := by
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, c⟩ := h _ (MorphismProperty.ofHoms.mk ())
    exact ⟨a, b, (mem_trivialFibrations_iff _).1 c⟩
  · rintro _ _ _ ⟨⟩
    obtain ⟨a, b, c⟩ := h
    exact ⟨a, b, (mem_trivialFibrations_iff _).2 c⟩

/-- In a model category the pullback of the Leibniz weighted limit map exists with no further
hypothesis, and the map is the one given in the source: its
first leg is `{B, p} : {B, X} ⟶ {B, Y}` and its second leg is `{i, X} : {B, X} ⟶ {A, X}`.
Catalogue: ht-def-rezk-isofibration. -/
theorem leibnizWeightedLimMap_fst_snd {J : Type} [SmallCategory J] {A B : Jᵒᵖ ⥤ Type}
    (i : A ⟶ B) {X Y : Jᵒᵖ ⥤ ℳ} (p : X ⟶ Y) [HasWeightedLimit A X] [HasWeightedLimit B X]
    [HasWeightedLimit A Y] [HasWeightedLimit B Y] :
    Functor.leibnizWeightedLimMap i p ≫ pullback.fst _ _ = B.weightedLimObjMap p ∧
      Functor.leibnizWeightedLimMap i p ≫ pullback.snd _ _ =
        Functor.weightedLimFlipObjMap i X :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- Over the fibrations of a model category, `p` is Leibniz weighted-local for `S` exactly when
for each `i : A ⟶ B` in `S` the four weighted limits exist and the Leibniz map
`{B, X} ⟶ {B, Y} ×_{A, Y} {A, X}` is a fibration (the pullback comes with the model structure).
Catalogue: ht-def-rezk-isofibration. -/
theorem isLeibnizWeightedLocal_fibrations_iff {J : Type} [SmallCategory J]
    (S : MorphismProperty (Jᵒᵖ ⥤ Type)) {X Y : Jᵒᵖ ⥤ ℳ} (p : X ⟶ Y) :
    Functor.IsLeibnizWeightedLocal (fibrations ℳ) S p ↔
      ∀ ⦃A B : Jᵒᵖ ⥤ Type⦄ (i : A ⟶ B), S i →
        ∃ (_ : HasWeightedLimit A X) (_ : HasWeightedLimit B X) (_ : HasWeightedLimit A Y)
          (_ : HasWeightedLimit B Y), Fibration (Functor.leibnizWeightedLimMap i p) := by
  constructor
  · intro h A B i hi
    obtain ⟨a, b, c, d, _, f⟩ := h i hi
    exact ⟨a, b, c, d, ⟨f⟩⟩
  · intro h A B i hi
    obtain ⟨a, b, c, d, f⟩ := h i hi
    exact ⟨a, b, c, d, inferInstance, f.mem⟩

/-- Over the trivial fibrations of a model category, `p` is Leibniz weighted-local for `S`
exactly when for each `i` in `S` the four weighted limits exist and the Leibniz map is a
fibration and a weak equivalence.
Catalogue: ht-def-rezk-isofibration. -/
theorem isLeibnizWeightedLocal_trivialFibrations_iff {J : Type} [SmallCategory J]
    (S : MorphismProperty (Jᵒᵖ ⥤ Type)) {X Y : Jᵒᵖ ⥤ ℳ} (p : X ⟶ Y) :
    Functor.IsLeibnizWeightedLocal (trivialFibrations ℳ) S p ↔
      ∀ ⦃A B : Jᵒᵖ ⥤ Type⦄ (i : A ⟶ B), S i →
        ∃ (_ : HasWeightedLimit A X) (_ : HasWeightedLimit B X) (_ : HasWeightedLimit A Y)
          (_ : HasWeightedLimit B Y), Fibration (Functor.leibnizWeightedLimMap i p) ∧
            WeakEquivalence (Functor.leibnizWeightedLimMap i p) := by
  constructor
  · intro h A B i hi
    obtain ⟨a, b, c, d, _, f⟩ := h i hi
    exact ⟨a, b, c, d, (mem_trivialFibrations_iff _).1 f⟩
  · intro h A B i hi
    obtain ⟨a, b, c, d, f⟩ := h i hi
    exact ⟨a, b, c, d, inferInstance, (mem_trivialFibrations_iff _).2 f⟩

/-- Over the fibrations and trivial fibrations of a model category, `p` is a Rezk isofibration
exactly when the weighted limits exist and its Leibniz maps along `∂Δ[m] ↪ Δ[m]` (all `m`) are
fibrations, and those along
`Λ[n, k] ↪ Δ[n]` (`0 < k < n`) and along `x₀ : Δ[0] ⟶ 𝕀` are fibrations and weak equivalences.
Catalogue: ht-def-rezk-isofibration. -/
theorem isRezkIsofibration_model_iff {X Y : SimplicialObject ℳ} (p : X ⟶ Y) :
    SimplicialObject.IsRezkIsofibration (fibrations ℳ) (trivialFibrations ℳ) p ↔
      (∀ m : ℕ, ∃ (_ : HasWeightedLimit (SSet.boundary.{0} m : SSet.{0}) X)
          (_ : HasWeightedLimit (Δ[m] : SSet.{0}) X)
          (_ : HasWeightedLimit (SSet.boundary.{0} m : SSet.{0}) Y)
          (_ : HasWeightedLimit (Δ[m] : SSet.{0}) Y),
          Fibration (Functor.leibnizWeightedLimMap (SSet.boundary.{0} m).ι p)) ∧
      (∀ (n : ℕ) (k : Fin (n + 1)), 0 < k → k < Fin.last n →
        ∃ (_ : HasWeightedLimit (Λ[n, k] : SSet.{0}) X)
          (_ : HasWeightedLimit (Δ[n] : SSet.{0}) X)
          (_ : HasWeightedLimit (Λ[n, k] : SSet.{0}) Y)
          (_ : HasWeightedLimit (Δ[n] : SSet.{0}) Y),
          Fibration (Functor.leibnizWeightedLimMap (SSet.horn.{0} n k).ι p) ∧
            WeakEquivalence (Functor.leibnizWeightedLimMap (SSet.horn.{0} n k).ι p)) ∧
      ∃ (_ : HasWeightedLimit (Δ[0] : SSet.{0}) X)
        (_ : HasWeightedLimit SSet.coherentIso.{0} X)
        (_ : HasWeightedLimit (Δ[0] : SSet.{0}) Y)
        (_ : HasWeightedLimit SSet.coherentIso.{0} Y),
        Fibration (Functor.leibnizWeightedLimMap
          (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) p) ∧
          WeakEquivalence (Functor.leibnizWeightedLimMap
            (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) p) := by
  refine and_congr ((isLeibnizWeightedLocal_fibrations_iff _ p).trans
    ⟨fun h m ↦ h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} m), ?_⟩) (and_congr
      ((isLeibnizWeightedLocal_trivialFibrations_iff _ p).trans
        ⟨fun h n k h0 hn ↦ h _ (SSet.horn_ι_mem_innerHornInclusions h0 hn), ?_⟩)
      ((isLeibnizWeightedLocal_trivialFibrations_iff _ p).trans
        ⟨fun h ↦ h _ (MorphismProperty.ofHoms.mk ()), ?_⟩))
  · rintro h _ _ _ ⟨m⟩
    exact h m
  · rintro h _ _ _ ⟨i, h0, hn⟩
    exact h _ i h0 hn
  · rintro h _ _ _ ⟨⟩
    exact h

/-- In a model category every identity is a fibration and a trivial fibration. Hence (not stated
here) the empty class of maps is neither the fibrations nor the trivial fibrations of a model
structure on a
category with an object.
Catalogue: ht-def-rezk-object. -/
theorem fibrations_id_and_trivialFibrations_id (Z : ℳ) :
    fibrations ℳ (𝟙 Z) ∧ trivialFibrations ℳ (𝟙 Z) :=
  ⟨mem_fibrations _, mem_trivialFibrations _⟩

end Model

section Probe

variable {𝒩 : Type u} [Category.{v} 𝒩]

/-- Off the model-category regime: for the empty class of maps, no simplicial object of any category
is Reedy fibrant (the condition at
`∂Δ[0] ↪ Δ[0]` already fails).
Catalogue: ht-def-reedy-fibrant-simplicial-object. -/
theorem not_isReedyFibrant_bot (X : SimplicialObject 𝒩) : ¬ X.IsReedyFibrantFor ⊥ := by
  intro h
  obtain ⟨_, _, hi⟩ := h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I.{0} 0)
  exact hi

/-- Off the model-category regime: for `T` the empty class, no simplicial object of any category
is a Segal object, whatever `F` is (the inner horn `Λ[2, 1] ↪ Δ[2]` already fails).
Catalogue: ht-def-segal-object-4. -/
theorem not_isSegalObject_bot (F : MorphismProperty 𝒩) (X : SimplicialObject 𝒩) :
    ¬ X.IsSegalObjectFor F ⊥ := by
  intro h
  obtain ⟨_, _, hi⟩ := h.2 _ (SSet.horn_ι_mem_innerHornInclusions.{0} (n := 2) (i := 1)
    (by decide) (by decide))
  exact hi

/-- Off the model-category regime: for `T` the empty class, no simplicial object of any category
is a Rezk object, whatever `F` is, and no map is a Rezk isofibration (the completeness condition
along `x₀ : Δ[0] ⟶ 𝕀` already fails).
Catalogue: ht-def-rezk-object. -/
theorem not_isRezkObject_bot_and_not_isRezkIsofibration_bot (F : MorphismProperty 𝒩)
    (X : SimplicialObject 𝒩) {U V : SimplicialObject 𝒩} (p : U ⟶ V) :
    ¬ X.IsRezkObjectFor F ⊥ ∧ ¬ SimplicialObject.IsRezkIsofibration F ⊥ p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, _, hi⟩ := h.2 _ (MorphismProperty.ofHoms.mk ())
    exact hi
  · obtain ⟨_, _, _, _, _, hi⟩ := h.2.2 _ (MorphismProperty.ofHoms.mk ())
    exact hi

/-- Off the quasi-category regime: for every simplicial set `A`, a quasi-category or not, the
identity of `A` is a coherent equivalence, with inverse `𝟙 A` and both homotopies the constant
one, `A ⟶ A^𝕀` adjunct to the projection `𝕀 × A ⟶ A`.
Catalogue: ht-def-rezk-weak-equivalence. -/
theorem isCoherentEquivalence_id (A : SSet.{u}) : SSet.IsCoherentEquivalence (𝟙 A) := by
  have h (x : SSet.coherentIso.{u} _⦋0⦌) :
      MonoidalClosed.curry (CartesianMonoidalCategory.snd SSet.coherentIso.{u} A) ≫
        SSet.evalAt A x = 𝟙 A := by
    have e : CartesianMonoidalCategory.lift (SSet.const x)
        (MonoidalClosed.curry (CartesianMonoidalCategory.snd SSet.coherentIso.{u} A)) =
          CartesianMonoidalCategory.lift (SSet.const x) (𝟙 A) ≫ MonoidalCategory.whiskerLeft _
            (MonoidalClosed.curry (CartesianMonoidalCategory.snd SSet.coherentIso.{u} A)) := by
      rw [CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
    rw [SSet.evalAt, ← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const,
      Category.comp_id, e, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      CartesianMonoidalCategory.lift_snd]
  exact ⟨𝟙 A, _, _, h _, (h _).trans (Category.comp_id _).symm,
    (h _).trans (Category.comp_id _).symm, h _⟩

/-- The inner horn `Λ[2, 1]` is not a quasi-category: a filler `σ : Δ[2] ⟶ Λ[2, 1]` of its own
identity would fix the faces `d₀`, `d₂` of `Δ[2]`, hence be a retraction of `Λ[2, 1] ↪ Δ[2]`
putting the top simplex of `Δ[2]` inside the horn.
Catalogue: ht-def-rezk-weak-equivalence. -/
theorem not_quasicategory_horn_two_one : ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{0}) := by
  intro hq
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (S := (Λ[2, 1] : SSet.{0})) (n := 2)
    (i := 1) (by decide) (by decide) (𝟙 _)
  obtain ⟨g, hg⟩ := SSet.stdSimplex.map_surjective (σ ≫ Λ[2, 1].ι)
  have hface (j : Fin 3) (hj : j ≠ 1) :
      SSet.stdSimplex.δ j = SSet.stdSimplex.δ j ≫ σ ≫ Λ[2, 1].ι := by
    have := congrArg (fun f ↦ SSet.horn.ι (n := 1) 1 j hj ≫ f ≫ Λ[2, 1].ι) hσ
    simpa only [Category.id_comp, Category.assoc, SSet.horn.ι_ι_assoc, SSet.horn.ι_ι] using this
  have e (j : Fin 3) (hj : j ≠ 1) : SimplexCategory.δ j ≫ g = SimplexCategory.δ j :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((congrArg (SSet.stdSimplex.δ j ≫ ·) hg).trans (hface j hj).symm))
  have g0 : g.toOrderHom 0 = 0 := congrArg (fun h ↦ h.toOrderHom 0) (e 2 (by decide))
  have g1 : g.toOrderHom 1 = 1 := congrArg (fun h ↦ h.toOrderHom 0) (e 0 (by decide))
  have g2 : g.toOrderHom 2 = 2 := congrArg (fun h ↦ h.toOrderHom 1) (e 0 (by decide))
  have hg' : g = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
    fin_cases i
    · exact g0
    · exact g1
    · exact g2))
  have hid : σ ≫ Λ[2, 1].ι = 𝟙 _ := by
    rw [← hg, hg']
    exact SSet.stdSimplex.map_id _
  let x : (Δ[2] : SSet.{0}) _⦋2⦌ := SSet.yonedaEquiv (𝟙 _)
  have hx : (σ ≫ Λ[2, 1].ι).app _ x = x := by rw [hid]; rfl
  have hm : x ∈ (SSet.horn.{0} 2 1).obj _ := hx ▸ (σ.app _ x).2
  obtain ⟨j, -, hj⟩ := (SSet.mem_horn_iff_notMem_range x 1).1 hm
  exact hj ⟨j, rfl⟩

/-- Off the quasi-category regime, by name: the identity of the inner horn `Λ[2, 1]`, which is
not a quasi-category, is a coherent equivalence.
Catalogue: ht-def-rezk-weak-equivalence. -/
theorem isCoherentEquivalence_id_horn_two_one :
    ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{0}) ∧
      SSet.IsCoherentEquivalence (𝟙 (Λ[2, 1] : SSet.{0})) :=
  ⟨not_quasicategory_horn_two_one, isCoherentEquivalence_id _⟩

end Probe

end SegalSpaceModelRegime
