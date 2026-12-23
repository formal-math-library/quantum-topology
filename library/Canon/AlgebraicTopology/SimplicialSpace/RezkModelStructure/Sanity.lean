import Canon.AlgebraicTopology.SimplicialSpace.RezkModelStructure
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Sanity
import Canon.Lemmas.SimplicialPresheaf.SegalLocal

/-!
# Tests for the Rezk model structure on Δ-spaces

The three classes of `CategoryTheory.SimplicialPresheaf.rezkModelStructure` are tested on
levelwise discrete Δ-spaces, where everything is a statement about sets of maps.

* The cofibrations are the monomorphisms.
* The Segal maps and the completeness map are weak equivalences; the completeness map is not an
  objectwise weak equivalence, and `∅ ⟶ Y_[0]` is not a weak equivalence. The weak equivalences
  contain the isomorphisms and have the two-out-of-three property.
* A simplicial set, made a levelwise discrete Δ-space, is a fibrant local object exactly when
  its simplices compose uniquely and the nerve of the walking isomorphism has only constant maps
  to it. So the nerve of a partial order is fibrant. The groupoid with two objects and one
  morphism between any two of them, and the union of two edges of a triangle, are injectively
  fibrant but are not fibrant local objects.
* The section `Y_[0] ⟶ E` of the completeness map is a cofibration and a weak equivalence, and
  it is not a fibration.
* The classes are those of the listed declarations
  `CategoryTheory.SimplicialPresheaf.localWeakEquivalences` and
  `CategoryTheory.SimplicialPresheaf.localFibrations` at
  `CategoryTheory.SimplicialPresheaf.rezkLocalizingMaps`.
-/

namespace CategoryTheory.SimplicialPresheaf

open Limits MonoidalCategory Opposite Simplicial DiscretePresheaf GammaSegalSanity

/-! ### The three classes -/

/-- The cofibrations of the Rezk model structure are the monomorphisms of Δ-spaces. -/
theorem rezkModelStructure_cofibrations_eq_monomorphisms :
    rezkModelStructure.1 = MorphismProperty.monomorphisms (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  injectiveCofibrations_eq_monomorphisms

/-- Link with the listed declarations: the weak equivalences of the Rezk model structure are
the local weak equivalences of `rezkLocalizingMaps`, the same set of Segal maps and completeness
map. -/
theorem rezkModelStructure_weakEquivalences_eq_localWeakEquivalences :
    rezkModelStructure.2.1 = localWeakEquivalences rezkLocalizingMaps :=
  rfl

/-- Link with the listed declarations: the fibrations of the Rezk model structure are the local
fibrations of `rezkLocalizingMaps`. -/
theorem rezkModelStructure_fibrations_eq_localFibrations :
    rezkModelStructure.2.2 = localFibrations rezkLocalizingMaps :=
  rfl

/-- The fibrations are determined by the other two classes: they are the maps with the right
lifting property against the cofibrations that are weak equivalences. -/
theorem rezkModelStructure_fibrations_eq_rlp :
    rezkModelStructure.2.2 = (rezkModelStructure.1 ⊓ rezkModelStructure.2.1).rlp :=
  rfl

/-! ### Weak equivalences -/

/-- The Segal maps `φ_{a,b}` are weak equivalences of the Rezk model structure. -/
theorem rezkModelStructure_weakEquivalences_segalMap (a b : ℕ) :
    rezkModelStructure.2.1 (deltaSegalLocalizer a b) :=
  le_localWeakEquivalences completeSegalMaps _
    (Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)))

/-- The completeness map `x : E ⟶ Y_[0]` is a weak equivalence of the Rezk model structure. -/
theorem rezkModelStructure_weakEquivalences_completenessMap :
    rezkModelStructure.2.1 completenessMap :=
  le_localWeakEquivalences completeSegalMaps _ (Or.inr (MorphismProperty.ofHoms.mk ()))

/-- The two vertices of the nerve of the walking isomorphism are different. -/
theorem coherentIso_x₀_ne_x₁ :
    (SSet.coherentIso.x₀ : SSet.coherentIso.{0} _⦋0⦌) ≠ SSet.coherentIso.x₁ := fun h =>
  Bool.false_ne_true
    (congrArg (fun y : SSet.coherentIso.{0} _⦋0⦌ => (coherentIsoToChains.app (op ⦋0⦌) y).1 0) h)

/-- The completeness map is not a weak equivalence of the injective model structure: over `[0]`
it is the map from the two vertices of `E` to the point. So the localization has more weak
equivalences than the injective model structure it starts from. -/
theorem not_injectiveWeakEquivalences_completenessMap :
    ¬ injectiveWeakEquivalences SimplexCategoryᵒᵖ completenessMap := fun h => by
  have hbij := IsLevelwiseConstant.bijective_of_weakEquivalences
    (E := disc (SSet.coherentIso.{0} _⦋0⦌)) (E' := disc ((Δ[0] : SSet.{0}) _⦋0⦌))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (completenessMap.app (op ⦋0⦌)) (h (op ⦋0⦌))
  have hsub : ∀ a b : (Δ[0] : SSet.{0}) _⦋0⦌, a = b := fun a b =>
    SSet.yonedaEquiv.symm.injective SSet.stdSimplex.ext₀
  exact coherentIso_x₀_ne_x₁ (hbij.1 (hsub _ _))

/-- `∅ ⟶ Y_[0]` is not a weak equivalence of the Rezk model structure. -/
theorem not_rezkModelStructure_weakEquivalences_initial :
    ¬ rezkModelStructure.2.1 (initial.to (discrete.obj Δ[0])) := fun h =>
  not_localWeakEquivalences_rezk_initial
    (rezkModelStructure_weakEquivalences_eq_localWeakEquivalences ▸ h)

/-- Every isomorphism of Δ-spaces is a weak equivalence of the Rezk model structure. -/
theorem rezkModelStructure_weakEquivalences_of_isIso {A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (f : A ⟶ B) [IsIso f] : rezkModelStructure.2.1 f :=
  localWeakEquivalences_of_isIso _ f

/-- The weak equivalences of the Rezk model structure have the two-out-of-three property. -/
theorem rezkModelStructure_weakEquivalences_two_out_of_three
    {A B C : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    (rezkModelStructure.2.1 f → rezkModelStructure.2.1 g → rezkModelStructure.2.1 (f ≫ g)) ∧
      (rezkModelStructure.2.1 f → rezkModelStructure.2.1 (f ≫ g) → rezkModelStructure.2.1 g) ∧
      (rezkModelStructure.2.1 g → rezkModelStructure.2.1 (f ≫ g) → rezkModelStructure.2.1 f) :=
  ⟨localWeakEquivalences_comp, localWeakEquivalences_of_comp_of_left,
    localWeakEquivalences_of_comp_of_right⟩

/-- The section `Y_[0] ⟶ E` of the completeness map at a vertex of `E` is a weak equivalence of
the Rezk model structure, by two-out-of-three. -/
theorem rezkModelStructure_weakEquivalences_section :
    rezkModelStructure.2.1 (discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) := by
  refine localWeakEquivalences_of_comp_of_right
    rezkModelStructure_weakEquivalences_completenessMap ?_
  have e : discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) ≫ completenessMap =
      𝟙 (discrete.obj Δ[0]) := by
    rw [completenessMap, ← Functor.map_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext
        (SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫
          SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) (𝟙 _), Functor.map_id]
  rw [e]
  exact localWeakEquivalences_of_isIso _ _

/-! ### Cofibrations -/

/-- `∅ ⟶ Y_[0]` is a cofibration of the Rezk model structure. -/
theorem rezkModelStructure_cofibrations_initial :
    rezkModelStructure.1 (initial.to (discrete.obj Δ[0])) := by
  rw [rezkModelStructure_cofibrations_eq_monomorphisms]
  refine (NatTrans.mono_iff_mono_app _).2 fun j => (NatTrans.mono_iff_mono_app _).2 fun n =>
    (mono_iff_injective _).2 fun x => ?_
  exact (isEmpty_initial_obj j n).elim x

/-- The section `Y_[0] ⟶ E` of the completeness map is a cofibration of the Rezk model
structure: it is a split monomorphism. -/
theorem rezkModelStructure_cofibrations_section :
    rezkModelStructure.1 (discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) := by
  rw [rezkModelStructure_cofibrations_eq_monomorphisms]
  have e : discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) ≫ completenessMap =
      𝟙 (discrete.obj Δ[0]) := by
    rw [completenessMap, ← Functor.map_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext
        (SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫
          SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) (𝟙 _), Functor.map_id]
  exact mono_of_mono_fac e

/-- The completeness map `x : E ⟶ Y_[0]` is not a cofibration of the Rezk model structure: it
sends the two vertices of `E` to one point. -/
theorem not_rezkModelStructure_cofibrations_completenessMap :
    ¬ rezkModelStructure.1 completenessMap := fun h => by
  rw [rezkModelStructure_cofibrations_eq_monomorphisms] at h
  have h' : Mono completenessMap := h
  have h0 : Mono ((completenessMap.app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    (NatTrans.mono_iff_mono_app _).1 ((NatTrans.mono_iff_mono_app _).1 h' (op ⦋0⦌)) (op ⦋0⦌)
  have hsub : ∀ a b : (Δ[0] : SSet.{0}) _⦋0⦌, a = b := fun a b =>
    SSet.yonedaEquiv.symm.injective SSet.stdSimplex.ext₀
  exact coherentIso_x₀_ne_x₁ ((mono_iff_injective _).1 h0 (hsub _ _))

/-! ### Fibrant local objects and fibrations -/

/-- A simplicial set `K`, made a levelwise discrete Δ-space, is a fibrant local object for the
Segal maps and the completeness map (a complete Segal space) exactly when its simplices compose
uniquely (every `a`-simplex and `b`-simplex, the last vertex of the first being the first vertex
of the second, are the two ends of exactly one `(a + b)`-simplex) and every map from the nerve
of the walking isomorphism to `K` factors through the point, in exactly one way. -/
theorem isLocal_completeSegalMaps_discrete_iff (K : SSet.{0}) :
    IsLocal completeSegalMaps (K ⋙ Functor.const SimplexCategoryᵒᵖ) ↔
      (∀ (a b : ℕ) (p : K _⦋a⦌) (q : K _⦋b⦌),
        K.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op p =
          K.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op q →
        ∃! z : K _⦋a + b⦌, K.map (SimplexCategory.subinterval 0 a (by omega)).op z = p ∧
          K.map (SimplexCategory.subinterval a b le_rfl).op z = q) ∧
        Function.Bijective fun v : Δ[0] ⟶ K =>
          SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v := by
  constructor
  · intro hZ
    have key : ∀ ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B), completeSegalMaps s →
        Function.Bijective fun ψ : B ⟶ K ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ :=
      fun A B s hs => (weakEquivalences_mappingSpacePrecomp_iff s K).1 (hZ.2 s hs)
    exact ⟨fun a b => (bijective_comp_deltaSegalLocalizer_iff K a b).1
        (key _ (Or.inl (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)))),
      (bijective_whiskerRight_comp_iff _ _).1 (key _ (Or.inr (MorphismProperty.ofHoms.mk ())))⟩
  · rintro ⟨hseg, hcomp⟩
    refine ⟨injectiveFibrations_disc _, fun A B s hs =>
      (weakEquivalences_mappingSpacePrecomp_iff s K).2 ?_⟩
    rcases hs with ⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩
    · exact (bijective_comp_deltaSegalLocalizer_iff K a b).2 (hseg a b)
    · exact (bijective_whiskerRight_comp_iff _ _).2 hcomp

/-- Every simplicial set, made a levelwise discrete Δ-space, is fibrant in the injective model
structure, before the localization. -/
theorem injectiveFibrations_terminal_from_discrete (K : SSet.{0}) :
    injectiveFibrations SimplexCategoryᵒᵖ
      (terminal.from (K ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  injectiveFibrations_disc K

/-- Example: the nerve of a partial order `P` (its chains `x₀ ≤ ⋯ ≤ xₙ`), made a levelwise
discrete Δ-space, is a fibrant local object: chains compose, and an isomorphism of a partial
order is an identity. -/
theorem isLocal_completeSegalMaps_nerve (P : Type) [PartialOrder P] :
    IsLocal completeSegalMaps
      (relNerve (fun x y : P => x ≤ y) ⋙ Functor.const SimplexCategoryᵒᵖ) :=
  (isLocal_completeSegalMaps_discrete_iff _).2
    ⟨relNerve_existsUnique_filler fun _ _ _ => le_trans,
      bijective_from_coherentIso_comp_relNerve fun _ _ => le_antisymm⟩

/-- Example: the nerve of a partial order is fibrant in the Rezk model structure. -/
theorem rezkModelStructure_fibrations_nerve (P : Type) [PartialOrder P] :
    rezkModelStructure.2.2 (terminal.from
      (relNerve (fun x y : P => x ≤ y) ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  localFibrations_of_isLocal_discrete _ _ (isLocal_completeSegalMaps_nerve P)

/-- Example: a set, as a constant levelwise discrete Δ-space, is fibrant in the Rezk model
structure. -/
theorem rezkModelStructure_fibrations_const (T : Type) :
    rezkModelStructure.2.2 (terminal.from
      ((Functor.const SimplexCategoryᵒᵖ).obj T ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  rezkModelStructure_fibrations_eq_localFibrations ▸ localFibrations_rezk_const T

/-- Example: the empty Δ-space is fibrant in the Rezk model structure. -/
theorem rezkModelStructure_fibrations_empty :
    rezkModelStructure.2.2
      (terminal.from ((Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{0})) :=
  rezkModelStructure_fibrations_eq_localFibrations ▸ localFibrations_empty_rezk

/-- Non-example (completeness): the nerve of the groupoid with two objects and exactly one
morphism between any two of them (the chains of the relation on the truth values that always
holds) is not a fibrant local object, although it is injectively fibrant and its simplices
compose uniquely: the walking isomorphism maps to it without being constant. -/
theorem not_isLocal_completeSegalMaps_chaotic :
    ¬ IsLocal completeSegalMaps
      (relNerve (fun _ _ : Bool => True) ⋙ Functor.const SimplexCategoryᵒᵖ) := fun h =>
  not_bijective_from_coherentIso_comp_relNerve_top
    ((isLocal_completeSegalMaps_discrete_iff _).1 h).2

/-- Non-example (Segal maps): the union of the two edges `0 → 1` and `1 → 2` of the triangle
(the chains of the relation `i ≤ j ≤ i + 1` on `{0, 1, 2}`) is not a fibrant local object,
although it is injectively fibrant: the two edges have no composite. -/
theorem not_isLocal_completeSegalMaps_steps :
    ¬ IsLocal completeSegalMaps (relNerve stepRel ⋙ Functor.const SimplexCategoryᵒᵖ) := fun h =>
  not_relNerve_stepRel_filler (((isLocal_completeSegalMaps_discrete_iff _).1 h).1 1 1)

/-- A fibration of the Rezk model structure lifts against every monomorphism that is a weak
equivalence. -/
theorem hasLiftingProperty_of_rezkModelStructure_fibrations
    {A B X Y : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {i : A ⟶ B} {p : X ⟶ Y} [Mono i]
    (hi : rezkModelStructure.2.1 i) (hp : rezkModelStructure.2.2 p) : HasLiftingProperty i p :=
  hp i ⟨(rezkModelStructure_cofibrations_eq_monomorphisms ▸
    (inferInstance : Mono i) : rezkModelStructure.1 i), hi⟩

/-- Non-example: the section `Y_[0] ⟶ E` of the completeness map is not a fibration of the Rezk
model structure. It is a cofibration and a weak equivalence, so a fibration of this kind would
lift against itself and be an isomorphism; but `E` has two vertices. -/
theorem not_rezkModelStructure_fibrations_section :
    ¬ rezkModelStructure.2.2 (discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) := by
  intro h
  have := h _ ⟨rezkModelStructure_cofibrations_section, rezkModelStructure_weakEquivalences_section⟩
  have sq : CommSq (𝟙 (discrete.obj Δ[0]))
      (discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀))
      (discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀))
      (𝟙 (discrete.obj SSet.coherentIso)) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have e := congrArg (fun φ : discrete.obj SSet.coherentIso ⟶ discrete.obj SSet.coherentIso =>
    (φ.app (op ⦋0⦌)).app (op ⦋0⦌) SSet.coherentIso.x₁) sq.fac_right
  have e' : (SSet.yonedaEquiv.symm SSet.coherentIso.x₀).app (op ⦋0⦌)
      ((sq.lift.app (op ⦋0⦌)).app (op ⦋0⦌) SSet.coherentIso.x₁) = SSet.coherentIso.x₁ := e
  have key : ∀ y : (Δ[0] : SSet.{0}) _⦋0⦌,
      (SSet.yonedaEquiv.symm SSet.coherentIso.x₀).app (op ⦋0⦌) y = SSet.coherentIso.x₀ :=
    fun y => by rw [SSet.yonedaEquiv_symm_zero, const_app_vertex]
  exact coherentIso_x₀_ne_x₁ ((key _).symm.trans e')

end CategoryTheory.SimplicialPresheaf
