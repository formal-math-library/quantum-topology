/-
The graph theory of the universal construction on all decorated cobordisms.
-/
import Canon.DGGPR.Proofs.Universal.Functor
import Canon.DGGPR.Proofs.Universal.Spanning
import Canon.Homfly.GraphBasis.Proofs.Theory.DiagramSubstitution
import Canon.Lemmas.DGGPR.Universal.GraphCategory

/-!
# The graph theory from spanning

The universal construction of the closed value on the category of all decorated cobordisms is
the Reshetikhin–Turaev graph theory, and it allows substitution in a cube, also of diagrams
deformable to drawings, as soon as every surface has finitely many fillings that span beside
every surface.

## Main definitions

* `SkeinStructure.GraphBasis.classValue`: the closed value of classes.

## Main results

* `SkeinStructure.GraphBasis.exists_graphFunctor`: the functor of a multiplicative function.
* `SkeinStructure.GraphBasis.exists_graphTheory`: the graph theory.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Universal DGGPR.Spanning TensorCat
  Canon.SpinTQFT Canon.SpinTQFT.Space
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

section Functor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {τ : (𝟙_ (GraphCob C) ⟶ 𝟙_ (GraphCob C)) → k}

/-- A functor to finite-dimensional spaces is one to all spaces. -/
theorem isGraphFunctor_forget {obj : DecoratedSurface C → FGModuleCat.{w} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (FGModuleCat.{w} k) ≅ obj DecoratedSurface.empty} (h : IsGraphFunctor obj map μ u) :
    IsGraphFunctor (fun S => (obj S).obj) (fun M => (map M).hom)
      (fun S T => (ModuleCat.isFG k).ι.mapIso (μ S T)) ((ModuleCat.isFG k).ι.mapIso u) where
  map_comp M₁ M₂ X hX := congrArg (fun e => e.hom) (h.map_comp M₁ M₂ X hX)
  μ_natural M M' X hX := congrArg (fun e => e.hom) (h.μ_natural M M' X hX)
  map_congr M M' e := congrArg (fun e => e.hom) (h.map_congr M M' e)
  map_id S I hI := congrArg (fun e => e.hom) (h.map_id S I hI)
  associativity S T U A hA := congrArg (fun e => e.hom) (h.associativity S T U A hA)
  left_unitality S A hA := congrArg (fun e => e.hom) (h.left_unitality S A hA)
  right_unitality S A hA := congrArg (fun e => e.hom) (h.right_unitality S A hA)
  braided S T A hA := congrArg (fun e => e.hom) (h.braided S T A hA)

/-- **The functor.** A multiplicative function on the classes of closed cobordisms for which
every surface has finitely many fillings that span beside every surface gives a symmetric
monoidal functor of the universal construction with finite-dimensional spaces and these
values. -/
theorem exists_graphFunctor (hmul : ∀ f g, τ (f ≫ g) = τ f * τ g) (hone : τ (𝟙 _) = 1)
    (hspans : ∀ S : GraphCob C,
      ∃ (n : ℕ) (g : Fin n → (𝟙_ (GraphCob C) ⟶ S)), SpansBeside τ g) :
    ∃ (obj : DecoratedSurface C → ModuleCat.{w} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty),
      IsGraphFunctor obj map μ u ∧ ReshetikhinTuraev.IsUniversalConstruction k (fun X => u.inv.hom ((u.hom ≫ map X).hom (1 : k))) obj map u ∧
        (∀ S, Module.Finite k (obj S)) ∧
        ∀ X : Closed C, u.hom ≫ map X ≫ u.inv =
          τ (GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := 𝟙_ (GraphCob C)) X) •
            𝟙 (𝟙_ (ModuleCat.{w} k)) := by
  have hF : ∀ S : GraphCob C, Module.Finite k (Space τ S) := fun S =>
    have ⟨_, _, hg⟩ := hspans S
    finite_of_spansBeside hmul hone hg
  have hS : ∀ S T : GraphCob C,
      Function.Surjective (TensorProduct.lift (join (τ := τ) (X := S) (Y := T))) := fun S =>
    have ⟨_, _, hg⟩ := hspans S
    surjective_join_of_spansBeside hg
  let G := coreMonoidal hF hmul hone hS
  suffices hG : IsGraphFunctor (fun S => (functor hF).obj (⟨S⟩ : GraphCob C))
      (fun M => (functor hF).map (GraphCob.homMk (S := ⟨_⟩) (T := ⟨_⟩) M))
      (fun S T => G.μIso ⟨S⟩ ⟨T⟩) G.εIso by
    refine ⟨_, _, _, _, isGraphFunctor_forget hG,
      IsUniversalConstruction.intro (isGraphFunctor_forget hG)
        (fun X => IsGraphTQFT.map_closed_eq _) (fun S => ?_) (fun S x hx => ?_),
      fun S => ((functor hF).obj ⟨S⟩).property, fun X => ?_⟩
    · rw [eq_top_iff, ← functor_span hF hmul hone (⟨S⟩ : GraphCob C), Submodule.span_le]
      rintro _ ⟨f, rfl⟩
      obtain ⟨M, rfl⟩ := GraphCob.exists_homMk f
      exact Submodule.subset_span ⟨M, rfl⟩
    · refine functor_separates hF (⟨S⟩ : GraphCob C) x fun g => ?_
      obtain ⟨M, rfl⟩ := GraphCob.exists_homMk g
      exact hx M
    · exact congrArg (fun e => e.hom) (functor_value hF hmul hone
        (GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := 𝟙_ (GraphCob C)) X))
  constructor
  case map_congr =>
    exact fun M M' e => congrArg _ (GraphCob.homMk_congr e)
  case map_id =>
    exact fun S I hI => (congrArg _ (GraphCob.ofIso_eq_homMk (S := ⟨S⟩) (T := ⟨S⟩)
      (SurfaceIso.refl S) hI).symm).trans ((functor hF).map_id _)
  case map_comp =>
    exact fun M₁ M₂ X hg => (congrArg _ (GraphCob.homMk_comp hg).symm).trans
      ((functor hF).map_comp _ _)
  case μ_natural =>
    intro S T S' T' M M' X hU
    show ((functor hF).map _ ⊗ₘ (functor hF).map _) ≫ _ = _
    rw [MonoidalCategory.tensorHom_def, Category.assoc, G.μIso_hom_natural_right,
      G.μIso_hom_natural_left_assoc, ← Functor.map_comp, ← MonoidalCategory.tensorHom_def]
    exact congrArg (fun e => _ ≫ (functor hF).map e) (GraphCob.homMk_tensor hU)
  case associativity =>
    intro S T U A hA
    refine Eq.trans ?_ (G.associativity ⟨S⟩ ⟨T⟩ ⟨U⟩)
    exact congrArg (fun e => _ ≫ _ ≫ (functor hF).map e) (GraphCob.ofIso_eq_homMk
      (S := ⟨(S.sum T).sum U⟩) (T := ⟨S.sum (T.sum U)⟩) (SurfaceIso.sumAssoc S T U) hA).symm
  case left_unitality =>
    intro S A hA
    refine (G.left_unitality ⟨S⟩).trans ?_
    exact congrArg (fun e => _ ≫ _ ≫ (functor hF).map e) (GraphCob.ofIso_eq_homMk
      (S := ⟨DecoratedSurface.empty.sum S⟩) (T := ⟨S⟩) (SurfaceIso.emptySum S) hA)
  case right_unitality =>
    intro S A hA
    refine (G.right_unitality ⟨S⟩).trans ?_
    exact congrArg (fun e => _ ≫ _ ≫ (functor hF).map e) (GraphCob.ofIso_eq_homMk
      (S := ⟨S.sum DecoratedSurface.empty⟩) (T := ⟨S⟩) (SurfaceIso.sumEmpty S) hA)
  case braided =>
    intro S T A hA
    refine Eq.trans ?_ (functor_braided hF hmul hS ⟨S⟩ ⟨T⟩)
    exact congrArg (fun e => _ ≫ (functor hF).map e) (GraphCob.ofIso_eq_homMk
      (S := ⟨S.sum T⟩) (T := ⟨T.sum S⟩) (SurfaceIso.sumComm S T) hA).symm

end Functor

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

variable (k) in
/-- The closed value of the class of a closed cobordism. -/
def classValue (θ : 𝟭 C ≅ 𝟭 C) (D : k) (f : 𝟙_ (GraphCob C) ⟶ 𝟙_ (GraphCob C)) : k :=
  Quotient.liftOn f (closedValue k θ D) fun _ _ h => closedValue_congr h

variable {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The graph theory.** When the invariant is unique and every surface has finitely many
fillings that span beside every surface, the Reshetikhin–Turaev graph theory exists, allows
substitution of deformable diagrams in a cube, has finite-dimensional spaces and has the closed
values. -/
theorem exists_graphTheory (hmod : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (huniq : HasUniqueInvariant k θ D)
    (hδ : D / gaussSum k θ (-1) ≠ 0)
    (hspans : ∀ S : GraphCob C,
      ∃ (n : ℕ) (g : Fin n → (𝟙_ (GraphCob C) ⟶ S)), SpansBeside (classValue k θ D) g) :
    ∃ (obj : DecoratedSurface C → ModuleCat.{v} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsGraphTQFT k θ D obj map μ u ∧ IsLocalTheory θ obj map μ u ∧
        HasDiagramSubstitution θ map u ∧ (∀ S, Module.Finite k (obj S)) ∧
        ∀ X : Closed C, u.hom ≫ map X ≫ u.inv =
          closedValue k θ D X • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  have hmul : ∀ f g, classValue k θ D (f ≫ g) = classValue k θ D f * classValue k θ D g :=
    fun f g => by
    obtain ⟨M, rfl⟩ := GraphCob.exists_homMk f
    obtain ⟨N, rfl⟩ := GraphCob.exists_homMk g
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M N
    rw [GraphCob.homMk_comp hX]
    exact closedValue_mul hδ hX
  have hone : classValue k θ D (𝟙 (𝟙_ (GraphCob C))) = 1 := by
    obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.refl (DecoratedSurface.empty : DecoratedSurface C))
    have e : 𝟙 (𝟙_ (GraphCob C)) = GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := 𝟙_ (GraphCob C)) A :=
      GraphCob.ofIso_eq_homMk (S := ⟨DecoratedSurface.empty⟩) (T := ⟨DecoratedSurface.empty⟩) _ hA
    exact (congrArg _ e).trans (closedValue_one hA)
  obtain ⟨obj, map, μ, u, hfun, huniv, hfin, hval⟩ := exists_graphFunctor hmul hone hspans
  have hsub : HasDiagramSubstitution θ map u := by
    intro ι _ X Y E F hF c hsum S W h
    refine IsUniversalConstruction.separates huniv _ fun N => ?_
    choose V hV using fun a => DecoratedCobordism.exists_isGluing (W a) N
    have e : ∀ a, (map N).hom (fillingVector map u (W a)) =
        closedValue k θ D (V a) • u.hom.hom 1 := fun a => by
      have h1 : u.hom ≫ map (V a) = closedValue k θ D (V a) • u.hom := by
        have h2 := congrArg (· ≫ u.hom) (hval (V a))
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp,
          Category.id_comp] at h2
        exact h2
      rw [hfun.map_comp _ _ _ (hV a)] at h1
      exact congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ obj DecoratedSurface.empty => f.hom (1 : k))
        h1
    simp only [map_sum, map_smul, e, smul_smul, ← Finset.sum_smul,
      sum_mul_closedValue_eq_zero hmod hS hD huniq hδ hF (h.glued_left hV) c hsum, zero_smul]
  refine ⟨obj, map, μ, u,
    IsGraphTQFT.intro_weightless hfun (IsUniversalConstruction.span_fillings huniv)
      (fun _ => IsUniversalConstruction.separates huniv) (fun X hc => ?_),
    ⟨hfun, huniv, ?_⟩, hsub, hfin,
    fun X => hval X⟩
  · obtain ⟨T, hT, hex, hz⟩ := exists_closedValue_eq hmod hS hD huniq X hc
    exact ⟨T, hT, hex, fun z h => (hval X).trans (congrArg (· • 𝟙 _) (hz z h))⟩
  intro ι _ X Y E c hsum S W h
  choose F hF using fun a => RibbonDiagramB.isDrawn (E a)
  exact hsub F (fun a => ⟨F a, RibbonGraphB.Diagram.IsDeformableTo.refl _, hF a⟩) c hsum W
    (IsDiagramFamily.of_isCubeFamily hF h)

end SkeinStructure.GraphBasis

end
