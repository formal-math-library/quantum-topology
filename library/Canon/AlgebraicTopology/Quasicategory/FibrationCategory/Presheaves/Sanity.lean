import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Presheaves
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.InfinityCat.CoherentNerveInitial
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe w u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialCategory EnrichedCategory EnrichedOrdinaryCategory Opposite

namespace SSet.PresheavesSanity

/-- Every simplicial set has at most one map to `Y` when all simplices of `Y` are unique. -/
lemma subsingleton_hom {Z Y : SSet.{u}} (hY : ∀ k, Subsingleton (Y.obj k)) :
    Subsingleton (Z ⟶ Y) :=
  ⟨fun f g => by ext k z; exact (hY k).elim _ _⟩

/-- Simplices are unique in `Y` when maps into `Y` are unique. -/
lemma subsingleton_obj {Y : SSet.{u}} (hY : ∀ Z : SSet.{u}, Subsingleton (Z ⟶ Y))
    (k : SimplexCategoryᵒᵖ) : Subsingleton (Y.obj k) := by
  obtain ⟨k⟩ := k
  exact ⟨fun s t => yonedaEquiv.symm.injective ((hY _).elim _ _)⟩

/-- The mapping spaces of a simplicial set with unique simplices have unique simplices. -/
lemma subsingleton_homSpace {Y : SSet.{u}} (hY : ∀ k, Subsingleton (Y.obj k)) (a b : Y _⦋0⦌)
    (k : SimplexCategoryᵒᵖ) : Subsingleton ((Y.homSpace a b).obj k) := by
  refine subsingleton_obj (fun Z => ⟨fun f g => pullback.hom_ext ?_ ?_⟩) k
  · exact uncurry_injective ((subsingleton_hom hY).elim _ _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Iterated loop spaces of a pointed simplicial set with unique simplices. -/
lemma subsingleton_iteratedLoopSpace (X : PointedSSet.{u}) (hX : ∀ k, Subsingleton (X.right.obj k))
    (n : ℕ) : ∀ k : SimplexCategoryᵒᵖ,
      Subsingleton ((PointedSSet.iteratedLoopSpace X n).right.obj k) := by
  induction n with
  | zero => exact hX
  | succ n ih => exact subsingleton_homSpace ih _ _

/-- Test (7.8.2): an object of `S` whose Kan complex is the point `Δ⁰` (one simplex in each
degree) is discrete. -/
theorem isDiscrete_of_subsingleton (x : infinityCategoryOfSpaces.{w} _⦋0⦌)
    (hx : ∀ k, Subsingleton ((simplexSpace x 0).obj k)) :
    infinityCategoryOfSpaces.IsDiscrete x := by
  intro v n
  refine ⟨fun a b => ?_⟩
  have h := subsingleton_iteratedLoopSpace
    (Under.mk ((simplexSpace x 0).unitHomEquiv.symm v)) hx (n + 1) (op ⦋0⦌)
  obtain ⟨a, rfl⟩ := π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b
  exact congrArg π₀.mk (h.elim a b)

/-- Degenerate case (7.8.2 with `I = ∅`): an object of `S` whose Kan complex is empty is
discrete. -/
theorem isDiscrete_of_isEmpty (x : infinityCategoryOfSpaces.{w} _⦋0⦌)
    (hx : IsEmpty ((simplexSpace x 0) _⦋0⦌)) : infinityCategoryOfSpaces.IsDiscrete x :=
  fun v => isEmptyElim v

/-- Degenerate case: for the embedding `ȷ`, the source of `ȷ(𝟙 ∅)` is the empty space. -/
theorem isEmpty_simplexSpace_of_isDiscreteSpacesEmbedding
    (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) (hj : IsDiscreteSpacesEmbedding j) :
    IsEmpty ((simplexSpace (j.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 (PEmpty.{w + 1} : Type w)))) 0) _⦋0⦌) := by
  obtain ⟨e₀, -, -⟩ := hj (𝟙 (PEmpty.{w + 1} : Type w))
  exact ⟨fun v => (nerveEquiv (e₀.hom.app (op ⦋0⦌) v)).as.elim⟩

/-- The value of a constant map at a vertex. -/
lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext i; fin_cases i; rfl]
  simp only [op_id, Functor.map_id_apply]

/-- Agreement (7.8.5.1 is levelwise): evaluating `ȷ(F)` at an object `a` of `Aᵒᵖ` gives
`j(F(a))`. -/
theorem evalAt_presheafEmbedding (A : Type (w + 1)) [SmallCategory A]
    (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) (a : Aᵒᵖ) (F : Aᵒᵖ ⥤ Type w) :
    (evalAt (K := nerve Aᵒᵖ) infinityCategoryOfSpaces.{w} (nerveEquiv.symm a)).app (op ⦋0⦌)
        ((presheafEmbedding A j).app (op ⦋0⦌) (nerveEquiv.symm F)) =
      j.app (op ⦋0⦌) (nerveEquiv.symm (F.obj a)) := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌)
      ((nerveEquiv.symm a : (nerve Aᵒᵖ) _⦋0⦌), (nerveEquiv.symm F : (nerve (Aᵒᵖ ⥤ Type w)) _⦋0⦌)))
    (whiskerLeft_curry_ihom_ev_app (nerve Aᵒᵖ) _ (nerveEvaluation A ≫ j))
  have h₀ := const_app_zero (X := (ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w})
    (Y := nerve Aᵒᵖ) (nerveEquiv.symm a) ((presheafEmbedding A j).app (op ⦋0⦌) (nerveEquiv.symm F))
  refine ((congrArg (fun v => ((ihom.ev (nerve Aᵒᵖ)).app infinityCategoryOfSpaces.{w}).app
    (op ⦋0⦌) (v, (presheafEmbedding A j).app (op ⦋0⦌) (nerveEquiv.symm F))) h₀).trans h).trans ?_
  exact congrArg (j.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- A simplex of the nerve of a discrete category is constant at its first object. -/
lemma nerve_discrete_obj {I : Type w} {n : ℕ} (x : (nerve (Discrete I)) _⦋n⦌) (k : Fin (n + 1)) :
    x.obj k = x.obj 0 :=
  Discrete.ext (Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le k)))).symm

/-- Simplices of the nerve of a discrete category with the same first object agree. -/
lemma nerve_discrete_ext {I : Type w} {n : ℕ} {x y : (nerve (Discrete I)) _⦋n⦌}
    (h : x.obj 0 = y.obj 0) : x = y := by
  refine CategoryTheory.Functor.ext (fun k => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  exact (nerve_discrete_obj x k).trans (h.trans (nerve_discrete_obj y k).symm)

/-- The first object of the simplex `g : Δ[n] ⟶ N(Discrete I)`. -/
def discreteValue {I : Type w} {n : ℕ} (g : Δ[n] ⟶ nerve (Discrete I)) : Discrete I :=
  (yonedaEquiv g).obj 0

/-- A face of a simplex of `N(Discrete I)` has the same first object. -/
lemma discreteValue_δ_comp {I : Type w} {n : ℕ} (a : Fin (n + 2))
    (g : Δ[n + 1] ⟶ nerve (Discrete I)) : discreteValue (stdSimplex.δ a ≫ g) = discreteValue g := by
  unfold discreteValue
  rw [stdSimplex.yonedaEquiv_δ_comp]
  exact nerve_discrete_obj (yonedaEquiv g) ((SimplexCategory.δ a).toOrderHom 0)

/-- Simplices of `N(Discrete I)` are determined by their first object. -/
lemma hom_ext_nerve_discrete {I : Type w} {n : ℕ} {g h : Δ[n] ⟶ nerve (Discrete I)}
    (e : discreteValue g = discreteValue h) : g = h :=
  yonedaEquiv.injective (nerve_discrete_ext e)

/-- The nerve of a discrete category is a Kan complex; a horn in it is constant (every
horn is connected and `N(Discrete I)` has constant simplices). -/
instance kanComplex_nerve_discrete (I : Type w) : KanComplex (nerve (Discrete I)) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne _ _⟩
  let c := discreteValue (f j₀ hj₀)
  refine ⟨yonedaEquiv.symm ((Functor.const (Fin (n + 2))).obj c), fun j hj => ?_⟩
  apply hom_ext_nerve_discrete
  rw [discreteValue_δ_comp]
  change c = _
  cases n with
  | zero =>
    have : j = j₀ := by omega
    subst this; rfl
  | succ n =>
    rcases lt_trichotomy j₀ j with h | h | h
    · have := congrArg discreteValue (hf j₀ j hj₀ hj h)
      rwa [discreteValue_δ_comp, discreteValue_δ_comp] at this
    · subst h; rfl
    · have := congrArg discreteValue (hf j j₀ hj hj₀ h)
      rw [discreteValue_δ_comp, discreteValue_δ_comp] at this
      exact this.symm

/-- The functor `I ↦ N(Discrete I)` from sets to Kan complexes. -/
noncomputable def discreteSpaces : Type w ⥤ ObjectProperty.FullSubcategory
    (KanComplex : ObjectProperty SSet.{w}) :=
  ObjectProperty.lift _ (typeToCat ⋙ nerveFunctor) fun I => kanComplex_nerve_discrete I

section Strict

variable {D : Type*} [Category.{u} D] [SimplicialCategory D] {J : Type u} [LinearOrder J]

/-- The hom-map of the simplicial functor of a strict functor `F : J ⥤ D`. -/
noncomputable def strictHomMap (F : J ⥤ D) (i j : SimplicialThickening J) :
    (i ⟶[SSet] j) ⟶ (F.obj i.as ⟶[SSet] F.obj j.as) :=
  if h : i.as ≤ j.as then toUnit _ ≫ eHomEquiv SSet (F.map (homOfLE h)) else
    { app n := ↾fun x => (h (SimplicialThickening.Path.le (x.obj 0))).elim
      naturality _ _ _ := by ext x; exact (h (SimplicialThickening.Path.le (x.obj 0))).elim }

/-- On `i ≤ j` the hom-map is constant at the vertex `F (i ≤ j)`. -/
lemma strictHomMap_of_le (F : J ⥤ D) (i j : SimplicialThickening J) (h : i.as ≤ j.as) :
    strictHomMap F i j = toUnit _ ≫ eHomEquiv SSet (F.map (homOfLE h)) := by
  unfold strictHomMap
  exact dif_pos h

/-- The value of the hom-map at a vertex. -/
lemma strictHomMap_app_zero (F : J ⥤ D) (i j : SimplicialThickening J) (h : i.as ≤ j.as)
    (x : (i ⟶[SSet] j) _⦋0⦌) :
    (strictHomMap F i j).app (op ⦋0⦌) x = homEquiv' _ _ (F.map (homOfLE h)) := by
  rw [strictHomMap_of_le F i j h]
  rfl

/-- The simplicial functor `SimplicialThickening J ⥤ D` of a strict functor. -/
noncomputable def strictFunctor (F : J ⥤ D) :
    EnrichedFunctor SSet (SimplicialThickening J) D where
  obj i := F.obj i.as
  map i j := strictHomMap F i j
  map_id i := by
    rw [strictHomMap_of_le F i i le_rfl, ← Category.assoc, toUnit_unique (_ ≫ _) (𝟙 _),
      Category.id_comp, show homOfLE (le_refl i.as) = 𝟙 i.as from Subsingleton.elim _ _,
      F.map_id, eHomEquiv_id]
  map_comp i j k := by
    by_cases hij : i.as ≤ j.as
    · by_cases hjk : j.as ≤ k.as
      · rw [strictHomMap_of_le F i j hij, strictHomMap_of_le F j k hjk,
          strictHomMap_of_le F i k (hij.trans hjk), ← Category.assoc,
          toUnit_unique (_ ≫ _) (toUnit _),
          show homOfLE (hij.trans hjk) = homOfLE hij ≫ homOfLE hjk from Subsingleton.elim _ _,
          F.map_comp, eHomEquiv_comp, ← tensorHom_comp_tensorHom, Category.assoc]
        have e : toUnit ((i ⟶[SSet] j) ⊗ (j ⟶[SSet] k)) ≫ (λ_ (𝟙_ SSet)).inv =
            toUnit _ ⊗ₘ toUnit _ := by
          apply CartesianMonoidalCategory.hom_ext <;> exact toUnit_unique _ _
        rw [reassoc_of% e]
      · ext n ⟨x, y⟩
        exact (hjk (SimplicialThickening.Path.le (y.obj 0))).elim
    · ext n ⟨x, y⟩
      exact (hij (SimplicialThickening.Path.le (x.obj 0))).elim

/-- Strict functors are compatible with restriction along monotone maps. -/
lemma functor_comp_strictFunctor {K : Type u} [LinearOrder K] (g : K →o J) (F : J ⥤ D) :
    (SimplicialThickening.functor g).comp SSet (strictFunctor F) =
      strictFunctor (g.monotone.functor ⋙ F) := by
  refine EnrichedFunctor.ext _ (h_obj := fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  show nerveMap (SimplicialThickening.functorMap g i j) ≫
      strictHomMap F ⟨g i.as⟩ ⟨g j.as⟩ = strictHomMap (g.monotone.functor ⋙ F) i j
  by_cases h : i.as ≤ j.as
  · rw [strictHomMap_of_le F _ _ (g.monotone h), strictHomMap_of_le _ i j h, ← Category.assoc,
      toUnit_unique (_ ≫ _) (toUnit _)]
    rfl
  · ext n x
    exact (h (SimplicialThickening.Path.le (x.obj 0))).elim

end Strict

/-- The strict functor `ULift (Fin (n + 1)) ⥤ Kan`, `k ↦ N(Discrete (F k))`, of an
`n`-simplex `F` of `N(set)`. -/
noncomputable def discreteSpacesDiagram {n : ℕ} (F : ComposableArrows (Type w) n) :
    ULift.{w} (Fin (n + 1)) ⥤
      ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{w}) :=
  (show Monotone (ULift.down : ULift.{w} (Fin (n + 1)) → Fin (n + 1)) from fun _ _ h => h).functor ⋙
    F ⋙ discreteSpaces

/-- `j₀ : N(set) ⟶ S`, the strict nerve of `I ↦ N(Discrete I)`; an `n`-simplex `F` goes to
the simplicial functor of `k ↦ N(Discrete (F k))` whose higher homotopies are identities. -/
noncomputable def discreteSpacesEmbedding : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w} where
  app n := ↾fun F => strictFunctor (discreteSpacesDiagram (n := n.unop.len) F)
  naturality m n f := by
    ext F
    exact (functor_comp_strictFunctor f.unop.toOrderHom.uliftMap (discreteSpacesDiagram F)).symm

/-- Test (7.8.3, existence): `IsDiscreteSpacesEmbedding` is satisfiable; `j₀` sends a map of
sets `f` to `N(Discrete f)`, with identity isomorphisms at both ends. -/
theorem isDiscreteSpacesEmbedding_discreteSpacesEmbedding :
    IsDiscreteSpacesEmbedding discreteSpacesEmbedding.{w} := by
  intro I J f
  refine ⟨Iso.refl (nerve (Discrete I)), Iso.refl (nerve (Discrete J)), ?_⟩
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  show ((homEquiv' _ _).symm ((strictHomMap (discreteSpacesDiagram (ComposableArrows.mk₁ f))
    ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm edgePath))).hom = _
  have key := strictHomMap_app_zero (discreteSpacesDiagram.{w} (ComposableArrows.mk₁ f)) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩
    (show ULift.up.{w} (0 : Fin 2) ≤ ULift.up 1 from Fin.zero_le _) (nerveEquiv.symm edgePath)
  refine (congrArg (fun m => InducedCategory.Hom.hom ((homEquiv' _ _).symm m))
    key).trans ?_
  rw [Equiv.symm_apply_apply]
  rfl

/-- Test (7.8.3, existence): an embedding of sets as discrete spaces exists. -/
theorem exists_isDiscreteSpacesEmbedding :
    ∃ j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}, IsDiscreteSpacesEmbedding j :=
  ⟨_, isDiscreteSpacesEmbedding_discreteSpacesEmbedding⟩

/-- Characterisation: each value `ρ(F)` of a comparison functor is universal among the functors on
`Y` under `ȷ(F)`, for every simplicial set `Y`. -/
theorem isUniversalUnit_of_isComparisonFunctor (A : Type (w + 1)) [SmallCategory A]
    {Y : SSet.{w + 1}} (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) (τ : nerve Aᵒᵖ ⟶ Y)
    (ρ : nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom Y).obj infinityCategoryOfSpaces.{w})
    (hρ : IsComparisonFunctor A j τ ρ) (F : (nerve (Aᵒᵖ ⥤ Type w)) _⦋0⦌) :
    ∃ η, IsUniversalUnit τ (ihomVertexMap ((presheafEmbedding A j).app _ F))
      (ihomVertexMap (ρ.app _ F)) η := by
  obtain ⟨L, η, -, -, hL, rfl⟩ := hρ
  exact ⟨_, hL _⟩

/-- Characterisation: over a quasi-category `Y` each value `ρ(F)` of a comparison functor is a left
Kan extension of `ȷ(F)` along `τ`. -/
theorem isLeftKanExtension_of_isComparisonFunctor (A : Type (w + 1)) [SmallCategory A]
    {Y : SSet.{w + 1}} [Quasicategory Y] (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w})
    (τ : nerve Aᵒᵖ ⟶ Y) (ρ : nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom Y).obj infinityCategoryOfSpaces.{w})
    (hρ : IsComparisonFunctor A j τ ρ) (F : (nerve (Aᵒᵖ ⥤ Type w)) _⦋0⦌) :
    ∃ η, IsLeftKanExtension τ (ihomVertexMap ((presheafEmbedding A j).app _ F))
      (ihomVertexMap (ρ.app _ F)) η :=
  (isUniversalUnit_of_isComparisonFunctor A j τ ρ hρ F).imp fun _ h =>
    ⟨inferInstance, inferInstance, quasicategory_infinityCategoryOfSpaces, h⟩

/-- Characterisation: a comparison functor factors through `ȷ`, so presheaves with the same image
under `ȷ` have the same image under `ρ`. -/
theorem eq_of_isComparisonFunctor (A : Type (w + 1)) [SmallCategory A]
    {Y : SSet.{w + 1}} (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) (τ : nerve Aᵒᵖ ⟶ Y)
    (ρ : nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom Y).obj infinityCategoryOfSpaces.{w})
    (hρ : IsComparisonFunctor A j τ ρ) (F F' : (nerve (Aᵒᵖ ⥤ Type w)) _⦋0⦌)
    (h : (presheafEmbedding A j).app _ F = (presheafEmbedding A j).app _ F') :
    ρ.app _ F = ρ.app _ F' := by
  obtain ⟨L, η, -, -, -, rfl⟩ := hρ
  exact congrArg (L.app (op ⦋0⦌)) h

/-- Edge-level consequence (7.8.7.1): the unit of a comparison functor restricts along `ȷ` to a
transformation `ȷ ⟶ τ^* ∘ ρ` of functors on all of `N(Hom(Aᵒᵖ, set))`, not only at vertices. -/
theorem exists_transformation_of_isComparisonFunctor (A : Type (w + 1)) [SmallCategory A]
    {Y : SSet.{w + 1}} (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) (τ : nerve Aᵒᵖ ⟶ Y)
    (ρ : nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom Y).obj infinityCategoryOfSpaces.{w})
    (hρ : IsComparisonFunctor A j τ ρ) :
    ∃ θ : Δ[1] ⊗ nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w},
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ θ = presheafEmbedding A j ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ θ =
        ρ ≫ eHomWhiskerRight SSet τ infinityCategoryOfSpaces.{w} := by
  obtain ⟨L, η, h₀, h₁, -, rfl⟩ := hρ
  have key (i : Fin 2) : lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      Δ[1] ◁ presheafEmbedding A j ≫ η =
        presheafEmbedding A j ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ η := by
    rw [lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.id_comp, Category.comp_id]
  refine ⟨Δ[1] ◁ presheafEmbedding A j ≫ η, ?_, ?_⟩
  · rw [key, h₀, Category.comp_id]
  · rw [key, h₁]
    exact (Category.assoc _ _ _).symm

/-- Edge-level consequence: for an edge `α : F ⟶ G` of `N(Hom(Aᵒᵖ, set))` there is a square
`Δ¹ × Δ¹ ⟶ Hom(N(Aᵒᵖ), S)` with edges `ȷ(α)` on `{0} × Δ¹` and `τ^* ρ(α)` on `{1} × Δ¹`. -/
theorem exists_square_of_isComparisonFunctor (A : Type (w + 1)) [SmallCategory A]
    {Y : SSet.{w + 1}} (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) (τ : nerve Aᵒᵖ ⟶ Y)
    (ρ : nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom Y).obj infinityCategoryOfSpaces.{w})
    (hρ : IsComparisonFunctor A j τ ρ) (α : Δ[1] ⟶ nerve (Aᵒᵖ ⥤ Type w)) :
    ∃ s : Δ[1] ⊗ Δ[1] ⟶ (ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w},
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s = α ≫ presheafEmbedding A j ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s =
        α ≫ ρ ≫ eHomWhiskerRight SSet τ infinityCategoryOfSpaces.{w} := by
  obtain ⟨θ, h₀, h₁⟩ := exists_transformation_of_isComparisonFunctor A j τ ρ hρ
  have key (i : Fin 2) : lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ Δ[1] ◁ α ≫ θ =
      α ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ θ := by
    rw [lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.id_comp, Category.comp_id]
  exact ⟨Δ[1] ◁ α ≫ θ, by rw [key, h₀], by rw [key, h₁]; rfl⟩

open InfinityCat in
/-- Over a map `G`, the identity arrow of the image of `z` is an initial arrow from it to a
value of `G` when `z` is initial over `G`. -/
lemma exists_isHomInitial_comma {P Q : SSet.{u}} [Quasicategory Q] (G : P ⟶ Q) {z : P _⦋0⦌}
    (hz : IsInitialOver G z) :
    ∃ v : (comma (const (G.app _ z) : Δ[0] ⟶ Q) G) _⦋0⦌,
      commaCylinder (yonedaEquiv.symm v) = const (G.app _ z) ∧
        yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ = const z ∧ IsHomInitial _ v := by
  obtain ⟨f, hf, hfe⟩ := exists_commaCylinder_eq (T := Δ[0]) (p := (const (G.app _ z) : Δ[0] ⟶ Q))
    (q := G) (lift (𝟙 _) (const z)) (const (G.app _ z)) (by simp only [comp_const])
    (by rw [lift_snd_assoc, comp_const, const_comp])
  refine ⟨yonedaEquiv f, by rw [Equiv.symm_apply_apply, hf],
    by rw [Equiv.symm_apply_apply, reassoc_of% hfe, lift_snd],
    IsStronglyInitial.isHomInitial fun n σ hσ => ?_⟩
  have hv : yonedaEquiv.symm (boundaryVertex n 0) ≫ σ = f := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hσ]
  let g := σ ≫ comma.toProd _ G ≫ snd _ _
  have hg : yonedaEquiv.symm (boundaryVertex n 0) ≫ g = const z := by
    rw [reassoc_of% hv, reassoc_of% hfe, lift_snd]
  let s : (∂Δ[n + 1] : SSet.{u}) ⟶ underObjects (𝟙 Q) (G.app _ z) :=
    underObjects.mk (g ≫ G) (commaCylinder σ) (by rw [ι₀_commaCylinder]; simp only [comp_const])
      (by rw [ι₁_commaCylinder, Category.comp_id]; simp only [g, Category.assoc])
  obtain ⟨l, hl⟩ := underObjects.isStronglyInitial_mk_const (G.app _ z) n s (by
      apply yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_comp]
      refine underObjects.hom_ext ?_ ?_
      · rw [Category.assoc, underObjects.mk_base, reassoc_of% hg, const_comp, underObjects.mk_base]
      · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← commaCylinder_comp, hv, hf,
          underObjects.homotopy_mk])
  obtain ⟨m, hm, hmG⟩ := hz n g (l ≫ underObjects.base _ _)
    (by rw [reassoc_of% hl, underObjects.mk_base]) (by
      apply yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp, hg, yonedaEquiv_symm_zero])
  obtain ⟨r, hr, hre⟩ := exists_commaCylinder_eq (p := (const (G.app _ z) : Δ[0] ⟶ Q)) (q := G)
    (lift (stdSimplex.isTerminalObj₀.from _) m) (underObjects.homotopy l)
    (by rw [(underObjects.homotopy_ends l).1]; simp only [comp_const])
    (by rw [(underObjects.homotopy_ends l).2, lift_snd_assoc, hmG, Category.comp_id])
  refine ⟨r, comma_hom_ext ?_ ?_⟩
  · rw [commaCylinder_comp, hr, ← underObjects.homotopy_comp, hl, underObjects.homotopy_mk]
  · rw [Category.assoc, hre]
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, hm, Category.assoc]

/-- The constant map at a vertex of a functor category, curried. -/
lemma curry_fst_ihomVertexMap {D E : SSet.{u}} (T : SSet.{u}) (Φ : ((ihom D).obj E) _⦋0⦌) :
    curry (fst D T ≫ ihomVertexMap Φ) = const Φ := by
  rw [← comp_const (stdSimplex.isTerminalObj₀.from T) Φ, ← yonedaEquiv_symm_zero]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, ihomVertexMap, ← Category.assoc]
  congr 1

/-- The component at `Φ` of the identity transformation is the identity of `Φ`. -/
lemma ihomTransformationAt_snd {D E : SSet.{u}} (Φ : ((ihom D).obj E) _⦋0⦌) :
    ihomTransformationAt (snd Δ[1] ((ihom D).obj E)) Φ = snd Δ[1] D ≫ ihomVertexMap Φ := by
  rw [ihomTransformationAt, lift_snd, ← curry_fst_ihomVertexMap, uncurry_curry, lift_fst_assoc]

open InfinityCat in
/-- A functor `Ψ` on `Y` that is initial over the restriction along `τ : D ⟶ Y` is universal
under its restriction, with the identity as unit. -/
lemma isUniversalUnit_of_isInitialOver {D Y E : SSet.{u}} [Quasicategory E] (τ : D ⟶ Y)
    {Ψ : ((ihom Y).obj E) _⦋0⦌} (h : IsInitialOver (eHomWhiskerRight SSet τ E) Ψ)
    {Φ : ((ihom D).obj E) _⦋0⦌} (hΦ : (eHomWhiskerRight SSet τ E).app _ Ψ = Φ) :
    IsUniversalUnit τ (ihomVertexMap Φ) (ihomVertexMap Ψ)
      (ihomTransformationAt (snd Δ[1] ((ihom D).obj E)) Φ) := by
  obtain ⟨v, hv, hv', hi⟩ := exists_isHomInitial_comma (eHomWhiskerRight SSet τ E) h
  rw [IsUniversalUnit, ihomTransformationAt_snd, lift_snd_assoc, curry_fst_ihomVertexMap,
    curry_fst_ihomVertexMap, curry_fst_ihomVertexMap]
  subst hΦ
  refine ⟨v, uncurry_injective (eq_of_lift_snd_fst_comp_eq ?_), hv', hi⟩
  rw [uncurry_curry]
  exact hv.trans (comp_const _ _).symm

/-- Characterisation: a functor `L` that is right inverse to the restriction along `τ`, and whose
values are initial over it, gives the comparison functor `ȷ ≫ L`, for every simplicial set `Y`. -/
theorem isComparisonFunctor_of_isInitialOver (A : Type (w + 1)) [SmallCategory A] {Y : SSet.{w + 1}}
    (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) (τ : nerve Aᵒᵖ ⟶ Y)
    (L : (ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w} ⟶
      (ihom Y).obj infinityCategoryOfSpaces.{w})
    (hL : L ≫ eHomWhiskerRight SSet τ infinityCategoryOfSpaces.{w} = 𝟙 _)
    (h : ∀ Φ, InfinityCat.IsInitialOver (eHomWhiskerRight SSet τ infinityCategoryOfSpaces.{w})
      (L.app _ Φ)) : IsComparisonFunctor A j τ (presheafEmbedding A j ≫ L) :=
  have := quasicategory_infinityCategoryOfSpaces.{w}
  ⟨L, snd _ _, lift_snd _ _, (lift_snd _ _).trans hL.symm, fun Φ =>
    isUniversalUnit_of_isInitialOver τ (h Φ) (congrArg (fun f => f.app (op ⦋0⦌) Φ) hL), rfl⟩

/-- Example `τ = 𝟙`: `ȷ` itself is a comparison functor along the identity. -/
theorem isComparisonFunctor_id (A : Type (w + 1)) [SmallCategory A]
    (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) :
    IsComparisonFunctor A j (𝟙 _) (presheafEmbedding A j) := by
  have hid := eHomWhiskerRight_id SSet (nerve Aᵒᵖ) infinityCategoryOfSpaces.{w}
  rw [← Category.comp_id (presheafEmbedding A j)]
  refine isComparisonFunctor_of_isInitialOver A j _ (𝟙 _) ((Category.id_comp _).trans hid)
    fun Φ n σ ρ hσ _ => ⟨ρ, ?_, ?_⟩
  · rw [← hσ, hid]
    exact Category.comp_id _
  · rw [hid]
    exact Category.comp_id _

/-- Restriction along `f` as precomposition. -/
lemma eHomWhiskerRight_eq_pre {D D' E : SSet.{u}} (f : D' ⟶ D) :
    eHomWhiskerRight SSet f E = (MonoidalClosed.pre f).app E := by
  have h₁ := curry_comp_eHomWhiskerRight f ((ihom.ev D).app E)
  have h₂ := curry_pre_app f ((ihom.ev D).app E)
  rw [← uncurry_id_eq_ev, curry_uncurry] at h₁ h₂
  exact (Category.id_comp _).symm.trans (h₁.trans (h₂.symm.trans (Category.id_comp _)))

/-- The empty space, the value of `j₀` at the empty set, is an initial object of `S`. -/
lemma isStronglyInitial_empty : InfinityCat.IsStronglyInitial
    (discreteSpacesEmbedding.{w}.app (op ⦋0⦌) (nerveEquiv.symm (PEmpty : Type w))) := by
  have hZ : ∀ m, IsEmpty ((nerve (Discrete (PEmpty : Type w))).obj m) :=
    fun m => ⟨fun x => (x.obj 0).as.elim⟩
  refine CoherentNerve.isStronglyInitial_of_initial (discreteSpaces.obj (PEmpty : Type w))
    (fun y d => ?_) _ rfl
  exact
    { default := ⟨fun m _ => ↾fun z => (hZ m).elim z, fun _ _ => by ext z; exact (hZ _).elim z⟩
      uniq := fun a => CategoryTheory.Functor.HomObj.ext (funext fun m => funext fun f => by
        ext z
        exact (hZ m).elim z) }

open InfinityCat in
/-- The functor of a vertex of a functor category is the one that Mathlib's Yoneda lemma
gives. -/
lemma ihomVertexMap_eq {D E : SSet.{u}} (Ψ : ((ihom D).obj E) _⦋0⦌) :
    ihomVertexMap Ψ = (homVertexEquiv D E).symm Ψ :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry (𝟙 _) Ψ).symm

open InfinityCat in
/-- Example: along the inclusion into the disjoint union with any simplicial set `Z` there is a
comparison functor: `ρ(F)` is `ȷ(F)` on `N(Aᵒᵖ)` and the empty space on `Z`. -/
theorem exists_isComparisonFunctor_coprod (A : Type (w + 1)) [SmallCategory A] (Z : SSet.{w + 1})
    (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) :
    ∃ ρ : nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom (nerve Aᵒᵖ ⨿ Z)).obj infinityCategoryOfSpaces.{w},
      IsComparisonFunctor A j coprod.inl ρ ∧ ∀ F : (nerve (Aᵒᵖ ⥤ Type w)) _⦋0⦌,
        ihomVertexMap (ρ.app _ F) = coprod.desc (ihomVertexMap ((presheafEmbedding A j).app _ F))
          (const (discreteSpacesEmbedding.app _ (nerveEquiv.symm (PEmpty : Type w)))) := by
  have := quasicategory_infinityCategoryOfSpaces.{w}
  let x := discreteSpacesEmbedding.app (op ⦋0⦌) (nerveEquiv.symm (PEmpty : Type w))
  have sq : IsPushout (Subcomplex.isInitialBot.to (nerve Aᵒᵖ)) (⊥ : Z.Subcomplex).ι
      (coprod.inl : nerve Aᵒᵖ ⟶ nerve Aᵒᵖ ⨿ Z) coprod.inr := by
    rw [Subcomplex.isInitialBot.hom_ext (⊥ : Z.Subcomplex).ι (Subcomplex.isInitialBot.to Z)]
    exact .of_is_coproduct (coprodIsCoprod (nerve Aᵒᵖ) Z) Subcomplex.isInitialBot
  let P := isPullback_pre (C := infinityCategoryOfSpaces.{w}) sq
  let L : (ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w} ⟶
      (ihom (nerve Aᵒᵖ ⨿ Z)).obj infinityCategoryOfSpaces.{w} :=
    P.lift (const (homVertexEquiv Z _ (const x))) (𝟙 _)
      ((isTerminalIhomOfIsInitial (Subcomplex.isInitialBot (X := Z)) _).hom_ext _ _)
  have h₁ : L ≫ (MonoidalClosed.pre coprod.inl).app _ = 𝟙 _ := P.lift_snd _ _ _
  have h₂ : L ≫ (MonoidalClosed.pre coprod.inr).app _ = const (homVertexEquiv Z _ (const x)) :=
    P.lift_fst _ _ _
  have hL (Φ : ((ihom (nerve Aᵒᵖ)).obj infinityCategoryOfSpaces.{w}) _⦋0⦌) :
      ihomVertexMap (L.app _ Φ) = coprod.desc (ihomVertexMap Φ) (const x) := by
    rw [ihomVertexMap_eq, ihomVertexMap_eq]
    refine coprod.hom_ext ((homVertexEquiv _ _).injective ?_) ((homVertexEquiv _ _).injective ?_)
    · rw [coprod.inl_desc, ← pre_app_homVertexEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg (fun f => f.app (op ⦋0⦌) Φ) h₁
    · rw [coprod.inr_desc, ← pre_app_homVertexEquiv, Equiv.apply_symm_apply]
      exact (congrArg (fun f => f.app (op ⦋0⦌) Φ) h₂).trans (const_app_vertex _ _)
  refine ⟨_, isComparisonFunctor_of_isInitialOver A j _ L
    (by rw [eHomWhiskerRight_eq_pre]; exact h₁) fun Φ => ?_, fun F => hL _⟩
  rw [eHomWhiskerRight_eq_pre, ← Equiv.apply_symm_apply (homVertexEquiv _ _) (L.app _ Φ),
    ← ihomVertexMap_eq]
  refine IsInitialExtension.of_isPushout sq (isInitialExtension_of_isStronglyInitial
    fun m b _ => ?_)
  rw [hL, coprod.inr_desc, const_app_vertex]
  exact isStronglyInitial_empty

/-- Example: there are comparison functors for simplicial sets `Y` that are no quasi-categories,
such as the disjoint union of `N(Aᵒᵖ)` and the horn `0 → 1 → 2`. -/
theorem exists_isComparisonFunctor_not_quasicategory (A : Type (w + 1)) [SmallCategory A]
    (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) :
    ∃ (Y : SSet.{w + 1}) (τ : nerve Aᵒᵖ ⟶ Y) (ρ : _), ¬ Quasicategory Y ∧
      IsComparisonFunctor A j τ ρ := by
  obtain ⟨ρ, hρ, -⟩ := exists_isComparisonFunctor_coprod A Λ[2, 1] j
  refine ⟨_, _, ρ, fun h => InfinityCat.EquivalenceSanity.not_quasicategory_horn_two_one.{w + 1}
    ⟨fun n i σ h₀ hn => ?_⟩, hρ⟩
  obtain ⟨l, hl⟩ := h.hornFilling' (σ ≫ coprod.inr) h₀ hn
  refine ⟨l ≫ coprod.desc (const (horn.const 0 1 (0 : Fin 3) (op ⦋0⦌))) (𝟙 _), ?_⟩
  rw [← Category.assoc, ← hl, Category.assoc, coprod.inr_desc, Category.comp_id]

/-- Characterisation: the unit `ȷ(F) ⟶ τ^* ρ(F)` carries points of `ȷ(F)(a)` to points of
`ρ(F)(τ a)`. -/
theorem nonempty_of_isComparisonFunctor (A : Type (w + 1)) [SmallCategory A]
    {Y : SSet.{w + 1}} (j : nerve (Type w) ⟶ infinityCategoryOfSpaces.{w}) (τ : nerve Aᵒᵖ ⟶ Y)
    (ρ : nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom Y).obj infinityCategoryOfSpaces.{w})
    (hρ : IsComparisonFunctor A j τ ρ) (F : (nerve (Aᵒᵖ ⥤ Type w)) _⦋0⦌) (a : (nerve Aᵒᵖ) _⦋0⦌)
    (h : Nonempty ((simplexSpace ((evalAt infinityCategoryOfSpaces.{w} a).app _
      ((presheafEmbedding A j).app _ F)) 0) _⦋0⦌)) :
    Nonempty ((simplexSpace ((evalAt infinityCategoryOfSpaces.{w} (τ.app _ a)).app _
      (ρ.app _ F)) 0) _⦋0⦌) := by
  obtain ⟨θ, h₀, h₁⟩ := exists_transformation_of_isComparisonFunctor A j τ ρ hρ
  let g := lift (𝟙 Δ[1]) (const F) ≫ θ
  let e := yonedaEquiv (g ≫ evalAt infinityCategoryOfSpaces.{w} a)
  have key (i : Fin 2) : yonedaEquiv (const (stdSimplex.obj₀Equiv.symm i) ≫ g) =
      (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ θ).app _ F := by
    rw [← yonedaEquiv_const ((lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ θ).app _ F),
      ← const_comp, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift, comp_const,
      comp_const, Category.comp_id, Category.comp_id]
  have k₀ : infinityCategoryOfSpaces.{w}.δ 1 e = (evalAt infinityCategoryOfSpaces.{w} a).app _
      ((presheafEmbedding A j).app _ F) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc,
      yonedaEquiv_comp, key, h₀]
  have k₁ : infinityCategoryOfSpaces.{w}.δ 0 e =
      (evalAt infinityCategoryOfSpaces.{w} (τ.app _ a)).app _ (ρ.app _ F) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc,
      yonedaEquiv_comp, key, h₁, eHomWhiskerRight_eq_pre, ← pre_app_comp_evalAt]
    rfl
  rw [← k₀] at h
  rw [← k₁]
  exact h.map ((infinityCategoryOfSpaces.edgeMap e).app _)

/-- Counterexample: the functor with the empty space as all values is no comparison functor, unless
`A` is empty. -/
theorem not_isComparisonFunctor_empty (A : Type (w + 1)) [SmallCategory A] [Nonempty A]
    {Y : SSet.{w + 1}} (τ : nerve Aᵒᵖ ⟶ Y) :
    ¬ IsComparisonFunctor A discreteSpacesEmbedding τ
      (curry (const (discreteSpacesEmbedding.app _ (nerveEquiv.symm (PEmpty : Type w))))) := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty A›
  let x := discreteSpacesEmbedding.app (op ⦋0⦌) (nerveEquiv.symm (PEmpty : Type w))
  let c : nerve (Aᵒᵖ ⥤ Type w) ⟶ (ihom Y).obj infinityCategoryOfSpaces.{w} := curry (const x)
  have e (y : Y _⦋0⦌) : c ≫ evalAt infinityCategoryOfSpaces.{w} y = const x := by
    rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp c,
      ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app, comp_const]
  obtain ⟨v⟩ := nonempty_of_isComparisonFunctor A _ τ _ h
    (nerveEquiv.symm ((CategoryTheory.Functor.const _).obj PUnit)) (nerveEquiv.symm (op a)) (by
      rw [evalAt_presheafEmbedding]
      exact ⟨nerveEquiv.symm (Discrete.mk PUnit.unit)⟩)
  have hx := (congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm
    ((CategoryTheory.Functor.const _).obj PUnit))) (e (τ.app _ (nerveEquiv.symm (op a))))).trans
      (const_app_vertex _ _)
  exact (nerveEquiv (hx ▸ v : (simplexSpace x 0) _⦋0⦌)).as.elim

/-- Degenerate case: over a simplicial set `X` without vertices every edge of `Hom(X, C)` is a
fibrewise weak equivalence. -/
theorem fibrewiseWeakEquivalencesOp_of_isEmpty {C : SSet.{u}} (T : FibrationData C.op)
    (X : SSet.{u}) (hX : IsEmpty (X _⦋0⦌)) : T.fibrewiseWeakEquivalencesOp X = Set.univ :=
  Set.eq_univ_of_forall fun _ x => isEmptyElim x

/-- Agreement: over `Δ⁰`, an edge of `Hom(Δ⁰, C)` is a fibrewise weak equivalence iff its value at
the vertex is a weak equivalence of `C`. -/
theorem mem_fibrewiseWeakEquivalencesOp_stdSimplex_zero_iff {C : SSet.{u}}
    (T : FibrationData C.op) (φ : ((ihom Δ[0]).obj C) _⦋1⦌) :
    φ ∈ T.fibrewiseWeakEquivalencesOp Δ[0] ↔
      opObjEquiv.symm ((evalAt C (stdSimplex.obj₀Equiv.symm 0)).app _ φ) ∈ T.weakEquivalences := by
  refine ⟨fun h => h _, fun h x => ?_⟩
  rwa [show x = stdSimplex.obj₀Equiv.symm 0 from
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)]

/-- Characterisation: the localisation `γ^X` inverts the fibrewise weak equivalences. -/
theorem inverts_of_isFibrewiseLocalization {C : SSet.{u}} [C.Quasicategory]
    (T : FibrationData C.op) (X : SSet.{u}) {L : QCat.{u}}
    (γ : (⟨(ihom X).obj C, inferInstance⟩ : QCat.{u}) ⟶ L)
    (h : T.IsFibrewiseLocalization X γ) : QCat.Inverts (T.fibrewiseWeakEquivalencesOp X) γ :=
  ((h L).2.2 γ).1 ⟨𝟙 L, ⟨Bicategory.rightUnitor γ⟩⟩

end SSet.PresheavesSanity
