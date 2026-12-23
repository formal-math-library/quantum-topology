import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.TensorMorita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Cells along a map of diagrams

An assignment of cells of finite tensor categories has an image along a map of diagrams. Where the
map is a weak equivalence on spaces of 2- and 3-morphisms with fibrant ends, cells that exhaust
these spaces have images that exhaust them.
-/

universe w

open CategoryTheory Limits Simplicial Opposite

namespace Canon

open MultiSimplicialSpace

attribute [local instance] BimoduleCategory.regular

namespace TensorMoritaCells

variable {k : Type w} [Field k] {Y Z : GammaSpace.{w} 3} (η : Y ⟶ Z)

/-- The level at one point of a map of diagrams. -/
abbrev mapLevel (m : ℕ) : Y.level m ⟶ Z.level m :=
  (Functor.curry.map η).app (SegalGamma.mk m)

/-- The image of an assignment of cells along a map of diagrams. -/
def map (A : TensorMoritaCells k Y) : TensorMoritaCells k Z :=
  ⟨fun C ↦ (A.obj C).map (mapLevel η 1),
    fun M ↦ Object.map (mapHom (mapLevel η 1) _ _) (A.bimodule M),
    fun F ↦ Object.map (mapHom (mapHom (mapLevel η 1) _ _) _ _) (A.functor F),
    fun t ↦ Object.map (mapHom (mapHom (mapHom (mapLevel η 1) _ _) _ _) _ _) (A.transformation t)⟩

variable {η} {A : TensorMoritaCells k Y}

/-- A weak equivalence of Kan complexes carries a contractible component to one. -/
theorem isWeakEquivalence_terminal_componentsSubcomplex {S T : SSet.{w}} [SSet.KanComplex S]
    [SSet.KanComplex T] {Φ : S ⟶ T} (hΦ : IsWeakEquivalence Φ) (x : S _⦋0⦌)
    (h : IsWeakEquivalence
      (terminal.from (componentsSubcomplex S {SSet.π₀.mk x} : SSet))) :
    IsWeakEquivalence
      (terminal.from (componentsSubcomplex T {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)} : SSet)) := by
  have hs : SSet.mapπ₀ Φ (SSet.π₀.mk x) = SSet.π₀.mk (Φ.app (op ⦋0⦌) x) := SSet.mapπ₀_mk Φ x
  let a : (componentsSubcomplex S {SSet.π₀.mk x} : SSet) ⟶
      (componentsSubcomplex T {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)} : SSet) :=
    componentsLift _ ((componentsSubcomplex S {SSet.π₀.mk x}).ι ≫ Φ) fun y ↦
      ((SSet.mapπ₀_mk Φ _).symm.trans ((congrArg (SSet.mapπ₀ Φ)
        (π₀_mk_mem_of_componentsSubcomplex {SSet.π₀.mk x} y)).trans hs) :)
  have ha : IsWeakEquivalence a := isWeakEquivalence_componentsLift hΦ (S := {SSet.π₀.mk x})
    (T := {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)})
    (fun c ↦ ⟨fun hc ↦ (congrArg (SSet.mapπ₀ Φ) hc).trans hs,
      fun hc ↦ hΦ.bijective_mapπ₀.1 (hc.trans hs.symm)⟩) (componentsLift_ι _ _ _)
  refine (IsWeakEquivalence.comp_iff_right ha).1 ?_
  rw [terminal.comp_from]
  exact h

/-- Where cells exhaust the morphisms of dimensions two and three between two bimodule categories,
their images do, along a map inducing weak equivalences on these spaces of morphisms. -/
theorem exhausts_hom_map {C D : FiniteTensorCat.{w, w, w + 1} k}
    (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    (hF₃ : ∀ x y f g, IsLevelwiseWeakEquivalence (mapHom (mapHom (mapLevel η 1) x y) f g))
    (hF₄ : ∀ x y f g u v,
      IsLevelwiseWeakEquivalence (mapHom (mapHom (mapHom (mapLevel η 1) x y) f g) u v))
    (hY : ∀ (x y : (Y.level 1).Object) (f g : (Hom x y).Object), HasFibrantEnds (Hom f g))
    (hZ : ∀ (x y : (Z.level 1).Object) (f g : (Hom x y).Object), HasFibrantEnds (Hom f g))
    (h₃ : Function.Surjective fun F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ↦
      SSet.π₀.mk (A.functor F))
    (h₄ : ∀ F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier,
      Function.Bijective fun t : F ⟶ G ↦ SSet.π₀.mk (A.transformation t))
    (h₅ : ∀ {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (t : F ⟶ G),
      IsWeakEquivalence
        (terminal.from (componentsSubcomplex _ {SSet.π₀.mk (A.transformation t)} : SSet))) :
    (Function.Surjective fun F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ↦
        SSet.π₀.mk ((A.map η).functor F)) ∧
      (∀ F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier,
        Function.Bijective fun t : F ⟶ G ↦ SSet.π₀.mk ((A.map η).transformation t)) ∧
      ∀ {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (t : F ⟶ G),
        IsWeakEquivalence
          (terminal.from (componentsSubcomplex _
            {SSet.π₀.mk ((A.map η).transformation t)} : SSet)) := by
  refine ⟨fun c ↦ ?_, fun F G ↦ ⟨fun s t hst ↦ (h₄ F G).1 ((π₀_mk_map_iff
    (hF₄ _ _ _ _ _ _)).1 hst), fun c ↦ ?_⟩, fun {F G} t ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨x, hx⟩ := exists_π₀_mk_map (hF₃ _ _ (A.bimodule M) (A.bimodule N)) z
    obtain ⟨F, hF⟩ := h₃ (SSet.π₀.mk x)
    exact ⟨F, (π₀_mk_map _ hF).trans hx⟩
  · obtain ⟨z, rfl⟩ := c.mk_surjective
    obtain ⟨x, hx⟩ := exists_π₀_mk_map (hF₄ _ _ _ _ (A.functor F) (A.functor G)) z
    obtain ⟨s, hs⟩ := (h₄ F G).2 (SSet.π₀.mk x)
    exact ⟨s, (π₀_mk_map _ hs).trans hx⟩
  · have := kanComplex_hom (hY (A.obj C) (A.obj D) (A.bimodule M) (A.bimodule N)) (A.functor F)
      (A.functor G) (op (MultiSimplex.zero 0))
    exact @isWeakEquivalence_terminal_componentsSubcomplex _ _ (by assumption)
      (kanComplex_hom (hZ _ _ ((A.map η).bimodule M) ((A.map η).bimodule N))
        ((A.map η).functor F) ((A.map η).functor G) (op (MultiSimplex.zero 0)))
      ( (mapHom (mapHom (mapHom (mapLevel η 1) (A.obj C) (A.obj D)) (A.bimodule M)
        (A.bimodule N)) (A.functor F) (A.functor G)).app (op (MultiSimplex.zero 0)))
      (hF₄ _ _ _ _ _ _ _) (A.transformation t) (h₅ t)

end TensorMoritaCells

end Canon
