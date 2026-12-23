import Canon.Lemmas.CategoryTheory.Sites.CartesianSheaf
import Canon.Lemmas.CategoryTheory.Sites.InducedMaps

/-!
# Inverse images along locally flat functors are local extensions

The inverse image of a sheaf along a locally flat functor is locally the extension of the sheaf.

## Main results

* `CategoryTheory.GrothendieckTopology.isLocalExtension_inverseImageUnit`
* `CategoryTheory.GrothendieckTopology.isIso_counit_app_of_isLocalExtension`: a sheaf is the inverse
  image of its restriction, if it is locally the extension of the restriction.
* `CategoryTheory.GrothendieckTopology.commonSieve_mem`: two maps to values of a locally flat
  functor factor locally through a common one.
-/

universe w v v' u u'

open CategoryTheory

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E] {T : GrothendieckTopology E}
  {G : C ⥤ E} [IsLocallyFlat T G]

/-- Two maps from an object to values of a locally flat functor factor locally through a common one.
-/
theorem commonSieve_mem {Y : E} {U U' : C} (x : Y ⟶ G.obj U) (x' : Y ⟶ G.obj U') :
    Presheaf.commonSieve G x x' ∈ T Y := by
  refine IsLocallyFlat.mem G fun Z c _ ↦ T.superset_covering (fun Z' d _ ↦ ?_) (T.top_mem _)
  let X : StructuredArrow Z G := .mk (c ≫ x)
  let X' : StructuredArrow Z G := .mk (c ≫ x')
  let f : IsCofiltered.min X X' ⟶ X := IsCofiltered.minToLeft _ _
  let f' : IsCofiltered.min X X' ⟶ X' := IsCofiltered.minToRight _ _
  exact ⟨_, f.right, f'.right, d ≫ (IsCofiltered.min X X').hom, by simp [X], by simp [X']⟩

variable [EssentiallySmall.{w} C] [LocallySmall.{w} E] {J : GrothendieckTopology C} {R : Type w}
  [Ring R] [T.WEqualsLocallyBijective (ModuleCat.{w} R)] [G.IsContinuous J T]
  {F : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf T (ModuleCat.{w} R)}
  (adj : F ⊣ G.sheafPushforwardContinuous (ModuleCat.{w} R) J T) (L : Sheaf J (ModuleCat.{w} R))

/-- The inverse image of a sheaf of modules along a locally flat functor is locally the extension of
the sheaf. -/
theorem isLocalExtension_inverseImageUnit :
    Presheaf.IsLocalExtension T (inverseImageUnit adj L) where
  inducedSieve_mem m :=
    let ⟨_, hS, h⟩ := exists_map_inverseImageUnit_eq adj m
    T.superset_covering (fun _ a ha ↦ h a ha) hS
  factorSieve_mem x s h :=
    let ⟨_, hS, h'⟩ := exists_map_eq_zero_of_map_inverseImageUnit adj x s h
    T.superset_covering (fun _ a ha ↦
      let ⟨q, b, y, e, h₀⟩ := h' a ha
      ⟨q, b, y, True.intro, e, h₀⟩) hS

/-- A sheaf of modules that is locally the extension of its restriction is the inverse image of the
restriction. -/
theorem isIso_counit_app_of_isLocalExtension {M : Sheaf T (ModuleCat.{w} R)}
    (hM : Presheaf.IsLocalExtension T (𝟙 (G.op ⋙ M.obj))) : IsIso (adj.counit.app M) := by
  refine isIso_of_coyoneda_map_bijective _ fun N ↦ ?_
  have h := bijective_whiskerLeft_op G (fun Y s ↦ ⟨_, hM.inducedSieve_mem s, fun _ _ h ↦ h⟩)
    (fun U t Y g h ↦ ⟨_, hM.factorSieve_mem g t h, fun _ _ ⟨q, b, y, _, h, h'⟩ ↦ ⟨q, b, y, h, h'⟩⟩)
    N.property
  have e (β : M ⟶ N) : adj.homEquiv _ _ (adj.counit.app M ≫ β) =
      (G.sheafPushforwardContinuous (ModuleCat.{w} R) J T).map β := by
    simp [adj.homEquiv_unit]
  rw [← (adj.homEquiv _ _).comp_bijective]
  refine (congrArg Function.Bijective (funext e)).mpr ?_
  exact ((fullyFaithfulSheafToPresheaf J _).homEquiv.comp_bijective _).1
    (h.comp (fullyFaithfulSheafToPresheaf T _).homEquiv.bijective)

end CategoryTheory.GrothendieckTopology
