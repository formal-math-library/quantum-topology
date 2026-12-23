import Canon.CobordismProgram.CobordismCategory.ThetaNerve
import Canon.CobordismProgram.CobordismCategory.Witnesses.FrameFunctor
import Canon.CobordismProgram.ThetaClassifyingSpace.Sanity

/-!
# Tests for the nerve of the cobordism category of a tangential structure

* The realisation of the nerve is the classifying space of the category of `θ`-manifolds.
* Over the empty space all manifolds are empty, and the realisation is connected. In rank one each
  point of `X` gives an object of its own, a point with the line that `θ` puts there.
* The strings without parameters are those of the category of embedded cobordisms whose lifts
  through the frame replacement of `θ` are constant near the walls. The strings of embedded
  cobordisms with lifts through `θ` itself are among them, with the same faces.
-/

namespace ComparisonTheorems.CobordismCategory.ThetaNerveSanity

noncomputable section

open CategoryTheory CobordismProgram HigherBord Opposite

variable {d : ℕ} {X : Type} [TopologicalSpace X]

/-- The realisation of the nerve is the classifying space of the category of `θ`-manifolds. -/
theorem realisation_thetaNerve (θ : C(X, TopCat.infiniteGrassmannian d)) :
    (realisation 1).obj (thetaNerve θ) = thetaClassifyingSpace θ :=
  rfl

/-- The strings of `k` composable morphisms that do not depend on parameters. -/
abbrev Strings (θ : C(X, TopCat.infiniteGrassmannian d)) (k : ℕ) : Type :=
  ((thetaNerve θ).obj (op fun _ ↦ SimplexCategory.mk k)).obj (op (SimplexCategory.mk 0))

/-- **Over the empty space all manifolds are empty.** -/
theorem cylinder_eq_empty (θ : C(Empty, TopCat.infiniteGrassmannian d)) {k : ℕ} (x : Strings θ k)
    (i : Fin (k + 1)) : (x.obj i).cylinder = ∅ :=
  Set.eq_empty_of_forall_notMem fun z _ ↦ z.2.proj.elim

/-- So the realisation is connected then. -/
theorem subsingleton_π₀_realisation (θ : C(Empty, TopCat.infiniteGrassmannian d)) :
    Subsingleton (SSet.π₀ ((realisation 1).obj (thetaNerve θ))) :=
  ThetaClassifyingSpaceSanity.subsingleton_π₀_empty θ

/-- **In rank one each point of `X` gives its own object**, a point with the line that `θ` puts
there. -/
theorem nonempty_embedding_objects (θ : C(X, TopCat.infiniteGrassmannian 1)) :
    Nonempty (X ↪ Strings θ 0) :=
  ThetaClassifyingSpaceSanity.exists_embedding_vertices θ

/-- **The strings without parameters are those of the category of embedded cobordisms** whose lifts
through the frame replacement of `θ` are constant near the walls. -/
theorem exists_iso_nerve [NeZero d] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    ∃ e : nerve (WideSubcategory (collaredLifts (frameReplacement θ))) ≅
        (Functor.pi' fun _ : Fin 1 ↦ 𝟭 SimplexCategory).op ⋙ thetaNerve θ ⋙
          (evaluation _ _).obj (op (SimplexCategory.mk 0)),
      ∀ k (x : ComposableArrows _ k) i s,
        ((e.hom.app (op (SimplexCategory.mk k)) x).obj i).time s = (x.obj i).obj.time :=
  have := isIso_frameFunctor θ
  let e := (frameFunctor θ).asIsomorphism
  ⟨nerveFunctor.mapIso (X := Cat.of _) (Y := Cat.of _)
    { hom := e.functor.toCatHom
      inv := e.inverse.toCatHom
      hom_inv_id := congrArg Functor.toCatHom e.unit_eq.symm
      inv_hom_id := congrArg Functor.toCatHom e.counit_eq }, fun _ _ _ _ ↦ rfl⟩

/-- **The strings of embedded cobordisms** with lifts of their Gauss maps through `θ` are strings of
the nerve, with the same times and the same faces. -/
theorem exists_embedding_chain [NeZero d] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    ∃ f : ∀ k, GMTW.Chain θ k ↪ Strings θ k,
      (∀ k x i s, ((f k x).obj i).time s = x.1.1 i) ∧
      ∀ k m (g : Fin (k + 1) ↪o Fin (m + 1)) x,
        ((thetaNerve θ).map (Quiver.Hom.op fun _ ↦ SimplexCategory.Hom.mk g.toOrderHom)).app
          (op (SimplexCategory.mk 0)) (f m x) = f k (x.face θ g) :=
  ⟨fun _ ↦ ⟨_, CobordismCategorySanity.stringPoint_injective θ⟩, fun _ _ _ _ ↦ rfl,
    fun _ _ g x ↦ CobordismCategorySanity.map_stringPoint θ g x⟩

end

end ComparisonTheorems.CobordismCategory.ThetaNerveSanity
