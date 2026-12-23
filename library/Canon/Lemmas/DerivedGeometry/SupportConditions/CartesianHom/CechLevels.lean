/-
The values of a functor on the initial fibre powers over nonempty finite sets.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Gluing
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.TuplePower

/-!
# The levels of the Čech nerve of a corepresented map

Let `f : U ⟶ Y` have strongly initial fibre powers over nonempty finite sets, `Y` a left fibration
over `A` and `F` a map from `A` to the nerve of a category.  The values of `F` at the
corepresenting objects are functorial in all maps of nonempty finite sets; if `F` is a left
adjoint, gluing of index sets along a point gives pushouts.

## Main definitions and results

* `DerivedGeometry.tuplePower.levelFunctor`: the values, with `levelFunctor_map_eq`.
* `DerivedGeometry.tuplePower.isPushout_levelFunctor`: gluing gives pushouts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat (IsStronglyInitial)
open InfinityCat.NerveEdge

noncomputable section

namespace DerivedGeometry.tuplePower

/-- Nonempty finite sets. -/
abbrev Index : Type 1 :=
  ObjectProperty.FullSubcategory fun S : FintypeCat.{0} => Nonempty S

variable {C : Type (u + 1)} [Category.{u} C] {A U Y : SSet.{u + 1}} {f : U ⟶ Y} (q : Y ⟶ A)
  (F : A ⟶ nerve C) {c : ∀ S : Index, ((tuplePower f).obj (op S.1)) _⦋0⦌}
  (hc : ∀ S, IsStronglyInitial (c S))

/-- The vertex of the base below the initial tuple. -/
abbrev levelVertex (c : ∀ S : Index, ((tuplePower f).obj (op S.1)) _⦋0⦌) (S : Index) : A _⦋0⦌ :=
  q.app _ (((image f).app (op S.1)).app _ (c S))

/-- The map of values of an edge to the restricted initial tuple. -/
def levelMap {S T : Index} (φ : S ⟶ T)
    (l : Edge (c S) (((tuplePower f).map φ.hom.op).app _ (c T))) :
    obj (F.app _ (levelVertex q c S)) ⟶ obj (F.app _ (levelVertex q c T)) :=
  hom ((l.map ((image f).app (op S.1) ≫ q)).map F)

include hc in
/-- The map of values does not depend on the edge. -/
theorem levelMap_eq {S T : Index} (φ : S ⟶ T)
    (l l' : Edge (c S) (((tuplePower f).map φ.hom.op).app _ (c T))) :
    levelMap q F φ l = levelMap q F φ l' :=
  congrArg hom (Edge.ext (SSet.map_edge_eq_of_isStronglyInitial (B := nerve C)
    (((image f).app (op S.1) ≫ q) ≫ F) (hc S) l l'))

/-- The values of `F` at the initial tuples, as a functor of nonempty finite sets. -/
def levelFunctor : Index ⥤ C where
  obj S := obj (F.app _ (levelVertex q c S))
  map {S T} φ := levelMap q F φ ((hc S).nonempty_edge _).some
  map_id S := by
    let l : Edge (c S) (((tuplePower f).map (𝟙 S : S ⟶ S).hom.op).app _ (c S)) :=
      Edge.id (c S)
    rw [levelMap_eq q F hc (𝟙 S) _ l]
    refine Eq.trans ?_ (InfinityCat.NerveEdge.hom_id (F.app _ (levelVertex q c S)))
    refine congrArg hom (Edge.ext ?_)
    change F.app _ (((image f).app (op S.1) ≫ q).app _ (Edge.id (c S)).edge) = _
    rw [Edge.id_edge, σ_naturality_apply]
    exact (σ_naturality_apply F 0 _).trans (Edge.id_edge _).symm
  map_comp {S T R} φ ψ := by
    let l := ((hc S).nonempty_edge (((tuplePower f).map φ.hom.op).app _ (c T))).some
    let m := ((hc T).nonempty_edge (((tuplePower f).map ψ.hom.op).app _ (c R))).some
    let n : Edge (c S) (((tuplePower f).map φ.hom.op).app _
        (((tuplePower f).map ψ.hom.op).app _ (c R))) :=
      ((hc S).nonempty_edge (((tuplePower f).map (φ ≫ ψ).hom.op).app _ (c R))).some
    obtain ⟨t⟩ := (hc S).nonempty_compStruct l (m.map ((tuplePower f).map φ.hom.op)) n
    exact (hom_comp ((t.map ((image f).app (op S.1) ≫ q)).map F)).symm

/-- The functor is given by any edge to the restricted initial tuple. -/
theorem levelFunctor_map_eq {S T : Index} (φ : S ⟶ T)
    (l : Edge (c S) (((tuplePower f).map φ.hom.op).app _ (c T))) :
    (levelFunctor q F hc).map φ = levelMap q F φ l :=
  levelMap_eq q F hc φ _ l

variable {hA : SSet.Quasicategory A} {hN : SSet.Quasicategory (nerve C : SSet.{u + 1})}
  {G : (nerve C : SSet.{u + 1}) ⟶ A}
  (adj : InfinityCat.Adjunction (C := ⟨A, hA⟩) (D := ⟨nerve C, hN⟩) (InducedCategory.homMk F)
    (InducedCategory.homMk G))

include adj in
/-- **Gluing of index sets along a point gives pushouts** of the values of a left adjoint. -/
theorem isPushout_levelFunctor (hf : leftFibrations f) (hq : leftFibrations q)
    {R S S' T : Index} [Subsingleton R.1] (a : R ⟶ S) (b : R ⟶ S') (i : S ⟶ T) (j : S' ⟶ T)
    (w : a.hom ≫ i.hom = b.hom ≫ j.hom)
    (hcover : ∀ t, (∃ s, i.hom s = t) ∨ ∃ s, j.hom s = t)
    (hi : ∀ s₁ s₂, i.hom s₁ = i.hom s₂ → s₁ = s₂) (hj : ∀ s₁ s₂, j.hom s₁ = j.hom s₂ → s₁ = s₂)
    (hmeet : ∀ s s', i.hom s = j.hom s' → ∃ r, a.hom r = s ∧ b.hom r = s') :
    IsPushout ((levelFunctor q F hc).map a) ((levelFunctor q F hc).map b)
      ((levelFunctor q F hc).map i) ((levelFunctor q F hc).map j) := by
  obtain ⟨r⟩ := R.property
  have sq := tuplePower.isPullback f a.hom b.hom i.hom j.hom w hcover hi hj hmeet
  have hq' : ∀ X : Index, leftFibrations ((image f).app (op X.1) ≫ q) := fun X =>
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_image hf _) hq
  have key := InfinityCat.Adjunction.isPushout_of_isPullback adj sq ((image f).app (op R.1) ≫ q)
    (leftFibrations_map_of_subsingleton hf r a.hom) (hq' R) (hq' S') (hq' T) (hc T) (hc S) (hc S')
    (hc R) ((hc R).nonempty_edge _).some ((hc R).nonempty_edge _).some
    ((hc S).nonempty_edge _).some ((hc S').nonempty_edge _).some
  convert key using 1 <;> first
    | rfl
    | exact heq_of_eq (@Category.comp_id C _ _ _ _).symm

end DerivedGeometry.tuplePower
