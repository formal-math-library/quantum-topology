import Canon.FactorizationHomology.Models.Invariant
import Canon.Lemmas.InfinityCat.TypeFamiliesFibre
import Canon.Lemmas.FactorizationHomology.Components
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NervePrism

/-!
# Connected components as a map out of the ∞-operad of manifolds

The set of connected components is an invariant of manifolds with values in sets that takes
disjoint unions to disjoint unions.  It gives a map from `MfldOp n` to the nerve of the
category of finite families of types, a symmetric monoidal ∞-category that is not a poset.

## Main definitions and results

* `FactorizationHomology.MfldOp.Fam.componentsFunctor n`: the functor from finite families of
  manifolds to finite families of types that sends `(M_i)` to the family of the sets of
  connected components of the `M_i`; it does not see the topology of the spaces of morphisms.
* `FactorizationHomology.MfldOp.components n`: the map `MfldOp n ⟶ nerve TypeFam`.
* `FactorizationHomology.MfldOp.ofNerve_comp_components`: on manifolds and embeddings it is the
  nerve of the functor of connected components, followed by one-member families.
* `FactorizationHomology.exists_isColimitCocone_components_iff`: this map sends a cocone of
  manifolds to a colimit cocone of the underlying ∞-category exactly when the sets of connected
  components form a colimit cocone of sets.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat

namespace FactorizationHomology

namespace MfldOp.Fam

variable {n : ℕ}

/-- The family of the sets of connected components of the members of a family of
manifolds. -/
def componentsObj (X : MfldOp.Fam.{0} n) : TypeFam :=
  ⟨X.1, fun i => ConnectedComponents (X.2 i)⟩

/-- The component of a point of the pointed disjoint union of a family of manifolds: its
connected component in the member that contains it, or the base point. -/
def componentPt (X : MfldOp.Fam.{0} n) :
    X.pointed → (Σ i : Fin X.1, ConnectedComponents (X.2 i)) ⊕ PUnit.{1} :=
  Sum.map (Sigma.map id fun _ => ConnectedComponents.mk) id

/-- The component of a point depends continuously on the point. -/
theorem continuous_componentPt (X : MfldOp.Fam.{0} n) : Continuous X.componentPt := by
  unfold componentPt
  refine Continuous.sumMap ?_ continuous_id
  exact Continuous.sigma_map (f₁ := id) fun i => ConnectedComponents.continuous_coe

/-- The component of a point as a partially defined point of the disjoint union of the sets
of components: undefined at the base point. -/
def componentOpt (X : MfldOp.Fam.{0} n) (x : X.pointed) : Option (componentsObj X).total :=
  Sum.elim some (fun _ => none) (X.componentPt x)

/-- The index of the component of a point is the index of the point. -/
theorem componentOpt_map_fst (X : MfldOp.Fam.{0} n) (x : X.pointed) :
    (X.componentOpt x).map Sigma.fst = X.indexPt x := by
  rcases x with x | x <;> rfl

/-- The partial map between the disjoint unions of the sets of components induced by a
morphism of families of manifolds: the component of a point goes to the component of its
image, when the image is not the base point. -/
def componentsMap {X Y : MfldOp.Fam.{0} n} (f : X ⟶ Y) (c : (componentsObj X).total) :
    Option (componentsObj Y).total :=
  Sum.elim some (fun _ => none)
    (((continuous_componentPt Y).comp (f.1.2.continuous.comp
      (isEmbedding_memberMap X c.1).continuous)).connectedComponentsLift c.2)

/-- The partial map of components sends the component of a point to the component of its
image. -/
theorem componentsMap_mk {X Y : MfldOp.Fam.{0} n} (f : X ⟶ Y) (i : Fin X.1) (x : X.2 i) :
    componentsMap f ⟨i, ConnectedComponents.mk x⟩ = Y.componentOpt (f.1.2 (Sum.inl ⟨i, x⟩)) :=
  rfl

/-- The partial map of components lies over the index map. -/
theorem componentsMap_map_fst {X Y : MfldOp.Fam.{0} n} (f : X ⟶ Y)
    (c : (componentsObj X).total) : (componentsMap f c).map Sigma.fst = f.1.1 c.1 := by
  obtain ⟨i, c⟩ := c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact (componentOpt_map_fst Y _).trans (f.2.1 _)

/-- The component of the image of a point under a morphism of families is the image of the
component of the point under the partial map of components. -/
theorem componentOpt_map {Y Z : MfldOp.Fam.{0} n} (g : Y ⟶ Z) (y : Y.pointed) :
    Z.componentOpt (g.1.2 y) = (Y.componentOpt y).bind (componentsMap g) := by
  rcases y with ⟨j, y⟩ | y
  · rfl
  · have h := g.2.1 (Sum.inr y)
    change _ = none
    rcases hz : g.1.2 (Sum.inr y) with z | z
    · rw [hz] at h
      exact absurd h (by simp [indexPt])
    · rfl

/-- The functor from finite families of manifolds to finite families of types that sends a
family `(M_i)` to the family of the sets of connected components of the `M_i`, and a morphism
`(α, φ)` to `α` together with the partial map of components induced by `φ`. -/
def componentsFunctor (n : ℕ) : MfldOp.Fam.{0} n ⥤ TypeFam where
  obj X := componentsObj X
  map f := ⟨(f.1.1, componentsMap f), componentsMap_map_fst f⟩
  map_id X := TypeFam.hom_ext rfl (funext fun c => by
    obtain ⟨i, c⟩ := c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl)
  map_comp {X Y Z} f g := TypeFam.hom_ext rfl (funext fun c => by
    obtain ⟨i, c⟩ := c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact componentOpt_map g (f.1.2 (Sum.inl ⟨i, x⟩)))

/-- A continuous function on a space of morphisms of families with values in a totally
disconnected space takes the same value at the two ends of an edge of the space. -/
theorem apply_eq_of_edge {X Y : MfldOp.Fam.{0} n} (e : (SimplicialCategory.sHom X Y) _⦋1⦌)
    {β : Type*} [TopologicalSpace β] [TotallyDisconnectedSpace β] {Φ : (X ⟶ Y) → β}
    (hΦ : Continuous Φ) :
    Φ (TopCat.toSSetObj₀Equiv ((SimplicialCategory.sHom X Y).δ 1 e)) =
      Φ (TopCat.toSSetObj₀Equiv ((SimplicialCategory.sHom X Y).δ 0 e)) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hsub := (isPreconnected_range (hΦ.comp
    (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋1⦌) e).continuous)).subsingleton
  exact hsub ⟨_, rfl⟩ ⟨_, rfl⟩

/-- The functor of connected components takes the same value on the two ends of a path of
morphisms of families: along the path, the image of a point stays in one component. -/
theorem isConstantOnEdges_componentsFunctor (n : ℕ) :
    CoherentNerve.IsConstantOnEdges (componentsFunctor n) := by
  intro X Y e
  have hidx := isConstantOnEdges_indexFunctor n e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq] at hidx ⊢
  refine TypeFam.hom_ext hidx (funext fun c => ?_)
  obtain ⟨i, c⟩ := c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hΦ : Continuous fun f : X ⟶ Y => Y.componentPt (f.1.2 (Sum.inl ⟨i, x⟩)) :=
    (continuous_componentPt Y).comp
      ((continuous_eval_const _).comp (continuous_hom_map X Y))
  exact congrArg (Sum.elim some fun _ => none) (apply_eq_of_edge e hΦ)

/-- On one-member families the functor of connected components is the functor of connected
components of manifolds. -/
theorem single_comp_componentsFunctor (n : ℕ) :
    MfldOp.Fam.single n ⋙ componentsFunctor n = Mfld.components n ⋙ TypeFam.single :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun M N g => heq_of_eq
    (TypeFam.hom_ext rfl (funext fun c => by
      obtain ⟨i, c⟩ := c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rfl))

end MfldOp.Fam

namespace MfldOp

variable (n : ℕ)

/-- The map from `MfldOp n` to the nerve of finite families of types given by connected
components: a family `(M_i)` of manifolds goes to the family of the sets of connected
components of the `M_i`. -/
noncomputable def components : MfldOp.{0} n ⟶ nerve TypeFam :=
  MfldOp.toNerve (MfldOp.Fam.isConstantOnEdges_componentsFunctor n)

/-- The map of connected components lies over the nerve of pointed finite sets. -/
theorem components_comp_proj : components n ≫ TypeFam.proj = MfldOp.proj n :=
  rfl

/-- On a chain of embeddings of manifolds, the map of connected components is the chain of
one-member families of the sets of components. -/
theorem components_app_ofNerve (d : SimplexCategoryᵒᵖ) (x : (nerve (Mfld.{0} n)).obj d) :
    (components n).app d ((MfldOp.ofNerve n).app d x) =
      x ⋙ Mfld.components n ⋙ TypeFam.single := by
  change CoherentNerve.toNerveApp (MfldOp.Fam.isConstantOnEdges_componentsFunctor n) d.unop.len
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down _ ⋙ (x ⋙ MfldOp.Fam.single n))) = _
  rw [CoherentNerve.toNerveApp_ofOrderFunctor]
  exact congrArg (fun G => (show ComposableArrows (Mfld.{0} n) d.unop.len from x) ⋙ G)
    (MfldOp.Fam.single_comp_componentsFunctor n)

/-- On manifolds and embeddings the map of connected components is the nerve of the functor of
connected components, followed by the functor to one-member families. -/
theorem ofNerve_comp_components :
    MfldOp.ofNerve n ≫ components n = nerveMap (Mfld.components n ⋙ TypeFam.single) := by
  ext d x
  exact components_app_ofNerve n d x

/-- The map of connected components sends the vertex of a manifold `M` to the family with the
one member `π₀ M`. -/
theorem components_app_pt (M : Mfld.{0} n) :
    (components n).app _ (MfldOp.pt M) =
      nerveEquiv.symm (TypeFam.single.obj (ConnectedComponents M)) :=
  (components_app_ofNerve n _ _).trans (ComposableArrows.ext₀ rfl)

end MfldOp

section Colimit

open Limits

variable {n : ℕ} {J : Type 1} [Category.{0} J] {G : J ⥤ Mfld.{0} n} (c : Cocone G)

/-- The map of connected components sends a cocone of manifolds and embeddings to the nerve of
the cocone of the sets of connected components, viewed in the underlying ∞-category of the
families of types. -/
theorem nerveCocone_comp_components :
    nerveCocone c ≫ MfldOp.ofNerve n ≫ MfldOp.components n =
      (nerveCocone ((Mfld.components n).mapCocone c) ≫ TypeFam.underlyingIso.hom) ≫
        (underlying TypeFam.proj).ι := by
  rw [MfldOp.ofNerve_comp_components, Category.assoc, TypeFam.underlyingIso_hom_ι,
    nerveCocone_comp_nerveMap, nerveCocone_comp_nerveMap]
  rfl

/-- The map of connected components sends a cocone of manifolds and embeddings, over a
non-empty diagram, to a colimit cocone of the underlying ∞-category of sets with disjoint
union exactly when the sets of connected components of the members of the diagram have the
set of connected components of the vertex as their colimit. -/
theorem exists_isColimitCocone_components_iff [Nonempty J] :
    (∃ (h : nerve J ⊗ Δ[1] ⟶ (underlying TypeFam.proj : SSet.{1}))
      (x : (underlying TypeFam.proj : SSet.{1}) _⦋0⦌),
      h ≫ (underlying TypeFam.proj).ι =
        nerveCocone c ≫ MfldOp.ofNerve n ≫ MfldOp.components n ∧ IsColimitCocone h x) ↔
      Nonempty (IsColimit ((Mfld.components n).mapCocone c)) := by
  constructor
  · rintro ⟨h, x, he, hcol⟩
    rw [nerveCocone_comp_components, cancel_mono] at he
    subst he
    obtain ⟨hx, -⟩ := id hcol
    obtain ⟨j⟩ := ‹Nonempty J›
    let k : (nerve J) _⦋0⦌ := nerveEquiv.symm j
    let v : (nerve Type) _⦋0⦌ := nerveEquiv.symm ((Mfld.components n).mapCocone c).pt
    have h1 : (const v ≫ TypeFam.underlyingIso.hom : nerve J ⟶ _) = const x :=
      (ι₁_nerveCocone_assoc ((Mfld.components n).mapCocone c) _).symm.trans hx
    have hx' : x = TypeFam.underlyingIso.hom.app (op ⦋0⦌) v :=
      ((const_app_vertex x k).symm.trans (congrArg (fun φ => φ.app (op ⦋0⦌) k) h1).symm).trans
        ((congrArg (fun φ => φ.app (op ⦋0⦌) k) (const_comp v _)).trans (const_app_vertex _ k))
    subst hx'
    exact (isColimitCocone_nerveCocone_iff _).1
      ((isColimitCocone_comp_iso_iff TypeFam.underlyingIso.hom _ _).1 hcol)
  · intro hc
    exact ⟨_, _, (nerveCocone_comp_components c).symm,
      ((isColimitCocone_nerveCocone_iff _).2 hc).comp_iso TypeFam.underlyingIso⟩

end Colimit

end FactorizationHomology
