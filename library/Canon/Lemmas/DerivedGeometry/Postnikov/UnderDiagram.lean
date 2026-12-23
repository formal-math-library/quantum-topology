import Canon.Lemmas.DerivedGeometry.Postnikov.Diagrams
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram
import Canon.Lemmas.InfinityCat.CoherentSliceNerve
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.StrictArrows

/-!
# The diagram of the algebras under a given one

The algebras under a dg algebra `A` form a diagram of animated algebras whose source has the
identity as initial object, and every diagram of algebras under `A` is a restriction of it.  So a
point over `A` of a left fibration gives compatible points over all algebras under `A`, with a
functor of classes between them.

## Main definitions and results

* `DerivedGeometry.underDiagram`: the diagram, with `resolvedDiagram_eq_underDiagram`.
* `DerivedGeometry.exists_underSection`: the section of a left fibration through a point.
* `DerivedGeometry.map_underSection_map`: its edges lie over the maps of algebras.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat
open SSet (leftFibrations hoObj edgeClass)

noncomputable section

namespace CategoryTheory

/-- The vertex of an initial object is left anodyne in the nerve of a category. -/
theorem leftAnodyne_const_of_isInitial {J : Type u} [SmallCategory J] {z : J} (hz : IsInitial z) :
    SSet.leftAnodyne (SSet.const (ComposableArrows.mk₀ z) : (Δ[0] : SSet.{u}) ⟶ nerve J) := by
  let I : Type u := Discrete PUnit.{u + 1}
  let T : I ⥤ J := (Functor.const I).obj z
  let R : J ⥤ I := (Functor.const J).obj ⟨PUnit.unit⟩
  have h : T ⋙ R = 𝟭 I :=
    Functor.ext (fun i => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _
  let ε : R ⋙ T ⟶ 𝟭 J :=
    { app := fun e => hz.to e
      naturality := fun _ _ _ => hz.hom_ext _ _ }
  have hT : SSet.leftAnodyne (nerveMap T) :=
    InfinityCat.leftAnodyne_nerveMap_of_coreflection h ε fun _ => hz.hom_ext _ _
  have hsub : ∀ n, Subsingleton ((nerve I).obj n) := fun n =>
    ⟨fun a b => Functor.ext (fun i => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _⟩
  have : IsIso (SSet.const (ComposableArrows.mk₀ (⟨PUnit.unit⟩ : I)) :
      (Δ[0] : SSet.{u}) ⟶ nerve I) := by
    have : ∀ n, IsIso ((SSet.const (ComposableArrows.mk₀ (⟨PUnit.unit⟩ : I)) :
        (Δ[0] : SSet.{u}) ⟶ nerve I).app n) := fun n => (isIso_iff_bijective _).2
      ⟨fun a b _ => SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.isTerminalZero.hom_ext _ _),
        fun y => ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _),
          (hsub n).elim _ _⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have e : SSet.const (ComposableArrows.mk₀ z) =
      (SSet.const (ComposableArrows.mk₀ (⟨PUnit.unit⟩ : I)) : (Δ[0] : SSet.{u}) ⟶ nerve I) ≫
        nerveMap T :=
    ((SSet.const_comp _ (nerveMap T)).trans
      (congrArg SSet.const (nerveMap_app_mk₀ T (⟨PUnit.unit⟩ : I)))).symm
  rw [e]
  exact SSet.leftAnodyne.comp_mem _ _ (SSet.leftAnodyne.of_isIso _) hT

end CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

/-- The diagram of animated algebras of the algebras under `A`. -/
def underDiagram (A : CommDGAlgCat.{u} k) :
    nerve (AsSmall.{u + 1} (Under A)) ⟶ animatedAlgebras k :=
  CoherentNerve.nerveFunctor (C := (semifreeAlgebras k).Obj)
    (AsSmall.down ⋙ Under.forget A ⋙ resolveFunctor) ≫ toAnimated k

/-- A diagram under `A` is a restriction of the diagram of all algebras under `A`. -/
theorem resolvedDiagram_eq_underDiagram {J : Type} [SmallCategory J] (G : J ⥤ Under A) :
    resolvedDiagram (G ⋙ Under.forget A) =
      nerveMap (AsSmall.down ⋙ G ⋙ AsSmall.up : AsSmall.{u + 1} J ⥤ AsSmall.{u + 1} (Under A)) ≫
        underDiagram A :=
  rfl

/-- The vertex of an algebra under `A`. -/
abbrev underVertex (U : Under A) : (nerve (AsSmall.{u + 1} (Under A))) _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj U)

/-- The edge of a map of algebras under `A`. -/
abbrev underEdge {U V : Under A} (φ : U ⟶ V) : SSet.Edge (underVertex U) (underVertex V) :=
  nerve.edgeMk (AsSmall.up.map φ)

/-- The values of the diagram. -/
theorem underDiagram_app (U : Under A) :
    (underDiagram A).app (op ⦋0⦌) (underVertex U) = resolvedPoint U.right :=
  congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
    (ComposableArrows.ext₀ rfl)

/-- The edges of the diagram. -/
theorem underDiagram_app_edge {U V : Under A} (φ : U ⟶ V) :
    (underDiagram A).app (op ⦋1⦌) (underEdge φ).edge =
      ((edgeOfHom (resolvedAlgebra U.right) (resolvedAlgebra V.right)
        (homOfMap (X := resolvedAlgebra U.right) (Y := resolvedAlgebra V.right)
          (resolutionMap φ.right))).map (toAnimated k)).edge :=
  congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app (op ⦋1⦌) v))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {Q : Over (animatedAlgebras k : SSet.{u + 1})}

/-- A section over the algebras under `A`, as points over them. -/
abbrev underPoint (σ : Over.mk (underDiagram A) ⟶ Q) (U : Under A) : Q.left _⦋0⦌ :=
  σ.left.app _ (underVertex U)

/-- A section composed with the projection is the diagram. -/
theorem app_underSection (σ : Over.mk (underDiagram A) ⟶ Q) {d : SimplexCategoryᵒᵖ}
    (x : (nerve (AsSmall.{u + 1} (Under A))).obj d) :
    Q.hom.app d (σ.left.app d x) = (underDiagram A).app d x := by
  have w : σ.left ≫ Q.hom = underDiagram A := Over.w σ
  exact congrArg (fun m : nerve (AsSmall.{u + 1} (Under A)) ⟶ animatedAlgebras k => m.app d x) w

/-- The points lie over the algebras. -/
theorem hom_underPoint (σ : Over.mk (underDiagram A) ⟶ Q) (U : Under A) :
    Q.hom.app _ (underPoint σ U) = resolvedPoint U.right :=
  (app_underSection σ (underVertex U)).trans (underDiagram_app U)

/-- The classes between the points. -/
def underClass (σ : Over.mk (underDiagram A) ⟶ Q) {U V : Under A} (φ : U ⟶ V) :
    hoObj (underPoint σ U) ⟶ hoObj (underPoint σ V) :=
  (InfinityCat.nerveClasses σ.left).map (AsSmall.up.map φ)

/-- The class of the edge of a map. -/
theorem underClass_eq (σ : Over.mk (underDiagram A) ⟶ Q) {U V : Under A} (φ : U ⟶ V) :
    underClass σ φ = edgeClass ((underEdge φ).map σ.left) :=
  rfl

/-- The classes compose. -/
theorem underClass_comp (σ : Over.mk (underDiagram A) ⟶ Q) {U V W : Under A} (φ : U ⟶ V)
    (ψ : V ⟶ W) : underClass σ (φ ≫ ψ) = underClass σ φ ≫ underClass σ ψ :=
  (InfinityCat.nerveClasses σ.left).map_comp (AsSmall.up.map φ) (AsSmall.up.map ψ)

/-- The class of an identity. -/
theorem underClass_id (σ : Over.mk (underDiagram A) ⟶ Q) (U : Under A) :
    underClass σ (𝟙 U) = 𝟙 _ :=
  (InfinityCat.nerveClasses σ.left).map_id (AsSmall.up.obj U)

/-- The edge of a map lies over that of the map of algebras. -/
theorem map_underSection_map (σ : Over.mk (underDiagram A) ⟶ Q) {U V : Under A} (φ : U ⟶ V) :
    ∃ e : SSet.Edge (resolvedPoint U.right) (resolvedPoint V.right),
      Q.hom.app _ ((underEdge φ).map σ.left).edge = e.edge ∧
        edgeClass e = resolvedClass φ.right :=
  ⟨_, (app_underSection σ (underEdge φ).edge).trans (underDiagram_app_edge φ),
    edgeClass_resolved φ.right⟩

/-- A point over `A` is the value of a section over the algebras under `A`. -/
theorem exists_underSection (hQ : leftFibrations Q.hom) (q : Q.left _⦋0⦌)
    (hq : Q.hom.app _ q = resolvedPoint A) :
    ∃ σ : Over.mk (underDiagram A) ⟶ Q, underPoint σ (Under.mk (𝟙 A)) = q := by
  have hi : IsInitial (AsSmall.up.obj (Under.mk (𝟙 A)) : AsSmall.{u + 1} (Under A)) :=
    (Under.mkIdInitial (X := A)).isInitialObj AsSmall.equiv.functor _
  have := leftAnodyne_const_of_isInitial hi Q.hom hQ
  have sq : CommSq (SSet.const (X := Δ[0]) q)
      (SSet.const (underVertex (Under.mk (𝟙 A))) :
        (Δ[0] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} (Under A)))
      Q.hom (underDiagram A) :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, hq, underDiagram_app]; rfl⟩
  refine ⟨Over.homMk sq.lift sq.fac_right, ?_⟩
  have h := sq.fac_left
  rw [SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  exact h'

end DerivedGeometry

end
