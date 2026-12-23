/-
The anomalous 3-dimensional theory of a boundary condition for a 4-dimensional field theory.
-/
import Canon.Bordism.Extended
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.CupPairing
import Canon.FurtherNotions.FilledBordism
import Canon.FurtherNotions.HoTensorStructure
import Canon.FurtherNotions.LoopedFunctor
import Canon.PrTensor.FramedFieldTheory.StateSpace

/-!
# Anomalous theories

A boundary condition for a 4-dimensional oriented field theory gives numbers to compact oriented
4-manifolds with boundary, and more: a vector space to every closed surface with a filling, a
compact 3-manifold that it bounds, and a linear map to every 3-dimensional bordism between such
surfaces that bounds, together with the two fillings, a 4-manifold.  This is the anomalous theory of
the boundary condition, a symmetric monoidal functor.  The Witten–Reshetikhin–Turaev theory of a
modular category lives on surfaces with a Lagrangian subspace and on bordisms with an integer; a
filling determines such a subspace, and a bounding 4-manifold such an integer, its signature.

## Main definitions

* `FurtherNotions.FilledSurface.decorated`, `FurtherNotions.FilledCobordism.decorated`: the surface with the
  Lagrangian subspace of its filling, and the bordism with the signature of the 4-manifold.
* `FurtherNotions.FilledSurface.TensorFunctor hφ C`: symmetric monoidal functors from the category of
  filled cobordisms to `C`.
* `FurtherNotions.anomalousTheory hφ hQ Z`: the anomalous theory of the boundary condition `Z`.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open Bundle BordismB DGGPR PrTensor

noncomputable section

universe w u

namespace FurtherNotions

/-- The classes of a surface that come from a filling form a Lagrangian subspace. -/
theorem isLagrangianB_pushLagrangian_bot {S : ClosedOrientedManifold 2}
    (H : BordismB (ClosedOrientedManifold.empty 2) S) : S.IsLagrangianB (H.pushLagrangian ⊥) := by
  obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing S
  obtain ⟨β₀, hβ₀, h⟩ := (ClosedOrientedManifold.empty 2).isLagrangian_of_isEmpty ⊥
  exact ⟨β, hβ, H.isLagrangianB_pushLagrangian hβ₀ hβ h⟩

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
  Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- The surface with a **Lagrangian subspace** that a filled surface gives: the kernel of the map
from the first homology of the surface to that of the filling. Under Poincaré duality the subspace
recorded here is this kernel: `FurtherNotions.FilledSurface.lagrangian_decorated_eq_comap_ker`.

See more: haioun-wrt-boundary-crane-yetter p.37
Convention: the projection on objects; for a filling `H` of `Σ` the kernel is given by its Poincaré dual, the image of `H¹(H)` in `H¹(Σ)`, with real coefficients; no marked points. -/
def FilledSurface.decorated (C : Type w) (N : FilledSurface hφ) : DecoratedSurface C :=
  .ofExtended
    { surface := N.surface
      lagrangian := N.filling.pushLagrangian ⊥
      isLagrangian := isLagrangianB_pushLagrangian_bot N.filling }

/-- The bordism with an **integer** that a filled cobordism gives: the signature of the bounding
4-manifold.

See more: haioun-wrt-boundary-crane-yetter p.37
Convention: the projection on morphisms; no ribbons. -/
def FilledCobordism.decorated (C : Type w) [Category.{u} C] [MonoidalCategory C]
    [RightRigidCategory C] {N₀ N₁ : FilledSurface hφ} {f : N₀ ⟶ N₁} (W : FilledCobordism f) :
    DecoratedCobordism (N₀.decorated C) (N₁.decorated C) :=
  .plain rfl rfl W.bordism W.signature

variable {k : Type} [Field k] {B : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  {Q : BrTensPresentation B A}

/-- A presentation that is strict at the unit is strict at the image of its unit object in the unit
part. -/
theorem isStrictAtUnitTwo_zeroHom (hQ : Q.IsStrictAtUnit) :
    BrTensPresentation.IsStrictAtUnitTwo Q (objMap (A.map (SegalGamma.zeroHom (1 : ℕ)))
      (Q.obj (BrTensPresentation.IsScalarValue.unitObj B))) := by
  obtain ⟨e, hx, hf, hg, -⟩ := hQ
  have key : A.map (SegalGamma.unitHom (1 : ℕ)) ≫ A.map (SegalGamma.zeroHom (1 : ℕ)) = 𝟙 _ := by
    rw [← A.map_comp, SegalGamma.unitHom_comp_zeroHom, A.map_id]
  have he : objMap (A.map (SegalGamma.zeroHom (1 : ℕ))) (Q.obj _) = e :=
    (congrArg _ hx).trans (congrArg (fun s => objMap s e) key)
  exact he ▸ ⟨hx, hf, hg⟩

variable (hφ) in
/-- The functor that takes a filled surface to its closed 3-morphism, and a morphism, the class of a
bordism between two of these, to itself. -/
def FilledSurface.toFilledBord : FilledSurface hφ ⥤ hoCat ((filledBord E).obj (1 : ℕ)) where
  obj N := hoCat.mk N.cell
  map f := f

variable (hφ) in
/-- A **symmetric monoidal functor** from the category of filled cobordisms to a symmetric monoidal
category `C`: a functor on the filled surfaces, with isomorphisms from the tensor product of the
values of two fillings to the value of their disjoint union, and from the unit to the value of the
empty one.  The filled surfaces form the symmetric monoidal category of `filledBord E`, with
disjoint unions as tensor products, and the functors of this structure are, up to isomorphism, the
braided functors on it (`FurtherNotions.FilledSurface.exists_forall_tensorFunctor_iff`).  Disjoint
unions are the tensor products of `filledBord E`, which consists of the fillings with their places,
so these isomorphisms belong to the same functor written for it.

See more: egno-tensor-categories p.47
See more: egno-tensor-categories p.213
See more: haioun-wrt-boundary-crane-yetter p.36
Convention: the source category is that of filled surfaces and the classes of bordisms between them; its disjoint unions are those of `filledBord E`, each object of which comes from a filled surface, so that the functor there is the same one and no added datum. -/
structure FilledSurface.TensorFunctor (C : Type*) [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- The functor on filled surfaces. -/
  functor : FilledSurface hφ ⥤ C
  /-- The functor on all of `filledBord E`. -/
  extension : hoCat ((filledBord E).obj (1 : ℕ)) ⥤ C
  /-- The isomorphisms for disjoint unions and for the empty filling. -/
  tensor : HoTensorStructure (filledBord E) extension
  /-- The one functor is the restriction of the other. -/
  functor_eq : functor = toFilledBord hφ ⋙ extension

/-- The vector spaces and linear maps that a functor `V` to endofunctors of the category of vector
spaces gives: an endofunctor is read as its value at `k`. -/
def anomalousTheory.ofValue {D : Type*} [Category* D]
    (V : D ⥤ BrTensPresentation.UnitEndofunctor B) : D ⥤ ModuleCat k :=
  V ⋙ BrTensPresentation.evalAtField

/-- A functor on the closed cells of the resolution of `A`, as one on the endomorphisms of the
unit. -/
abbrev anomalousTheory.onEndomorphisms {d : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + d)}
    {C : Type*} [Category* C]
    (V : hoCat (closedCells d (n := 1) (symmMonoidalFun.resolution A)) ⥤ C) :
    hoCat ((unitEndomorphisms d (n := 1) A).obj (1 : ℕ)) ⥤ C :=
  V

/-- The vector spaces and linear maps that the endomorphisms of the unit are read as: such an
endomorphism comes from an endofunctor of the category of vector spaces. -/
def anomalousTheory.vectorSpaces (hQ : Q.IsStrictAtUnit) :
    hoCat ((unitEndomorphisms 3 (n := 1) A).obj (1 : ℕ)) ⥤ ModuleCat k :=
  onEndomorphisms (d := 3) (A := A)
    (ofValue (BrTensPresentation.unitLoops (isStrictAtUnitTwo_zeroHom hQ)).inv)

/-- The vector spaces and linear maps of a symmetric monoidal functor `f` to the endomorphisms of the
unit, on the objects and morphisms that `J` names. -/
def anomalousTheory.read (hQ : Q.IsStrictAtUnit) {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {D : Type*} [Category* D] (J : D ⥤ hoCat (F.obj (1 : ℕ)))
    (f : F ⟶ unitEndomorphisms 3 (n := 1) A) : D ⥤ ModuleCat k :=
  J ⋙ hoCat.map (f.app (1 : ℕ)) ⋙ vectorSpaces hQ

variable (hφ) in
/-- The **anomalous theory** of a boundary condition `Z` for a 4-dimensional field theory, the one
that `Z` restricts to.  The second component is the symmetric monoidal functor that `Z` induces from
the category of filled cobordisms to the endomorphisms of the unit.  These endomorphisms are vector
spaces, and the first component is this functor read so, with vector spaces and linear maps as its
values: a surface with a filling goes to the vector space of the filling with its boundary coloured,
and a bordism with a bounding 4-manifold to the linear map of that manifold with the bordism
coloured.  For a boundary condition `Z` for a theory `S` it is a symmetric monoidal functor, and on
closed 3-manifolds, the fillings of the surface without points, it is `S`:
`FurtherNotions.exists_tensorFunctor_of_isDBrane`.

See more: haioun-wrt-boundary-crane-yetter p.36
See more: haioun-wrt-boundary-crane-yetter p.37
Convention: S, R are fully extended, in `BrTens`; R is one theory on bordisms with coloured boundary, at a coloured filling `H` of `Σ` the composite of R(Σ) and S(H); endomorphisms of the unit are read as vector spaces by their value at `k`, symmetric monoidally in one way up to a scalar; no non-compact case. -/
def anomalousTheory (hQ : Q.IsStrictAtUnit)
    (Z : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj) :
    (FilledSurface hφ ⥤ ModuleCat k) × (filledBord E ⟶ unitEndomorphisms 3 (n := 1) A) :=
  let F := loopedFunctor 3 Z
  (anomalousTheory.read hQ (FilledSurface.toFilledBord hφ) F, F)

end FurtherNotions
