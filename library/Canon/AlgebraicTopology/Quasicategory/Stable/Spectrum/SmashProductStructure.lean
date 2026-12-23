import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.ZeroSphere
import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.AlgebraicTopology.Quasicategory.Presentable.TensorProduct
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Topology.Constructions.SmashProduct
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The smash product of pointed spaces

The ∞-category `S_*` of pointed spaces carries a symmetric monoidal structure whose tensor
product, the smash product, is cocontinuous in each variable and has the pointed `0`-sphere as
unit. We characterise that tensor product among all maps `S_* × S_* ⟶ S_*`.

* `SSet.pointedKanNerve`: the map from the nerve of the category of pointed Kan complexes to `S_*`.
* `SSet.pointedSpaceVertex`: the object of `S_*` of a topological space with a chosen point.
* `SSet.IsSmashProduct`: the characterisation of the smash product.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory Opposite

noncomputable section

namespace SSet

/-- The functor taking a pointed Kan complex, an object of the category under the point, to its
arrow from the point, as a diagram on the lifted preorder `{0 < 1}`. -/
def pointedKanArrow : Under ptK.{u} ⥤ ULift.{u + 1} (Fin 2) ⥤ Kan.{u} where
  obj f := Monotone.functor (f := ULift.down) (fun _ _ h => h) ⋙ ComposableArrows.mk₁ f.hom
  map {f g} φ := Functor.whiskerLeft _ (ComposableArrows.homMk₁ (𝟙 ptK.{u}) φ.right
    ((Under.w φ).trans (Category.id_comp _).symm))
  map_id f := by
    ext ⟨i⟩ : 2
    fin_cases i <;> rfl
  map_comp φ ψ := by
    ext ⟨i⟩ : 2
    fin_cases i
    · exact (Category.id_comp _).symm
    · rfl

/-- The diagram `Δ¹ × N(pointed Kan complexes) ⟶ S` of the arrows from the point. -/
def pointedKanDiagram : Δ[1] ⊗ nerve (Under ptK.{u}) ⟶ Spc.{u} :=
  (({ app n := ↾fun p => Functor.prod' p.2 ((stdSimplex.isoNerve.{u + 1} 1).hom.app n p.1) ⋙
        Functor.uncurry.obj pointedKanArrow
      naturality _ _ _ := rfl } :
    Δ[1] ⊗ nerve (Under ptK.{u}) ⟶ nerve Kan.{u})) ≫
    CoherentNerve.ofNerve Kan.{u}

/-- A pointed Kan complex as a vertex of the nerve of the category of pointed Kan complexes. -/
abbrev pointedKanObj (f : Under ptK.{u}) : (nerve (Under ptK.{u})) _⦋0⦌ := ComposableArrows.mk₀ f

/-- At the vertex of a pointed Kan complex, the curried diagram is the arrow from the point,
as a vertex of `Fun(Δ¹, S)`. -/
theorem curry_pointedKanDiagram_app (f : Under ptK.{u}) :
    (MonoidalClosed.curry pointedKanDiagram).app _ (pointedKanObj f) =
      diagramVertex (yonedaEquiv.symm (strictOfChain (ComposableArrows.mk₁ f.hom))) := by
  let c : (nerve (Under ptK.{u})) _⦋0⦌ := pointedKanObj f
  have key : Δ[1] ◁ yonedaEquiv.symm c ≫ pointedKanDiagram =
      fst Δ[1] Δ[0] ≫ yonedaEquiv.symm (strictOfChain (ComposableArrows.mk₁ f.hom)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (show _ = fst Δ[1] Δ[0] ≫ (yonedaEquiv (X := nerve Kan.{u}) (n := ⦋1⦌)).symm
          (ComposableArrows.mk₁ f.hom) from ?_)).trans
      ((Category.assoc _ _ _).trans ?_))
    · ext n p
      refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a b φ => ?_)
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change (pointedKanArrow.map (𝟙 f)).app _ ≫ _ = _
      rw [pointedKanArrow.map_id]
      rfl
    · exact congrArg (fst Δ[1] Δ[0] ≫ ·) (yonedaEquiv.symm_apply_eq.2
        ((yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))).symm
  unfold diagramVertex
  rw [← key]
  exact ((congrArg yonedaEquiv (MonoidalClosed.curry_natural_left _ _)).trans
    ((yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))).symm

/-- The map from the nerve of the category of pointed Kan complexes to `S_*`: a chain of based
maps goes to the corresponding chain of arrows from the final object `Δ⁰` of `S`. -/
def pointedKanNerve : nerve (Under ptK.{u}) ⟶ infinityCategoryOfPointedSpaces.{u} :=
  Subcomplex.lift (MonoidalClosed.curry pointedKanDiagram) (by
    rintro m _ ⟨σ, rfl⟩ f
    rw [← NatTrans.naturality_apply]
    show IsHomTerminal Spc.{u} ((homOfVertex _).app _ _)
    obtain ⟨g, hg⟩ : ∃ g, (nerve (Under ptK.{u})).map f.op σ = pointedKanObj g :=
      ⟨_, ComposableArrows.ext₀ rfl⟩
    rw [hg, curry_pointedKanDiagram_app]
    exact Eq.mpr (congrArg (IsHomTerminal Spc.{u}) ((evalAt_app_eq_homOfVertex_app _ _).symm.trans
      ((evalAt_app_diagramVertex _ _).trans (vertex_ext _ pt.{u} rfl)))) isHomTerminal_pt)

/-- The underlying vertex of the image of a pointed Kan complex in `S_*`. -/
theorem pointedKanNerve_app_mk₀_val (f : Under ptK.{u}) :
    (pointedKanNerve.app _ (pointedKanObj f)).1 =
      diagramVertex (yonedaEquiv.symm (strictOfChain (ComposableArrows.mk₁ f.hom))) :=
  curry_pointedKanDiagram_app f

/-- A Kan complex with a chosen vertex, as an object under the point. -/
abbrev pointedKan (K : Kan.{u}) (k : K.obj _⦋0⦌) : Under ptK.{u} :=
  Under.mk (ObjectProperty.homMk (yonedaEquiv.symm k) : ptK.{u} ⟶ K)

/-- The singular Kan complex of a topological space. -/
abbrev singularKan (X : Type u) [TopologicalSpace X] : Kan.{u} :=
  ⟨TopCat.toSSet.obj (TopCat.of X), TopCat.kanComplex_toSSet_obj _⟩

/-- The singular Kan complex of a space at a chosen point, as an object under the point. -/
abbrev singularPointedKan {X : Type u} [TopologicalSpace X] (x : X) : Under ptK.{u} :=
  pointedKan (singularKan X) (TopCat.toSSetObj₀Equiv.symm x)

/-- The object of `S_*` of a topological space with a chosen point: its singular Kan complex,
pointed at that point. -/
def pointedSpaceVertex {X : Type u} [TopologicalSpace X] (x : X) :
    infinityCategoryOfPointedSpaces.{u} _⦋0⦌ :=
  pointedKanNerve.app _ (pointedKanObj (singularPointedKan x))

/-- `e` identifies `X` with the underlying ∞-category of the symmetric monoidal ∞-category `p`,
some unit object of which goes to an object isomorphic to `a`: `X` inherits a symmetric monoidal
structure with unit `a`. -/
def IsMonoidalIdentification {O X : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (e : underlyingCategory p ⟶ X) (a : X _⦋0⦌) : Prop :=
  IsSymmetricMonoidalInfinityCategory p ∧ IsCategoricalEquivalence e ∧
    ∃ x, IsMonoidalUnitObject p ((underlyingι p).app _ x) ∧ VertexIso X (e.app _ x) a

/-- The map `m` is the tensor product `T` of `p` carried along `e`: the two maps from
`C × C` to `X` are naturally equivalent, `C` the underlying ∞-category of `p`. -/
def IsTransportedTensor {O X : SSet.{u}} {p : O ⟶ finPointedNerve.{u}} (T : TensorFunctor p)
    (e : underlyingCategory p ⟶ X) (m : X ⊗ X ⟶ X) : Prop :=
  VertexIso ((ihom (underlyingCategory p ⊗ underlyingCategory p)).obj X)
    (diagramVertex ((e ⊗ₘ e) ≫ m)) (diagramVertex (T.tensor ≫ e))

/-- On CW complexes `(X, x₀)`, `(Y, y₀)` based at vertices, the value of `m` is `X × Y` with
`X × {y₀} ∪ {x₀} × Y` collapsed to the base point. -/
def HasCollapsedValues
    (m : infinityCategoryOfPointedSpaces.{u} ⊗ infinityCategoryOfPointedSpaces.{u} ⟶
      infinityCategoryOfPointedSpaces.{u}) : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)] (x₀ : X)
    (y₀ : Y), x₀ ∈ (Topology.CWComplex.skeleton (Set.univ : Set X) 0 : Set X) →
    y₀ ∈ (Topology.CWComplex.skeleton (Set.univ : Set Y) 0 : Set Y) →
    VertexIso infinityCategoryOfPointedSpaces.{u}
      (m.app _ (pointedSpaceVertex x₀, pointedSpaceVertex y₀))
      (pointedSpaceVertex (_root_.SmashProduct.base x₀ y₀))

/-- A map `m : S_* × S_* ⟶ S_*` is *the smash product of pointed spaces*. It preserves small
colimits in each variable separately; it is the tensor product of a symmetric monoidal
∞-category `p` whose underlying ∞-category is identified with `S_*` by a categorical equivalence
`e` carrying a unit object to the `0`-sphere; and on pointed CW complexes `(X, x₀)`, `(Y, y₀)`
(base points vertices) its value is the space `X × Y` with `X × {y₀} ∪ {x₀} × Y` collapsed to
the base point, read in `S_*` through singular Kan complexes. The last clause follows from the
others by a theorem of Lurie and is recorded as part of the characterisation.

Convention: `X × Y` has the product topology (homotopy equivalent to the cellular one on CW complexes); no existence or uniqueness is asserted.
See more: lurie-ha p.721
See more: lurie-ha p.720
See more: lurie-ha p.1075
See more: lurie-ha p.721 -/
def IsSmashProduct
    (m : infinityCategoryOfPointedSpaces.{u} ⊗ infinityCategoryOfPointedSpaces.{u} ⟶
      infinityCategoryOfPointedSpaces.{u}) : Prop :=
  PreservesSmallColimitsSeparately.{u} m ∧
  (∃ (O : SSet.{u + 1}) (p : O ⟶ finPointedNerve.{u + 1})
      (e : underlyingCategory p ⟶ infinityCategoryOfPointedSpaces.{u}) (T : TensorFunctor p),
    IsMonoidalIdentification p e zeroSphere.{u} ∧ IsTransportedTensor T e m) ∧
  HasCollapsedValues m

/-- A map of simplicial sets carries isomorphic vertices to isomorphic vertices. -/
theorem VertexIso.map {A B : SSet.{u}} (g : A ⟶ B) {a b : A _⦋0⦌} (h : VertexIso A a b) :
    VertexIso B (g.app _ a) (g.app _ b) :=
  h.elim fun i => ⟨(hoFunctor.map g).toFunctor.mapIso i⟩

end SSet
