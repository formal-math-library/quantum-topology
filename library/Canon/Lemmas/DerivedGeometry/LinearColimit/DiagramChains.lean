import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Elements
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The simplicial module of a diagram of modules

A diagram of shape `K` in a category mapped to modules gives each simplex of `K` the module at its
first vertex. The simplicial module of the diagram has in dimension `n` the sum of these modules
over the `n`-simplices.

* `DerivedGeometry.firstVertexFunctor p`: the first vertices, as a functor on simplices.
* `DerivedGeometry.diagramModuleChains W p`: the simplicial module, with
  `DerivedGeometry.diagramModuleIncl` the inclusion of a summand.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

variable {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}} (p : K ⟶ nerve 𝔄)

/-- The first object of the chain of a simplex. -/
abbrev firstVertex (x : K.Elements) : 𝔄 :=
  (p.app x.1 x.2 : ComposableArrows 𝔄 x.1.unop.len).obj 0

theorem chain_eq {x y : K.Elements} (g : x ⟶ y) :
    (p.app y.1 y.2 : ComposableArrows 𝔄 y.1.unop.len) =
      (p.app x.1 x.2 : ComposableArrows 𝔄 x.1.unop.len).whiskerLeft
        g.1.unop.toOrderHom.monotone.functor :=
  (congrArg (p.app y.1) g.2.symm).trans (NatTrans.naturality_apply p g.1 x.2)

/-- The map of first vertices along a map of simplices. -/
def firstVertexMap {x y : K.Elements} (g : x ⟶ y) : firstVertex p x ⟶ firstVertex p y :=
  (p.app x.1 x.2 : ComposableArrows 𝔄 x.1.unop.len).map
      (homOfLE (Fin.zero_le (g.1.unop.toOrderHom 0))) ≫
    eqToHom (congrArg (fun c : ComposableArrows 𝔄 y.1.unop.len => c.obj 0) (chain_eq p g)).symm

/-- The first vertices, as a functor on the simplices. -/
def firstVertexFunctor : K.Elements ⥤ 𝔄 where
  obj := firstVertex p
  map := firstVertexMap p
  map_id x := by
    simp only [firstVertexMap]
    exact (congrArg (· ≫ _) ((p.app x.1 x.2 : ComposableArrows 𝔄 _).map_id 0)).trans
      ((Category.id_comp _).trans (eqToHom_refl _ rfl))
  map_comp {x y z} g h := by
    have key : ∀ (a : ComposableArrows 𝔄 y.1.unop.len) (b : ComposableArrows 𝔄 x.1.unop.len)
        (e : a = b.whiskerLeft g.1.unop.toOrderHom.monotone.functor)
        (i : Fin (y.1.unop.len + 1)),
        b.map (homOfLE (Fin.zero_le (g.1.unop.toOrderHom i))) =
          b.map (homOfLE (Fin.zero_le (g.1.unop.toOrderHom 0))) ≫
            eqToHom (congrArg (fun c : ComposableArrows 𝔄 y.1.unop.len => c.obj 0) e).symm ≫
            a.map (homOfLE (Fin.zero_le i)) ≫
              eqToHom (congrArg (fun c : ComposableArrows 𝔄 y.1.unop.len => c.obj i) e) := by
      rintro _ b rfl i
      simp only [eqToHom_refl]
      exact (b.map_comp (homOfLE _) (homOfLE (g.1.unop.toOrderHom.monotone (Fin.zero_le i)))).trans
        (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm)
    simp only [firstVertexMap]
    refine (congrArg (· ≫ eqToHom _)
      (key _ _ (chain_eq p g) (h.1.unop.toOrderHom 0))).trans ?_
    exact (Category.assoc _ _ _).trans <| ((congrArg (_ ≫ ·) <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).trans
          (Category.assoc _ _ _).symm)

/-- A map of simplices that fixes the first vertex does not move the first object. -/
theorem isIso_firstVertexMap {x y : K.Elements} (g : x ⟶ y)
    (h : g.1.unop.toOrderHom 0 = 0) : IsIso ((firstVertexFunctor p).map g) := by
  show IsIso (_ ≫ eqToHom _)
  have key : ∀ (c : ComposableArrows 𝔄 x.1.unop.len) (i : Fin (x.1.unop.len + 1)) (_ : i = 0),
      IsIso (c.map (homOfLE (Fin.zero_le i))) := by
    rintro c i rfl
    exact (c.map_id 0).symm ▸ inferInstance
  refine IsIso.comp_isIso' (key (p.app x.1 x.2) _ h) ?_
  exact (CategoryTheory.eqToIso
    (congrArg (fun c : ComposableArrows 𝔄 y.1.unop.len => c.obj 0) (chain_eq p g)).symm).isIso_hom

section Chains

variable {k : Type u} [Field k] (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The module at the first vertex of a simplex. -/
abbrev firstModules : K.Elements ⥤ ModuleCat.{u} k :=
  firstVertexFunctor p ⋙ W

/-- A simplex and a basis element of its module. -/
abbrev DiagramBasis (d : SimplexCategoryᵒᵖ) : Type u :=
  Σ σ : K.obj d, Module.Free.ChooseBasisIndex k ((firstModules p W).obj (K.elementsMk d σ))

/-- The inclusion of the module of a simplex. -/
def diagramModuleIncl (x : K.Elements) :
    (firstModules p W).obj x →ₗ[k] DiagramBasis p W x.1 →₀ k :=
  Finsupp.lmapDomain k k (Sigma.mk x.2) ∘ₗ
    (Module.Free.chooseBasis k ((firstModules p W).obj x)).repr.toLinearMap

theorem diagramModuleIncl_basis {d : SimplexCategoryᵒᵖ} (i : DiagramBasis p W d) :
    diagramModuleIncl p W (K.elementsMk d i.1) (Module.Free.chooseBasis k _ i.2) = Finsupp.single i 1 := by
  simp [diagramModuleIncl, Finsupp.mapDomain_single]

/-- Linear maps out of the sum that agree on every summand are equal. -/
theorem diagramChains_hom_ext {d : SimplexCategoryᵒᵖ} {M : Type u} [AddCommGroup M] [Module k M]
    {f g : (DiagramBasis p W d →₀ k) →ₗ[k] M}
    (h : ∀ σ v, f (diagramModuleIncl p W (K.elementsMk d σ) v) = g (diagramModuleIncl p W (K.elementsMk d σ) v)) :
    f = g :=
  Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by
    refine (congrArg f (diagramModuleIncl_basis p W i).symm).trans ?_
    exact (h i.1 _).trans (congrArg g (diagramModuleIncl_basis p W i)))

/-- An operator on the sums. -/
def diagramModuleMap {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) :
    (DiagramBasis p W d →₀ k) →ₗ[k] DiagramBasis p W e →₀ k :=
  Finsupp.linearCombination k fun i =>
    diagramModuleIncl p W (K.elementsMk e (K.map θ i.1))
      ((firstModules p W).map (CategoryOfElements.homMk (K.elementsMk d i.1) (K.elementsMk e (K.map θ i.1)) θ rfl)
        (Module.Free.chooseBasis k _ i.2))

theorem diagramModuleMap_incl {x y : K.Elements} (g : x ⟶ y)
    (v : (firstModules p W).obj x) :
    diagramModuleMap p W g.1 (diagramModuleIncl p W x v) =
      diagramModuleIncl p W y ((firstModules p W).map g v) := by
  obtain ⟨e, τ⟩ := y
  obtain ⟨θ, hθ⟩ := g
  change x.1 ⟶ e at θ
  change K.map θ x.2 = τ at hθ
  subst hθ
  suffices h : diagramModuleMap p W θ ∘ₗ diagramModuleIncl p W x =
      diagramModuleIncl p W (K.elementsMk e (K.map θ x.2)) ∘ₗ
        ((firstModules p W).map (CategoryOfElements.homMk x (K.elementsMk e (K.map θ x.2)) θ rfl)).hom from
    LinearMap.congr_fun h v
  refine (Module.Free.chooseBasis k _).ext fun b => ?_
  refine (congrArg (diagramModuleMap p W θ)
    (diagramModuleIncl_basis p W (d := x.1) ⟨x.2, b⟩)).trans ?_
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- The simplicial module of a diagram of modules. -/
def diagramModuleChains : SimplicialObject (ModuleCat.{u} k) where
  obj d := ModuleCat.of k (DiagramBasis p W d →₀ k)
  map θ := ModuleCat.ofHom (diagramModuleMap p W θ)
  map_id d := ModuleCat.hom_ext <| diagramChains_hom_ext p W fun σ v => by
    refine (diagramModuleMap_incl p W (x := K.elementsMk d σ) (y := K.elementsMk d σ) (𝟙 _) v).trans ?_
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {d e e'} θ θ' := ModuleCat.hom_ext <| diagramChains_hom_ext p W fun σ v => by
    let g : K.elementsMk d σ ⟶ K.elementsMk e (K.map θ σ) := CategoryOfElements.homMk _ _ θ rfl
    let g' : K.elementsMk e (K.map θ σ) ⟶ K.elementsMk e' (K.map θ' (K.map θ σ)) :=
      CategoryOfElements.homMk _ _ θ' rfl
    refine (diagramModuleMap_incl p W (g ≫ g') v).trans (Eq.symm ?_)
    refine (congrArg (diagramModuleMap p W θ') (diagramModuleMap_incl p W g v)).trans ?_
    refine (diagramModuleMap_incl p W g' _).trans ?_
    rw [CategoryTheory.Functor.map_comp]
    rfl

end Chains

end DerivedGeometry
