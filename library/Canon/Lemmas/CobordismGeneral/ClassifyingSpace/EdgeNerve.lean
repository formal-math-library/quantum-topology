import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.EdgeMonodromy
import Canon.Lemmas.Quasicategory.NerveArrows
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The map of a simplicial set to the nerve of the fundamental groupoid of its realisation

A simplex `x` gives the chain of the points at its vertices and of the classes of the paths
between them inside `x`; as a topological simplex is simply connected this is a map of simplicial
sets to the nerve of the fundamental groupoid of the realisation.
It takes an edge to the class of the path along it.

## Main definitions and results

* `CobordismGeneral.Monodromy.edgeNerve X`: the map.
* `CobordismGeneral.Monodromy.edgeNerve_app_hom`: its value on edges.
* `CobordismGeneral.Monodromy.edgeNerve_comp_monodromyFunctor`: followed by the monodromy of a
  map to the nerve of a groupoid it is that map.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace CobordismGeneral.Monodromy

/-- A topological simplex is simply connected. -/
theorem simplyConnectedSpace_stdSimplex (n : ℕ) :
    SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  inferInstance

/-- The vertices of a topological simplex, joined by the only classes of paths between them. -/
def vertexChain (n : ℕ) : Fin (n + 1) ⥤ FundamentalGroupoid (stdSimplex ℝ (Fin (n + 1))) where
  obj i := ⟨stdSimplex.vertex i⟩
  map {i j} _ :=
    have := simplyConnectedSpace_stdSimplex n
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (stdSimplex.vertex i)
      (stdSimplex.vertex j))
  map_id i :=
    have := simplyConnectedSpace_stdSimplex n
    Subsingleton.elim (α := Path.Homotopic.Quotient (stdSimplex.vertex i) (stdSimplex.vertex i)) _ _
  map_comp {i _ k} _ _ :=
    have := simplyConnectedSpace_stdSimplex n
    Subsingleton.elim (α := Path.Homotopic.Quotient (stdSimplex.vertex i) (stdSimplex.vertex k)) _ _

/-- The affine map of a map of indices carries the chain of vertices to the reindexed one. -/
theorem vertexChain_map {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    vertexChain m ⋙ FundamentalGroupoid.map ⟨stdSimplex.map θ, stdSimplex.continuous_map θ⟩ =
      θ.monotone.functor ⋙ vertexChain n := by
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j h => ?_
  · exact congrArg FundamentalGroupoid.mk (stdSimplex.map_vertex θ i)
  · have := simplyConnectedSpace_stdSimplex n
    exact Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _

variable {X Y : SSet.{u}}

/-- The chain of points and path classes of a simplex. -/
def simplexChain {n : SimplexCategory} (x : X.obj (op n)) :
    ComposableArrows (FundamentalGroupoid |X|) n.len :=
  vertexChain n.len ⋙ FundamentalGroupoid.map (SSet.toTopSimplexMap x)

/-- The chains of the simplices are compatible with the simplicial operations. -/
theorem simplexChain_map {m n : SimplexCategory} (θ : m ⟶ n) (x : X.obj (op n)) :
    simplexChain (X.map θ.op x) = θ.toOrderHom.monotone.functor ⋙ simplexChain x := by
  have h : SSet.toTopSimplexMap (X.map θ.op x) = (SSet.toTopSimplexMap x).comp
      ⟨stdSimplex.map θ.toOrderHom, stdSimplex.continuous_map _⟩ :=
    ContinuousMap.ext (SSet.toTopSimplexMap_map θ x)
  rw [simplexChain, h, FundamentalGroupoid.map_comp, ← Functor.assoc, vertexChain_map,
    Functor.assoc]
  rfl

variable (X) in
/-- The map of a simplicial set to the nerve of the fundamental groupoid of its realisation. -/
def edgeNerve : X ⟶ nerve (FundamentalGroupoid |X|) where
  app n := ↾fun x => simplexChain (n := n.unop) x
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => simplexChain_map θ.unop x

/-- The map to the nerve of the fundamental groupoid takes an edge to the class of its path. -/
theorem edgeNerve_app_hom (s : X _⦋1⦌) :
    ∃ h₀ h₁, ((edgeNerve X).app (op ⦋1⦌) s : ComposableArrows (FundamentalGroupoid |X|) 1).hom =
      eqToHom h₀ ≫ (show FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 0)) ⟶
        FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 1)) from
          Path.Homotopic.Quotient.mk (edgePath s)) ≫ eqToHom h₁ := by
  have := simplyConnectedSpace_stdSimplex 1
  refine ⟨congrArg FundamentalGroupoid.mk (toTopSimplexMap_vertex s 0),
    congrArg FundamentalGroupoid.mk (toTopSimplexMap_vertex s 1).symm, ?_⟩
  have key : ∀ {a b a' b' : |X|} (p : Path a b) (ha : a' = a) (hb : b' = b)
      (h₀ : FundamentalGroupoid.mk a = FundamentalGroupoid.mk a')
      (h₁ : FundamentalGroupoid.mk b' = FundamentalGroupoid.mk b),
      (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) =
        eqToHom h₀ ≫ (Path.Homotopic.Quotient.mk (p.cast ha hb) :
          FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk b') ≫ eqToHom h₁ := by
    rintro a b _ _ p rfl rfl h₀ h₁
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  refine Eq.trans ?_ (key _ _ _ _ _)
  let w : FundamentalGroupoid.mk (stdSimplex.vertex (0 : Fin 2) : stdSimplex ℝ (Fin 2)) ⟶
      FundamentalGroupoid.mk (stdSimplex.vertex 1) := Path.Homotopic.Quotient.mk intervalPath
  let v : FundamentalGroupoid.mk (stdSimplex.vertex (0 : Fin 2) : stdSimplex ℝ (Fin 2)) ⟶
      FundamentalGroupoid.mk (stdSimplex.vertex 1) := (vertexChain 1).map (homOfLE (Fin.zero_le 1))
  have hv : v = w :=
    Subsingleton.elim (α := Path.Homotopic.Quotient (stdSimplex.vertex (0 : Fin 2))
      (stdSimplex.vertex 1)) v w
  exact congrArg (fun c => (FundamentalGroupoid.map (SSet.toTopSimplexMap s)).map c) hv

variable {A : Type u}

/-- Maps to a nerve that agree on edges are equal. -/
theorem hom_ext_edge [Category.{u} A] {g g' : X ⟶ nerve A}
    (h : ∀ s : X _⦋1⦌, g.app (op ⦋1⦌) s = g'.app (op ⦋1⦌) s) : g = g' := by
  refine CategoryTheory.nerve.hom_ext_of_edges (fun v => ?_) h
  let c : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  let d : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const _ _ 0
  have hv : X.map d.op (X.map c.op v) = v := by
    rw [← Functor.map_comp_apply, ← op_comp,
      show d ≫ c = 𝟙 _ from SimplexCategory.Hom.ext_zero_left _ _ rfl, op_id,
      Functor.map_id_apply]
  rw [← hv]
  exact (NatTrans.naturality_apply g d.op _).trans
    ((congrArg ((nerve A).map d.op) (h _)).trans (NatTrans.naturality_apply g' d.op _).symm)

variable [Groupoid.{u} A]

/-- The map to the nerve of the fundamental groupoid followed by the monodromy of a map to the
nerve of a groupoid is that map. -/
theorem edgeNerve_comp_monodromyFunctor (f : X ⟶ nerve A) :
    edgeNerve X ≫ nerveMap (monodromyFunctor f) = f := by
  refine hom_ext_edge fun s => ?_
  obtain ⟨h₀, h₁, h⟩ := edgeNerve_app_hom s
  obtain ⟨k₀, k₁, k⟩ := monodromyFunctor_map_edgePath f s
  let c : ComposableArrows (FundamentalGroupoid |X|) 1 := (edgeNerve X).app (op ⦋1⦌) s
  let d : ComposableArrows A 1 := f.app (op ⦋1⦌) s
  have hc : (monodromyFunctor f).map c.hom = (eqToHom (congrArg _ h₀) ≫ eqToHom k₀) ≫ d.hom ≫
      (eqToHom k₁ ≫ eqToHom (congrArg _ h₁)) := by
    rw [show c.hom = _ from h, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    refine (congrArg (fun w => eqToHom _ ≫ w ≫ eqToHom _) k).trans ?_
    simp only [Category.assoc]
    rfl
  refine ComposableArrows.ext₁ (congrArg _ h₀ |>.trans k₀)
    (k₁.trans (congrArg _ h₁)).symm (hc.trans ?_)
  simp only [eqToHom_trans]
  rfl

end CobordismGeneral.Monodromy
