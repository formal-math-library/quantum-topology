import Canon.Lemmas.DerivedGeometry.FlatDescent.ApexEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexDescent

/-!
# The homology of a module that resolves the cones

Let `D` be a coherent diagram of modules on the simplices whose vertices have exact homology in
positive degrees and let `g` be a quasi-isomorphism from a semifree module `K` to the module of
cones into `D`.  Along the arrow from the initial object of the extended diagram, the homology of
`K` maps injectively onto the kernel of the first coboundary on that of the module at `⦋0⦌`.

## Main results

* `DerivedGeometry.ModuleDiagram.evalCone_d`, `DerivedGeometry.ModuleDiagram.exists_cycle_cone`;
* `DerivedGeometry.ModuleDiagram.AlgebraCone.injective_homologyMapAlong_apex`;
* `DerivedGeometry.ModuleDiagram.AlgebraCone.homologyCoboundary_eq_zero_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve
  DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P] (D : ModuleDiagram k P)

variable {A : (nerve P).Subcomplex} {B : SSet.{u}} {R : DGAlgCat.{u} k}
  (ψ : D.ConeScalars A B R)

/-- The differential of an element has the values of the differential of its cone. -/
theorem evalCone_d {e e' : ℤ} (he : e' + 1 = e) {y : (D.coneModule ψ).carrier}
    {c : (D.elements e).cones A B}
    (h : ∀ i : ConeIndex A B, (D.evalCone ψ i).toLinearMap y = (c.1 i.n i.σ i.j i.d i.b i.s).1)
    (i : ConeIndex A B) :
    (D.evalCone ψ i).toLinearMap ((D.coneModule ψ).d y) =
      ((AbDiagram.cones.map (D.differential e e') c).1 i.n i.σ i.j i.d i.b i.s).1 :=
  ((D.evalCone ψ i).map_d y).trans
    ((congrArg (D.indexModule i).d (h i)).trans ((D.indexTuple i).degreeD_apply he _).symm)

/-- An element with the values of a cone is a cycle exactly when the cone is one. -/
theorem d_eq_zero_iff {e : ℤ} {y : (D.coneModule ψ).carrier} {c : (D.elements e).cones A B}
    (h : ∀ i : ConeIndex A B, (D.evalCone ψ i).toLinearMap y = (c.1 i.n i.σ i.j i.d i.b i.s).1) :
    (D.coneModule ψ).d y = 0 ↔ ∀ e'', AbDiagram.cones.map (D.differential e e'') c = 0 := by
  refine ⟨fun hy e'' => AbDiagram.cones.ext_val fun n σ j d b s => ?_,
    fun hc => D.coneModule_ext ψ fun i => ?_⟩
  · by_cases he : e'' + 1 = e
    · refine Subtype.ext ((D.evalCone_d ψ he h ⟨n, σ, j, d, b, s⟩).symm.trans ?_)
      exact (congrArg (D.evalCone ψ ⟨n, σ, j, d, b, s⟩).toLinearMap hy).trans (map_zero _)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        ((D.tuple _).degreeD_of_ne he) d) _
  · exact ((D.evalCone_d ψ (sub_add_cancel e 1) h i).trans (congrArg
      (fun c : (D.elements (e - 1)).cones A B => (c.1 i.n i.σ i.j i.d i.b i.s).1)
      (hc (e - 1)))).trans (map_zero (D.evalCone ψ i).toLinearMap).symm

/-- A cycle of the module of cones is given by a cycle cone. -/
theorem exists_cycle_cone {e : ℤ} {y : (D.coneModule ψ).carrier}
    (hy : y ∈ (D.coneModule ψ).cycles e) :
    ∃ c : (D.elements e).cones A B, (∀ e'', AbDiagram.cones.map (D.differential e e'') c = 0) ∧
      ∀ i : ConeIndex A B, (D.evalCone ψ i).toLinearMap y = (c.1 i.n i.σ i.j i.d i.b i.s).1 := by
  obtain ⟨c, hc⟩ := (D.mem_coneModule_deg_iff ψ).1 hy.1
  exact ⟨c, (D.d_eq_zero_iff ψ hc).1 hy.2, hc⟩

namespace AlgebraCone

variable {D : ModuleDiagram k SmallSimplex.{u}}

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {Y : D.AlgebraCone R}
  {K : SemifreeModule R.1.obj} {g : K.toDGModule ⟶ D.coneModule Y.scalars}
  {f : (⟨R, K⟩ : SemifreePair k) ⟶ D.pair (smallSimplex 0)}
  (hf : ∀ (e : ℤ) (x : K.toDGModule.deg e)
    (c : (D.elements e).cones (⊤ : (nerve SmallSimplex.{u}).Subcomplex)
      (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})),
    (∀ i, (D.evalCone Y.scalars i).toLinearMap (g.toLinearMap x.1) =
      (c.1 i.n i.σ i.j i.d i.b i.s).1) →
    D.vertexElement (smallSimplex 0) e (degreeHom f e x) =
      (D.elements e).vertexValue (smallSimplex 0) c)
include hf

/-- The value at `⦋0⦌` of the cone of a cycle is the vertex of its image. -/
theorem vertexValue_eq_vertexCycle {e : ℤ} (x : K.toDGModule.cycles e)
    {c : (D.elements e).cones (⊤ : (nerve SmallSimplex.{u}).Subcomplex)
      (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})}
    (hc : ∀ i, (D.evalCone Y.scalars i).toLinearMap (g.toLinearMap x.1) =
      (c.1 i.n i.σ i.j i.d i.b i.s).1) :
    D.vertexCycle (smallSimplex 0) e
        (DGModule.cyclesMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) e x) =
      (D.complex.obj e).vertexValue (smallSimplex 0) c :=
  hf e ⟨x.1, x.2.1⟩ c hc

variable [Algebra ℚ k] (hex : D.complex.HasExactVertexHomology)
  (hg : DGModule.quasiIsomorphisms R.1.obj g)
include hex hg

/-- The map on homology from the module at the initial object is injective. -/
theorem injective_homologyMapAlong_apex (e : ℤ) :
    Function.Injective (DGModule.homologyMapAlong (SemifreePair.algMap f)
      (DGModuleOver.Hom.map f) e) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  refine (QuotientAddGroup.eq_zero_iff x).2 ((hg e).2 x.1 x.2 ?_)
  obtain ⟨c, hc, hcv⟩ := D.exists_cycle_cone Y.scalars (DGModule.map_mem_cycles g x.2)
  obtain ⟨y, hy⟩ := (D.exists_d_eq_vertexCycle_iff (smallSimplex 0) e _).2 ha
  obtain ⟨c', hc'⟩ := AbComplex.exists_primitive_of_vertexValue_zero D.isFillable_valueComplex hex
    e c hc y (hy.trans (vertexValue_eq_vertexCycle hf x hcv))
  obtain ⟨w, hw, hwv⟩ := D.exists_coneModule_eq Y.scalars c'
  refine AddSubgroup.mem_map.2 ⟨w, hw, D.coneModule_ext Y.scalars fun i => ?_⟩
  refine ((D.evalCone_d Y.scalars rfl hwv i).trans ?_).trans (hcv i).symm
  exact congrArg (fun c : (D.elements e).cones (⊤ : (nerve SmallSimplex.{u}).Subcomplex)
    (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) => (c.1 i.n i.σ i.j i.d i.b i.s).1) hc'

/-- Its image is the kernel of the first coboundary. -/
theorem homologyCoboundary_eq_zero_iff (e : ℤ) (a : D.homologyGroup (smallSimplex 0) e) :
    D.homologyCoboundary (𝟭 _) e 0 a = 0 ↔
      a ∈ Set.range (DGModule.homologyMapAlong (SemifreePair.algMap f)
        (DGModuleOver.Hom.map f) e) := by
  have key : ∀ z : (D.pair (smallSimplex 0)).module.toDGModule.cycles e,
      D.homologyCoboundary (𝟭 _) e 0 (QuotientAddGroup.mk z) = 0 ↔
        ∃ y, ((D.complex.d (e + 1) e).app _).app _ y =
          D.complex.vertexCoboundary e 0 (D.vertexCycle (smallSimplex 0) e z) := fun z => by
    refine (Iff.trans ?_
      (D.exists_d_eq_vertexCycle_iff _ e (D.cycleCoboundary (𝟭 _) e 0 z)).symm).trans
      (exists_congr fun y => (congrArg (fun v => ((D.complex.d (e + 1) e).app _).app _ y = v)
        (D.comap_vertexCoboundary_vertexCycle (𝟭 _) e 0 z).symm).to_iff)
    rw [D.mk_cycleCoboundary (𝟭 _)]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, hy⟩ := (key z).1 h
    obtain ⟨c, hc, u, hu⟩ := AbComplex.exists_cycle_of_vertexCoboundary D.isFillable_valueComplex
      hex e _ (D.differential_vertexCycle _ e z) y hy
    obtain ⟨w, hw, hwv⟩ := D.exists_coneModule_eq Y.scalars c
    obtain ⟨x, hx, hxw⟩ := (hg e).1 w ⟨hw, (D.d_eq_zero_iff Y.scalars hwv).2 hc⟩
    obtain ⟨cx, hcx, hcxv⟩ := D.exists_cycle_cone Y.scalars (DGModule.map_mem_cycles g hx)
    obtain ⟨w', hw', hdw'⟩ := AddSubgroup.mem_map.1 hxw
    obtain ⟨c', hc'⟩ := (D.mem_coneModule_deg_iff Y.scalars).1 hw'
    let φ := (((D.complex.d (e + 1) e).app (smallSimplex 0)).app (op ⦋0⦌)).hom
    let c₂ : (D.elements e).cones (⊤ : (nerve SmallSimplex.{u}).Subcomplex)
      (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) := c
    have hφ : φ ((D.complex.obj (e + 1)).vertexValue (smallSimplex 0) c') =
        (D.complex.obj e).vertexValue (smallSimplex 0) cx -
          (D.complex.obj e).vertexValue (smallSimplex 0) c := by
      refine Eq.trans ?_ (((D.complex.obj e).vertexValue (smallSimplex 0)).map_sub cx c)
      refine congrArg ((D.complex.obj e).vertexValue (smallSimplex 0))
        (show AbDiagram.cones.map (D.differential (e + 1) e) c' = cx - c₂ from
          AbDiagram.cones.ext_val fun n σ j d b s => Subtype.ext ?_)
      refine ((D.evalCone_d Y.scalars rfl hc' ⟨n, σ, j, d, b, s⟩).symm.trans ?_)
      rw [show (D.coneModule Y.scalars).d w' = g.toLinearMap x - w from hdw', map_sub,
        hcxv ⟨n, σ, j, d, b, s⟩, hwv ⟨n, σ, j, d, b, s⟩]
      rfl
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, sub_eq_zero.1 ((QuotientAddGroup.mk_sub _
      (DGModule.cyclesMapAlong _ _ e ⟨x, hx⟩) z).symm.trans
        ((D.exists_d_eq_vertexCycle_iff _ e _).1
          ⟨(D.complex.obj (e + 1)).vertexValue (smallSimplex 0) c' + u, ?_⟩))⟩
    refine (φ.map_add _ _).trans ((congrArg₂ (· + ·) hφ hu).trans ?_)
    refine (sub_add_sub_cancel _ _ _).trans ?_
    refine Eq.trans ?_ ((D.vertexCycle (smallSimplex 0) e).map_sub _ _).symm
    exact congrArg (fun v : ((D.elements e).obj (smallSimplex 0)).obj (op ⦋0⦌) =>
      v - D.vertexCycle (smallSimplex 0) e z) (vertexValue_eq_vertexCycle hf ⟨x, hx⟩ hcxv).symm
  · rintro ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨c, hc, hcv⟩ := D.exists_cycle_cone Y.scalars (DGModule.map_mem_cycles g x.2)
    obtain ⟨y, hy⟩ := AbComplex.exists_vertexCoboundary_vertexValue D.isFillable_valueComplex e c hc
    exact (key _).2 ⟨y, hy.trans (congrArg (D.complex.vertexCoboundary e 0)
      (vertexValue_eq_vertexCycle hf x hcv).symm)⟩

end AlgebraCone

end DerivedGeometry.ModuleDiagram
