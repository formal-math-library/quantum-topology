import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.DGModule.ResolutionFunctor
import Canon.Lemmas.DerivedGeometry.FlatDescent.ApexHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.ExtensionEdges
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesCones

/-!
# Extending modules over the factors of a product of algebras

Let the algebras on finitely many points with an initial object adjoined exhibit the homology at
the initial object as the product of the others.  Then every family of modules at the points
extends to a diagram with coCartesian edges: a semifree resolution of the module of cones has as
homology the product of their homologies.

## Main results

* `DerivedGeometry.bijective_pi_of_algebraEdge_eq`: the hypothesis depends only on the edges;
* `DerivedGeometry.ModuleDiagram.AlgebraCone.bijective_pi_homologyMapAlong_apex`;
* `DerivedGeometry.ModuleDiagram.AlgebraCone.exists_coCartesian_extension_of_product`.
-/

universe u

open CategoryTheory SSet Opposite Simplicial InfinityCat CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Semifree algebras with one vertex are equal. -/
theorem eq_of_algebraVertex_eq {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (h : algebraVertex R = algebraVertex R') : R = R' :=
  congrArg (fun v : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩) h

/-- Maps of algebras with one edge are equal. -/
theorem eq_of_algebraEdge_eq {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ φ' : R.1 ⟶ S.1}
    (h : (algebraEdge φ).edge = (algebraEdge φ').edge) : φ = φ' := by
  have hφ := CoherentNerve.ofNerve_app_injective (C := (semifreeAlgebras k).Obj) (op ⦋1⦌) h
  have hm : algebraMapHom φ = algebraMapHom φ' :=
    (Functor.congr_hom hφ (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  exact (underlyingAlgMap_algebraMapHom φ).symm.trans
    ((congrArg underlyingAlgMap hm).trans (underlyingAlgMap_algebraMapHom φ'))

/-- That maps of algebras exhibit the homology of their source as a product depends only on their
edges. -/
theorem bijective_pi_of_algebraEdge_eq {ι : Type*}
    {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {T T' : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : ∀ i, R.1 ⟶ (T i).1}
    {φ' : ∀ i, R'.1 ⟶ (T' i).1} (hR : algebraVertex R = algebraVertex R')
    (h : ∀ i, (algebraEdge (φ i)).edge = (algebraEdge (φ' i)).edge) (n : ℤ)
    (hφ : Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (φ i) n c) :
    Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (φ' i) n c := by
  obtain rfl := eq_of_algebraVertex_eq hR
  obtain rfl : T = T' := funext fun i => eq_of_algebraVertex_eq
    ((algebraEdge (φ i)).tgt_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 0) (h i)).trans (algebraEdge (φ' i)).tgt_eq))
  obtain rfl : φ = φ' := funext fun i => eq_of_algebraEdge_eq (h i)
  exact hφ

namespace ModuleDiagram.AlgebraCone

variable {P : Type u} [Category.{u} P] {D : ModuleDiagram k P}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {Y : D.AlgebraCone R}
  {K : SemifreeModule R.1.obj} {g : K.toDGModule ⟶ D.coneModule Y.scalars}
  {f : ∀ p, (⟨R, K⟩ : SemifreePair k) ⟶ D.pair p}
  (hf : ∀ p (e : ℤ) (x : K.toDGModule.deg e)
    (c : (D.elements e).cones (⊤ : (nerve P).Subcomplex)
      (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})),
    (∀ i, (D.evalCone Y.scalars i).toLinearMap (g.toLinearMap x.1) =
      (c.1 i.n i.σ i.j i.d i.b i.s).1) →
    D.vertexElement p e (degreeHom (f p) e x) = (D.elements e).vertexValue p c)
  (hP : IsDiscreteCategory P) (hg : DGModule.quasiIsomorphisms R.1.obj g)
include hf hP hg

/-- On a discrete category the homology of a module that resolves the cones is the product of
those at the objects. -/
theorem bijective_pi_homologyMapAlong_apex (e : ℤ) :
    Function.Bijective fun c p => DGModule.homologyMapAlong (SemifreePair.algMap (f p))
      (DGModuleOver.Hom.map (f p)) e c := by
  refine ⟨fun a b hab => sub_eq_zero.1 ?_, fun z => ?_⟩
  · obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (a - b)
    rw [← hx]
    refine (QuotientAddGroup.eq_zero_iff x).2 ((hg e).2 x.1 x.2 ?_)
    obtain ⟨c, hc, hcv⟩ := D.exists_cycle_cone Y.scalars (DGModule.map_mem_cycles g x.2)
    have h0 : ∀ p, DGModule.homologyMapAlong (SemifreePair.algMap (f p))
        (DGModuleOver.Hom.map (f p)) e (QuotientAddGroup.mk x) = 0 := fun p => by
      rw [hx, map_sub, sub_eq_zero]
      exact congrFun hab p
    choose y hy using fun p => (D.exists_d_eq_vertexCycle_iff p e _).2 (h0 p)
    let c' := AbDiagram.vertexFamily (D.elements (e + 1)) hP y
    have hc' : AbDiagram.cones.map (D.differential (e + 1) e) c' = c :=
      AbDiagram.ext_vertexValue (D := D.elements e) hP fun p => by
        refine ((congrArg ((D.differential (e + 1) e).app p |>.app (op ⦋0⦌))
          (AbDiagram.vertexValue_vertexFamily (D := D.elements (e + 1)) hP y p)).trans
            (hy p)).trans ?_
        exact hf p e ⟨x.1, x.2.1⟩ c hcv
    obtain ⟨w, hw, hwv⟩ := D.exists_coneModule_eq Y.scalars c'
    refine AddSubgroup.mem_map.2 ⟨w, hw, D.coneModule_ext Y.scalars fun i => ?_⟩
    refine ((D.evalCone_d Y.scalars rfl hwv i).trans ?_).trans (hcv i).symm
    exact congrArg (fun c : (D.elements e).cones (⊤ : (nerve P).Subcomplex)
      (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) => (c.1 i.n i.σ i.j i.d i.b i.s).1) hc'
  · choose z' hz' using fun p => QuotientAddGroup.mk_surjective (z p)
    let c : (D.elements e).cones (⊤ : (nerve P).Subcomplex)
      (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) :=
      AbDiagram.vertexFamily (D.elements e) hP fun p => D.vertexCycle p e (z' p)
    have hc : ∀ e'', AbDiagram.cones.map (D.differential e e'') c = 0 := fun e'' => by
      refine AbDiagram.ext_vertexValue (D := D.elements e'') hP fun p => ?_
      rw [show (D.elements e'').vertexValue p 0 = 0 from map_zero _]
      show ((D.differential e e'').app p).app (op ⦋0⦌) ((D.elements e).vertexValue p c) = 0
      rw [AbDiagram.vertexValue_vertexFamily (D := D.elements e) hP]
      exact D.differential_vertexCycle p e (z' p) e''
    obtain ⟨w, hw, hwv⟩ := D.exists_coneModule_eq Y.scalars c
    obtain ⟨x, hx, hxw⟩ := (hg e).1 w ⟨hw, (D.d_eq_zero_iff Y.scalars hwv).2 hc⟩
    obtain ⟨cx, -, hcxv⟩ := D.exists_cycle_cone Y.scalars (DGModule.map_mem_cycles g hx)
    obtain ⟨w', hw', hdw'⟩ := AddSubgroup.mem_map.1 hxw
    obtain ⟨c', hc'⟩ := (D.mem_coneModule_deg_iff Y.scalars).1 hw'
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, funext fun p => ?_⟩
    show DGModule.homologyMapAlong (SemifreePair.algMap (f p)) (DGModuleOver.Hom.map (f p)) e
      (QuotientAddGroup.mk ⟨x, hx⟩) = z p
    rw [← hz' p]
    refine sub_eq_zero.1 ((QuotientAddGroup.mk_sub _
      (DGModule.cyclesMapAlong _ _ e ⟨x, hx⟩) (z' p)).symm.trans
        ((D.exists_d_eq_vertexCycle_iff p e _).1
          ⟨(D.elements (e + 1)).vertexValue p c', ?_⟩))
    have hd : AbDiagram.cones.map (D.differential (e + 1) e) c' = cx - c :=
      AbDiagram.cones.ext_val fun n σ j d b s => Subtype.ext (by
        refine ((D.evalCone_d Y.scalars rfl hc' ⟨n, σ, j, d, b, s⟩).symm.trans ?_)
        rw [show (D.coneModule Y.scalars).d w' = g.toLinearMap x - w from hdw', map_sub,
          hcxv ⟨n, σ, j, d, b, s⟩, hwv ⟨n, σ, j, d, b, s⟩]
        rfl)
    refine (congrArg ((D.elements e).vertexValue p) hd).trans
      ((map_sub ((D.elements e).vertexValue p) cx c).trans (Eq.trans ?_
        (map_sub (D.vertexCycle p e) _ _).symm))
    exact congrArg₂ (· - ·) (hf p e ⟨x, hx.1⟩ cx hcxv).symm
      (AbDiagram.vertexValue_vertexFamily (D := D.elements e) hP _ p)

end ModuleDiagram.AlgebraCone

namespace ModuleDiagram.AlgebraCone

variable [Algebra ℚ k] {P : Type u} [Category.{u} P] [Finite P] {D : ModuleDiagram k P}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (Y : D.AlgebraCone R)

/-- Over a finite product of algebras every diagram of modules on the points extends to one with
coCartesian edges on the points with an initial object adjoined. -/
theorem exists_coCartesian_extension_of_product (hP : IsDiscreteCategory P)
    {T : P → {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : ∀ p, R.1 ⟶ (T p).1)
    (hY : ∀ p, Y.simplex (ComposableArrows.mk₁ (toPoint p)) = (algebraEdge (φ p)).edge)
    (hφ : ∀ n, Function.Bijective fun c p => CommDGAlgCat.homologyModuleMap (φ p) n c) :
    ∃ E : ModuleDiagram k (WithInitial P),
      (∀ {n : ℕ} (σ : ComposableArrows P n), E.simplex (σ ⋙ WithInitial.incl) = D.simplex σ) ∧
      (∀ {n : ℕ} (x : ComposableArrows (WithInitial P) n),
        (moduleFamilyToAlgebra k).app _ (E.simplex x) = Y.simplex x) ∧
      ∀ x, IsCoCartesianEdge (moduleFamilyProj k) (E.simplex (n := 1) x) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have hq := innerFibration_moduleFamilyProj k
  let K := (DGModule.resolutionFunctor R.1.obj).obj (D.coneModule Y.scalars)
  let g : K.toDGModule ⟶ D.coneModule Y.scalars :=
    (DGModule.resolutionCounit R.1.obj).app (D.coneModule Y.scalars)
  refine ⟨Y.extension g, Y.extension_incl g, Y.algebra_extension g, ?_⟩
  choose f hf _ hval using Y.exists_apexPairHom g
  have hα : ∀ n, Function.Bijective fun c p =>
      CommDGAlgCat.homologyModuleMap (SemifreePair.algMap (f p)) n c := fun n =>
    bijective_pi_of_algebraEdge_eq rfl (fun p => ((hY p).symm.trans
      ((Y.algebra_extension g _).symm.trans (congrArg _ (hf p).symm))).trans
        (SemifreePair.moduleFamilyToAlgebra_edge (f p))) n (hφ n)
  have hedge : ∀ p, IsCoCartesianEdge (moduleFamilyProj k)
      ((Y.extension g).simplex (ComposableArrows.mk₁ (toPoint p))) := fun p => by
    have := Fintype.ofFinite P
    refine hf p ▸ (SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange (f p)
      (CommDGAlgCat.isFlatMap_of_bijective_pi hα p)).2 fun e => ?_
    exact (DGModule.forall_isSemilinearBaseChange_iff_bijective_pi hα
      (fun p => DGModuleOver.Hom.map (f p)) e).2
        (bijective_pi_homologyMapAlong_apex hval hP
          (DGModule.quasiIsomorphisms_resolutionCounit_app _) e) p
  have hdeg : ∀ (a : WithInitial P) (x : ComposableArrows (WithInitial P) 1),
      x = (ComposableArrows.mk₀ a).whiskerLeft
        (SimplexCategory.toCat.map (SimplexCategory.σ (0 : Fin 1))).toFunctor →
      IsCoCartesianEdge (moduleFamilyProj k) ((Y.extension g).simplex x) := by
    rintro a _ rfl
    rw [← (Y.extension g).simplex_comap (SimplexCategory.σ (0 : Fin 1))]
    exact isCoCartesianEdge_σ hq _
  intro x
  obtain ⟨a, b, h, rfl⟩ := ComposableArrows.mk₁_surjective x
  cases a with
  | star =>
    cases b with
    | star =>
      exact hdeg .star _ (ComposableArrows.ext₁ rfl rfl (WithInitial.starInitial.hom_ext _ _))
    | of q =>
      obtain rfl : h = toPoint q := WithInitial.starInitial.hom_ext _ _
      exact hedge q
  | of p =>
    cases b with
    | star => exact (WithInitial.false_of_to_star h).elim
    | of q =>
      obtain rfl := hP.eq_of_hom (WithInitial.down h)
      refine hdeg (.of p) _ (ComposableArrows.ext₁ rfl rfl ?_)
      exact (congrArg WithInitial.incl.map
        (@Subsingleton.elim _ (hP.subsingleton p p) (WithInitial.down h) (𝟙 p))).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm

end ModuleDiagram.AlgebraCone

end DerivedGeometry
