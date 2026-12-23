import Canon.Lemmas.DerivedGeometry.FlatDescent.Extension
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexHomology

/-!
# The edges from the apex of an extension

Let a diagram of modules `D` be extended to an initial object with value `K` there by a map `g`
from `K` to the cones.  The arrow from the initial object to an object `p` gives the edge of a
map of pairs, whose map of algebras is the scalar of that arrow and which sends an element `x`
to the value at `p` of the cone `g x`.

## Main results

* `DerivedGeometry.ModuleDiagram.AlgebraCone.exists_apexPairHom`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve
  DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleDiagram.AlgebraCone

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P] {D : ModuleDiagram k P}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (Y : D.AlgebraCone R)
  {K : SemifreeModule R.1.obj} (g : K.toDGModule ⟶ D.coneModule Y.scalars)
  {n : ℕ} (σ : ComposableArrows P n) (j : Level.{u} n) (d : SimplexCategoryᵒᵖ)
  (s : (Chains (apex n) (aboveApex n j)).obj d)

/-- On the constants the morphism at one index takes the values of the cone. -/
theorem onDegree_apexLevel_toBaseChange {e : ℤ} {x : K.toDGModule.carrier}
    (hx : x ∈ K.toDGModule.deg e)
    (h : fibre (Y.apexLevel g σ j d s).indexHom (D.position (σ.obj j.down)) = {(0 : Fin 1)}) :
    (ModuleTuple.onDegree (Y.apexLevel g σ j d s) h e
      ⟨K.toBaseChange ((constIncl R.1).app d).hom x, K.toBaseChange_mem _ hx⟩).1 =
      (D.evalCone Y.scalars (index σ j d s)).toLinearMap (g.toLinearMap x) := by
  refine (ModuleTuple.coe_onDegree _ h _ _
    (DGModule.slot (fun c => (⟨0, 0, zero_mem _⟩ : (((oneTuple R K).level d).obj c).Homog))
      (0 : Fin 1)
      ⟨e, _, _⟩) (Function.update_self ..)).trans ?_
  refine Eq.trans (congrArg (fun z : (((oneTuple R K).level d).obj (0 : Fin 1)).Homog =>
    (Y.apexMap g σ j d s).toLinearMap z.val) (Function.update_self ..)) ?_
  exact congrArg (fun f => f.toLinearMap x) (DGModule.toBaseChangeHom_baseChangeLift
    ((constIncl R.1).app d).hom
    (show K.toDGModule ⟶ DGModule.restrictScalars ((constIncl R.1).app d).hom
        (DGModule.restrictScalars (Y.levelAlgHom σ j d s).hom (D.indexModule (index σ j d s))) from
      g ≫ D.evalCone Y.scalars (index σ j d s)))

/-- The action of the arrow from the initial object, as a simplex of maps of tuples. -/
theorem mk_app_diagram_extension (p : P) :
    (⟨_, _, ((Y.extension g).diagram
        (ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of p)))).app
          (⟨0⟩ : Level.{u} 1) ⟨1⟩ (op ⦋0⦌)
          (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)⟩ :
      Σ A B : (moduleTuples k).Obj, (SimplicialCategory.sHom A B).obj (op ⦋0⦌)) =
    ⟨(show (moduleTuples k).Obj from oneTuple R K), D.tuple p,
      Y.apexSimplex g (ComposableArrows.mk₀ p) ⟨0⟩ (op ⦋0⦌) (coneEdge 0 ⟨0⟩ _)⟩ := by
  let x := apexChain (ComposableArrows.mk₀ p)
  have e : ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of p)) = x :=
    ComposableArrows.ext₁ rfl rfl (WithInitial.starInitial.hom_ext _ _)
  have h : ∀ y, y = x →
      (⟨_, _, ((Y.extension g).diagram y).app (⟨0⟩ : Level.{u} 1) ⟨1⟩ (op ⦋0⦌)
          (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)⟩ :
        Σ A B : (moduleTuples k).Obj, (SimplicialCategory.sHom A B).obj (op ⦋0⦌)) =
      ⟨_, _, ((Y.extension g).diagram x).app (apex 0) (aboveApex 0 ⟨0⟩) (op ⦋0⦌)
          (coneEdge 0 ⟨0⟩ _)⟩ := by
    rintro _ rfl
    rfl
  refine (h _ e).trans ((mk_sCast ((Y.extension g).obj_functorOf x (apex 0))
    ((Y.extension g).obj_functorOf x (aboveApex 0 ⟨0⟩))
    ((((Y.extension g).functorOf x).map ⟨apex 0⟩ ⟨aboveApex 0 ⟨0⟩⟩).app _
      (coneEdge 0 ⟨0⟩ _))).trans ?_)
  refine (congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 1))
      (moduleTuples k).Obj => (⟨_, _, (S.map ⟨apex 0⟩ ⟨aboveApex 0 ⟨0⟩⟩).app (op ⦋0⦌)
        (coneEdge 0 ⟨0⟩ _)⟩ :
      Σ A B : (moduleTuples k).Obj, (SimplicialCategory.sHom A B).obj (op ⦋0⦌)))
    (Y.extension_apexChain g (ComposableArrows.mk₀ p))).trans ?_
  exact congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (moduleTuples k).Obj,
    (SimplicialCategory.sHom A B).obj (op ⦋0⦌)))
      ((Y.exists_coneTupleDiagram g (ComposableArrows.mk₀ p)).choose_spec.2 ⟨0⟩ _ _)

/-- The arrow from the initial object to `p` gives the edge of a map of pairs over the scalar of
the arrow, which sends an element to the value at `p` of its cone. -/
theorem exists_apexPairHom (p : P) :
    ∃ f : (⟨R, K⟩ : SemifreePair k) ⟶ D.pair p,
      SemifreePair.edge f = (Y.extension g).simplex
        (ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of p))) ∧
      (SemifreePair.algMap f ≫ (constIncl (D.tuple p).alg.1).app (op ⦋0⦌)).hom =
        Y.scalars.app (index (ComposableArrows.mk₀ p) ⟨0⟩ (op ⦋0⦌) (coneEdge 0 ⟨0⟩ _)) ∧
      ∀ (e : ℤ) (x : K.toDGModule.deg e)
        (c : (D.elements e).cones (⊤ : (nerve P).Subcomplex)
          (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})),
        (∀ i, (D.evalCone Y.scalars i).toLinearMap (g.toLinearMap x.1) =
          (c.1 i.n i.σ i.j i.d i.b i.s).1) →
        D.vertexElement p e (degreeHom f e x) = (D.elements e).vertexValue p c := by
  obtain ⟨f, hf, halg, hact⟩ := (Y.extension g).exists_pairHom
    (WithInitial.starInitial.to (WithInitial.of p))
  let E := Y.extension g
  suffices ∀ (T T' : SemifreeTuple k)
      (v : (SimplicialCategory.sHom (show (moduleTuples k).Obj from T)
        (show (moduleTuples k).Obj from T')).obj (op ⦋0⦌)),
      (⟨_, _, v⟩ : Σ A B : (moduleTuples k).Obj, (SimplicialCategory.sHom A B).obj (op ⦋0⦌)) =
        ⟨(show (moduleTuples k).Obj from oneTuple R K), D.tuple p,
          Y.apexSimplex g (ComposableArrows.mk₀ p) ⟨0⟩ (op ⦋0⦌) (coneEdge 0 ⟨0⟩ _)⟩ →
      ∀ (a : Fin T.index.card) (b : Fin T'.index.card)
        (hb : fibre (v.1.app _ (𝟙 _)).indexHom b = {a}) (f' : T.pairAt a ⟶ T'.pairAt b)
        (S : (moduleFamily k) _⦋1⦌), SemifreePair.edge f' = S →
      (constIncl T.alg.1).app (op ⦋0⦌) ≫ (v.1.app _ (𝟙 _)).algHom =
        SemifreePair.algMap f' ≫ (constIncl T'.alg.1).app (op ⦋0⦌) →
      (∀ (e : ℤ) (x : (T.pairAt a).module.toDGModule.deg e),
        ModuleTuple.onDegree _ hb e (T.constantAt a e x) =
          T'.constantAt b e (degreeHom f' e x)) →
      ∃ f : (⟨R, K⟩ : SemifreePair k) ⟶ D.pair p, SemifreePair.edge f = S ∧
        (SemifreePair.algMap f ≫ (constIncl (D.tuple p).alg.1).app (op ⦋0⦌)).hom =
          Y.scalars.app (index (ComposableArrows.mk₀ p) ⟨0⟩ (op ⦋0⦌) (coneEdge 0 ⟨0⟩ _)) ∧
        ∀ (e : ℤ) (x : K.toDGModule.deg e)
          (c : (D.elements e).cones (⊤ : (nerve P).Subcomplex)
            (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})),
          (∀ i, (D.evalCone Y.scalars i).toLinearMap (g.toLinearMap x.1) =
            (c.1 i.n i.σ i.j i.d i.b i.s).1) →
          D.vertexElement p e (degreeHom f e x) = (D.elements e).vertexValue p c from
    this _ _ _ (Y.mk_app_diagram_extension g p) (E.position _) (E.position _)
      (E.fibre_levelMor _ _ _ _ _) f _ hf halg hact
  intro T T' v hv
  cases hv
  intro (a : Fin 1) b hb f' S hS halg' hact'
  obtain rfl : a = 0 := Subsingleton.elim a 0
  obtain rfl := D.eq_position p b
  rw [Y.apexSimplex_app] at halg'
  refine ⟨f', hS, (congrArg (fun φ => φ.hom) halg').symm, fun e x c hc =>
    (hact' e x).symm.trans (Subtype.ext ?_)⟩
  refine (congrArg Subtype.val (DFunLike.congr_fun (ModuleTuple.onDegree_congr _ hb e
    (Y.apexSimplex_app g _ _ _ _) (fibre_apexIndexHom _ _)) _)).trans ?_
  exact (Y.onDegree_apexLevel_toBaseChange g _ _ _ _ x.2 _).trans (hc _)

end DerivedGeometry.ModuleDiagram.AlgebraCone
