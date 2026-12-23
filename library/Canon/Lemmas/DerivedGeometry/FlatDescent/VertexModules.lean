import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.ModuleDiagram
import Canon.Lemmas.InfinityCat.AbelianCones.VertexValue

/-!
# The modules of a coherent diagram on the vertices

The vertices of the elements of degree `e` of a coherent diagram of modules at an object are the
elements of degree `e` of its module there, and along an arrow they map by a semilinear map of
pairs whose edge is that of the diagram.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.pair D p`: the algebra and the module at an object;
* `DerivedGeometry.ModuleDiagram.vertexElement`: the elements as vertices, with
  `constantAt_bijective` and `degreeD_constantAt`;
* `DerivedGeometry.ModuleDiagram.exists_pairHom`: the semilinear map of an arrow.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve
  DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeTuple

variable (T : SemifreeTuple k) (a : Fin T.index.card)

/-- The algebra of a tuple with one of its modules. -/
abbrev pairAt : SemifreePair k :=
  ⟨T.alg, T.obj a⟩

/-- An element of a module of a tuple, as a vertex of the elements of its degree. -/
noncomputable def constantAt (e : ℤ) :
    (T.obj a).toDGModule.deg e →+ (T.degreePart a e).obj (op ⦋0⦌) :=
  AddMonoidHom.mk'
    (fun x => ⟨(T.obj a).toBaseChange ((constIncl T.alg.1).app (op ⦋0⦌)).hom x.1,
      (T.obj a).toBaseChange_mem _ x.2⟩)
    fun x y => Subtype.ext (map_add _ x.1 y.1)

/-- Vertices of the elements of one degree are the elements. -/
theorem constantAt_bijective (e : ℤ) : Function.Bijective (T.constantAt a e) := by
  classical
  have hφ := DGModule.constIncl_zero_bijective (R := T.alg.1)
  let φ : T.alg.1.obj ⟶ ((tensorForms T.alg.1).obj (op ⦋0⦌)).obj :=
    ((constIncl T.alg.1).app (op ⦋0⦌)).hom
  have hinj : Function.Injective ((T.obj a).toBaseChange φ) :=
    Finsupp.mapRange_injective φ.toAlgHom (map_zero _) hφ.1
  refine ⟨fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), ?_⟩
  rintro ⟨c, hc⟩
  choose g hg using fun r => hφ.2 r
  have hg0 : g 0 = 0 := hφ.1 ((hg 0).trans (map_zero _).symm)
  let z : (T.obj a).basis →₀ T.alg.1.obj.carrier :=
    (show (T.obj a).basis →₀ _ from c).mapRange g hg0
  have hz : (T.obj a).toBaseChange φ z = c := Finsupp.ext fun i => hg _
  refine ⟨⟨z, fun i => ?_⟩, Subtype.ext hz⟩
  have h1 : φ.toAlgHom (z i) ∈ ((tensorForms T.alg.1).obj (op ⦋0⦌)).obj.deg
      (e - (T.obj a).degree i) := (hg _).symm ▸ hc i
  have h2 := (CommDGAlgCat.map_decompose ((constIncl T.alg.1).app (op ⦋0⦌)) (z i)
    (e - (T.obj a).degree i)).trans (DirectSum.decompose_of_mem_same _ h1)
  rw [← hφ.1 h2]
  exact Subtype.property _

/-- The vertices of the elements commute with the differential. -/
theorem degreeD_constantAt {e e' : ℤ} (h : e' + 1 = e) (x : (T.obj a).toDGModule.deg e) :
    (T.degreeD a e e').app (op ⦋0⦌) (T.constantAt a e x) =
      T.constantAt a e' ⟨(T.obj a).toDGModule.d x.1,
        (eq_sub_of_add_eq h).symm ▸ (T.obj a).toDGModule.d_mem x.2⟩ :=
  Subtype.ext ((T.degreeD_apply h _).trans
    ((T.obj a).toBaseChange_d ((constIncl T.alg.1).app (op ⦋0⦌)).hom x.1).symm)

end SemifreeTuple

namespace ModuleDiagram

variable {P : Type u} [Category.{u} P] (D : ModuleDiagram k P)

/-- The algebra and the module at an object. -/
noncomputable abbrev pair (p : P) : SemifreePair k :=
  (D.tuple p).pairAt (D.position p)

/-- An element of the module at an object, as a vertex of the elements of its degree. -/
noncomputable abbrev vertexElement (p : P) (e : ℤ) :
    (D.pair p).module.toDGModule.deg e →+ ((D.elements e).obj p).obj (op ⦋0⦌) :=
  (D.tuple p).constantAt (D.position p) e

/-- A map of pairs on elements of one degree. -/
noncomputable def degreeHom {X Y : SemifreePair k} (f : X ⟶ Y) (e : ℤ)
    (x : X.module.toDGModule.deg e) : Y.module.toDGModule.deg e :=
  ⟨DGModuleOver.Hom.apply f x.1, DGModuleOver.Hom.apply_mem f x.2⟩

/-- The simplex of an arrow lies among the single modules. -/
theorem simplex_mem_singleModules {n : ℕ} (σ : ComposableArrows P n) :
    D.simplex σ ∈ (singleModules k).obj (op ⦋n⦌) :=
  (mem_ofSimplex_vertex_iff _ _).2 (D.toNFin_simplex σ)

/-- An arrow acts on the vertices by a map of pairs whose edge is its simplex, and whose map of
algebras is that of the simplex. -/
theorem exists_pairHom {p q : P} (g : p ⟶ q) :
    ∃ f : D.pair p ⟶ D.pair q, SemifreePair.edge f = D.simplex (ComposableArrows.mk₁ g) ∧
      (constIncl (D.tuple p).alg.1).app (op ⦋0⦌) ≫
          (D.levelMor (ComposableArrows.mk₁ g) ⟨0⟩ ⟨1⟩ _
            (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)).algHom =
        SemifreePair.algMap f ≫ (constIncl (D.tuple q).alg.1).app (op ⦋0⦌) ∧
      ∀ (e : ℤ) (x : (D.pair p).module.toDGModule.deg e),
        (D.elements e).edgeAct g (D.vertexElement p e x) =
          D.vertexElement q e (degreeHom f e x) := by
  obtain ⟨X, Y, f, hf⟩ := SemifreePair.exists_edge_eq
    (⟨D.simplex (ComposableArrows.mk₁ g), D.simplex_mem_singleModules _⟩ :
      (singleModules k : SSet.{u + 1}) _⦋1⦌)
  -- the general form, with the objects of the simplex as variables
  suffices ∀ (S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 1))
      (moduleTuples k).Obj) (T T' : SemifreeTuple k) (h : S.obj ⟨⟨0⟩⟩ = T) (h' : S.obj ⟨⟨1⟩⟩ = T'),
      SemifreePair.edge f = S → ∀ (a : Fin T.index.card) (b : Fin T'.index.card),
      ∃ f' : T.pairAt a ⟶ T'.pairAt b, SemifreePair.edge f' = S ∧
        (constIncl T.alg.1).app (op ⦋0⦌) ≫ ((sCast h h' ((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
            (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _))).1.app (op ⦋0⦌)
              (𝟙 _)).algHom =
          SemifreePair.algMap f' ≫ (constIncl T'.alg.1).app (op ⦋0⦌) ∧
        ∀ (hb : fibre ((sCast h h' ((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
            (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _))).1.app (op ⦋0⦌)
              (𝟙 _)).indexHom b = {a})
          (e : ℤ) (x : (T.pairAt a).module.toDGModule.deg e),
          ModuleTuple.onDegree _ hb e (T.constantAt a e x) =
            T'.constantAt b e (degreeHom f' e x) by
    obtain ⟨f', hf', halg, hact⟩ := this (D.functorOf (ComposableArrows.mk₁ g)) _ _
      (D.obj_functorOf _ _) (D.obj_functorOf _ _) hf (D.position p) (D.position q)
    exact ⟨f', hf', halg,
      fun e x => hact (D.fibre_levelMor (ComposableArrows.mk₁ g) ⟨0⟩ ⟨1⟩ _ _) e x⟩
  rintro _ _ _ rfl rfl rfl (a : Fin 1) (b : Fin 1)
  obtain rfl : a = 0 := Subsingleton.elim a 0
  obtain rfl : b = 0 := Subsingleton.elim b 0
  refine ⟨f, rfl, ?_⟩
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 1)) (moduleTuples k).Obj :=
    SemifreePair.edge f
  have hv : (S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
      (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _) =
        homEquiv' _ _ ((SemifreePair.toTuples k ⋙ tupleConstantForms k).map f) := by
    have h := underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙
        ComposableArrows.mk₁ ((SemifreePair.toTuples k ⋙ tupleConstantForms k).map f))
      (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :)
    rw [underlying_map] at h
    refine Eq.trans ?_ ((homEquiv' _ _).symm_apply_eq.1 h)
    exact congrArg ((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have key : ((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
      (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)).1.app (op ⦋0⦌) (𝟙 _) =
        tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌) := by
    rw [hv]
    rfl
  refine ⟨?_, fun hb e x => Subtype.ext ?_⟩
  · refine Eq.trans ?_ (constIncl_formsMap (SemifreePair.algMap f) (op ⦋0⦌))
    exact congrArg ((constIncl X.alg.1).app (op ⦋0⦌) ≫ ·)
      ((congrArg (fun G => G.algHom) key).trans
        (tupleExtension_algHom (SemifreePair.tupleHom f) (op ⦋0⦌)))
  refine (congrArg Subtype.val (DFunLike.congr_fun (ModuleTuple.onDegree_congr _ hb e key
    (key ▸ hb)) _)).trans ?_
  exact SemifreePair.coe_onDegree_tupleExtension f (op ⦋0⦌) 0 _ x.2

end ModuleDiagram

end DerivedGeometry
