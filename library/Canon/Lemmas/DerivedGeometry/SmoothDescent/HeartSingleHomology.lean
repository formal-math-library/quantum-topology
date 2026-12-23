import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.PairEdgeInjective
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Homology on the family of single modules

An algebra with a module has as homology in degree `n` a module over the homology algebra of
degree zero, and a map of pairs a semilinear map between these.  As the edge of a map of pairs
determines it and two-simplices give compositions, this is a functor on the homotopy category of
the family of single modules.

## Main definitions

* `DerivedGeometry.RingModule k`: commutative algebras with a module;
* `DerivedGeometry.SemifreePair.ringHomologyIn n X`: homology in degree `n` of a pair, with
  `ringHomology X` the case of degree zero;
* `DerivedGeometry.singleHomologyIn k n`: the functors.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet InfinityCat CoherentNerve
open SSet.Truncated (HomotopyCategory)

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- A commutative algebra with a module over it. -/
structure RingModule : Type (u + 1) where
  /-- The algebra. -/
  ring : CommAlgCat.{u} k
  /-- The module. -/
  module : ModuleCat.{u} ring

namespace RingModule

variable {k}

/-- A map of algebras with a semilinear map of modules. -/
@[ext]
structure Hom (M N : RingModule k) : Type u where
  /-- The map of algebras. -/
  ring : M.ring ⟶ N.ring
  /-- The map of modules. -/
  map : M.module →+ N.module
  /-- It is semilinear. -/
  map_smul : ∀ (r : M.ring) (m : M.module), map (r • m) = ring.hom r • map m

instance category : Category.{u} (RingModule k) where
  Hom := Hom
  id M := ⟨𝟙 _, AddMonoidHom.id _, fun _ _ => rfl⟩
  comp f g := ⟨f.ring ≫ g.ring, g.map.comp f.map, fun r m =>
    (congrArg g.map (f.map_smul r m)).trans (g.map_smul _ _)⟩

/-- The map of modules of a map, as a semilinear map. -/
abbrev Hom.semilinear {M N : RingModule k} (f : M ⟶ N) :
    M.module →ₛₗ[f.ring.hom.toRingHom] N.module where
  toFun := f.map
  map_add' := map_add f.map
  map_smul' := f.map_smul

/-- The functor to the algebras. -/
@[simps]
def ringFunctor : RingModule k ⥤ CommAlgCat.{u} k where
  obj M := M.ring
  map f := f.ring

end RingModule

namespace SemifreePair

variable {k}

/-- Homology in degree `n` of a pair, over homology in degree zero of its algebra. -/
noncomputable abbrev ringHomologyIn (n : ℤ) (X : SemifreePair k) : RingModule k :=
  ⟨CommAlgCat.of k X.alg.1.zeroHomology, ModuleCat.of _ (X.module.toDGModule.homology n)⟩

/-- Homology in degree zero of a pair. -/
noncomputable abbrev ringHomology (X : SemifreePair k) : RingModule k :=
  ringHomologyIn 0 X

/-- The map on homology in degree `n` of a map of pairs. -/
noncomputable def ringHomologyMapIn (n : ℤ) {X Y : SemifreePair k} (f : X ⟶ Y) :
    X.ringHomologyIn n ⟶ Y.ringHomologyIn n where
  ring := CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap (algMap f))
  map := (DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) n).toAddMonoidHom
  map_smul := (DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) n).map_smulₛₗ

/-- The map on homology in degree zero of a map of pairs. -/
noncomputable abbrev ringHomologyMap {X Y : SemifreePair k} (f : X ⟶ Y) :
    X.ringHomology ⟶ Y.ringHomology :=
  ringHomologyMapIn 0 f

/-- Equal arrows of pairs have the same map on homology. -/
theorem arrowMk_ringHomologyMap {n : ℤ} {X Y X' Y' : SemifreePair k} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : Arrow.mk f = Arrow.mk g) :
    Arrow.mk (ringHomologyMapIn n f) = Arrow.mk (ringHomologyMapIn n g) :=
  congrArg (fun a : Arrow (SemifreePair k) => Arrow.mk (ringHomologyMapIn n a.hom)) h

/-- The vertex of a pair determines it. -/
theorem toSingle_vertex_injective {X Y : SemifreePair k}
    (h : (toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
      (toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ Y)) : X = Y :=
  tuple_injective (congrArg (fun S : (singleModules k : SSet.{u + 1}) _⦋0⦌ =>
    (show SemifreeTuple k from (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (moduleTuples k).Obj
        from S.1).obj ⟨⟨0⟩⟩)) h)

/-- The source of the edge of a map is the vertex of its source. -/
theorem δ_one_edgeOne {X Y : SemifreePair k} (f : X ⟶ Y) :
    (singleModules k : SSet.{u + 1}).δ 1 (edgeOne f) =
      (toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ X) :=
  (SSet.δ_naturality_apply (toSingle k) 1 _).symm.trans
    (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The target of the edge of a map is the vertex of its target. -/
theorem δ_zero_edgeOne {X Y : SemifreePair k} (f : X ⟶ Y) :
    (singleModules k : SSet.{u + 1}).δ 0 (edgeOne f) =
      (toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ Y) :=
  (SSet.δ_naturality_apply (toSingle k) 0 _).symm.trans
    (congrArg _ (ComposableArrows.ext₀ rfl))

/-- Every vertex of the single modules is that of a pair. -/
theorem exists_toSingle_vertex (v : (singleModules k : SSet.{u + 1}) _⦋0⦌) :
    ∃ X : SemifreePair k, (toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ X) = v := by
  obtain ⟨X, Y, f, hf⟩ := exists_edgeOne_eq ((singleModules k : SSet.{u + 1}).σ 0 v)
  refine ⟨X, (δ_one_edgeOne f).symm.trans ?_⟩
  rw [hf]
  exact δ_comp_σ_succ_apply (i := 0) v

/-- The pair of a vertex of the single modules. -/
noncomputable def ofVertex (v : (singleModules k : SSet.{u + 1}) _⦋0⦌) : SemifreePair k :=
  (exists_toSingle_vertex v).choose

theorem toSingle_ofVertex (v : (singleModules k : SSet.{u + 1}) _⦋0⦌) :
    (toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ (ofVertex v)) = v :=
  (exists_toSingle_vertex v).choose_spec

theorem ofVertex_toSingle (X : SemifreePair k) :
    ofVertex ((toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) = X :=
  toSingle_vertex_injective (toSingle_ofVertex _)

/-- An edge of single modules is that of a map between the pairs of its ends. -/
theorem exists_edgeMap_of_edge {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : Edge a b) :
    ∃ f : ofVertex a ⟶ ofVertex b, edge f = e.edge.1 := by
  obtain ⟨X, Y, f, hf⟩ := exists_edgeOne_eq e.edge
  have hX : X = ofVertex a := toSingle_vertex_injective
    ((δ_one_edgeOne f).symm.trans ((congrArg _ hf).trans
      (e.src_eq.trans (toSingle_ofVertex a).symm)))
  have hY : Y = ofVertex b := toSingle_vertex_injective
    ((δ_zero_edgeOne f).symm.trans ((congrArg _ hf).trans
      (e.tgt_eq.trans (toSingle_ofVertex b).symm)))
  subst hX hY
  exact ⟨f, congrArg Subtype.val hf⟩

/-- The map of pairs of an edge of single modules. -/
noncomputable def edgeMap {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : Edge a b) :
    ofVertex a ⟶ ofVertex b :=
  (exists_edgeMap_of_edge e).choose

theorem edge_edgeMap {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : Edge a b) :
    edge (edgeMap e) = e.edge.1 :=
  (exists_edgeMap_of_edge e).choose_spec

/-- The map of an edge with the simplex of a map of pairs is that map. -/
theorem arrowMk_edgeMap {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : Edge a b)
    {X Y : SemifreePair k} (f : X ⟶ Y) (h : edge f = e.edge.1) :
    Arrow.mk (edgeMap e) = Arrow.mk f :=
  arrowMk_eq_of_edge_eq _ _ ((edge_edgeMap e).trans h.symm)

/-- An identity acts as the identity on homology. -/
theorem ringHomologyMap_id {n : ℤ} (X : SemifreePair k) : ringHomologyMapIn n (𝟙 X) = 𝟙 _ := by
  refine RingModule.Hom.ext (CommAlgCat.hom_ext ?_) (AddMonoidHom.ext fun c => ?_)
  · exact CommDGAlgCat.zeroHomologyMap_id
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    rfl

/-- The edge of an identity edge acts as the identity on homology. -/
theorem ringHomologyMap_edgeMap_id {n : ℤ} (a : (singleModules k : SSet.{u + 1}) _⦋0⦌) :
    ringHomologyMapIn n (edgeMap (Edge.id a)) = 𝟙 _ := by
  have h := arrowMk_ringHomologyMap (n := n) (arrowMk_edgeMap (Edge.id a) (𝟙 (ofVertex a))
    (congrArg Subtype.val ((congrArg ((toSingle k).app (op ⦋1⦌))
      (show ComposableArrows.mk₁ (𝟙 (ofVertex a)) =
        (nerve (SemifreePair k)).σ 0 (ComposableArrows.mk₀ (ofVertex a)) from
        ComposableArrows.ext₁ rfl rfl (by simp; rfl))).trans
      ((SSet.σ_naturality_apply (toSingle k) 0 _).trans (congrArg _ (toSingle_ofVertex a))))))
  rw [ringHomologyMap_id] at h
  exact Arrow.mk_injective _ _ h

end SemifreePair

section Triangle

open SemifreePair

variable {k}

/-- A two-simplex of single modules, as a coherent diagram on three ordered objects. -/
noncomputable def triangleDiagram (t : (singleModules k : SSet.{u + 1}) _⦋2⦌) :
    ModuleDiagram k (ULift.{u} (Fin 3)) where
  simplex {n} σ := ((singleModules k : SSet.{u + 1}).map
    (Quiver.Hom.op (show ⦋n⦌ ⟶ ⦋2⦌ from SimplexCategory.Hom.mk ⟨fun i => (σ.obj i).down,
      fun i j h => (leOfHom (σ.map (homOfLE h)) : σ.obj i ≤ σ.obj j)⟩)) t).1
  simplex_comap {m n} f σ := by
    let φ : ⦋n⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk ⟨fun i => (σ.obj i).down,
      fun i j h => (leOfHom (σ.map (homOfLE h)) : σ.obj i ≤ σ.obj j)⟩
    exact congrArg Subtype.val
      (Functor.map_comp_apply (singleModules k : SSet.{u + 1}) φ.op f.op t).symm
  toNFin_simplex σ := (mem_ofSimplex_vertex_iff _ _).1
    ((singleModules k : SSet.{u + 1}).map _ t).2

variable [Algebra ℚ k]

/-- The maps on homology of the edges of a two-simplex compose. -/
theorem ringHomologyMap_edgeMap_comp {n : ℤ} {a b c : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    {e₀₁ : Edge a b} {e₁₂ : Edge b c} {e₀₂ : Edge a c}
    (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    ringHomologyMapIn n (edgeMap e₀₁) ≫ ringHomologyMapIn n (edgeMap e₁₂) =
      ringHomologyMapIn n (edgeMap e₀₂) := by
  let D := triangleDiagram h.simplex
  let g : (⟨0⟩ : ULift.{u} (Fin 3)) ⟶ ⟨1⟩ := homOfLE (by decide : (0 : Fin 3) ≤ 1)
  let g' : (⟨1⟩ : ULift.{u} (Fin 3)) ⟶ ⟨2⟩ := homOfLE (by decide : (1 : Fin 3) ≤ 2)
  have hedge : ∀ {p q : ULift.{u} (Fin 3)} (m : p ⟶ q) (i : Fin 3),
      (∀ l : Fin 2, ((ComposableArrows.mk₁ m).obj l).down = Fin.succAbove i l) →
      edge (D.arrow m) = ((singleModules k : SSet.{u + 1}).δ i h.simplex).1 := fun m i hi =>
    (D.edge_arrow m).trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ =>
      ((singleModules k : SSet.{u + 1}).map φ.op h.simplex).1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hi))))
  have h₂ := arrowMk_edgeMap e₀₁ (D.arrow g)
    ((hedge g 2 (fun l => by fin_cases l <;> rfl)).trans (congrArg Subtype.val h.d₂))
  have h₀ := arrowMk_edgeMap e₁₂ (D.arrow g')
    ((hedge g' 0 (fun l => by fin_cases l <;> rfl)).trans (congrArg Subtype.val h.d₀))
  have h₁ := arrowMk_edgeMap e₀₂ (D.arrow (g ≫ g'))
    ((hedge (g ≫ g') 1 (fun l => by fin_cases l <;> rfl)).trans (congrArg Subtype.val h.d₁))
  have key : ringHomologyMapIn n (D.arrow g) ≫ ringHomologyMapIn n (D.arrow g') =
      ringHomologyMapIn n (D.arrow (g ≫ g')) := by
    refine RingModule.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun r => ?_))
      (AddMonoidHom.ext fun x => ?_)
    · exact (D.zeroMap_comp g g' r).symm
    · exact (D.homologyMap_comp g g' n x).symm
  refine Arrow.mk_injective _ _ ?_
  have transfer : ∀ {X Y Z X' Y' Z' : RingModule k} (f : X ⟶ Y) (f' : Y ⟶ Z) (p : X' ⟶ Y')
      (p' : Y' ⟶ Z'), Arrow.mk f = Arrow.mk p → Arrow.mk f' = Arrow.mk p' →
        Arrow.mk (f ≫ f') = Arrow.mk (p ≫ p') := by
    intro X Y Z X' Y' Z' f f' p p' e e'
    obtain rfl : X = X' := congrArg (fun a : Arrow (RingModule k) => a.left) e
    obtain rfl : Y = Y' := congrArg (fun a : Arrow (RingModule k) => a.right) e
    obtain rfl : Z = Z' := congrArg (fun a : Arrow (RingModule k) => a.right) e'
    rw [Arrow.mk_injective _ _ e, Arrow.mk_injective _ _ e']
  exact (transfer _ _ _ _ (arrowMk_ringHomologyMap h₂) (arrowMk_ringHomologyMap h₀)).trans
    ((congrArg Arrow.mk key).trans (arrowMk_ringHomologyMap h₁).symm)

variable (k) in
/-- **Homology in degree `n`, on the homotopy category of single modules.** -/
noncomputable def singleHomologyIn (n : ℤ) :
    ((truncation 2).obj (singleModules k : SSet.{u + 1})).HomotopyCategory ⥤ RingModule k :=
  HomotopyCategory.lift (fun v => (ofVertex v).ringHomologyIn n)
    (fun e => ringHomologyMapIn n (edgeMap (Edge.ofTruncated e)))
    (fun v => ringHomologyMap_edgeMap_id v)
    (fun h => ringHomologyMap_edgeMap_comp (Edge.CompStruct.ofTruncated h))

end Triangle

end DerivedGeometry
