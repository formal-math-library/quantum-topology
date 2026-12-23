import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexModules
import Canon.Lemmas.InfinityCat.AbelianCones.EdgeAct

/-!
# The homology of a coherent diagram of modules

The homology groups of the modules of a coherent diagram form, in every degree, a functor of
semilinear maps over the homology rings of degree zero of its algebras, and they are the homology
of the vertices of its elements.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.arrow`: the map of pairs of an arrow;
* `DerivedGeometry.ModuleDiagram.zeroMap`, with `zeroMap_id` and `zeroMap_comp`;
* `DerivedGeometry.ModuleDiagram.homologyMap`, with `homologyMap_id` and `homologyMap_comp`;
* `DerivedGeometry.ModuleDiagram.vertexCycle`, with `exists_vertexCycle_eq`,
  `exists_d_eq_vertexCycle_iff` and `edgeAct_vertexCycle`: the comparison with the vertices.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve
  DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P] (D : ModuleDiagram k P)

/-- The map of pairs of an arrow. -/
noncomputable def arrow {p q : P} (g : p ⟶ q) : D.pair p ⟶ D.pair q :=
  (D.exists_pairHom g).choose

/-- The edge of the map of an arrow is its simplex. -/
theorem edge_arrow {p q : P} (g : p ⟶ q) :
    SemifreePair.edge (D.arrow g) = D.simplex (ComposableArrows.mk₁ g) :=
  (D.exists_pairHom g).choose_spec.1

/-- An arrow acts on the vertices by its map of pairs. -/
theorem edgeAct_vertexElement {p q : P} (g : p ⟶ q) (e : ℤ)
    (x : (D.pair p).module.toDGModule.deg e) :
    (D.elements e).edgeAct g (D.vertexElement p e x) =
      D.vertexElement q e (degreeHom (D.arrow g) e x) :=
  (D.exists_pairHom g).choose_spec.2.2 e x

/-! ### Homology in degree zero of the algebras -/

/-- The homology ring of degree zero at an object. -/
noncomputable abbrev zeroRing (p : P) : Type u :=
  (D.pair p).alg.1.zeroHomology

/-- The map of homology rings of an arrow. -/
noncomputable def zeroMap {p q : P} (g : p ⟶ q) : D.zeroRing p →+* D.zeroRing q :=
  (CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (D.arrow g))).toRingHom

/-- The map of algebras of the path without intermediate vertex in a chain is that of the arrow
between its ends. -/
theorem constIncl_comp_levelMor_edge {n : ℕ} (σ : ComposableArrows P n) (i j : Level.{u} n)
    (h : i ≤ j) :
    (constIncl (D.tuple (σ.obj i.down)).alg.1).app (op ⦋0⦌) ≫
        (D.levelMor σ i j _ (Chains.edge i j h _)).algHom =
      SemifreePair.algMap (D.arrow (σ.map (homOfLE (show i.down ≤ j.down from h)))) ≫
        (constIncl (D.tuple (σ.obj j.down)).alg.1).app (op ⦋0⦌) := by
  let f : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe i.down j.down h
  let g := σ.map (homOfLE (show i.down ≤ j.down from h))
  let τ := σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor
  have hs : (Chains.push (levelMap f)
      (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) (op ⦋0⦌)) :
        (Chains i j).obj (op ⦋0⦌)) = Chains.edge i j h _ :=
    Chains.ext fun _ => (Chains.push_obj _ _ _).trans (Set.image_pair _ _ _)
  have h₁ : (⟨_, _, (D.diagram σ).app i j _ (Chains.edge i j h (op ⦋0⦌))⟩ :
      Σ A B : (moduleTuples k).Obj, (SimplicialCategory.sHom A B).obj (op ⦋0⦌)) =
      ⟨_, _, (D.diagram τ).app ⟨0⟩ ⟨1⟩ _
        (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)⟩ := by
    rw [← hs]
    refine (mk_sCast (D.obj_functorOf σ (levelMap f ⟨0⟩)) (D.obj_functorOf σ (levelMap f ⟨1⟩))
      _).trans (Eq.trans ?_ (mk_sCast (D.obj_functorOf τ ⟨0⟩) (D.obj_functorOf τ ⟨1⟩) _).symm)
    exact congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 1))
        (moduleTuples k).Obj => (⟨_, _, (S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
          (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)⟩ :
        Σ A B : (moduleTuples k).Obj, (SimplicialCategory.sHom A B).obj (op ⦋0⦌)))
      (D.simplex_comap f σ)
  have h₂ : (⟨_, _, (D.diagram τ).app ⟨0⟩ ⟨1⟩ _
      (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)⟩ :
      Σ A B : (moduleTuples k).Obj, (SimplicialCategory.sHom A B).obj (op ⦋0⦌)) =
      ⟨_, _, (D.diagram (ComposableArrows.mk₁ g)).app ⟨0⟩ ⟨1⟩ _
        (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)⟩ :=
    congrArg (fun χ : ComposableArrows P 1 => (⟨_, _, (D.diagram χ).app ⟨0⟩ ⟨1⟩ _
      (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)⟩ :
      Σ A B : (moduleTuples k).Obj, (SimplicialCategory.sHom A B).obj (op ⦋0⦌)))
      (ComposableArrows.ext₁ (F := τ) (G := ComposableArrows.mk₁ g) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h₃ : (D.diagram σ).app i j _ (Chains.edge i j h (op ⦋0⦌)) =
      (D.diagram (ComposableArrows.mk₁ g)).app ⟨0⟩ ⟨1⟩ _
        (Chains.edge (⟨0⟩ : Level.{u} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _) :=
    eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (h₁.trans h₂)).2)).2
  exact (congrArg (fun v => (constIncl (D.tuple (σ.obj i.down)).alg.1).app (op ⦋0⦌) ≫
    (v.1.app (op ⦋0⦌) (𝟙 _)).algHom) h₃).trans (D.exists_pairHom g).choose_spec.2.1

/-- An identity induces the identity on homology rings. -/
theorem zeroMap_id (p : P) (r : D.zeroRing p) : D.zeroMap (𝟙 p) r = r := by
  have h : D.levelMor (ComposableArrows.mk₀ p) (⟨0⟩ : Level.{u} 0) ⟨0⟩ (op ⦋0⦌)
      (Chains.id (⟨0⟩ : Level.{u} 0) _) = 𝟙 ((D.tuple p).level (op ⦋0⦌)) :=
    (congrArg (fun v : (SimplicialCategory.sHom (show (moduleTuples k).Obj from D.tuple p)
        (D.tuple p)).obj (op ⦋0⦌) => v.1.app (op ⦋0⦌) (𝟙 _))
      ((D.diagram (ComposableArrows.mk₀ p)).app_id (⟨0⟩ : Level.{u} 0) _)).trans (sId_app _ _)
  have he : Chains.edge (⟨0⟩ : Level.{u} 0) ⟨0⟩ le_rfl (op ⦋0⦌) = Chains.id _ _ :=
    Chains.ext fun i => (Chains.edge_obj _ _ _ _ i).trans
      ((Set.pair_eq_singleton _).trans (Chains.id_obj _ _ i).symm)
  have hk := D.constIncl_comp_levelMor_edge (ComposableArrows.mk₀ p) ⟨0⟩ ⟨0⟩ le_rfl
  rw [he, h] at hk
  have hg : (ComposableArrows.mk₀ p).map (homOfLE (le_refl (0 : Fin 1))) = 𝟙 p := rfl
  refine (zeroHomologyPointEquiv (D.pair p).alg.1).symm.injective ?_
  exact ((congrArg (fun φ => CommDGAlgCat.zeroHomologyMap φ r)
    (hk.symm.trans (Category.comp_id _))).symm.trans
      (AlgHom.congr_fun (CommDGAlgCat.zeroHomologyMap_comp _ _) r)).symm.trans rfl

variable [Algebra ℚ k]

/-- The maps of homology rings compose. -/
theorem zeroMap_comp {p q r : P} (g : p ⟶ q) (g' : q ⟶ r) (x : D.zeroRing p) :
    D.zeroMap (g ≫ g') x = D.zeroMap g' (D.zeroMap g x) := by
  let σ := ComposableArrows.mk₂ g g'
  let a : Level.{u} 2 := ⟨0⟩
  let b : Level.{u} 2 := ⟨1⟩
  let c : Level.{u} 2 := ⟨2⟩
  have hab : a ≤ b := (by decide : (0 : Fin 3) ≤ 1)
  have hbc : b ≤ c := (by decide : (1 : Fin 3) ≤ 2)
  let long : (SimplicialThickening.mk a) ⟶ (SimplicialThickening.mk c) :=
    { I := Set.univ
      left := trivial
      right := trivial
      left_le := fun t _ => (Fin.zero_le t.down :)
      le_right := fun t _ => (Fin.le_last t.down :) }
  let short := edgePath a c (hab.trans hbc)
  let H : (Chains a c).obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ (⟨⟨⟨Set.subset_univ _⟩⟩⟩ : short ⟶ long)
  let e : (SimplicialCategory.sHom (show (semifreeAlgebras k).Obj from (D.tuple p).alg)
      (D.tuple r).alg) _⦋1⦌ :=
    ((moduleTuplesToAlgebras k).map _ _).app _ ((D.diagram σ).app a c (op ⦋1⦌) H)
  have hface : ∀ i : Fin 2, SimplicialObject.δ
      (SimplicialCategory.sHom (show (semifreeAlgebras k).Obj from (D.tuple p).alg)
        (D.tuple r).alg) i e =
      ((moduleTuplesToAlgebras k).map _ _).app _
        ((D.diagram σ).app a c (op ⦋0⦌) ((Chains a c).map (SimplexCategory.δ i).op H)) := fun i =>
    (NatTrans.naturality_apply ((moduleTuplesToAlgebras k).map _ _)
      (SimplexCategory.δ i).op _).symm.trans
        (congrArg _ ((D.diagram σ).app_map a c (SimplexCategory.δ i).op H).symm)
  have hconst := isConstantOnEdges_semifreeZeroHomology e
  rw [hface, hface] at hconst
  replace hconst := ((semifreeZeroHomology_map_vertex _).symm.trans
    (hconst.trans (semifreeZeroHomology_map_vertex _)) :)
  have hs₁ : (Chains a c).map (SimplexCategory.δ (1 : Fin 2)).op H =
      Chains.edge a c (hab.trans hbc) (op ⦋0⦌) := Chains.ext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have hs₀ : (Chains a c).map (SimplexCategory.δ (0 : Fin 2)).op H =
      Chains.comp (Chains.edge a b hab (op ⦋0⦌)) (Chains.edge b c hbc (op ⦋0⦌)) := by
    refine Chains.ext fun i => Set.ext fun t => ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [Chains.comp_obj]
      obtain ⟨t⟩ := t
      fin_cases t
      exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr (Or.inr rfl)]
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      trivial
  rw [hs₁, hs₀] at hconst
  have hcomp : D.levelMor σ a c _ (Chains.comp (Chains.edge a b hab (op ⦋0⦌))
      (Chains.edge b c hbc _)) = D.levelMor σ a b _ (Chains.edge a b hab _) ≫
        D.levelMor σ b c _ (Chains.edge b c hbc _) :=
    (congrArg (fun v => v.1.app (op ⦋0⦌) (𝟙 _))
      ((D.diagram σ).app_comp a b c _ _ _)).trans (sComp_app _ _)
  refine (zeroHomologyPointEquiv (D.pair r).alg.1).symm.injective ?_
  have key : ∀ (i j : Level.{u} 2) (h : i ≤ j) (y : D.zeroRing (σ.obj i.down)),
      CommDGAlgCat.zeroHomologyMap (D.levelMor σ i j _ (Chains.edge i j h _)).algHom
          ((zeroHomologyPointEquiv (D.pair (σ.obj i.down)).alg.1).symm y) =
        (zeroHomologyPointEquiv (D.pair (σ.obj j.down)).alg.1).symm
          (D.zeroMap (σ.map (homOfLE (show i.down ≤ j.down from h))) y) := fun i j h y =>
    ((AlgHom.congr_fun (CommDGAlgCat.zeroHomologyMap_comp _ _) y).symm.trans
      (congrArg (fun φ => CommDGAlgCat.zeroHomologyMap φ y)
        (D.constIncl_comp_levelMor_edge σ i j h))).trans
          (AlgHom.congr_fun (CommDGAlgCat.zeroHomologyMap_comp _ _) y)
  refine (key a c (hab.trans hbc) x).symm.trans ?_
  refine Eq.trans ?_ ((congrArg (CommDGAlgCat.zeroHomologyMap
    (D.levelMor σ b c _ (Chains.edge b c hbc _)).algHom) (key a b hab x)).trans (key b c hbc _))
  refine (congrArg (fun φ => φ.hom ((zeroHomologyPointEquiv (D.pair p).alg.1).symm x)) hconst).trans
    ?_
  exact (congrArg (fun φ : (D.tuple p).level (op ⦋0⦌) ⟶ (D.tuple r).level (op ⦋0⦌) =>
    CommDGAlgCat.zeroHomologyMap φ.algHom ((zeroHomologyPointEquiv (D.pair p).alg.1).symm x))
      hcomp).trans (AlgHom.congr_fun (CommDGAlgCat.zeroHomologyMap_comp _ _) _)

omit [Algebra ℚ k]

/-! ### Homology of the modules -/

/-- The homology of degree `e` of the module at an object. -/
noncomputable abbrev homologyGroup (p : P) (e : ℤ) : Type u :=
  (D.pair p).module.toDGModule.homology e

/-- The map on homology of an arrow. -/
noncomputable def homologyMap {p q : P} (g : p ⟶ q) (e : ℤ) :
    D.homologyGroup p e →ₛₗ[D.zeroMap g] D.homologyGroup q e :=
  DGModule.homologyMapAlong (SemifreePair.algMap (D.arrow g)) (DGModuleOver.Hom.map (D.arrow g)) e

/-- A cycle, as a vertex of the elements of its degree. -/
noncomputable def vertexCycle (p : P) (e : ℤ) :
    (D.pair p).module.toDGModule.cycles e →+ ((D.elements e).obj p).obj (op ⦋0⦌) :=
  (D.vertexElement p e).comp
    (AddMonoidHom.mk' (fun c => ⟨c.1, c.2.1⟩) fun _ _ => rfl)

/-- The vertices of cycles are cycles. -/
theorem differential_vertexCycle (p : P) (e : ℤ) (c : (D.pair p).module.toDGModule.cycles e)
    (e'' : ℤ) : ((D.complex.d e e'').app p).app _ (D.vertexCycle p e c) = 0 := by
  by_cases h : e'' + 1 = e
  · refine ((D.tuple p).degreeD_constantAt (D.position p) h _).trans ?_
    exact (congrArg (D.vertexElement p e'')
      (Subtype.ext (show (D.pair p).module.toDGModule.d c.1 = 0 from c.2.2))).trans (map_zero _)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (D.complex.shape e e'' h p) _) _

/-- A vertex that is a cycle is the vertex of a cycle. -/
theorem exists_vertexCycle_eq (p : P) (e : ℤ) (z : ((D.elements e).obj p).obj (op ⦋0⦌))
    (hz : ∀ e'', ((D.complex.d e e'').app p).app _ z = 0) :
    ∃ c, D.vertexCycle p e c = z := by
  obtain ⟨x, rfl⟩ := ((D.tuple p).constantAt_bijective (D.position p) e).2 z
  have h := ((D.tuple p).degreeD_constantAt (D.position p) (sub_add_cancel e 1) x).symm.trans
    (hz (e - 1))
  refine ⟨⟨x.1, x.2, congrArg Subtype.val
    (((D.tuple p).constantAt_bijective (D.position p) (e - 1)).1 (h.trans (map_zero _).symm))⟩, rfl⟩

/-- The vertex of a cycle bounds exactly when the class of the cycle is zero. -/
theorem exists_d_eq_vertexCycle_iff (p : P) (e : ℤ)
    (c : (D.pair p).module.toDGModule.cycles e) :
    (∃ y, ((D.complex.d (e + 1) e).app p).app _ y = D.vertexCycle p e c) ↔
      (QuotientAddGroup.mk c : D.homologyGroup p e) = 0 := by
  refine Iff.trans ?_ (DGModule.mk_eq_zero_iff c).symm
  refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy, hd⟩ => ⟨D.vertexElement p (e + 1) ⟨y, hy⟩, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := ((D.tuple p).constantAt_bijective (D.position p) (e + 1)).2 y
    exact ⟨x.1, x.2, congrArg Subtype.val (((D.tuple p).constantAt_bijective (D.position p) e).1
      (((D.tuple p).degreeD_constantAt (D.position p) rfl x).symm.trans hy))⟩
  · exact ((D.tuple p).degreeD_constantAt (D.position p) rfl ⟨y, hy⟩).trans
      (congrArg (D.vertexElement p e) (Subtype.ext hd))

/-- An arrow acts on the vertices of cycles by its map on cycles. -/
theorem edgeAct_vertexCycle {p q : P} (g : p ⟶ q) (e : ℤ)
    (c : (D.pair p).module.toDGModule.cycles e) :
    (D.elements e).edgeAct g (D.vertexCycle p e c) = D.vertexCycle q e
      (DGModule.cyclesMapAlong (SemifreePair.algMap (D.arrow g))
        (DGModuleOver.Hom.map (D.arrow g)) e c) :=
  D.edgeAct_vertexElement g e _

/-- An identity induces the identity on homology. -/
theorem homologyMap_id (p : P) (e : ℤ) (x : D.homologyGroup p e) :
    D.homologyMap (𝟙 p) e x = x := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  exact (congrArg Subtype.val (((D.tuple p).constantAt_bijective (D.position p) e).1
    ((D.edgeAct_vertexCycle (𝟙 p) e c).symm.trans (AbDiagram.edgeAct_id p _))) :)

/-- The maps on homology compose. -/
theorem homologyMap_comp [Algebra ℚ k] {p q r : P} (g : p ⟶ q) (g' : q ⟶ r) (e : ℤ)
    (x : D.homologyGroup p e) :
    D.homologyMap (g ≫ g') e x = D.homologyMap g' e (D.homologyMap g e x) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, hy⟩ := AbComplex.exists_edgeAct_comp_sub (V := D.complex) D.isFillable_valueComplex e
    g g' (D.vertexCycle p e c) (D.differential_vertexCycle p e c)
  refine (sub_eq_zero.1 (((D.exists_d_eq_vertexCycle_iff r e _).1 ⟨y, hy.trans ?_⟩))).symm
  exact (congrArg₂ (· - ·)
    ((congrArg ((D.elements e).edgeAct g') (D.edgeAct_vertexCycle g e c)).trans
    (D.edgeAct_vertexCycle g' e _)) (D.edgeAct_vertexCycle (g ≫ g') e c)).trans
      (map_sub (D.vertexCycle r e) _ _).symm

end DerivedGeometry.ModuleDiagram
