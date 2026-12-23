import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexModules
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Triangles of single modules on homology in degree zero

A triangle of the family of modules between single modules whose edges are those of semilinear
maps makes the long map act on cycles of degree zero as the composite, up to boundaries: by the
composition law of the homotopy category the two are the ends of an edge of maps, and the values
of such an edge at the two vertices of the interval differ by a boundary.

## Main results

* `DerivedGeometry.SemifreeTuple.sub_mem_boundaries_of_faces`: the values at the vertices of the
  interval of a cycle of any degree differ by a boundary;
* `DerivedGeometry.SemifreePair.sub_mem_boundaries_of_edge`: maps joined by an edge;
* `DerivedGeometry.SemifreePair.exists_edge_of_triangle`: a triangle joins the composite to the
  long map by an edge of maps;
* `DerivedGeometry.SemifreePair.sub_mem_boundaries_of_triangle`: triangles.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject SimplicialCategory SSet InfinityCat
  DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A morphism of tuples sends the elements of one degree that are cycles to cycles. -/
theorem ModuleTuple.d_onDegree_eq_zero {A B : ModuleTuple.{u} k} (G : A ⟶ B)
    {a : Fin A.index.card} {b : Fin B.index.card} (h : fibre G.indexHom b = {a}) {e : ℤ}
    (u : (A.obj a).deg e) (hu : (A.obj a).d u.1 = 0) :
    (B.obj b).d (ModuleTuple.onDegree G h e u).1 = 0 := by
  refine (ModuleTuple.d_onDegree G h e u).trans ?_
  have h₀ : (⟨(A.obj a).d u.1, (A.obj a).d_mem u.2⟩ : (A.obj a).deg (e - 1)) = 0 := Subtype.ext hu
  rw [h₀]
  exact congrArg Subtype.val (map_zero (ModuleTuple.onDegree G h (e - 1)))

/-- A cycle, as a constant element at a level, is a cycle. -/
theorem SemifreeTuple.d_map_constantAt (T : SemifreeTuple k) (a : Fin T.index.card) {e : ℤ}
    {d : SimplexCategoryᵒᵖ} (θ : op ⦋0⦌ ⟶ d) (x : (T.obj a).toDGModule.deg e)
    (hx : (T.obj a).toDGModule.d x.1 = 0) :
    ((T.level d).obj a).d ((T.degreePart a e).map θ (T.constantAt a e x)).1 = 0 := by
  have h₀ : ((T.level (op ⦋0⦌)).obj a).d (T.constantAt a e x).1 = 0 := by
    let φ := ((constIncl T.alg.1).app (op ⦋0⦌)).hom
    exact ((T.obj a).toBaseChange_d φ x.1).symm.trans
      ((congrArg ((T.obj a).toBaseChange φ) hx).trans (map_zero ((T.obj a).toBaseChange φ)))
  refine (T.restrict_d θ a (T.constantAt a e x).1).symm.trans ?_
  exact (congrArg (T.restrict θ a) h₀).trans (map_zero (T.restrict θ a))

/-- The values at the vertices of the interval of a cycle at the first level differ by a
boundary. -/
theorem SemifreeTuple.sub_mem_boundaries_of_faces [Algebra ℚ k] (T : SemifreeTuple k)
    (a : Fin T.index.card) {e : ℤ} (z : (T.degreePart a e) _⦋1⦌)
    (hz : ((T.level (op ⦋1⦌)).obj a).d z.1 = 0) {x y : (T.obj a).toDGModule.deg e}
    (hx : (T.obj a).toDGModule.d x.1 = 0)
    (h₁ : (T.degreePart a e).δ 1 z = T.constantAt a e x)
    (h₀ : (T.degreePart a e).δ 0 z = T.constantAt a e y) :
    y.1 - x.1 ∈ (T.obj a).toDGModule.boundaries e := by
  let Q := T.degreePart a e
  let σ : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.σ (0 : Fin 1)).op
  let δ' : Fin 2 → (op ⦋1⦌ ⟶ op ⦋0⦌) := fun i => (SimplexCategory.δ i).op
  have hc : ∀ i, Q.map (δ' i) (Q.map σ (T.constantAt a e x)) = T.constantAt a e x := fun i => by
    rw [← ConcreteCategory.comp_apply, ← Q.map_comp, show σ ≫ δ' i = 𝟙 _ by
      rw [← op_comp]; exact congrArg Quiver.Hom.op (Subsingleton.elim _ _), Q.map_id]
    rfl
  let z' : Q _⦋1⦌ := z - Q.map σ (T.constantAt a e x)
  have hzd : ((T.level (op ⦋1⦌)).obj a).d z'.1 = 0 := by
    refine (map_sub _ z.1 (Q.map σ (T.constantAt a e x)).1).trans ?_
    rw [hz, zero_sub, neg_eq_zero]
    exact T.d_map_constantAt a σ x hx
  obtain ⟨p, -, hp⟩ := T.exists_degreeD_eq (j := a) (e := e + 1) (e' := e) rfl 0 z'
    (fun i hi => by
      obtain rfl : i = 1 := (Fin.eq_one_of_ne_zero i hi)
      refine (map_sub (Q.map (δ' 1)).hom z _).trans ?_
      rw [hc]
      exact sub_eq_zero.2 h₁)
    hzd
  obtain ⟨b, hb⟩ := (T.constantAt_bijective a (e + 1)).2
    ((T.degreePart a (e + 1)).map (δ' 0) p)
  refine AddSubgroup.mem_map.2 ⟨b.1, b.2, congrArg Subtype.val
    ((T.constantAt_bijective a e).1 (a₁ := ⟨_, by simpa using (T.obj a).toDGModule.d_mem b.2⟩)
      (a₂ := ⟨_, sub_mem y.2 x.2⟩) ?_)⟩
  refine (T.degreeD_constantAt a (e := e + 1) (e' := e) rfl b).symm.trans ?_
  rw [hb]
  refine (NatTrans.naturality_apply (T.degreeD a (e + 1) e) (δ' 0) p).trans ?_
  rw [hp]
  refine (map_sub (Q.map (δ' 0)).hom z _).trans ?_
  rw [hc]
  exact (congrArg (· - T.constantAt a e x) h₀).trans (map_sub (T.constantAt a e) y x).symm

end DerivedGeometry

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] {X Y Z : SemifreePair k}

/-- The value at a level of a simplex of maps between single modules keeps the position, if its
restriction to a vertex does. -/
theorem fibre_app_eq {X Y : SemifreePair k} {d : SimplexCategoryᵒᵖ}
    (F : (SimplicialCategory.sHom X.tuple.forms Y.tuple.forms).obj d) (θ : d ⟶ op ⦋0⦌)
    (h : (((SimplicialCategory.sHom X.tuple.forms Y.tuple.forms).map θ F).app (op ⦋0⦌)
      (𝟙 _)).indexHom = 𝟙 (FinPtd.of.{u} 1)) :
    fibre (F.app d (𝟙 d)).indexHom (0 : Fin 1) = {(0 : Fin 1)} := by
  have hsq := congrArg ModuleTuple.Hom.indexHom (F.naturality θ (𝟙 d))
  change 𝟙 _ ≫ (F.app (op ⦋0⦌) (𝟙 d ≫ θ)).indexHom = (F.app d (𝟙 d)).indexHom ≫ 𝟙 _ at hsq
  have hθ : ((SimplicialCategory.sHom X.tuple.forms Y.tuple.forms).map θ F).app (op ⦋0⦌) (𝟙 _) =
      F.app (op ⦋0⦌) (𝟙 d ≫ θ) :=
    congrArg (F.app (op ⦋0⦌)) ((Category.comp_id θ).trans (Category.id_comp θ).symm)
  rw [Category.comp_id, Category.id_comp, ← hθ, h] at hsq
  rw [← hsq]
  exact ModuleTuple.fibre_id _

/-- At a vertex, a simplex of maps that is a map of pairs there is the extension of that map. -/
theorem app_eq_tupleExtension {f : X ⟶ Y} {i : Fin 2}
    (e : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple) _⦋1⦌)
    (h : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ i e =
      homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f)) :
    ((SimplicialCategory.sHom X.tuple.forms Y.tuple.forms).map (SimplexCategory.δ i).op e.1).app
        (op ⦋0⦌) (𝟙 _) = tupleExtension (tupleHom f) (op ⦋0⦌) :=
  congrArg (fun v : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple) _⦋0⦌ =>
    v.1.app (op ⦋0⦌) (𝟙 _)) h

/-- An edge of maps that is a map of pairs at one vertex keeps the position. -/
theorem fibre_app_edge {f : X ⟶ Y} {i : Fin 2}
    (e : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple) _⦋1⦌)
    (h : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ i e =
      homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f)) :
    fibre (e.1.app (op ⦋1⦌) (𝟙 _)).indexHom (0 : Fin 1) = {(0 : Fin 1)} :=
  fibre_app_eq e.1 (SimplexCategory.δ i).op
    ((congrArg ModuleTuple.Hom.indexHom (app_eq_tupleExtension e h)).trans
      (tupleExtension_indexHom _ _))

/-- The value of an edge of maps on a constant element is, at a vertex where it is a map of pairs,
the image under that map. -/
theorem δ_onDegree_edge {f : X ⟶ Y} {i : Fin 2}
    (e : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple) _⦋1⦌)
    (h : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ i e =
      homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f))
    (hfib : fibre (e.1.app (op ⦋1⦌) (𝟙 _)).indexHom (0 : Fin 1) = {(0 : Fin 1)}) {n : ℤ}
    {x : X.module.toDGModule.carrier} (hx : x ∈ X.module.toDGModule.deg n) :
    (Y.tuple.degreePart (0 : Fin 1) n).δ i
        (ModuleTuple.onDegree (e.1.app (op ⦋1⦌) (𝟙 _)) hfib n
          ((X.tuple.degreePart (0 : Fin 1) n).σ 0 (X.tuple.constantAt (0 : Fin 1) n ⟨x, hx⟩))) =
      Y.tuple.constantAt (0 : Fin 1) n
        ⟨DGModuleOver.Hom.apply f x, DGModuleOver.Hom.apply_mem f hx⟩ := by
  let P := X.tuple.degreePart (0 : Fin 1) n
  let σ : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.σ (0 : Fin 1)).op
  let δ' : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ i).op
  let c : P _⦋0⦌ := X.tuple.constantAt (0 : Fin 1) n ⟨x, hx⟩
  have hc : P.map δ' (P.map σ c) = c := by
    rw [← ConcreteCategory.comp_apply, ← P.map_comp, show σ ≫ δ' = 𝟙 _ by
      rw [← op_comp]; exact congrArg Quiver.Hom.op (Subsingleton.elim _ _), P.map_id]
    rfl
  have hf := app_eq_tupleExtension e h
  have hfib' : fibre (((SimplicialCategory.sHom X.tuple.forms Y.tuple.forms).map δ' e.1).app
      (op ⦋0⦌) (𝟙 _)).indexHom (0 : Fin 1) = {(0 : Fin 1)} := by
    rw [(congrArg ModuleTuple.Hom.indexHom hf).trans (tupleExtension_indexHom _ _)]
    exact ModuleTuple.fibre_id _
  refine (Y.tuple.onDegree_map e.1 δ' hfib hfib' n (P.map σ c)).symm.trans ?_
  refine (congrArg (ModuleTuple.onDegree _ hfib' n) hc).trans ?_
  refine Subtype.ext ((congrArg Subtype.val (DFunLike.congr_fun
    (ModuleTuple.onDegree_congr _ hfib' n hf (hf ▸ hfib')) c)).trans ?_)
  exact coe_onDegree_tupleExtension f (op ⦋0⦌) 0 _ hx

variable [Algebra ℚ k]

/-- Maps of pairs that are the ends of an edge of maps differ by boundaries on cycles of degree
zero. -/
theorem sub_mem_boundaries_of_edge {f g : X ⟶ Y}
    (e : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple) _⦋1⦌)
    (h₁ : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ 1 e =
      homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map f))
    (h₀ : (@sHom (moduleTuples k).Obj _ _ X.tuple Y.tuple).δ 0 e =
      homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map g))
    {x : X.module.toDGModule.carrier} (hx : x ∈ X.module.toDGModule.cycles 0) :
    DGModuleOver.Hom.apply g x - DGModuleOver.Hom.apply f x ∈
      Y.module.toDGModule.boundaries 0 := by
  have hfib := fibre_app_edge e h₁
  exact Y.tuple.sub_mem_boundaries_of_faces (0 : Fin 1)
    (x := ⟨DGModuleOver.Hom.apply f x, DGModuleOver.Hom.apply_mem f hx.1⟩)
    (y := ⟨DGModuleOver.Hom.apply g x, DGModuleOver.Hom.apply_mem g hx.1⟩)
    (ModuleTuple.onDegree (e.1.app (op ⦋1⦌) (𝟙 _)) hfib 0
      ((X.tuple.degreePart (0 : Fin 1) 0).σ 0 (X.tuple.constantAt (0 : Fin 1) 0 ⟨x, hx.1⟩)))
    (ModuleTuple.d_onDegree_eq_zero _ hfib _
      (X.tuple.d_map_constantAt (0 : Fin 1) _ ⟨x, hx.1⟩ hx.2))
    ((DGModuleOver.Hom.apply_d f x).symm.trans
      ((congrArg (DGModuleOver.Hom.apply f) hx.2).trans (map_zero f.map.toLinearMap)))
    (δ_onDegree_edge e h₁ hfib hx.1) (δ_onDegree_edge e h₀ hfib hx.1)

omit [Algebra ℚ k] in
/-- The edge of a map of pairs is that of the map with forms. -/
theorem edge_eq_ofNerve (f : X ⟶ Y) : edge f = (CoherentNerve.ofNerve (moduleTuples k).Obj).app
    (op ⦋1⦌) (ComposableArrows.mk₁ ((toTuples k ⋙ tupleConstantForms k).map f)) :=
  congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

omit [Algebra ℚ k] in
/-- A triangle of edges of maps of pairs joins the long map to the composite by an edge of
maps. -/
theorem exists_edge_of_triangle [Quasicategory (moduleFamily k)] {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} {t : (moduleFamily k) _⦋2⦌} (h₂ : (moduleFamily k).δ 2 t = edge f)
    (h₀ : (moduleFamily k).δ 0 t = edge g) (h₁ : (moduleFamily k).δ 1 t = edge h) :
    ∃ e : (@sHom (moduleTuples k).Obj _ _ X.tuple Z.tuple) _⦋1⦌,
      (@sHom (moduleTuples k).Obj _ _ X.tuple Z.tuple).δ 1 e =
          homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map h) ∧
        (@sHom (moduleTuples k).Obj _ _ X.tuple Z.tuple).δ 0 e =
          homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map (f ≫ g)) := by
  let E : ∀ {P Q : SemifreePair k}, (P ⟶ Q) →
      SSet.Edge ((toFamily k).app _ (nerveEquiv.symm P)) ((toFamily k).app _ (nerveEquiv.symm Q)) :=
    fun q => (nerve.edgeMk q).map (toFamily k)
  obtain ⟨t', h₂', h₀', h₁'⟩ := exists_triangle f g
  have e := (TwoCells.nonempty_compStruct_iff (E f) (E g) (E h)).1
    ⟨{ simplex := t, d₂ := h₂, d₀ := h₀, d₁ := h₁ }⟩
  have e' := (TwoCells.nonempty_compStruct_iff (E f) (E g) (E (f ≫ g))).1
    ⟨{ simplex := t', d₂ := h₂', d₀ := h₀', d₁ := h₁' }⟩
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (E (f ≫ g)) (SSet.Edge.id _) (E h)).2 (by
    rw [← e', e]
    exact (congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _))
  let F := toTuples k ⋙ tupleConstantForms k
  have hid : (moduleFamily k).σ 0 ((toFamily k).app _ (nerveEquiv.symm Z)) =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (F.obj Z))) := by
    refine ((SSet.σ_naturality_apply (toFamily k) 0 (nerveEquiv.symm Z)).symm.trans ?_).trans
      (congrArg (fun v => (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ v)) (F.map_id Z))
    exact (congrArg ((toFamily k).app (op ⦋1⦌)) (Edge.ext_iff.1 (nerve.edgeMk_id Z)).symm).trans
      (edge_eq_ofNerve (𝟙 Z))
  obtain ⟨d, hd₁, hd₀⟩ := (CoherentNerve.exists_two_simplex_iff (C := (moduleTuples k).Obj)
    (F.map h) (F.map (f ≫ g))).1 ⟨s.simplex, s.d₀.trans hid,
      s.d₁.trans (edge_eq_ofNerve h), s.d₂.trans (edge_eq_ofNerve (f ≫ g))⟩
  exact ⟨d, hd₁, hd₀⟩

/-- A triangle of edges of maps of pairs makes the long map act as the composite on cycles of
degree zero, up to boundaries. -/
theorem sub_mem_boundaries_of_triangle [Quasicategory (moduleFamily k)] {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} {t : (moduleFamily k) _⦋2⦌} (h₂ : (moduleFamily k).δ 2 t = edge f)
    (h₀ : (moduleFamily k).δ 0 t = edge g) (h₁ : (moduleFamily k).δ 1 t = edge h)
    {x : X.module.toDGModule.carrier} (hx : x ∈ X.module.toDGModule.cycles 0) :
    DGModuleOver.Hom.apply g (DGModuleOver.Hom.apply f x) - DGModuleOver.Hom.apply h x ∈
      Z.module.toDGModule.boundaries 0 := by
  obtain ⟨e, he₁, he₀⟩ := exists_edge_of_triangle h₂ h₀ h₁
  exact sub_mem_boundaries_of_edge e he₁ he₀ hx

end DerivedGeometry.SemifreePair
