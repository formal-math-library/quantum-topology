import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem.Fibration
import Canon.CategoryTheory.InfinityTwo.Seq
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.SSet.LocalSystemCat.Fibration

/-!
# Checks of the ∞-category of local systems

* The vertices of `LocSys(C)` are the pairs of a Kan complex `X` and a map `L : X ⟶ C`, with
  image `X` in spaces: `vertex_surjective`, `vertex_injective`, `proj_vertex`.
* The vertices over a Kan complex `X` are the local systems on `X`, and none lies over a
  simplicial set that is not a Kan complex: `existsUnique_vertex_over`, `not_exists_vertex`.
* The edges from `(X, L)` to `(Y, M)` over `f : X ⟶ Y` are the edges of `Fun(X, C)` from `L`
  to `f ≫ M`: `edge_surjective`, `edge_injective`, `exists_edge_iff`.
* The projection is a Cartesian fibration, and the source of a Cartesian edge over `f` into
  `(Y, M)` is the precomposition `f ≫ M`: `isCartesianFibration_proj`,
  `isCartesianEdge_pullback`, `δ_one_pullback`.
* The projection forgets the local system only, and edges need not be strictly commutative
  triangles: `proj_obj`, `exists_edge_over_degenerate`.
* For `C` the interval category there is an edge over the identity of the point from `0` to
  `1`, none back, and this edge is not Cartesian: `exists_edge_zero_one`,
  `not_exists_edge_one_zero`, `not_isCartesianEdge_zero_one`.
-/

namespace SSet.LocalSystemCat.Sanity

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite CoherentNerve

variable {C : QCat.{u + 1}}

section Vertices

variable (X : SSet.{u}) [KanComplex X]

/-- A Kan complex as an object of the category of Kan complexes. -/
abbrev kan : ObjectProperty.FullSubcategory fun X : SSet.{u} => KanComplex X := ⟨X, inferInstance⟩

/-- A Kan complex as a vertex of spaces. -/
noncomputable def spacePoint : kanComplexNerve.{u} _⦋0⦌ :=
  (ofNerve _).app (op ⦋0⦌) (ComposableArrows.mk₀ (kan X))

variable {X}

/-- A Kan complex `X` with a map to `C` as a vertex of `LocSys(C)`. -/
noncomputable def vertex (L : uliftFunctor.{u + 1}.obj X ⟶ C.obj) : (LocalSystemCat C) _⦋0⦌ where
  base := spacePoint X
  cone := (ofNerve (Spaces C)).app (op ⦋1⦌) (ComposableArrows.mk₁ (toTip (X := kan X) L))
  δ_last_cone := by
    refine Eq.trans ?_ (inclusion_ofNerve C (op ⦋0⦌) (ComposableArrows.mk₀ (kan X))).symm
    exact (SSet.δ_naturality_apply (ofNerve (Spaces C)) (n := 0) (Fin.last 1) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  obj_last := rfl

/-- The vertex of `(X, L)` lies over `X`. -/
theorem proj_vertex (L : uliftFunctor.{u + 1}.obj X ⟶ C.obj) :
    (proj C).app _ (vertex L) = spacePoint X :=
  rfl

/-- A vertex of spaces determines its Kan complex. -/
theorem spacePoint_injective {Y : SSet.{u}} [KanComplex Y] (h : spacePoint X = spacePoint Y) :
    X = Y :=
  congrArg (fun y => (EnrichedFunctor.obj y ⟨⟨0⟩⟩).obj) h

/-- Every vertex of `LocSys(C)` is a Kan complex with a map to `C`. -/
theorem vertex_surjective (y : (LocalSystemCat C) _⦋0⦌) :
    ∃ (Y : SSet.{u}) (_ : KanComplex Y) (M : uliftFunctor.{u + 1}.obj Y ⟶ C.obj), y = vertex M := by
  have key : ∀ {a b : Spaces C} (g : a ⟶ b)
      (Y : ObjectProperty.FullSubcategory fun X : SSet.{u} => KanComplex X), a = some Y →
      b = none → y.cone = (ofNerve (Spaces C)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) →
      ∃ (Y : SSet.{u}) (_ : KanComplex Y) (M : uliftFunctor.{u + 1}.obj Y ⟶ C.obj),
        y = vertex M := by
    rintro _ _ g Y rfl rfl hy
    exact ⟨Y.obj, Y.2, g.hom, Simplex.ext_cone hy⟩
  exact key _ (EnrichedFunctor.obj y.base ⟨⟨0⟩⟩) (congrArg (fun F : EnrichedFunctor SSet.{u + 1}
    (SimplicialThickening (ULift.{u + 1} (Fin 1))) (Spaces C) => F.obj ⟨⟨0⟩⟩) y.δ_last_cone)
    y.obj_last (eq_ofOrderFunctor_mk₁ y.cone)

/-- A map to `C` is determined by its vertex. -/
theorem vertex_injective (L L' : uliftFunctor.{u + 1}.obj X ⟶ C.obj) (h : vertex L = vertex L') :
    L = L' := by
  have := ofNerve_app_injective (Spaces C) _ (congrArg Simplex.cone h)
  exact congrArg InducedCategory.Hom.hom
    ((Functor.congr_hom this (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
      ((Category.id_comp _).trans (Category.comp_id _)))

variable (X) in
/-- The vertices over `X` are the maps from `X` to `C`, each once. -/
theorem existsUnique_vertex_over (y : (LocalSystemCat C) _⦋0⦌)
    (hy : (proj C).app _ y = spacePoint X) :
    ∃! L : uliftFunctor.{u + 1}.obj X ⟶ C.obj, y = vertex L := by
  obtain ⟨Y, hY, M, rfl⟩ := vertex_surjective y
  obtain rfl := spacePoint_injective hy
  exact ⟨M, rfl, fun L hL => vertex_injective _ _ hL.symm⟩

/-- The interval, which is not a Kan complex, is the space of no vertex. -/
theorem not_exists_vertex (y : (LocalSystemCat C) _⦋0⦌) :
    (EnrichedFunctor.obj ((proj C).app _ y) ⟨⟨0⟩⟩).obj ≠ (Δ[1] : SSet.{u}) := fun h =>
  HigherCat.not_kanComplex_stdSimplex_one (h ▸ (EnrichedFunctor.obj ((proj C).app _ y) ⟨⟨0⟩⟩).2)

/-- The projection keeps the Kan complex of a vertex. -/
theorem proj_obj (y : (LocalSystemCat C) _⦋0⦌) :
    some (EnrichedFunctor.obj ((proj C).app (op ⦋0⦌) y) ⟨⟨0⟩⟩) =
      EnrichedFunctor.obj y.cone ⟨⟨0⟩⟩ :=
  congrArg (fun F : EnrichedFunctor SSet.{u + 1} (SimplicialThickening (ULift.{u + 1} (Fin 1)))
    (Spaces C) => F.obj ⟨⟨0⟩⟩) y.δ_last_cone.symm

/-- For a terminal `C` there is at most one vertex over each Kan complex. -/
theorem proj_injective_of_isTerminal (hC : Limits.IsTerminal C.obj) :
    Function.Injective ((proj C).app (op ⦋0⦌)) := fun y y' h => by
  obtain ⟨X, hX, L, rfl⟩ := vertex_surjective y
  obtain ⟨X', hX', L', rfl⟩ := vertex_surjective y'
  obtain rfl := spacePoint_injective h
  rw [hC.hom_ext L L']

end Vertices

section Edges

variable {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]

/-- A map of Kan complexes as a map of the category of Kan complexes. -/
abbrev kanMap (f : X ⟶ Y) : kan X ⟶ kan Y := ObjectProperty.homMk f

/-- A map of Kan complexes as an edge of spaces. -/
noncomputable def spaceEdge (f : X ⟶ Y) : kanComplexNerve.{u} _⦋1⦌ :=
  (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (kanMap f))

/-- The edge of a map starts at its source and ends at its target. -/
theorem δ_spaceEdge (f : X ⟶ Y) :
    kanComplexNerve.{u}.δ 1 (spaceEdge f) = spacePoint X ∧
      kanComplexNerve.{u}.δ 0 (spaceEdge f) = spacePoint Y := by
  constructor
  · exact (SSet.δ_naturality_apply (ofNerve _) (n := 0) 1
      (ComposableArrows.mk₁ (kanMap f))).symm.trans
      (congrArg (fun x => (ofNerve _).app (op ⦋0⦌) x) (ComposableArrows.ext₀ rfl :
        (nerve _).δ 1 (ComposableArrows.mk₁ (kanMap f)) = ComposableArrows.mk₀ (kan X)))
  · exact (SSet.δ_naturality_apply (ofNerve _) (n := 0) 0
      (ComposableArrows.mk₁ (kanMap f))).symm.trans
      (congrArg (fun x => (ofNerve _).app (op ⦋0⦌) x) (ComposableArrows.ext₀ rfl :
        (nerve _).δ 0 (ComposableArrows.mk₁ (kanMap f)) = ComposableArrows.mk₀ (kan Y)))

/-- A map is determined by its edge of spaces. -/
theorem spaceEdge_injective (f g : X ⟶ Y) (h : spaceEdge f = spaceEdge g) : f = g := by
  have := ofNerve_app_injective _ (op ⦋1⦌) (a₁ := ComposableArrows.mk₁ (kanMap f))
    (a₂ := ComposableArrows.mk₁ (kanMap g)) h
  exact congrArg (fun f : kan X ⟶ kan Y => f.hom)
    ((Functor.congr_hom this (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
      ((Category.id_comp _).trans (Category.comp_id _)))

/-- Every edge of spaces is the edge of a map of Kan complexes. -/
theorem spaceEdge_surjective (s : kanComplexNerve.{u} _⦋1⦌) :
    ∃ (X Y : SSet.{u}) (_ : KanComplex X) (_ : KanComplex Y) (f : X ⟶ Y), s = spaceEdge f :=
  ⟨_, _, (EnrichedFunctor.obj s ⟨⟨0⟩⟩).2, (EnrichedFunctor.obj s ⟨⟨1⟩⟩).2, _,
    eq_ofOrderFunctor_mk₁ s⟩

/-- The edge from `(X, L)` to `(Y, M)` over `f` given by an edge `η` of `Fun(X, C)` from `L` to
`f ≫ M`. -/
noncomputable def edge (f : X ⟶ Y) (M : uliftFunctor.{u + 1}.obj Y ⟶ C.obj)
    (η : (sHom (uliftFunctor.{u + 1}.obj X) C.obj) _⦋1⦌)
    (hη : (sHom (uliftFunctor.{u + 1}.obj X) C.obj).δ 0 η =
      homEquiv' _ C.obj (uliftFunctor.{u + 1}.map f ≫ M)) : (LocalSystemCat C) _⦋1⦌ where
  base := spaceEdge f
  cone := triangle ((space C).map (kanMap f)) (toTip M) η hη
  δ_last_cone := by
    refine (δ_two_triangle ((space C).map (kanMap f)) (toTip M) η hη).trans (Eq.trans
      (congrArg _ ?_) (inclusion_ofNerve C (op ⦋1⦌) (ComposableArrows.mk₁ (kanMap f))).symm)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obj_last := rfl

variable (f : X ⟶ Y) (M : uliftFunctor.{u + 1}.obj Y ⟶ C.obj)
  (η : (sHom (uliftFunctor.{u + 1}.obj X) C.obj) _⦋1⦌)
  (hη : (sHom (uliftFunctor.{u + 1}.obj X) C.obj).δ 0 η =
    homEquiv' _ C.obj (uliftFunctor.{u + 1}.map f ≫ M))

/-- The comparison edge of the edge of `η` is `η`. -/
theorem comparison_edge : comparison (edge f M η hη) = η :=
  twoCell_triangle ((space C).map (kanMap f)) (toTip M) η hη

/-- The edge of `η` lies over `f`. -/
theorem proj_edge : (proj C).app _ (edge f M η hη) = spaceEdge f :=
  rfl

/-- The edge of `η` ends at `(Y, M)`. -/
theorem δ_zero_edge : (LocalSystemCat C).δ 0 (edge f M η hη) = vertex M :=
  Simplex.ext_cone ((δ_cone 0 _).trans (δ_zero_triangle ((space C).map (kanMap f)) (toTip M) η hη))

/-- The edge of `η` starts at the origin of `η`. -/
theorem δ_one_edge : (LocalSystemCat C).δ 1 (edge f M η hη) =
    vertex ((homEquiv' _ C.obj).symm ((sHom (uliftFunctor.{u + 1}.obj X) C.obj).δ 1 η)) :=
  Simplex.ext_cone ((δ_cone 1 _).trans (δ_one_triangle ((space C).map (kanMap f)) (toTip M) η hη))

/-- An edge is determined by its comparison edge. -/
theorem edge_injective (η' : (sHom (uliftFunctor.{u + 1}.obj X) C.obj) _⦋1⦌)
    (hη' : (sHom (uliftFunctor.{u + 1}.obj X) C.obj).δ 0 η' =
      homEquiv' _ C.obj (uliftFunctor.{u + 1}.map f ≫ M))
    (h : edge f M η hη = edge f M η' hη') : η = η' :=
  triangle_injective ((space C).map (kanMap f)) (toTip M) hη hη' (congrArg Simplex.cone h)

omit [KanComplex X] [KanComplex Y] in
/-- Every edge of `LocSys(C)` is the edge of its comparison edge. -/
theorem edge_surjective (y : (LocalSystemCat C) _⦋1⦌) :
    ∃ (X Y : SSet.{u}) (_ : KanComplex X) (_ : KanComplex Y) (f : X ⟶ Y)
      (M : uliftFunctor.{u + 1}.obj Y ⟶ C.obj)
      (η : (sHom (uliftFunctor.{u + 1}.obj X) C.obj) _⦋1⦌) (hη : _), y = edge f M η hη := by
  have key : ∀ {a b c : Spaces C} (f : a ⟶ b) (g : b ⟶ c) (e : (sHom a c) _⦋1⦌)
      (he : (sHom a c).δ 0 e = homEquiv' a c (f ≫ g))
      (X Y : ObjectProperty.FullSubcategory fun X : SSet.{u} => KanComplex X),
      a = some X → b = some Y → c = none → y.cone = triangle f g e he →
      ∃ (X Y : SSet.{u}) (_ : KanComplex X) (_ : KanComplex Y) (f : X ⟶ Y)
        (M : uliftFunctor.{u + 1}.obj Y ⟶ C.obj)
        (η : (sHom (uliftFunctor.{u + 1}.obj X) C.obj) _⦋1⦌) (hη : _), y = edge f M η hη := by
    rintro _ _ _ f g e he X Y rfl rfl rfl hy
    obtain ⟨f', hf⟩ : ∃ f' : X.obj ⟶ Y.obj, uliftFunctor.{u + 1}.map f' = f.hom :=
      Ulift.fullyFaithful.map_surjective _
    obtain ⟨M, rfl⟩ : ∃ M, toTip M = g := ⟨g.hom, rfl⟩
    obtain rfl : (space C).map (ObjectProperty.homMk f') = f := InducedCategory.hom_ext hf
    exact ⟨X.obj, Y.obj, X.2, Y.2, f', M, e, he, Simplex.ext_cone hy⟩
  have hobj (i : Fin 2) := congrArg (fun F : EnrichedFunctor SSet.{u + 1}
    (SimplicialThickening (ULift.{u + 1} (Fin 2))) (Spaces C) => F.obj ⟨⟨i⟩⟩) y.δ_last_cone
  exact key _ _ _ (δ_zero_twoCell y.cone) _ _ (hobj 0) (hobj 1) y.obj_last (eq_triangle y.cone)

/-- There is an edge from `(X, L)` to `(Y, M)` over `f` exactly when there is an edge from `L`
to `f ≫ M` in `Fun(X, C)`. -/
theorem exists_edge_iff (L : uliftFunctor.{u + 1}.obj X ⟶ C.obj) :
    (∃ y : (LocalSystemCat C) _⦋1⦌, (LocalSystemCat C).δ 1 y = vertex L ∧
      (LocalSystemCat C).δ 0 y = vertex M ∧ (proj C).app _ y = spaceEdge f) ↔
    Nonempty (Edge (homEquiv' _ C.obj L) (homEquiv' _ C.obj (uliftFunctor.{u + 1}.map f ≫ M))) := by
  constructor
  · rintro ⟨y, h₁, h₀, hp⟩
    obtain ⟨X', Y', hX, hY, f', M', η, hη, rfl⟩ := edge_surjective y
    rw [δ_one_edge] at h₁
    rw [δ_zero_edge] at h₀
    rw [proj_edge] at hp
    obtain rfl : X' = X := congrArg (fun y => (EnrichedFunctor.obj y ⟨⟨0⟩⟩).obj) hp
    obtain rfl : Y' = Y := congrArg (fun y => (EnrichedFunctor.obj y ⟨⟨1⟩⟩).obj) hp
    obtain rfl := spaceEdge_injective _ _ hp
    obtain rfl := vertex_injective _ _ h₀
    obtain rfl := vertex_injective _ _ h₁
    exact ⟨⟨η, (Equiv.apply_symm_apply _ _).symm, hη⟩⟩
  · rintro ⟨e⟩
    refine ⟨edge f M e.edge e.tgt_eq, ?_, δ_zero_edge .., proj_edge ..⟩
    rw [δ_one_edge, e.src_eq, Equiv.symm_apply_apply]

end Edges

section Cartesian

variable {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]

/-- The edge over `f` from `(X, f ≫ M)` to `(Y, M)` whose comparison edge is degenerate. -/
noncomputable def pullback (f : X ⟶ Y) (M : uliftFunctor.{u + 1}.obj Y ⟶ C.obj) :
    (LocalSystemCat C) _⦋1⦌ :=
  edge f M (Edge.id (homEquiv' _ C.obj (uliftFunctor.{u + 1}.map f ≫ M))).edge (Edge.id _).tgt_eq

/-- Pulling back along `f` is precomposition with `f`. -/
theorem δ_one_pullback (f : X ⟶ Y) (M : uliftFunctor.{u + 1}.obj Y ⟶ C.obj) :
    (LocalSystemCat C).δ 1 (pullback f M) = vertex (uliftFunctor.{u + 1}.map f ≫ M) := by
  rw [pullback, δ_one_edge, (Edge.id _).src_eq, Equiv.symm_apply_apply]

/-- The edge from `(X, f ≫ M)` to `(Y, M)` is Cartesian. -/
theorem isCartesianEdge_pullback (f : X ⟶ Y) (M : uliftFunctor.{u + 1}.obj Y ⟶ C.obj) :
    IsCartesianEdge (proj C) (pullback f M) :=
  isCartesianEdge_proj _ ⟨(Edge.InvStruct.invStructId
    (homEquiv' _ C.obj (uliftFunctor.{u + 1}.map f ≫ M))).ofEq (comparison_edge f M _ _).symm⟩

omit [KanComplex X] [KanComplex Y] in
/-- The projection is a Cartesian fibration. -/
theorem isCartesianFibration_proj : IsCartesianFibration (proj C) := by
  refine ⟨innerFibration_proj C, fun y s hs => ?_⟩
  obtain ⟨Y, hY, M, rfl⟩ := vertex_surjective y
  obtain ⟨X', Y', hX', hY', f, rfl⟩ := spaceEdge_surjective s
  rw [proj_vertex, (δ_spaceEdge f).2] at hs
  obtain rfl := spacePoint_injective hs
  exact ⟨pullback f M, δ_zero_edge .., proj_edge .., isCartesianEdge_pullback f M⟩

end Cartesian

section Interval

/-- The interval category as an ∞-category. -/
noncomputable def interval : QCat.{1} := ⟨nerve (ULift.{1} (Fin 2)), inferInstance⟩

/-- The point, a Kan complex. -/
theorem kanComplex_point : KanComplex (Δ[0] : SSet.{0}) :=
  HigherCat.kanComplex_stdSimplex_zero

attribute [local instance] kanComplex_point

/-- The point in the universe of `interval`. -/
noncomputable abbrev point : SSet.{1} := uliftFunctor.{1}.obj (Δ[0] : SSet.{0})

/-- The local systems on the point at `0` and at `1`. -/
noncomputable def system (i : Fin 2) : point ⟶ interval.obj :=
  SSet.const (ComposableArrows.mk₀ (ULift.up.{1} i))

/-- Evaluation at the point sends the vertex of a local system to its value. -/
theorem eval_system (i : Fin 2) :
    (localSystemEval point interval ⟨stdSimplex.obj₀Equiv.symm 0⟩).hom.app _
      (homEquiv' point interval.obj (system i)) = ComposableArrows.mk₀ (ULift.up.{1} i) :=
  ComposableArrows.ext₀ rfl

/-- The constant edge of `Fun(Δ[0], C)` from `0` to `1`. -/
noncomputable def systemEdge :
    Edge (homEquiv' point interval.obj (system 0))
      (homEquiv' point interval.obj (uliftFunctor.{1}.map (𝟙 (Δ[0] : SSet.{0})) ≫ system 1)) where
  edge := (constLocalSystem point interval).hom.app _
    (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 (Fin.zero_le (1 : Fin 2)))))
  src_eq := by
    refine (SSet.δ_naturality_apply (constLocalSystem point interval).hom
      (n := 0) 1 _).symm.trans ?_
    rw [show interval.obj.δ 1 (ComposableArrows.mk₁ (homOfLE
      (ULift.up_le.2 (Fin.zero_le (1 : Fin 2))))) =
        ComposableArrows.mk₀ (ULift.up.{1} (0 : Fin 2)) from ComposableArrows.ext₀ rfl]
    apply Functor.HomObj.ext
    funext c a
    ext x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  tgt_eq := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    refine (SSet.δ_naturality_apply (constLocalSystem point interval).hom
      (n := 0) 0 _).symm.trans ?_
    rw [show interval.obj.δ 0 (ComposableArrows.mk₁ (homOfLE
      (ULift.up_le.2 (Fin.zero_le (1 : Fin 2))))) =
        ComposableArrows.mk₀ (ULift.up.{1} (1 : Fin 2)) from ComposableArrows.ext₀ rfl]
    apply Functor.HomObj.ext
    funext c a
    ext x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- There is an edge over the identity of the point from `0` to `1`. -/
theorem exists_edge_zero_one : ∃ y : (LocalSystemCat interval) _⦋1⦌,
    (LocalSystemCat interval).δ 1 y = vertex (X := Δ[0]) (system 0) ∧
      (LocalSystemCat interval).δ 0 y = vertex (X := Δ[0]) (system 1) ∧
      (proj interval).app _ y = spaceEdge (𝟙 (Δ[0] : SSet.{0})) :=
  (exists_edge_iff (𝟙 (Δ[0] : SSet.{0})) (system 1) (system 0)).2 ⟨systemEdge⟩

/-- There is no edge over the identity of the point from `1` to `0`. -/
theorem not_exists_edge_one_zero : ¬ ∃ y : (LocalSystemCat interval) _⦋1⦌,
    (LocalSystemCat interval).δ 1 y = vertex (X := Δ[0]) (system 1) ∧
      (LocalSystemCat interval).δ 0 y = vertex (X := Δ[0]) (system 0) ∧
      (proj interval).app _ y = spaceEdge (𝟙 (Δ[0] : SSet.{0})) := fun h => by
  obtain ⟨e⟩ := (exists_edge_iff (𝟙 (Δ[0] : SSet.{0})) (system 0) (system 1)).1 h
  let e' := e.map (localSystemEval point interval ⟨stdSimplex.obj₀Equiv.symm 0⟩).hom
  have := leOfHom (nerve.homEquiv (e'.ofEq (eval_system 1)
    ((congrArg _ (congrArg (homEquiv' _ _) ((congrArg (· ≫ system 0)
      (uliftFunctor.{1}.map_id (Δ[0] : SSet.{0}))).trans (Category.id_comp (system 0))))).trans
        (eval_system 0))))
  exact absurd (ULift.up_le.1 this) (by decide : ¬ (1 : Fin 2) ≤ 0)

/-- The edge from `0` to `1` over the identity of the point is not Cartesian. -/
theorem not_isCartesianEdge_zero_one :
    ¬ IsCartesianEdge (proj interval) (edge (𝟙 (Δ[0] : SSet.{0})) (system 1) systemEdge.edge
      systemEdge.tgt_eq) := fun h => by
  let e := edge (𝟙 (Δ[0] : SSet.{0})) (system 1) systemEdge.edge systemEdge.tgt_eq
  let a := pullback (𝟙 (Δ[0] : SSet.{0})) (system 1)
  have ha₁ : (LocalSystemCat interval).δ 1 a = vertex (X := Δ[0]) (system 1) := by
    rw [δ_one_pullback, CategoryTheory.Functor.map_id, Category.id_comp]
  have hae : (LocalSystemCat interval).δ 0 a = (LocalSystemCat interval).δ 0 e :=
    (δ_zero_edge ..).trans (δ_zero_edge ..).symm
  let σ : (Λ[2, 2] : SSet.{1}) ⟶ LocalSystemCat interval :=
    horn₂₂.isPushout.desc (yonedaEquiv.symm a) (yonedaEquiv.symm e) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hae])
  let t : kanComplexNerve.{0} _⦋2⦌ :=
    kanComplexNerve.{0}.σ 0 (spaceEdge (𝟙 (Δ[0] : SSet.{0})))
  have ht : ∀ i, kanComplexNerve.{0}.δ i t = spaceEdge (𝟙 (Δ[0] : SSet.{0})) := by
    intro i
    refine ((congrArg _ (SSet.σ_naturality_apply (ofNerve _) (n := 1) 0
      (ComposableArrows.mk₁ (kanMap (𝟙 (Δ[0] : SSet.{0}))))).symm).trans
      (SSet.δ_naturality_apply (ofNerve _) (n := 1) i _).symm).trans ?_
    exact congrArg _ (ComposableArrows.ext₁ (by fin_cases i <;> rfl) (by fin_cases i <;> rfl)
      (by fin_cases i <;> rfl))
  have hσa : σ.app _ (horn.face 2 1 (by decide)) = a := by
    rw [← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, horn₂₂.isPushout.inl_desc,
      Equiv.apply_symm_apply]
  have hσe : σ.app _ (horn.face 2 0 (by decide)) = e := by
    rw [← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, horn₂₂.isPushout.inr_desc,
      Equiv.apply_symm_apply]
  have w : σ ≫ proj interval = Λ[2, 2].ι ≫ yonedaEquiv.symm t := by
    refine horn.hom_ext _ _ fun j hj => ?_
    refine Eq.trans ?_ (ι_comp_yonedaEquiv_symm_app_face 2 j hj t).symm
    rw [NatTrans.comp_app]
    change (proj interval).app _ (σ.app _ (horn.face 2 j hj)) = kanComplexNerve.{0}.δ j t
    rw [ht]
    fin_cases j
    · exact (congrArg _ hσe).trans (proj_edge ..)
    · exact (congrArg _ hσa).trans (proj_edge ..)
    · exact absurd rfl hj
  obtain ⟨⟨l, hl, hl'⟩⟩ := (h 0 σ (yonedaEquiv.symm t) (Eq.trans (congrArg _
    (Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl))) hσe) ⟨w⟩).exists_lift
  let x := yonedaEquiv l
  have hx : ∀ (j : Fin 3) (hj : j ≠ 2),
      (LocalSystemCat interval).δ j x = σ.app _ (horn.face 2 j hj) := fun j hj => by
    rw [← hl]
    refine Eq.trans ?_ (congrArg (fun φ => (Λ[2, 2].ι ≫ φ).app _ (horn.face 2 j hj))
      (yonedaEquiv.symm_apply_apply l))
    exact (ι_comp_yonedaEquiv_symm_app_face 2 j hj x).symm
  refine not_exists_edge_one_zero ⟨(LocalSystemCat interval).δ 2 x, ?_, ?_, ?_⟩
  · rw [← ha₁, ← hσa, ← hx 1 (by decide)]
    exact SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl x
  · have he₁ : (LocalSystemCat interval).δ 1 e = vertex (X := Δ[0]) (system 0) := by
      rw [δ_one_edge, systemEdge.src_eq, Equiv.symm_apply_apply]
    rw [← he₁, ← hσe, ← hx 0 (by decide)]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) x)
  · rw [← ht 2, SSet.δ_naturality_apply, ← yonedaEquiv_comp, hl', Equiv.apply_symm_apply]

/-- An edge over a degenerate edge of spaces can join two different local systems. -/
theorem exists_edge_over_degenerate : ∃ (C : QCat.{1}) (y : (LocalSystemCat C) _⦋1⦌),
    (proj C).app (op ⦋1⦌) y =
        kanComplexNerve.{0}.σ 0 ((proj C).app (op ⦋0⦌) ((LocalSystemCat C).δ 1 y)) ∧
      (LocalSystemCat C).δ 0 y ≠ (LocalSystemCat C).δ 1 y := by
  obtain ⟨y, h₁, h₀, hp⟩ := exists_edge_zero_one
  refine ⟨interval, y, ?_, fun h => ?_⟩
  · rw [hp, h₁, proj_vertex]
    exact (congrArg _ (ComposableArrows.ext₁ rfl rfl rfl :
      ComposableArrows.mk₁ (kanMap (𝟙 (Δ[0] : SSet.{0}))) =
        (nerve _).σ 0 (ComposableArrows.mk₀ (kan (Δ[0] : SSet.{0}))))).trans
      (SSet.σ_naturality_apply (ofNerve _) (n := 0) 0 _)
  · rw [h₀, h₁] at h
    have h' := (eval_system 1).symm.trans ((congrArg (fun L =>
      (localSystemEval point interval ⟨stdSimplex.obj₀Equiv.symm 0⟩).hom.app _
        (homEquiv' point interval.obj L)) (vertex_injective _ _ h)).trans (eval_system 0))
    exact absurd (congrArg (fun x : ComposableArrows (ULift.{1} (Fin 2)) 0 => (x.obj 0).down) h')
      (by decide : (1 : Fin 2) ≠ 0)

end Interval

end SSet.LocalSystemCat.Sanity
