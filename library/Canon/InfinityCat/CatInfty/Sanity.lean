import Canon.AlgebraicTopology.Quasicategory.TwoCategory
import Canon.InfinityCat.CatInfty
import Canon.Lemmas.InfinityCat.Straightening.Point
import Canon.InfinityCat.ClassifyingDiagram.Sanity
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.InfinityCat.NerveMapping

/-!
# Tests for the infinity-category of infinity-categories

The vertices of `CatInfty` correspond to the infinity-categories of the universe: the nerve of
`ℕ`, which is neither presentable nor a Kan complex, is one and the inner horn of dimension two
is not.  Every map of infinity-categories is the functor of an edge and the functor of an edge
of a map is that map; identities and composites go to identities and composites.

Two parallel maps are the faces of a `2`-simplex whose third face is an identity exactly when an
invertible edge of the infinity-category of maps joins them.  So two naturally isomorphic
functors between categories are joined and `CatInfty` is not the nerve of a category, while the
two functors from the point to the ordinal `{0 < 1}`, between which there is a natural
transformation, are not joined.

The homotopy coherent nerve of the simplicial category whose mapping objects consist of the
simplices with coherently invertible edges maps to `CatInfty` injectively, bijectively on
vertices and surjectively on edges.
-/

namespace InfinityCat.CatInftySanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

/-! ### Objects -/

/-- The vertex of `CatInfty` given by an infinity-category. -/
noncomputable def vertex (C : SSet.QCat.{u}) : CatInfty.{u} _⦋0⦌ :=
  (CoherentNerve.ofNerve CatObj.{u}).app _ (nerveEquiv.symm (C : CatObj.{u}))

/-- The infinity-category of the vertex of `C` is `C`. -/
theorem obj_vertex (C : SSet.QCat.{u}) : CatInfty.obj (vertex C) = C := rfl

/-- The vertices of `CatInfty` are exactly the infinity-categories. -/
theorem obj_bijective : Function.Bijective CatInfty.obj.{u} := by
  refine ⟨fun S T h => ?_, fun C => ⟨vertex C, rfl⟩⟩
  have key : ∀ R : CatInfty.{u} _⦋0⦌, R = vertex (CatInfty.obj R) := fun R => by
    refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
    · obtain ⟨⟨i⟩⟩ := i
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · obtain ⟨⟨i⟩⟩ := i
      obtain ⟨⟨j⟩⟩ := j
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine (Category.comp_id _).trans ?_
      ext d σ
      refine (CoherentNerve.map_app_eq_constSimplex R
        (𝟙 (SimplicialThickening.mk (⟨0⟩ : ULift.{u} (Fin 1)))) (fun p => ?_) d σ).trans
        (congrArg (fun f => CoherentNerve.constSimplex f d)
          ((CoherentNerve.underlying R).map_id _))
      ext t
      have h : t = ⟨0⟩ := Subsingleton.elim _ _
      subst h
      exact iff_of_true (SimplicialThickening.Path.left p) (by simp [SimplicialThickening.id_I])
  exact (key S).trans ((congrArg vertex h).trans (key T).symm)

/-- A simplicial set is the infinity-category of a vertex exactly when it is a
quasicategory. -/
theorem exists_obj_eq_iff (C : SSet.{u}) :
    (∃ v : CatInfty.{u} _⦋0⦌, (CatInfty.obj v).obj = C) ↔ C.Quasicategory := by
  refine ⟨?_, fun h => ⟨vertex ⟨C, h⟩, rfl⟩⟩
  rintro ⟨v, rfl⟩
  exact (CatInfty.obj v).property

/-- Example: the nerve of a category is the infinity-category of a vertex, in the case of large
infinity-categories among others. -/
theorem exists_obj_eq_nerve (A : Type (w + 1)) [Category.{w + 1} A] :
    ∃ v : CatInfty.{w + 1} _⦋0⦌, (CatInfty.obj v).obj = nerve A :=
  (exists_obj_eq_iff _).2 inferInstance

/-- Example: the nerve of `ℕ`, which is neither presentable nor a groupoid. -/
theorem exists_obj_eq_nerve_nat : ∃ v : CatInfty.{0} _⦋0⦌, (CatInfty.obj v).obj = nerve ℕ :=
  (exists_obj_eq_iff _).2 inferInstance

/-- Non-example: no vertex has the inner horn of dimension two for infinity-category. -/
theorem not_exists_obj_eq_horn :
    ¬ ∃ v : CatInfty.{u} _⦋0⦌, (CatInfty.obj v).obj = (Λ[2, 1] : SSet.{u}) :=
  fun h => EquivalenceSanity.not_quasicategory_horn_two_one ((exists_obj_eq_iff _).1 h)

/-- `CatInfty` is an infinity-category. -/
theorem quasicategory : Quasicategory CatInfty.{u} :=
  Straightening.quasicategory_catInfty

/-! ### Edges -/

/-- A map of infinity-categories as a map of the objects of the simplicial category. -/
noncomputable def toHom {C D : SSet.QCat.{u}} (f : C ⟶ D) : @Quiver.Hom CatObj.{u} _ C D :=
  f.hom

/-- The edge of `CatInfty` given by a map of infinity-categories. -/
noncomputable def edge {C D : SSet.QCat.{u}} (f : C ⟶ D) : Edge (vertex C) (vertex D) :=
  Edge.mk ((CoherentNerve.ofNerve CatObj.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (toHom f)))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve CatObj.{u}) (n := 0) 1
      (ComposableArrows.mk₁ (toHom f))).symm.trans
        (congrArg _ (ComposableArrows.ext₀ rfl)))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve CatObj.{u}) (n := 0) 0
      (ComposableArrows.mk₁ (toHom f))).symm.trans
        (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- The functor of the edge of a map is that map, so every map of infinity-categories is the
functor of an edge. -/
theorem functor_edge {C D : SSet.QCat.{u}} (f : C ⟶ D) :
    CatInfty.functor (edge f) = f := by
  have k := CoherentNerve.underlying_ofOrderFunctor_map_edgePath (C := CatObj.{u})
    (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ (toHom f))
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  exact ObjectProperty.hom_ext _ k

/-- The functor of a degenerate edge is the identity. -/
theorem functor_id (x : CatInfty.{u} _⦋0⦌) : CatInfty.functor (Edge.id x) = 𝟙 _ := by
  obtain ⟨C, rfl⟩ : ∃ C, vertex C = x := ⟨CatInfty.obj x, obj_bijective.1 rfl⟩
  have h : Edge.id (vertex C) = edge (𝟙 C) := Edge.ext
    ((SSet.σ_naturality_apply (CoherentNerve.ofNerve CatObj.{u}) (n := 0) 0
      (nerveEquiv.symm (C : CatObj.{u}))).symm.trans
        (congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))))
  exact (congrArg CatInfty.functor h).trans (functor_edge _)

/-- Every edge is the edge of its functor. -/
theorem edge_eq (C D : SSet.QCat.{u}) (e : Edge (vertex C) (vertex D)) :
    e = edge (CatInfty.functor e) := by
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : CatObj.{u}) (f : X ⟶ Y),
      e.edge = (CoherentNerve.ofNerve CatObj.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e.edge⟩
  obtain rfl : X = C := (congrArg (fun S : CatInfty.{u} _⦋1⦌ =>
    CatInfty.obj (CatInfty.{u}.δ 1 S)) hf).symm.trans (congrArg CatInfty.obj e.src_eq)
  obtain rfl : Y = D := (congrArg (fun S : CatInfty.{u} _⦋1⦌ =>
    CatInfty.obj (CatInfty.{u}.δ 0 S)) hf).symm.trans (congrArg CatInfty.obj e.tgt_eq)
  obtain rfl : e = edge (ObjectProperty.homMk f) := Edge.ext hf
  exact congrArg edge (functor_edge _).symm

/-- Two edges that follow one another are two faces of a `2`-simplex whose third face is the
edge of the composite. -/
theorem exists_compStruct {C D E : SSet.QCat.{u}} (f : C ⟶ D) (g : D ⟶ E) :
    Nonempty (Edge.CompStruct (edge f) (edge g) (edge (f ≫ g))) := by
  refine ⟨Edge.CompStruct.mk ((CoherentNerve.ofNerve CatObj.{u}).app _
    (ComposableArrows.mk₂ (toHom f) (toHom g))) ?_ ?_ ?_⟩
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve CatObj.{u}) (n := 1) 2
      (ComposableArrows.mk₂ (toHom f) (toHom g))).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq (toHom f) (toHom g)))
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve CatObj.{u}) (n := 1) 0
      (ComposableArrows.mk₂ (toHom f) (toHom g))).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq (toHom f) (toHom g)))
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve CatObj.{u}) (n := 1) 1
      (ComposableArrows.mk₂ (toHom f) (toHom g))).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq (toHom f) (toHom g)))

/-! ### Mapping spaces -/

/-- Two parallel maps are joined when they are the faces of a `2`-simplex of `CatInfty` whose
third face is the edge of an identity. -/
def AreJoined {C D : SSet.QCat.{u}} (f g : C ⟶ D) : Prop :=
  Nonempty (Edge.CompStruct (edge g) (edge (𝟙 D)) (edge f))

/-- Characterisation of the mapping spaces: two maps are joined exactly when an invertible edge
of the infinity-category of maps goes from the one to the other. -/
theorem areJoined_iff {C D : SSet.QCat.{u}} (f g : C ⟶ D) :
    AreJoined f g ↔ ∃ e : Edge (X := sHom C.obj D.obj) (homEquiv' _ _ f.hom) (homEquiv' _ _ g.hom),
      IsInvertibleEdge e := by
  refine Iff.trans ?_ ((CoherentNerve.exists_two_simplex_iff
    (toHom f) (toHom g)).trans ?_)
  · exact ⟨fun ⟨c⟩ => ⟨c.simplex, c.d₀, c.d₁, c.d₂⟩,
      fun ⟨s, h0, h1, h2⟩ => ⟨Edge.CompStruct.mk s h2 h0 h1⟩⟩
  · constructor
    · rintro ⟨⟨e, he⟩, h1, h0⟩
      exact ⟨Edge.mk e (congrArg Subtype.val h1) (congrArg Subtype.val h0),
        isInvertibleEdge_of_edge_eq (f := Edge.mk' e) rfl
          ((ClassifyingDiagramSanity.mem_core_obj_one_iff _ _).1 he)⟩
    · rintro ⟨e, he⟩
      exact ⟨⟨e.edge, (ClassifyingDiagramSanity.mem_core_obj_one_iff _ _).2
        (isInvertibleEdge_of_edge_eq (f := e) rfl he)⟩, Subtype.ext e.src_eq, Subtype.ext e.tgt_eq⟩

/-- The map of a vertex of the simplicial set of maps is the map that gives it. -/
theorem homEquiv'_eq_mapVertex {X W : SSet.{u}} (G : X ⟶ W) :
    homEquiv' X W G = mapVertex G :=
  (homEquiv' X W).eq_symm_apply.1 (ihomVertexEquiv_mapVertex G).symm

/-- Two points, each under the other. -/
inductive Two : Type u where
  | fst
  | snd

instance : Preorder Two.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- The exchange of the two points. -/
noncomputable def swap : Two.{u} ⥤ Two.{u} :=
  Monotone.functor (f := Two.rec Two.snd Two.fst) fun _ _ _ => trivial

/-- The nerve of two points, each under the other, as an infinity-category. -/
def twoObj : SSet.QCat.{u} :=
  ⟨nerve Two.{u}, inferInstanceAs (Quasicategory (nerve Two.{u}))⟩

/-- Example: two different naturally isomorphic maps are joined, so `CatInfty` is not the nerve
of the category of infinity-categories. -/
theorem exists_areJoined_ne : ∃ f g : twoObj.{u} ⟶ twoObj.{u}, f ≠ g ∧ AreJoined f g := by
  let α : 𝟭 Two.{u} ⟶ swap :=
    { app := fun _ => homOfLE trivial, naturality := fun _ _ _ => Subsingleton.elim _ _ }
  have : IsIso α := ⟨⟨{ app := fun _ => homOfLE trivial,
                         naturality := fun _ _ _ => Subsingleton.elim _ _ },
    by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩⟩
  refine ⟨ObjectProperty.homMk (nerveMap (𝟭 _)), ObjectProperty.homMk (nerveMap swap),
    fun h => ?_, (areJoined_iff _ _).2 ⟨Edge.mk (mapSimplex (nerveHomotopy α)) ?_ ?_, ?_⟩⟩
  · have h' := congrArg (fun F : twoObj.{u} ⟶ twoObj.{u} =>
      nerveEquiv (F.hom.app (op ⦋0⦌) (nerveEquiv.symm Two.fst))) h
    exact Two.noConfusion (show Two.fst.{u} = Two.snd from h')
  · exact (δ_one_mapSimplex _).trans
      ((congrArg mapVertex (ι₀_nerveHomotopy α)).trans (homEquiv'_eq_mapVertex _).symm)
  · exact (δ_zero_mapSimplex _).trans
      ((congrArg mapVertex (ι₁_nerveHomotopy α)).trans (homEquiv'_eq_mapVertex _).symm)
  · exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (mapSimplex (nerveHomotopy α))) rfl
      (isInvertibleEdge_mapSimplex_nerveHomotopy α)

/-- Composition in `CatInfty` is not unique, so it is not the nerve of a category. -/
theorem exists_two_simplex_ne_of_faces_eq :
    ∃ S T : CatInfty.{u} _⦋2⦌, CatInfty.{u}.δ 0 S = CatInfty.{u}.δ 0 T ∧
      CatInfty.{u}.δ 2 S = CatInfty.{u}.δ 2 T ∧ CatInfty.{u}.δ 1 S ≠ CatInfty.{u}.δ 1 T := by
  obtain ⟨f, g, hne, ⟨c⟩⟩ := exists_areJoined_ne.{u}
  obtain ⟨d⟩ := exists_compStruct g (𝟙 twoObj.{u})
  refine ⟨c.simplex, d.simplex, c.d₀.trans d.d₀.symm, c.d₂.trans d.d₂.symm, fun h => hne ?_⟩
  have h' : edge f = edge (g ≫ 𝟙 twoObj) := Edge.ext ((c.d₁.symm.trans h).trans d.d₁)
  exact (functor_edge f).symm.trans ((congrArg CatInfty.functor h').trans
    ((functor_edge _).trans (Category.comp_id g)))

/-- The nerve of the point. -/
def pointObj : SSet.QCat.{0} :=
  ⟨nerve (Fin 1), inferInstanceAs (Quasicategory (nerve (Fin 1)))⟩

/-- The nerve of the ordinal `{0 < 1}`. -/
def arrowObj : SSet.QCat.{0} :=
  ⟨nerve (Fin 2), inferInstanceAs (Quasicategory (nerve (Fin 2)))⟩

/-- The map from the point that chooses an element of `{0 < 1}`. -/
noncomputable def choose (i : Fin 2) : pointObj ⟶ arrowObj :=
  ObjectProperty.homMk (nerveMap (Monotone.functor (f := fun _ : Fin 1 => i) monotone_const))

/-- Non-example: a natural transformation that is not invertible joins nothing: an edge goes
from the map choosing `0` to the map choosing `1`, and they are not joined. -/
theorem not_areJoined_choose :
    Nonempty (Edge (X := sHom pointObj.obj arrowObj.obj)
      (homEquiv' _ _ (choose 0).hom) (homEquiv' _ _ (choose 1).hom)) ∧
      ¬ AreJoined (choose 0) (choose 1) := by
  constructor
  · let α : Monotone.functor (f := fun _ : Fin 1 => (0 : Fin 2)) monotone_const ⟶
        Monotone.functor (f := fun _ : Fin 1 => (1 : Fin 2)) monotone_const :=
      { app := fun _ => homOfLE (Fin.zero_le (1 : Fin 2))
        naturality := fun _ _ _ => Subsingleton.elim _ _ }
    exact ⟨Edge.mk (mapSimplex (nerveHomotopy α))
      ((δ_one_mapSimplex _).trans
        ((congrArg mapVertex (ι₀_nerveHomotopy α)).trans (homEquiv'_eq_mapVertex _).symm))
      ((δ_zero_mapSimplex _).trans
        ((congrArg mapVertex (ι₁_nerveHomotopy α)).trans (homEquiv'_eq_mapVertex _).symm))⟩
  · rw [areJoined_iff]
    rintro ⟨e, he⟩
    obtain ⟨H, hH⟩ := mapSimplex_surjective e.edge
    obtain ⟨F, F', α, rfl⟩ := exists_eq_nerveHomotopy (J := Fin 1) (D := Fin 2) H
    have hiso : IsIso α := (isInvertibleEdge_mapSimplex_nerveHomotopy_iff α).1
      (isInvertibleEdge_of_edge_eq hH.symm he)
    have hF : F = F' := CategoryTheory.Functor.ext
      (fun x => le_antisymm (leOfHom (α.app x)) (leOfHom (inv (α.app x))))
      (fun _ _ _ => Subsingleton.elim _ _)
    subst hF
    have hf := (δ_one_mapSimplex (nerveHomotopy α)).symm.trans
      ((congrArg _ hH).trans e.src_eq)
    have hg := (δ_zero_mapSimplex (nerveHomotopy α)).symm.trans
      ((congrArg _ hH).trans e.tgt_eq)
    rw [ι₀_nerveHomotopy] at hf
    rw [ι₁_nerveHomotopy] at hg
    have h' := congrArg (fun G : pointObj.obj ⟶ arrowObj.obj =>
      nerveEquiv (G.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 1))))
      ((homEquiv' _ _).injective (hf.symm.trans hg))
    exact absurd (show (0 : Fin 2) = 1 from h') (by decide)

/-! ### The nerve with coherent cores -/

/-- An edge that extends along the walking isomorphism is invertible, so coherent cores lie in
cores. -/
theorem coherentCore_le_core (X : SSet.{u}) : coherentCore X ≤ core X := fun _ s hs e => by
  obtain ⟨j, hj⟩ := hs e
  exact isInvertibleEdge_of_edge_eq (f := coherentIso.hom.map j) hj
    (EquivalenceSanity.isInvertibleEdge_of_invStruct (coherentIso.invStructHom.map j))

/-- The simplicial functor from the simplicial category with coherent cores. -/
noncomputable def ofKanCore : EnrichedFunctor SSet.{u} QCat.KanCore.{u} CatObj.{u} where
  obj X := X
  map X Y := Subcomplex.homOfLE (coherentCore_le_core (sHom (C := QCat.{u}) X Y))
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The comparison with the coherent nerve `SSet.quasicategoryOfQuasicategories`. -/
noncomputable def comparison : quasicategoryOfQuasicategories.{u} ⟶ CatInfty.{u} where
  app _ := ↾fun S => EnrichedFunctor.comp SSet S ofKanCore
  naturality _ _ _ := rfl

/-- The comparison keeps the infinity-category of a vertex, and every vertex and the edge of
every map is in its image. -/
theorem comparison_surjective :
    (∀ C : CatInfty.{u} _⦋0⦌, ∃ v, comparison.app _ v = C) ∧
      ∀ (C D : SSet.QCat.{u}) (f : C ⟶ D), ∃ s, comparison.app _ s = (edge f).edge := by
  constructor
  · intro v
    obtain ⟨C, rfl⟩ : ∃ C, vertex C = v := ⟨CatInfty.obj v, obj_bijective.1 rfl⟩
    exact ⟨(CoherentNerve.ofNerve QCat.KanCore.{u}).app _
      (nerveEquiv.symm (C : QCat.KanCore.{u})), obj_bijective.1 rfl⟩
  · intro C D f
    let f' : @Quiver.Hom QCat.KanCore.{u} _ C D := f
    refine ⟨(CoherentNerve.ofNerve QCat.KanCore.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f'), ?_⟩
    refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
    refine congrArg (fun g => (CoherentNerve.ofNerve CatObj.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g)) ?_
    have k := CoherentNerve.underlying_ofOrderFunctor_map_edgePath (C := QCat.KanCore.{u})
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f')
      (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
    refine (CoherentNerve.underlying_comp_map _ ofKanCore _).trans
      ((congrArg (CoherentNerve.underlying ofKanCore).map k).trans ?_)
    exact (CoherentNerve.underlying_map ofKanCore f').trans ((homEquiv' C.obj D.obj).symm_apply_apply f.hom)

/-- The comparison is injective on simplices. -/
theorem comparison_injective (n : ℕ) :
    Function.Injective (comparison.{u}.app (op ⦋n⦌)) := by
  intro S T h
  replace h : EnrichedFunctor.comp SSet S ofKanCore = EnrichedFunctor.comp SSet T ofKanCore := h
  have hobj := congrArg EnrichedFunctor.obj h
  have ho : S.obj = T.obj := hobj
  obtain ⟨So, Sm, _, _⟩ := S
  obtain ⟨To, Tm, _, _⟩ := T
  obtain rfl : So = To := ho
  have hm : (fun x y => Sm x y ≫ Subcomplex.homOfLE (coherentCore_le_core _)) =
      fun x y => Tm x y ≫ Subcomplex.homOfLE (coherentCore_le_core _) := by
    injection h with _ h₂
  congr
  funext x y
  exact (cancel_mono _).1 (congrFun (congrFun hm x) y)

end InfinityCat.CatInftySanity
