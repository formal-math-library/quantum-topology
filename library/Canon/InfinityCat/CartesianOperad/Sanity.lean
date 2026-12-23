import Canon.InfinityCat.CartesianOperad
import Canon.InfinityCat.PrL.Sanity
import Canon.Lemmas.InfinityCat.CatInftyTimes.CoCartesian

/-!
# Tests for the Cartesian operad of infinity-categories

Vertices are the finite families, edges are the morphisms of families, and both lie over their
sets and maps of indices.  Operations out of no members are the objects of the target, operations
of one member are the functors, and substitution is composition of functors with the factors of
the product in their places.  The operad is coCartesian over pointed finite sets, a family
going to the products of its members.  Two functors are joined by a 2-simplex with a degenerate face
exactly when an invertible transformation joins their operations: falsity and truth in the nerve
of `{0 < 1}` are not, though a transformation leads from one to the other.  Two objects of an
infinity-category, as operations out of no members, are joined by a 2-simplex exactly when they are
equivalent, so the spaces of operations are not discrete either.  The edges over the fold
map of two points are the functors out of products, and the operad is an infinity-category,
coCartesian over `N(Fin_*)`.
-/

namespace InfinityCat.CartesianOperadSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CatFamily

/-- The vertex of a family. -/
noncomputable def vertex (X : CatFamily.{u}) : CatInftyTimes.{u} _⦋0⦌ :=
  (CoherentNerve.ofNerve _).app _ (nerveEquiv.symm X)

/-- The edge of a morphism of families. -/
noncomputable def edge {X Y : CatFamily.{u}} (f : X ⟶ Y) : CatInftyTimes.{u} _⦋1⦌ :=
  (CoherentNerve.ofNerve _).app _ (ComposableArrows.mk₁ f)

/-- The vertices of the Cartesian operad are exactly the finite families. -/
theorem vertex_bijective : Function.Bijective (vertex.{u}) := by
  refine ⟨fun X Y h => ?_, fun S => ⟨S.obj ⟨⟨0⟩⟩, ?_⟩⟩
  · exact nerveEquiv.symm.injective (CoherentNerve.ofNerve_app_injective _ _ h)
  · refine (EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_).symm
    · obtain ⟨⟨i⟩⟩ := i
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · obtain ⟨⟨i⟩⟩ := i
      obtain ⟨⟨j⟩⟩ := j
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine (Category.comp_id _).trans ?_
      ext d σ
      refine (CoherentNerve.map_app_eq_constSimplex S
        (𝟙 (SimplicialThickening.mk (⟨0⟩ : ULift.{u} (Fin 1)))) (fun p => ?_) d σ).trans
        (congrArg (fun f => CoherentNerve.constSimplex f d)
          ((CoherentNerve.underlying S).map_id _))
      ext t
      have h : t = ⟨0⟩ := Subsingleton.elim _ _
      subst h
      exact iff_of_true (SimplicialThickening.Path.left p) (by simp [SimplicialThickening.id_I])

/-- Every edge is the edge of a morphism of families. -/
theorem exists_eq_edge (s : CatInftyTimes.{u} _⦋1⦌) :
    ∃ (X Y : CatFamily.{u}) (f : X ⟶ Y), s = edge f :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ s⟩

/-- The edge of a morphism runs from the source to the target. -/
theorem δ_edge {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    CatInftyTimes.{u}.δ 1 (edge f) = vertex X ∧ CatInftyTimes.{u}.δ 0 (edge f) = vertex Y :=
  ⟨(SSet.δ_naturality_apply (CoherentNerve.ofNerve CatFamily.{u}) (n := 0) 1
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)),
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve CatFamily.{u}) (n := 0) 0
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-- A family of `n` members lies over `{*, 1, …, n}`. -/
theorem proj_vertex (X : CatFamily.{u}) :
    CatInftyTimes.proj.app _ (vertex X) = NFin.pt.{u + 1} X.card := by
  refine (CoherentNerve.toNerveApp_ofOrderFunctor CatFamily.isConstantOnEdges_indexFunctor 0
    _).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- A morphism lies over its map of pointed sets. -/
theorem proj_edge {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    CatInftyTimes.proj.app _ (edge f) =
      ComposableArrows.mk₁ (show FinPtd.of.{u + 1} X.card ⟶ FinPtd.of Y.card from index f) := by
  refine (CoherentNerve.toNerveApp_ofOrderFunctor CatFamily.isConstantOnEdges_indexFunctor 1
    _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- The map of pointed sets of a composite is the composite, and operations are the data of a
morphism: morphisms with the same map and the same operations are equal. -/
theorem index_comp_and_ext {X Y Z : CatFamily.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (α : Fin X.card → Option (Fin Y.card)) (p q : ∀ j, X.inputs α j ⟶ Y.member j) :
    index (f ≫ g) = (fun i => (index f i).bind (index g)) ∧
      (homMk X Y α p = homMk X Y α q ↔ p = q) :=
  ⟨rfl, fun h => by
    funext j
    exact (homEquiv' _ _).injective
      (congrArg Subtype.val (congrFun (eq_of_heq (Sigma.mk.inj h).2) j)), fun h => by rw [h]⟩

/-- Every morphism of families is given by its map and its operations. -/
theorem homMk_operation {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    homMk X Y (index f) (operation f) = f := by
  obtain ⟨α, s⟩ := f
  exact Sigma.ext rfl (heq_of_eq (funext fun j =>
    Subtype.ext ((homEquiv' _ _).apply_symm_apply (s j).1)))

/-- The family with the one member `C`. -/
abbrev single (C : CatObj.{u}) : CatFamily.{u} :=
  ⟨1, fun _ => C⟩

/-- The family with the two members `C` and `D`. -/
abbrev pair (C D : CatObj.{u}) : CatFamily.{u} :=
  ⟨2, ![C, D]⟩

/-- The family with no member. -/
abbrev empty : CatFamily.{u} :=
  ⟨0, Fin.elim0⟩

/-- The functor as a morphism of the families with one member. -/
noncomputable def ofMap {C D : CatObj.{u}} (f : C.carrier ⟶ D.carrier) : single C ⟶ single D :=
  homMk (single C) (single D) (fun i => some i) fun j => piSSetProj
    (X := fun _ : {i : Fin 1 // some i = some j} => C.carrier) ⟨j, rfl⟩ ≫ f

/-- The operations over the identity of `{*, 1}` are exactly the functors. -/
theorem ofMap_bijective (C D : CatObj.{u}) :
    Function.Injective (ofMap (C := C) (D := D)) ∧
      ∀ g : single C ⟶ single D, index g = (fun i => some i) → ∃ f, ofMap f = g := by
  let e : C.carrier ⟶ piSSet (fun _ : {i : Fin 1 // some i = some (0 : Fin 1)} => C.carrier) :=
    piSSetLift fun _ => 𝟙 _
  refine ⟨fun f f' h => ?_, ?_⟩
  · have h' : piSSetProj (X := fun i : {i : Fin 1 // some i = some (0 : Fin 1)} => C.carrier)
        ⟨0, rfl⟩ ≫ f = piSSetProj (X := fun i : {i : Fin 1 // some i = some (0 : Fin 1)} =>
          C.carrier) ⟨0, rfl⟩ ≫ f' :=
      congrFun ((index_comp_and_ext (Y := single D) (ofMap f) (𝟙 _) _ _ _).2.1 h) 0
    have h'' := congrArg (e ≫ ·) h'
    simp only [← Category.assoc, e, piSSetLift_proj, Category.id_comp] at h''
    exact h''
  · rintro ⟨α, s⟩ rfl
    refine ⟨e ≫ (homEquiv' _ _).symm (s 0).1,
      Eq.trans ?_ (homMk_operation (X := single C) (Y := single D) ⟨fun i => some i, s⟩)⟩
    refine congrArg (homMk (single C) (single D) _) (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (piSSet_hom_ext fun i => ?_)).trans (Category.id_comp _)
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, piSSetLift_proj, Category.comp_id, Category.id_comp]

/-- The operations of no inputs are exactly the objects of the target. -/
theorem objects_bijective (D : CatObj.{u}) :
    Function.Bijective fun y : D.carrier _⦋0⦌ =>
      homMk empty (single D) Fin.elim0 fun _ => SSet.const y := by
  refine ⟨fun y y' h => ?_, fun g => ?_⟩
  · have h' := congrFun ((index_comp_and_ext (X := empty) (Y := single D)
      (homMk empty (single D) Fin.elim0 fun _ => SSet.const y) (𝟙 _) _ _ _).2.1 h) 0
    exact ConcreteCategory.congr_hom (congr_app h' (op ⦋0⦌)) (fun i => i.1.elim0) |> fun h => by
      simpa [SSet.const] using h
  · obtain ⟨α, s⟩ := g
    obtain rfl : α = Fin.elim0 := funext fun i => i.elim0
    refine ⟨((homEquiv' _ _).symm (s 0).1).app (op ⦋0⦌) (fun i => i.1.elim0),
      Eq.trans ?_ (homMk_operation (X := empty) (Y := single D) ⟨Fin.elim0, s⟩)⟩
    refine congrArg (homMk empty (single D) _) (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    ext d x
    let x₀ : (piSSet fun i : {i : Fin 0 // Fin.elim0 i = some (0 : Fin 1)} =>
        (empty.{u}.member i.1)) _⦋0⦌ := fun i => i.1.elim0
    have hx : x = (piSSet fun i : {i : Fin 0 // Fin.elim0 i = some (0 : Fin 1)} =>
        (empty.{u}.member i.1)).map (d.unop.const ⦋0⦌ 0).op x₀ := funext fun i => i.1.elim0
    rw [hx]
    exact (NatTrans.naturality_apply ((homEquiv' _ _).symm (s 0).1)
      (d.unop.const ⦋0⦌ 0).op x₀).symm

/-- The functor of two variables as a morphism over the map of two points to one. -/
noncomputable def ofBinary {C D E : CatObj.{u}} (g : C.carrier ⊗ D.carrier ⟶ E.carrier) :
    pair C D ⟶ single E :=
  homMk (pair C D) (single E) (fun _ => some (0 : Fin 1)) fun j =>
    lift (piSSetProj (X := fun i : {_i : Fin 2 // some (0 : Fin 1) = some j} =>
          (pair C D).member i.1) ⟨0, congrArg some (Subsingleton.elim _ _)⟩)
      (piSSetProj (X := fun i : {_i : Fin 2 // some (0 : Fin 1) = some j} =>
          (pair C D).member i.1) ⟨1, congrArg some (Subsingleton.elim _ _)⟩) ≫ g

/-- The operations of two inputs are exactly the functors out of the product of the two
infinity-categories: the operad is the Cartesian one. -/
theorem ofBinary_bijective (C D E : CatObj.{u}) :
    Function.Injective (ofBinary (C := C) (D := D) (E := E)) ∧
      ∀ h : pair C D ⟶ single E, index h = (fun _ => some 0) → ∃ g, ofBinary g = h := by
  let P : SSet.{u} := piSSet fun i : {_i : Fin 2 // some (0 : Fin 1) = some (0 : Fin 1)} =>
    (pair C D).member i.1
  let e : C.carrier ⊗ D.carrier ⟶ P := piSSetLift fun i => match i with
    | ⟨⟨0, _⟩, _⟩ => fst _ _
    | ⟨⟨1, _⟩, _⟩ => snd _ _
  have he : e ≫ lift (piSSetProj (X := fun i : {_i : Fin 2 // some (0 : Fin 1) = some (0 : Fin 1)} =>
        (pair C D).member i.1) ⟨0, rfl⟩) (piSSetProj ⟨1, rfl⟩) = 𝟙 _ := by
    ext d ⟨c, c'⟩ <;> rfl
  have he' : lift (piSSetProj (X := fun i : {_i : Fin 2 // some (0 : Fin 1) = some (0 : Fin 1)} =>
        (pair C D).member i.1) ⟨0, rfl⟩) (piSSetProj ⟨1, rfl⟩) ≫ e = 𝟙 P :=
    piSSet_hom_ext fun i => match i with
      | ⟨⟨0, _⟩, _⟩ => rfl
      | ⟨⟨1, _⟩, _⟩ => rfl
  refine ⟨fun g g' h => ?_, ?_⟩
  · have h' := congrArg (e ≫ ·)
      (congrFun ((index_comp_and_ext (Y := single E) (ofBinary g) (𝟙 _) _ _ _).2.1 h) 0)
    exact (((congrArg (· ≫ g) he).trans (Category.id_comp g)).symm.trans
      ((Category.assoc _ _ _).trans h')).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g') he).trans (Category.id_comp g')))
  · rintro ⟨α, s⟩ rfl
    refine ⟨e ≫ (homEquiv' _ _).symm (s 0).1, Eq.trans ?_
      (homMk_operation (X := pair C D) (Y := single E) ⟨fun _ => some 0, s⟩)⟩
    refine congrArg (homMk (pair C D) (single E) _) (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he').trans (Category.id_comp _))

/-- Substitution puts each functor in its place: the two functors `f` and `g` followed by the
projection to the first of two members is the projection to the first member followed by `f`. -/
theorem operation_pair_comp_fst {C D E E' : CatObj.{u}} (f : C.carrier ⟶ E.carrier)
    (g : D.carrier ⟶ E'.carrier) :
    operation ((homMk (pair C D) (pair E E') (fun i => some i)
        (Fin.cases (piSSetProj (X := fun i : {i : Fin 2 // some i = some (0 : Fin 2)} =>
            (pair C D).member i.1) ⟨0, rfl⟩ ≫ f)
          (Fin.cases (piSSetProj (X := fun i : {i : Fin 2 // some i = some (1 : Fin 2)} =>
              (pair C D).member i.1) ⟨1, rfl⟩ ≫ g) fun j => j.elim0))) ≫
        (homMk (pair E E') (single E) (fun _ => some 0) fun j => piSSetProj
          (X := fun i : {_i : Fin 2 // some (0 : Fin 1) = some j} => (pair E E').member i.1)
            ⟨0, congrArg some (Subsingleton.elim _ _)⟩)) 0 =
      piSSetProj (X := fun i : {i : Fin 2 // (some i).bind (fun _ : Fin 2 => some (0 : Fin 1)) =
        some 0} => (pair C D).member i.1) ⟨0, rfl⟩ ≫ f := by
  rw [operation_comp]
  refine (congrArg (_ ≫ ·) (operation_homMk (X := pair E E') (Y := single E) _ _ 0)).trans ?_
  refine (piSSetLift_proj _ _).trans ?_
  exact (congrArg (_ ≫ ·) (operation_homMk (X := pair C D) (Y := pair E E') _ _ 0)).trans rfl

/-- The identity of a family keeps each member in its place. -/
theorem operation_id_pair (C D : CatObj.{u}) :
    operation (𝟙 (pair C D)) 1 =
      piSSetProj (X := fun i : {i : Fin 2 // some i = some (1 : Fin 2)} =>
        (pair C D).member i.1) ⟨1, rfl⟩ :=
  operation_id _ _

/-- The operad is a coCartesian fibration over pointed finite sets. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration CatInftyTimes.proj.{u} :=
  CatInftyTimes.isCoCartesianFibration_proj

/-- The identities to the products of the members over a map of indices form a coCartesian edge:
the tensor product of infinity-categories is their product, and that of none is the point. -/
theorem exists_coCartesian_to_products (X : CatFamily.{u}) {n : ℕ}
    (α : Fin X.card → Option (Fin n)) :
    ∃ (Y : CatFamily.{u}) (h : Y.card = n) (f : X ⟶ Y),
      (∀ i, index f i = (α i).map (Fin.cast h.symm)) ∧
        (∀ j, Y.member j = X.inputs α (Fin.cast h j)) ∧
          IsCoCartesianEdge CatInftyTimes.proj (edge f) :=
  ⟨X.collected α, rfl, X.collect α, fun i => by
      change α i = (α i).map (Fin.cast rfl)
      cases α i <;> rfl,
    fun j => rfl,
    CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ CatFamily.indexFunctor
      CatFamily.isConstantOnEdges_indexFunctor CatInftyTimes.proj (fun _ _ => rfl) _
      (CatFamily.isStrictlyCoCartesian_collect X α)⟩

/-- Two parallel morphisms are faces of a 2-simplex with third face an identity exactly when an
edge of the space of morphisms joins them. -/
theorem joined_iff {X Y : CatFamily.{u}} (f g : X ⟶ Y) :
    (∃ S : CatInftyTimes.{u} _⦋2⦌, CatInftyTimes.{u}.δ 0 S = edge (𝟙 Y) ∧
      CatInftyTimes.{u}.δ 1 S = edge f ∧ CatInftyTimes.{u}.δ 2 S = edge g) ↔
    ∃ e : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 e = homEquiv' X Y f ∧
      (sHom X Y).δ 0 e = homEquiv' X Y g :=
  CoherentNerve.exists_two_simplex_iff f g

/-- Every component of an edge of a space of morphisms is an invertible transformation. -/
theorem isInvertibleEdge_component {X Y : CatFamily.{u}} (e : (mapObj X Y) _⦋1⦌)
    (j : Fin Y.card) :
    IsInvertibleEdge (Edge.mk' (e.2 j).1) :=
  isInvertibleEdge_of_edge_eq
    (ConcreteCategory.congr_hom
      ((sHom (X.inputs e.1 j) (Y.member j)).map_id (op ⦋1⦌)) _) ((e.2 j).2 (𝟙 _))

/-- The truth values, as an infinity-category. -/
abbrev boolObj : CatObj.{0} :=
  (⟨nerve (Fin 2), inferInstance⟩ : SSet.QCat.{0})

/-- The value of a simplex of functors at an object. -/
noncomputable def evalObject {A B : SSet.{u}} (a : A _⦋0⦌) : sHom A B ⟶ B where
  app d := ↾fun s => evalSimplex s d (𝟙 d) (A.map (d.unop.const ⦋0⦌ 0).op a)
  naturality d d' g := by
    ext s
    have h := ConcreteCategory.congr_hom (Functor.HomObj.naturality s g (𝟙 d))
      (A.map (d.unop.const ⦋0⦌ 0).op a)
    refine Eq.trans ?_ h
    change evalSimplex s d' (g ≫ 𝟙 d') (A.map (d'.unop.const ⦋0⦌ 0).op a) =
      evalSimplex s d' (𝟙 d ≫ g) (A.map g (A.map (d.unop.const ⦋0⦌ 0).op a))
    rw [Category.comp_id, Category.id_comp]
    exact congrArg (evalSimplex s d' g) (A.map_comp_apply (d.unop.const ⦋0⦌ 0).op g a)

/-- Non-example for the higher simplices: falsity and truth, as operations of no inputs, are
joined by no edge of the space of morphisms, although `0 ≤ 1`. -/
theorem not_joined_false_true :
    ¬ ∃ e : (sHom empty (single boolObj)) _⦋1⦌,
      (sHom empty (single boolObj)).δ 1 e = homEquiv' _ _ (homMk empty (single boolObj) Fin.elim0
        fun _ => SSet.const (nerveEquiv.symm (0 : Fin 2))) ∧
      (sHom empty (single boolObj)).δ 0 e = homEquiv' _ _ (homMk empty (single boolObj) Fin.elim0
        fun _ => SSet.const (nerveEquiv.symm (1 : Fin 2))) := by
  rintro ⟨e, h1, h0⟩
  let a : (empty.{0}.inputs e.1 0) _⦋0⦌ := fun i => i.1.elim0
  have hinv := (isInvertibleEdge_component e (0 : Fin 1)).map
    (evalObject (A := empty.{0}.inputs e.1 0) (B := boolObj.carrier) a)
  obtain ⟨g, -⟩ := hinv
  have hs : ∀ (i : Fin 2) (v : Fin 2),
      (sHom empty (single boolObj)).δ i e = homEquiv' _ _ (homMk empty (single boolObj) Fin.elim0
        fun _ => SSet.const (nerveEquiv.symm v)) →
      (evalObject (A := empty.{0}.inputs e.1 0) (B := boolObj.carrier) a).app _
        ((sHom _ _).δ i (e.2 0).1) = nerveEquiv.symm v := by
    intro i v h
    have key : ∀ (t : (mapObj empty (single boolObj)) _⦋0⦌) (b : (empty.{0}.inputs t.1 0) _⦋0⦌),
        t = homEquiv' _ _ (homMk empty (single boolObj) Fin.elim0
          fun _ => SSet.const (nerveEquiv.symm v)) →
        (evalObject (A := empty.{0}.inputs t.1 0) (B := boolObj.carrier) b).app _ (t.2 0).1 =
          nerveEquiv.symm v := by
      rintro t b rfl
      rfl
    exact key ((mapObj _ _).δ i e) a h
  have k := leOfHom (nerve.homEquiv (g.ofEq ((hs 0 1 h0).trans rfl) ((hs 1 0 h1).trans rfl)))
  exact absurd k (by decide)

/-- The edge determines the morphism. -/
theorem edge_injective (X Y : CatFamily.{u}) :
    Function.Injective (edge (X := X) (Y := Y)) := fun f g h => by
  have h' := Functor.congr_hom (CoherentNerve.ofNerve_app_injective _ _ h)
    (homOfLE (Fin.zero_le (1 : Fin 2)))
  exact h'.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The edges from `C`, `D` to `E` over the fold map of two points are exactly the functors out of
the product `C × D`. -/
theorem binary_edges (C D E : CatObj.{u}) :
    (Function.Injective fun g : C.carrier ⊗ D.carrier ⟶ E.carrier => edge (ofBinary g)) ∧
      ∀ s : CatInftyTimes.{u} _⦋1⦌, CatInftyTimes.{u}.δ 1 s = vertex (pair C D) →
        CatInftyTimes.{u}.δ 0 s = vertex (single E) →
        CatInftyTimes.proj.app _ s =
          ComposableArrows.mk₁ (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 from fun _ => some 0) →
        ∃ g : C.carrier ⊗ D.carrier ⟶ E.carrier, edge (ofBinary g) = s := by
  refine ⟨(edge_injective _ _).comp (ofBinary_bijective C D E).1, fun s h1 h0 hp => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := exists_eq_edge s
  obtain rfl : X = pair C D := vertex_bijective.1 ((δ_edge f).1.symm.trans h1)
  obtain rfl : Y = single E := vertex_bijective.1 ((δ_edge f).2.symm.trans h0)
  have hf : index f = fun _ => some 0 :=
    (Functor.congr_hom ((proj_edge f).symm.trans hp) (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨g, hg⟩ := (ofBinary_bijective C D E).2 f hf
  exact ⟨g, congrArg edge hg⟩

/-- The edges from no member to `E` are exactly the objects of `E`, and those from `C` to `D`
over the identity are exactly the functors. -/
theorem nullary_and_unary_edges (C D : CatObj.{u}) :
    (Function.Injective fun y : D.carrier _⦋0⦌ =>
        edge (homMk empty (single D) Fin.elim0 fun _ => SSet.const y)) ∧
      (∀ s : CatInftyTimes.{u} _⦋1⦌, CatInftyTimes.{u}.δ 1 s = vertex empty →
        CatInftyTimes.{u}.δ 0 s = vertex (single D) →
        ∃ y : D.carrier _⦋0⦌, edge (homMk empty (single D) Fin.elim0 fun _ => SSet.const y) = s) ∧
      (Function.Injective fun f : C.carrier ⟶ D.carrier => edge (ofMap f)) ∧
      ∀ s : CatInftyTimes.{u} _⦋1⦌, CatInftyTimes.{u}.δ 1 s = vertex (single C) →
        CatInftyTimes.{u}.δ 0 s = vertex (single D) →
        CatInftyTimes.proj.app _ s =
          ComposableArrows.mk₁ (show FinPtd.of.{u + 1} 1 ⟶ FinPtd.of 1 from fun i => some i) →
        ∃ f : C.carrier ⟶ D.carrier, edge (ofMap f) = s := by
  refine ⟨(edge_injective _ _).comp (objects_bijective D).1, fun s h1 h0 => ?_,
    (edge_injective _ _).comp (ofMap_bijective C D).1, fun s h1 h0 hp => ?_⟩
  · obtain ⟨X, Y, g, rfl⟩ := exists_eq_edge s
    obtain rfl : X = empty := vertex_bijective.1 ((δ_edge g).1.symm.trans h1)
    obtain rfl : Y = single D := vertex_bijective.1 ((δ_edge g).2.symm.trans h0)
    obtain ⟨y, hy⟩ := (objects_bijective D).2 g
    exact ⟨y, congrArg edge hy⟩
  · obtain ⟨X, Y, g, rfl⟩ := exists_eq_edge s
    obtain rfl : X = single C := vertex_bijective.1 ((δ_edge g).1.symm.trans h1)
    obtain rfl : Y = single D := vertex_bijective.1 ((δ_edge g).2.symm.trans h0)
    have hg : index g = fun i => some i :=
      (Functor.congr_hom ((proj_edge g).symm.trans hp) (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    obtain ⟨f, hf⟩ := (ofMap_bijective C D).2 g hg
    exact ⟨f, congrArg edge hf⟩

/-- Composition is composition of functors: the edges of `f`, `g` and `f ≫ g` bound a
2-simplex. -/
theorem exists_two_simplex_ofMap {C D E : CatObj.{u}} (f : C.carrier ⟶ D.carrier)
    (g : D.carrier ⟶ E.carrier) :
    ∃ S : CatInftyTimes.{u} _⦋2⦌, CatInftyTimes.{u}.δ 2 S = edge (ofMap f) ∧
      CatInftyTimes.{u}.δ 0 S = edge (ofMap g) ∧
        CatInftyTimes.{u}.δ 1 S = edge (ofMap (f ≫ g)) := by
  have hc : ofMap f ≫ ofMap g = ofMap (f ≫ g) := by
    refine (homMk_operation (ofMap f ≫ ofMap g)).symm.trans ?_
    refine congrArg (homMk (single C) (single E) _) (funext fun j => ?_)
    rw [operation_comp]
    refine (congrArg (_ ≫ ·) (operation_homMk (X := single D) (Y := single E) _ _ j)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (piSSetLift_proj _ _)).trans ?_)
    refine (congrArg (fun t => (restrictInputs _ _ _ _ _ ≫ t) ≫ g)
      (operation_homMk (X := single C) (Y := single D) _ _ j)).trans ?_
    exact Category.assoc _ _ _
  refine ⟨(CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋2⦌)
    (ComposableArrows.mk₂ (ofMap f) (ofMap g)), ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve CatFamily.{u}) (n := 1) 2 _).symm.trans
      (congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve CatFamily.{u}) (n := 1) 0 _).symm.trans
      (congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve CatFamily.{u}) (n := 1) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp [← hc]; rfl)))

/-- Non-example for the 2-simplices: the edges of falsity and of truth into the nerve of
`{0 < 1}` are joined by none, although a transformation leads from one to the other. -/
theorem not_two_simplex_false_true :
    ¬ ∃ S : CatInftyTimes.{0} _⦋2⦌,
      CatInftyTimes.{0}.δ 0 S = (CoherentNerve.ofNerve CatFamily.{0}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (show CatFamily.{0} from
          ⟨1, fun _ => (⟨nerve (Fin 2), inferInstance⟩ : SSet.QCat.{0})⟩))) ∧
      CatInftyTimes.{0}.δ 1 S = (CoherentNerve.ofNerve CatFamily.{0}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (CatFamily.homMk ⟨0, Fin.elim0⟩
          ⟨1, fun _ => (⟨nerve (Fin 2), inferInstance⟩ : SSet.QCat.{0})⟩ Fin.elim0
            fun _ => SSet.const (nerveEquiv.symm (0 : Fin 2)))) ∧
      CatInftyTimes.{0}.δ 2 S = (CoherentNerve.ofNerve CatFamily.{0}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (CatFamily.homMk ⟨0, Fin.elim0⟩
          ⟨1, fun _ => (⟨nerve (Fin 2), inferInstance⟩ : SSet.QCat.{0})⟩ Fin.elim0
            fun _ => SSet.const (nerveEquiv.symm (1 : Fin 2)))) :=
  fun h => not_joined_false_true ((CoherentNerve.exists_two_simplex_iff _ _).1 h)

/-- The simplices of functors that are constant in the source. -/
noncomputable def constantFunctor (A B : SSet.{u}) : B ⟶ sHom A B where
  app d := ↾fun w =>
    { app := fun c f => ↾fun _ => B.map f w
      naturality := fun {c c'} g f => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        exact B.map_comp_apply f g w }
  naturality d d' g := by
    ext w
    refine Functor.functorHom_ext fun c f => ?_
    ext a
    exact (B.map_comp_apply g f w).symm

/-- The spaces of operations are neither discrete nor too large: two objects `y` and `y'` of an
infinity-category `D`, as edges from the family with no member, are joined by a 2-simplex exactly
when an equivalence leads from the one to the other in `D`. -/
theorem exists_two_simplex_const_iff (D : CatObj.{u}) (y y' : D.carrier _⦋0⦌) :
    (∃ S : CatInftyTimes.{u} _⦋2⦌,
      CatInftyTimes.{u}.δ 0 S = (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (show CatFamily.{u} from ⟨1, fun _ => D⟩))) ∧
      CatInftyTimes.{u}.δ 1 S = (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (CatFamily.homMk ⟨0, Fin.elim0⟩ ⟨1, fun _ => D⟩ Fin.elim0
          fun _ => SSet.const y)) ∧
      CatInftyTimes.{u}.δ 2 S = (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (CatFamily.homMk ⟨0, Fin.elim0⟩ ⟨1, fun _ => D⟩ Fin.elim0
          fun _ => SSet.const y'))) ↔
      ∃ e : Edge y y', IsInvertibleEdge e := by
  refine (CoherentNerve.exists_two_simplex_iff _ _).trans ⟨?_, ?_⟩
  · rintro ⟨e, h1, h0⟩
    let a : (empty.{u}.inputs e.1 0) _⦋0⦌ := fun i => i.1.elim0
    have hinv := (isInvertibleEdge_component (X := empty) (Y := single D) e (0 : Fin 1)).map
      (evalObject (A := empty.{u}.inputs e.1 0) (B := D.carrier) a)
    have key : ∀ (v : D.carrier _⦋0⦌) (t : (mapObj empty (single D)) _⦋0⦌)
        (b : (empty.{u}.inputs t.1 0) _⦋0⦌),
        t = homEquiv' _ _ (homMk empty (single D) Fin.elim0 fun _ => SSet.const v) →
        (evalObject (A := empty.{u}.inputs t.1 0) (B := D.carrier) b).app _ (t.2 0).1 = v := by
      rintro v t b rfl
      exact (congrArg (fun g : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌ => D.carrier.map g v)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 ⦋0⦌)))).trans (D.carrier.map_id_apply _ v)
    let g := (Edge.mk' (e.2 0).1).map (evalObject a)
    exact ⟨Edge.mk g.edge (g.src_eq.trans (key y ((mapObj _ _).δ 1 e) a h1))
      (g.tgt_eq.trans (key y' ((mapObj _ _).δ 0 e) a h0)),
      isInvertibleEdge_of_edge_eq (f := g) rfl hinv⟩
  · rintro ⟨e, he⟩
    let t : (mapObj empty (single D)) _⦋1⦌ := ⟨Fin.elim0, fun _ =>
      (coreMap (constantFunctor _ D.carrier)).app _ ⟨e.edge,
        (ClassifyingDiagramSanity.mem_core_obj_one_iff _ _).2 (isInvertibleEdge_of_edge_eq
          (Edge.mk'_edge _).symm he)⟩⟩
    have key : ∀ (i : Fin 2) (v : D.carrier _⦋0⦌), D.carrier.δ i e.edge = v →
        (sHom empty (single D)).δ i t =
          homEquiv' _ _ (homMk empty (single D) Fin.elim0 fun _ => SSet.const v) := by
      rintro i v rfl
      refine mapObj_ext rfl fun j c f x => ?_
      refine (D.carrier.map_comp_apply (SimplexCategory.δ i).op f e.edge).trans ?_
      exact congrArg (fun g : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ c =>
        D.carrier.map g (D.carrier.δ i e.edge))
        (Quiver.Hom.unop_inj (Subsingleton.elim f.unop (SimplexCategory.const c.unop ⦋0⦌ 0)))
    exact ⟨t, key 1 y e.src_eq, key 0 y' e.tgt_eq⟩

/-- The operad is an infinity-category, coCartesian over `N(Fin_*)`. -/
theorem quasicategory_and_isCoCartesianFibration :
    CatInftyTimes.{u}.Quasicategory ∧ IsCoCartesianFibration CatInftyTimes.proj.{u} :=
  ⟨inferInstanceAs (SSet.Quasicategory (SimplicialNerve CatFamily.{u})),
    CatInftyTimes.isCoCartesianFibration_proj⟩

end InfinityCat.CartesianOperadSanity
