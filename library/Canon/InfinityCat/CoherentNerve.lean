import Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# Comparison maps between nerves and coherent nerves

For a simplicial category `C`, Mathlib's `SimplicialNerve C` is the homotopy coherent nerve: its
simplices are the simplicial functors from the simplicial thickenings of the finite linear
orders.  This file relates it to ordinary nerves:

* `CoherentNerve.underlying S`: the ordinary functor underlying a simplicial functor `S`;
* `CoherentNerve.ofNerve C`: the map from the nerve of the category underlying `C` to the
  coherent nerve of `C` (a chain of composable maps gives a simplicial functor that is constant
  on each mapping object of the thickening); it is injective on simplices
  (`CoherentNerve.ofNerve_app_injective`);
* `CoherentNerve.toNerveApp hG m S`: for an ordinary functor `G : C ⥤ D` that takes the same
  value on the two ends of every edge of a mapping object (`CoherentNerve.IsConstantOnEdges`),
  the chain of `m` composable maps of `D` defined by an `m`-simplex `S` of the coherent nerve,
  compatible with the simplicial operators (`CoherentNerve.toNerveApp_naturality`);
* every edge of the coherent nerve is the edge of a map of `C`
  (`CoherentNerve.eq_ofOrderFunctor_mk₁`);
* `CoherentNerve.homotopySimplex e`: the 2-simplex of the coherent nerve defined by an edge `e`
  of a mapping object; two maps `f g : X ⟶ Y` are the faces of a 2-simplex whose third face is
  the identity of `Y` if and only if they are the ends of an edge of the mapping object
  (`CoherentNerve.exists_two_simplex_iff`).  So the coherent nerve has simplices that do not
  come from the nerve of the underlying category as soon as a mapping object has an edge with
  distinct ends.
-/

universe v u u'

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {E : Type u'} [Category.{v} E] [SimplicialCategory E]

theorem homEquiv'_id (X : C) :
    homEquiv' X X (𝟙 X) = (eId SSet X).app (op ⦋0⦌) PUnit.unit := by
  change (eHomEquiv SSet (𝟙 X)).app _ PUnit.unit = _
  rw [eHomEquiv_id]

theorem homEquiv'_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv' X Z (f ≫ g) =
      (sHomComp X Y Z).app (op ⦋0⦌) (homEquiv' X Y f, homEquiv' Y Z g) := by
  change (eHomEquiv SSet (f ≫ g)).app _ PUnit.unit = _
  rw [eHomEquiv_comp]
  rfl

/-- The ordinary functor underlying a simplicial functor between simplicial categories: it
sends a map `f`, seen as a vertex of a mapping object, to the image of this vertex. -/
noncomputable def underlying (S : EnrichedFunctor SSet.{v} E C) : E ⥤ C where
  obj := S.obj
  map {x y} f := (eHomEquiv SSet).symm (eHomEquiv SSet f ≫ S.map x y)
  map_id x := by
    rw [eHomEquiv_id, S.map_id, ← eHomEquiv_id, Equiv.symm_apply_apply]
  map_comp {x y z} f g := by
    apply (eHomEquiv SSet).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, eHomEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.assoc, Category.assoc, S.map_comp,
      tensorHom_comp_tensorHom_assoc]

theorem underlying_map (S : EnrichedFunctor SSet.{v} E C) {x y : E} (f : x ⟶ y) :
    (underlying S).map f = (homEquiv' _ _).symm ((S.map x y).app _ (homEquiv' x y f)) := by
  change (eHomEquiv SSet).symm _ = (eHomEquiv SSet).symm ((SSet.unitHomEquiv _).symm _)
  congr 1
  exact ((SSet.unitHomEquiv _).symm_apply_eq.2 rfl).symm

theorem underlying_comp_map {E' : Type*} [Category.{v} E'] [SimplicialCategory E']
    (F : EnrichedFunctor SSet.{v} E' E) (S : EnrichedFunctor SSet.{v} E C) {x y : E'}
    (f : x ⟶ y) :
    (underlying (F.comp SSet S)).map f = (underlying S).map ((underlying F).map f) := by
  change (eHomEquiv SSet).symm (eHomEquiv SSet f ≫ F.map x y ≫ S.map _ _) =
    (eHomEquiv SSet).symm
      (eHomEquiv SSet ((eHomEquiv SSet).symm (eHomEquiv SSet f ≫ F.map x y)) ≫ S.map _ _)
  rw [Equiv.apply_symm_apply, Category.assoc]

variable {D : Type*} [Category D]

/-- A functor `G` from a simplicial category to a category is constant on edges when it takes
the same value on the two maps that are the ends of an edge of a mapping object. -/
def IsConstantOnEdges (G : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (e : (sHom X Y) _⦋1⦌),
    G.map ((homEquiv' X Y).symm ((sHom X Y).δ 1 e)) =
      G.map ((homEquiv' X Y).symm ((sHom X Y).δ 0 e))

variable {J : Type v} [LinearOrder J]

theorem map_underlying_eq_of_hom {G : C ⥤ D} (hG : IsConstantOnEdges G)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) {i j : SimplicialThickening J}
    {p q : i ⟶ j} (h : p ⟶ q) :
    (underlying S ⋙ G).map p = (underlying S ⋙ G).map q := by
  have key := hG ((S.map i j).app _ (ComposableArrows.mk₁ h))
  have h1 : (sHom (S.obj i) (S.obj j)).δ 1 ((S.map i j).app _ (ComposableArrows.mk₁ h)) =
      (S.map i j).app _ (homEquiv' i j p) :=
    (SSet.δ_naturality_apply (S.map i j) (n := 0) 1 (ComposableArrows.mk₁ h)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  have h0 : (sHom (S.obj i) (S.obj j)).δ 0 ((S.map i j).app _ (ComposableArrows.mk₁ h)) =
      (S.map i j).app _ (homEquiv' i j q) :=
    (SSet.δ_naturality_apply (S.map i j) (n := 0) 0 (ComposableArrows.mk₁ h)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  rw [h1, h0] at key
  rw [Functor.comp_map, Functor.comp_map, underlying_map, underlying_map]
  exact key

/-- The path from `i` to `j` in the simplicial thickening of `J` that has no intermediate
vertex, for `i ≤ j`. -/
def edgePath (i j : J) (h : i ≤ j) :
    (SimplicialThickening.mk i) ⟶ (SimplicialThickening.mk j) :=
  { I := {i, j}
    left := Or.inl rfl
    right := Or.inr rfl
    left_le := fun k hk => by
      rcases hk with rfl | rfl
      · exact le_rfl
      · exact h
    le_right := fun k hk => by
      rcases hk with rfl | rfl
      · exact h
      · exact le_rfl }

/-- The functor on the linear order `J` defined by a simplicial functor `S` from the simplicial
thickening of `J` to `C` and a functor `G : C ⥤ D` that is constant on edges: it sends `i` to
the image under `G` of the value of `S` at `i`, and the map `i ≤ j` to the image under `G` of
the value of `S` at the path from `i` to `j` without intermediate vertex. -/
noncomputable def orderFunctor {G : C ⥤ D} (hG : IsConstantOnEdges G)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) : J ⥤ D where
  obj i := (underlying S ⋙ G).obj ⟨i⟩
  map {i j} f := (underlying S ⋙ G).map (edgePath i j (leOfHom f))
  map_id i := by
    have h : edgePath i i (leOfHom (𝟙 i)) = 𝟙 _ := by
      ext t
      simp [edgePath, SimplicialThickening.id_I]
    rw [h, CategoryTheory.Functor.map_id]
  map_comp {i j k} f g := by
    rw [← Functor.map_comp]
    refine map_underlying_eq_of_hom hG S ⟨⟨⟨?_⟩⟩⟩
    intro t ht
    rcases ht with rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem underlying_functor_map {K : Type v} [LinearOrder K] (f : K →o J)
    {i j : SimplicialThickening K} (p : i ⟶ j) :
    (underlying (SimplicialThickening.functor f)).map p =
      (SimplicialThickening.functorMap f i j).obj p := by
  rw [underlying_map]
  exact (homEquiv' _ _).symm_apply_eq.2 (ComposableArrows.ext₀ rfl)

theorem underlying_functor_map_edgePath {K : Type v} [LinearOrder K] (f : K →o J)
    (i j : K) (h : i ≤ j) :
    (underlying (SimplicialThickening.functor f)).map (edgePath i j h) =
      edgePath (f i) (f j) (f.monotone h) := by
  rw [underlying_functor_map]
  ext t
  simp [edgePath, Set.image_pair]

theorem orderFunctor_comp {K : Type v} [LinearOrder K] (f : K →o J) {G : C ⥤ D}
    (hG : IsConstantOnEdges G) (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) :
    orderFunctor hG ((SimplicialThickening.functor f).comp SSet S) =
      f.monotone.functor ⋙ orderFunctor hG S := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun i j h => heq_of_eq ?_)
  change G.map ((underlying ((SimplicialThickening.functor f).comp SSet S)).map
    (edgePath i j (leOfHom h))) =
      G.map ((underlying S).map (edgePath (f i) (f j) (f.monotone (leOfHom h))))
  rw [underlying_comp_map, underlying_functor_map_edgePath]
  rfl

/-- The map from a mapping object of the simplicial thickening of `J` to a mapping object of
`C` that is constant at the image under `x` of the map `i ≤ j` of `J`; its source is empty
unless `i ≤ j`. -/
noncomputable def constMap (x : J ⥤ C) (i j : SimplicialThickening J) :
    (i ⟶[SSet] j) ⟶ sHom (x.obj i.as) (x.obj j.as) where
  app d := ↾fun (σ : ComposableArrows (i ⟶ j) d.unop.len) =>
    (sHom (x.obj i.as) (x.obj j.as)).map (d.unop.const ⦋0⦌ 0).op
      (homEquiv' _ _ (x.map (homOfLE (SimplicialThickening.Path.le (σ.obj 0)))))
  naturality d d' f := by
    ext σ
    exact ConcreteCategory.congr_hom
      ((SSet.const (X := 𝟙_ SSet) (homEquiv' _ _ (x.map (homOfLE
        (SimplicialThickening.Path.le (σ.obj 0)))))).naturality f) PUnit.unit

theorem constMap_app (x : J ⥤ C) (i j : SimplicialThickening J) (h : i.as ≤ j.as)
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) :
    (constMap x i j).app d σ = (sHom (x.obj i.as) (x.obj j.as)).map (d.unop.const ⦋0⦌ 0).op
      (homEquiv' _ _ (x.map (homOfLE h))) := rfl

/-- The simplicial functor from the simplicial thickening of `J` to `C` defined by an ordinary
functor `x : J ⥤ C`: on objects it is `x`, and on each mapping object it is constant at the
image under `x` of the map `i ≤ j`. -/
noncomputable def ofOrderFunctor (x : J ⥤ C) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C where
  obj i := x.obj i.as
  map i j := constMap x i j
  map_id i := by
    apply (SSet.unitHomEquiv _).injective
    change (constMap x i i).app (op ⦋0⦌) ((eId SSet i).app (op ⦋0⦌) PUnit.unit) =
      (eId SSet (x.obj i.as)).app (op ⦋0⦌) PUnit.unit
    rw [constMap_app x i i le_rfl, ← homEquiv'_id]
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    have h' : x.map (homOfLE (le_refl i.as)) = 𝟙 _ := x.map_id _
    rw [h', h, op_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp i j k := by
    ext d ⟨σ, τ⟩
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
    have hjk : j.as ≤ k.as := SimplicialThickening.Path.le (τ.obj 0)
    change (constMap x i k).app d ((eComp SSet i j k).app d (σ, τ)) = (sHomComp _ _ _).app d
      ((constMap x i j).app d σ, (constMap x j k).app d τ)
    rw [constMap_app x i k (hij.trans hjk), constMap_app x i j hij, constMap_app x j k hjk]
    have h : x.map (homOfLE (hij.trans hjk)) = x.map (homOfLE hij) ≫ x.map (homOfLE hjk) := by
      rw [← x.map_comp]; rfl
    rw [h, homEquiv'_comp]
    exact (NatTrans.naturality_apply (sHomComp (x.obj i.as) (x.obj j.as) (x.obj k.as))
      (d.unop.const ⦋0⦌ 0).op
      (show (sHom (x.obj i.as) (x.obj j.as) ⊗ sHom (x.obj j.as) (x.obj k.as) : SSet.{v}).obj
          (op ⦋0⦌) from
        (homEquiv' _ _ (x.map (homOfLE hij)), homEquiv' _ _ (x.map (homOfLE hjk))))).symm

theorem ofOrderFunctor_comp {K : Type v} [LinearOrder K] (f : K →o J) (x : J ⥤ C) :
    ofOrderFunctor (f.monotone.functor ⋙ x) =
      (SimplicialThickening.functor f).comp SSet (ofOrderFunctor x) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
  refine (Category.comp_id _).trans ?_
  rfl

/-- The ordinary functor underlying the simplicial functor defined by `x : J ⥤ C` sends the path
from `i` to `j` without intermediate vertex to the image under `x` of the map `i ≤ j`. -/
theorem underlying_ofOrderFunctor_map_edgePath (x : J ⥤ C) (i j : J) (h : i ≤ j) :
    (underlying (ofOrderFunctor x)).map (edgePath i j h) = x.map (homOfLE h) := by
  rw [underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  change (constMap x _ _).app (op ⦋0⦌) _ = _
  rw [constMap_app x _ _ h]
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [h0, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Different functors `J ⥤ C` define different simplicial functors from the simplicial
thickening of `J` to `C`. -/
theorem ofOrderFunctor_injective :
    Function.Injective (ofOrderFunctor : (J ⥤ C) → EnrichedFunctor SSet.{v} _ C) := by
  intro x y hxy
  have hobj : ∀ i, x.obj i = y.obj i := fun i =>
    congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C => S.obj ⟨i⟩) hxy
  refine CategoryTheory.Functor.ext hobj fun i j f => ?_
  have h3 := Functor.congr_hom (congrArg underlying hxy) (edgePath i j (leOfHom f))
  rw [underlying_ofOrderFunctor_map_edgePath, underlying_ofOrderFunctor_map_edgePath] at h3
  exact h3

theorem orderFunctor_ofOrderFunctor {G : C ⥤ D} (hG : IsConstantOnEdges G) (x : J ⥤ C) :
    orderFunctor hG (ofOrderFunctor x) = x ⋙ G := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun i j h => heq_of_eq ?_)
  change G.map ((underlying (ofOrderFunctor x)).map (edgePath i j (leOfHom h))) = G.map (x.map h)
  rw [underlying_ofOrderFunctor_map_edgePath]
  rfl

/-- The functor from `Fin (m + 1)` to its copy in the universe `v`. -/
def up (m : ℕ) : Fin (m + 1) ⥤ ULift.{v} (Fin (m + 1)) :=
  Monotone.functor (f := ULift.up) (fun _ _ h => h)

/-- The functor to `Fin (m + 1)` from its copy in the universe `v`. -/
def down (m : ℕ) : ULift.{v} (Fin (m + 1)) ⥤ Fin (m + 1) :=
  Monotone.functor (f := ULift.down) (fun _ _ h => h)

variable (C) in
/-- The comparison map from the nerve of the category underlying a simplicial category `C` to
the coherent nerve of `C`: a chain of composable maps of `C` is sent to the simplicial functor
that is constant on each mapping object of the thickening. -/
noncomputable def ofNerve : nerve C ⟶ SimplicialNerve C where
  app d := ↾fun (x : ComposableArrows C d.unop.len) => ofOrderFunctor (down.{v} _ ⋙ x)
  naturality d d' g := by
    ext x
    exact ofOrderFunctor_comp g.unop.toOrderHom.uliftMap (down.{v} _ ⋙ x)

variable (C) in
/-- The comparison map from the nerve of the category underlying a simplicial category to its
coherent nerve is injective on simplices of every dimension. -/
theorem ofNerve_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((ofNerve C).app d) := by
  intro x y hxy
  have h1 : down.{v} d.unop.len ⋙ x = down.{v} d.unop.len ⋙ y := ofOrderFunctor_injective hxy
  have h2 := congrArg (fun z => up.{v} d.unop.len ⋙ z) h1
  exact h2

/-- The chain of `m` composable maps of `D` defined by an `m`-simplex `S` of the coherent nerve
of `C` and a functor `G : C ⥤ D` that is constant on edges of the mapping objects: its objects
are the images under `G` of the objects of `S`, and its maps are the images under `G` of the
values of `S` at the paths without intermediate vertex. -/
noncomputable def toNerveApp {G : C ⥤ D} (hG : IsConstantOnEdges G) (m : ℕ)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C) :
    ComposableArrows D m :=
  up.{v} m ⋙ orderFunctor hG S

theorem toNerveApp_naturality {G : C ⥤ D} (hG : IsConstantOnEdges G) {m m' : SimplexCategory}
    (g : m' ⟶ m)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m.len + 1)))) C) :
    toNerveApp hG m'.len ((SimplicialThickening.functor g.toOrderHom.uliftMap).comp SSet S) =
      (toNerveApp hG m.len S).whiskerLeft (SimplexCategory.toCat.map g).toFunctor := by
  unfold toNerveApp
  rw [orderFunctor_comp]
  rfl

theorem toNerveApp_ofOrderFunctor {G : C ⥤ D} (hG : IsConstantOnEdges G) (m : ℕ)
    (x : ComposableArrows C m) :
    toNerveApp hG m (ofOrderFunctor (down.{v} m ⋙ x)) = x ⋙ G := by
  unfold toNerveApp
  rw [orderFunctor_ofOrderFunctor]
  rfl

/-! ### Edges of the coherent nerve -/

theorem edgePath_self (i : J) (h : i ≤ i) : edgePath i i h = 𝟙 (SimplicialThickening.mk i) := by
  ext t
  simp [edgePath, SimplicialThickening.id_I]

/-- In the simplicial thickening of a linear order with two elements every path is the path
without intermediate vertex. -/
theorem path_eq_edgePath {i j : SimplicialThickening (ULift.{v} (Fin 2))} (p : i ⟶ j) :
    p = edgePath i.as j.as (SimplicialThickening.Path.le p) := by
  ext t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have h1 := SimplicialThickening.Path.left_le p t ht
    have h2 := SimplicialThickening.Path.le_right p t ht
    obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    obtain ⟨t⟩ := t
    change i ≤ t at h1
    change t ≤ j at h2
    change (ULift.up t : ULift.{v} (Fin 2)) = ⟨i⟩ ∨ (ULift.up t : ULift.{v} (Fin 2)) = ⟨j⟩
    have : t = i ∨ t = j := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases ht with rfl | rfl
    · exact SimplicialThickening.Path.left p
    · exact SimplicialThickening.Path.right p

/-- The simplex of dimension `d` of the mapping object from `P` to `Q` that is constant at the
map `f`. -/
noncomputable def constSimplex {P Q : C} (f : P ⟶ Q) (d : SimplexCategoryᵒᵖ) : (sHom P Q).obj d :=
  (sHom P Q).map (d.unop.const ⦋0⦌ 0).op (homEquiv' P Q f)

theorem map_constSimplex {P Q : C} (f : P ⟶ Q) {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') :
    (sHom P Q).map g (constSimplex f d) = constSimplex f d' :=
  (Functor.map_comp_apply (sHom P Q) _ g _).symm

theorem constSimplex_zero {P Q : C} (f : P ⟶ Q) : constSimplex f (op ⦋0⦌) = homEquiv' P Q f := by
  unfold constSimplex
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [h, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem sHomComp_constSimplex {P Q R : C} (f : P ⟶ Q) (g : Q ⟶ R) (d : SimplexCategoryᵒᵖ) :
    (sHomComp P Q R).app d (constSimplex f d, constSimplex g d) = constSimplex (f ≫ g) d := by
  unfold constSimplex
  rw [homEquiv'_comp]
  exact NatTrans.naturality_apply (sHomComp P Q R) (d.unop.const ⦋0⦌ 0).op
    (show (sHom P Q ⊗ sHom Q R : SSet.{v}).obj (op ⦋0⦌) from
      (homEquiv' _ _ f, homEquiv' _ _ g))

theorem sHomComp_assoc {P Q R T : C} (d : SimplexCategoryᵒᵖ) (s : (sHom P Q).obj d)
    (t : (sHom Q R).obj d) (w : (sHom R T).obj d) :
    (sHomComp P R T).app d ((sHomComp P Q R).app d (s, t), w) =
      (sHomComp P Q T).app d (s, (sHomComp Q R T).app d (t, w)) := by
  have h := ConcreteCategory.congr_hom (congr_app (EnrichedCategory.assoc (V := SSet) P Q R T) d)
    ((s, t, w) : (sHom P Q ⊗ (sHom Q R ⊗ sHom R T) : SSet.{v}).obj d)
  exact h

theorem map_sHomComp {P Q R : C} {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (s : (sHom P Q).obj d)
    (t : (sHom Q R).obj d) :
    (sHom P R).map g ((sHomComp P Q R).app d (s, t)) =
      (sHomComp P Q R).app d' ((sHom P Q).map g s, (sHom Q R).map g t) :=
  (NatTrans.naturality_apply (sHomComp P Q R) g
    (show (sHom P Q ⊗ sHom Q R : SSet.{v}).obj d from (s, t))).symm

/-- If a mapping object of a simplicial thickening has only one path `p₀`, then every simplex
of it is the constant simplex at `p₀`. -/
theorem simplex_eq_map_const {i j : SimplicialThickening J} (p₀ : i ⟶ j)
    (hp : ∀ p : i ⟶ j, p = p₀) (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) :
    σ = (i ⟶[SSet] j).map (d.unop.const ⦋0⦌ 0).op (homEquiv' i j p₀) := by
  refine CategoryTheory.Functor.ext (fun l => (hp _).trans (hp _).symm) fun l l' f => ?_
  apply InducedCategory.Hom.ext
  exact Subsingleton.elim _ _

theorem map_app_eq_constSimplex (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    {i j : SimplicialThickening J} (p₀ : i ⟶ j) (hp : ∀ p : i ⟶ j, p = p₀)
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) :
    (S.map i j).app d σ =
      constSimplex (P := S.obj i) (Q := S.obj j) ((underlying S).map p₀) d := by
  have h : homEquiv' (S.obj i) (S.obj j) ((underlying S).map p₀) =
      (S.map i j).app _ (homEquiv' i j p₀) := by
    rw [underlying_map]
    exact Equiv.apply_symm_apply _ _
  unfold constSimplex
  rw [simplex_eq_map_const p₀ hp d σ, h]
  exact NatTrans.naturality_apply (S.map i j) (d.unop.const ⦋0⦌ 0).op (homEquiv' i j p₀)

/-- Every edge of the coherent nerve of `C` is the edge of a map of `C`: a simplicial functor
from the simplicial thickening of the linear order with two elements is the one defined by
the chain of length one whose map is its value at the path from `0` to `1`. -/
theorem eq_ofOrderFunctor_mk₁
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C) :
    S = ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁
      ((underlying S).map
        (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))) := by
  refine EnrichedFunctor.ext _ (fun i => ?_) (fun i j => ?_)
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i <;> fin_cases j
    · refine (Category.comp_id _).trans ?_
      ext d σ
      have h1 : (underlying S).map (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨0⟩ le_rfl) = 𝟙 _ := by
        rw [edgePath_self]
        exact (underlying S).map_id _
      exact (map_app_eq_constSimplex S _ (fun p => path_eq_edgePath p) d σ).trans
        (congrArg (fun f => constSimplex f d) h1)
    · refine (Category.comp_id _).trans ?_
      ext d σ
      exact map_app_eq_constSimplex S _ (fun p => path_eq_edgePath p) d σ
    · refine (Category.comp_id _).trans ?_
      ext d σ
      exact absurd (SimplicialThickening.Path.le ((σ : ComposableArrows _ _).obj 0))
        (by decide : ¬ (1 : Fin 2) ≤ 0)
    · refine (Category.comp_id _).trans ?_
      ext d σ
      have h1 : (underlying S).map (edgePath (⟨1⟩ : ULift.{v} (Fin 2)) ⟨1⟩ le_rfl) = 𝟙 _ := by
        rw [edgePath_self]
        exact (underlying S).map_id _
      exact (map_app_eq_constSimplex S _ (fun p => path_eq_edgePath p) d σ).trans
        (congrArg (fun f => constSimplex f d) h1)

/-- If an edge of the coherent nerve is the edge of a map `h : X ⟶ Y`, then its value at the
path from `0` to `1` is `h`, up to the identifications of its ends with `X` and `Y`. -/
theorem underlying_map_edgePath_of_eq
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C) {X Y : C}
    (h : X ⟶ Y) (hS : S = ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ h)) :
    ∃ (hX : S.obj ⟨⟨0⟩⟩ = X) (hY : Y = S.obj ⟨⟨1⟩⟩),
      (underlying S).map (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        eqToHom hX ≫ h ≫ eqToHom hY := by
  subst hS
  refine ⟨rfl, rfl, ?_⟩
  rw [underlying_ofOrderFunctor_map_edgePath]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### Simplices of the coherent nerve defined by an edge of a mapping object -/

theorem path_subset {i j : SimplicialThickening J} {p q : i ⟶ j} (h : p ⟶ q) : p.I ⊆ q.I :=
  h.1.1.1

open Classical in
/-- The map `⦋m⦌ ⟶ ⦋1⦌` defined by a chain `σ` of `m + 1` paths of a simplicial thickening and
an element `b`: it takes the value `1` at the paths of the chain that contain `b` and the
value `0` at the others. -/
noncomputable def pathIndicator (b : J) {i j : SimplicialThickening J} {m : ℕ}
    (σ : ComposableArrows (i ⟶ j) m) : ⦋m⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun l => if b ∈ (σ.obj l).I then 1 else 0, fun l l' h => by
    by_cases hb : b ∈ (σ.obj l).I
    · have hb' : b ∈ (σ.obj l').I := path_subset (σ.map (homOfLE h)) hb
      simp [hb, hb']
    · simp [hb]⟩

theorem pathIndicator_map (b : J) {i j : SimplicialThickening J} {d d' : SimplexCategoryᵒᵖ}
    (g : d ⟶ d') (σ : (i ⟶[SSet] j).obj d) :
    pathIndicator b (m := d'.unop.len) ((i ⟶[SSet] j).map g σ) =
      g.unop ≫ pathIndicator b (m := d.unop.len) σ :=
  rfl

open Classical in
theorem pathIndicator_congr (b : J) {i j i' j' : SimplicialThickening J} {m : ℕ}
    (σ : ComposableArrows (i ⟶ j) m) (σ' : ComposableArrows (i' ⟶ j') m)
    (h : ∀ l, b ∈ (σ.obj l).I ↔ b ∈ (σ'.obj l).I) : pathIndicator b σ = pathIndicator b σ' := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  exact if_congr (h l) rfl rfl

open Classical in
theorem pathIndicator_mk₀_of_mem {b : J} {i j : SimplicialThickening J} (p : i ⟶ j)
    (hb : b ∈ p.I) : pathIndicator b (ComposableArrows.mk₀ p) = SimplexCategory.δ (n := 0) 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  change (if b ∈ p.I then (1 : Fin 2) else 0) = _
  rw [if_pos hb]
  match l with
  | ⟨0, _⟩ => rfl

open Classical in
theorem pathIndicator_mk₀_of_not_mem {b : J} {i j : SimplicialThickening J} (p : i ⟶ j)
    (hb : b ∉ p.I) : pathIndicator b (ComposableArrows.mk₀ p) = SimplexCategory.δ (n := 0) 1 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  change (if b ∈ p.I then (1 : Fin 2) else 0) = _
  rw [if_neg hb]
  match l with
  | ⟨0, _⟩ => rfl

/-- The map from a mapping object of the simplicial thickening of `J` to a mapping object of
`C` defined by an edge `e` of the latter and an element `b` of `J`: a chain of paths is sent to
the simplex of `e` given by the map to `⦋1⦌` that records which paths contain `b`. -/
noncomputable def indicatorMap (b : J) {P Q : C} (e : (sHom P Q) _⦋1⦌)
    (i j : SimplicialThickening J) : (i ⟶[SSet] j) ⟶ sHom P Q where
  app d := ↾fun (σ : ComposableArrows (i ⟶ j) d.unop.len) =>
    (sHom P Q).map (pathIndicator b σ).op e
  naturality d d' g := by
    ext σ
    change (sHom P Q).map (pathIndicator b ((i ⟶[SSet] j).map g σ)).op e =
      (sHom P Q).map g ((sHom P Q).map (pathIndicator b σ).op e)
    rw [pathIndicator_map, op_comp, Quiver.Hom.op_unop]
    exact Functor.map_comp_apply (sHom P Q) _ g e

theorem eComp_app_obj_I {i j k : SimplicialThickening J} (d : SimplexCategoryᵒᵖ)
    (σ : (i ⟶[SSet] j).obj d) (τ : (j ⟶[SSet] k).obj d) (l : Fin (d.unop.len + 1)) :
    (((eComp SSet i j k).app d (σ, τ) : ComposableArrows (i ⟶ k) d.unop.len).obj l).I =
      ((σ : ComposableArrows (i ⟶ j) d.unop.len).obj l).I ∪
        ((τ : ComposableArrows (j ⟶ k) d.unop.len).obj l).I :=
  rfl

theorem indicatorMap_eComp_of_le {b : J} {P Q : C} (e : (sHom P Q) _⦋1⦌) {c : J} (hcb : c < b)
    {i j k : SimplicialThickening J} (hj : j.as ≤ c) (d : SimplexCategoryᵒᵖ)
    (σ : (i ⟶[SSet] j).obj d) (τ : (j ⟶[SSet] k).obj d) :
    (indicatorMap b e i k).app d ((eComp SSet i j k).app d (σ, τ)) =
      (indicatorMap b e j k).app d τ := by
  have hχ : pathIndicator b (m := d.unop.len) ((eComp SSet i j k).app d (σ, τ)) =
      pathIndicator b (m := d.unop.len) τ := by
    refine pathIndicator_congr b _ _ fun l => ?_
    rw [eComp_app_obj_I]
    refine ⟨fun hb => hb.resolve_left fun hb' => ?_, Or.inr⟩
    exact absurd ((SimplicialThickening.Path.le_right _ b hb').trans hj) (not_le.2 hcb)
  exact congrArg (fun f : ⦋d.unop.len⦌ ⟶ ⦋1⦌ => (sHom P Q).map f.op e) hχ

theorem indicatorMap_eComp_of_ge {b : J} {P Q : C} (e : (sHom P Q) _⦋1⦌)
    {i j k : SimplicialThickening J} (hj : b ≤ j.as) (d : SimplexCategoryᵒᵖ)
    (σ : (i ⟶[SSet] j).obj d) (τ : (j ⟶[SSet] k).obj d) :
    (indicatorMap b e i k).app d ((eComp SSet i j k).app d (σ, τ)) =
      (indicatorMap b e i j).app d σ := by
  have hχ : pathIndicator b (m := d.unop.len) ((eComp SSet i j k).app d (σ, τ)) =
      pathIndicator b (m := d.unop.len) σ := by
    refine pathIndicator_congr b _ _ fun l => ?_
    rw [eComp_app_obj_I]
    refine ⟨fun hb => hb.elim id fun hb' => ?_, Or.inl⟩
    have hjb : j.as = b := le_antisymm (SimplicialThickening.Path.left_le _ b hb') hj
    rw [← hjb]
    exact SimplicialThickening.Path.right _
  exact congrArg (fun f : ⦋d.unop.len⦌ ⟶ ⦋1⦌ => (sHom P Q).map f.op e) hχ

section Homotopy

variable (x : J ⥤ C) {a b : J} (e : (sHom (x.obj a) (x.obj b)) _⦋1⦌)

/-- The simplex of the mapping object from `x.obj i` to `x.obj j` obtained from a simplex
`σ` of the mapping object from `i` to `j` of the simplicial thickening of `J`, for
`i ≤ a` and `b ≤ j`: the composite of the constant simplex at the map `i ≤ a`, the simplex of
the edge `e` defined by `σ`, and the constant simplex at the map `b ≤ j`. -/
noncomputable def homotopyApp {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as)
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) : (sHom (x.obj i.as) (x.obj j.as)).obj d :=
  (sHomComp _ _ _).app d (constSimplex (x.map (homOfLE h.1)) d,
    (sHomComp _ _ _).app d ((indicatorMap b e i j).app d σ, constSimplex (x.map (homOfLE h.2)) d))

theorem map_homotopyApp {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as)
    {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (σ : (i ⟶[SSet] j).obj d) :
    (sHom (x.obj i.as) (x.obj j.as)).map g (homotopyApp x e h d σ) =
      homotopyApp x e h d' ((i ⟶[SSet] j).map g σ) := by
  unfold homotopyApp
  rw [map_sHomComp, map_sHomComp, map_constSimplex, map_constSimplex,
    show (sHom _ _).map g ((indicatorMap b e i j).app d σ) =
      (indicatorMap b e i j).app d' ((i ⟶[SSet] j).map g σ) from
      (NatTrans.naturality_apply (indicatorMap b e i j) g σ).symm]

theorem homotopyApp_zero {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as)
    (σ : (i ⟶[SSet] j).obj (op ⦋0⦌)) :
    homotopyApp x e h (op ⦋0⦌) σ = homEquiv' _ _ (x.map (homOfLE h.1) ≫
      (homEquiv' _ _).symm ((indicatorMap b e i j).app (op ⦋0⦌) σ) ≫ x.map (homOfLE h.2)) := by
  rw [homEquiv'_comp, homEquiv'_comp, Equiv.apply_symm_apply]
  unfold homotopyApp
  rw [constSimplex_zero, constSimplex_zero]

open Classical in
/-- The map from the mapping object from `i` to `j` of the simplicial thickening of `J` to the
mapping object from `x.obj i` to `x.obj j` defined by a functor `x : J ⥤ C` and an edge `e` of
the mapping object from `x.obj a` to `x.obj b`: for `i ≤ a` and `b ≤ j` it composes the edge
`e`, read on a chain of paths through the paths that contain `b`, with the maps `i ≤ a` and
`b ≤ j`; otherwise it is constant at the map `i ≤ j`. -/
noncomputable def homotopyMap (i j : SimplicialThickening J) :
    (i ⟶[SSet] j) ⟶ sHom (x.obj i.as) (x.obj j.as) :=
  if h : i.as ≤ a ∧ b ≤ j.as then
    { app := fun d => ↾fun σ => homotopyApp x e h d σ
      naturality := fun d d' g => by
        ext σ
        exact (map_homotopyApp x e h g σ).symm }
  else constMap x i j

theorem homotopyMap_app_of {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as)
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) :
    (homotopyMap x e i j).app d σ = homotopyApp x e h d σ := by
  unfold homotopyMap
  rw [dif_pos h]
  rfl

theorem homotopyMap_of_not {i j : SimplicialThickening J} (h : ¬ (i.as ≤ a ∧ b ≤ j.as)) :
    homotopyMap x e i j = constMap x i j := by
  unfold homotopyMap
  rw [dif_neg h]

theorem homotopyMap_app_of_not {i j : SimplicialThickening J} (h : ¬ (i.as ≤ a ∧ b ≤ j.as))
    (hij : i.as ≤ j.as) (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) :
    (homotopyMap x e i j).app d σ = constSimplex (x.map (homOfLE hij)) d := by
  rw [homotopyMap_of_not x e h]
  rfl

/-- The simplicial functor from the simplicial thickening of `J` to `C` defined by a functor
`x : J ⥤ C` and an edge `e` of the mapping object from `x.obj a` to `x.obj b`, where `a < b`
and no element of `J` lies strictly between `a` and `b`.  On objects it is `x`; on the
mapping object from `i` to `j` it is constant at the map `i ≤ j` unless `i ≤ a` and `b ≤ j`,
where the edge `e` is inserted between the maps `i ≤ a` and `b ≤ j`: a path that contains `b`
goes to the composite through the end of `e`, a path that does not to the composite through
the origin of `e`. -/
noncomputable def homotopyFunctor (hab : a < b) (gap : ∀ j : J, j ≤ a ∨ b ≤ j) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C where
  obj i := x.obj i.as
  map i j := homotopyMap x e i j
  map_id i := by
    rw [homotopyMap_of_not x e (fun h => absurd (h.2.trans h.1) (not_le.2 hab))]
    exact (ofOrderFunctor x).map_id i
  map_comp i j k := by
    ext d ⟨σ, τ⟩
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
    have hjk : j.as ≤ k.as := SimplicialThickening.Path.le (τ.obj 0)
    change (homotopyMap x e i k).app d ((eComp SSet i j k).app d (σ, τ)) = (sHomComp _ _ _).app d
      ((homotopyMap x e i j).app d σ, (homotopyMap x e j k).app d τ)
    by_cases h : i.as ≤ a ∧ b ≤ k.as
    · rw [homotopyMap_app_of x e h]
      rcases gap j.as with hj | hj
      · rw [homotopyMap_app_of_not x e (fun h' => absurd (h'.2.trans hj) (not_le.2 hab)) hij,
          homotopyMap_app_of x e ⟨hj, h.2⟩]
        unfold homotopyApp
        rw [indicatorMap_eComp_of_le e hab hj]
        conv_rhs => rw [← sHomComp_assoc, sHomComp_constSimplex, ← x.map_comp]
        rfl
      · rw [homotopyMap_app_of x e ⟨h.1, hj⟩,
          homotopyMap_app_of_not x e (fun h' => absurd (hj.trans h'.1) (not_le.2 hab)) hjk]
        unfold homotopyApp
        rw [indicatorMap_eComp_of_ge e hj]
        conv_rhs => rw [sHomComp_assoc, sHomComp_assoc, sHomComp_constSimplex, ← x.map_comp]
        rfl
    · rw [homotopyMap_app_of_not x e h (hij.trans hjk),
        homotopyMap_app_of_not x e (fun h' => h ⟨h'.1, h'.2.trans hjk⟩) hij,
        homotopyMap_app_of_not x e (fun h' => h ⟨hij.trans h'.1, h'.2⟩) hjk,
        sHomComp_constSimplex, ← x.map_comp]
      rfl

/-- The value of the underlying functor of `homotopyFunctor` at a path from `i` to `j`, unless
`i ≤ a` and `b ≤ j`: the map `i ≤ j`. -/
theorem underlying_homotopyFunctor_map_of_not (hab : a < b) (gap : ∀ j : J, j ≤ a ∨ b ≤ j)
    {i j : SimplicialThickening J} (h : ¬ (i.as ≤ a ∧ b ≤ j.as)) (p : i ⟶ j) :
    (underlying (homotopyFunctor x e hab gap)).map p =
      x.map (homOfLE (SimplicialThickening.Path.le p)) := by
  rw [underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  change (homotopyMap x e i j).app (op ⦋0⦌) _ = _
  rw [homotopyMap_app_of_not x e h (SimplicialThickening.Path.le p), constSimplex_zero]
  rfl

/-- The value of the underlying functor of `homotopyFunctor` at a path from `i ≤ a` to `j ≥ b`
that contains `b`: the composite through the end of the edge. -/
theorem underlying_homotopyFunctor_map_of_mem (hab : a < b) (gap : ∀ j : J, j ≤ a ∨ b ≤ j)
    {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as) (p : i ⟶ j) (hb : b ∈ p.I) :
    (underlying (homotopyFunctor x e hab gap)).map p =
      x.map (homOfLE h.1) ≫ (homEquiv' _ _).symm ((sHom _ _).δ 0 e) ≫ x.map (homOfLE h.2) := by
  rw [underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  refine ((homotopyMap_app_of x e h _ _).trans (homotopyApp_zero x e h _)).trans ?_
  have key : (indicatorMap b e i j).app (op ⦋0⦌) (homEquiv' i j p) = (sHom _ _).δ 0 e := by
    change (sHom _ _).map (pathIndicator b (ComposableArrows.mk₀ p)).op e = _
    rw [pathIndicator_mk₀_of_mem p hb]
    rfl
  exact congrArg (fun s => homEquiv' _ _ (x.map (homOfLE h.1) ≫ (homEquiv' _ _).symm s ≫
    x.map (homOfLE h.2))) key

/-- The value of the underlying functor of `homotopyFunctor` at a path from `i ≤ a` to `j ≥ b`
that does not contain `b`: the composite through the origin of the edge. -/
theorem underlying_homotopyFunctor_map_of_not_mem (hab : a < b)
    (gap : ∀ j : J, j ≤ a ∨ b ≤ j) {i j : SimplicialThickening J} (h : i.as ≤ a ∧ b ≤ j.as)
    (p : i ⟶ j) (hb : b ∉ p.I) :
    (underlying (homotopyFunctor x e hab gap)).map p =
      x.map (homOfLE h.1) ≫ (homEquiv' _ _).symm ((sHom _ _).δ 1 e) ≫ x.map (homOfLE h.2) := by
  rw [underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  refine ((homotopyMap_app_of x e h _ _).trans (homotopyApp_zero x e h _)).trans ?_
  have key : (indicatorMap b e i j).app (op ⦋0⦌) (homEquiv' i j p) = (sHom _ _).δ 1 e := by
    change (sHom _ _).map (pathIndicator b (ComposableArrows.mk₀ p)).op e = _
    rw [pathIndicator_mk₀_of_not_mem p hb]
    rfl
  exact congrArg (fun s => homEquiv' _ _ (x.map (homOfLE h.1) ≫ (homEquiv' _ _).symm s ≫
    x.map (homOfLE h.2))) key

end Homotopy

/-- A map between two paths of a simplicial thickening gives an edge of the mapping object
whose ends are the values of the underlying functor at the two paths. -/
theorem exists_edge_of_hom (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    {i j : SimplicialThickening J} {p q : i ⟶ j} (h : p ⟶ q) :
    ∃ e : (sHom (S.obj i) (S.obj j)) _⦋1⦌,
      (homEquiv' (S.obj i) (S.obj j)).symm ((sHom (S.obj i) (S.obj j)).δ 1 e) =
        (underlying S).map p ∧
      (homEquiv' (S.obj i) (S.obj j)).symm ((sHom (S.obj i) (S.obj j)).δ 0 e) =
        (underlying S).map q := by
  have h1 : (sHom (S.obj i) (S.obj j)).δ 1 ((S.map i j).app _ (ComposableArrows.mk₁ h)) =
      (S.map i j).app _ (homEquiv' i j p) :=
    (SSet.δ_naturality_apply (S.map i j) (n := 0) 1 (ComposableArrows.mk₁ h)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  have h0 : (sHom (S.obj i) (S.obj j)).δ 0 ((S.map i j).app _ (ComposableArrows.mk₁ h)) =
      (S.map i j).app _ (homEquiv' i j q) :=
    (SSet.δ_naturality_apply (S.map i j) (n := 0) 0 (ComposableArrows.mk₁ h)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  refine ⟨(S.map i j).app _ (ComposableArrows.mk₁ h), ?_, ?_⟩
  · rw [h1, underlying_map]
  · rw [h0, underlying_map]

section TwoSimplex

variable {X Y : C}

/-- The chain `X ⟶ Y ⟶ Y` formed by the end of an edge `e` of the mapping object from `X` to
`Y` and the identity of `Y`. -/
noncomputable def homotopyChain (e : (sHom X Y) _⦋1⦌) : ULift.{v} (Fin 3) ⥤ C :=
  down.{v} 2 ⋙ ComposableArrows.mk₂ ((homEquiv' X Y).symm ((sHom X Y).δ 0 e)) (𝟙 Y)

theorem up_zero_lt_one : (⟨0⟩ : ULift.{v} (Fin 3)) < ⟨1⟩ :=
  (by decide : (0 : Fin 3) < 1)

theorem up_le_zero_or_one_le (j : ULift.{v} (Fin 3)) :
    j ≤ ⟨0⟩ ∨ (⟨1⟩ : ULift.{v} (Fin 3)) ≤ j := by
  obtain ⟨j⟩ := j
  change j ≤ 0 ∨ 1 ≤ j
  omega

/-- The 2-simplex of the coherent nerve of `C` defined by an edge `e` of the mapping object
from `X` to `Y`: its vertices are `X`, `Y`, `Y`, its face opposite to the vertex `0` is the
identity of `Y`, its faces opposite to `1` and `2` are the origin and the end of `e`, and `e`
is the homotopy between them. -/
noncomputable def homotopySimplex (e : (sHom X Y) _⦋1⦌) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C :=
  homotopyFunctor (homotopyChain e) (a := ⟨0⟩) (b := ⟨1⟩) e up_zero_lt_one.{v}
    up_le_zero_or_one_le.{v}

/-- The value at the path from `0` to `1` of the face of a 2-simplex of the coherent nerve
opposite to the vertex `k`. -/
theorem underlying_face_map
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C) (k : Fin 3) :
    (underlying ((SimplicialNerve C).δ k S)).map
        (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
      (underlying S).map (edgePath (⟨k.succAbove 0⟩ : ULift.{v} (Fin 3)) ⟨k.succAbove 1⟩
        ((Fin.succAboveOrderEmb k).monotone (Fin.zero_le (1 : Fin 2)))) := by
  change (underlying ((SimplicialThickening.functor
    (SimplexCategory.δ k).toOrderHom.uliftMap).comp SSet S)).map _ = _
  rw [underlying_comp_map, underlying_functor_map_edgePath]
  rfl

theorem δ_zero_homotopySimplex (e : (sHom X Y) _⦋1⦌) :
    (SimplicialNerve C).δ 0 (homotopySimplex e) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 Y)) := by
  refine (eq_ofOrderFunctor_mk₁ _).trans ?_
  have key : (underlying ((SimplicialNerve C).δ 0 (homotopySimplex e))).map
      (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) = 𝟙 Y := by
    rw [underlying_face_map]
    exact underlying_homotopyFunctor_map_of_not (homotopyChain e) (a := ⟨0⟩) (b := ⟨1⟩) e
      up_zero_lt_one.{v} up_le_zero_or_one_le.{v}
      (fun h => absurd h.1 (by decide : ¬ (1 : Fin 3) ≤ 0)) _
  exact congrArg (fun h => ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ h)) key

theorem δ_one_homotopySimplex (e : (sHom X Y) _⦋1⦌) :
    (SimplicialNerve C).δ 1 (homotopySimplex e) =
      (ofNerve C).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((homEquiv' X Y).symm ((sHom X Y).δ 1 e))) := by
  refine (eq_ofOrderFunctor_mk₁ _).trans ?_
  have key : (underlying ((SimplicialNerve C).δ 1 (homotopySimplex e))).map
      (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        (homEquiv' X Y).symm ((sHom X Y).δ 1 e) := by
    rw [underlying_face_map]
    refine (underlying_homotopyFunctor_map_of_not_mem (homotopyChain e) (a := ⟨0⟩) (b := ⟨1⟩) e
      up_zero_lt_one.{v} up_le_zero_or_one_le.{v}
      ⟨le_rfl, (by decide : (1 : Fin 3) ≤ 2)⟩ _ ?_).trans ?_
    · rintro (h | h)
      · exact absurd (congrArg ULift.down h) (by decide : ¬ (1 : Fin 3) = 0)
      · exact absurd (congrArg ULift.down h) (by decide : ¬ (1 : Fin 3) = 2)
    · exact (Category.id_comp _).trans (Category.comp_id _)
  exact congrArg (fun h => ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ h)) key

theorem δ_two_homotopySimplex (e : (sHom X Y) _⦋1⦌) :
    (SimplicialNerve C).δ 2 (homotopySimplex e) =
      (ofNerve C).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((homEquiv' X Y).symm ((sHom X Y).δ 0 e))) := by
  refine (eq_ofOrderFunctor_mk₁ _).trans ?_
  have key : (underlying ((SimplicialNerve C).δ 2 (homotopySimplex e))).map
      (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        (homEquiv' X Y).symm ((sHom X Y).δ 0 e) := by
    rw [underlying_face_map]
    refine (underlying_homotopyFunctor_map_of_mem (homotopyChain e) (a := ⟨0⟩) (b := ⟨1⟩) e
      up_zero_lt_one.{v} up_le_zero_or_one_le.{v} ⟨le_rfl, le_rfl⟩ _ ?_).trans ?_
    · exact Or.inr rfl
    · exact (Category.id_comp _).trans (Category.comp_id _)
  exact congrArg (fun h => ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ h)) key

/-- In a 2-simplex of the coherent nerve, the map of the face opposite to the vertex `1` and
the composite of the maps of the two other faces are the ends of an edge of the mapping
object. -/
theorem exists_edge_of_two_simplex
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C) :
    ∃ e : (sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)) _⦋1⦌,
      (homEquiv' (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).symm
          ((sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).δ 1 e) =
        (underlying S).map (edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩
          (by decide : (0 : Fin 3) ≤ 2)) ∧
      (homEquiv' (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).symm
          ((sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).δ 0 e) =
        (underlying S).map (edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨1⟩
            (by decide : (0 : Fin 3) ≤ 1)) ≫
          (underlying S).map (edgePath (⟨1⟩ : ULift.{v} (Fin 3)) ⟨2⟩
            (by decide : (1 : Fin 3) ≤ 2)) := by
  have h : edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩ (by decide : (0 : Fin 3) ≤ 2) ⟶
      edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1) ≫
        edgePath (⟨1⟩ : ULift.{v} (Fin 3)) ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2) := by
    refine ⟨⟨⟨?_⟩⟩⟩
    intro t ht
    rcases ht with rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  obtain ⟨e, h1, h0⟩ := exists_edge_of_hom S h
  exact ⟨e, h1, h0.trans ((underlying S).map_comp _ _)⟩

theorem exists_edge_of_eqToHom {X' Y' : C} (hX : X' = X) (hY : Y = Y') (f g : X ⟶ Y)
    (e : (sHom X' Y') _⦋1⦌)
    (h1 : (homEquiv' X' Y').symm ((sHom X' Y').δ 1 e) = eqToHom hX ≫ f ≫ eqToHom hY)
    (h0 : (homEquiv' X' Y').symm ((sHom X' Y').δ 0 e) = eqToHom hX ≫ g ≫ eqToHom hY) :
    ∃ e : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 e = homEquiv' X Y f ∧ (sHom X Y).δ 0 e = homEquiv' X Y g := by
  subst hX
  subst hY
  refine ⟨e, ?_, ?_⟩
  · rw [← Equiv.symm_apply_eq]
    simpa using h1
  · rw [← Equiv.symm_apply_eq]
    simpa using h0

omit [SimplicialCategory C] in
theorem eqToHom_comp_comp_eqToHom {A B B' : C} (g : X ⟶ Y) (a : A = X) (b : Y = B)
    (a0 : B = Y) (b0 : Y = B') :
    (eqToHom a ≫ g ≫ eqToHom b) ≫ (eqToHom a0 ≫ 𝟙 Y ≫ eqToHom b0) =
      eqToHom a ≫ g ≫ eqToHom b0 := by
  subst a b b0
  simp

/-- Two maps `f g : X ⟶ Y` of a simplicial category are homotopic edges of its coherent nerve
exactly when they are the ends of an edge of the mapping object: there is a 2-simplex of the
coherent nerve whose faces opposite to the vertices `0`, `1`, `2` are the edges of the identity
of `Y`, of `f` and of `g` if and only if there is an edge of the mapping object from `X` to
`Y` with origin `f` and end `g`. -/
theorem exists_two_simplex_iff (f g : X ⟶ Y) :
    (∃ S : (SimplicialNerve C) _⦋2⦌,
        (SimplicialNerve C).δ 0 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 Y)) ∧
        (SimplicialNerve C).δ 1 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
        (SimplicialNerve C).δ 2 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) ↔
      ∃ e : (sHom X Y) _⦋1⦌,
        (sHom X Y).δ 1 e = homEquiv' X Y f ∧ (sHom X Y).δ 0 e = homEquiv' X Y g := by
  constructor
  · rintro ⟨S, h0, h1, h2⟩
    obtain ⟨e, he1, he0⟩ := exists_edge_of_two_simplex S
    obtain ⟨a0, b0, k0⟩ := underlying_map_edgePath_of_eq _ _ h0
    obtain ⟨a1, b1, k1⟩ := underlying_map_edgePath_of_eq _ _ h1
    obtain ⟨a2, b2, k2⟩ := underlying_map_edgePath_of_eq _ _ h2
    have k0' := (underlying_face_map S 0).symm.trans k0
    have k1' := (underlying_face_map S 1).symm.trans k1
    have k2' := (underlying_face_map S 2).symm.trans k2
    refine exists_edge_of_eqToHom a1 b1 f g e (he1.trans k1') (he0.trans ?_)
    exact (congrArg₂ (· ≫ ·) k2' k0').trans (eqToHom_comp_comp_eqToHom g a2 b2 a0 b0)
  · rintro ⟨e, h1, h0⟩
    refine ⟨homotopySimplex e, δ_zero_homotopySimplex e, ?_, ?_⟩
    · rw [δ_one_homotopySimplex, h1, Equiv.symm_apply_apply]
    · rw [δ_two_homotopySimplex, h0, Equiv.symm_apply_apply]

end TwoSimplex

end CoherentNerve
