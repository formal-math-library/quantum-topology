/-
The sets of connected components of the disc-like open subsets of an interval, as a map to
the finite families of types.
-/
import Canon.InfinityCat.Models.TypeFamiliesCoCartesian
import Canon.Lemmas.InfinityCat.TypeFamiliesFibre
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal
import Canon.Lemmas.FactorizationHomology.IntervalComponents
import Canon.Lemmas.FactorizationHomology.IntervalTruth
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Connected components as an algebra on an interval with values in sets

The set of connected components of a finite disjoint union of intervals takes disjoint unions
to disjoint unions, and an inclusion of disc-like open subsets of an interval `J` induces a
map between the sets of components.  This gives a map from the simplicial set of finite
families of disc-like open subsets of `J` to the nerve of the category of finite families of
types, the symmetric monoidal ∞-category of sets with disjoint unions, which is not a poset.

## Main definitions and results

* `FactorizationHomology.IntervalOp.Fam.componentsFunctor J`: the functor that sends a family
  `(U_i)` to the family of the sets of connected components of the `U_i`.
* `FactorizationHomology.IntervalOp.components J`: its nerve.
* `FactorizationHomology.IntervalOp.isSymMonFunctor_components`: it is a symmetric monoidal
  functor.
* `FactorizationHomology.IntervalOp.isInvertibleEdge_map_inclEdge_components_iff`: it sends
  the edge of an inclusion to an invertible edge exactly when the inclusion is a bijection on
  connected components.
* `FactorizationHomology.IntervalOp.not_isInvertibleEdge_map_inclEdge_components`: it does not
  do so when the inclusion merges two connected components.
* `FactorizationHomology.IntervalOp.Disc.componentsFunctor J`,
  `FactorizationHomology.IntervalOp.Disc.componentsCocone J`: the sets of connected components
  of the disc-like open subsets of `J`, and the cocone under them with the one-point set as
  vertex.
* `FactorizationHomology.IntervalOp.isColimitWhiskerComponentsCocone`,
  `FactorizationHomology.IntervalOp.exists_isColimitCocone_components`: on the disc-like open
  subsets of `[-1, 1]` that contain both end points, the indexing category of the two-sided
  bar construction, this cocone is a colimit cocone.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Limits Set InfinityCat

namespace InfinityCat

/-- The map of a cocone restricted along a functor of indexing categories is the map of the
restricted cocone. -/
theorem whiskerRight_nerveMap_comp_nerveCocone {K J D : Type 1} [Category.{0} K] [Category.{0} J]
    [Category.{0} D] (E : K ⥤ J) {G : J ⥤ D} (c : Cocone G) :
    nerveMap E ▷ Δ[1] ≫ nerveCocone c = nerveCocone (c.whisker E) :=
  whiskerRight_nerveMap_comp_nerveHomotopy E c.ι

namespace TypeFam

/-- The one-member family of a map of types is an isomorphism of families exactly when the
map is bijective. -/
theorem isIso_single_map_iff {A B : Type} (g : A → B) :
    IsIso (single.map (↾g)) ↔ Function.Bijective g := by
  constructor
  · intro h
    have h1 : ∀ x : (single.obj A).total,
        ((single.map (↾g)).1.2 x).bind (inv (single.map (↾g))).1.2 = some x := fun x =>
      congrFun (congrArg (fun k : single.obj A ⟶ single.obj A => k.1.2)
        (IsIso.hom_inv_id (single.map (↾g)))) x
    have h2 : ∀ y : (single.obj B).total,
        ((inv (single.map (↾g))).1.2 y).bind (single.map (↾g)).1.2 = some y := fun y =>
      congrFun (congrArg (fun k : single.obj B ⟶ single.obj B => k.1.2)
        (IsIso.inv_hom_id (single.map (↾g)))) y
    refine ⟨fun a a' haa => ?_, fun b => ?_⟩
    · have e1 := h1 (⟨0, a⟩ : Σ _ : Fin 1, A)
      have e2 := h1 (⟨0, a'⟩ : Σ _ : Fin 1, A)
      have e3 : (single.map (↾g)).1.2 (⟨0, a⟩ : Σ _ : Fin 1, A) =
          (single.map (↾g)).1.2 (⟨0, a'⟩ : Σ _ : Fin 1, A) :=
        congrArg (fun b : B => (some ⟨0, b⟩ : Option (Σ _ : Fin 1, B))) haa
      rw [e3, e2] at e1
      exact (eq_of_heq (Sigma.mk.inj (Option.some.inj e1)).2).symm
    · have e := h2 (⟨0, b⟩ : Σ _ : Fin 1, B)
      rcases hk : (inv (single.map (↾g))).1.2 (⟨0, b⟩ : Σ _ : Fin 1, B) with _ | ⟨i, a⟩
      · rw [hk] at e
        exact absurd e (by simp)
      · rw [hk] at e
        exact ⟨a, eq_of_heq (Sigma.mk.inj (Option.some.inj e)).2⟩
  · intro h
    have : IsIso (↾g : A ⟶ B) := (isIso_iff_bijective _).2 h
    infer_instance

end TypeFam

end InfinityCat

namespace FactorizationHomology

namespace IntervalOp

variable {J : Set ℝ}

namespace Fam

/-- The family of the sets of connected components of the members of a family of disc-like
open subsets. -/
def componentsObj (X : Fam.{0} J) : TypeFam :=
  ⟨X.card, fun i => ConnectedComponents (X.mem i)⟩

/-- The partial map between the disjoint unions of the sets of connected components induced by
a morphism of families of disc-like open subsets: a component of a member `U i` that is sent
to the index `j` goes to the component of `V j` that contains it, and the components of the
members that are sent to the base point go nowhere. -/
def componentsFun {X Y : Fam.{0} J} (f : X ⟶ Y) (c : (componentsObj X).total) :
    Option (componentsObj Y).total :=
  match h : f.down.1 c.1 with
  | none => none
  | some j => some ⟨j, (continuous_inclusion (f.down.2.2 c.1 j h)).connectedComponentsMap c.2⟩

theorem componentsFun_of_eq_some {X Y : Fam.{0} J} (f : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card}
    (h : f.down.1 i = some j) (c : ConnectedComponents (X.mem i)) :
    componentsFun f ⟨i, c⟩ =
      some ⟨j, (continuous_inclusion (f.down.2.2 i j h)).connectedComponentsMap c⟩ := by
  unfold componentsFun
  split
  · next h' => exact absurd (h'.symm.trans h) (by simp)
  · next j' h' =>
    obtain rfl : j' = j := Option.some.inj (h'.symm.trans h)
    rfl

theorem componentsFun_of_eq_none {X Y : Fam.{0} J} (f : X ⟶ Y) {i : Fin X.card}
    (h : f.down.1 i = none) (c : ConnectedComponents (X.mem i)) :
    componentsFun f ⟨i, c⟩ = none := by
  unfold componentsFun
  split
  · rfl
  · next j' h' => exact absurd (h'.symm.trans h) (by simp)

/-- The partial map of components lies over the map of index sets. -/
theorem componentsFun_map_fst {X Y : Fam.{0} J} (f : X ⟶ Y) (c : (componentsObj X).total) :
    (componentsFun f c).map Sigma.fst = f.down.1 c.1 := by
  obtain ⟨i, c⟩ := c
  rcases h : f.down.1 i with _ | j
  · exact congrArg (Option.map Sigma.fst) (componentsFun_of_eq_none f h c)
  · exact congrArg (Option.map Sigma.fst) (componentsFun_of_eq_some f h c)

/-- The functor from the finite families of disc-like open subsets of `J` to the finite
families of types that sends a family `(U_i)` to the family of the sets of connected
components of the `U_i`, with the same maps of index sets. -/
def componentsFunctor (J : Set ℝ) : Fam.{0} J ⥤ TypeFam where
  obj := componentsObj
  map f := ⟨(f.down.1, componentsFun f), componentsFun_map_fst f⟩
  map_id X := TypeFam.hom_ext rfl (funext fun c => by
    obtain ⟨i, c⟩ := c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact componentsFun_of_eq_some (𝟙 X) rfl _)
  map_comp f g := TypeFam.hom_ext rfl (funext fun c => by
    obtain ⟨i, c⟩ := c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change componentsFun (f ≫ g) ⟨i, _⟩ = (componentsFun f ⟨i, _⟩).bind (componentsFun g)
    rcases hf : f.down.1 i with _ | j
    · have hfg : (f ≫ g).down.1 i = none :=
        (comp_down_val f g i).trans (congrArg (fun a => Option.bind a g.down.1) hf)
      rw [componentsFun_of_eq_none f hf, componentsFun_of_eq_none (f ≫ g) hfg]
      rfl
    · have hfg : (f ≫ g).down.1 i = g.down.1 j :=
        (comp_down_val f g i).trans (congrArg (fun a => Option.bind a g.down.1) hf)
      rw [componentsFun_of_eq_some f hf]
      rcases hg : g.down.1 j with _ | k
      · rw [componentsFun_of_eq_none (f ≫ g) (hfg.trans hg)]
        exact (componentsFun_of_eq_none g hg _).symm
      · rw [componentsFun_of_eq_some (f ≫ g) (hfg.trans hg)]
        exact (componentsFun_of_eq_some g hg ((continuous_inclusion
          (f.down.2.2 i j hf)).connectedComponentsMap (ConnectedComponents.mk x))).symm)

end Fam

/-- The map from the simplicial set of finite families of disc-like open subsets of `J` to
the nerve of the finite families of types given by the sets of connected components. -/
def components (J : Set ℝ) : (IntervalOp.{0} J).1 ⟶ nerve TypeFam :=
  nerveMap (Fam.componentsFunctor J)

/-- The map of connected components lies over the nerve of pointed finite sets. -/
theorem components_comp_proj (J : Set ℝ) : components J ≫ TypeFam.proj = IntervalOp.proj J :=
  rfl

/-- The map of connected components is a symmetric monoidal functor to the finite families of
types: the connected components of a disjoint union of disc-like open subsets are those of its
members, and the empty set has none. -/
theorem isSymMonFunctor_components (J : Set ℝ) :
    IsSymMonFunctor (IntervalOp.proj J) TypeFam.proj (components J) := by
  refine ⟨components_comp_proj J, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hY := (Fam.isCoCartesianEdge_mk₁_iff f).1 he
  refine (congrArg (IsCoCartesianEdge TypeFam.proj)
    (nerveMap_app_mk₁ (Fam.componentsFunctor J) f)).mpr ?_
  refine (TypeFam.isCoCartesianEdge_mk₁_iff _).2 fun y => ?_
  obtain ⟨j, d⟩ := y
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe d
  have hp : (p : ℝ) ∈ Fam.pushMem X f.down.1 j := (hY j).subset p.2
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp
  refine ⟨⟨i, ConnectedComponents.mk ⟨p, hpi⟩⟩, Fam.componentsFun_of_eq_some f hi _, ?_⟩
  rintro ⟨i', c'⟩ hc'
  obtain ⟨p', rfl⟩ := ConnectedComponents.surjective_coe c'
  have hi' : f.down.1 i' = some j :=
    (Fam.componentsFun_map_fst f ⟨i', ConnectedComponents.mk p'⟩).symm.trans
      (congrArg (Option.map Sigma.fst) hc')
  have hc'' := (Fam.componentsFun_of_eq_some f hi' (ConnectedComponents.mk p')).symm.trans hc'
  have h2 : ConnectedComponents.mk (Set.inclusion (f.down.2.2 i' j hi') p') =
      ConnectedComponents.mk p := eq_of_heq (Sigma.mk.inj (Option.some.inj hc'')).2
  have h3 : uIcc (p' : ℝ) p ⊆ Y.mem j := (connectedComponents_mk_eq_mk_iff _ _).1 h2
  have h4 : uIcc (p' : ℝ) p ⊆ X.mem i' :=
    Fam.subset_mem_of_isPreconnected X f.down.1 f.down.2.1 hi' isPreconnected_uIcc
      (h3.trans (hY j).subset) left_mem_uIcc p'.2
  have hpi' : (p : ℝ) ∈ X.mem i' := h4 right_mem_uIcc
  obtain rfl : i' = i := by
    by_contra hne
    exact Set.disjoint_left.1 (f.down.2.1 i' i j hi' hi hne) hpi' hpi
  exact congrArg (Sigma.mk i') ((connectedComponents_mk_eq_mk_iff _ _).2 h4)

/-- On one-member families, the functor of connected components sends an inclusion of
disc-like open subsets to the one-member family of the map between the sets of connected
components. -/
theorem componentsFunctor_map_single {U U' : Set ℝ} (hU : IsDiscLike J U)
    (hU' : IsDiscLike J U') (h : U ⊆ U') :
    (Fam.componentsFunctor J).map (Fam.homMk (X := Fam.single hU) (Y := Fam.single hU') some
      (Fam.isAdmissible_some_single hU hU' h)) =
      TypeFam.single.map (↾(continuous_inclusion h).connectedComponentsMap) :=
  TypeFam.hom_ext rfl (funext fun c => by
    obtain ⟨i, c⟩ := c
    exact Fam.componentsFun_of_eq_some (Fam.homMk (X := Fam.single hU) (Y := Fam.single hU') some
      (Fam.isAdmissible_some_single hU hU' h)) rfl c)

/-- The map of connected components sends the edge of an inclusion `U ⊆ U'` of disc-like open
subsets to an invertible edge exactly when the inclusion induces a bijection between the sets
of connected components. -/
theorem isInvertibleEdge_map_inclEdge_components_iff {U U' : Set ℝ} (hU : IsDiscLike J U)
    (hU' : IsDiscLike J U') (h : U ⊆ U') :
    IsInvertibleEdge ((inclEdge.{0} hU hU' h).map (components J)) ↔
      Function.Bijective (continuous_inclusion h).connectedComponentsMap :=
  (isInvertibleEdge_edgeMk_map_nerveMap_iff (Fam.componentsFunctor J) _).trans
    ((congrArg (fun k => IsIso k) (componentsFunctor_map_single hU hU' h)).to_iff.trans
      (TypeFam.isIso_single_map_iff _))

/-- The map of connected components does not send the edge of an inclusion `U ⊆ U'` to an
invertible edge when two points of `U` are joined by an interval that lies in `U'` and not in
`U`: two connected components of `U` are merged in `U'`. -/
theorem not_isInvertibleEdge_map_inclEdge_components {U U' : Set ℝ} (hU : IsDiscLike J U)
    (hU' : IsDiscLike J U') (h : U ⊆ U') {x y z : ℝ} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : uIcc x y ⊆ U') (hz : z ∈ uIcc x y) (hzU : z ∉ U) :
    ¬ IsInvertibleEdge ((inclEdge.{0} hU hU' h).map (components J)) := fun hinv =>
  hzU ((connectedComponents_mk_eq_mk_iff (⟨x, hx⟩ : U) ⟨y, hy⟩).1
    (((isInvertibleEdge_map_inclEdge_components_iff hU hU' h).1 hinv).1
      ((connectedComponents_mk_eq_mk_iff (Set.inclusion h ⟨x, hx⟩)
        (Set.inclusion h ⟨y, hy⟩)).2 hxy)) hz)

namespace Disc

/-- The functor from the disc-like open subsets of `J` to types that sends a set to its set of
connected components and an inclusion to the map between the sets of components. -/
def componentsFunctor (J : Set ℝ) : Disc.{0} J ⥤ Type where
  obj U := ConnectedComponents U.down.1
  map a := ↾(continuous_inclusion a.down.down).connectedComponentsMap
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

/-- On one-member families, the functor of connected components of families is the functor of
connected components of disc-like open subsets. -/
theorem single_comp_componentsFunctor (J : Set ℝ) :
    Disc.single J ⋙ Fam.componentsFunctor J = componentsFunctor J ⋙ TypeFam.single :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun U U' a => heq_of_eq
    (componentsFunctor_map_single U.down.2 U'.down.2 a.down.down)

/-- The cocone under the sets of connected components of the disc-like open subsets of `J`
whose vertex is the one-point set. -/
def componentsCocone (J : Set ℝ) : Cocone (componentsFunctor J) where
  pt := PUnit
  ι := { app := fun _ => ↾fun _ => PUnit.unit }

end Disc

/-! ### The bar construction of the connected components

On the disc-like open subsets of `[-1, 1]` that contain both end points, the sets of connected
components have the one-point set as their colimit: every component of such a set is joined to
the component of `-1`, in a larger or a smaller set of this kind. -/

section Bar

variable (P : ObjectProperty (Disc.{0} (Icc (-1 : ℝ) 1)))
  (hP : ∀ U, P U ↔ (-1 : ℝ) ∈ U.down.1 ∧ (1 : ℝ) ∈ U.down.1)
  (s : Cocone (P.ι ⋙ Disc.componentsFunctor (Icc (-1 : ℝ) 1)))

/-- The value of a cocone under the sets of connected components at the component of a point
`x` of a disc-like open subset `U` of `[-1, 1]` that contains both end points. -/
def coconeVal {U : Set ℝ} (hU : IsDiscLike (Icc (-1 : ℝ) 1) U)
    (h : (-1 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U) {x : ℝ} (hx : x ∈ U) : s.pt :=
  s.ι.app ⟨⟨⟨U, hU⟩⟩, (hP _).2 h⟩ (ConnectedComponents.mk ⟨x, hx⟩)

variable {P hP s}

/-- The value of a cocone at the component of a point does not change when the set is
enlarged. -/
theorem coconeVal_mono {U U' : Set ℝ} (hU : IsDiscLike (Icc (-1 : ℝ) 1) U)
    (hU' : IsDiscLike (Icc (-1 : ℝ) 1) U') (h : (-1 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U)
    (h' : (-1 : ℝ) ∈ U' ∧ (1 : ℝ) ∈ U') (hUU' : U ⊆ U') {x : ℝ} (hx : x ∈ U) :
    coconeVal P hP s hU h hx = coconeVal P hP s hU' h' (hUU' hx) :=
  (ConcreteCategory.congr_hom (s.w (P.homMk (X := ⟨⟨⟨U, hU⟩⟩, (hP _).2 h⟩)
    (Y := ⟨⟨⟨U', hU'⟩⟩, (hP _).2 h'⟩) ⟨⟨hUU'⟩⟩)) (ConnectedComponents.mk ⟨x, hx⟩)).symm

/-- The value of a cocone is the same at two points joined by an interval in the set. -/
theorem coconeVal_congr {U : Set ℝ} (hU : IsDiscLike (Icc (-1 : ℝ) 1) U)
    (h : (-1 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : uIcc x y ⊆ U) : coconeVal P hP s hU h hx = coconeVal P hP s hU h hy :=
  congrArg (s.ι.app ⟨⟨⟨U, hU⟩⟩, (hP _).2 h⟩)
    ((connectedComponents_mk_eq_mk_iff (⟨x, hx⟩ : U) ⟨y, hy⟩).2 hxy)

theorem neg_one_mem_Ico_union_Ioc {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    (-1 : ℝ) ∈ Ico (-1) a ∪ Ioc b 1 ∧ (1 : ℝ) ∈ Ico (-1) a ∪ Ioc b 1 :=
  ⟨Or.inl ⟨le_rfl, ha⟩, Or.inr ⟨hb, le_rfl⟩⟩

/-- The value of a cocone at the component of `-1` in `[-1, a) ∪ (b, 1]` does not depend on
`a` and `b`. -/
theorem coconeVal_neg_one {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    coconeVal P hP s (isDiscLike_Ico_union_Ioc ha hab hb) (neg_one_mem_Ico_union_Ioc ha hb)
        (x := -1) (Or.inl ⟨le_rfl, ha⟩) =
      coconeVal P hP s (isDiscLike_Ico_union_Ioc (a := -1 / 2) (b := 1 / 2) (by norm_num)
        (by norm_num) (by norm_num)) (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num))
        (x := -1) (Or.inl ⟨le_rfl, by norm_num⟩) := by
  have ha' : (-1 : ℝ) < min a (-1 / 2) := lt_min ha (by norm_num)
  have hb' : max b (1 / 2) < (1 : ℝ) := max_lt hb (by norm_num)
  have hab' : min a (-1 / 2) ≤ max b (1 / 2) :=
    (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  have hm : (-1 : ℝ) ∈ Ico (-1) (min a (-1 / 2)) ∪ Ioc (max b (1 / 2)) 1 :=
    Or.inl ⟨le_rfl, ha'⟩
  have e1 := coconeVal_mono (P := P) (hP := hP) (s := s)
    (isDiscLike_Ico_union_Ioc ha' hab' hb') (isDiscLike_Ico_union_Ioc ha hab hb)
    (neg_one_mem_Ico_union_Ioc ha' hb') (neg_one_mem_Ico_union_Ioc ha hb) (union_subset_union
      (Ico_subset_Ico_right (min_le_left _ _)) (Ioc_subset_Ioc_left (le_max_left _ _))) hm
  exact e1.symm.trans (coconeVal_mono (isDiscLike_Ico_union_Ioc ha' hab' hb') _
    (neg_one_mem_Ico_union_Ioc ha' hb') _ (union_subset_union
      (Ico_subset_Ico_right (min_le_right _ _)) (Ioc_subset_Ioc_left (le_max_right _ _))) hm)

/-- The value of a cocone at the component of `1` in `[-1, a) ∪ (b, 1]` is its value at the
component of `-1`: in `[-1, -1/2) ∪ (-1/4, 1/4) ∪ (1/2, 1]` the middle component is joined to
the component of `1` in the larger set `[-1, -1/2) ∪ (-1/4, 1]` and to the component of `-1`
in the larger set `[-1, 1/4) ∪ (1/2, 1]`. -/
theorem coconeVal_one {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    coconeVal P hP s (isDiscLike_Ico_union_Ioc ha hab hb) (neg_one_mem_Ico_union_Ioc ha hb)
        (x := 1) (Or.inr ⟨hb, le_rfl⟩) =
      coconeVal P hP s (isDiscLike_Ico_union_Ioc (a := -1 / 2) (b := 1 / 2) (by norm_num)
        (by norm_num) (by norm_num)) (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num))
        (x := -1) (Or.inl ⟨le_rfl, by norm_num⟩) := by
  have ha' : (-1 : ℝ) < min a (-1 / 2) := lt_min ha (by norm_num)
  have hb' : max b (1 / 2) < (1 : ℝ) := max_lt hb (by norm_num)
  have hab' : min a (-1 / 2) ≤ max b (1 / 2) :=
    (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  have hm : (1 : ℝ) ∈ Ico (-1) (min a (-1 / 2)) ∪ Ioc (max b (1 / 2)) 1 :=
    Or.inr ⟨hb', le_rfl⟩
  have e1 := (coconeVal_mono (P := P) (hP := hP) (s := s)
    (isDiscLike_Ico_union_Ioc ha' hab' hb') (isDiscLike_Ico_union_Ioc ha hab hb)
    (neg_one_mem_Ico_union_Ioc ha' hb') (neg_one_mem_Ico_union_Ioc ha hb) (union_subset_union
      (Ico_subset_Ico_right (min_le_left _ _)) (Ioc_subset_Ioc_left (le_max_left _ _))) hm).symm
  have e2 := coconeVal_mono (P := P) (hP := hP) (s := s)
    (isDiscLike_Ico_union_Ioc ha' hab' hb')
    (isDiscLike_Ico_union_Ioc (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num))
    (neg_one_mem_Ico_union_Ioc ha' hb') (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num))
    (union_subset_union (Ico_subset_Ico_right (min_le_right _ _))
      (Ioc_subset_Ioc_left (le_max_right _ _))) hm
  -- from `[-1, -1/2) ∪ (1/2, 1]` to `[-1, -1/2) ∪ (-1/4, 1]`, where `1` is joined to `0`
  have hE : IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) (-1 / 2) ∪ Ioc (-1 / 4) 1) :=
    isDiscLike_Ico_union_Ioc (by norm_num) (by norm_num) (by norm_num)
  have e3 := coconeVal_mono (P := P) (hP := hP) (s := s)
    (isDiscLike_Ico_union_Ioc (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)) hE
    (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num))
    (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num))
    (union_subset_union subset_rfl (Ioc_subset_Ioc_left (by norm_num)))
    (x := 1) (Or.inr ⟨by norm_num, le_rfl⟩)
  have e4 := coconeVal_congr (P := P) (hP := hP) (s := s) hE
    (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num)) (x := 1) (y := 0)
    (Or.inr ⟨by norm_num, le_rfl⟩) (Or.inr ⟨by norm_num, by norm_num⟩) (fun z hz => by
      rw [uIcc_of_ge (by norm_num)] at hz
      exact Or.inr ⟨by linarith [hz.1], hz.2⟩)
  -- the set `[-1, -1/2) ∪ (-1/4, 1/4) ∪ (1/2, 1]` lies in both larger sets
  have hW : IsDiscLike (Icc (-1 : ℝ) 1)
      (Ico (-1 : ℝ) (-1 / 2) ∪ Ioo (-1 / 4) (1 / 4) ∪ Ioc (1 / 2) 1) :=
    isDiscLike_Ico_union_Ioo_union_Ioc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hWe : (-1 : ℝ) ∈ Ico (-1 : ℝ) (-1 / 2) ∪ Ioo (-1 / 4) (1 / 4) ∪ Ioc (1 / 2) 1 ∧
      (1 : ℝ) ∈ Ico (-1 : ℝ) (-1 / 2) ∪ Ioo (-1 / 4) (1 / 4) ∪ Ioc (1 / 2) 1 :=
    ⟨Or.inl (Or.inl ⟨le_rfl, by norm_num⟩), Or.inr ⟨by norm_num, le_rfl⟩⟩
  have hW0 : (0 : ℝ) ∈ Ico (-1 : ℝ) (-1 / 2) ∪ Ioo (-1 / 4) (1 / 4) ∪ Ioc (1 / 2) 1 :=
    Or.inl (Or.inr ⟨by norm_num, by norm_num⟩)
  have e5 := (coconeVal_mono (P := P) (hP := hP) (s := s) hW hE hWe
    (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num)) (by
      rintro z ((hz | hz) | hz)
      · exact Or.inl hz
      · exact Or.inr ⟨hz.1, by linarith [hz.2]⟩
      · exact Or.inr ⟨by linarith [hz.1], hz.2⟩) hW0).symm
  have hE' : IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) (1 / 4) ∪ Ioc (1 / 2) 1) :=
    isDiscLike_Ico_union_Ioc (by norm_num) (by norm_num) (by norm_num)
  have e6 := coconeVal_mono (P := P) (hP := hP) (s := s) hW hE' hWe
    (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num)) (by
      rintro z ((hz | hz) | hz)
      · exact Or.inl ⟨hz.1, by linarith [hz.2]⟩
      · exact Or.inl ⟨by linarith [hz.1], hz.2⟩
      · exact Or.inr hz) hW0
  have e7 := coconeVal_congr (P := P) (hP := hP) (s := s) hE'
    (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num)) (x := 0) (y := -1)
    (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl ⟨le_rfl, by norm_num⟩) (fun z hz => by
      rw [uIcc_of_ge (by norm_num)] at hz
      exact Or.inl ⟨hz.1, by linarith [hz.2]⟩)
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans
    (coconeVal_neg_one (by norm_num) (by norm_num) (by norm_num))))))))

/-- A cocone under the sets of connected components of the disc-like open subsets of `[-1, 1]`
that contain both end points takes one value. -/
theorem coconeVal_eq {U : Set ℝ} (hU : IsDiscLike (Icc (-1 : ℝ) 1) U)
    (h : (-1 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U) {x : ℝ} (hx : x ∈ U) :
    coconeVal P hP s hU h hx =
      coconeVal P hP s (isDiscLike_Ico_union_Ioc (a := -1 / 2) (b := 1 / 2) (by norm_num)
        (by norm_num) (by norm_num)) (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num))
        (x := -1) (Or.inl ⟨le_rfl, by norm_num⟩) := by
  obtain ⟨a, ha, ha0, haU⟩ := hU.exists_Ico_subset h.1
  obtain ⟨b, hb0, hb, hbU⟩ := hU.exists_Ioc_subset h.2
  have hx' : x ∈ Icc (-1 : ℝ) 1 := hU.subset hx
  rcases eq_or_lt_of_le hx'.1 with rfl | hx1
  · exact (coconeVal_mono (isDiscLike_Ico_union_Ioc ha (ha0.trans hb0) hb) hU
      (neg_one_mem_Ico_union_Ioc ha hb) h (union_subset haU hbU) (Or.inl ⟨le_rfl, ha⟩)).symm.trans
      (coconeVal_neg_one ha (ha0.trans hb0) hb)
  rcases eq_or_lt_of_le hx'.2 with rfl | hx2
  · exact (coconeVal_mono (isDiscLike_Ico_union_Ioc ha (ha0.trans hb0) hb) hU
      (neg_one_mem_Ico_union_Ioc ha hb) h (union_subset haU hbU) (Or.inr ⟨hb, le_rfl⟩)).symm.trans
      (coconeVal_one ha (ha0.trans hb0) hb)
  obtain ⟨ε, hε, hε1, hε2, hεU⟩ := hU.exists_Ioo_subset hx hx1 hx2
  have ha' : (-1 : ℝ) < min a (x - ε) := lt_min ha hε1
  have hb' : max b (x + ε) < (1 : ℝ) := max_lt hb hε2
  have hW : IsDiscLike (Icc (-1 : ℝ) 1)
      (Ico (-1 : ℝ) (min a (x - ε)) ∪ Ioo (x - ε) (x + ε) ∪ Ioc (max b (x + ε)) 1) :=
    isDiscLike_Ico_union_Ioo_union_Ioc ha' (min_le_right _ _) (by linarith) (le_max_right _ _) hb'
  have hWe : (-1 : ℝ) ∈ Ico (-1 : ℝ) (min a (x - ε)) ∪ Ioo (x - ε) (x + ε) ∪
        Ioc (max b (x + ε)) 1 ∧
      (1 : ℝ) ∈ Ico (-1 : ℝ) (min a (x - ε)) ∪ Ioo (x - ε) (x + ε) ∪ Ioc (max b (x + ε)) 1 :=
    ⟨Or.inl (Or.inl ⟨le_rfl, ha'⟩), Or.inr ⟨hb', le_rfl⟩⟩
  have hWx : x ∈ Ico (-1 : ℝ) (min a (x - ε)) ∪ Ioo (x - ε) (x + ε) ∪ Ioc (max b (x + ε)) 1 :=
    Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  have hE : IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) (x + ε) ∪ Ioc (max b (x + ε)) 1) :=
    isDiscLike_Ico_union_Ioc (by linarith) (le_max_right _ _) hb'
  have e1 := (coconeVal_mono (P := P) (hP := hP) (s := s) hW hU hWe h (by
    rintro z ((hz | hz) | hz)
    · exact haU ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
    · exact hεU hz
    · exact hbU ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩) hWx).symm
  have e2 := coconeVal_mono (P := P) (hP := hP) (s := s) hW hE hWe
    (neg_one_mem_Ico_union_Ioc (by linarith) hb') (by
      rintro z ((hz | hz) | hz)
      · exact Or.inl ⟨hz.1, by linarith [hz.2, min_le_right a (x - ε)]⟩
      · exact Or.inl ⟨by linarith [hz.1], hz.2⟩
      · exact Or.inr hz) hWx
  have e3 := coconeVal_congr (P := P) (hP := hP) (s := s) hE
    (neg_one_mem_Ico_union_Ioc (by linarith) hb') (x := x) (y := -1)
    (Or.inl ⟨hx1.le, by linarith⟩) (Or.inl ⟨le_rfl, by linarith⟩) (fun z hz => by
      rw [uIcc_of_ge hx1.le] at hz
      exact Or.inl ⟨hz.1, by linarith [hz.2]⟩)
  exact e1.trans (e2.trans (e3.trans (coconeVal_neg_one (by linarith) (le_max_right _ _) hb')))

variable (P hP) in
/-- On the disc-like open subsets of `[-1, 1]` that contain both end points, the one-point set
is the colimit of the sets of connected components. -/
def isColimitWhiskerComponentsCocone :
    IsColimit ((Disc.componentsCocone (Icc (-1 : ℝ) 1)).whisker P.ι) where
  desc s := ↾fun _ => coconeVal P hP s
    (isDiscLike_Ico_union_Ioc (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)) (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num))
    (x := -1) (Or.inl ⟨le_rfl, by norm_num⟩)
  fac s A := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact (coconeVal_eq (P := P) (hP := hP) (s := s) A.obj.down.2 ((hP _).1 A.property) x.2).symm
  uniq s m hm := by
    refine ConcreteCategory.hom_ext _ _ fun u => ?_
    exact ConcreteCategory.congr_hom (hm ⟨⟨⟨_, isDiscLike_Ico_union_Ioc (a := -1 / 2)
      (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)⟩⟩,
      (hP _).2 (neg_one_mem_Ico_union_Ioc (by norm_num) (by norm_num))⟩)
      (ConnectedComponents.mk ⟨-1, Or.inl ⟨le_rfl, by norm_num⟩⟩)

variable (P hP) in
include hP in
/-- The sets of connected components of the disc-like open subsets of `[-1, 1]` have a cocone
in the underlying ∞-category of sets, with the one-point set as its vertex, whose restriction
to the sets that contain both end points is a colimit cocone. -/
theorem exists_isColimitCocone_components :
    ∃ (h : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying TypeFam.proj : SSet.{1}))
      (x : (underlying TypeFam.proj : SSet.{1}) _⦋0⦌),
      ι₀ ≫ h ≫ (underlying TypeFam.proj).ι =
        nerveMap (Disc.single.{0} (Icc (-1 : ℝ) 1)) ≫ components (Icc (-1 : ℝ) 1) ∧
      ι₁ ≫ h = const x ∧ x.1 = nerveEquiv.symm (TypeFam.single.obj PUnit) ∧
      IsColimitCocone (nerveMap P.ι ▷ Δ[1] ≫ h) x := by
  refine ⟨nerveCocone (Disc.componentsCocone _) ≫ TypeFam.underlyingIso.hom,
    TypeFam.underlyingIso.hom.app _ (nerveEquiv.symm PUnit), ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, TypeFam.underlyingIso_hom_ι, ι₀_nerveCocone_assoc]
    exact congrArg nerveMap (Disc.single_comp_componentsFunctor _).symm
  · rw [ι₁_nerveCocone_assoc]
    exact const_comp _ _
  · exact ComposableArrows.ext₀ rfl
  · rw [← Category.assoc, whiskerRight_nerveMap_comp_nerveCocone]
    exact ((isColimitCocone_nerveCocone_iff _).2
      ⟨isColimitWhiskerComponentsCocone P hP⟩).comp_iso TypeFam.underlyingIso

end Bar

end IntervalOp

end FactorizationHomology
