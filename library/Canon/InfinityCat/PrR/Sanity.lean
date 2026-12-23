import Canon.InfinityCat.AccessibleFunctor.Sanity
import Canon.InfinityCat.CatInfty.Sanity
import Canon.InfinityCat.PreservesLimits.Sanity
import Canon.InfinityCat.PrL.Sanity
import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.FiniteChainPresentable

/-!
# Tests for the infinity-category of presentable infinity-categories and right adjoints

The vertices of `PrR` are the presentable infinity-categories, its edges are the accessible maps
that preserve small limits and two parallel maps are joined exactly by the invertible edges of
the infinity-category of maps.  In the setting of the source the two truth values are an object,
their constant map at truth is an edge of `PrR` and not of `PrL`, and their constant map at
falsity is an edge of `PrL` and not of `PrR`.

The inclusions of `PrL` and of `PrR` in `CatInfty` keep the infinity-category of a vertex and
the map of an edge, so their images are the presentable infinity-categories and, between these,
the edges of maps of the one and of the other kind; they are injective on simplices and neither
is surjective.
-/

namespace InfinityCat.PrRSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open SSet.FoundationsSanity (preservesSmallColimits_nerve_iff)

/-! ### Objects and edges -/

/-- The vertex of `PrR` given by a presentable infinity-category. -/
noncomputable def vertex (X : PresentableObjR.{w, u}) : PrR.{w, u} _⦋0⦌ :=
  (CoherentNerve.ofNerve _).app _ (nerveEquiv.symm X)

/-- The infinity-category that a vertex of `PrR` is. -/
noncomputable def carrierOf (v : PrR.{w, u} _⦋0⦌) : SSet.{u} :=
  (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : PresentableObjR.{w, u}).carrier

/-- The vertices of `PrR` are exactly the presentable infinity-categories. -/
theorem vertex_bijective : Function.Bijective (vertex.{w, u}) := by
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

/-- A quasicategory is the infinity-category of a vertex exactly when it is presentable. -/
theorem exists_carrierOf_eq_iff (C : SSet.{u}) [C.Quasicategory] :
    (∃ v : PrR.{w, u} _⦋0⦌, carrierOf v = C) ↔ IsPresentable.{w} C := by
  refine ⟨?_, fun h => ⟨vertex ⟨C, ‹_›, h⟩, rfl⟩⟩
  rintro ⟨v, rfl⟩
  exact (show PresentableObjR.{w, u} from EnrichedFunctor.obj v ⟨⟨0⟩⟩).2.2

/-- Non-example: the nerve of `ℕ` is the infinity-category of no vertex. -/
theorem not_exists_carrierOf_eq_nat : ¬ ∃ v : PrR.{1, 0} _⦋0⦌, carrierOf v = nerve ℕ :=
  fun h => PresentableCategorySanity.not_isPresentable_succ_nerve_nat
    ((exists_carrierOf_eq_iff (nerve ℕ)).1 h)

/-- Non-example in the setting of the source: the ordinals of the small universe, with all small
colimits and no small set of generators. -/
theorem not_exists_carrierOf_eq_ordinal :
    ¬ ∃ v : PrR.{0, 1} _⦋0⦌, carrierOf v = nerve Ordinal.{0} :=
  fun h => PresentableCategorySanity.not_isPresentable_nerve_ordinal
    ((exists_carrierOf_eq_iff (nerve Ordinal.{0})).1 h)

/-- The map of simplicial sets that an edge of `PrR` is. -/
noncomputable def mapOf (s : PrR.{w, u} _⦋1⦌) :
    (EnrichedFunctor.obj s ⟨⟨0⟩⟩ : PresentableObjR.{w, u}).carrier ⟶
      (EnrichedFunctor.obj s ⟨⟨1⟩⟩ : PresentableObjR.{w, u}).carrier :=
  ((CoherentNerve.underlying s).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).1

/-- The edge of `PrR` given by an accessible map that preserves small limits. -/
noncomputable def edge {X Y : PresentableObjR.{w, u}} (f : X ⟶ Y) :
    Edge (vertex X) (vertex Y) :=
  Edge.mk ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (PresentableObjR.{w, u})) (n := 0) 1
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (PresentableObjR.{w, u})) (n := 0) 0
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- The map of the edge of a map is that map. -/
theorem mapOf_edge {X Y : PresentableObjR.{w, u}} (f : X ⟶ Y) : mapOf (edge f).edge = f.1 := by
  have k := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (C := PresentableObjR.{w, u}) (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f)
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  exact congrArg Subtype.val k

/-- Characterisation: a map between presentable infinity-categories is that of an edge exactly
when it is accessible and preserves small limits. -/
theorem exists_edge_iff {X Y : PresentableObjR.{w, u}} (f : X.carrier ⟶ Y.carrier) :
    (∃ e : Edge (vertex X) (vertex Y), HEq (mapOf e.edge) f) ↔
      IsAccessibleFunctor.{w} f ∧ PreservesSmallLimits.{w} f := by
  refine ⟨?_, fun h => ⟨edge ⟨f, h⟩, heq_of_eq (mapOf_edge _)⟩⟩
  rintro ⟨e, hm⟩
  have hX : (EnrichedFunctor.obj e.edge ⟨⟨0⟩⟩ : PresentableObjR.{w, u}) = X :=
    congrArg (fun S : PrR.{w, u} _⦋0⦌ => EnrichedFunctor.obj S ⟨⟨0⟩⟩) e.src_eq
  have hY : (EnrichedFunctor.obj e.edge ⟨⟨1⟩⟩ : PresentableObjR.{w, u}) = Y :=
    congrArg (fun S : PrR.{w, u} _⦋0⦌ => EnrichedFunctor.obj S ⟨⟨0⟩⟩) e.tgt_eq
  have key : ∀ {X' Y' : PresentableObjR.{w, u}}, (EnrichedFunctor.obj e.edge ⟨⟨0⟩⟩ : _) = X' →
      (EnrichedFunctor.obj e.edge ⟨⟨1⟩⟩ : _) = Y' → ∀ f' : X'.carrier ⟶ Y'.carrier,
        HEq (mapOf e.edge) f' → IsRightMap.{w} f' := by
    rintro X' Y' rfl rfl f' hf
    rw [← eq_of_heq hf]
    exact ((CoherentNerve.underlying e.edge).map _).2
  exact key hX hY f hm

/-- The identity is the map of an edge. -/
theorem exists_edge_id (X : PresentableObjR.{w, u}) :
    ∃ e : Edge (vertex X) (vertex X), HEq (mapOf e.edge) (𝟙 X.carrier) :=
  (exists_edge_iff _).2 (isRightMap_id _)

/-- Every `1`-simplex of `PrR` is the edge of an accessible map that preserves small limits. -/
theorem exists_eq_edge (s : PrR.{w, u} _⦋1⦌) :
    ∃ (X Y : PresentableObjR.{w, u}) (f : X ⟶ Y), s = (edge f).edge :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ s⟩

/-! ### The two truth values, in the setting of the source -/

/-- The two truth values, as a large type. -/
abbrev Truth : Type 1 :=
  ULift.{1} Prop

/-- The nerve of the truth values is presentable relative to the first universe. -/
theorem isPresentable_truth : IsPresentable.{0} (nerve Truth) :=
  isPresentable_nerve_of_forall_exists_le
    (fun S => ⟨⟨∃ x ∈ S, x.down⟩, fun x hx h => ⟨x, hx, h⟩, fun b hb ⟨x, hx, h⟩ => hb hx h⟩)
    fun x S b ⟨y, hy⟩ hb hxb => by
      by_contra hne
      have hall : ∀ z ∈ S, ¬ x ≤ z := fun z hz hle => hne ⟨z, hz, hle⟩
      have hx : x.down := by
        by_contra hx
        exact hall y hy fun h => absurd h hx
      exact hb.2 (show (⟨False⟩ : Truth) ∈ upperBounds S from
        fun z hz h => hall z hz fun _ => h) (hxb hx)

/-- The truth values, as an object. -/
def truthObj : PresentableObjR.{0, 1} :=
  ⟨nerve Truth, inferInstance, isPresentable_truth⟩

/-- The constant endomap of the truth values at `t`. -/
noncomputable def constTruth (t : Prop) : truthObj.carrier ⟶ truthObj.carrier :=
  nerveMap (Monotone.functor (f := fun _ : Truth => ULift.up.{1} t) monotone_const)

/-- Example in the setting of the source: the constant map at truth is an edge of `PrR` and not
of `PrL`. -/
theorem exists_edge_constTrue :
    (∃ e : Edge (vertex truthObj) (vertex truthObj), HEq (mapOf e.edge) (constTruth True)) ∧
      ¬ PreservesSmallColimits.{0} (constTruth True) := by
  refine ⟨(exists_edge_iff _).2 ⟨?_, ?_⟩, fun h => ?_⟩
  · exact AccessibleFunctorSanity.isAccessibleFunctor_of_small (P := Truth) _
  · refine (PreservesLimitsSanity.preservesSmallLimits_nerve_iff (P := Truth) _).2
      fun s a _ _ => ⟨?_, fun b _ _ => trivial⟩
    rintro _ ⟨x, -, rfl⟩ _
    trivial
  · have h0 := (preservesSmallColimits_nerve_iff (P := Truth) (constTruth True)).1 h ∅ ⟨False⟩
      inferInstance ⟨fun _ hx => hx.elim, fun _ _ hx => hx.elim⟩
    rw [Set.image_empty] at h0
    exact h0.2 (show (⟨False⟩ : Truth) ∈ upperBounds ∅ from fun _ hx => hx.elim) trivial

/-- Non-example in the setting of the source: the constant map at falsity is cocontinuous and
not an edge of `PrR`, as it does not keep truth, the limit of the empty diagram. -/
theorem not_exists_edge_constFalse :
    (¬ ∃ e : Edge (vertex truthObj) (vertex truthObj), HEq (mapOf e.edge) (constTruth False)) ∧
      PreservesSmallColimits.{0} (constTruth False) := by
  refine ⟨fun he => ?_, (preservesSmallColimits_nerve_iff (P := Truth) _).2 fun s a _ _ =>
    ⟨by rintro _ ⟨x, -, rfl⟩ h; exact h.elim, fun b _ h => h.elim⟩⟩
  have h0 := (PreservesLimitsSanity.preservesSmallLimits_nerve_iff (P := Truth)
    (constTruth False)).1 ((exists_edge_iff _).1 he).2 ∅ ⟨True⟩ inferInstance
      ⟨fun _ hx => hx.elim, fun _ _ _ => trivial⟩
  rw [Set.image_empty] at h0
  exact h0.2 (show (⟨True⟩ : Truth) ∈ lowerBounds ∅ from fun _ hx => hx.elim) trivial

/-! ### Mapping spaces -/

/-- Two parallel maps are joined when they are the faces of a `2`-simplex whose third face is
the edge of an identity. -/
def AreJoined {X Y : PresentableObjR.{w, u}} (f g : X ⟶ Y) : Prop :=
  Nonempty (Edge.CompStruct (edge g) (edge (𝟙 Y)) (edge f))

/-- Characterisation of the mapping spaces: two maps are joined exactly when an invertible edge
of the infinity-category of maps goes from the one to the other. -/
theorem areJoined_iff {X Y : PresentableObjR.{w, u}} (f g : X ⟶ Y) :
    AreJoined f g ↔
      ∃ e : Edge (X := sHom X.carrier Y.carrier) (homEquiv' _ _ f.1) (homEquiv' _ _ g.1),
        IsInvertibleEdge e := by
  refine Iff.trans ⟨fun ⟨c⟩ => ⟨c.simplex, c.d₀, c.d₁, c.d₂⟩,
    fun ⟨s, h0, h1, h2⟩ => ⟨Edge.CompStruct.mk s h2 h0 h1⟩⟩
    ((CoherentNerve.exists_two_simplex_iff f g).trans ⟨?_, ?_⟩)
  · rintro ⟨⟨e, he⟩, h1, h0⟩
    exact ⟨Edge.mk e (congrArg Subtype.val h1) (congrArg Subtype.val h0),
      isInvertibleEdge_of_edge_eq (f := Edge.mk' e) rfl
        ((ClassifyingDiagramSanity.mem_core_obj_one_iff _ _).1 he.1)⟩
  · rintro ⟨e, he⟩
    refine ⟨Subtype.mk e.edge ⟨(ClassifyingDiagramSanity.mem_core_obj_one_iff _ _).2
      (isInvertibleEdge_of_edge_eq (f := e) rfl he), fun v => ?_⟩,
      Subtype.ext e.src_eq, Subtype.ext e.tgt_eq⟩
    change IsRightMap.{w} ((homEquiv' X.carrier Y.carrier).symm _)
    obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      have : v = ⦋0⦌.const ⦋1⦌ (v.toOrderHom 0) := SimplexCategory.eq_const_of_zero v
      rw [this]
      generalize v.toOrderHom 0 = i
      fin_cases i
      · left; ext j; fin_cases j; rfl
      · right; ext j; fin_cases j; rfl
    · exact Eq.mpr (congrArg IsRightMap.{w} ((congrArg (homEquiv' X.carrier Y.carrier).symm
        e.src_eq).trans (Equiv.symm_apply_apply _ _))) f.2
    · exact Eq.mpr (congrArg IsRightMap.{w} ((congrArg (homEquiv' X.carrier Y.carrier).symm
        e.tgt_eq).trans (Equiv.symm_apply_apply _ _))) g.2

/-- Two points, each under the other, as an object. -/
def twoObj : PresentableObjR.{w, u} :=
  ⟨nerve CatInftySanity.Two.{u}, inferInstance,
    haveI : Nonempty CatInftySanity.Two.{u} := ⟨.fst⟩
    PresentableCategorySanity.isPresentable_nerve_of_forall_le fun _ _ => trivial⟩

/-- Example: two different maps are joined, so `PrR` is not the nerve of a category. -/
theorem exists_areJoined_ne :
    ∃ f g : twoObj.{w, u} ⟶ twoObj.{w, u}, f ≠ g ∧ AreJoined f g := by
  have hall : ∀ F : nerve CatInftySanity.Two.{u} ⟶ nerve CatInftySanity.Two.{u},
      IsRightMap.{w} F := fun F =>
    ⟨(AccessibleFunctorSanity.isAccessibleFunctor_nerve_iff F).2 ⟨Cardinal.aleph0,
        Cardinal.isRegular_aleph0, fun _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩,
      (PreservesLimitsSanity.preservesSmallLimits_nerve_iff F).2 fun _ _ _ _ =>
        ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩
  obtain ⟨f, g, hne, h⟩ := CatInftySanity.exists_areJoined_ne.{u}
  obtain ⟨e, he⟩ := (CatInftySanity.areJoined_iff f g).1 h
  exact ⟨⟨f.hom, hall _⟩, ⟨g.hom, hall _⟩,
    fun h' => hne (ObjectProperty.hom_ext _ (congrArg Subtype.val h')),
    (areJoined_iff _ _).2 ⟨e, he⟩⟩

/-- Non-example: only the core is kept.  Endomaps of the nerve of a partial order that are
joined are equal, so the constant map at truth is not joined to the identity, though a natural
transformation goes from the identity to it. -/
theorem eq_of_areJoined_truth {f g : truthObj ⟶ truthObj} (h : AreJoined f g) : f = g := by
  obtain ⟨e, he⟩ := (areJoined_iff f g).1 h
  obtain ⟨H, hH⟩ := mapSimplex_surjective e.edge
  obtain ⟨F, F', α, rfl⟩ := exists_eq_nerveHomotopy (J := Truth) (D := Truth) H
  have hiso : IsIso α := (isInvertibleEdge_mapSimplex_nerveHomotopy_iff α).1
    (isInvertibleEdge_of_edge_eq hH.symm he)
  have hF : F = F' := CategoryTheory.Functor.ext
    (fun x => le_antisymm (leOfHom (α.app x)) (leOfHom (inv (α.app x))))
    (fun _ _ _ => Subsingleton.elim _ _)
  subst hF
  have hf := (δ_one_mapSimplex (nerveHomotopy α)).symm.trans ((congrArg _ hH).trans e.src_eq)
  have hg := (δ_zero_mapSimplex (nerveHomotopy α)).symm.trans ((congrArg _ hH).trans e.tgt_eq)
  rw [ι₀_nerveHomotopy] at hf
  rw [ι₁_nerveHomotopy] at hg
  exact Subtype.ext ((homEquiv' _ _).injective (hf.symm.trans hg))

/-! ### Inclusions in the infinity-category of infinity-categories -/

/-- The inclusion of `PrR` keeps the infinity-category of a vertex. -/
theorem obj_inclusion (v : PrR.{w, u} _⦋0⦌) :
    (CatInfty.obj (PrR.inclusion.app _ v)).obj = carrierOf v :=
  rfl

/-- The inclusion of `PrR` keeps the map of an edge. -/
theorem functor_inclusion {X Y : PresentableObjR.{w, u}} (f : X ⟶ Y) :
    (CatInfty.functor ((edge f).map PrR.inclusion)).hom = f.1 := by
  refine (congrArg InducedCategory.Hom.hom
    ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
  refine (CoherentNerve.underlying_comp_map (edge f).edge PresentableObjR.forget _).trans ?_
  exact (CoherentNerve.underlying_map _ _).trans
    ((homEquiv' X.carrier Y.carrier).symm_apply_eq.2 (congrArg (homEquiv' _ _) (mapOf_edge f)))

/-- The inclusion of `PrR` is injective on simplices. -/
theorem inclusion_injective (n : ℕ) :
    Function.Injective (PrR.inclusion.{w, u}.app (op ⦋n⦌)) := by
  intro S T h
  replace h : EnrichedFunctor.comp SSet S PresentableObjR.forget =
      EnrichedFunctor.comp SSet T PresentableObjR.forget := h
  have hobj := congrArg EnrichedFunctor.obj h
  have ho : S.obj = T.obj := funext fun x => Subtype.ext
    (congrArg ObjectProperty.FullSubcategory.obj (congrFun hobj x))
  obtain ⟨So, Sm, _, _⟩ := S
  obtain ⟨To, Tm, _, _⟩ := T
  obtain rfl : So = To := ho
  have hm : (fun x y => Sm x y ≫ Subcomplex.homOfLE inf_le_left) =
      fun x y => Tm x y ≫ Subcomplex.homOfLE inf_le_left := by
    injection h with _ h₂
  congr
  funext x y
  refine SSet.hom_ext fun Δ => ?_
  ext σ
  have h' := congrArg Subtype.val (ConcreteCategory.congr_hom
    (congr_app (congrFun (congrFun hm x) y) Δ) σ)
  exact Subtype.ext h'

/-- The inclusion of `PrL` keeps the infinity-category of a vertex. -/
theorem obj_inclusion_prL (X : PresentableObj.{w, u}) :
    (CatInfty.obj (PrL.inclusion.app _ (PrLSanity.vertex X))).obj = X.carrier :=
  rfl

/-- The inclusion of `PrL` keeps the infinity-category of every vertex, with all its edges. -/
theorem carrier_inclusion_prL (v : PrL.{w, u} _⦋0⦌) :
    (CatInfty.obj (PrL.inclusion.app _ v)).obj =
      (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : PresentableObj.{w, u}).carrier :=
  rfl

/-- The inclusion of `PrL` keeps the map of an edge. -/
theorem functor_inclusion_prL {X Y : PresentableObj.{w, u}} (f : X ⟶ Y) :
    (CatInfty.functor ((Edge.mk (PrLSanity.edge f) (PrLSanity.δ_one_edge f)
      (PrLSanity.δ_zero_edge f)).map PrL.inclusion)).hom = f.1 := by
  refine (congrArg InducedCategory.Hom.hom
    ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
  refine (CoherentNerve.underlying_comp_map (PrLSanity.edge f) PresentableObj.forget _).trans ?_
  have k := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (C := PresentableObj.{w, u}) (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f)
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  exact (CoherentNerve.underlying_map _ _).trans
    ((homEquiv' X.carrier Y.carrier).symm_apply_eq.2
      (congrArg (homEquiv' _ _) (congrArg Subtype.val k)))

/-- The inclusion of `PrL` is injective on simplices. -/
theorem inclusion_prL_injective (n : ℕ) :
    Function.Injective (PrL.inclusion.{w, u}.app (op ⦋n⦌)) := by
  intro S T h
  replace h : EnrichedFunctor.comp SSet S PresentableObj.forget =
      EnrichedFunctor.comp SSet T PresentableObj.forget := h
  have hobj := congrArg EnrichedFunctor.obj h
  have ho : S.obj = T.obj := funext fun x => Subtype.ext
    (congrArg ObjectProperty.FullSubcategory.obj (congrFun hobj x))
  obtain ⟨So, Sm, _, _⟩ := S
  obtain ⟨To, Tm, _, _⟩ := T
  obtain rfl : So = To := ho
  have hm : (fun x y => Sm x y ≫ Subcomplex.homOfLE inf_le_left) =
      fun x y => Tm x y ≫ Subcomplex.homOfLE inf_le_left := by
    injection h with _ h₂
  congr
  funext x y
  refine SSet.hom_ext fun Δ => ?_
  ext σ
  have h' := congrArg Subtype.val (ConcreteCategory.congr_hom
    (congr_app (congrFun (congrFun hm x) y) Δ) σ)
  exact Subtype.ext h'

/-- Neither inclusion is surjective: the nerve of `ℕ` is no presentable infinity-category. -/
theorem not_surjective_inclusion :
    ¬ Function.Surjective (PrR.inclusion.{1, 0}.app (op ⦋0⦌)) ∧
      ¬ Function.Surjective (PrL.inclusion.{1, 0}.app (op ⦋0⦌)) := by
  obtain ⟨C, hC⟩ := (CatInftySanity.exists_obj_eq_iff (nerve ℕ)).2 inferInstance
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨v, rfl⟩ := h C
  · exact not_exists_carrierOf_eq_nat ⟨v, hC⟩
  · exact PrLSanity.not_exists_carrierOf_eq_nat ⟨v, hC⟩

end InfinityCat.PrRSanity
