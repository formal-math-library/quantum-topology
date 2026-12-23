/-
Families of points and semi-inert maps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Restriction
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.SectionKan.LowCospan
import Canon.Lemmas.InfinityCat.SectionKan.FinPtdCombinatorics
import Canon.Lemmas.InfinityCat.SectionKan.InertMaps
import Canon.Lemmas.InfinityCat.SectionKan.Steps

/-!
# Little cubes of dimension zero

A little cube of dimension zero is a point, and a rectilinear map between families of single
points is a semi-inert map of their index sets.  So the families of single points are the nerve
of the semi-inert maps of pointed finite sets, the inert maps giving coCartesian edges, and an
algebra over the cubes of dimension zero is determined by its restriction to this nerve (Lurie,
*Higher algebra*, Example 5.1.0.6: the little cubes of dimension zero form the operad `E₀`).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.pointFamilies`
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_pointFamilies`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_of_pointFamilies`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.SectionKan FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- There is one embedding of a point in a point. -/
instance subsingleton_emb1_point : Subsingleton (Emb1 (Sum.inl 1 : Piece 0) (Sum.inl 1)) :=
  ⟨fun _ _ => Emb1.ext
    (ContinuousMap.ext fun _ => Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Subtype.ext (Subsingleton.elim _ _)))
    (ContinuousMap.ext fun _ => Units.ext (Subsingleton.elim _ _))⟩

/-- The family of single points indexed by a pointed finite set. -/
abbrev pointFamily (a : FinPtd.{u}) : RectFam.{u} 0 :=
  RectFam.cubes fun _ : Fin a.card => 1

/-- A morphism of families of single points is determined by its map of index sets. -/
theorem hom_ext_pointFamily {a b : FinPtd.{u}} {f g : pointFamily a ⟶ pointFamily b}
    (h : (RectFam.index 0).map f = (RectFam.index 0).map g) : f = g := by
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  have hi : (f.1.1 i).index = (g.1.1 i).index := congrFun h i
  rcases hf : f.1.1 i with x | ⟨j, e⟩
  · rw [hf] at hi
    rcases hg : g.1.1 i with x' | ⟨j', e'⟩
    · rfl
    · rw [hg] at hi
      exact absurd (hi.symm : some j' = none) (Option.some_ne_none _)
  · rw [hf] at hi
    rcases hg : g.1.1 i with x' | ⟨j', e'⟩
    · rw [hg] at hi
      exact absurd (hi : some j = none) (Option.some_ne_none _)
    · rw [hg] at hi
      obtain rfl : j = j' := Option.some_injective _ hi
      exact congrArg (fun t => Sum.inr (⟨j, t⟩ : Σ j, Emb1 _ _))
        (subsingleton_emb1_point.elim e e')

/-- The map of index sets of a morphism of families of single points is semi-inert. -/
theorem isSemiInert_index {a b : FinPtd.{u}} (f : pointFamily a ⟶ pointFamily b) :
    FinPtd.semiInert (show a ⟶ b from (RectFam.index 0).map f) := by
  intro i i' h hne
  by_contra hii
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨e, he⟩ := FrFam.Hom.exists_slot f.1 (i := i) (j := j) hj
  obtain ⟨e', he'⟩ := FrFam.Hom.exists_slot f.1 (i := i') (j := j) (h.symm.trans hj)
  let p : Fin 1 × Cube 0 := (0, ⟨fun k => k.elim0, fun k => k.elim0⟩)
  obtain rfl := subsingleton_emb1_point.elim e e'
  exact Set.disjoint_left.1 (f.1.2 i i' j e e hii he he') ⟨p, rfl⟩ ⟨p, rfl⟩

/-- The morphism of families of single points of a semi-inert map. -/
def pointHom {a b : FinPtd.{u}} (f : a ⟶ b) (hf : FinPtd.semiInert f) :
    pointFamily a ⟶ pointFamily b :=
  ⟨⟨fun i => FrFam.Slot.ofOption (Y := (pointFamily b).1) (f i) fun _ => some (Emb1.id _),
    FrFam.Slot.isDisjoint_ofOption (X := (pointFamily a).1) (Y := (pointFamily b).1) _ _
      fun i i' _ _ _ hii h h' _ _ =>
        absurd (hf i i' (h.trans h'.symm) (h ▸ Option.some_ne_none _)) hii⟩,
    fun i => by
      change (FrFam.Slot.ofOption (Y := (pointFamily b).1) (f i) _).IsRect
      rcases f i with _ | j
      · exact trivial
      · exact IsRectPair.id 1⟩

/-- The map of index sets of the morphism of a semi-inert map is the map. -/
theorem index_pointHom {a b : FinPtd.{u}} (f : a ⟶ b) (hf : FinPtd.semiInert f) :
    (RectFam.index 0).map (pointHom f hf) = f :=
  funext fun _ => FrFam.Slot.index_ofOption _ _ fun _ _ => Option.some_ne_none _

/-- The families of single points as a functor of the semi-inert maps. -/
def pointFunctor : Sub FinPtd.semiInert.{u} ⥤ RectFam.{u} 0 where
  obj a := pointFamily ((subIncl _).obj a)
  map {_ b} f := pointHom ((subIncl _).map f) (f.hom.2.2 b.property)
  map_id a := hom_ext_pointFamily ((index_pointHom _ _).trans
    (((subIncl _).map_id a).trans
      ((RectFam.index 0).map_id (pointFamily ((subIncl _).obj a))).symm))
  map_comp {_ b c} f g := hom_ext_pointFamily ((index_pointHom _ _).trans
    (((subIncl _).map_comp f g).trans ((congrArg₂ (· ≫ ·)
      (index_pointHom ((subIncl _).map f) (f.hom.2.2 b.property))
      (index_pointHom ((subIncl _).map g) (g.hom.2.2 c.property))).symm.trans
        ((RectFam.index 0).map_comp _ _).symm)))

theorem pointFunctor_comp_index : pointFunctor.{u} ⋙ RectFam.index 0 = subIncl _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ b f =>
    (index_pointHom ((subIncl _).map f) (f.hom.2.2 b.property)).trans
      ((Category.id_comp _).trans (Category.comp_id ((subIncl _).map f))).symm

/-- The semi-inert maps as families of single points. -/
def pointFamilies : nerve (Sub FinPtd.semiInert.{u}) ⟶ (cubeFamilies.{u} 0 : SSet.{u}) :=
  nerveMap pointFunctor ≫ CoherentNerve.ofNerve (RectFam.{u} 0) ≫ RectFam.nerveIso.hom

/-- The families of single points lie over their index sets. -/
theorem pointFamilies_comp_proj :
    pointFamilies.{u} ≫ cubeFamilies.proj 0 = nerveMap (subIncl FinPtd.semiInert.{u}) := by
  rw [pointFamilies, Category.assoc, Category.assoc, RectFam.nerveIso_hom_comp_proj]
  ext d x
  exact (CoherentNerve.toNerveApp_ofOrderFunctor RectFam.isConstantOnEdges_index d.unop.len
    ((nerveMap pointFunctor).app d x)).trans
      (congrArg (fun G : Sub FinPtd.semiInert.{u} ⥤ FinPtd.{u} =>
        (x : ComposableArrows _ d.unop.len) ⋙ G) pointFunctor_comp_index)

/-- A family of unions of cubes all of whose members are single points is one. -/
theorem eq_pointFamily {a : RectFam.{u} 0} (h : ∀ i, a.1.piece i = Sum.inl 1) :
    a = pointFamily ((RectFam.index 0).obj a) := by
  obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes a
  obtain rfl : k = fun _ => 1 := funext fun i => Sum.inl.inj (h i)
  rfl

/-- The morphisms in a simplex of a diagram of families of unions of cubes have the index map of
the path without intermediate vertex. -/
theorem over_orderFunctor {J : Type} [LinearOrder J]
    (T : EnrichedFunctor SSet.{0} (SimplicialThickening J) (RectFam.{u} 0))
    {i j : J} (d : SimplexCategoryᵒᵖ)
    (σ : (SimplicialThickening.mk i ⟶[SSet] SimplicialThickening.mk j).obj d) (hij : i ≤ j) :
    CoherentNerve.Over (RectFam.index.{u} 0) (X := T.obj (.mk i)) (Y := T.obj (.mk j))
      ((RectFam.index 0).map ((CoherentNerve.underlying T).map
        (CoherentNerve.edgePath i j hij)))
      ((T.map (.mk i) (.mk j)).app d σ) := fun k => by
  let i' : SimplicialThickening J := .mk i
  let j' : SimplicialThickening J := .mk j
  have hv : (i' ⟶[SSet] j').map (SimplexCategory.const ⦋0⦌ d.unop k).op σ =
      SimplicialCategory.homEquiv' i' j' (σ.obj k) := ComposableArrows.ext₀ rfl
  have hn := (NatTrans.naturality_apply (T.map i' j')
    (SimplexCategory.const ⦋0⦌ d.unop k).op σ).symm.trans (congrArg ((T.map i' j').app _) hv)
  have hu := (congrArg (SimplicialCategory.homEquiv' (T.obj i') (T.obj j')).symm hn).trans
    (CoherentNerve.underlying_map T (σ.obj k)).symm
  refine (congrArg (RectFam.index.{u} 0).map hu).trans ?_
  exact (CoherentNerve.map_underlying_eq_of_hom RectFam.isConstantOnEdges_index T
    (p := CoherentNerve.edgePath i j hij) (q := σ.obj k) ⟨⟨⟨by
      rintro t (rfl | rfl)
      · exact (σ.obj k).left
      · exact (σ.obj k).right⟩⟩⟩).symm

/-- A simplex of families of single points is determined by its chain of index sets. -/
theorem eq_of_index {m : ℕ}
    {T T' : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (m + 1))))
      (RectFam.{u} 0)}
    (hT : ∀ i p, (T.obj i).1.piece p = Sum.inl 1) (hT' : ∀ i p, (T'.obj i).1.piece p = Sum.inl 1)
    (h : CoherentNerve.orderFunctor RectFam.isConstantOnEdges_index T =
      CoherentNerve.orderFunctor RectFam.isConstantOnEdges_index T') : T = T' := by
  have ho : T.obj = T'.obj := funext fun i => by
    rw [eq_pointFamily (hT i), eq_pointFamily (hT' i)]
    exact congrArg pointFamily (CategoryTheory.Functor.congr_obj h i.as)
  obtain ⟨o, M, h₁, h₂⟩ := T
  obtain ⟨o', M', h₁', h₂'⟩ := T'
  obtain rfl : o = o' := ho
  suffices hM : M = M' by subst hM; rfl
  refine funext fun ⟨i⟩ => funext fun ⟨j⟩ => ?_
  ext d σ
  refine (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun t => ?_)
  have hij : i ≤ j := SimplicialThickening.Path.le (σ.obj 0)
  have e₁ := (RectFam.over_index_iff _ _).1 (over_orderFunctor ⟨o, M, h₁, h₂⟩ d σ hij) t
  have e₂ := (RectFam.over_index_iff _ _).1 (over_orderFunctor ⟨o, M', h₁', h₂'⟩ d σ hij) t
  have key : ∀ (a b : RectFam.{u} 0) (_ : ∀ p, a.1.piece p = Sum.inl 1)
      (_ : ∀ p, b.1.piece p = Sum.inl 1) (f g : a ⟶ b),
      FrFam.Hom.index f.1 = FrFam.Hom.index g.1 → f = g := fun a b ha hb f g hfg => by
    obtain ⟨a, rfl⟩ : ∃ a', a = pointFamily a' := ⟨_, eq_pointFamily ha⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = pointFamily b' := ⟨_, eq_pointFamily hb⟩
    exact hom_ext_pointFamily hfg
  refine key _ _ (hT ⟨i⟩) (hT ⟨j⟩) _ _ (e₁.trans (Eq.trans ?_ e₂.symm))
  exact (CategoryTheory.Functor.congr_hom h (homOfLE hij)).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The families of single points, in the part of single cubes. -/
def toSinglePoints : nerve (Sub FinPtd.semiInert.{u}) ⟶ (singleCubes.{u} 0 : SSet.{u}) :=
  Subcomplex.lift pointFamilies (range_le_fullSubcomplex _ fun _ _ => rfl)

/-- The families of single points are the nerve of the semi-inert maps. -/
theorem isIso_toSinglePoints : IsIso toSinglePoints.{u} := by
  have : (subIncl FinPtd.semiInert.{u}).Faithful := ⟨fun h => ObjectProperty.hom_ext _
    (Stage.hom_ext h)⟩
  have hobj : Function.Injective (subIncl FinPtd.semiInert.{u}).obj := fun a b h =>
    ObjectProperty.FullSubcategory.ext (Stage.ext h (a.property.trans b.property.symm))
  have hbij : ∀ d, IsIso ((toSinglePoints.{u}).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun ⟨S, hS⟩ => ?_⟩
    · refine InfinityCat.nerveMap_app_injective (subIncl _) hobj d ?_
      have h' := congrArg (fun z => (cubeFamilies.proj 0).app d z) (congrArg Subtype.val h)
      exact ((congrArg (fun φ => φ.app d x) pointFamilies_comp_proj).symm.trans h').trans
        (congrArg (fun φ => φ.app d y) pointFamilies_comp_proj)
    · obtain ⟨T, rfl⟩ : ∃ T, RectFam.nerveIso.hom.app d T = S :=
        ⟨RectFam.nerveIso.inv.app d S, congrArg (fun f => f.app d S) RectFam.nerveIso.inv_hom_id⟩
      let T' : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))))
          (RectFam.{u} 0) := T
      have hT : ∀ i p, (T'.obj i).1.piece p = Sum.inl 1 := fun i =>
        hS (SimplexCategory.const ⦋0⦌ d.unop i.as.down)
      let c : ComposableArrows FinPtd.{u} d.unop.len :=
        CoherentNerve.toNerveApp RectFam.isConstantOnEdges_index _ T'
      have hc : ∀ {i j} (f : i ⟶ j), FinPtd.semiInert (c.map f) := fun {i j} f => by
        have key : ∀ (a b : RectFam.{u} 0) (_ : ∀ p, a.1.piece p = Sum.inl 1)
            (_ : ∀ p, b.1.piece p = Sum.inl 1) (g : a ⟶ b),
            FinPtd.semiInert ((RectFam.index 0).map g) := fun a b ha hb g => by
          obtain ⟨a, rfl⟩ : ∃ a', a = pointFamily a' := ⟨_, eq_pointFamily ha⟩
          obtain ⟨b, rfl⟩ : ∃ b', b = pointFamily b' := ⟨_, eq_pointFamily hb⟩
          exact isSemiInert_index g
        exact key _ _ (hT _) (hT _) _
      let x : ComposableArrows (Sub FinPtd.semiInert.{u}) d.unop.len :=
        { obj := fun i => toSub _ (c.obj i)
          map := fun f => ObjectProperty.homMk ⟨c.map f, le_rfl, fun _ => hc f⟩
          map_id := fun i => ObjectProperty.hom_ext _ (Stage.hom_ext (c.map_id i))
          map_comp := fun f g => ObjectProperty.hom_ext _ (Stage.hom_ext (c.map_comp f g)) }
      refine ⟨x, Subtype.ext ?_⟩
      refine congrArg (RectFam.nerveIso.hom.app d) (eq_of_index (fun i p => rfl) hT ?_)
      refine (CoherentNerve.orderFunctor_ofOrderFunctor RectFam.isConstantOnEdges_index _).trans ?_
      refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
      exact (index_pointHom (c.map ((CoherentNerve.down d.unop.len).map f)) (hc _)).trans
        ((Category.id_comp _).trans (Category.comp_id
          ((CoherentNerve.orderFunctor RectFam.isConstantOnEdges_index T').map f))).symm
  exact NatIso.isIso_of_isIso_app _

/-- The inert maps give coCartesian edges. -/
theorem isCoCartesianEdge_pointFamilies (e : (nerve (Sub FinPtd.semiInert.{u})) _⦋1⦌)
    (he : FinPtd.inertMaps (ComposableArrows.hom ((nerveMap (subIncl _)).app _ e))) :
    IsCoCartesianEdge (cubeFamilies.proj 0) (pointFamilies.app _ e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  choose σ hσ hu using (show ∀ j, ∃! i, (subIncl _).map f i = some j from he)
  have hσi : Function.Injective σ := fun j j' h => Option.some_injective _
    ((hσ j).symm.trans ((congrArg _ h).trans (hσ j')))
  let A := pointFamily.{u} ((subIncl _).obj a)
  let π : A ⟶ pointFamily ((subIncl _).obj b) :=
    ⟨FrFam.partProj A.1 hσi, FrFam.isRectilinear_partProj A.1 hσi A.2⟩
  let s : pointFamily ((subIncl _).obj b) ⟶ A :=
    ⟨FrFam.partIncl A.1 hσi, FrFam.isRectilinear_partIncl A.1 hσi A.2⟩
  have hπ : pointFunctor.map f = π := hom_ext_pointFamily
    ((index_pointHom ((subIncl _).map f) (f.hom.2.2 b.property)).trans
    (funext fun i => by
      by_cases hi : ∃ j, σ j = i
      · obtain ⟨j, rfl⟩ := hi
        exact (hσ j).trans (congrArg FrFam.Slot.index (FrFam.partProj_apply A.1 hσi j)).symm
      · refine Eq.trans ?_ (FrFam.index_partProj_eq_none hσi fun j hj => hi ⟨j, hj⟩).symm
        exact Option.eq_none_iff_forall_ne_some.2 fun j hj => hi ⟨j, (hu j i hj).symm⟩))
  have hval : (pointFamilies.app (op ⦋1⦌) (ComposableArrows.mk₁ f)).1 =
      (FrOp.ofNerve 0).app (op ⦋1⦌) (ComposableArrows.mk₁ π.1) := by
    rw [← RectFam.nerveMap_app_edge, ← hπ]
    refine congrArg (RectFam.nerveMap.app _) (congrArg ((CoherentNerve.ofNerve _).app _) ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hm := hval ▸ (pointFamilies.app (op ⦋1⦌) (ComposableArrows.mk₁ f)).2
  refine (congrArg (IsCoCartesianEdge (cubeFamilies.proj.{u} 0)) (Subtype.ext hval :
    pointFamilies.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ⟨_, hm⟩)).mpr ?_
  exact RectFam.isCoCartesianEdge_of_isStrictlyCoCartesian π
    (RectFam.isStrictlyCoCartesian_of_isExact_of_section π s
      (Subtype.ext (FrFam.partIncl_comp_partProj A.1 hσi)) (FrFam.isExact_partProj hσi)) hm

/-- **An algebra over the cubes of dimension zero is determined by its families of single
points.** -/
theorem areNaturallyEquivalentOver_of_pointFamilies {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) {F F' : (cubeFamilies.{u} 0 : SSet.{u}) ⟶ V}
    (hF : IsSymMonFunctor (cubeFamilies.proj 0) q F)
    (hF' : IsSymMonFunctor (cubeFamilies.proj 0) q F')
    (h : AreNaturallyEquivalentOver q (pointFamilies ≫ F) (pointFamilies ≫ F')) :
    AreNaturallyEquivalentOver q F F' := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨H, h₁, hs, hH⟩ := exists_split.{u} 0
  refine areNaturallyEquivalentOver_of_singleCubes hq hF hF' H h₁ hs (fun v => ?_) ?_
  · refine (congrArg (IsCoCartesianEdge _) ?_).mpr (hH v)
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (H.app _) (Prod.ext (congrArg
      (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (cubeFamilies.{u} 0 : SSet.{u}).map g.op v)
      (SimplexCategory.isTerminalZero.hom_ext _ _)) (SSet.stdSimplex.objEquiv.injective (by
      ext i; fin_cases i <;> rfl)))
  · have := isIso_toSinglePoints.{u}
    have e : inv toSinglePoints.{u} ≫ pointFamilies = (singleCubes 0).ι :=
      (IsIso.inv_comp_eq _).2 rfl
    have e₂ := h.precomp_of_quasicategory (inv toSinglePoints.{u})
    rwa [← Category.assoc, ← Category.assoc, e] at e₂

end FieldTheoryResults.DefectTriple

end
