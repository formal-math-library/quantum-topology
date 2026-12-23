/-
Limit cones on the surjections that forget a point.
-/
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.InfinityCat.CommutativeModules.PureExtension
import Canon.Lemmas.InfinityCat.KanExtension.OutsideExtension
import Canon.Lemmas.InfinityCat.SectionKan.LowCones
import Canon.Lemmas.InfinityCat.SectionKan.LowStart
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalTuples
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.BaseCones
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibreStages

/-!
# Limit cones on the surjections that forget a point

Let a map on a stage of a fibre keep the inert morphisms to single points.  Read on the
surjections that forget a point under a family with two points or more, it has a limit cone, and
the cones with coCartesian legs at the points are such cones: the surjections reflect onto the
projections to parts, and the values at parts are products over their points (Lurie, *Higher
algebra*, Lemma 3.1.3.4).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.LetterFibre.stageBase`, `belowBase`, `HasLowerLegs`, `HasPointLegs`.
* `LetterFibre.isColimitOver_killCone`, `LetterFibre.exists_killCone`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.KanExtension
open InfinityCat.Reflective InfinityCat.JoinChains

noncomputable section

namespace FieldTheoryResults.DefectTriple.LetterFibre

open SplitFamily

variable {S : Letters.{u}} {p : ℕ}

variable (S p) in
/-- The indices on a stage. -/
abbrev stageBase : nerve (Stage S p) ⟶ NFin.{u} :=
  nerveMap (ObjectProperty.ι _ ⋙ fibreIndex S)

variable (b : Stage S p)

/-- The base of the cones at a family. -/
abbrev belowBase : nerve (Join (StageBelow b) (Fin 1)) ⟶ NFin.{u}.op :=
  nerveMap (outsideCone (IsLower p) (op b)) ≫ dual (𝟭 _) (stageBase S p)

/-- The base at a leg. -/
theorem belowBase_edge (e : StageBelow b) :
    opObjEquiv ((belowBase b).app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1)))) =
      ComposableArrows.mk₁ ((fibreIndex S).map (arrow e)) := by
  refine (InfinityCat.LabelledSemiInert.dual_edge_comp _ _ e).trans ?_
  refine (nerveMap_app_mk₁ _ _).trans (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (fun φ => (fibreIndex S).map φ.unop.hom) (Category.comp_id e.hom)

/-- The base at an object under a family. -/
theorem belowBase_left (e : StageBelow b) :
    opObjEquiv ((belowBase b).app (op ⦋0⦌) (nerveEquiv.symm (Join.left e))) =
      NFin.pt (memberCount (target e)) :=
  ComposableArrows.ext₀ rfl

variable {b} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A map on the previous stage sends inert morphisms to single points to coCartesian edges. -/
def HasLowerLegs (q : V ⟶ NFin.{u})
    (g : (KanExtension.chainsIn (IsLower (S := S) p) : SSet.{u}) ⟶ V) : Prop :=
  ∀ ⦃a c : Stage S p⦄ (f : a ⟶ c) (h : ComposableArrows.mk₁ f ∈
      (KanExtension.chainsIn (IsLower (S := S) p)).obj (op ⦋1⦌)),
    IsInertHom f.hom → memberCount c.obj = 1 →
      IsCoCartesianEdge q (g.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ f, h⟩)

/-- A map on the previous stage, at an edge between objects under a family. -/
theorem belowGiven_edge (g : (KanExtension.chainsIn (IsLower (S := S) p) : SSet.{u}) ⟶ V)
    {e e' : StageBelow b} (k : e ⟶ e') :
    ∃ h, opObjEquiv ((belowGiven (op b) g).app (op ⦋1⦌) (ComposableArrows.mk₁ k)) =
      g.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ k.left.hom.unop, h⟩ := by
  have hmem : ComposableArrows.mk₁ k.left.hom.unop ∈
      (KanExtension.chainsIn (IsLower (S := S) p)).obj (op ⦋1⦌) := fun i => by
    fin_cases i
    exacts [e'.left.property, e.left.property]
  refine ⟨hmem, congrArg (g.app _) (Subtype.ext ?_)⟩
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (b)

/-- Another point than a given one. -/
theorem exists_not_eq (hb : 2 ≤ memberCount b.obj) (i : Pts b.obj) : ∃ j, ¬ j = i := by
  have : Nontrivial (Pts b.obj) :=
    Fintype.one_lt_card_iff_nontrivial.1 (lt_of_lt_of_eq hb (card_pts b.obj).symm)
  exact exists_ne i

/-- The projection to a point, among the surjections that forget one. -/
abbrev pointKill (hb : 2 ≤ memberCount b.obj) (i : Pts b.obj) : KillCat b :=
  ⟨partBelow b (· = i) (exists_not_eq b hb i), isKillPart_partBelow b _ _⟩

/-- The category of projections to parts. -/
abbrev PartCat : Type u :=
  (IsPartObj b).FullSubcategory

/-- The projections to points. -/
abbrev IsPointPart : ObjectProperty (PartCat b) :=
  fun e => ∃ i h, e.obj.obj = partBelow b (· = i) h

/-- The category of projections to points. -/
abbrev PointCat : Type u :=
  (IsPointPart b).FullSubcategory

/-- The cone on the surjections that forget a point, in the cone of all. -/
abbrev killCone : Join (KillCat b) (Fin 1) ⥤ Join (StageBelow b) (Fin 1) :=
  inclFull (IsKillPart b) 0

/-- The cone on the projections to points, in the cone of the surjections. -/
abbrev pointCone : Join (PointCat b) (Fin 1) ⥤ Join (KillCat b) (Fin 1) :=
  JoinChains.part 0 (IsPointPart b) ⋙ inclFull (IsPartObj b) 0

variable {b}

/-- The point of a projection to a point. -/
def pointOf (c : PointCat b) : Pts b.obj :=
  c.property.choose

/-- A projection to a point is that of its point. -/
theorem pointOf_spec (c : PointCat b) :
    ∃ h, c.obj.obj.obj = partBelow b (· = pointOf c) h :=
  c.property.choose_spec

/-- The lists of a projection to a point have its point alone. -/
theorem mem_fibreList_of_eq_partBelow {e : StageBelow b} {pr : Pts b.obj → Prop} {h}
    (he : e = partBelow b pr h) (i : Pts b.obj) :
    (∃ t, i ∈ fibreList (arrow e) t) ↔ pr i := by
  subst he
  refine ⟨fun ⟨t, ht⟩ => List.mem_singleton.1 ht ▸ (partEquiv b.obj pr t).2, fun hi =>
    ⟨(partEquiv b.obj pr).symm ⟨i, hi⟩, ?_⟩⟩
  change i ∈ [(partEquiv b.obj pr ((partEquiv b.obj pr).symm ⟨i, hi⟩)).1]
  rw [Equiv.apply_symm_apply]
  exact List.mem_singleton_self i

/-- A projection to a part is inert. -/
theorem isInertHom_of_isPartObj (e : PartCat b) : IsInertHom (arrow e.obj.obj) := by
  obtain ⟨pr, h, he⟩ := e.property
  rw [he]
  exact isInertHom_toPart b.obj pr

/-- There is at most one arrow between projections to parts. -/
theorem subsingleton_hom_partCat (e e' : PartCat b) : Subsingleton (e ⟶ e') := by
  refine ⟨fun k k' => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (belowHom_ext ?_))⟩
  obtain ⟨pr, h, he⟩ := e'.property
  have key : ∀ {f f' : target e'.obj.obj ⟶ target e.obj.obj},
      arrow e'.obj.obj ≫ f = arrow e'.obj.obj ≫ f' → f = f' := by
    rw [he]
    exact toPart_cancel
  exact key ((belowArrow_comm k.hom.hom).trans (belowArrow_comm k'.hom.hom).symm)

/-- A point of the smaller part lies in the bigger. -/
theorem mem_of_hom {e e' : StageBelow b} (k : e ⟶ e') {i : Pts b.obj}
    (h : ∃ t, i ∈ fibreList (arrow e) t) : ∃ t, i ∈ fibreList (arrow e') t := by
  obtain ⟨t, ht⟩ := h
  exact exists_mem_of_mem_comp _ _ (belowArrow_comm k ▸ ht :
    i ∈ fibreList (arrow e' ≫ belowArrow k) t)

/-- The projections to points form a discrete category. -/
theorem isDiscrete_pointCat : IsDiscrete (PointCat b) where
  subsingleton c c' := ⟨fun k k' => ObjectProperty.hom_ext _
    ((subsingleton_hom_partCat c.obj c'.obj).elim k.hom k'.hom)⟩
  eq_of_hom {c c'} k := by
    obtain ⟨h, hc⟩ := pointOf_spec c
    obtain ⟨h', hc'⟩ := pointOf_spec c'
    have e : pointOf c = pointOf c' := (mem_fibreList_of_eq_partBelow hc' _).1
      (mem_of_hom k.hom.hom.hom ((mem_fibreList_of_eq_partBelow hc _).2 rfl))
    refine ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext
      (ObjectProperty.FullSubcategory.ext (hc.trans (Eq.trans ?_ hc'.symm))))
    simp only [e]

/-- Each point has one projection. -/
theorem bijective_pointOf (hb : 2 ≤ memberCount b.obj) :
    Function.Bijective (pointOf (b := b)) := by
  refine ⟨fun c c' e => ?_, fun i => ?_⟩
  · obtain ⟨h, hc⟩ := pointOf_spec c
    obtain ⟨h', hc'⟩ := pointOf_spec c'
    refine ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext
      (ObjectProperty.FullSubcategory.ext (hc.trans (Eq.trans ?_ hc'.symm))))
    simp only [e]
  · let c : PointCat b :=
      ⟨⟨pointKill b hb i, (· = i), exists_not_eq b hb i, rfl⟩, i, exists_not_eq b hb i, rfl⟩
    obtain ⟨h, hc⟩ := pointOf_spec c
    refine ⟨c, ((mem_fibreList_of_eq_partBelow hc i).1
      ((mem_fibreList_of_eq_partBelow (e := c.obj.obj.obj) (pr := (· = i))
      (h := exists_not_eq b hb i) rfl i).2 rfl)).symm⟩

/-- The number of points of a projection to a point. -/
theorem memberCount_pointCat (c : PointCat b) : memberCount (target c.obj.obj.obj) = 1 := by
  obtain ⟨h, hc⟩ := pointOf_spec c
  rw [hc]
  exact memberCount_single b.obj (pointOf c)

/-- Morphisms that use one point each, one for each point, keep each member once. -/
theorem existsUnique_fibreIndex {K : Type*} {x : LetterFibre S} {y : K → LetterFibre S}
    (f : ∀ c, x ⟶ y c) (pt : K → Pts x) (hpt : Function.Bijective pt)
    (hf : ∀ c i, (∃ t, i ∈ fibreList (f c) t) ↔ i = pt c) (a : Fin (memberCount x)) :
    ∃! c, (fibreIndex S).map (f c) a ≠ none := by
  obtain ⟨i, rfl⟩ := (member x.1.family).surjective a
  obtain ⟨c, rfl⟩ := hpt.2 i
  exact ⟨c, (fibreIndex_map_ne_none_iff _ _).2 ((hf c _).2 rfl), fun c' hc' =>
    hpt.1 ((hf c' _).1 ((fibreIndex_map_ne_none_iff _ _).1 hc')).symm⟩

/-- A morphism after an inert one is inert when the composite is. -/
theorem isInertHom_of_comp {x y z : LetterFibre S} {f : x ⟶ y} {k : y ⟶ z} (hf : IsInertHom f)
    (hk : IsInertHom (f ≫ k)) : IsInertHom k := fun t => by
  choose ι hι using hf
  obtain ⟨i, hi⟩ := hk t
  rw [fibreList_comp, funext hι, ← List.map_eq_flatMap, List.map_eq_singleton_iff] at hi
  exact hi.imp fun _ h => h.1

/-- The legs at the points are coCartesian. -/
def HasPointLegs (q : V ⟶ NFin.{u}) (hb : 2 ≤ memberCount b.obj)
    (F : nerve (Join (KillCat b) (Fin 1)) ⟶ V.op) : Prop :=
  ∀ i, IsCoCartesianEdge q (opObjEquiv (F.app (op ⦋1⦌)
    (ComposableArrows.mk₁ (Join.edge (pointKill b hb i) (0 : Fin 1)))))

/-- A projection to a point is the chosen one. -/
theorem eq_pointKill (hb : 2 ≤ memberCount b.obj) (c : PointCat b) :
    c.obj.obj = pointKill b hb (pointOf c) :=
  ObjectProperty.FullSubcategory.ext (pointOf_spec c).choose_spec

/-- A leg in the cone on the projections to points. -/
theorem pointCone_edge (c : PointCat b) :
    (nerveMap (pointCone b)).app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) =
      ComposableArrows.mk₁ (Join.edge c.obj.obj (0 : Fin 1)) :=
  ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)

/-- The indices of the projections to points are inert. -/
theorem isInert_pointIndex (c : PointCat b) :
    FinPtd.IsInert ((fibreIndex S).map (arrow c.obj.obj.obj)) :=
  isInert_fibreIndex_map (isInertHom_of_isPartObj c.obj)

/-- They form a partition. -/
theorem existsUnique_pointIndex (hb : 2 ≤ memberCount b.obj) (a : Fin (memberCount b.obj)) :
    ∃! c : PointCat b, (fibreIndex S).map (arrow c.obj.obj.obj) a ≠ none :=
  existsUnique_fibreIndex (fun c : PointCat b => arrow c.obj.obj.obj) pointOf (bijective_pointOf hb)
    (fun c i => mem_fibreList_of_eq_partBelow (pointOf_spec c).choose_spec i) a

variable [IsSymmetricMonoidal q]
  (g : (KanExtension.chainsIn (IsLower (S := S) p) : SSet.{u}) ⟶ V)
  (hg : g ≫ q = (KanExtension.chainsIn (IsLower (S := S) p)).ι ≫ stageBase S p)
  (hgl : HasLowerLegs q g)

include hg hgl

/-- The values of a map on the previous stage at a part are products over its points. -/
theorem isColimitOver_at_part (hb : 2 ≤ memberCount b.obj) (w : PartCat b) :
    NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (cone (IsPointPart b) (ComposableArrows.mk₀ w)) ≫
        nerveMap (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ≫ belowGiven (op b) g) := by
  classical
  obtain ⟨pr, hpr, hw'⟩ := w.property
  let K := Below (IsPointPart b) ((ComposableArrows.mk₀ w).obj 0)
  let F : nerve (Join K (Fin 1)) ⟶ V.op :=
    nerveMap (cone (IsPointPart b) (ComposableArrows.mk₀ w)) ≫
      nerveMap (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ≫ belowGiven (op b) g
  -- the points of an object over the part
  have hmem : ∀ a : K, pr (pointOf a.left) := fun a =>
    (mem_fibreList_of_eq_partBelow hw' _).1 (mem_of_hom a.hom.hom.hom
      ((mem_fibreList_of_eq_partBelow (pointOf_spec a.left).choose_spec _).2 rfl))
  have hbase : F ≫ opFunctor.map q = nerveMap (cone (IsPointPart b) (ComposableArrows.mk₀ w)) ≫
      nerveMap (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ≫
        nerveMap (Join.inclLeft _ (Fin 1)) ≫ belowBase b := by
    simp only [F, Category.assoc]
    rw [belowGiven_comp (op b) hg]
    rfl
  have hapex : q.app _ (opObjEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1))))) =
      NFin.pt (memberCount (target w.obj.obj)) := by
    refine (congrArg (fun φ => opObjEquiv (φ.app (op ⦋0⦌)
      (nerveEquiv.symm (Join.right (0 : Fin 1))))) hbase).trans ?_
    exact ComposableArrows.ext₀ rfl
  by_cases h0 : ∃ i, pr i
  · have hinj : ∀ a a' : K, a.left = a'.left → a = a' := fun a a' h => by
      obtain ⟨l, r, k⟩ := a
      obtain ⟨l', r', k'⟩ := a'
      obtain rfl : l = l' := h
      obtain rfl : r = r' := Subsingleton.elim _ _
      obtain rfl : k = k' := (subsingleton_hom_partCat _ _).elim k k'
      rfl
    have hdisc := isDiscrete_pointCat (b := b)
    have : IsDiscrete K :=
      { subsingleton := fun a a' => ⟨fun k k' =>
          CostructuredArrow.hom_ext _ _ ((hdisc.subsingleton _ _).elim _ _)⟩
        eq_of_hom := fun {a a'} k => hinj a a' (hdisc.eq_of_hom k.left) }
    let f : ∀ a : K, target w.obj.obj ⟶ target a.left.obj.obj.obj :=
      fun a => belowArrow a.hom.hom.hom
    have hcomp : ∀ a : K, arrow w.obj.obj ≫ f a = arrow a.left.obj.obj.obj := fun a =>
      belowArrow_comm a.hom.hom.hom
    have hw₁ := isInertHom_of_isPartObj w
    have hex : ∀ a : K, ∃ t, pointOf a.left ∈ fibreList (arrow w.obj.obj) t := fun a =>
      (mem_fibreList_of_eq_partBelow hw' _).2 (hmem a)
    choose pt hpt using hex
    have hf : ∀ (a : K) (t : Pts (target w.obj.obj)),
        (∃ s, t ∈ fibreList (f a) s) ↔ t = pt a := by
      intro a t
      obtain ⟨i, hi⟩ := hw₁ t
      have hsing := mem_fibreList_of_eq_partBelow (pointOf_spec a.left).choose_spec
      refine ⟨fun ⟨s, hs⟩ => ?_, fun e => ?_⟩
      · have h' : i = pointOf a.left := (hsing i).1 ⟨s, by
          rw [← hcomp, fibreList_comp, List.mem_flatMap]
          exact ⟨t, hs, hi ▸ List.mem_singleton_self i⟩⟩
        exact eq_of_mem_fibreList _ (h' ▸ hi ▸ List.mem_singleton_self i) (hpt a)
      · obtain ⟨s, hs⟩ := (hsing (pointOf a.left)).2 rfl
        rw [← hcomp, fibreList_comp, List.mem_flatMap] at hs
        obtain ⟨t', ht', hs'⟩ := hs
        exact ⟨s, (e.trans (eq_of_mem_fibreList _ (hpt a) hs') : t = t') ▸ ht'⟩
    have hbij : Function.Bijective pt := by
      refine ⟨fun a a' e => hinj a a' ((bijective_pointOf hb).1 ?_), fun t => ?_⟩
      · obtain ⟨i, hi⟩ := hw₁ (pt a)
        exact (List.mem_singleton.1 (hi ▸ hpt a)).trans
          (List.mem_singleton.1 (hi ▸ (e ▸ hpt a') :)).symm
      · obtain ⟨i, hi⟩ := hw₁ t
        obtain ⟨c, rfl⟩ := (bijective_pointOf hb).2 i
        obtain ⟨h, hc⟩ := pointOf_spec c
        obtain ⟨k, hk⟩ : ∃ k, arrow w.obj.obj ≫ k = arrow c.obj.obj.obj := by
          rw [hw', hc]
          refine (existsUnique_fac_toPart (toPart b.obj (· = pointOf c)) fun j l hl => ?_).exists
          rw [(List.mem_singleton.1 hl).trans (partEquiv b.obj (· = pointOf c) j).2]
          exact (mem_fibreList_of_eq_partBelow hw' _).1 ⟨t, hi ▸ List.mem_singleton_self _⟩
        let a : K := CostructuredArrow.mk (Y := c)
          (ObjectProperty.homMk (ObjectProperty.homMk (belowHom k hk)))
        exact ⟨a, eq_of_mem_fibreList _ (hpt a) (hi ▸ List.mem_singleton_self _)⟩
    have hα : ∀ a : K, FinPtd.IsInert ((fibreIndex S).map (f a)) := fun a =>
      isInert_fibreIndex_map (isInertHom_of_comp hw₁ ((hcomp a).symm ▸
        isInertHom_of_isPartObj a.left.obj))
    have hedge : ∀ a : K, ∃ h,
        opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge a (0 : Fin 1)))) =
          g.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ a.hom.hom.hom.left.hom.unop, h⟩ := fun a => by
      obtain ⟨h, e⟩ := belowGiven_edge g a.hom.hom.hom
      refine ⟨h, Eq.trans (congrArg (fun x => opObjEquiv ((belowGiven (op b) g).app (op ⦋1⦌) x)) ?_)
        e⟩
      exact ComposableArrows.ext₁ rfl rfl
        ((congrArg (fun k => k.hom.hom) (Category.comp_id a.hom)).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm)
    refine NerveCone.isColimitOver_opFunctor_map_of_partition (hp := inferInstance)
      (k := fun a : K => memberCount (target a.left.obj.obj.obj))
      (α := fun a => (fibreIndex S).map (f a)) hα (existsUnique_fibreIndex f pt hbij hf) F hapex
      (fun a => ?_) fun a => ?_
    · obtain ⟨h, e⟩ := hedge a
      rw [e]
      refine (congrArg (fun φ => φ.app (op ⦋1⦌) ⟨_, h⟩) hg).trans ?_
      exact nerveMap_app_mk₁ _ _
    · obtain ⟨h, e⟩ := hedge a
      rw [e]
      exact hgl _ h (isInertHom_of_comp hw₁ ((hcomp a).symm ▸
        isInertHom_of_isPartObj a.left.obj)) (memberCount_pointCat a.left)
  · have : IsEmpty K := ⟨fun a => h0 ⟨_, hmem a⟩⟩
    refine NerveCone.isColimitOver_opFunctor_map_of_isEmpty F
      (IsSymmetricMonoidal.isFinalOver_of_app_eq_zero inferInstance
        (hapex.trans (congrArg NFin.pt ?_)))
    have : IsEmpty (Pts (target w.obj.obj)) := ⟨fun t => by
      obtain ⟨i, hi⟩ := isInertHom_of_isPartObj w t
      exact h0 ⟨i, (mem_fibreList_of_eq_partBelow hw' _).1 ⟨t, hi ▸ List.mem_singleton_self i⟩⟩⟩
    exact (card_pts _).symm.trans Fintype.card_eq_zero

/-- **A cone with coCartesian legs at the points is a limit cone.** -/
theorem isColimitOver_killCone (hb : 2 ≤ memberCount b.obj)
    (F : nerve (Join (KillCat b) (Fin 1)) ⟶ V.op)
    (hF : F ≫ opFunctor.map q = nerveMap (killCone b) ≫ belowBase b)
    (hD : nerveMap (Join.inclLeft _ (Fin 1)) ≫ F =
      nerveMap (ObjectProperty.ι _) ≫ belowGiven (op b) g)
    (hleg : HasPointLegs q hb F) :
    NerveCone.IsColimitOver (opFunctor.map q) F := by
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  have := isDiscrete_pointCat (b := b)
  refine isColimitOver_of_restrict (hasReflections_isPartObj b) ?_
  refine isColimitOver_of_restriction (P := IsPointPart b) _ (fun w _ => ?_) ?_
  · have e : nerveMap (Join.inclLeft (PartCat b) (Fin 1)) ≫
        nerveMap (inclFull (IsPartObj b) 0) ≫ F =
        nerveMap (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ≫ belowGiven (op b) g := by
      change nerveMap (ObjectProperty.ι (IsPartObj b)) ≫ nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = _
      rw [hD]
      rfl
    rw [e]
    exact isColimitOver_at_part g hg hgl hb w
  · refine NerveCone.isColimitOver_opFunctor_map_of_partition (hp := inferInstance)
      (k := fun c : PointCat b => memberCount (target c.obj.obj.obj))
      (α := fun c => (fibreIndex S).map (arrow c.obj.obj.obj)) isInert_pointIndex
      (existsUnique_pointIndex hb) _ ?_ (fun c => ?_) fun c => ?_
    · refine (congrArg (fun φ => opObjEquiv (φ.app (op ⦋0⦌)
        (nerveEquiv.symm (Join.right (0 : Fin 1)))))
        (congrArg (nerveMap (pointCone b) ≫ ·) hF)).trans ?_
      exact ComposableArrows.ext₀ rfl
    · refine (congrArg (fun y => q.app _ (opObjEquiv (F.app (op ⦋1⦌) y)))
        (pointCone_edge c)).trans ?_
      refine (congrArg (fun φ => opObjEquiv (φ.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge c.obj.obj (0 : Fin 1))))) hF).trans ?_
      refine Eq.trans ?_ (belowBase_edge b c.obj.obj.obj)
      exact congrArg (fun x => opObjEquiv ((belowBase b).app (op ⦋1⦌) x))
        (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _))
    · refine (congrArg (fun y => IsCoCartesianEdge q (opObjEquiv (F.app (op ⦋1⦌) y)))
        (pointCone_edge c)).mpr ?_
      rw [eq_pointKill hb c]
      exact hleg _

/-- **Every map on the previous stage has a limit cone with coCartesian legs at the points.** -/
theorem exists_killCone (hb : 2 ≤ memberCount b.obj) :
    ∃ F : nerve (Join (KillCat b) (Fin 1)) ⟶ V.op,
      F ≫ opFunctor.map q = nerveMap (killCone b) ≫ belowBase b ∧
      nerveMap (Join.inclLeft _ (Fin 1)) ≫ F =
        nerveMap (ObjectProperty.ι _) ≫ belowGiven (op b) g ∧
      HasPointLegs q hb F := by
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  have := isDiscrete_pointCat (b := b)
  let D := belowGiven (op b) g
  have hDq := belowGiven_comp (op b) hg
  let y : PointCat b → V _⦋0⦌ := fun c =>
    opObjEquiv (D.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj.obj))
  have hy : ∀ c, q.app _ (y c) = NFin.pt (memberCount (target c.obj.obj.obj)) := fun c =>
    (congrArg (fun φ => opObjEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj.obj))) hDq).trans
      ((belowBase_left b c.obj.obj.obj).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨x, hx, he⟩ := exists_coCartesian_edges_of_partition (hp := inferInstance)
    (k := fun c : PointCat b => memberCount (target c.obj.obj.obj))
    (α := fun c => (fibreIndex S).map (arrow c.obj.obj.obj)) isInert_pointIndex
    (existsUnique_pointIndex hb) y hy
  choose e hec heq using he
  obtain ⟨F₀, hF₀x, hF₀e⟩ := NerveCone.exists_of_edges fun c => opEdge (e c)
  let w := nerveMap (killCone b) ≫ belowBase b
  have hF₀p : F₀ ≫ opFunctor.map q = nerveMap (pointCone b) ≫ w := by
    refine NerveCone.hom_ext_of_edges (opObjEquiv.injective ?_) fun c => opObjEquiv.injective ?_
    · refine ((congrArg (fun a => q.app (op ⦋0⦌) (opObjEquiv a)) hF₀x).trans hx).trans ?_
      exact ComposableArrows.ext₀ rfl
    · refine ((congrArg (fun a => q.app (op ⦋1⦌) (opObjEquiv a)) (hF₀e c)).trans (heq c)).trans ?_
      refine Eq.trans ?_ (congrArg (fun a => opObjEquiv (w.app (op ⦋1⦌) a)) (pointCone_edge c)).symm
      refine (belowBase_edge b c.obj.obj.obj).symm.trans ?_
      exact congrArg (fun x => opObjEquiv ((belowBase b).app (op ⦋1⦌) x))
        (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _))
  have hF₀D : nerveMap (Join.inclLeft (PointCat b) (Fin 1)) ≫ F₀ =
      nerveMap (ObjectProperty.ι _) ≫ nerveMap (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ≫ D := by
    refine NerveCone.hom_ext_of_isDiscrete fun c => ?_
    refine Eq.trans ?_ ((opEdge (e c)).src_eq.trans (opObjEquiv.symm_apply_apply _))
    refine Eq.trans ?_ (congrArg (V.op.δ 1) (hF₀e c))
    refine Eq.trans (congrArg (F₀.app (op ⦋0⦌)) ?_) (δ_naturality_apply F₀ 1 _)
    exact ComposableArrows.ext₀ rfl
  have hF₀c : ∀ c, IsCoCartesianEdge q
      (opObjEquiv (F₀.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))))) := fun c =>
    (congrArg (fun a => IsCoCartesianEdge q (opObjEquiv a)) (hF₀e c)).mpr (hec c)
  have hF₀ : NerveCone.IsColimitOver (opFunctor.map q) F₀ :=
    NerveCone.isColimitOver_opFunctor_map_of_partition (hp := inferInstance)
      (k := fun c : PointCat b => memberCount (target c.obj.obj.obj))
      (α := fun c => (fibreIndex S).map (arrow c.obj.obj.obj)) isInert_pointIndex
      (existsUnique_pointIndex hb) _
      ((congrArg (fun a => q.app (op ⦋0⦌) (opObjEquiv a)) hF₀x).trans hx)
      (fun c => (congrArg (fun a => q.app (op ⦋1⦌) (opObjEquiv a)) (hF₀e c)).trans (heq c)) hF₀c
  obtain ⟨F₁, hF₁D, hF₁i, hF₁p, hF₁⟩ := KanExtension.exists_cone_extension
    (P := IsPointPart b) (q := opFunctor.map q)
    (nerveMap (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ≫ D) F₀
    (nerveMap (inclFull (IsPartObj b) 0) ≫ w) hF₀D
    (by rw [Category.assoc, hDq]; rfl) hF₀p fun w' _ => isColimitOver_at_part g hg hgl hb w'
  obtain ⟨F, hFi, hFD, hFp, -⟩ := exists_isColimitOver_extension (p := opFunctor.map q)
    (hasReflections_isPartObj b) F₁ (nerveMap (ObjectProperty.ι _) ≫ D) w hF₁p
    (by rw [Category.assoc, hDq]; rfl) hF₁D.symm (hF₁ hF₀)
  refine ⟨F, hFp, hFD, fun i => ?_⟩
  obtain ⟨c, rfl⟩ := (bijective_pointOf hb).2 i
  rw [← eq_pointKill hb c]
  have hc : nerveMap (pointCone b) ≫ F = F₀ := by
    rw [← hF₁i, ← hFi]
    rfl
  refine (congrArg (fun a => IsCoCartesianEdge q (opObjEquiv (F.app (op ⦋1⦌) a)))
    (pointCone_edge c)).mp ?_
  exact (congrArg (fun φ => IsCoCartesianEdge q (opObjEquiv
    (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))))) hc).mpr (hF₀c c)

end FieldTheoryResults.DefectTriple.LetterFibre

end
