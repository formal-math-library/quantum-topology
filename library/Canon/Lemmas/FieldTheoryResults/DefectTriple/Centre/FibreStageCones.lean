/-
Limit cones on the previous stage under a family.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibreAbsorption
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibreKillCones

/-!
# Limit cones on the previous stage

A map on a stage that keeps the inert morphisms to single points is, on the next stage, right Kan
extended: the arrows under a family reflect onto the surjections that forget a point or keep two,
and on those the map is extended from the ones that forget a point, as its value at a family with
two points or more is the product over its points (Lurie, *Higher algebra*, Lemma 3.1.3.4).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.LetterFibre.killUnder`: the kill category of a good object.
* `LetterFibre.HasStageLegs`, `isColimitOver_stageCone`, `exists_stageCone`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.KanExtension
open InfinityCat.Reflective InfinityCat.JoinChains

noncomputable section

namespace FieldTheoryResults.DefectTriple.LetterFibre

variable {S : Letters.{u}} {p : ℕ}

/-- The category of surjections that forget a point or keep two. -/
abbrev GoodCat (b : Stage S p) : Type u :=
  (IsGoodPart b).FullSubcategory

/-- Those that forget a point. -/
abbrev IsKillGood (b : Stage S p) : ObjectProperty (GoodCat b) :=
  fun e => Kills (arrow e.obj)

/-- A map read along three functors is read along their composite. -/
theorem nerveMap_comp₃_assoc {C₀ C₁ C₂ C₃ : Type u} [Category.{0} C₀] [Category.{0} C₁]
    [Category.{0} C₂] [Category.{0} C₃] (A : C₀ ⥤ C₁) (B : C₁ ⥤ C₂) (C : C₂ ⥤ C₃) {X : SSet.{u}}
    (φ : nerve C₃ ⟶ X) :
    nerveMap A ≫ nerveMap B ≫ nerveMap C ≫ φ = nerveMap (A ⋙ B ⋙ C) ≫ φ :=
  rfl

/-- A map read along two functors is read along their composite. -/
theorem nerveMap_comp₂_assoc {C₀ C₁ C₂ : Type u} [Category.{0} C₀] [Category.{0} C₁]
    [Category.{0} C₂] (A : C₀ ⥤ C₁) (B : C₁ ⥤ C₂) {X : SSet.{u}} (φ : nerve C₂ ⟶ X) :
    nerveMap A ≫ nerveMap B ≫ φ = nerveMap (A ⋙ B) ≫ φ :=
  rfl

variable {b : Stage S p}

/-- A good object, as a family of the stage. -/
abbrev goodTarget (w : GoodCat b) : Stage S p :=
  w.obj.left.obj.unop

/-- A good object that forgets nothing has two points or more. -/
theorem two_le_goodTarget (w : GoodCat b) (hw : ¬ IsKillGood b w) :
    2 ≤ memberCount (goodTarget w).obj :=
  w.property.2.resolve_left hw

/-- A surjection after a surjection, when the composite is one. -/
theorem isSurjHom_of_comp {x y z : LetterFibre S} {f : x ⟶ y} {k : y ⟶ z}
    (h : IsSurjHom (f ≫ k)) : IsSurjHom k := fun t h0 => h t (by
  rw [fibreList_comp, h0, List.flatMap_nil])

/-- Surjections compose. -/
theorem IsSurjHom.comp {x y z : LetterFibre S} {f : x ⟶ y} {k : y ⟶ z} (hf : IsSurjHom f)
    (hk : IsSurjHom k) : IsSurjHom (f ≫ k) := fun t => by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (hk t)
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (hf r)
  refine List.ne_nil_of_mem (a := i) ?_
  rw [fibreList_comp, List.mem_flatMap]
  exact ⟨r, hr, hi⟩

/-- After a surjection, forgetting a point forgets one. -/
theorem kills_comp_of_isSurjHom {x y z : LetterFibre S} {f : x ⟶ y} {k : y ⟶ z}
    (hf : IsSurjHom f) (hk : Kills k) : Kills (f ≫ k) := by
  obtain ⟨r, hr⟩ := hk
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (hf r)
  refine ⟨i, fun t ht => ?_⟩
  rw [fibreList_comp, List.mem_flatMap] at ht
  obtain ⟨r', hr', hir'⟩ := ht
  exact hr t (eq_of_mem_fibreList f hir' hi ▸ hr')

/-- A composite forgets a point when one of the morphisms does. -/
theorem kills_of_comp {x y z : LetterFibre S} {f : x ⟶ y} {k : y ⟶ z} (hf : ¬ Kills f)
    (h : Kills (f ≫ k)) : Kills k := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨r, hr⟩ : ∃ r, i ∈ fibreList f r := by
    by_contra hno
    exact hf ⟨i, fun r hr => hno ⟨r, hr⟩⟩
  refine ⟨r, fun t ht => hi t ?_⟩
  rw [fibreList_comp, List.mem_flatMap]
  exact ⟨r, ht, hr⟩

/-- A surjection that forgets a point, after a good object. -/
def underObj (w : GoodCat b) (k : KillCat (goodTarget w)) : (IsKillGood b).FullSubcategory :=
  ⟨⟨mkBelow b (target_mem k.obj) (arrow w.obj ≫ arrow k.obj),
    w.property.1.comp k.property.1,
    Or.inl (kills_comp_of_isSurjHom w.property.1 k.property.2)⟩,
    kills_comp_of_isSurjHom w.property.1 k.property.2⟩

/-- Its arrow to the good object. -/
def underArrow (w : GoodCat b) (k : KillCat (goodTarget w)) :
    (underObj w k).obj ⟶ w :=
  ObjectProperty.homMk (belowHom (e := (underObj w k).obj.obj) (e' := w.obj) (arrow k.obj) rfl)

/-- An arrow between surjections that forget a point, after a good object. -/
def underMap (w : GoodCat b) {k k' : KillCat (goodTarget w)} (φ : k ⟶ k') :
    underObj w k ⟶ underObj w k' :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (belowHom (e := (underObj w k).obj.obj) (e' := (underObj w k').obj.obj)
      (belowArrow (e := k.obj) (e' := k'.obj) φ.hom)
      ((Category.assoc _ _ _).trans
        (congrArg (arrow w.obj ≫ ·) (belowArrow_comm (e := k.obj) (e' := k'.obj) φ.hom)))))

/-- The surjections that forget a point out of a good object, under the family. -/
def killUnder (w : GoodCat b) :
    KillCat (goodTarget w) ⥤ Below (IsKillGood b) ((ComposableArrows.mk₀ w).obj 0) where
  obj k := CostructuredArrow.mk (S := ObjectProperty.ι (IsKillGood b)) (Y := underObj w k)
    (underArrow w k)
  map {k k'} φ := CostructuredArrow.homMk (underMap w φ)
    (ObjectProperty.hom_ext _ (belowHom_ext
      (belowArrow_comm (e := k.obj) (e' := k'.obj) φ.hom)))
  map_id _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (belowHom_ext rfl)))
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (belowHom_ext rfl)))

instance killUnder_faithful (w : GoodCat b) : (killUnder w).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (belowHom_ext
    (congrArg (fun m => belowArrow m.left.hom.hom) h))

instance killUnder_full (w : GoodCat b) : (killUnder w).Full where
  map_surjective {k k'} m := by
    refine ⟨ObjectProperty.homMk (belowHom (e := k.obj) (e' := k'.obj)
      (belowArrow (e := (underObj w k).obj.obj) (e' := (underObj w k').obj.obj)
        m.left.hom.hom) ?_), ?_⟩
    · exact congrArg (fun a => belowArrow a.hom) (CostructuredArrow.w m)
    · exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
        (belowHom_ext rfl)))

/-- An object under a family is made of its arrow. -/
theorem mkBelow_arrow (e : StageBelow b) (g : b.obj ⟶ target e) (h : g = arrow e) :
    mkBelow b (target_mem e) g = e := by
  subst h
  obtain ⟨⟨y, hy⟩, ⟨⟨⟩⟩, f⟩ := e
  rfl

/-- An arrow to a good object from the composite with a surjection is the canonical one. -/
theorem killUnder_obj_eq (w : GoodCat b) (k₀ : KillCat (goodTarget w))
    {a : (IsKillGood b).FullSubcategory} (hl : underObj w k₀ = a) (k : a.obj ⟶ w)
    (hk : HEq (belowArrow (e := a.obj.obj) (e' := w.obj) k.hom) (arrow k₀.obj)) :
    (killUnder w).obj k₀ = CostructuredArrow.mk (S := ObjectProperty.ι (IsKillGood b)) k := by
  subst hl
  obtain rfl : k = underArrow w k₀ := ObjectProperty.hom_ext _ (belowHom_ext (eq_of_heq hk))
  rfl

/-- Every good object over one that forgets nothing is one of these. -/
theorem bijective_killUnder (w : GoodCat b) (hw : ¬ IsKillGood b w) :
    Function.Bijective (killUnder w).obj := by
  refine ⟨fun k k' h => ?_, fun a => ?_⟩
  · obtain ⟨⟨⟨y, hy⟩, ⟨⟨⟩⟩, f⟩, hk⟩ := k
    obtain ⟨⟨⟨y', hy'⟩, ⟨⟨⟩⟩, f'⟩, hk'⟩ := k'
    obtain rfl : y = y' := congrArg (fun c => c.left.obj.obj.left.obj) h
    obtain rfl : f = f' := by
      have := congr_arg_heq (fun c => belowArrow c.hom.hom) h
      exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (eq_of_heq this))
    rfl
  · obtain ⟨a, ⟨⟨⟩⟩, k⟩ := a
    let k₁ := belowArrow (e := a.obj.obj) (e' := w.obj) k.hom
    have e : arrow w.obj ≫ k₁ = arrow a.obj.obj := belowArrow_comm k.hom
    let k₀ : KillCat (goodTarget w) := ⟨mkBelow (goodTarget w) (target_mem a.obj.obj) k₁,
      isSurjHom_of_comp (f := arrow w.obj) (k := k₁) (e.symm ▸ a.obj.property.1),
      kills_of_comp hw (k := k₁) (e.symm ▸ a.property)⟩
    refine ⟨k₀, killUnder_obj_eq w k₀ ?_ k HEq.rfl⟩
    refine ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext ?_)
    exact mkBelow_arrow a.obj.obj _ e

/-- The cone at a good object, in the cone of the family. -/
abbrev killUnderCone (w : GoodCat b) : Join (KillCat (goodTarget w)) (Fin 1) ⥤ StageBelow b :=
  Join.mapPair (killUnder w) (𝟭 (Fin 1)) ⋙ cone (IsKillGood b) (ComposableArrows.mk₀ w) ⋙
    ObjectProperty.ι _

/-- It is the cone of the good object among the families of the stage. -/
theorem killUnderCone_comp (w : GoodCat b) :
    killUnderCone w ⋙ Join.inclLeft _ (Fin 1) ⋙ outsideCone (IsLower p) (op b) =
      killCone (goodTarget w) ⋙ outsideCone (IsLower p) (op (goodTarget w)) := by
  refine CategoryTheory.Functor.hext (fun x => ?_) fun x y f => ?_
  · rcases x with a | a <;> rfl
  · cases f with
    | left a a' g => rfl
    | right a a' g =>
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : a' = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      rfl
    | edge a c =>
      obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine heq_of_eq ?_
      change (((killUnder w).obj a).hom ≫ 𝟙 _).hom.left.hom = a.obj.hom ≫ 𝟙 _
      rw [Category.comp_id]
      exact (Category.comp_id _).symm

/-- A leg of the cone on the surjections that forget a point, among all. -/
theorem killCone_edge (e : KillCat b) :
    (nerveMap (killCone b)).app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1))) =
      ComposableArrows.mk₁ (Join.edge e.obj (0 : Fin 1)) :=
  ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The legs of a cone at the points are coCartesian. -/
def HasStageLegs (q : V ⟶ NFin.{u}) (hb : 2 ≤ memberCount b.obj)
    (F : nerve (Join (StageBelow b) (Fin 1)) ⟶ V.op) : Prop :=
  ∀ i, IsCoCartesianEdge q (opObjEquiv (F.app (op ⦋1⦌)
    (ComposableArrows.mk₁ (Join.edge (pointKill b hb i).obj (0 : Fin 1)))))

/-- The good objects that forget a point are the surjections that forget a point. -/
def goodKill (b : Stage S p) : (IsKillGood b).FullSubcategory ⥤ KillCat b where
  obj e := ⟨e.obj.obj, e.obj.property.1, e.property⟩
  map φ := ObjectProperty.homMk φ.hom.hom

/-- The converse. -/
def killGood (b : Stage S p) : KillCat b ⥤ (IsKillGood b).FullSubcategory where
  obj e := ⟨⟨e.obj, e.property.1, Or.inl e.property.2⟩, e.property.2⟩
  map φ := ObjectProperty.homMk (ObjectProperty.homMk φ.hom)

/-- The cones on them agree. -/
theorem goodKillCone (b : Stage S p) :
    JoinChains.part 0 (IsKillGood b) ⋙ inclFull (IsGoodPart b) 0 =
      Join.mapPair (goodKill b) (𝟭 (Fin 1)) ⋙ killCone b := by
  refine CategoryTheory.Functor.hext (fun x => ?_) fun x y f => ?_
  · rcases x with a | a <;> rfl
  · cases f <;> rfl

variable [IsSymmetricMonoidal q]
  (g : (KanExtension.chainsIn (IsLower (S := S) p) : SSet.{u}) ⟶ V)
  (hg : g ≫ q = (KanExtension.chainsIn (IsLower (S := S) p)).ι ≫ stageBase S p)
  (hgl : HasLowerLegs q g)

include hg hgl

/-- The values of a map on the previous stage at a good object are limits. -/
theorem isColimitOver_at_good (w : GoodCat b) (hw : ¬ IsKillGood b w) :
    NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (cone (IsKillGood b) (ComposableArrows.mk₀ w)) ≫
        nerveMap (ObjectProperty.ι _) ≫ belowGiven (op b) g) := by
  refine (NerveCone.isColimitOver_comp_iff (killUnder w) (bijective_killUnder w hw)).1 ?_
  have hy := two_le_goodTarget w hw
  rw [nerveMap_comp₃_assoc]
  let A := killUnderCone w
  refine isColimitOver_killCone g hg hgl hy (nerveMap A ≫ belowGiven (op b) g) ?_ ?_ fun i => ?_
  · rw [Category.assoc, belowGiven_comp (op b) hg, nerveMap_comp₂_assoc,
      nerveMap_comp₂_assoc (killCone (goodTarget w)), killUnderCone_comp w]
  · ext d x
    refine congrArg opObjEquiv.symm (congrArg (g.app d) (Subtype.ext ?_))
    exact congrArg (fun Φ => reversedChain (𝟭 _) ((x : ComposableArrows _ d.unop.len) ⋙ Φ))
      (congrArg (Join.inclLeft _ (Fin 1) ⋙ ·) (killUnderCone_comp w))
  · obtain ⟨h, e⟩ := belowGiven_edge g (A.map (Join.edge (pointKill _ hy i) (0 : Fin 1)))
    rw [NatTrans.comp_app]
    refine (congrArg (fun z => IsCoCartesianEdge q (opObjEquiv ((belowGiven (op b) g).app _ z)))
      (nerveMap_app_mk₁ A _)).mpr ?_
    rw [e]
    refine hgl _ h ?_ (memberCount_single (goodTarget w).obj i)
    have e' : belowArrow (A.map (Join.edge (pointKill _ hy i) (0 : Fin 1))) =
        toPart (goodTarget w).obj (· = i) :=
      congrArg (fun φ => belowArrow φ.hom) (Category.comp_id
        ((killUnder w).obj (pointKill _ hy i)).hom)
    show IsInertHom (belowArrow (A.map (Join.edge (pointKill _ hy i) (0 : Fin 1))))
    rw [e']
    exact isInertHom_toPart _ _

/-- **A cone with coCartesian legs at the points is a limit cone.** -/
theorem isColimitOver_stageCone (hb : 2 ≤ memberCount b.obj)
    (F : nerve (Join (StageBelow b) (Fin 1)) ⟶ V.op)
    (hF : F ≫ opFunctor.map q = belowBase b)
    (hD : nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = belowGiven (op b) g)
    (hleg : HasStageLegs q hb F) :
    NerveCone.IsColimitOver (opFunctor.map q) F := by
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  refine isColimitOver_of_restrict (hasReflections_isGoodPart b hb) ?_
  refine isColimitOver_of_restriction (P := IsKillGood b) _ (fun w hw => ?_) ?_
  · have e : nerveMap (Join.inclLeft (GoodCat b) (Fin 1)) ≫
        nerveMap (inclFull (IsGoodPart b) 0) ≫ F =
        nerveMap (ObjectProperty.ι _) ≫ belowGiven (op b) g := by
      change nerveMap (ObjectProperty.ι (IsGoodPart b)) ≫ nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = _
      rw [hD]
    rw [e]
    exact isColimitOver_at_good g hg hgl w hw
  · have h := (isColimitOver_killCone g hg hgl hb (nerveMap (killCone b) ≫ F)
      (by rw [Category.assoc, hF])
      (by rw [← hD]; rfl)
      (fun i => (congrArg (fun y => IsCoCartesianEdge q (opObjEquiv (F.app (op ⦋1⦌) y)))
        (killCone_edge (pointKill b hb i))).mpr (hleg i))).comp_inverse (goodKill b) (killGood b)
        rfl rfl
    exact (congrArg (fun Φ => nerveMap Φ ≫ F) (goodKillCone b)).symm ▸ h

/-- **Every map on the previous stage has a limit cone with coCartesian legs at the points.** -/
theorem exists_stageCone (hb : 2 ≤ memberCount b.obj) :
    ∃ F : nerve (Join (StageBelow b) (Fin 1)) ⟶ V.op,
      nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = belowGiven (op b) g ∧
      F ≫ opFunctor.map q = belowBase b ∧
      NerveCone.IsColimitOver (opFunctor.map q) F ∧ HasStageLegs q hb F := by
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  let D := belowGiven (op b) g
  have hDq := belowGiven_comp (op b) hg
  obtain ⟨K, hKq, hKD, hKleg⟩ := exists_killCone g hg hgl hb
  let F₀ := nerveMap (Join.mapPair (goodKill b) (𝟭 (Fin 1))) ≫ K
  have hF₀ : NerveCone.IsColimitOver (opFunctor.map q) F₀ :=
    (isColimitOver_killCone g hg hgl hb K hKq hKD hKleg).comp_inverse (goodKill b) (killGood b)
      rfl rfl
  obtain ⟨F₁, hF₁D, hF₁i, hF₁p, hF₁⟩ := KanExtension.exists_cone_extension
    (P := IsKillGood b) (q := opFunctor.map q) (nerveMap (ObjectProperty.ι _) ≫ D) F₀
    (nerveMap (inclFull (IsGoodPart b) 0) ≫ belowBase b) (by
      change nerveMap (goodKill b) ≫ nerveMap (Join.inclLeft _ (Fin 1)) ≫ K = _
      rw [hKD]
      rfl)
    (by rw [Category.assoc, hDq]; rfl)
    (by
      rw [Category.assoc, hKq, nerveMap_comp₂_assoc, ← goodKillCone b, ← nerveMap_comp₂_assoc])
    fun w hw => isColimitOver_at_good g hg hgl w hw
  obtain ⟨F, hFi, hFD, hFp, hF⟩ := exists_isColimitOver_extension (p := opFunctor.map q)
    (hasReflections_isGoodPart b hb) F₁ D (belowBase b) hF₁p hDq hF₁D.symm (hF₁ hF₀)
  refine ⟨F, hFD, hFp, hF, fun i => ?_⟩
  have hc : nerveMap (Join.mapPair (goodKill b) (𝟭 (Fin 1)) ⋙ killCone b) ≫ F = F₀ := by
    rw [← goodKillCone b, ← hF₁i, ← hFi]
    rfl
  let e := (killGood b).obj (pointKill b hb i)
  have h₁ : (nerveMap (Join.mapPair (goodKill b) (𝟭 (Fin 1)))).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1))) =
        ComposableArrows.mk₁ (Join.edge (pointKill b hb i) (0 : Fin 1)) :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)
  have h₂ : (nerveMap (Join.mapPair (goodKill b) (𝟭 (Fin 1)) ⋙ killCone b)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1))) =
        ComposableArrows.mk₁ (Join.edge (pointKill b hb i).obj (0 : Fin 1)) :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)
  have h := (congrArg (fun y => IsCoCartesianEdge q (opObjEquiv (K.app (op ⦋1⦌) y))) h₁).mpr
    (hKleg i)
  refine (congrArg (fun y => IsCoCartesianEdge q (opObjEquiv (F.app (op ⦋1⦌) y))) h₂).mp ?_
  exact (congrArg (fun φ => IsCoCartesianEdge q (opObjEquiv (φ.app (op ⦋1⦌)
    (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1)))))) hc).mpr h

end FieldTheoryResults.DefectTriple.LetterFibre

end
