import Canon.CategoryTheory.Internal.Category
import Canon.AlgebraicTopology.Spectrum.LSpectrum.HomotopyColimit
import Canon.AlgebraicTopology.SimplicialSpace.SegalSpace
import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal

universe v u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

/-- The model structure transferred along `F : C ⥤ D`: weak equivalences and fibrations are the
maps `F` sends to weak equivalences and fibrations of `M`; cofibrations are the maps with the left
lifting property against every map that is both.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-transferred-model-structure-on-internal-categories. -/
def HomotopicalAlgebra.ModelStructureClasses.transfer {C : Type u} [Category.{v} C] {D : Type*}
    [Category D] (M : ModelStructureClasses D) (F : C ⥤ D) : ModelStructureClasses C :=
  ⟨M.weakEquivalences.inverseImage F,
    (M.fibrations.inverseImage F ⊓ M.weakEquivalences.inverseImage F).llp,
    M.fibrations.inverseImage F⟩

namespace CategoryTheory

namespace InternalCategory

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- An internal functor: maps of objects and of morphisms commuting with source, target, identity
and composition.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
@[ext]
structure Hom (X Y : InternalCategory C) where
  /-- The map of objects. -/
  obj : X.obj ⟶ Y.obj
  /-- The map of morphisms. -/
  mor : X.mor ⟶ Y.mor
  /-- Sources are preserved. -/
  src_comm : mor ≫ Y.src = X.src ≫ obj
  /-- Targets are preserved. -/
  tgt_comm : mor ≫ Y.tgt = X.tgt ≫ obj
  /-- Identities are preserved. -/
  ident_comm : X.ident ≫ mor = obj ≫ Y.ident
  /-- Composites are preserved. -/
  comp_comm : X.comp ≫ mor =
    pullback.map X.tgt X.src Y.tgt Y.src mor mor obj tgt_comm.symm src_comm.symm ≫ Y.comp

/-- `ICat`: internal categories and internal functors, composed componentwise.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
instance : Category.{v} (InternalCategory C) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, by simp, by simp, by simp, by simp⟩
  comp F G := ⟨F.obj ≫ G.obj, F.mor ≫ G.mor,
    by rw [Category.assoc, G.src_comm, reassoc_of% F.src_comm],
    by rw [Category.assoc, G.tgt_comm, reassoc_of% F.tgt_comm],
    by rw [reassoc_of% F.ident_comm, G.ident_comm, Category.assoc],
    by rw [reassoc_of% F.comp_comm, G.comp_comm, pullback.map_comp_assoc]⟩
  id_comp F := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id F := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc F G H := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The category of `T`-points of `X`: objects the maps `T ⟶ X.obj`. A `def`, so that the
category structure below is the only one found on `X.Points T`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
def Points (X : InternalCategory C) (T : C) : Type v := T ⟶ X.obj

/-- The `T`-point of `X` given by a map `x : T ⟶ X.obj`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
def Points.mk {X : InternalCategory C} {T : C} (x : T ⟶ X.obj) : X.Points T := x

/-- The map `T ⟶ X.obj` of a `T`-point of `X`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
def Points.hom {X : InternalCategory C} {T : C} (x : X.Points T) : T ⟶ X.obj := x

/-- The map of the `T`-point `Points.mk x` is `x`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
@[simp] lemma Points.hom_mk {X : InternalCategory C} {T : C} (x : T ⟶ X.obj) :
    (Points.mk x : X.Points T).hom = x := rfl

/-- A `T`-point is `Points.mk` of its map.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
@[simp] lemma Points.mk_hom {X : InternalCategory C} {T : C} (x : X.Points T) :
    Points.mk x.hom = x := rfl

/-- Morphisms `x ⟶ y` of `T`-points are `f : T ⟶ mor` with source `x` and target `y`; the
composite of `f` and `g` is `comp` applied to the pair `(f, g)` (diagrammatic order).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
noncomputable instance instCategoryPoints (X : InternalCategory C) (T : C) :
    Category.{v} (X.Points T) where
  Hom x y := { f : T ⟶ X.mor // f ≫ X.src = x.hom ∧ f ≫ X.tgt = y.hom }
  id x := ⟨x.hom ≫ X.ident, by simp [X.ident_src], by simp [X.ident_tgt]⟩
  comp f g := ⟨pullback.lift f.1 g.1 (f.2.2.trans g.2.1.symm) ≫ X.comp,
    by simp [X.comp_src, pullback.lift_fst_assoc, f.2.1],
    by simp [X.comp_tgt, pullback.lift_snd_assoc, g.2.2]⟩
  id_comp := by
    rintro x y ⟨f, hx, hy⟩
    obtain rfl : x = Points.mk (f ≫ X.src) := hx.symm
    obtain rfl : y = Points.mk (f ≫ X.tgt) := hy.symm
    have h : pullback.lift (f := X.tgt) (g := X.src) ((f ≫ X.src) ≫ X.ident) f
        (by simp [X.ident_tgt]) = f ≫ pullback.lift (f := X.tgt) (g := X.src)
          (X.src ≫ X.ident) (𝟙 _) (by simp [X.ident_tgt]) := by
      apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]
    exact Subtype.ext ((congrArg (· ≫ X.comp) h).trans (by simp [X.id_comp]))
  comp_id := by
    rintro x y ⟨f, hx, hy⟩
    obtain rfl : x = Points.mk (f ≫ X.src) := hx.symm
    obtain rfl : y = Points.mk (f ≫ X.tgt) := hy.symm
    have h : pullback.lift (f := X.tgt) (g := X.src) f ((f ≫ X.tgt) ≫ X.ident)
        (by simp [X.ident_src]) = f ≫ pullback.lift (f := X.tgt) (g := X.src) (𝟙 _)
          (X.tgt ≫ X.ident) (by simp [X.ident_src]) := by
      apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]
    exact Subtype.ext ((congrArg (· ≫ X.comp) h).trans (by simp [X.comp_id]))
  assoc := by
    rintro _ _ _ _ ⟨f, -, hf⟩ ⟨g, hg, hg'⟩ ⟨h, hh, -⟩
    have key : ∀ {W A B Z : C} {p : A ⟶ Z} {q : B ⟶ Z} (t : T ⟶ W) (a : W ⟶ A)
        (b : W ⟶ B) (w : a ≫ p = b ≫ q), t ≫ pullback.lift a b w =
          pullback.lift (t ≫ a) (t ≫ b) (by simp [w]) := by
      intros; apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]
    have e := congrArg (pullback.lift (f := pullback.snd X.tgt X.src ≫ X.tgt) (g := X.src)
      (pullback.lift f g (hf.trans hg.symm)) h (by simp [pullback.lift_snd_assoc, hh, hg']) ≫ ·)
      X.assoc
    simp only [← Category.assoc, key, pullback.lift_fst, pullback.lift_snd] at e
    exact Subtype.ext e

/-- Restriction of `T`-points along `g : T' ⟶ T`, by precomposition.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
@[simps]
def Points.precomp (X : InternalCategory C) {T T' : C} (g : T' ⟶ T) :
    X.Points T ⥤ X.Points T' where
  obj x := Points.mk (g ≫ x.hom)
  map f := ⟨g ≫ f.1, by simp [f.2.1], by simp [f.2.2]⟩
  map_id x := Subtype.ext (Category.assoc _ _ _).symm
  map_comp f f' := Subtype.ext <| by
    show g ≫ pullback.lift _ _ _ ≫ X.comp = pullback.lift _ _ _ ≫ X.comp
    rw [← Category.assoc]; congr 1
    apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]

/-- The identity of a `T`-point `x` is `x ≫ ident`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
@[simp] lemma Points.id_val {X : InternalCategory C} {T : C} (x : X.Points T) :
    (𝟙 x : x ⟶ x).1 = x.hom ≫ X.ident := rfl

/-- An internal functor acts on `T`-points by postcomposition.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
@[simps]
noncomputable def Hom.pointsMap {X Y : InternalCategory C} (F : X ⟶ Y) (T : C) :
    X.Points T ⥤ Y.Points T where
  obj x := Points.mk (x.hom ≫ Hom.obj F)
  map f := ⟨f.1 ≫ Hom.mor F, by simp [F.src_comm, reassoc_of% f.2.1],
    by simp [F.tgt_comm, reassoc_of% f.2.2]⟩
  map_id x := Subtype.ext (by simp [F.ident_comm])
  map_comp f g := Subtype.ext <| by
    show (pullback.lift _ _ _ ≫ X.comp) ≫ Hom.mor F = pullback.lift _ _ _ ≫ Y.comp
    rw [Category.assoc, F.comp_comm, ← Category.assoc]; congr 1; apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

/-- The presheaf of categories `T ↦ X.Points T` of an internal category.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
@[simps]
noncomputable def toPresheafCat : InternalCategory C ⥤ Cᵒᵖ ⥤ Cat.{v, v} where
  obj X :=
    { obj T := Cat.of (X.Points T.unop)
      map g := (Points.precomp X g.unop).toCatHom
      map_id _ := Cat.Hom.ext <| Functor.hext (fun x => Category.id_comp x) fun x y f =>
        (Subtype.heq_iff_coe_eq fun z => Iff.of_eq (congrArg₂ (fun a b => z ≫ X.src = a ∧
          z ≫ X.tgt = b) (Category.id_comp x) (Category.id_comp y))).2 (Category.id_comp f.1)
      map_comp _ _ := Cat.Hom.ext <| Functor.hext (fun x => Category.assoc _ _ x) fun x y f =>
        (Subtype.heq_iff_coe_eq fun z => Iff.of_eq (congrArg₂ (fun a b => z ≫ X.src = a ∧
          z ≫ X.tgt = b) (Category.assoc _ _ x) (Category.assoc _ _ y))).2
          (Category.assoc _ _ f.1) }
  map {_ Y} F :=
    { app T := (F.pointsMap T.unop).toCatHom
      naturality _ _ _ := Cat.Hom.ext <| Functor.hext (fun x => Category.assoc _ x _)
        fun x y f => (Subtype.heq_iff_coe_eq fun z => Iff.of_eq (congrArg₂ (fun a b =>
          z ≫ Y.src = a ∧ z ≫ Y.tgt = b) (Category.assoc _ x _) (Category.assoc _ y _))).2
          (Category.assoc _ f.1 _) }
  map_id X := NatTrans.ext <| funext fun _ => Cat.Hom.ext <| Functor.hext
    (fun x => Category.comp_id x) fun x y f => (Subtype.heq_iff_coe_eq fun z => Iff.of_eq
      (congrArg₂ (fun a b => z ≫ X.src = a ∧ z ≫ X.tgt = b) (Category.comp_id x)
        (Category.comp_id y))).2 (Category.comp_id f.1)
  map_comp {_ _ Z} _ _ := NatTrans.ext <| funext fun _ => Cat.Hom.ext <| Functor.hext
    (fun x => (Category.assoc x _ _).symm) fun x y f => (Subtype.heq_iff_coe_eq fun z =>
      Iff.of_eq (congrArg₂ (fun a b => z ≫ Z.src = a ∧ z ≫ Z.tgt = b)
        (Category.assoc x _ _).symm (Category.assoc y _ _).symm)).2 (Category.assoc f.1 _ _).symm

/-- `ICat → Cat^{Δᵒᵖ}`: an internal category in spaces as the simplicial category
`⦋k⦌ ↦ X.Points Δ[k]` of its `k`-simplices.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
noncomputable def toSimplicialCat : InternalCategory SSet.{u} ⥤ SimplicialObject Cat.{u, u} :=
  toPresheafCat ⋙ (Functor.whiskeringLeft _ _ _).obj SSet.stdSimplex.op

/-- The nerve `N : ICat → sSpace`: the levelwise nerve of `toSimplicialCat`, with the simplicial
directions swapped so that `(N X)_m` is the space of `m`-chains of composable morphisms.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
noncomputable def nerveFunctor : InternalCategory SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  toSimplicialCat ⋙ (Functor.whiskeringRight _ _ _).obj CategoryTheory.nerveFunctor ⋙
    flipFunctor _ _ _

/-- The model structure on `ICat` transferred along `N` from `sSpace^Se_f`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §1.5.3, prose.
Catalogue: qt-con-transferred-model-structure-on-internal-categories. -/
noncomputable def segalModelStructure : ModelStructureClasses (InternalCategory SSet.{0}) :=
  SimplicialPresheaf.segalProjectiveModelStructure.transfer nerveFunctor

open SSet.modelCategoryQuillen in
/-- A strongly Segal internal category: a category internal to spaces, so with Kan complexes of
objects and of morphisms, whose source and target are Kan fibrations.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 1.30.
Catalogue: qt-def-strongly-segal-internal-category. -/
def IsStronglySegal (X : InternalCategory SSet.{u}) : Prop :=
  SSet.KanComplex X.obj ∧ SSet.KanComplex X.mor ∧ Fibration X.src ∧ Fibration X.tgt

/-- `Int^c_0`: closed intervals `[a, b] ⊂ ℝ` with nonempty interior, as pairs `a < b`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.1.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
abbrev closedIntervalsObj : TopCat.{0} := TopCat.of {p : ℝ × ℝ // p.1 < p.2}

/-- `Int^c_1`: pairs of intervals `I₀ ≤ I₁`, i.e. `a₀ ≤ a₁` and `b₀ ≤ b₁`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.1.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
abbrev closedIntervalsMor : TopCat.{0} :=
  TopCat.of
    {q : closedIntervalsObj × closedIntervalsObj // q.1.1.1 ≤ q.2.1.1 ∧ q.1.1.2 ≤ q.2.1.2}

/-- The source `s(I₀ ≤ I₁) = I₀` of `Int^c`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.1.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
def closedIntervalsSrc : closedIntervalsMor ⟶ closedIntervalsObj :=
  TopCat.ofHom ⟨fun q => q.1.1, by fun_prop⟩

/-- The target `t(I₀ ≤ I₁) = I₁` of `Int^c`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.1.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
def closedIntervalsTgt : closedIntervalsMor ⟶ closedIntervalsObj :=
  TopCat.ofHom ⟨fun q => q.1.2, by fun_prop⟩

/-- The degeneracy `d(I) = (I ≤ I)` of `Int^c`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.1.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
def closedIntervalsIdent : closedIntervalsObj ⟶ closedIntervalsMor :=
  TopCat.ofHom ⟨fun x => ⟨(x, x), le_rfl, le_rfl⟩, by fun_prop⟩

/-- Composition `(I₀ ≤ I₁, I₁ ≤ I₂) ↦ (I₀ ≤ I₂)` of `Int^c`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.1.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
noncomputable def closedIntervalsComp :
    pullback closedIntervalsTgt closedIntervalsSrc ⟶ closedIntervalsMor :=
  TopCat.ofHom
    { toFun z := ⟨((pullback.fst closedIntervalsTgt closedIntervalsSrc z).1.1,
          (pullback.snd closedIntervalsTgt closedIntervalsSrc z).1.2), by
        have e : ((pullback.fst closedIntervalsTgt closedIntervalsSrc z).1.2 : ℝ × ℝ) =
            (pullback.snd closedIntervalsTgt closedIntervalsSrc z).1.1 :=
          congrArg Subtype.val (ConcreteCategory.congr_hom
            (pullback.condition (f := closedIntervalsTgt) (g := closedIntervalsSrc)) z)
        have h₁ := (pullback.fst closedIntervalsTgt closedIntervalsSrc z).2
        have h₂ := (pullback.snd closedIntervalsTgt closedIntervalsSrc z).2
        constructor <;> linarith [congrArg _root_.Prod.fst e, congrArg _root_.Prod.snd e,
          h₁.1, h₁.2, h₂.1, h₂.2]⟩
      continuous_toFun := by fun_prop }

/-- `Int^c`, the category internal to `TopCat` of closed intervals in `ℝ` and their orderings.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.1.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
noncomputable def closedIntervals : InternalCategory TopCat.{0} :=
  have ext {W : TopCat.{0}} {f g : W ⟶ closedIntervalsMor}
      (h₁ : f ≫ closedIntervalsSrc = g ≫ closedIntervalsSrc)
      (h₂ : f ≫ closedIntervalsTgt = g ≫ closedIntervalsTgt) : f = g :=
    TopCat.ext fun z => Subtype.ext (Prod.ext (ConcreteCategory.congr_hom h₁ z)
      (ConcreteCategory.congr_hom h₂ z))
  have hs : closedIntervalsIdent ≫ closedIntervalsSrc = 𝟙 _ := TopCat.ext fun _ => rfl
  have ht : closedIntervalsIdent ≫ closedIntervalsTgt = 𝟙 _ := TopCat.ext fun _ => rfl
  have hcs : closedIntervalsComp ≫ closedIntervalsSrc = pullback.fst _ _ ≫ closedIntervalsSrc :=
    TopCat.ext fun _ => rfl
  have hct : closedIntervalsComp ≫ closedIntervalsTgt = pullback.snd _ _ ≫ closedIntervalsTgt :=
    TopCat.ext fun _ => rfl
  { obj := closedIntervalsObj, mor := closedIntervalsMor, src := closedIntervalsSrc
    tgt := closedIntervalsTgt, ident := closedIntervalsIdent, comp := closedIntervalsComp
    ident_src := hs, ident_tgt := ht, comp_src := hcs, comp_tgt := hct
    id_comp := ext (by simp [hcs, hs, pullback.lift_fst_assoc])
      (by simp [hct, pullback.lift_snd_assoc])
    comp_id := ext (by simp [hcs, pullback.lift_fst_assoc])
      (by simp [hct, ht, pullback.lift_snd_assoc])
    assoc := ext (by simp [hcs, pullback.lift_fst_assoc])
      (by simp [hct, pullback.lift_snd_assoc]) }

end InternalCategory

/-- `ICat_Se`: strongly Segal internal categories, full in `ICat`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 1.30.
Catalogue: qt-def-strongly-segal-internal-category. -/
abbrev StronglySegalInternalCategory : Type (u + 1) :=
  ObjectProperty.FullSubcategory InternalCategory.IsStronglySegal.{u}

end CategoryTheory
