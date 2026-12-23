import Canon.Lemmas.DerivedGeometry.SmoothDescent.TupleSection

/-!
# Tuples with given labels

Let `f : U ⟶ K` be a map whose source is labelled, constantly along simplices, as the affines of
an atlas are by its members.  The tuples of `f` split by their labels.  So the relative nerve of
the fibre tuples is that of the labelled tuples over the category of labelled indices, and for a
left fibration a choice of an initial tuple for every labelling gives a diagram along which
sections descend exactly when they descend to the image of `f`.

## Main definitions and results

* `DerivedGeometry.LabelledIndex e Λ`, `DerivedGeometry.labelledTuples`.
* `DerivedGeometry.isIso_map_labelledTuplesι`.
* `DerivedGeometry.descends_image_iff_of_section`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)

namespace DerivedGeometry

variable {U K X S : SSet.{u}} {q : X ⟶ S} {I : Type u} [SmallCategory I]

/-- An index with a label at each position of its simplex. -/
@[ext]
structure LabelledIndex (e : I ⥤ SimplexCategory) (Λ : Type u) : Type u where
  /-- The index. -/
  obj : I
  /-- The labels of its positions. -/
  label : Fin ((e.obj obj).len + 1) → Λ

variable (e : I ⥤ SimplexCategory) (Λ : Type u)

/-- Labelled indices map by the maps that keep the labels. -/
instance LabelledIndex.category : SmallCategory (LabelledIndex e Λ) where
  Hom j k := {g : j.obj ⟶ k.obj // ∀ a, k.label ((e.map g).toOrderHom a) = j.label a}
  id j := ⟨𝟙 _, fun a => by rw [e.map_id]; rfl⟩
  comp g h := ⟨g.1 ≫ h.1, fun a => by
    rw [e.map_comp]
    exact (h.2 _).trans (g.2 a)⟩
  id_comp g := Subtype.ext (Category.id_comp g.1)
  comp_id g := Subtype.ext (Category.comp_id g.1)
  assoc g h l := Subtype.ext (Category.assoc g.1 h.1 l.1)

/-- The index of a labelled index. -/
def LabelledIndex.forget : LabelledIndex e Λ ⥤ I where
  obj j := j.obj
  map g := g.1

/-- Maps of labelled indices with the same underlying map differ by equalities. -/
theorem LabelledIndex.eq_eqToHom_comp {j l j' l' : LabelledIndex e Λ} (h : j = j') (h' : l' = l)
    (g : j ⟶ l) (g' : j' ⟶ l') (hg : g.1 ≍ g'.1) : g = eqToHom h ≫ g' ≫ eqToHom h' := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Subtype.ext (eq_of_heq hg)

variable {Λ} (f : U ⟶ K) (c : ∀ n, U.obj n → Λ)
  (hc : ∀ {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : U.obj n), c m (U.map φ x) = c n x)

/-- The tuples with the labels of a labelled index. -/
def labelledPart (j : LabelledIndex e Λ) : (fibrePowerObj f (e.obj j.obj)).Subcomplex where
  obj n := {p | ∀ a, c n (p.1.2 a) = j.label a}
  map φ _ hp a := (hc φ _).trans (hp a)

/-- The labelled tuples, as a presheaf on the labelled indices. -/
def labelledTuples : (LabelledIndex e Λ)ᵒᵖ ⥤ SSet.{u} where
  obj j := (labelledPart e f c hc j.unop : SSet.{u})
  map {j l} g :=
    { app := fun n => ↾fun p =>
        ⟨((fibreTuples f e).map g.unop.1.op).app n p.1,
          fun a => (p.2 _).trans (g.unop.2 a)⟩
      naturality := fun _ _ _ => rfl }
  map_id j := by
    ext n p
    exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((fibreTuples f e).map_id (op j.unop.obj)) n) p.1)
  map_comp {a b d} g h := by
    ext n p
    exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((fibreTuples f e).map_comp g.unop.1.op h.unop.1.op) n) p.1)

/-- Labelled tuples are tuples. -/
def labelledTuplesι : labelledTuples e f c hc ⟶ (LabelledIndex.forget e Λ).op ⋙ fibreTuples f e where
  app j := (labelledPart e f c hc j.unop).ι
  naturality _ _ _ := rfl

/-- The images of labelled tuples. -/
def labelledTuplesImage : labelledTuples e f c hc ⟶ (Functor.const _).obj K where
  app j := (labelledPart e f c hc j.unop).ι ≫ fibrePowerObj.image f (e.obj j.unop.obj)
  naturality _ _ _ := rfl

/-- A labelled tuple transported along an equality of indices is the same tuple. -/
theorem val_map_eqToHom_heq {j l : LabelledIndex e Λ} (h : l = j) (n : SimplexCategoryᵒᵖ)
    (p : ((labelledTuples e f c hc).obj (op j)).obj n) :
    (((labelledTuples e f c hc).map (eqToHom h).op).app n p).1 ≍ p.1 := by
  subst h
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The map to all tuples lies over `K`. -/
theorem map_labelledTuplesι_desc :
    relativeContravariantNerve.map (LabelledIndex.forget e Λ) (labelledTuplesι e f c hc) ≫
        relativeContravariantNerve.desc (fibreTuplesImage f e) =
      relativeContravariantNerve.desc (labelledTuplesImage e f c hc) :=
  relativeContravariantNerve.map_desc _ _ _ _ fun _ => rfl

variable {e f c}

include hc in
/-- The labels of a tuple at a vertex, pulled back, are those of the tuples of the simplices that
start before it. -/
theorem label_family {n k : SimplexCategory} (w : ContravariantNerveSimplex (fibreTuples f e) n)
    (θ : k ⟶ n) (ψ : ⦋0⦌ ⟶ k) (α : ⦋0⦌ ⟶ n) (hα : ψ ≫ θ = α)
    (p : θ.toOrderHom 0 ≤ α.toOrderHom 0)
    (x : Fin ((e.obj (w.chain.obj (θ.toOrderHom 0))).len + 1)) :
    c (op ⦋0⦌) ((w.family ⦋0⦌ α).1.2 ((e.map (w.chain.map (homOfLE p))).toOrderHom x)) =
      c (op k) ((w.family k θ).1.2 x) := by
  subst hα
  exact (congrArg (fun t => c (op ⦋0⦌) (t.1.2 x)) (w.compat k ⦋0⦌ ψ θ)).trans (hc ψ.op _)

include hc in
/-- The labels of a simplex are those of its first vertex. -/
theorem label_family_first {n k : SimplexCategory}
    (w : ContravariantNerveSimplex (fibreTuples f e) n) (θ : k ⟶ n)
    (x : Fin ((e.obj (w.chain.obj (θ.toOrderHom 0))).len + 1)) :
    c (op ⦋0⦌) ((w.family ⦋0⦌ (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 0))).1.2 x) =
      c (op k) ((w.family k θ).1.2 x) := by
  refine Eq.trans ?_ (label_family hc w θ (SimplexCategory.const ⦋0⦌ k 0) _
    (SimplexCategory.const_comp _ _ _) le_rfl x)
  refine congrArg (fun y => c (op ⦋0⦌)
    ((w.family ⦋0⦌ (SimplexCategory.const ⦋0⦌ n (θ.toOrderHom 0))).1.2 y)) ?_
  exact ((congrArg (fun g => (e.map g).toOrderHom x) (w.chain.map_id _)).trans
    (congrArg (fun g => g.toOrderHom x) (e.map_id _))).symm

variable (e f c)

/-- The labels of a chain of indices, read from its tuples. -/
def relabelledChain {n : SimplexCategory} (w : ContravariantNerveSimplex (fibreTuples f e) n) :
    ComposableArrows (LabelledIndex e Λ) n.len where
  obj a := ⟨w.chain.obj a,
    fun b => c (op ⦋0⦌) ((w.family ⦋0⦌ (SimplexCategory.const ⦋0⦌ n a)).1.2 b)⟩
  map {a b} g := ⟨w.chain.map g, fun x =>
    (label_family hc w (SimplexCategory.mkOfLe a b (leOfHom g))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.const ⦋0⦌ n b)
      (SimplexCategory.const_comp _ _ _) (leOfHom g) x).trans
      (label_family_first hc w (SimplexCategory.mkOfLe a b (leOfHom g)) x).symm⟩
  map_id a := Subtype.ext (w.chain.map_id a)
  map_comp g h := Subtype.ext (w.chain.map_comp g h)

/-- A simplex of the nerve of the tuples, as one of labelled tuples. -/
def relabel {n : SimplexCategory} (w : ContravariantNerveSimplex (fibreTuples f e) n) :
    ContravariantNerveSimplex (labelledTuples e f c hc) n where
  chain := relabelledChain e f c hc w
  family k θ := ⟨w.family k θ, fun b => (label_family_first hc w θ b).symm⟩
  compat k l ψ θ := Subtype.ext (w.compat k l ψ θ)

/-- **The relative nerve of all tuples is that of the labelled ones**: the labels of a simplex
are those of its last value. -/
theorem isIso_map_labelledTuplesι :
    IsIso (relativeContravariantNerve.map (LabelledIndex.forget e Λ) (labelledTuplesι e f c hc)) := by
  have : ∀ n, IsIso ((relativeContravariantNerve.map (LabelledIndex.forget e Λ)
      (labelledTuplesι e f c hc)).app n) := fun n => (isIso_iff_bijective _).2
    (Function.bijective_iff_has_inverse.2 ⟨fun w => relabel e f c hc w, fun t => ?_, fun w => rfl⟩)
  · exact NatIso.isIso_of_isIso_app _
  let t' : ContravariantNerveSimplex (labelledTuples e f c hc) n.unop := t
  refine relativeContravariantNerve.simplex_ext (P := labelledTuples e f c hc) ?_ fun k θ => ?_
  · refine CategoryTheory.Functor.ext (fun a => LabelledIndex.ext rfl (heq_of_eq (funext fun b => ?_)))
      fun a b g => ?_
    · exact (t'.family ⦋0⦌ (SimplexCategory.const ⦋0⦌ n.unop a)).2 b
    · exact LabelledIndex.eq_eqToHom_comp e Λ _ _ _ _ HEq.rfl
  · exact Subtype.ext (eq_of_heq (val_map_eqToHom_heq e f c hc _ _ _))

variable [Quasicategory S] [Quasicategory K] {D : I ⥤ I} {η : 𝟭 I ⟶ D} {i₀ : I}
  {η₀ : (Functor.const I).obj i₀ ⟶ D} {τ : D ⋙ e ⟶ e ⋙ shiftSimplex}

/-- Descent to the image is descent along any diagram of initial labelled tuples. -/
theorem descends_image_iff_of_section (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    (hf : leftFibrations f) (hi₀ : e.obj i₀ = ⦋0⦌)
    (hη : ∀ i, e.map (η.app i) ≫ τ.app i = shiftSimplexSucc.app (e.obj i))
    (hη₀ : ∀ i a, (e.map (η₀.app i) ≫ τ.app i).toOrderHom a = 0)
    {φ : nerve (LabelledIndex e Λ) ⟶ relativeContravariantNerve (labelledTuples e f c hc)}
    (hφ : φ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    (hφi : ∀ a, IsInitialOver (relativeContravariantNerve.proj (labelledTuples e f c hc))
      (φ.app _ a)) :
    Descends q v (InfinityCat.fullSubcomplex K (imageVertices f)).ι ↔
      Descends q v (φ ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc)) := by
  let r := relativeContravariantNerve.desc (fibreTuplesImage f e)
  let m : relativeContravariantNerve (labelledTuples e f c hc) ⟶
      relativeContravariantNerve (fibreTuples f e) :=
    relativeContravariantNerve.map (LabelledIndex.forget e Λ) (labelledTuplesι e f c hc)
  have : IsIso m := isIso_map_labelledTuplesι e f c hc
  have : Mono φ := mono_of_mono_fac hφ
  have hdφ : Descends q (m ≫ r ≫ v) φ := MarkedPair.descends_of_leftAnodyne hq
    (IsInitialOver.leftAnodyne_section hφ hφi) _
  have hdm : Descends q (r ≫ v) (φ ≫ m) :=
    (MarkedPair.descends_of_isIso hq.1 m).comp hdφ
  have hl := descends_lift_fibreTuples e D η η₀ τ hq hf
    ((InfinityCat.fullSubcomplex K (imageVertices f)).ι ≫ v) hi₀ hη hη₀
  rw [show φ ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc) = (φ ≫ m) ≫ r from
    (congrArg (φ ≫ ·) (map_labelledTuplesι_desc e f c hc).symm).trans (Category.assoc _ _ _).symm]
  exact ⟨fun h => (h.comp hl).comp hdm, fun h =>
    MarkedPair.Descends.of_comp_right hl (MarkedPair.Descends.of_comp_right hdm h)⟩

end DerivedGeometry
