/-
Evaluation and projections as transformations of pairs.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.Homotopies
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.PairFunctor

/-!
# Evaluation and projections as transformations of pairs

* `ComparisonTheorems.TCPresentation.evalTrans`: the evaluation of right exact functors from `V`, from the
  pairs with second member `V`.
* `ComparisonTheorems.TCPresentation.fstTrans`, `ComparisonTheorems.TCPresentation.sndTrans`: the projections of
  these pairs.
-/

universe u w

open CategoryTheory CategoryTheory.Limits Bicategory InfinityCat Simplicial
open Published2.DuskinNerve

noncomputable section

namespace ComparisonTheorems.TCPresentation

section

variable {C : Type*} [Category C] {p : C} {m n : p ⟶ p}

/-- A composite of identities. -/
private theorem id_comp_id_eq (hm : m = 𝟙 p) : 𝟙 p ≫ 𝟙 p = m ≫ 𝟙 p ≫ 𝟙 p := by
  simp [hm]

/-- A composite of identities. -/
private theorem id_comp_id_eq_five (hm : m = 𝟙 p) (hn : n = 𝟙 p) :
    𝟙 p ≫ 𝟙 p = m ≫ 𝟙 p ≫ 𝟙 p ≫ 𝟙 p ≫ n ≫ 𝟙 p := by
  simp [hm, hn]

/-- Two composites of identities. -/
private theorem id_comp_id_comp_id (p : C) :
    (𝟙 p ≫ 𝟙 p) ≫ 𝟙 p = 𝟙 p ≫ 𝟙 p ≫ 𝟙 p ≫ 𝟙 p ≫ 𝟙 p ≫ 𝟙 p := by
  simp

/-- The values of a functor of two variables at identities. -/
private theorem map_id_comp_id {A B : Type*} [Category A] [Category B] (T : A ⥤ B ⥤ C) {a : A}
    {b : B} {f : a ⟶ a} {g : b ⟶ b} (hf : f = 𝟙 a) (hg : g = 𝟙 b) :
    (T.map f).app b ≫ (T.obj a).map g = 𝟙 _ := by
  simp [hf, hg]

end

variable {k : Type w} [CommRing k] (V : RexCat.{w, w, w + 1} k)

/-- The components of an equality of 1-cells. -/
theorem RexOp.eqToHom_natTrans_app_apply {X Y : RexOp.{w} k} {f g : X ⟶ Y} (h : f = g) (x : X.total)
    (j : Fin Y.size) : (eqToHom h).natTrans.app x j =
      eqToHom (congrArg (fun f : X ⟶ Y => f.functor.obj x j) h) := by
  subst h
  rfl

/-- The evaluation of right exact functors, as an operation of two variables. -/
abbrev evalCell (D : RexCat.{w, w, w + 1} k) : RexOp.pair (homCat V D) V ⟶ RexOp.one D :=
  RexOp.Hom.ofBifunctor (evalFunctor V D) (rexBifunctors_evalFunctor V D)

/-- The evaluation is natural. -/
def evalCellIso {D D' : RexCat.{w, w, w + 1} k} (F : D ⟶ D') :
    (RexOp.pairLeft V _ _).obj ((homMap V _ _).obj F) ≫ evalCell V D' ≅
      evalCell V D ≫ (RexOp.oneFunctor _ _).obj F :=
  RexOp.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => funext fun _ =>
    (Category.comp_id _).trans (Eq.trans (F.functor.map_comp _ _).symm
      (Category.id_comp _).symm)) rfl

/-- The evaluation, as a transformation. -/
def evalTrans : ((homPseudofunctor V).comp (pairPseudofunctor V)).toPseudofunctor.StrongTrans
    (onePseudofunctor (k := k)).toPseudofunctor where
  app := evalCell V
  naturality F := evalCellIso V F
  naturality_naturality {D D' F F'} η := by
    refine RexOp.hom₂_ext (NatTrans.ext (funext fun x => funext fun _ => ?_))
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  naturality_id D := by
    refine RexOp.hom₂_ext (NatTrans.ext (funext fun x => funext fun _ => ?_))
    let i := ((homPseudofunctor V).comp (pairPseudofunctor V)).mapId D
    have h := (pairPseudofunctor V).map_id (homCat V D)
    have h₀ : i.hom.natTrans.app x (0 : Fin 2) = 𝟙 (x (0 : Fin 2)) :=
      (Category.id_comp _).trans (RexOp.eqToHom_natTrans_app_apply h x (0 : Fin 2))
    have h₁ : i.hom.natTrans.app x (1 : Fin 2) = 𝟙 (x (1 : Fin 2)) :=
      (Category.id_comp _).trans (RexOp.eqToHom_natTrans_app_apply h x (1 : Fin 2))
    exact id_comp_id_eq (map_id_comp_id (evalFunctor V D) h₀ h₁)
  naturality_comp F G := by
    refine RexOp.hom₂_ext (NatTrans.ext (funext fun x => funext fun _ => ?_))
    let G' := (postcompHom V G).obj ((postcompHom V F).obj (x (0 : Fin 2)))
    exact id_comp_id_eq_five (map_id_comp_id (evalFunctor V _) (Category.comp_id (𝟙 G'))
      (Category.comp_id (𝟙 (x (1 : Fin 2))))) (G.functor.map_id _)

/-- The projection of a pair to its first member, as a transformation. -/
def fstTrans : (pairPseudofunctor V).toPseudofunctor.StrongTrans
    (onePseudofunctor (k := k)).toPseudofunctor where
  app C := RexOp.Hom.proj (RexOp.pair C V) (0 : Fin 2)
  naturality _ := RexOp.isoMk (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  naturality_naturality _ := RexOp.hom₂_ext (NatTrans.ext (funext fun _ => funext fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm))
  naturality_id C := RexOp.hom₂_ext (NatTrans.ext (funext fun x => funext fun _ =>
    id_comp_id_eq (RexOp.eqToHom_natTrans_app_apply ((pairPseudofunctor V).map_id C) x
      (0 : Fin 2))))
  naturality_comp _ G := RexOp.hom₂_ext (NatTrans.ext (funext fun _ => funext fun _ =>
    id_comp_id_eq_five rfl (G.functor.map_id _)))

/-- The projection of pairs to their common second member, as a transformation to a constant
diagram. -/
def sndTrans {K : SSet.{u}} (X : Diagram K (RexCat.{w, w, w + 1} k)) :
    (⟨mapDiagram (pairPseudofunctor V) X⟩ : Diagrams K (RexOp k)) ⟶
      Diagrams.const K (RexOp.one V) where
  app x := RexOp.Hom.proj (RexOp.pair (X.obj x) V) (1 : Fin 2)
  naturality _ := RexOp.isoMk (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  naturality_comp _ := RexOp.hom₂_ext (NatTrans.ext (funext fun x => funext fun _ =>
    id_comp_id_comp_id (x (1 : Fin 2))))

end ComparisonTheorems.TCPresentation

end
