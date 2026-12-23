import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Core

/-!
# The classifying diagram of the nerve of a small category

For a small category `C` the space of degree `k` of the classifying diagram of its nerve is the
nerve of the groupoid of chains of length `k` and their isomorphisms.

## Main definitions

* `InfinityCat.NerveChains.toCore`: the map from the nerve of the groupoid.

## Main results

* `InfinityCat.NerveChains.isIso_toCore`
-/

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed Opposite
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat.NerveChains

variable {C : Type} [Category.{0} C] {k l : ℕ}

/-- A chain in the product of two orders, as a pair of simplices. -/
def split (k l : ℕ) : nerve (Fin (k + 1) × Fin (l + 1)) ⟶ (Δ[k] ⊗ Δ[l] : SSet.{0}) where
  app d := ↾fun F => (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := d.unop.len) (m := k)
      ⟨fun i => (F.obj i).1, fun _ _ h => leOfHom (F.map (homOfLE h)).1⟩),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := d.unop.len) (m := l)
      ⟨fun i => (F.obj i).2, fun _ _ h => leOfHom (F.map (homOfLE h)).2⟩))
  naturality _ _ _ := rfl

/-- A pair of simplices, as a chain in the product of two orders. -/
def join (k l : ℕ) : (Δ[k] ⊗ Δ[l] : SSet.{0}) ⟶ nerve (Fin (k + 1) × Fin (l + 1)) where
  app _ := ↾fun p => ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone.functor.prod'
    (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone.functor :)
  naturality _ _ _ := rfl

theorem join_split (k l : ℕ) : join k l ≫ split k l = 𝟙 _ := by
  ext d p
  exacts [SSet.stdSimplex.ext _ _ fun _ => rfl, SSet.stdSimplex.ext _ _ fun _ => rfl]

theorem split_join (k l : ℕ) : split k l ≫ join k l = 𝟙 _ := by
  ext d F
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

variable (C k) in
/-- Evaluation of chains of chains at the vertices of a simplex. -/
def eval : (Δ[k] : SSet.{0}) ⊗ nerve (ComposableArrows C k) ⟶ nerve C where
  app l := ↾fun p ↦
    ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.1)).toFunctor.prod'
      (p.2 : ComposableArrows (ComposableArrows C k) l.unop.len)) ⋙ evaluationUncurried _ _
  naturality _ _ _ := rfl

/-- The functor of two variables of a simplex of chains. -/
abbrev bifunctor (F : ComposableArrows (ComposableArrows C k) l) :
    Fin (k + 1) × Fin (l + 1) ⥤ C :=
  (𝟭 (Fin (k + 1))).prod F ⋙ evaluationUncurried _ _

theorem eval_at_simplex (F : ComposableArrows (ComposableArrows C k) l) :
    (Δ[k] : SSet.{0}) ◁ SSet.yonedaEquiv.symm (F : (nerve (ComposableArrows C k)) _⦋l⦌) ≫ eval C k =
      join k l ≫ nerveMap (bifunctor F) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Simplices of chains are determined by evaluation. -/
theorem eval_injective {F F' : ComposableArrows (ComposableArrows C k) l}
    (h : (Δ[k] : SSet.{0}) ◁ SSet.yonedaEquiv.symm (F : (nerve (ComposableArrows C k)) _⦋l⦌) ≫
        eval C k =
      (Δ[k] : SSet.{0}) ◁ SSet.yonedaEquiv.symm (F' : (nerve (ComposableArrows C k)) _⦋l⦌) ≫
        eval C k) : F = F' := by
  rw [eval_at_simplex, eval_at_simplex] at h
  have h' := congrArg (split k l ≫ ·) h
  simp only [← Category.assoc, split_join, Category.id_comp] at h'
  have e : bifunctor F = bifunctor F' := congrArg Cat.Hom.toFunctor
    (nerveFunctor.map_injective (X := Cat.of (Fin (k + 1) × Fin (l + 1))) (Y := Cat.of C)
      (a₁ := (bifunctor F).toCatHom) (a₂ := (bifunctor F').toCatHom) h')
  refine CategoryTheory.Functor.ext (fun j => CategoryTheory.Functor.ext
    (fun r => CategoryTheory.Functor.congr_obj e (r, j)) fun r r' f => ?_) fun j j' g => ?_
  · have := CategoryTheory.Functor.congr_hom e
      (X := (r, j)) (Y := (r', j)) (Prod.mkHom f (𝟙 j))
    simpa [bifunctor] using this
  · refine NatTrans.ext (funext fun r => ?_)
    have := CategoryTheory.Functor.congr_hom e
      (X := (r, j)) (Y := (r, j')) (Prod.mkHom (𝟙 r) g)
    simpa [bifunctor] using this

/-- Every map out of the product of two simplices is the evaluation of a simplex of chains. -/
theorem exists_eval_eq (τ : (Δ[k] ⊗ Δ[l] : SSet.{0}) ⟶ nerve C) :
    ∃ F : ComposableArrows (ComposableArrows C k) l,
      (Δ[k] : SSet.{0}) ◁ SSet.yonedaEquiv.symm (F : (nerve (ComposableArrows C k)) _⦋l⦌) ≫ eval C k =
        τ := by
  obtain ⟨G, hG⟩ := nerveFunctor.map_surjective (X := Cat.of (Fin (k + 1) × Fin (l + 1)))
    (Y := Cat.of C) (split k l ≫ τ)
  refine ⟨Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ G.toFunctor), ?_⟩
  rw [eval_at_simplex, show τ = join k l ≫ nerveMap G.toFunctor from ?_]
  · refine congrArg (fun H => join k l ≫ nerveMap H) ?_
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
    simp [bifunctor, ← Functor.map_comp]
    rfl
  · exact ((congrArg (join k l ≫ ·) hG).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ τ) (join_split k l)).trans (Category.id_comp τ)))).symm

variable (C k) in
/-- Evaluation of isomorphisms of chains. -/
def coreEval : (Δ[k] : SSet.{0}) ⊗ nerve (Core (ComposableArrows C k)) ⟶ nerve C :=
  (Δ[k] : SSet.{0}) ◁ nerveMap (Core.inclusion _) ≫ eval C k

theorem range_curry_coreEval_le :
    Subcomplex.range (curry (coreEval C k)) ≤
      InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (nerve C)) := by
  rintro d _ ⟨τ, rfl⟩ e
  rw [isInvertibleEdge_iff_isEquivalenceEdge, SSet.isEquivalenceEdge_iff_evalVertex]
  intro r
  rw [← isInvertibleEdge_iff_isEquivalenceEdge, ← NatTrans.naturality_apply]
  let T : ComposableArrows (Core (ComposableArrows C k)) 1 :=
    (nerve (Core (ComposableArrows C k))).map e.op τ
  let i : Fin (k + 1) := SSet.stdSimplex.obj₀Equiv r
  refine isInvertibleEdge_of_edge_eq (Eq.symm ?_)
    (isInvertibleEdge_edgeMk_of_isIso ((T.map' 0 1).iso.hom.app i))
  show (curry (coreEval C k) ≫ Canon.evalVertex r _).app (op ⦋1⦌) T = _
  rw [Canon.comp_evalVertex, uncurry_curry]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  show (T.obj 0).of.map (homOfLE le_rfl) ≫ (T.map' 0 1).iso.hom.app i = _
  exact (congrArg (· ≫ (T.map' 0 1).iso.hom.app i) ((T.obj 0).of.map_id i)).trans
    (Category.id_comp _)

variable (C k) in
/-- Isomorphisms of chains in the classifying diagram. -/
def toCore : nerve (Core (ComposableArrows C k)) ⟶
    (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (nerve C)) : SSet.{0}) :=
  Subcomplex.lift (curry (coreEval C k)) range_curry_coreEval_le

/-- The simplex of a chain of isomorphisms. -/
theorem toCore_app (F : ComposableArrows (Core (ComposableArrows C k)) l) :
    uncurry (SSet.yonedaEquiv.symm ((toCore C k).app (op ⦋l⦌) F).1) =
      (Δ[k] : SSet.{0}) ◁ SSet.yonedaEquiv.symm ((F ⋙ Core.inclusion _ :
        ComposableArrows (ComposableArrows C k) l) : (nerve (ComposableArrows C k)) _⦋l⦌) ≫
          eval C k := by
  show uncurry (SSet.yonedaEquiv.symm ((curry (coreEval C k)).app (op ⦋l⦌) F)) = _
  refine (congrArg uncurry (yonedaEquiv_symm_comp _ _).symm).trans ?_
  rw [uncurry_natural_left, uncurry_curry, coreEval, ← whiskerLeft_comp_assoc]
  exact congrArg (fun z => (Δ[k] : SSet.{0}) ◁ z ≫ eval C k) (yonedaEquiv_symm_comp _ _)

/-- Two chains of isomorphisms with the same simplex are equal. -/
theorem toCore_app_injective {F F' : ComposableArrows (Core (ComposableArrows C k)) l}
    (h : ((toCore C k).app (op ⦋l⦌) F).1 = ((toCore C k).app (op ⦋l⦌) F').1) : F = F' := by
  have h' : F ⋙ Core.inclusion _ = F' ⋙ Core.inclusion _ := eval_injective
    ((toCore_app F).symm.trans
      ((congrArg (fun z => uncurry (SSet.yonedaEquiv.symm z)) h).trans (toCore_app F')))
  refine CategoryTheory.Functor.ext
    (fun j => congrArg Core.mk (CategoryTheory.Functor.congr_obj h' j)) fun a b g => ?_
  apply (Core.inclusion _).map_injective
  refine (CategoryTheory.Functor.congr_hom h' g).trans ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-- A value at a vertex of an edge of a simplex of maps. -/
theorem evalVertex_app_map {X : SSet.{0}} (σ : ((ihom (Δ[k] : SSet.{0})).obj X) _⦋l⦌)
    (e : (⦋1⦌ : SimplexCategory) ⟶ ⦋l⦌) (p : (Δ[k] : SSet.{0}) _⦋0⦌) :
    (Canon.evalVertex p X).app (op ⦋1⦌) (((ihom (Δ[k] : SSet.{0})).obj X).map e.op σ) =
      (uncurry (SSet.yonedaEquiv.symm σ)).app (op ⦋1⦌)
        (((SSet.const p : (Δ[l] : SSet.{0}) ⟶ Δ[k]).app _ (SSet.stdSimplex.objEquiv.symm e),
          SSet.stdSimplex.objEquiv.symm e) : (Δ[k] : SSet.{0}) _⦋1⦌ × (Δ[l] : SSet.{0}) _⦋1⦌) :=
  congrArg (fun φ : (Δ[l] : SSet.{0}) ⟶ X => φ.app _ (SSet.stdSimplex.objEquiv.symm e))
    (Canon.comp_evalVertex (SSet.yonedaEquiv.symm σ) p)

/-- The arrows of a chain of chains which is a simplex of the classifying diagram. -/
theorem isIso_map_app
    (σ : (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (nerve C)) : SSet.{0}) _⦋l⦌)
    {F : ComposableArrows (ComposableArrows C k) l}
    (hF : (Δ[k] : SSet.{0}) ◁ SSet.yonedaEquiv.symm (F : (nerve (ComposableArrows C k)) _⦋l⦌) ≫
      eval C k = uncurry (SSet.yonedaEquiv.symm σ.1))
    {a b : Fin (l + 1)} (g : a ⟶ b) (r : Fin (k + 1)) : IsIso ((F.map g).app r) := by
  let e : (⦋1⦌ : SimplexCategory) ⟶ ⦋l⦌ := SimplexCategory.mkOfLe a b (leOfHom g)
  refine isIso_of_isInvertibleEdge_edgeMk _ (isInvertibleEdge_of_edge_eq ?_
    ((σ.2 e).map (Canon.evalVertex (SSet.stdSimplex.obj₀Equiv.symm r) (nerve C))))
  refine (evalVertex_app_map σ.1 e _).trans ?_
  rw [← hF]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  show (F.obj a).map (homOfLE le_rfl) ≫ (F.map g).app r = _
  exact (congrArg (· ≫ (F.map g).app r) ((F.obj a).map_id r)).trans (Category.id_comp _)

/-- The space of degree `k` of the classifying diagram of a nerve is the nerve of the groupoid of
chains and isomorphisms. -/
theorem isIso_toCore : IsIso (toCore C k) := by
  have : ∀ d, IsIso ((toCore C k).app d) := fun ⟨⟨l⟩⟩ => by
    refine (isIso_iff_bijective _).2
      ⟨fun F F' h => toCore_app_injective (congrArg Subtype.val h), fun σ => ?_⟩
    obtain ⟨F, hF⟩ := exists_eval_eq (uncurry (SSet.yonedaEquiv.symm σ.1))
    have hiso : ∀ {a b : Fin (l + 1)} (g : a ⟶ b), IsIso (F.map g) := fun g =>
      have := isIso_map_app σ hF g
      NatIso.isIso_of_isIso_app _
    let F' : ComposableArrows (Core (ComposableArrows C k)) l :=
      { obj := fun j => ⟨F.obj j⟩
        map := fun g => ⟨@asIso _ _ _ _ (F.map g) (hiso g)⟩
        map_id := fun j => CoreHom.ext (Iso.ext (F.map_id j))
        map_comp := fun g g' => CoreHom.ext (Iso.ext (F.map_comp g g')) }
    refine ⟨F', Subtype.ext (SSet.yonedaEquiv.symm.injective (uncurry_injective ?_))⟩
    rw [toCore_app]
    exact hF
  exact NatIso.isIso_of_isIso_app _

end InfinityCat.NerveChains

end
