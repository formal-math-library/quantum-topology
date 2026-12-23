import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.CoreHomotopy
import Canon.Lemmas.InfinityCat.Multilinear.Substitution
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects

/-!
# Universal multilinear operations are homotopy coCartesian

Let `e` be a morphism of families of presentable quasicategories whose operations are universal
among multilinear maps.  Composition with `e` is then, over every map of pointed finite sets, a
product of homotopy equivalences between cores of quasicategories of multilinear maps, so `e` is
homotopy coCartesian over pointed finite sets.  Hence its edge of `PrLTensor` is coCartesian.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.15.

## Main definitions

* `InfinityCat.PresentableFamily.IsUniversalHom e`: every operation of `e` is universal.

## Main results

* `InfinityCat.PresentableFamily.isHomotopyCoCartesian`: the criterion.
* `InfinityCat.PrLTensor.isCoCartesianEdge_of_isUniversalHom`: the same for the operad.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- The values of a restricted simplex of maps. -/
theorem CatFamily.evalSimplex_pre {A B E : SSet.{u}} (g : A ⟶ B) {d : SimplexCategoryᵒᵖ}
    (t : (sHom B E).obj d) (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : A.obj c) :
    CatFamily.evalSimplex (((MonoidalClosed.pre g).app E).app d t) c f x =
      CatFamily.evalSimplex t c f (g.app c x) := by
  have h := ConcreteCategory.congr_hom (congr_app (MonoidalClosed.id_tensor_pre_app_comp_ev g E) c)
    (show (A ⊗ (ihom B).obj E : SSet.{u}).obj c from (x, ((ihom B).obj E).map f t))
  have e : ∀ (F : SSet.{u}) (s : (sHom F E).obj d) (y : F.obj c), CatFamily.evalSimplex s c f y = ((ihom.ev F).app E).app c (show (F ⊗ (ihom F).obj E : SSet.{u}).obj c from (y, ((ihom F).obj E).map f s)) := by
    intro F s y
    exact (congrArg (fun k => CatFamily.evalSimplex s c k y) (Category.comp_id f)).symm
  refine (e A (((MonoidalClosed.pre g).app E).app d t) x).trans ?_
  refine Eq.trans ?_ (e B t (g.app c x)).symm
  have n := NatTrans.naturality_apply ((MonoidalClosed.pre g).app E) f t
  rw [← n]
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  exact h

namespace PresentableFamily

variable {X Y Z : subcategory.{w, u}.Obj}

/-- The map of inputs by which a morphism composes with operations out of its target. -/
abbrev substitution (e : X ⟶ Y) {n : ℕ} (β : Fin (toCatFamily Y).card → Option (Fin n))
    (k : Fin n) :
    (toCatFamily X).inputs (CatFamily.compIndex (CatFamily.index e.1) β) k ⟶
      (toCatFamily Y).inputs β k :=
  piSSetLift fun p : {j // β j = some k} =>
    CatFamily.restrictInputs (toCatFamily X) (CatFamily.index e.1) β k p ≫
      CatFamily.operation e.1 p.1

/-- The values of the constant simplex of a morphism: its operations. -/
theorem evalSimplex_constSimplex (e : X ⟶ Y) (j : Fin (toCatFamily Y).card)
    (d c : SimplexCategoryᵒᵖ) (f : d ⟶ c)
    (x : ((toCatFamily X).inputs (CatFamily.index e.1) j).obj c) :
    CatFamily.evalSimplex ((CoherentNerve.constSimplex e d).1.2 j).1 c f x =
      (CatFamily.operation e.1 j).app c x := by
  change CatFamily.evalSimplex (e.1.2 j).1 c ((d.unop.const ⦋0⦌ 0).op ≫ f) x = _
  obtain ⟨g, hg⟩ := (homEquiv' _ _).surjective (e.1.2 j).1
  change _ = ((homEquiv' _ _).symm (e.1.2 j).1).app c x
  rw [← hg, Equiv.symm_apply_apply]
  rfl

/-- Every operation of `e` is universal among multilinear maps. -/
def IsUniversalHom (e : X ⟶ Y) : Prop :=
  ∀ j, IsUniversalMultilinear.{w} (Y := fun _ : Unit => (toCatFamily Y).member j)
    (piSSetLift fun _ => CatFamily.operation e.1 j)

/-- Substitution of universal operations is universal. -/
theorem IsUniversalHom.isUniversalMultilinear_substitution {e : X ⟶ Y} (he : IsUniversalHom e)
    {n : ℕ} (β : Fin (toCatFamily Y).card → Option (Fin n)) (k : Fin n) :
    IsUniversalMultilinear.{w} (substitution e β k) := by
  let α := CatFamily.index e.1
  let ι' := {i // CatFamily.compIndex α β i = some k}
  choose π hπ hπ' using fun i : ι' => Option.bind_eq_some_iff.1 i.2
  let Q : ι' → {j // β j = some k} := fun i => ⟨π i, hπ' i⟩
  let σ : ∀ p : {j // β j = some k}, {i // α i = some p.1} → {i : ι' // Q i = p} := fun p i =>
    ⟨⟨i.1, (congrArg (Option.bind · β) i.2).trans p.2⟩, Subtype.ext (Option.some.inj
      ((hπ ⟨i.1, (congrArg (Option.bind · β) i.2).trans p.2⟩).symm.trans i.2))⟩
  have hσ : ∀ p, Function.Bijective (σ p) := fun p =>
    ⟨fun i i' h => Subtype.ext (congrArg (fun q => q.1.1) h), fun q =>
      ⟨⟨q.1.1, (hπ q.1).trans (congrArg some (congrArg Subtype.val q.2))⟩, rfl⟩⟩
  have h := InfinityCat.isUniversalMultilinear_substitution.{w}
    (X := fun i : ι' => (toCatFamily X).member i.1)
    (Y := fun p : {j // β j = some k} => (toCatFamily Y).member p.1) Q
    (fun p => piSSetLift (X := fun i : {i // α i = some p.1} => (toCatFamily X).member i.1)
        (fun i => piSSetProj (X := fun q : {i : ι' // Q i = p} => (toCatFamily X).member q.1.1)
          (σ p i)) ≫
        CatFamily.operation e.1 p.1)
  have key : substitution e β k = piSSetLift (fun p => piSSetLift (fun q : {i : ι' // Q i = p} =>
      piSSetProj (X := fun i : ι' => (toCatFamily X).member i.1) q.1) ≫
      piSSetLift (X := fun i : {i // α i = some p.1} => (toCatFamily X).member i.1)
        (fun i => piSSetProj (X := fun q : {i : ι' // Q i = p} => (toCatFamily X).member q.1.1)
          (σ p i)) ≫ CatFamily.operation e.1 p.1) := rfl
  rw [key]
  refine h fun p => ?_
  have hc := (isUniversalMultilinear_reindex.{w}
    (X := fun q : {i : ι' // Q i = p} => (toCatFamily X).member q.1.1) (hσ p)).comp (he p.1)
  refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_) hc
  exact piSSet_hom_ext fun _ => rfl

/-- **A morphism with universal operations is homotopy coCartesian over pointed finite sets.** -/
theorem isHomotopyCoCartesian {e : X ⟶ Y} (he : IsUniversalHom e) :
    CoherentNerve.IsHomotopyCoCartesian indexFunctor.{w, u} e := by
  intro Z β K S a b₀ bS ha hb₀ hbS h0 h1
  let γ : Fin (toCatFamily X).card → Option (Fin (toCatFamily Z).card) :=
    CatFamily.compIndex (CatFamily.index e.1) β
  choose R hR hR' using fun k => he.isUniversalMultilinear_substitution β k
    ((toCatFamily Z).member k) fun _ hL => (Z.2 k).isPresentable.hasColimitsOfShape hL
  choose ψ H L hH₀ hH₁ hL₀ hL₁ using fun k => (hR' k).exists_homotopy_inverse_coreMap
  have : ∀ k, KanComplex (core (operations Y Z β k : SSet.{u}) : SSet.{u}) :=
    fun k => kanComplex_core _
  have : ∀ k, KanComplex (core (operations X Z γ k : SSet.{u}) : SSet.{u}) :=
    fun k => kanComplex_core _
  have : KanComplex (overSpace Y Z β) := kanComplex_piSSet _
  have : KanComplex (overSpace X Z γ) := kanComplex_piSSet _
  let φ : overSpace Y Z β ⟶ overSpace X Z γ :=
    piSSetLift fun k => piSSetProj k ≫ coreMap (R k)
  have hφ : φ ≫ overSpaceIncl γ = overSpaceIncl β ≫ CoherentNerve.sPrecomp e Z := by
    ext d s
    refine Subtype.ext (CatFamily.mapObj_ext rfl fun j c f x => ?_)
    have hj := congrArg (fun g => g.app d (s j).1) (hR j)
    refine (congrArg (fun t => CatFamily.evalSimplex t c f x) hj).trans ?_
    refine (CatFamily.evalSimplex_pre (substitution e β j) (s j).1.1 c f x).trans ?_
    exact congrArg (CatFamily.evalSimplex (s j).1.1 c f) (funext fun p =>
      (evalSimplex_constSimplex e p.1 d c f _).symm)
  obtain ⟨a', rfl⟩ := exists_lift_overSpace β a ha
  obtain ⟨b₀', rfl⟩ := exists_lift_overSpace γ b₀ hb₀
  obtain ⟨bS', rfl⟩ := exists_lift_overSpace γ bS hbS
  have : ∀ d, Mono ((overSpaceIncl (X := X) (Y := Z) γ).app d) := fun d =>
    (mono_iff_injective _).2 (overSpaceIncl_app_injective γ d)
  have : Mono (overSpaceIncl (X := X) (Y := Z) γ) := NatTrans.mono_of_mono_app _
  have h0' : ι₀ ≫ bS' = S.ι ≫ b₀' := by
    rw [← cancel_mono (overSpaceIncl γ), Category.assoc, h0, Category.assoc]
  have h1' : ι₁ ≫ bS' = a' ≫ φ := by
    rw [← cancel_mono (overSpaceIncl γ), Category.assoc, Category.assoc, hφ]
    ext d s
    exact h1 d s
  obtain ⟨y, b, hy, hb₀', hbS', hb₁'⟩ := exists_extension_of_homotopyEquiv φ
    (piSSetLift fun k => piSSetProj k ≫ ψ k)
    (piSSetLift fun k => piSSetProj k ▷ Δ[1] ≫ H k)
    (piSSet_hom_ext fun k => by
      ext d s
      exact congrArg (fun g => g.app d (s k)) (hH₀ k))
    (piSSet_hom_ext fun k => by
      ext d s
      exact congrArg (fun g => g.app d (s k)) (hH₁ k))
    (piSSetLift fun k => piSSetProj k ▷ Δ[1] ≫ L k)
    (piSSet_hom_ext fun k => by
      ext d s
      exact congrArg (fun g => g.app d (s k)) (hL₀ k))
    (piSSet_hom_ext fun k => by
      ext d s
      exact congrArg (fun g => g.app d (s k)) (hL₁ k))
    S a' b₀' bS' h0' h1'
  refine ⟨y ≫ overSpaceIncl β, b ≫ overSpaceIncl γ, fun d k i => rfl, ?_, ?_, ?_, fun d k => ?_⟩
  · rw [reassoc_of% hy]
  · rw [reassoc_of% hb₀']
  · rw [reassoc_of% hbS']
  · exact congrArg (fun g => g.app d k)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ overSpaceIncl γ) hb₁')).trans
        ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) hφ).trans (Category.assoc _ _ _).symm)))

end PresentableFamily

/-- **The edge of a morphism with universal operations is coCartesian.** -/
theorem PrLTensor.isCoCartesianEdge_of_isUniversalHom {X Y : PresentableFamily.subcategory.{w, u}.Obj}
    (e : X ⟶ Y) (he : PresentableFamily.IsUniversalHom e) :
    IsCoCartesianEdge PrLTensor.proj.{w, u}
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _
        (ComposableArrows.mk₁ e)) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian
    PresentableFamily.indexFunctor.{w, u} PresentableFamily.isConstantOnEdges_indexFunctor
    PrLTensor.proj.{w, u} (fun _ _ => rfl) e (PresentableFamily.isHomotopyCoCartesian he)

end InfinityCat
