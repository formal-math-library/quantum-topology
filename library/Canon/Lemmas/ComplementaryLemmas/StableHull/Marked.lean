import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Simplicial sets with marked figures

For a family of finite simplicial sets `S i`, a simplicial set `X` can carry a set of marked
figures, each of which is a map `S i ⟶ X`. The marked simplicial sets form a comma category, and
there the small object argument applies to maps out of finite objects.

## Main results

* `ComplementaryLemmas.StableHull.isFinitelyPresentable_marked`
* `ComplementaryLemmas.StableHull.exists_factorization`
-/

universe u

open CategoryTheory Limits Opposite MorphismProperty

namespace ComplementaryLemmas.StableHull

variable {ι : Type} (S : ι → SSet.{u})

/-- The figures of the shapes `S i` in a simplicial set. -/
def figures : SSet.{u} ⥤ Type u where
  obj X := Σ i, (S i ⟶ X)
  map f := ↾fun x => ⟨x.1, x.2 ≫ f⟩

/-- Simplicial sets with marked figures of the shapes `S i`. -/
abbrev Marked := Comma (𝟭 (Type u)) (figures S)

variable {S}

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- Two figures of one stage that agree in a filtered colimit agree at a later stage. -/
theorem exists_map_figure_eq [∀ i, IsFinitelyPresentable.{u} (S i)] {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) {j : J}
    (x y : (figures S).obj (F.obj j))
    (h : (figures S).map (c.ι.app j) x = (figures S).map (c.ι.app j) y) :
    ∃ (k : J) (f : j ⟶ k), (figures S).map (F.map f) x = (figures S).map (F.map f) y := by
  obtain ⟨i, s⟩ := x
  obtain ⟨i', s'⟩ := y
  obtain rfl : i = i' := congrArg Sigma.fst h
  obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (coyoneda.obj (op (S i))) hc) s s').1 (eq_of_heq (Sigma.mk.inj h).2)
  exact ⟨k, f, congrArg (Sigma.mk i) hf⟩

/-- Maps of marked simplicial sets on marked figures. -/
theorem hom_left_apply {X Y : Marked S} (φ : X ⟶ Y) (t : X.left) :
    Y.hom (φ.left t) = (figures S).map φ.right (X.hom t) :=
  ConcreteCategory.congr_hom φ.w t

/-- A simplicial set that is finitely presentable, with at most one marked figure, is finitely
presentable among the marked ones. -/
instance isFinitelyPresentable_marked [∀ i, IsFinitelyPresentable.{u} (S i)] (A : Marked S)
    [Subsingleton A.left] [IsFinitelyPresentable.{u} A.right] : IsFinitelyPresentable.{u} A := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  have hr := isColimitOfPreserves (Comma.snd (𝟭 (Type u)) (figures S)) hc
  have hl := isColimitOfPreserves (Comma.fst (𝟭 (Type u)) (figures S)) hc
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) (fun j x y h => ?_)
  · obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hr (CommaMorphism.right x)
    rcases isEmpty_or_nonempty A.left with hA | ⟨⟨a⟩⟩
    · exact ⟨j, { left := ↾fun a => hA.elim a, right := p, w := by ext a; exact hA.elim a },
        CommaMorphism.ext (by ext a; exact hA.elim a) hp.symm⟩
    · obtain ⟨j', m, hm⟩ := Types.jointly_surjective_of_isColimit hl (CommaMorphism.left x a)
      let f := IsFiltered.leftToMax j j'
      let f' := IsFiltered.rightToMax j j'
      have hm' : (c.ι.app _).left ((F.map f').left m) = CommaMorphism.left x a :=
        (ConcreteCategory.congr_hom (congrArg CommaMorphism.left (c.w f')) m).trans hm
      have hp' : (p ≫ (F.map f).right) ≫ (c.ι.app _).right = CommaMorphism.right x := by
        rw [Category.assoc]
        exact (congrArg (p ≫ ·) (congrArg CommaMorphism.right (c.w f))).trans hp
      obtain ⟨k, g, hg⟩ := exists_map_figure_eq hr ((F.obj _).hom ((F.map f').left m))
        ((figures S).map (p ≫ (F.map f).right) (A.hom a)) (by
          refine (hom_left_apply (c.ι.app _) _).symm.trans ?_
          refine (congrArg c.pt.hom hm').trans ((hom_left_apply x a).trans ?_)
          rw [← hp', Functor.map_comp]
          rfl)
      refine ⟨k, { left := ↾fun _ => (F.map g).left ((F.map f').left m)
                   right := (p ≫ (F.map f).right) ≫ (F.map g).right
                   w := ?_ }, CommaMorphism.ext ?_ ?_⟩
      · ext b
        obtain rfl := Subsingleton.elim a b
        refine (hom_left_apply (F.map g) _).trans (hg.trans ?_)
        rw [Functor.map_comp]
        rfl
      · ext b
        obtain rfl := Subsingleton.elim a b
        exact ((ConcreteCategory.congr_hom (congrArg CommaMorphism.left (c.w g)) _).trans hm').symm
      · refine (Eq.trans (Category.assoc _ _ _) ?_).symm
        exact (congrArg ((p ≫ (F.map f).right) ≫ ·)
          (congrArg CommaMorphism.right (c.w g))).trans hp'
  · obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (coyoneda.obj (op A.right)) hr) (CommaMorphism.right x)
      (CommaMorphism.right y)).1 (congrArg CommaMorphism.right h)
    rcases isEmpty_or_nonempty A.left with hA | ⟨⟨a⟩⟩
    · exact ⟨k, f, CommaMorphism.ext (by ext a; exact hA.elim a) hf⟩
    · obtain ⟨k', f', hf'⟩ := (Types.FilteredColimit.isColimit_eq_iff' hl (CommaMorphism.left x a)
        (CommaMorphism.left y a)).1 (ConcreteCategory.congr_hom (congrArg CommaMorphism.left h) a)
      obtain ⟨l, g, g', e⟩ := IsFiltered.span f f'
      refine ⟨l, f ≫ g, CommaMorphism.ext ?_ ?_⟩
      · ext b
        obtain rfl := Subsingleton.elim a b
        rw [e, Functor.map_comp]
        exact congrArg (F.map g').left hf'
      · rw [Functor.map_comp]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (F.map g).right) hf).trans
          (Category.assoc _ _ _))

/-- **The small object argument for marked simplicial sets.** -/
theorem exists_factorization [∀ i, IsFinitelyPresentable.{u} (S i)] {κ : Type} {A B : κ → Marked S}
    (g : ∀ k, A k ⟶ B k) (hA : ∀ k, IsFinitelyPresentable.{u} (A k)) {X Y : Marked S} (f : X ⟶ Y) :
    ∃ (Z : Marked S) (i : X ⟶ Z) (p : Z ⟶ Y), (ofHoms g).rlp.llp i ∧ (ofHoms g).rlp p ∧
      i ≫ p = f := by
  have : IsCardinalForSmallObjectArgument (ofHoms g) Cardinal.aleph0.{u} :=
    { isSmall := have := small_zero.{u} κ; isSmall_ofHoms g
      preservesColimit := fun i hi f hf => by
        obtain ⟨k⟩ := hi
        have := hA k
        infer_instance }
  have : HasSmallObjectArgument.{u} (ofHoms g) := ⟨.aleph0, inferInstance, inferInstance, this⟩
  let d := factorizationData (ofHoms g).rlp.llp (ofHoms g).rlp f
  exact ⟨d.Z, d.i, d.p, d.hi, d.hp, d.fac⟩

end ComplementaryLemmas.StableHull
