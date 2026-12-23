import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.HigherCat.DeloopingSpaceKMonoidal
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# The nerve of a commutative group as a monoidal higher category with one cell

The nerve of a commutative group `A`, regarded as a constant 1-uple simplicial space, is an
`(∞, 1)`-category with one object and one cell over it. Its endomorphisms are the elements of `A`,
all of them given by that cell with different paths at its ends. The addition of `A` makes it
symmetric monoidal, and its bar construction is a monoidal structure. So its unit object has one
endomorphism for every element of `A`, although it has one cell only.

## Main definitions and results

* `ComplementaryLemmas.groupNerveGamma N A`: the functor from Segal's category `Γ`, a symmetric monoidal
  complete `N`-fold Segal space (`ComplementaryLemmas.isSymmetricMonoidalComplete_groupNerveGamma`).
* `ComplementaryLemmas.groupNerveMonoidal A`: the monoidal structure on the constant space.
* `ComplementaryLemmas.groupNerveArrow x y a`: the arrow of an element `a`.
* `ComplementaryLemmas.bijective_groupNerveArrow`: the classes of arrows are the elements.
-/

open CategoryTheory Simplicial Opposite Limits

namespace ComplementaryLemmas

open HigherCat

variable (N : ℕ) (A : Type) [AddCommGroup A]

/-- The functor from Segal's category `Γ` whose value at `⟨m⟩` is the constant space on the nerve
of the group of `m`-tuples. -/
def groupNerveGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} N :=
  gammaMon.obj (AddCommMonCat.of A) ⋙ MonCat.toCat ⋙ nerveFunctor ⋙ Functor.const _

/-- The chain of `m`-tuples whose entries form given chains. -/
def groupNerveChain (m : ℕ) {n : ℕ}
    (F : Fin m → ComposableArrows (SingleObj (Multiplicative (Fin 1 → A))) n) :
    ComposableArrows (SingleObj (Multiplicative (Fin m → A))) n where
  obj _ := SingleObj.star _
  map f := Multiplicative.ofAdd fun β : Fin m =>
    Multiplicative.toAdd (α := Fin 1 → A) ((F β).map f) 0
  map_id i := congrArg Multiplicative.ofAdd (funext fun β =>
    congrArg (fun g : Multiplicative (Fin 1 → A) => Multiplicative.toAdd g 0) ((F β).map_id i))
  map_comp f g := congrArg Multiplicative.ofAdd (funext fun β =>
    congrArg (fun g : Multiplicative (Fin 1 → A) => Multiplicative.toAdd g 0) ((F β).map_comp f g))

/-- The functor is a symmetric monoidal complete fold Segal space: a tuple is its entries. -/
theorem isSymmetricMonoidalComplete_groupNerveGamma :
    IsSymmetricMonoidalComplete (groupNerveGamma N A) := by
  have hc : ∀ m, IsCompleteNFoldSegal ((groupNerveGamma N A).obj m) := fun m =>
    have : SSet.KanComplex (nerve (SingleObj (Multiplicative (Fin m → A)))) :=
      kanComplex_nerve_of_groupoid _
    isCompleteNFoldSegal_const_of_kanComplex N
      (nerve (SingleObj (Multiplicative (Fin m → A))))
  refine ⟨⟨fun m => (hc m).1, fun m K => ?_⟩, hc⟩
  let Y := ((groupNerveGamma N A).obj (1 : ℕ)).obj K
  let r := Pi.lift fun β : Fin m =>
    ((groupNerveGamma N A).map (SegalGamma.segalMorphism m β)).app K
  let s : (∏ᶜ fun _ : Fin m => Y) ⟶ ((groupNerveGamma N A).obj m).obj K :=
    { app := fun n => ↾fun x => groupNerveChain A m fun β => (Pi.π (fun _ : Fin m => Y) β).app n x
      naturality := fun n n' θ => ConcreteCategory.hom_ext _ _ fun x =>
        congrArg (groupNerveChain A m) (funext fun β =>
          NatTrans.naturality_apply (Pi.π (fun _ : Fin m => Y) β) θ x) }
  have hrs : r ≫ s = 𝟙 _ := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine congrArg Multiplicative.ofAdd (funext fun β => ?_)
    have h : (Pi.π (fun _ : Fin m => Y) β).app n (r.app n x) =
        (((groupNerveGamma N A).map (SegalGamma.segalMorphism m β)).app K).app n x :=
      congr($(NatTrans.congr_app (Pi.lift_π
        (fun β : Fin m => ((groupNerveGamma N A).map (SegalGamma.segalMorphism m β)).app K) β) n) x)
    have h' : ∀ F G : ComposableArrows (SingleObj (Multiplicative (Fin 1 → A))) n.unop.len, F = G →
        Multiplicative.toAdd (α := Fin 1 → A) (F.map f) 0 =
          Multiplicative.toAdd (α := Fin 1 → A) (G.map f) 0 := by
      rintro F _ rfl
      rfl
    exact (h' _ _ h).trans (gammaPush_segalMorphism m β _ _)
  have hsr : s ≫ r = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine congrArg Multiplicative.ofAdd (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact gammaPush_segalMorphism m β _ _
  have : IsIso r := ⟨s, hrs, hsr⟩
  exact isWeakEquivalence_of_isIso r

/-- The nerve of `A`, as a constant 1-uple simplicial space. -/
abbrev groupNerveSpace : NUpleSimplicialSpace.{0} 1 :=
  NUpleSimplicialSpace.const 1 (nerve (SingleObj (Multiplicative (Fin 1 → A))))

/-- The monoidal structure of the constant space on the nerve of `A`, given by the addition. -/
def groupNerveMonoidal : KTuplyMonoidalStructure 1 (groupNerveSpace A) where
  delooping := deloopingSpace (groupNerveGamma 1 A)
  isKMonoidal := isKMonoidal_one_deloopingSpace (isSymmetricMonoidalComplete_groupNerveGamma 1 A)
  shiftIso := NatIso.ofComponents (fun _ => Iso.refl _) fun {K _} _ =>
    congrArg (fun t => NatTrans.app t (op fun i => K.unop i) ≫ 𝟙 _)
      ((SegalGamma.ofSimplex ⋙ groupNerveGamma 1 A).map_id (op ⦋1⦌))

/-- The space has one cell at every multi-index. -/
instance subsingleton_groupNerveSpace (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Subsingleton (((groupNerveSpace A).obj K) _⦋0⦌) :=
  GroupNerve.subsingleton_obj_zero (G := Multiplicative (Fin 1 → A))

variable {A}

/-- The arrow of an element `a`: the one cell, with the constant path at its source and the path
`a` at its target. -/
noncomputable def groupNerveArrow (x y : (groupNerveSpace A).Obj) (a : A) :
    ((groupNerveSpace A).homSpace x y).Obj :=
  GroupNerve.loopPoint (G := Multiplicative (Fin 1 → A))
    (CartesianMonoidalCategory.lift (SSet.const x) (SSet.const y)) (Multiplicative.ofAdd fun _ => a)

/-- Up to homotopy there is one arrow for every element. -/
theorem bijective_groupNerveArrow (x y : (groupNerveSpace A).Obj) :
    Function.Bijective fun a : A =>
      SSet.π₀.mk (X := ((groupNerveSpace A).homSpace x y).obj (op (zeroIndex 0)))
        (groupNerveArrow x y a) := by
  let c := CartesianMonoidalCategory.lift
    (SSet.const x : Δ[0] ⟶ nerve (SingleObj (Multiplicative (Fin 1 → A))))
    (SSet.const y : Δ[0] ⟶ nerve (SingleObj (Multiplicative (Fin 1 → A))))
  refine ⟨fun a b h => ?_, fun t => ?_⟩
  · have e := fun a : A => GroupNerve.arrowElt_loopPoint c
      (Multiplicative.ofAdd (fun _ => a : Fin 1 → A))
    exact congrFun (congrArg Multiplicative.toAdd
      ((e a).symm.trans ((congrArg (GroupNerve.arrowClass c) h).trans (e b)))) 0
  · induction t with | _ v => ?_
    refine ⟨Multiplicative.toAdd (GroupNerve.arrowElt c v) 0, ?_⟩
    refine Eq.trans ?_ (GroupNerve.π₀_mk_eq_mk_loopPoint c v).symm
    refine congrArg (fun g => SSet.π₀.mk (GroupNerve.loopPoint c g)) ?_
    exact congrArg Multiplicative.ofAdd (funext fun i =>
      congrArg (Multiplicative.toAdd (GroupNerve.arrowElt c v)) (Subsingleton.elim 0 i))

end ComplementaryLemmas
