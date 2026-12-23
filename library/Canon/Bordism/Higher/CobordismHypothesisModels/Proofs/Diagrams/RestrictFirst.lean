import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.StrictDiagrams
import Canon.Lemmas.CobordismGeneral.Localisation.DiagramFunctor

/-!
# Restricting coherent diagrams along chains

A chain `c₀ → ⋯ → cₘ` in a small category `J` restricts a coherent functor on `J × [m]` to one on
`[m]` along `t ↦ (c t, t)`.  The limit over the objects under `c₀` maps to the limit of the
restriction, naturally in the pair of the chain and the diagram, by weak homotopy equivalences.

## Main definitions and results

* `CobordismGeneral.Models.evalChain J I`: the restriction, a map of simplicial sets.
* `CobordismGeneral.Models.restrictFirst`: the comparison of the strict diagrams.
* `CobordismGeneral.Models.isWeakEquivalence_restrictFirst`.
-/

open CategoryTheory Opposite Simplicial Limits MonoidalCategory HigherCat
open CobordismGeneral.Localisation (bigNerve)
open CobordismGeneral.FirstVertex (firstObject)

universe u v w

open CobordismGeneral.CoherentLimits

namespace CobordismGeneral.Models

variable {J : Type} [SmallCategory J]

/-- A functor to the objects under `j`, from a functor and a natural family of arrows out of
`j`. -/
def underLift {Q : Type u} [Category.{v} Q] {j : J} (G : Q ⥤ J)
    (τ : (Functor.const Q).obj j ⟶ G) : Q ⥤ Under j where
  obj q := Under.mk (τ.app q)
  map f := Under.homMk (G.map f) (((τ.naturality f).symm).trans (Category.id_comp _))
  map_id q := Under.UnderMorphism.ext (G.map_id q)
  map_comp f g := Under.UnderMorphism.ext (G.map_comp f g)

/-- The graph of a chain in `J`, with the only object of a point as extra coordinate. -/
def chainGraph {Δ : SimplexCategoryᵒᵖ} (c : (bigNerve.{w} J).obj Δ) :
    Discrete PUnit.{1} × Fin (Δ.unop.len + 1) ⥤ J × Fin (Δ.unop.len + 1) :=
  CategoryTheory.Prod.snd _ _ ⋙ Functor.prod' (c ⋙ AsSmall.down) (𝟭 _)

variable (J) (I : Type) [Category.{0} I]

/-- A chain in `J` restricts a coherent diagram on `J` to one on a point. -/
def evalChain :
    bigNerve.{w} J ⊗ coherentDiagrams J I ⟶ coherentDiagrams (Discrete PUnit.{1}) I where
  app _ := ↾fun x => x.2.restrict (chainGraph x.1)
  naturality _ _ _ := rfl

/-- The index of the strict diagram of a chain and a simplex: the simplex with the first object
of the chain. -/
def firstPair (Y : SSet.{w + 1}) : (bigNerve.{w} J ⊗ Y).Elements ⥤ Y.Elements × J :=
  Functor.prod' (CategoryOfElements.map (SemiCartesianMonoidalCategory.snd _ _))
    (CategoryOfElements.map (SemiCartesianMonoidalCategory.fst _ _) ⋙ firstObject _ ⋙ AsSmall.down)

/-- The value at the first index of the strict diagram of a coherent diagram with a chain. -/
def rigidifyFirst : (bigNerve.{w} J ⊗ coherentDiagrams J I).Elements ⥤ I ⥤ SSet.{w} :=
  firstPair J _ ⋙ Functor.uncurry.obj (rigidify J I)

variable {J I}

/-- A chain as a functor to the objects under its first object. -/
def underChain {m : ℕ} (c : ComposableArrows (AsSmall.{w + 1} J) m) :
    Under (Discrete.mk PUnit.unit : Discrete PUnit.{1}) × Fin (m + 1) ⥤
      Under (AsSmall.down.obj (c.obj 0)) × Fin (m + 1) :=
  CategoryTheory.Prod.snd _ _ ⋙
    Functor.prod' (underLift (c ⋙ AsSmall.down)
      { app := fun t => (c.map (homOfLE (Fin.zero_le t))).down
        naturality := fun t _ f => (Category.id_comp _).trans (congrArg ULift.down
          (c.map_comp (homOfLE (Fin.zero_le t)) f)) }) (𝟭 _)

/-- From the limit over the objects under the first object of a chain to the limit of the
restriction along the chain. -/
def restrictFirst :
    rigidifyFirst J I ⟶ CategoryOfElements.map (evalChain J I) ⋙ rigidifyPoint where
  app x := (x.2.2.restrict (underProj J (AsSmall.down.obj (x.2.1.obj 0)) x.1.unop.len)).limRestrict
    (underChain x.2.1)
  naturality := by
    rintro ⟨Δ, c, σ⟩ ⟨Δ', y⟩ ⟨(θ : Δ ⟶ Δ'), h⟩
    change (bigNerve.{w} J ⊗ coherentDiagrams J I).map θ (c, σ) = y at h
    subst h
    let c₀ : J := (AsSmall.down.obj (c.obj 0))
    let D := σ.restrict (underProj J c₀ Δ.unop.len)
    let f : c₀ ⟶ AsSmall.down.obj (c.obj (θ.unop.toOrderHom 0)) :=
      (c.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫ 𝟙 _).down
    let c' : ComposableArrows (AsSmall.{w + 1} J) Δ'.unop.len := (bigNerve.{w} J).map θ c
    have key : underChain c' ⋙ (Under.map f).prod (𝟭 _) ⋙ prodOp (Under c₀) θ.unop =
        prodOp (Under (Discrete.mk PUnit.unit : Discrete PUnit.{1})) θ.unop ⋙ underChain c := by
      let G : Fin (Δ'.unop.len + 1) ⥤ J :=
        θ.unop.toOrderHom.monotone.functor ⋙ c ⋙ AsSmall.down
      let τ : (Functor.const _).obj c₀ ⟶ G :=
        { app := fun t => (c.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom t)))).down
          naturality := fun t t' e => (Category.id_comp _).trans (congrArg ULift.down
            (c.map_comp (homOfLE (Fin.zero_le (θ.unop.toOrderHom t)))
              (θ.unop.toOrderHom.monotone.functor.map e))) }
      let τ' : (Functor.const _).obj c₀ ⟶ G :=
        { app := fun t => f ≫ (c'.map (homOfLE (Fin.zero_le t))).down
          naturality := fun t t' e => (Category.id_comp _).trans (((congrArg (f ≫ ·)
            (congrArg ULift.down (c'.map_comp (homOfLE (Fin.zero_le t)) e)))).trans
              (Category.assoc _ _ _).symm) }
      have hτ : τ' = τ := by
        refine NatTrans.ext (funext fun t => ?_)
        change ((c.map _).down ≫ 𝟙 _) ≫ _ = _
        rw [Category.comp_id]
        exact (congrArg ULift.down (c.map_comp (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))
          (θ.unop.toOrderHom.monotone.functor.map (homOfLE (Fin.zero_le t))))).symm
      exact congrArg (fun ρ => CategoryTheory.Prod.snd _ _ ⋙
        Functor.prod' (underLift G ρ) θ.unop.toOrderHom.monotone.functor) hτ
    exact eq_of_heq (congr_arg_heq D.limRestrict key)

/-- The comparison is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_restrictFirst (x : (bigNerve.{w} J ⊗ coherentDiagrams J I).Elements)
    (d : I) : IsWeakEquivalence ((restrictFirst.app x).app d) := by
  obtain ⟨Δ, c, σ⟩ := x
  let o : Under (Discrete.mk PUnit.unit : Discrete PUnit.{1}) × Fin (Δ.unop.len + 1) :=
    (Under.mk (𝟙 _), 0)
  let D := σ.restrict (underProj J (AsSmall.down.obj (c.obj 0)) Δ.unop.len)
  refine (((σ.restrict (chainGraph c)).restrict (underProj _ _ _)).isWeakEquivalence_evalInitial
    (underInitial (Discrete PUnit.{1}) ⟨PUnit.unit⟩ Δ.unop.len) d).of_comp_right ?_
  have e : D.limRestrict (underChain c) ≫ (D.restrict (underChain c)).evalInitial (o := o) = _ :=
    limRestrict_evalInitial D (underChain c) o
  have ho : IsInitial ((underChain c).obj o) :=
    (underInitial J (AsSmall.down.obj (c.obj 0)) Δ.unop.len).ofIso (eqToIso (Prod.ext
      (congrArg Under.mk (congrArg ULift.down (c.map_id 0)).symm) rfl))
  exact (congrArg (fun τ => IsWeakEquivalence (NatTrans.app τ d)) e).mpr
    (CoherentFunctor.isWeakEquivalence_evalInitial _ ho d)

end CobordismGeneral.Models
