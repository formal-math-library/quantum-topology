import Canon.InfinityCat.RestrictedFamily
import Canon.LanglandsStatement.HeckeActionOperad
import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily

/-!
# The scalar colours among those of a Hecke action

All categories of sheaves here are linear over complexes of vector spaces.  Among the colours of a
Hecke action the complexes are the scalar ones.  Only scalars go to scalars, so forgetting all other
colours is a functor to the category of operators of the commutative operad, and families of sheaves
restrict to the scalars.  Over the commutative operad, with every space a point, the family of
sheaves is that of modules over algebras with tensor product, which both sides of the correspondence
share.

## Main definitions

* `LanglandsStatement.HeckeActionOperad.scalarPart`: the functor to pointed finite sets.
* `LanglandsStatement.HeckeActionOperad.scalarEmbedding`: its kept positions.
* `LanglandsStatement.scalarFamily k`: the family over the scalar operations, with `proj`.
-/

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsStatement

namespace HeckeActionOperad

/-- The scalar colours of a tuple, as a pointed finite set.  They stand for the complexes by which
all categories of sheaves here are linear.  A family of sheaves restricts to its complexes along
this functor: the colours of the factorisation part and the module are forgotten, and a scalar that
acts on the module goes to the base point.  Only scalars are multiplied to scalars, in any order, so
they form the commutative operad, and pointed finite sets are its category of operators.

See more: gaitsgory-outline-gl2 p.34 ; lurie-ha p.506
Convention: an auxiliary functor; the cited pages define the actions that it serves. It keeps the scalars alone, which are complexes and commute, so fibres have no order; all else, and a scalar that acts, goes to the base point. The structure map of the operad, which keeps every colour, is `toFinPtd`. -/
def scalarPart : HeckeActionOperad.{w} ⥤ FinPtd.{w} where
  obj X := MarkedFin.collapse.obj X.scalars
  map f := MarkedFin.collapse.map f.scalars
  map_id X := MarkedFin.collapse.map_id X.scalars
  map_comp f g := MarkedFin.collapse.map_comp f.scalars g.scalars

/-- A position goes to a scalar colour exactly when it is one and goes there. -/
lemma positionsMap_eq_scalar {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) (p : Fin X.positions)
    (b : Fin Y.scalars.card) :
    positionsMap f p = some (Fin.natAdd Y.points.index.card b.castSucc) ↔
      ∃ a : Fin X.scalars.card, Fin.natAdd X.points.index.card a.castSucc = p ∧
        (f.scalars a).elem? = some b := by
  induction p using Fin.addCases with
  | left a =>
    rw [positionsMap, Fin.addCases_left]
    constructor
    · intro h
      split at h
      · exact absurd (Fin.natAdd_injective _ _ (Option.some_injective _ h))
          (Fin.castSucc_lt_last b).ne'
      · obtain ⟨c, -, hcb⟩ := Option.map_eq_some_iff.1 h
        have := congrArg Fin.val hcb
        simp at this
        omega
    · rintro ⟨a', ha', -⟩
      have := congrArg Fin.val ha'
      simp at this
      omega
  | right i =>
    rw [positionsMap, Fin.addCases_right]
    induction i using Fin.lastCases with
    | last =>
      simp only [MarkedPos.keepMap, Fin.lastCases_last, Option.map_some, Option.some.injEq]
      constructor
      · exact fun h => absurd (Fin.natAdd_injective _ _ h) (Fin.castSucc_lt_last b).ne'
      · rintro ⟨a', ha', -⟩
        exact absurd (Fin.natAdd_injective _ _ ha') (Fin.castSucc_lt_last a').ne
    | cast j =>
      rw [MarkedPos.keepMap, Fin.lastCases_castSucc]
      constructor
      · intro h
        refine ⟨j, rfl, ?_⟩
        rcases hj : f.scalars j with _ | ⟨⟩ | l <;> rw [hj] at h
        · cases h
        · exact absurd (Fin.natAdd_injective _ _ (Option.some_injective _ h))
            (Fin.castSucc_lt_last b).ne'
        · exact congrArg some
            (Fin.castSucc_injective _ (Fin.natAdd_injective _ _ (Option.some_injective _ h)))
      · rintro ⟨a, ha, hb⟩
        obtain rfl := Fin.castSucc_injective _ (Fin.natAdd_injective _ _ ha)
        rcases hj : f.scalars a with _ | ⟨⟩ | l <;> rw [hj] at hb
        · cases hb
        · cases hb
        · cases hb
          rfl

/-- The scalar colours as kept positions. -/
def scalarEmbedding : PositionEmbedding scalarPart.{w} toFinPtd.{w} (𝟭 FinPtd.{w}) where
  toFun X (i : Fin X.scalars.card) := (Fin.natAdd X.points.index.card i.castSucc : Fin X.positions)
  strictMono _ := (Fin.strictMono_natAdd _).comp Fin.strictMono_castSucc
  map_eq_some f p b := positionsMap_eq_scalar f p b

/-- The operations of Hecke actions with a scalar output. -/
abbrev ScalarOperation : Type w :=
  KeptOperation scalarEmbedding.{w}

end HeckeActionOperad

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The points over the operations of the commutative operad: an operation and an algebra. -/
abbrev scalarPoints : SSet.{u + 1} :=
  nerve (Operation (𝟭 FinPtd.{u + 1})) ⊗ animatedAlgebras k

/-- The modules over algebras as a family over pointed finite sets: over a tuple, a tuple of
families of modules over the dg points of algebras, and along an operation base change and tensor
product. -/
abbrev scalarFamily : SSet.{u + 1} :=
  correspondenceFamily
    (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) (toAnimated k) ≫
      fst _ _)
    (pullback.snd (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) (toAnimated k))
    (moduleFamilyProj k)

/-- The family lies over pointed finite sets. -/
abbrev scalarFamily.proj : scalarFamily k ⟶ nerve FinPtd.{u + 1} :=
  correspondenceFamily.proj _ _ _

end LanglandsStatement
