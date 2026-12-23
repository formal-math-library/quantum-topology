import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.HigherCat.Equivariant

/-!
# The pullback of a simplicial set with an action over a trivial fibration

Let a simplicial monoid act on `E` over a simplicial set `B`. The pairs of a simplex of `E` and a
simplex of `B'` over one simplex of `B` carry an action, and their projection to `E` is a weak
equivalence when `B' ⟶ B` lifts against monomorphisms.

## Main results

* `CobordismLurie.TopEq.isWeakEquivalence_pulledFst`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLurie.TopEq

variable {E B B' : SSet.{u}} (f : E ⟶ B) (t : B' ⟶ B)

/-- The pairs of simplices over one simplex of the base. -/
def pulled : SSet.{u} where
  obj c := {x : E.obj c × B'.obj c // f.app c x.1 = t.app c x.2}
  map θ := ↾fun x => ⟨(E.map θ x.1.1, B'.map θ x.1.2),
    (NatTrans.naturality_apply f θ x.1.1).trans
      ((congrArg (B.map θ) x.2).trans (NatTrans.naturality_apply t θ x.1.2).symm)⟩
  map_id c := by
    ext x <;> simp
  map_comp θ τ := by
    ext x <;> simp

/-- The first projection. -/
def pulledFst : pulled f t ⟶ E where
  app _ := ↾fun x => x.1.1
  naturality _ _ _ := rfl

/-- The map to the pairs given by two maps that agree over the base. -/
def pulledLift {A : SSet.{u}} (a : A ⟶ E) (b : A ⟶ B') (w : a ≫ f = b ≫ t) : A ⟶ pulled f t where
  app c := ↾fun x => ⟨(a.app c x, b.app c x), congrArg (fun z => z.app c x) w⟩
  naturality c d θ := by
    ext x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact NatTrans.naturality_apply a θ _
    · exact NatTrans.naturality_apply b θ _

/-- The first projection over a trivial fibration is a weak equivalence. -/
theorem isWeakEquivalence_pulledFst
    (ht : ∀ {A A' : SSet.{u}} (i : A ⟶ A') [Mono i], HasLiftingProperty i t) :
    IsWeakEquivalence (pulledFst f t) := by
  refine CobordismLow.isWeakEquivalence_of_rlp fun {_ A'} i _ => ⟨fun {σ τ} sq => ?_⟩
  let snd' : pulled f t ⟶ B' := { app := fun c => ↾fun x => x.1.2, naturality := fun _ _ _ => rfl }
  have := ht i
  have sq' : CommSq (σ ≫ snd') i t (τ ≫ f) := ⟨by
    rw [← reassoc_of% sq.w]
    ext c a
    exact (σ.app c a).2.symm⟩
  refine ⟨⟨⟨pulledLift f t τ sq'.lift sq'.fac_right.symm, ?_, rfl⟩⟩⟩
  ext c a
  exact Subtype.ext (Prod.ext (congrArg (fun z => z.app c a) sq.w).symm
    (congrArg (fun z => z.app c a) sq'.fac_left))

variable {K : SSet.{u}} [MonObj K] [ModObj K E]
  (hf : ∀ c (g : K.obj c) (e : E.obj c), f.app c (smulApp K E g e) = f.app c e)

/-- The action on the pairs through the first entry. -/
@[reducible]
def pulledAction : ModObj K (pulled f t) where
  smul :=
    { app := fun c => ↾fun x => ⟨(smulApp K E x.1 x.2.1.1, x.2.1.2), (hf c _ _).trans x.2.2⟩
      naturality := fun c d θ => by
        ext x
        exact Subtype.ext (Prod.ext (map_smulApp K E θ x.1 x.2.1.1).symm rfl) }
  one_smul := by
    ext c x
    exact Subtype.ext (Prod.ext (oneApp_smulApp K E x.2.1.1) rfl)
  mul_smul := by
    ext c x
    exact Subtype.ext (Prod.ext (mulApp_smulApp K E _ _ _) rfl)

end CobordismLurie.TopEq
