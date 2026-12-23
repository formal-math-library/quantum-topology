/-
The powers of a symmetric monoidal infinity-category at the identity of `⟨1⟩`.
-/
import Canon.HigherCat.AlgGamma
import Canon.Lemmas.InfinityCat.TruthValues

/-!
# The first power at the identity

The members of the first power of a symmetric monoidal infinity-category are indexed by the maps of
pointed finite sets out of `⟨1⟩`.  The member at the identity lies over the set of cells itself: the
smash product with `{*, 1}` on the left changes nothing, on the nose.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace FinPtd

/-- The smash product with `{*, 1}` on the left is the identity functor of the category of pointed
finite sets. -/
theorem sectR_comp_smash : Prod.sectR (of.{u} 1) FinPtd.{u} ⋙ smash = 𝟭 FinPtd.{u} := by
  refine CategoryTheory.Functor.ext (fun n => ULift.ext _ _ (Nat.one_mul _)) fun m n f => ?_
  funext (i : Fin (1 * m.card))
  have h : (finProdFinEquiv.symm i).2 = Fin.cast (Nat.one_mul _) i :=
    Fin.ext (Nat.mod_eq_of_lt (i.2.trans_eq (Nat.one_mul _)))
  have e : ((Prod.sectR (of.{u} 1) FinPtd.{u} ⋙ smash).map f) i =
      (f (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv ((finProdFinEquiv.symm i).1, y) :=
    rfl
  refine e.trans ?_
  refine Eq.trans ?_ (congrArg (fun o => Option.bind o _) (eqToHom_apply _ i)).symm
  refine Eq.trans ?_ (congrArg (fun o => Option.bind (f o) _) h)
  change _ = (f (finProdFinEquiv.symm i).2).bind _
  cases f (finProdFinEquiv.symm i).2 with
  | none => rfl
  | some y =>
    refine Eq.trans ?_ (eqToHom_apply (m := n) (n := of (1 * n.card))
      (ULift.ext _ _ (Nat.one_mul _).symm) y).symm
    refine congrArg some (Fin.ext ?_)
    change y.1 + n.card * (finProdFinEquiv.symm i).1.1 = y.1
    rw [Subsingleton.elim (finProdFinEquiv.symm i).1 0]
    rfl

end FinPtd

/-- A constant simplex paired with a simplex of the nerve of `B` is the simplex of the nerve of the
product with this constant first component. -/
theorem lift_const_comp_nerveProd {A B : Type u} [Category.{0} A] [Category.{0} B] (x : A) :
    lift (SSet.const (nerveEquiv.symm x)) (𝟙 (nerve B)) ≫ nerveProd A B =
      nerveMap (Prod.sectR x B) := by
  ext j σ
  rfl

/-- At the identity of `⟨1⟩` the projection that the first power has to lie over is the cut map. -/
theorem lift_const_comp_gammaBase (n : ℕ) :
    lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))))) (𝟙 _) ≫
      gammaBase.{u} n (1 : ℕ) = NDelta.cut n := by
  have h := lift_const_comp_nerveProd (B := (DeltaN.{u} n)ᵒᵖ)
    (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ))))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact congrArg (fun F => nerveMap (DeltaN.cut.{u} n ⋙ F)) FinPtd.sectR_comp_smash

end InfinityCat
