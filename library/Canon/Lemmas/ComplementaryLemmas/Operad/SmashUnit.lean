import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad

/-!
# The unit of the smash product of finite pointed sets

* `sectL_comp_smash`: the smash product with `⟨1⟩` on the right is the identity functor.
* `lift_const_comp_finPointedSmash`: the same for the map of nerves.
* `inert_finPointedSmash`: the smash product of two inert edges is inert.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComplementaryLemmas

/-- The map of pointed sets given by an equality. -/
theorem eqToHom_toFun {a b : FinPointed} (h : a = b) (i : Fin a) :
    (eqToHom h).hom.toFun (some i) = some (Fin.cast h i) := by
  subst h
  rfl

/-- The smash product with `⟨1⟩` on the right is the identity functor. -/
theorem sectL_comp_smash :
    Prod.sectL FinPointed (FinPointed.of 1) ⋙ FinPointed.smash = 𝟭 FinPointed := by
  refine CategoryTheory.Functor.ext (fun n => Nat.mul_one _) fun m n f => ?_
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  obtain _ | (i : Fin (Nat.mul m 1)) := o
  · exact (Pointed.Hom.map_point _).trans (Pointed.Hom.map_point _).symm
  have hm : FinPointed.of (Nat.mul m 1) = m := Nat.mul_one _
  have hn : n = FinPointed.of (Nat.mul n 1) := (Nat.mul_one _).symm
  have hi : (finProdFinEquiv (m := m) (n := 1)).symm i = (Fin.cast hm i, 0) :=
    Prod.ext (Fin.ext (Nat.div_one _)) (Subsingleton.elim _ _)
  change (f.hom.toFun (some ((finProdFinEquiv (m := m) (n := 1)).symm i).1)).bind
      (fun a => some (finProdFinEquiv (m := n) (n := 1)
        (a, ((finProdFinEquiv (m := m) (n := 1)).symm i).2))) =
    (eqToHom hn).hom.toFun (f.hom.toFun ((eqToHom hm).hom.toFun (some i)))
  rw [eqToHom_toFun, hi]
  cases f.hom.toFun (some (Fin.cast hm i)) with
  | none => exact (eqToHom hn).hom.map_point.symm
  | some j =>
    refine Eq.trans (congrArg some (Fin.ext ?_)) (eqToHom_toFun hn j).symm
    exact (Nat.zero_add _).trans (Nat.one_mul _)

/-- The smash product with the vertex `⟨1⟩` on the right is the identity of the nerve. -/
theorem lift_const_comp_finPointedSmash :
    lift (𝟙 finPointedNerve.{u}) (SSet.const (finStarVertex 1)) ≫ Preoperad.finPointedSmash =
      𝟙 finPointedNerve.{u} := by
  ext n x
  exact ULift.ext _ _ (congrArg (x.down ⋙ ·) sectL_comp_smash)

/-- The nerve of the category of finite pointed sets, with its inert edges. -/
def inertEdges : Preoperad.{u} where
  toSSet := finPointedNerve.{u}
  marked := {e | FinPointed.inert e.down.hom}
  degenerate_subset := by
    rintro e ⟨m, hm, f, y, rfl⟩
    obtain rfl : m = 0 := by omega
    have key (a : ComposableArrows FinPointed 0) (i j : Fin 1) (φ : i ⟶ j) :
        FinPointed.inert (a.map φ) := by
      obtain rfl : i = j := Subsingleton.elim _ _
      rw [show φ = 𝟙 i from rfl, a.map_id]
      exact fun k => ⟨some k, rfl, fun _ h => h⟩
    exact key y.down _ _ _
  toFin := 𝟙 _
  marked_inert _ h := h

/-- The smash product of two inert edges is inert. -/
theorem inert_finPointedSmash {e e' : finPointedNerve.{u} _⦋1⦌} (h : FinPointed.inert e.down.hom)
    (h' : FinPointed.inert e'.down.hom) :
    FinPointed.inert (Preoperad.finPointedSmash.{u}.app _ (e, e')).down.hom :=
  (Preoperad.smashProd inertEdges inertEdges).marked_inert (e, e') ⟨h, h'⟩

/-- The values of a constant map to the nerve at edges are inert. -/
theorem inert_const {X : SSet.{u}} (a : finPointedNerve.{u} _⦋0⦌) (e : X _⦋1⦌) :
    FinPointed.inert ((SSet.const a : X ⟶ finPointedNerve.{u}).app _ e).down.hom :=
  inertEdges.degenerate_subset ⟨0, Nat.zero_lt_one, _, a, rfl⟩

end ComplementaryLemmas
