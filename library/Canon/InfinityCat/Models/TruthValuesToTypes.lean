/-
From finite families of truth values to finite families of sets.
-/
import Canon.Lemmas.InfinityCat.TypeFamiliesFibre
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# From truth values to sets

A truth value `p` gives the set of the booleans `x` with `x = true → p`: the one point `false`,
and a second point `true` when `p` holds.  An implication `p → q` gives the inclusion of the
set of `p` in the set of `q`.  On finite families this is a functor from the finite families
of truth values to the finite families of sets, over the pointed finite sets.  It does not
send disjunctions to disjoint unions; it serves to make maps with values in sets, a target
that is not a poset, out of maps with values in truth values.

## Main definitions and results

* `InfinityCat.PropFam.toTypeFam`: the functor.
* `InfinityCat.PropFam.nerveMap_toTypeFam_comp_proj`: its nerve lies over the nerve of pointed
  finite sets.
* `InfinityCat.PropFam.toTypeFam_obj_of`: it sends the one-member family `(p)` to the
  one-member family of the set of `p`.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace PropFam

/-- The family of sets of a family of truth values: the member of a truth value `p` is the set
of the booleans `x` with `x = true → p`, which has the one point `false` when `p` does not
hold and the two points `false` and `true` when it does. -/
abbrev typeFamObj (X : PropFam.{1}) : TypeFam :=
  ⟨X.card, fun a => {x : Bool // x = true → X.mem a}⟩

open Classical in
/-- The morphism of families of sets of a morphism of families of truth values, with the same
map of pointed finite sets: a boolean of the member of index `a` goes to the same boolean of
the member of index `b` when the map sends `a` to `b`, for then the truth value of index `a`
implies that of index `b`. -/
noncomputable def typeFamMap {X Y : PropFam.{1}} (f : X ⟶ Y) : typeFamObj X ⟶ typeFamObj Y :=
  ⟨(f.1, fun x => (f.1 x.1).map fun b =>
      ⟨b, ⟨x.2.1 && decide (Y.mem b), fun h => of_decide_eq_true (Bool.and_eq_true_iff.1 h).2⟩⟩),
    fun x => by
      change Option.map Sigma.fst (Option.map _ (f.1 x.1)) = f.1 x.1
      rw [Option.map_map]
      exact Option.map_id'⟩

open Classical in
/-- The functor from finite families of truth values to finite families of sets that sends a
truth value `p` to the set of the booleans `x` with `x = true → p` and an implication to the
inclusion. -/
noncomputable def toTypeFam : PropFam.{1} ⥤ TypeFam where
  obj := typeFamObj
  map f := typeFamMap f
  map_id X := by
    refine TypeFam.hom_ext rfl (funext fun x => ?_)
    obtain ⟨a, ⟨x, hx⟩⟩ := x
    refine congrArg some (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
    cases x
    · rfl
    · exact decide_eq_true (hx rfl)
  map_comp {X Y Z} f g := by
    refine TypeFam.hom_ext rfl (funext fun x => ?_)
    obtain ⟨a, ⟨x, hx⟩⟩ := x
    rw [TypeFam.comp_snd]
    change Option.map _ ((f.1 a).bind g.1) = (Option.map _ (f.1 a)).bind _
    rcases hb : f.1 a with _ | b
    · rfl
    · change Option.map _ (g.1 b) = Option.map _ (g.1 b)
      rcases hc : g.1 b with _ | c
      · rfl
      · refine congrArg some (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
        cases x
        · rfl
        · change decide (Z.mem c) = (decide (Y.mem b) && decide (Z.mem c))
          rw [decide_eq_true (f.2 a b hb (hx rfl)), Bool.true_and]

/-- The functor to families of sets keeps the map of pointed finite sets. -/
theorem toTypeFam_comp_index : toTypeFam ⋙ TypeFam.index = PropFam.index.{1} :=
  rfl

/-- The nerve of the functor to families of sets lies over the nerve of pointed finite sets. -/
theorem nerveMap_toTypeFam_comp_proj : nerveMap toTypeFam ≫ TypeFam.proj = PropFam.proj.{1} :=
  rfl

/-- The functor to families of sets sends the one-member family of a truth value `p` to the
one-member family of the set of the booleans `x` with `x = true → p`. -/
theorem toTypeFam_obj_of (p : Prop) :
    toTypeFam.obj (PropFam.of fun _ : Fin 1 => p) =
      TypeFam.single.obj {x : Bool // x = true → p} :=
  rfl

end PropFam

end InfinityCat
