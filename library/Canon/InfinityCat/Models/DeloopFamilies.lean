import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration
import Mathlib.Algebra.BigOperators.Fin

/-!
# An abelian group as a symmetric monoidal groupoid

An abelian group `A` is a symmetric monoidal groupoid: it has one object, the elements of `A`
are its automorphisms, and the tensor product is the addition of `A`.  Its category of
operators has the finite families of copies of the object as objects, so that an object is a
natural number; a morphism from a family with `m` members to a family with `k` members is a
map of pointed finite sets `α` from `⟨m⟩` to `⟨k⟩` together with an element of `A` for every
member of the target, and composition adds the elements along the fibres.  The nerve of this
category, with its map to the nerve of pointed finite sets, is a symmetric monoidal ∞-category
all of whose edges are coCartesian, and it is not a point.

## Main definitions and results

* `InfinityCat.DeloopFam A`: the category of operators.
* `InfinityCat.DeloopFam.index`, `InfinityCat.DeloopFam.proj`: the functor to pointed finite
  sets and the map of nerves.
* `InfinityCat.DeloopFam.isCoCartesianEdge_proj`: every edge is coCartesian.
* `InfinityCat.DeloopFam.isCoCartesianFibration_proj`: the map of nerves is a coCartesian
  fibration.
* `InfinityCat.DeloopFam.isSymMonFunctor_of_comp_proj`: every map to the nerve over the nerve
  of pointed finite sets is a symmetric monoidal functor.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A finite family of copies of the one object of the groupoid of an abelian group `A`: the
family is recorded by its number of members. -/
structure DeloopFam (A : Type) : Type 1 where
  /-- The number of members of the family. -/
  card : ℕ

namespace DeloopFam

variable {A : Type} [AddCommGroup A]

/-- Adding, for every member `i` of a family, the sum of the elements attached to the members
`j` of a second family that a pointed map `β` sends to `i`, over the members `i` sent to `t` by
a pointed map `γ`, is adding the elements attached to the members `j` that the composite of
`β` and `γ` sends to `t`. -/
theorem sum_bind {m k l : ℕ} (β : Fin m → Option (Fin k)) (γ : Fin k → Option (Fin l))
    (t : Fin l) (a : Fin m → A) :
    (∑ i, if γ i = some t then ∑ j, (if β j = some i then a j else 0) else 0) =
      ∑ j, if (β j).bind γ = some t then a j else 0 := by
  have h : ∀ i, (if γ i = some t then ∑ j, (if β j = some i then a j else 0) else 0) =
      ∑ j, if γ i = some t then (if β j = some i then a j else 0) else 0 := fun i => by
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hj : β j with
  | none => simp
  | some i₀ =>
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

/-- A morphism of families from a family with `m` members to a family with `k` members: a map
`α : Fin m → Option (Fin k)`, a base point preserving map of pointed finite sets in which
`none` is the base point, together with an element of `A` for every member of the target. -/
def Hom (X Y : DeloopFam A) : Type :=
  (Fin X.card → Option (Fin Y.card)) × (Fin Y.card → A)

/-- The category of operators of the symmetric monoidal groupoid of an abelian group `A`.  The
identity is the identity map with the elements `0`; the composite of `(α, a)` and `(β, b)` is
the composite of `α` and `β` as base point preserving maps, with the element
`b l + ∑_{β j = l} a j` at the member `l`. -/
instance category : Category.{0} (DeloopFam A) where
  Hom := Hom
  id _ := (some, fun _ => 0)
  comp f g := (fun i => (f.1 i).bind g.1,
    fun l => g.2 l + ∑ j, if g.1 j = some l then f.2 j else 0)
  id_comp f := Prod.ext rfl (funext fun l => by simp)
  comp_id f := Prod.ext (funext fun _ => Option.bind_fun_some _) (funext fun l => by simp)
  assoc f g h := Prod.ext (funext fun _ => Option.bind_assoc _ _ _) (funext fun t => by
    change h.2 t + ∑ l, (if h.1 l = some t then
        g.2 l + ∑ j, (if g.1 j = some l then f.2 j else 0) else 0) =
      (h.2 t + ∑ l, if h.1 l = some t then g.2 l else 0) +
        ∑ j, if (g.1 j).bind h.1 = some t then f.2 j else 0
    rw [add_assoc, ← sum_bind, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp)

/-- The functor from the category of operators to pointed finite sets that sends a family
with `m` members to the pointed set `⟨m⟩` and a morphism `(α, a)` to `α`. -/
def index : DeloopFam A ⥤ FinPtd.{1} where
  obj X := FinPtd.of X.card
  map f := f.1

/-- The map from the nerve of the category of operators to the nerve of pointed finite
sets. -/
def proj : nerve (DeloopFam A) ⟶ NFin.{1} :=
  nerveMap index

/-- Every morphism of the category of operators is coCartesian over pointed finite sets in the
sense of ordinary category theory: elements of a group can be subtracted. -/
theorem existsUnique_comp_eq {X Y : DeloopFam A} (f : X ⟶ Y) ⦃Z : DeloopFam A⦄ (g : X ⟶ Z)
    (u : index.obj Y ⟶ index.obj Z) (hu : index.map f ≫ u = index.map g) :
    ∃! h : Y ⟶ Z, index.map h = u ∧ f ≫ h = g := by
  refine ⟨((u, fun l => g.2 l - ∑ j : Fin Y.card,
      if (show Fin Y.card → Option (Fin Z.card) from u) j = some l then f.2 j else 0) : Y ⟶ Z),
    ⟨rfl, Prod.ext hu (funext fun l => sub_add_cancel _ _)⟩, ?_⟩
  rintro ⟨u', b⟩ ⟨rfl, hfh⟩
  refine Prod.ext rfl (funext fun l => ?_)
  exact eq_sub_of_add_eq (congrFun (congrArg Prod.snd hfh) l)

/-- The edge of every morphism of the category of operators is coCartesian over the nerve of
pointed finite sets. -/
theorem isCoCartesianEdge_mk₁ {X Y : DeloopFam A} (f : X ⟶ Y) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff index f).2 (existsUnique_comp_eq f)

/-- Every edge of the nerve of the category of operators is coCartesian over the nerve of
pointed finite sets. -/
theorem isCoCartesianEdge_proj (e : (nerve (DeloopFam A)) _⦋1⦌) :
    IsCoCartesianEdge proj e := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCoCartesianEdge_mk₁ f

/-- The map from the nerve of the category of operators to the nerve of pointed finite sets is
a coCartesian fibration: an edge `α` out of the image of a family lifts to the morphism `α`
with the elements `0`. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj (A := A)) := by
  refine ⟨innerFibration_nerveMap index, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = index.obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁ (X₀ := X) (X₁ := (⟨b.card⟩ : DeloopFam A)) (α, fun _ => 0),
    ComposableArrows.ext₀ rfl, ?_, isCoCartesianEdge_mk₁ _⟩
  exact nerveMap_app_mk₁ index _

/-- Every map to the nerve of the category of operators that is compatible with the maps to
the nerve of pointed finite sets is a symmetric monoidal functor: every edge of the target is
coCartesian. -/
theorem isSymMonFunctor_of_comp_proj {C : SSet.{1}} (p : C ⟶ NFin.{1})
    (F : C ⟶ nerve (DeloopFam A)) (hF : F ≫ proj = p) : IsSymMonFunctor p proj F :=
  ⟨hF, fun _ _ => isCoCartesianEdge_proj _⟩

end DeloopFam

end InfinityCat
