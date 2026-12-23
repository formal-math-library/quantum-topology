/-
Forgetting the members that come from outside a set.
-/
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.Data.Finset.Sort

/-!
# Forgetting members

For a pointed map out of `a` and a set `A` of points of `a` the members of the target that are
images of points outside `A` are forgotten by an inert map, naturally in the pointed map.  If the
map uses only the union of two sets and is fine, each member survives one of the two forgettings
(compare Lurie, *Higher algebra*, Lemma 3.1.3.4).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.MemberForget.forget`, `MemberForget.toForget`: the functor and the
  inert transformation to it.
* `MemberForget.mem_keep_or_mem_keep`.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.MemberForget

variable {a : FinPtd.{u}} (A : Set ℕ)

open Classical in
/-- The members that are no images of points outside `A`. -/
def keep (X : StructuredArrow a (𝟭 FinPtd.{u})) : Finset (Fin X.right.card) :=
  {z | ∀ i : Fin a.card, (i : ℕ) ∉ A → X.hom i ≠ some z}

variable {A}

theorem mem_keep {X : StructuredArrow a (𝟭 FinPtd.{u})} {z : Fin X.right.card} :
    z ∈ keep A X ↔ ∀ i : Fin a.card, (i : ℕ) ∉ A → X.hom i ≠ some z := by
  classical
  simp [keep]

variable (A)

/-- The inert map onto the kept members. -/
def toKept (X : StructuredArrow a (𝟭 FinPtd.{u})) : X.right ⟶ FinPtd.of.{u} (keep A X).card :=
  fun z => if h : z ∈ keep A X then some (((keep A X).orderIsoOfFin rfl).symm ⟨z, h⟩) else none

/-- A kept member, from its place. -/
abbrev atPlace (X : StructuredArrow a (𝟭 FinPtd.{u})) (l : Fin (keep A X).card) :
    Fin X.right.card :=
  (keep A X).orderEmbOfFin rfl l

variable {A}

theorem toKept_eq_some_iff {X : StructuredArrow a (𝟭 FinPtd.{u})} {z : Fin X.right.card}
    {l : Fin (keep A X).card} : toKept A X z = some l ↔ z = atPlace A X l := by
  unfold toKept
  split
  · rw [Option.some_inj, OrderIso.symm_apply_eq, Subtype.ext_iff]
    rfl
  · next h =>
    exact iff_of_false (by simp) fun e => h (e ▸ Finset.orderEmbOfFin_mem _ _ _)

theorem toKept_eq_none_iff {X : StructuredArrow a (𝟭 FinPtd.{u})} {z : Fin X.right.card} :
    toKept A X z = none ↔ z ∉ keep A X := by
  unfold toKept
  split <;> simp [*]

/-- Forgetting is inert. -/
theorem isInert_toKept (X : StructuredArrow a (𝟭 FinPtd.{u})) : FinPtd.IsInert (toKept A X) :=
  fun l => ⟨atPlace A X l, toKept_eq_some_iff.2 rfl, fun _ h => toKept_eq_some_iff.1 h⟩

/-- A morphism sends forgotten members to forgotten ones. -/
theorem toKept_comp_keptHom {X Y : StructuredArrow a (𝟭 FinPtd.{u})} (f : X ⟶ Y) :
    toKept A X ≫ (fun l => (f.right (atPlace A X l)).bind (toKept A Y) :
      FinPtd.of.{u} (keep A X).card ⟶ FinPtd.of (keep A Y).card) =
      f.right ≫ toKept A Y := by
  funext (z : Fin X.right.card)
  change (toKept A X z).bind _ = (f.right z).bind (toKept A Y)
  cases h : toKept A X z with
  | some l => rw [Option.bind_some, toKept_eq_some_iff.1 h]
  | none =>
    rw [Option.bind_none]
    cases hz : f.right z with
    | none => rfl
    | some z' =>
      rw [Option.bind_some, eq_comm, toKept_eq_none_iff, mem_keep]
      intro hk
      obtain ⟨i, hi, hiz⟩ : ∃ i : Fin a.card, (i : ℕ) ∉ A ∧ X.hom i = some z := by
        simpa [mem_keep] using toKept_eq_none_iff.1 h
      refine hk i hi ((congrFun (StructuredArrow.w f) i).symm.trans ?_)
      change (X.hom i).bind f.right = _
      rw [hiz, Option.bind_some, hz]

variable (A)

/-- The targets without the forgotten members. -/
def forget : StructuredArrow a (𝟭 FinPtd.{u}) ⥤ FinPtd.{u} where
  obj X := FinPtd.of (keep A X).card
  map {X Y} f := fun l => (f.right (atPlace A X l)).bind (toKept A Y)
  map_id X := funext fun l => toKept_eq_some_iff.2 rfl
  map_comp {X Y Z} f g := funext fun l => by
    have h := congrFun (toKept_comp_keptHom (A := A) g)
    change ((f.right (atPlace A X l)).bind g.right).bind (toKept A Z) =
      ((f.right (atPlace A X l)).bind (toKept A Y)).bind _
    rw [Option.bind_assoc, Option.bind_assoc]
    exact congrArg (Option.bind _) (funext fun z => (h z).symm)

/-- The forgetting, as a natural transformation. -/
def toForget : StructuredArrow.proj a (𝟭 FinPtd.{u}) ⟶ forget A where
  app X := toKept A X
  naturality _ _ f := (toKept_comp_keptHom f).symm

variable {A}

/-- A map that uses only `A` keeps all members. -/
theorem keep_eq_univ {X : StructuredArrow a (𝟭 FinPtd.{u})}
    (h : ∀ i : Fin a.card, (i : ℕ) ∉ A → X.hom i = none) : keep A X = Finset.univ :=
  Finset.eq_univ_of_forall fun z => mem_keep.2 fun i hi => by simp [h i hi]

/-- Where all members are kept the forgetting is the identity. -/
theorem toKept_eq_eqToHom {X : StructuredArrow a (𝟭 FinPtd.{u})} (h : keep A X = Finset.univ) :
    ∃ e : X.right = FinPtd.of (keep A X).card, toKept A X = eqToHom e := by
  have hc : X.right.card = (keep A X).card := by rw [h, Finset.card_univ, Fintype.card_fin]
  have key : ∀ {m : FinPtd.{u}} (e : X.right = m) (hm : X.right.card = m.card)
      (z : Fin X.right.card), (eqToHom e : X.right ⟶ m) z = some (Fin.cast hm z) := by
    rintro _ rfl _ _
    rfl
  have hplace : (fun l : Fin (keep A X).card => Fin.cast hc.symm l) = atPlace A X :=
    (keep A X).orderEmbOfFin_unique rfl (fun _ => by simp [h]) fun _ _ hlt => hlt
  refine ⟨congrArg FinPtd.of hc, funext fun z => ?_⟩
  exact (toKept_eq_some_iff.2 (congrFun hplace (Fin.cast hc z))).trans (key _ hc z).symm

/-- **Each member of a fine map that uses only `A` and `B` survives one forgetting.** -/
theorem mem_keep_or_mem_keep {B : Set ℕ} {X : StructuredArrow a (𝟭 FinPtd.{u})}
    (hfine : ∀ i j : Fin a.card, X.hom i = X.hom j → X.hom i ≠ none → i = j)
    (huse : ∀ i : Fin a.card, (i : ℕ) ∉ A ∪ B → X.hom i = none) (z : Fin X.right.card) :
    z ∈ keep A X ∨ z ∈ keep B X := by
  by_contra h
  simp only [mem_keep, not_or, not_forall, not_not] at h
  obtain ⟨⟨i, hi, hiz⟩, j, hj, hjz⟩ := h
  obtain rfl := hfine i j (hiz.trans hjz.symm) (by simp [hiz])
  exact absurd (huse i fun h => h.elim hi hj) (by simp [hiz])

end FieldTheoryResults.DefectTriple.MemberForget

end
