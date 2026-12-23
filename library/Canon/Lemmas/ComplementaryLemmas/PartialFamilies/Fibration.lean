import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.ComplementaryLemmas.PartialFamilies.Basic
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The coCartesian fibration of the partial families

The nerve of the category of finite families of finite sets, with the morphisms given by relations
out of the nonempty partial families of elements, is a coCartesian fibration over the nerve of the
category of pointed finite sets.  The pushforward of a family along a pointed map has the nonempty
partial families over the points as members.

## Main definitions and results

* `ComplementaryLemmas.PartialFamilies.Family.index`, `ComplementaryLemmas.PartialFamilies.Family.proj`: the
  functor to pointed finite sets and its nerve.
* `ComplementaryLemmas.PartialFamilies.Family.isCoCartesianEdge_of_isPushforward`: an edge is coCartesian
  if its relations are bijections.
* `ComplementaryLemmas.PartialFamilies.Family.push`, `ComplementaryLemmas.PartialFamilies.Family.toPush`: the
  pushforward along a pointed map.
* `ComplementaryLemmas.PartialFamilies.Family.isCoCartesianFibration_proj`: the nerve is a coCartesian
  fibration.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace ComplementaryLemmas.PartialFamilies.Family

/-- The functor to pointed finite sets that forgets the members of a family. -/
def index : Family ⥤ FinPtd.{0} where
  obj X := FinPtd.of X.card
  map f := f.index

/-- The map from the nerve of the finite families of finite sets to the nerve of pointed finite
sets. -/
def proj : nerve Family ⟶ NFin.{0} :=
  nerveMap index

variable {X Y : Family}

/-- The relations of a morphism are *bijections* from the nonempty partial families over the members
of the target to their elements. -/
structure Hom.IsPushforward (f : Hom X Y) : Prop where
  /-- Every element is related to a partial family. -/
  exists_left : ∀ j b, ∃ x, f.rel j x b
  /-- An element is related to one partial family. -/
  left_unique : ∀ {j b x x'}, f.rel j x b → f.rel j x' b → x = x'
  /-- Every nonempty partial family over a member is related to an element of it. -/
  exists_right : ∀ {j x}, (∀ i, x i ≠ none → f.index i = some j) → (∃ i, x i ≠ none) →
    ∃ b, f.rel j x b
  /-- A partial family is related to one element. -/
  right_unique : ∀ {j x b b'}, f.rel j x b → f.rel j x b' → b = b'

namespace Hom.IsPushforward

variable {f : Hom X Y} (hf : f.IsPushforward)

include hf

theorem exists_total_right {x : X.Part} (h : ∀ i, f.index i = none → x i = none) :
    ∃ y, f.Total x y := by
  have key : ∀ j, ∃ b : Option (Fin (Y.mem j)),
      (b = none → ∀ i, f.index i = some j → x i = none) ∧
        ∀ b', b = some b' → f.rel j (restrict f.index j x) b' := fun j => by
    by_cases hj : ∃ i, restrict f.index j x i ≠ none
    · obtain ⟨b, hb⟩ := hf.exists_right (fun i hi => by
        by_contra h'
        exact hi (if_neg h')) hj
      exact ⟨some b, by simp, by rintro _ ⟨⟩; exact hb⟩
    · refine ⟨none, fun _ i hi => ?_, by simp⟩
      by_contra h'
      exact hj ⟨i, by rwa [restrict, if_pos hi]⟩
  choose y hy hy' using key
  exact ⟨y, h, hy, hy'⟩

theorem exists_total_left (y : Y.Part) : ∃ x, f.Total x y := by
  choose e he using hf.exists_left
  refine ⟨fun i => (f.index i).elim none fun j => (y j).elim none fun b => e j b i,
    fun i hi => by simp [hi], fun j hj i hi => by simp [hi, hj], fun j b hb => ?_⟩
  have : (restrict f.index j fun i => (f.index i).elim none fun j => (y j).elim none
      fun b => e j b i) = e j b := by
    rw [← restrict_eq_self (he j b)]
    funext i
    by_cases hi : f.index i = some j
    · simp [restrict, hi, hb]
    · rw [restrict, if_neg hi, restrict, if_neg hi]
  rw [this]
  exact he j b

theorem total_left_unique {x x' : X.Part} {y : Y.Part} (h : f.Total x y) (h' : f.Total x' y) :
    x = x' := by
  funext i
  cases hi : f.index i with
  | none => rw [h.none_left i hi, h'.none_left i hi]
  | some j =>
    cases hj : y j with
    | none => rw [h.none_right j hj i hi, h'.none_right j hj i hi]
    | some b =>
      have := congrFun (hf.left_unique (h.rel j b hj) (h'.rel j b hj)) i
      rwa [restrict, if_pos hi, restrict, if_pos hi] at this

theorem total_right_unique {x : X.Part} {y y' : Y.Part} (h : f.Total x y) (h' : f.Total x y') :
    y = y' := by
  have key : ∀ {y y' : Y.Part}, f.Total x y → f.Total x y' → ∀ j, y j = none → y' j = none :=
    fun {y y'} h h' j hj => by
      by_contra hb
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hb
      obtain ⟨i, hi⟩ := f.exists_ne (h'.rel j b hb)
      refine hi ?_
      by_cases hi' : f.index i = some j
      · rw [restrict, if_pos hi', h.none_right j hj i hi']
      · exact if_neg hi'
  funext j
  cases hj : y j with
  | none => exact (key h h' j hj).symm
  | some b =>
    cases hj' : y' j with
    | none => exact absurd ((key h' h j hj').symm.trans hj) (by simp)
    | some b' => rw [hf.right_unique (h.rel j b hj) (h'.rel j b' hj')]

end Hom.IsPushforward

/-- A morphism whose relations are bijections is coCartesian in the sense of category theory. -/
theorem existsUnique_of_isPushforward {f : X ⟶ Y} (hf : Hom.IsPushforward f) ⦃Z : Family⦄
    (g : X ⟶ Z) (u : index.obj Y ⟶ index.obj Z) (hu : index.map f ≫ u = index.map g) :
    ∃! h : Y ⟶ Z, index.map h = u ∧ f ≫ h = g := by
  have hi : ∀ i, (f.index i).bind u = g.index i := congrFun hu
  have hne : ∀ {k x c}, g.rel k x c → ∀ i, f.index i = none → x i = none := fun h i hi' => by
    by_contra hx
    have := (hi i).trans (g.index_eq h i hx)
    rw [hi'] at this
    exact Option.some_ne_none _ this.symm
  refine ⟨⟨u, fun k y c => ∃ x, f.Total x y ∧ g.rel k x c, ?_, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · rintro k y c ⟨x, h, hg⟩ j hj
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hj
    obtain ⟨i, hx⟩ := f.exists_ne (h.rel j b hb)
    have hij := f.index_eq (h.rel j b hb) i hx
    rw [restrict, if_pos hij] at hx
    have := (hi i).trans (g.index_eq hg i hx)
    rwa [hij] at this
  · rintro k y c ⟨x, h, hg⟩
    obtain ⟨i, hx⟩ := g.exists_ne hg
    cases hij : f.index i with
    | none => exact absurd (h.none_left i hij) hx
    | some j => exact ⟨j, fun hj => hx (h.none_right j hj i hij)⟩
  · refine hom_ext hu fun k x c => ⟨?_, fun h => ?_⟩
    · rintro ⟨y, hy, x', hx', h⟩
      rwa [hf.total_left_unique hy hx']
    · obtain ⟨y, hy⟩ := hf.exists_total_right (hne h)
      exact ⟨y, hy, x, hy, h⟩
  · rintro h ⟨rfl, rfl⟩
    refine hom_ext rfl fun k y c => ⟨fun hc => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hf.exists_total_left y
      exact ⟨x, hx, y, hx, hc⟩
    · rintro ⟨x, hx, y', hx', hc⟩
      rwa [hf.total_right_unique hx hx']

/-- The edge of a morphism whose relations are bijections is coCartesian. -/
theorem isCoCartesianEdge_of_isPushforward {f : X ⟶ Y} (hf : Hom.IsPushforward f) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff index f).2 (existsUnique_of_isPushforward hf)

section Push

variable {k : ℕ} (α : Fin X.card → Option (Fin k))

/-- The nonempty partial families of elements over a point of a pointed map. -/
abbrev PartOver (j : Fin k) : Type :=
  {x : X.Part // (∀ i, x i ≠ none → α i = some j) ∧ ∃ i, x i ≠ none}

/-- The pushforward of a family of finite sets along a pointed map has the nonempty partial families
over the points as members. -/
noncomputable def push : Family :=
  ⟨k, fun j => Nat.card (PartOver α j)⟩

/-- The morphism to the pushforward. -/
noncomputable def toPush : X ⟶ push α where
  index := α
  rel j x b := ((Finite.equivFin (PartOver α j)).symm b).1 = x
  index_eq := by
    rintro j _ b rfl
    exact ((Finite.equivFin (PartOver α j)).symm b).2.1
  exists_ne := by
    rintro j _ b rfl
    exact ((Finite.equivFin (PartOver α j)).symm b).2.2

/-- The relations of the morphism to the pushforward are bijections. -/
theorem isPushforward_toPush : Hom.IsPushforward (toPush α) where
  exists_left _ _ := ⟨_, rfl⟩
  left_unique h h' := h.symm.trans h'
  exists_right {j x} h h' := ⟨Finite.equivFin (PartOver α j) ⟨x, h, h'⟩,
    congrArg Subtype.val (Equiv.symm_apply_apply (Finite.equivFin (PartOver α j)) _)⟩
  right_unique {j _ _ _} h h' := (Finite.equivFin (PartOver α j)).symm.injective
    (Subtype.ext (h.trans h'.symm))

end Push

/-- **The nerve of the finite families of finite sets is a coCartesian fibration** over the nerve of
pointed finite sets. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration proj := by
  refine ⟨innerFibration_nerveMap index, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : c = index.obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  exact ⟨ComposableArrows.mk₁ (toPush α), ComposableArrows.ext₀ rfl,
    nerveMap_app_mk₁ index (toPush α),
    isCoCartesianEdge_of_isPushforward (isPushforward_toPush α)⟩

end ComplementaryLemmas.PartialFamilies.Family
