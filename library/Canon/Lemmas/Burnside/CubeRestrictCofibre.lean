/-
The parts of the realisation of a cube-shaped diagram form cofibre sequences.
-/
import Canon.Lemmas.Burnside.CubePlusOrder
import Canon.Lemmas.Burnside.CubeRestrict
import Canon.Lemmas.HomotopyCoherent.HocolimCofibreSequence

/-!
# Cofibre sequences of the parts of a realisation

Let `G` be a homotopy coherent diagram of compact Hausdorff pointed spaces on the cube `2^n`
whose base points are cofibred.  For a convex set `S` of vertices and a subset `T` of `S` that
no morphism leaves inside `S`, the part of the realisation over `T` is a subspace of the part
over `S`, and the quotient is the part over the complement of `T` in `S`: the maps between the
three parts form a cofibre sequence.  So the diagram has cofibre sequences.

At a single vertex the statement is elementary: the space of the restriction to `T` is the
space of the restriction to `S` or its base point, and the space of the restriction to the
complement is the base point or the space of the restriction to `S`.  The homotopy colimits
inherit it, since `2^n_+` is a finite partially ordered set.

## Main definitions

* `HomotopyCoherentDiagram.RestrictSpace.homeomorphOfMem hc`: at an object of the set, the
  space of the restriction is the space of the diagram.

## Main results

* `HomotopyCoherentDiagram.RestrictSpace.cofibred_pt`: the base points of the spaces of a
  restriction are cofibred.
* `HomotopyCoherentDiagram.restrictToFun_injective`,
  `HomotopyCoherentDiagram.restrictToFun_surjective`,
  `HomotopyCoherentDiagram.restrictToFun_diff_eq_pt_iff`,
  `HomotopyCoherentDiagram.cofibred_range_restrictToFun`: the maps between the spaces of the
  restrictions to `T`, to `S` and to the complement of `T` in `S` form a cofibre sequence at
  every object.
* `Burnside.CubePlus.isCofibreSequence_restrictHocolimMap`: the maps between the parts of the
  realisation over `T`, over `S` and over the complement form a cofibre sequence.
* `Burnside.CubePlus.hasCofibreSequences`: a diagram of compact Hausdorff spaces with cofibred
  base points on the cube has cofibre sequences.
-/

universe u w

open CategoryTheory HomotopyCoherentDiagram Topology

namespace HomotopyCoherentDiagram

variable {C : Type u} {X : C → Type w} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}

namespace RestrictSpace

/-- The spaces of a restriction of a diagram of Hausdorff spaces are Hausdorff spaces. -/
instance t2Space [∀ c, T2Space (X c)] (S : Set C) (c : C) :
    T2Space (RestrictSpace X base S c) :=
  inferInstanceAs (T2Space {a : X c // c ∈ S ∨ a = base c})

/-- The spaces of a restriction of a diagram of compact spaces with closed points are
compact. -/
instance compactSpace [∀ c, T1Space (X c)] [∀ c, CompactSpace (X c)] (S : Set C) (c : C) :
    CompactSpace (RestrictSpace X base S c) := by
  have h : IsClosed {a : X c | c ∈ S ∨ a = base c} := by
    by_cases hc : c ∈ S
    · have e : {a : X c | c ∈ S ∨ a = base c} = Set.univ :=
        Set.eq_univ_of_forall fun a => Or.inl hc
      rw [e]
      exact isClosed_univ
    · have e : {a : X c | c ∈ S ∨ a = base c} = {base c} :=
        Set.ext fun a => ⟨fun h => h.resolve_left hc, fun h => Or.inr h⟩
      rw [e]
      exact isClosed_singleton
  exact isCompact_iff_compactSpace.1 h.isCompact

/-- At an object of the set `S`, the space of the restriction to `S` is the space of the
diagram. -/
def homeomorphOfMem {S : Set C} {c : C} (hc : c ∈ S) : RestrictSpace X base S c ≃ₜ X c where
  toFun a := a.1
  invFun a := ⟨a, Or.inl hc⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

omit [∀ c, TopologicalSpace (X c)] in
/-- At an object outside the set `S`, the space of the restriction to `S` is a point. -/
theorem subsingleton_of_notMem {S : Set C} {c : C} (hc : c ∉ S) :
    Subsingleton (RestrictSpace X base S c) :=
  ⟨fun a b => (eq_pt_of_notMem hc a).trans (eq_pt_of_notMem hc b).symm⟩

/-- The base point of a space of a restriction is cofibred if the base point of the space of
the diagram is. -/
theorem cofibred_pt (S : Set C) (c : C) (hb : Cofibred ({base c} : Set (X c))) :
    Cofibred ({pt X base S c} : Set (RestrictSpace X base S c)) := by
  by_cases hc : c ∈ S
  · have e : ({pt X base S c} : Set (RestrictSpace X base S c)) =
        homeomorphOfMem hc ⁻¹' {base c} :=
      Set.ext fun a => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [e]
    exact hb.preimage_homeomorph _
  · have e : ({pt X base S c} : Set (RestrictSpace X base S c)) = Set.univ :=
      Set.eq_univ_of_forall fun a => eq_pt_of_notMem hc a
    rw [e]
    exact cofibred_univ

end RestrictSpace

/-- The map from the restriction to a subset `T` of `S` to the restriction to `S` is injective
at every object. -/
theorem restrictToFun_injective {T S : Set C} (hTS : T ⊆ S) (c : C) :
    Function.Injective (restrictToFun X base T S c) := by
  intro a a' h
  by_cases hc : c ∈ S
  · refine Subtype.ext ?_
    rw [← val_restrictToFun_of_mem hc a, h, val_restrictToFun_of_mem hc a']
  · have hcT : c ∉ T := fun hcT => hc (hTS hcT)
    rw [RestrictSpace.eq_pt_of_notMem hcT a, RestrictSpace.eq_pt_of_notMem hcT a']

/-- The map from the restriction to `S` to the restriction to a subset `U` of `S` is surjective
at every object. -/
theorem restrictToFun_surjective {S U : Set C} (hUS : U ⊆ S) (c : C) :
    Function.Surjective (restrictToFun X base S U c) := by
  intro a
  by_cases hc : c ∈ U
  · exact ⟨⟨a.1, Or.inl (hUS hc)⟩, Subtype.ext (val_restrictToFun_of_mem hc _)⟩
  · exact ⟨RestrictSpace.pt X base S c, by
      rw [restrictToFun_pt, RestrictSpace.eq_pt_of_notMem hc a]⟩

/-- Two points with the same image under the map between two restrictions are equal, unless
the image is the base point. -/
theorem eq_of_restrictToFun_eq {S U : Set C} (c : C) (a a' : RestrictSpace X base S c)
    (h : restrictToFun X base S U c a = restrictToFun X base S U c a')
    (hne : restrictToFun X base S U c a ≠ RestrictSpace.pt X base U c) : a = a' := by
  by_cases hc : c ∈ U
  · refine Subtype.ext ?_
    rw [← val_restrictToFun_of_mem hc a, h, val_restrictToFun_of_mem hc a']
  · exact absurd (restrictToFun_of_notMem hc a) hne

/-- The image of the map from the restriction to a subset `T` of `S` to the restriction to `S`
at an object: the whole space if the object lies in `T`, and the base point otherwise. -/
theorem range_restrictToFun {T S : Set C} (hTS : T ⊆ S) (c : C) :
    Set.range (restrictToFun X base T S c) = {a | c ∈ T ∨ a = RestrictSpace.pt X base S c} := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    by_cases hc : c ∈ T
    · exact Or.inl hc
    · refine Or.inr ?_
      rw [RestrictSpace.eq_pt_of_notMem hc b, restrictToFun_pt]
  · rintro (hc | rfl)
    · exact ⟨⟨a.1, Or.inl hc⟩, Subtype.ext (val_restrictToFun_of_mem (hTS hc) _)⟩
    · exact ⟨RestrictSpace.pt X base T c, restrictToFun_pt T S c⟩

/-- The map from the restriction to `S` to the restriction to the complement of a subset `T`
sends exactly the points of the restriction to `T` to the base point. -/
theorem restrictToFun_diff_eq_pt_iff {T S : Set C} (hTS : T ⊆ S) (c : C)
    (a : RestrictSpace X base S c) :
    restrictToFun X base S (S \ T) c a = RestrictSpace.pt X base (S \ T) c ↔
      a ∈ Set.range (restrictToFun X base T S c) := by
  rw [range_restrictToFun hTS]
  constructor
  · intro h
    by_cases hcT : c ∈ T
    · exact Or.inl hcT
    · refine Or.inr ?_
      by_cases hcS : c ∈ S
      · refine Subtype.ext ?_
        rw [← val_restrictToFun_of_mem (U := S \ T) ⟨hcS, hcT⟩ a, h]
        rfl
      · exact RestrictSpace.eq_pt_of_notMem hcS a
  · rintro (hc | rfl)
    · exact restrictToFun_of_notMem (fun h => h.2 hc) a
    · exact restrictToFun_pt S (S \ T) c

/-- The image of the map from the restriction to a subset `T` of `S` to the restriction to `S`
is cofibred at every object whose base point is cofibred. -/
theorem cofibred_range_restrictToFun {T S : Set C} (hTS : T ⊆ S) (c : C)
    (hb : Cofibred ({base c} : Set (X c))) :
    Cofibred (Set.range (restrictToFun X base T S c)) := by
  rw [range_restrictToFun hTS]
  by_cases hcT : c ∈ T
  · have e : {a : RestrictSpace X base S c | c ∈ T ∨ a = RestrictSpace.pt X base S c} =
        Set.univ := Set.eq_univ_of_forall fun a => Or.inl hcT
    rw [e]
    exact cofibred_univ
  · have e : {a : RestrictSpace X base S c | c ∈ T ∨ a = RestrictSpace.pt X base S c} =
        {RestrictSpace.pt X base S c} :=
      Set.ext fun a => ⟨fun h => h.resolve_left hcT, fun h => Or.inr h⟩
    rw [e]
    exact RestrictSpace.cofibred_pt S c hb

end HomotopyCoherentDiagram

namespace Burnside

namespace CubePlus

variable {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] [∀ v, T2Space (X v)]
  [∀ v, CompactSpace (X v)] {base : ∀ v, X v} (G : HomotopyCoherentDiagram X base)

/-- **The parts of a realisation form cofibre sequences.**  Let `G` be a homotopy coherent
diagram of compact Hausdorff spaces with cofibred base points on the cube, `S` a convex set of
vertices, `T` a convex subset of `S` and `U` the complement of `T` in `S`, such that the parts
of the realisation over `T`, `S` and `U` map to each other.  Then the map from the part over
`T` to the part over `S` and the map from the part over `S` to the part over `U` form a
cofibre sequence. -/
theorem isCofibreSequence_restrictHocolimMap (hb : ∀ v, Cofibred ({base v} : Set (X v)))
    {T S U : Set (Cube n)} (hT : IsConvex T) (hS : IsConvex S) (hU : IsConvex U)
    (hTS : IsRestrictable T S) (hSU : IsRestrictable S U) (hsub : T ⊆ S) (hdiff : U = S \ T) :
    IsCofibreSequence (restrictHocolimMap G hT hS hTS) (restrictHocolimMap G hS hU hSU) := by
  subst hdiff
  refine Hocolim.isCofibreSequence_map eq_of_hom (chainLengthLE n)
    (extendStrictMap (G.restrictTo hT hS hTS)) (extendStrictMap (G.restrictTo hS hU hSU))
    (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x a => ?_) (fun x a a' => ?_)
  · cases x with
    | vertex v => exact restrictToFun_injective hsub v
    | star => exact fun _ _ _ => rfl
  · cases x with
    | vertex v => exact cofibred_range_restrictToFun hsub v (hb v)
    | star =>
      have e : Set.range ((extendStrictMap (G.restrictTo hT hS hTS)).toFun star) = Set.univ :=
        Set.eq_univ_of_forall fun _ => ⟨PUnit.unit, rfl⟩
      rw [e]
      exact cofibred_univ
  · cases x with
    | vertex v => exact restrictToFun_surjective Set.sdiff_subset v
    | star => exact fun _ => ⟨PUnit.unit, rfl⟩
  · cases x with
    | vertex v => exact restrictToFun_diff_eq_pt_iff hsub v a
    | star => exact ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
  · cases x with
    | vertex v => exact eq_of_restrictToFun_eq v a a'
    | star => exact fun _ _ => rfl

/-- **A diagram of compact Hausdorff spaces with cofibred base points on the cube has cofibre
sequences**: the part of its realisation over a subset `T` of a convex set `S` that no morphism
leaves inside `S` is embedded in the part over `S` with a cofibred image, and the map to the
part over the complement of `T` in `S` is a collapse of this image. -/
theorem hasCofibreSequences (hb : ∀ v, Cofibred ({base v} : Set (X v))) :
    HasCofibreSequences G := by
  intro T S U hT hS hU hTS hSU hsub hdiff
  have h := isCofibreSequence_restrictHocolimMap G hb hT hS hU hTS hSU hsub hdiff
  exact ⟨h.isEmbedding, h.cofibred, h.isCollapse⟩

end CubePlus

end Burnside
