/-
Tests for the set of `A_k`-equivalence classes of string links.
-/
import Canon.Clasper.StringLinkAClass
import Canon.Clasper.AEquivalence.Sanity
import Canon.Clasper.AFiltration.Sanity
import Canon.Clasper.StringLink.Sanity
import Canon.Lemmas.Clasper.AWinding
import Canon.Lemmas.Clasper.AnnulusTurn
import Canon.Lemmas.Clasper.ArcReparam
import Canon.Lemmas.Clasper.CompositionMove
import Canon.Lemmas.Clasper.LevelChange
import Canon.Lemmas.Clasper.MoveDescent
import Canon.Lemmas.Clasper.PuncturedClasp
import Canon.Lemmas.Clasper.PuncturedWinding
import Canon.Lemmas.Clasper.Shear

/-!
# Tests for `StringLinkAClass`

* The class map is onto, and two string links have the same class exactly when they are
  `A_k`-equivalent; so equivalent string links, and string links related by an `A_k`-move, have
  the same class.
* For `k = 0` the classes are the classes up to equivalence of links; in a thickened manifold
  whose dimension is not three, where there are no claspers, this holds for every `k`.
* The classes of a level `k` refine those of every level `l` with `1 ≤ l ≤ k`:
  `A_{k+1}`-equivalent string links are `A_k`-equivalent, for `k ≥ 1`.
* Example: in the thickened line the vertical arc and its sheared copy are two different string
  links, with different images, and they have the same class.
* Example: in the thickened circle the arcs that turn `m` times around the annulus are string
  links with pairwise different classes, so that there are infinitely many classes.
* There are classes exactly when there are string links: over distinct points of a manifold
  without boundary there are, over points that are not distinct there are none; for `n = 0`
  there is exactly one class, that of the empty link.
* Example: in the thickening of a compact connected oriented surface without boundary, string
  links obtained from a trivial string link by an `A_1`-move and by an `A_2`-move have its
  class for `k = 1` and for `k = 2`.
* Example: in the thickened punctured plane a string link obtained from the vertical arc by an
  `A_1`-move around the puncture is not equivalent to it, so the two have the same class for
  `k = 1` and different classes for `k = 0`.
* Composition: two composites of the same string links have the same class, and so have a
  composite and the composite in which one factor is replaced by the result of an `A_k`-surgery
  on it.  For string links in vertical position the class of the trivial string link is a unit
  on both sides and the two bracketings of three factors have the same class.  In the annulus
  the composite of two arcs with `m` turns has the class of the arc with `2m` turns.
* The move around the puncture changes the winding, which no move along a tree clasper without
  leaves does; composed with the trivial string link it keeps the class for `k = 1`.
* For `k ≥ 2` a class keeps the winding of every string, so that in the thickened punctured
  plane there are different classes for every `k ≥ 2` which are one class for `k = 1`.
* An invariant of `A`-type `k` agrees on a string link and on the result of surgery on a
  connected admissible clasper of `A`-degree `k + 1`, which are in one class for `k + 1`.
-/

namespace Clasper.StringLinkAClassSanity

open scoped Manifold ContDiff

open Clasper.AEquivalenceSanity Clasper.StringLinkSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] {n : ℕ} {o : Manifold.Orientation I S} {x : Fin n → S}
  {k : ℕ}

/-! ### The quotient -/

/-- Property.  Two string links have the same class exactly when they are `A_k`-equivalent in
the thickened surface with its product orientation. -/
theorem mk_eq_mk_iff {γ γ' : StringLink I x} :
    StringLinkAClass.mk o k γ = StringLinkAClass.mk o k γ' ↔
      γ.AEquivalent (o.prod (Manifold.Orientation.icc 0 1)) k γ' :=
  Quot.eq.trans (aEquivalent_equivalence _ k).eqvGen_iff

/-- Property.  Every class is the class of a string link. -/
theorem exists_mk_eq (c : StringLinkAClass o x k) :
    ∃ γ : StringLink I x, StringLinkAClass.mk o k γ = c :=
  Quot.exists_rep c

/-- Property.  Equivalent string links have the same class. -/
theorem mk_eq_mk_of_equivalent {γ γ' : StringLink I x} (h : γ.Equivalent γ') :
    StringLinkAClass.mk o k γ = StringLinkAClass.mk o k γ' :=
  mk_eq_mk_iff.2 (aEquivalent_of_equivalent _ k h)

/-- Property.  String links related by an `A_k`-move have the same class. -/
theorem mk_eq_mk_of_isAMove {γ γ' : StringLink I x}
    (h : γ.IsAMove (o.prod (Manifold.Orientation.icc 0 1)) k γ') :
    StringLinkAClass.mk o k γ = StringLinkAClass.mk o k γ' :=
  mk_eq_mk_iff.2 (aEquivalent_of_isAMove h)

/-- Property (`k = 0`).  For `k = 0` the classes are the classes of string links up to
equivalence of links. -/
theorem mk_zero_eq_mk_zero_iff {γ γ' : StringLink I x} :
    StringLinkAClass.mk o 0 γ = StringLinkAClass.mk o 0 γ' ↔ γ.Equivalent γ' :=
  mk_eq_mk_iff.trans (aEquivalent_zero_iff _ γ γ')

/-- Property (the dimension).  If the surface is not of dimension two, so that the thickened
surface is not of dimension three and contains no clasper, the classes are the classes up to
equivalence of links, for every `k`. -/
theorem mk_eq_mk_iff_of_finrank_ne (h : Module.finrank ℝ E ≠ 2) {γ γ' : StringLink I x} :
    StringLinkAClass.mk o k γ = StringLinkAClass.mk o k γ' ↔ γ.Equivalent γ' := by
  refine mk_eq_mk_iff.trans (aEquivalent_iff_equivalent_of_finrank_ne ?_ _ k γ γ')
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  omega

/-! ### The levels -/

/-- Property (the classes of a higher level refine those of a lower level).  In the thickening
of a Hausdorff surface, string links with the same class for `k` have the same class for every
`l` with `1 ≤ l ≤ k`; so `A_{k+1}`-equivalence implies `A_k`-equivalence for `k ≥ 1`.  In the
proof every `A_k`-move is an `A_l`-move: a connected clasper whose disk-leaves and nodes are `l`
in all is added to the clasper of the move, in a box away from the clasper and from the string
link; the new component has the least number of disk-leaves and nodes, and the surgery has the
same result.  The bound `1 ≤ l` cannot be dropped: `exists_isAMove_mk_one_eq_mk_zero_ne` gives
string links with the same class for `k = 1` and different classes for `k = 0`. -/
theorem mk_eq_mk_of_le [T2Space S] {l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) {γ γ' : StringLink I x}
    (h : StringLinkAClass.mk o k γ = StringLinkAClass.mk o k γ') :
    StringLinkAClass.mk o l γ = StringLinkAClass.mk o l γ' :=
  mk_eq_mk_iff.2 ((mk_eq_mk_iff.1 h).of_le hl hlk)

/-! ### Examples -/

/-- Example.  In the thickened line the vertical arc `t ↦ (0, t)` and the arc
`t ↦ (t (1 - t), t)` are two different string links on one string over the origin, with
different images, and they have the same class, for every orientation of the line and every
`k`. -/
theorem exists_ne_mk_eq_mk (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) (k : ℕ) :
    ∃ γ γ' : StringLink 𝓘(ℝ, ℝ) (fun _ : Fin 1 => (0 : ℝ)),
      γ ≠ γ' ∧ γ.carrier ≠ γ'.carrier ∧ (∀ i t, γ.arc i t = (0, t)) ∧
        (∀ i t, γ'.arc i t = ((t : ℝ) * (1 - (t : ℝ)), t)) ∧
        StringLinkAClass.mk o k γ = StringLinkAClass.mk o k γ' := by
  obtain ⟨γ, γ', he, hne, hc, h, h'⟩ := exists_stringLink_equivalent_ne
  exact ⟨γ, γ', hne, hc, h, h', mk_eq_mk_of_equivalent he⟩

/-- Example (infinitely many classes).  In the thickened circle `S¹ × [0, 1]`, an annulus, the
arc that turns `m` times around the annulus while it climbs from `(1, 0)` to `(1, 1)` is a string
link on one string over the point `1` of the circle.  These string links have pairwise different
classes, for every orientation of the circle and every `k`: an isotopy relative to the end points
keeps the number of turns, and the annulus, which is not of dimension three, contains no
clasper. -/
theorem mk_turnArc_eq_mk_turnArc_iff (o : Manifold.Orientation (𝓡 1) Circle) (k : ℕ)
    (m n : ℤ) :
    StringLinkAClass.mk o k (x := fun _ : Fin 1 => (1 : Circle)) (annulusTurn m) =
        StringLinkAClass.mk o k (x := fun _ : Fin 1 => (1 : Circle)) (annulusTurn n) ↔
      m = n := by
  rw [mk_eq_mk_iff_of_finrank_ne (by simp)]
  exact Link.Sanity.equivalent_turnArc_iff m n

/-- Example.  Over distinct points of a manifold without boundary, for instance of the plane,
there are classes: the class of the trivial string link is one. -/
theorem nonempty_iff [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S] :
    Nonempty (StringLinkAClass o x k) ↔ Function.Injective x :=
  ⟨fun ⟨c⟩ => (exists_mk_eq c).elim fun γ _ => injective_of_stringLink γ,
    fun hx => ((nonempty_stringLink_iff (I := I) x).2 hx).map (StringLinkAClass.mk o k)⟩

/-- Non-example.  Over points that are not distinct there is no string link and no class. -/
theorem isEmpty_of_not_injective (hx : ¬ Function.Injective x) :
    IsEmpty (StringLinkAClass o x k) :=
  ⟨fun c => (exists_mk_eq c).elim fun γ _ => hx (injective_of_stringLink γ)⟩

/-- Value (`n = 0`).  For `n = 0` there is exactly one class, the class of the empty link. -/
theorem nonempty_and_subsingleton_of_zero [IsManifold I ∞ S] [T2Space S] (x : Fin 0 → S) :
    Nonempty (StringLinkAClass o x k) ∧ Subsingleton (StringLinkAClass o x k) := by
  refine ⟨⟨StringLinkAClass.mk o k (emptyLink _ _)⟩, ⟨fun c c' => ?_⟩⟩
  obtain ⟨γ, rfl⟩ := exists_mk_eq c
  obtain ⟨γ', rfl⟩ := exists_mk_eq c'
  exact congrArg _ (Link.ext (fun i => i.elim0) fun j => j.elim0)

/-! ### Classes related by moves -/

/-- Example (classes related by real moves).  Let `T` be a compact connected oriented surface
without boundary, over an inner product space of dimension two as model; the 2-sphere is one.
Over every point and a second point there are a trivial string link on two strings and string
links `γ₁` and `γ₂` obtained from it by an `A_1`-move and by an `A_2`-move, surgeries on
claspers in the thickened surface.  Then `γ₁` has the class of the trivial string link for
`k = 1`, and `γ₂` has it for `k = 2`. -/
theorem exists_isAMove_mk_eq_mk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace E S]
    [IsManifold 𝓘(ℝ, E) ∞ S] (T : Surface.CompactConnectedOriented 𝓘(ℝ, E) S) (x₀ : S) :
    ∃ (x : Fin 2 → S) (hx : Function.Injective x) (γ₁ γ₂ : StringLink 𝓘(ℝ, E) x),
      x 0 = x₀ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).IsAMove
          (T.orientation.prod (Manifold.Orientation.icc 0 1)) 1 γ₁ ∧
        StringLinkAClass.mk T.orientation 1 (trivialStringLink (I := 𝓘(ℝ, E)) x hx) =
          StringLinkAClass.mk T.orientation 1 γ₁ ∧
        (trivialStringLink (I := 𝓘(ℝ, E)) x hx).IsAMove
          (T.orientation.prod (Manifold.Orientation.icc 0 1)) 2 γ₂ ∧
        StringLinkAClass.mk T.orientation 2 (trivialStringLink (I := 𝓘(ℝ, E)) x hx) =
          StringLinkAClass.mk T.orientation 2 γ₂ := by
  obtain ⟨x, hx, γ₁, γ₂, h0, h₁, -, h₂, -⟩ :=
    exists_isAMove_trivialStringLink_compactConnectedOriented T x₀
  exact ⟨x, hx, γ₁, γ₂, h0, h₁, mk_eq_mk_of_isAMove h₁, h₂, mk_eq_mk_of_isAMove h₂⟩

/-- Example (a move that is not an isotopy).  In the thickening of the punctured plane, oriented
as an open subset of the plane, let `γ` be the vertical arc over the point `26/5`, a string link
on one string.  There is a string link `γ'` obtained from `γ` by an `A_1`-move which is not
equivalent to `γ`.  So `γ` and `γ'` have the same class for `k = 1` and different classes for
`k = 0`, and the classes for `k = 1` are not the classes up to equivalence.  In the proof the
move is surgery on a clasper whose leaf runs around the puncture, and `γ'` winds once around the
puncture, which no string link equivalent to `γ` does. -/
theorem exists_isAMove_mk_one_eq_mk_zero_ne :
    ∃ (U : TopologicalSpace.Opens ℂ) (o : Manifold.Orientation 𝓘(ℝ, ℂ) U) (x : U)
      (γ γ' : StringLink 𝓘(ℝ, ℂ) (fun _ : Fin 1 => x)),
      (U : Set ℂ) = {z | z ≠ 0} ∧ (x : ℂ) = 26 / 5 ∧
        o.Preserves PlanarDomain.planeOrientation Subtype.val ∧ (∀ t, γ.arc 0 t = (x, t)) ∧
        γ.IsAMove (o.prod (Manifold.Orientation.icc 0 1)) 1 γ' ∧
        StringLinkAClass.mk o 1 γ = StringLinkAClass.mk o 1 γ' ∧
        ¬ γ.Equivalent γ' ∧ StringLinkAClass.mk o 0 γ ≠ StringLinkAClass.mk o 0 γ' := by
  obtain ⟨γ', hs, hne⟩ := exists_isSurgery_puncturedStrand_not_equivalent
  have hmove : puncturedStrand.IsAMove
      (puncturedOrientation.prod (Manifold.Orientation.icc 0 1)) 1 γ' :=
    ⟨puncturedLeafEdge, γ', isAdmissible_puncturedLeafEdge,
      aDegree_of_isConnected _ isConnected_carrier_puncturedLeafEdge, hs, Link.Equivalent.refl γ'⟩
  exact ⟨puncturedPlane, puncturedOrientation, puncturedBase, puncturedStrand, γ', rfl, rfl,
    PlanarDomain.planeOrientation.restrictOpens_preserves puncturedPlane, fun _ => rfl, hmove,
    mk_eq_mk_of_isAMove hmove, hne, fun h => hne (mk_zero_eq_mk_zero_iff.1 h)⟩

/-! ### Composition -/

/-- Property (composition is well defined on classes).  Two composites of the same string links
have the same class. -/
theorem mk_eq_mk_of_isComposition [IsManifold I ∞ S] [T2Space S] {γ γ' δ δ' : StringLink I x}
    (h : IsComposition γ γ' δ) (h' : IsComposition γ γ' δ') :
    StringLinkAClass.mk o k δ = StringLinkAClass.mk o k δ' :=
  mk_eq_mk_of_equivalent (Link.equivalent_of_range_arc_eq fun i => (h' i).trans (h i).symm)

/-- Property (the first factor may be replaced within its class).  Let `γ₁` be the result of
surgery on an admissible clasper of `A`-degree `k` for `γ`, so that `γ` and `γ₁` have one class.
Then a composite of `γ` and `γ'` and a composite of `γ₁` and `γ'` have one class: the clasper is
squeezed into the lower half. -/
theorem mk_eq_mk_of_isComposition_isSurgery_left [IsManifold I ∞ S] [T2Space S]
    {γ γ₁ γ' δ δ₁ : StringLink I x}
    (G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ.carrier) (hadm : G.IsAdmissible)
    (hdeg : G.aDegree = k) (hs : γ.IsSurgery G γ₁) (h : IsComposition γ γ' δ)
    (h₁ : IsComposition γ₁ γ' δ₁) :
    StringLinkAClass.mk o k γ = StringLinkAClass.mk o k γ₁ ∧
      StringLinkAClass.mk o k δ = StringLinkAClass.mk o k δ₁ := by
  obtain ⟨G', δ₂, hadm', hdeg', hs', h₂⟩ := h.exists_isSurgery_lower hs
  exact ⟨mk_eq_mk_of_isAMove ⟨G, γ₁, hadm, hdeg, hs, Link.Equivalent.refl γ₁⟩,
    (mk_eq_mk_of_isAMove ⟨G', δ₂, hadm' hadm, hdeg'.trans hdeg, hs',
      Link.Equivalent.refl δ₂⟩).trans (mk_eq_mk_of_isComposition h₂ h₁)⟩

/-- Property (the second factor may be replaced within its class).  The same for a surgery on
the second factor, squeezed into the upper half. -/
theorem mk_eq_mk_of_isComposition_isSurgery_right [IsManifold I ∞ S] [T2Space S]
    {γ γ₁ γ' δ δ₁ : StringLink I x}
    (G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ'.carrier) (hadm : G.IsAdmissible)
    (hdeg : G.aDegree = k) (hs : γ'.IsSurgery G γ₁) (h : IsComposition γ γ' δ)
    (h₁ : IsComposition γ γ₁ δ₁) :
    StringLinkAClass.mk o k γ' = StringLinkAClass.mk o k γ₁ ∧
      StringLinkAClass.mk o k δ = StringLinkAClass.mk o k δ₁ := by
  obtain ⟨G', δ₂, hadm', hdeg', hs', h₂⟩ := h.exists_isSurgery_upper hs
  exact ⟨mk_eq_mk_of_isAMove ⟨G, γ₁, hadm, hdeg, hs, Link.Equivalent.refl γ₁⟩,
    (mk_eq_mk_of_isAMove ⟨G', δ₂, hadm' hadm, hdeg'.trans hdeg, hs',
      Link.Equivalent.refl δ₂⟩).trans (mk_eq_mk_of_isComposition h₂ h₁)⟩

section Vertical

open VerticalStringLink

variable [IsManifold I ∞ S] [T2Space S] {y : Fin n ↪ I.interior S}

/-- Property (existence and units).  A string link in vertical position has a composite with
the trivial string link on either side, and every such composite has its class: the class of the
trivial string link is a unit. -/
theorem exists_isComposition_trivial_and_mk_eq (γ : VerticalStringLink I y) :
    (∃ δ δ', IsComposition γ.toStringLink (trivial y).toStringLink δ ∧
      IsComposition (trivial y).toStringLink γ.toStringLink δ') ∧
    (∀ δ, IsComposition γ.toStringLink (trivial y).toStringLink δ →
      StringLinkAClass.mk o k δ = StringLinkAClass.mk o k γ.toStringLink) ∧
    ∀ δ, IsComposition (trivial y).toStringLink γ.toStringLink δ →
      StringLinkAClass.mk o k δ = StringLinkAClass.mk o k γ.toStringLink :=
  ⟨⟨_, _, isStacking_toStringLink_stack γ (trivial y),
      isStacking_toStringLink_stack (trivial y) γ⟩,
    fun _ h => (mk_eq_mk_of_isComposition h (isStacking_toStringLink_stack γ (trivial y))).trans
      (mk_eq_mk_of_equivalent γ.equivalent_stack_trivial_right).symm,
    fun _ h => (mk_eq_mk_of_isComposition h (isStacking_toStringLink_stack (trivial y) γ)).trans
      (mk_eq_mk_of_equivalent γ.equivalent_stack_trivial_left).symm⟩

/-- Property (associativity).  For three string links in vertical position the composites in
the two bracketings exist, and they have the same class. -/
theorem exists_isComposition_assoc (γ γ' γ'' : VerticalStringLink I y) :
    ∃ α β δ δ', IsComposition γ.toStringLink γ'.toStringLink α ∧
      IsComposition γ'.toStringLink γ''.toStringLink β ∧
      IsComposition α γ''.toStringLink δ ∧ IsComposition γ.toStringLink β δ' ∧
      StringLinkAClass.mk o k δ = StringLinkAClass.mk o k δ' :=
  ⟨_, _, _, _, isStacking_toStringLink_stack γ γ', isStacking_toStringLink_stack γ' γ'',
    isStacking_toStringLink_stack _ γ'', isStacking_toStringLink_stack γ _,
    mk_eq_mk_of_equivalent (equivalent_stack_assoc γ γ' γ'')⟩

end Vertical

/-- Example (composition adds the turns).  In the annulus the arc with `2m` turns is a composite
of two arcs with `m` turns.  So every such composite has the class of the arc with `2m` turns,
and, for `m ≠ 0`, not the class of a factor. -/
theorem mk_isComposition_turnArc (o : Manifold.Orientation (𝓡 1) Circle) (k : ℕ) (m : ℤ) :
    IsComposition (x := fun _ : Fin 1 => (1 : Circle)) (Link.Sanity.turnArc m)
        (Link.Sanity.turnArc m) (Link.Sanity.turnArc (2 * m)) ∧
      ∀ δ : StringLink (𝓡 1) (fun _ : Fin 1 => (1 : Circle)),
        IsComposition (x := fun _ : Fin 1 => (1 : Circle)) (Link.Sanity.turnArc m)
            (Link.Sanity.turnArc m) δ →
          StringLinkAClass.mk o k δ = StringLinkAClass.mk o k (Link.Sanity.turnArc (2 * m)) ∧
            (m ≠ 0 → StringLinkAClass.mk o k δ ≠
              StringLinkAClass.mk o k (Link.Sanity.turnArc m)) := by
  have h : IsComposition (x := fun _ : Fin 1 => (1 : Circle)) (Link.Sanity.turnArc m)
      (Link.Sanity.turnArc m) (Link.Sanity.turnArc (2 * m)) := by
    refine (isComposition_iff_of_graph
      (p := fun _ s => Circle.exp (2 * Real.pi * m * (s : ℝ)))
      (p' := fun _ s => Circle.exp (2 * Real.pi * m * (s : ℝ)))
      (p'' := fun _ s => Circle.exp (2 * Real.pi * ((2 * m : ℤ) : ℝ) * (s : ℝ)))
      (fun i t => ?_) (fun i t => ?_) (fun i t => ?_)).2 fun _ t => ⟨fun ht => ?_, fun ht => ?_⟩
    iterate 3 (fin_cases i; rfl)
    · rw [show (doubleTime t : ℝ) = 2 * (t : ℝ) from
        coe_projIcc_of_mem ⟨by linarith [t.2.1], by linarith⟩]
      push_cast
      ring_nf
    · rw [show (doubleTimeSub t : ℝ) = 2 * (t : ℝ) - 1 from
        coe_projIcc_of_mem ⟨by linarith, by linarith [t.2.2]⟩]
      push_cast
      rw [show 2 * Real.pi * (2 * (m : ℝ)) * t =
        2 * Real.pi * m * (2 * (t : ℝ) - 1) + m * (2 * Real.pi) by ring, Circle.exp_add,
        Circle.exp_int_mul_two_pi, mul_one]
  refine ⟨h, fun δ hδ => ?_⟩
  have e := mk_eq_mk_of_isComposition (o := o) (k := k) hδ h
  refine ⟨e, fun hm heq => hm ?_⟩
  have h2 : 2 * m = m := (mk_turnArc_eq_mk_turnArc_iff o k _ _).1 (e.symm.trans heq)
  omega

/-- Example (a move that changes the winding, alone and in a composite).  In the thickened
punctured plane the vertical arc `γ` and the result `γ'` of an `A_1`-move on it have the same
class for `k = 1`, and they wind around the puncture by different angles; `γ` is the composite
of itself with itself, and a composite of `γ'` with `γ` has the class of `γ` for `k = 1`. -/
theorem exists_mk_one_eq_not_sameAngle :
    ∃ (U : TopologicalSpace.Opens ℂ) (o : Manifold.Orientation 𝓘(ℝ, ℂ) U) (x : U)
      (w : U × unitInterval → Circle) (γ γ' δ : StringLink 𝓘(ℝ, ℂ) (fun _ : Fin 1 => x)),
      Continuous w ∧
        StringLinkAClass.mk o 1 γ = StringLinkAClass.mk o 1 γ' ∧
        ¬ SameAngle w (γ.arc 0) (γ'.arc 0) ∧ IsComposition γ γ γ ∧ IsComposition γ' γ δ ∧
        StringLinkAClass.mk o 1 δ = StringLinkAClass.mk o 1 γ := by
  obtain ⟨γ', hs, hne⟩ := exists_isSurgery_puncturedStrand_not_sameAngle
  have hdeg : puncturedLeafEdge.aDegree = 1 :=
    aDegree_of_isConnected _ isConnected_carrier_puncturedLeafEdge
  have hself : IsComposition puncturedStrand puncturedStrand puncturedStrand :=
    (isComposition_iff_of_graph (p := fun _ _ => puncturedBase) (p' := fun _ _ => puncturedBase)
      (p'' := fun _ _ => puncturedBase) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).2
      fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨G', δ, -, -, -, hδ⟩ := hself.exists_isSurgery_lower hs
  obtain ⟨e, e'⟩ := mk_eq_mk_of_isComposition_isSurgery_left puncturedLeafEdge
    isAdmissible_puncturedLeafEdge hdeg hs hself hδ
  exact ⟨puncturedPlane, puncturedOrientation, puncturedBase, puncturedDir, puncturedStrand, γ',
    δ, continuous_puncturedDir, e, hne, hself, hδ, e'.symm⟩

/-- Property (invariants of `A`-type `k`).  A string link and the result of surgery on a
connected admissible clasper of `A`-degree `k + 1` have the same class for `k + 1`, and every
invariant of `A`-type `k` takes the same value on them. -/
theorem mk_eq_and_invariant_eq_of_isSurgery {X : Type*} [AddCommGroup X]
    {γ γ₁ : StringLink I x}
    (G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ.carrier)
    (hconn : IsConnected G.carrier) (hadm : G.IsAdmissible) (hdeg : G.aDegree = k + 1)
    (hs : γ.IsSurgery G γ₁)
    (f : FreeAbelianGroup (Quot (Link.Equivalent (I := I.prod (𝓡∂ 1)) (M := S × unitInterval)
      (P := fun e : Fin n × Bool => (x e.1, if e.2 then 1 else 0)) (c := 0))) →+ X)
    (hf : Link.IsOfAType (o.prod (Manifold.Orientation.icc 0 1)) k f) :
    StringLinkAClass.mk o (k + 1) γ = StringLinkAClass.mk o (k + 1) γ₁ ∧
      f (FreeAbelianGroup.of (Quot.mk _ γ₁)) = f (FreeAbelianGroup.of (Quot.mk _ γ)) := by
  refine ⟨mk_eq_mk_of_isAMove ⟨G, γ₁, hadm, hdeg, hs, Link.Equivalent.refl γ₁⟩, ?_⟩
  have h := Link.sub_mem_aFiltration_of_isSurgery hconn hadm hs
  rw [hdeg] at h
  exact sub_eq_zero.1 ((map_sub f _ _).symm.trans (hf _ h))

/-- Property (winding).  In the thickening of a Hausdorff surface, string links with the same
class for some `k ≥ 2` wind by the same angle along each strand, with respect to every continuous
map to the circle. -/
theorem sameAngle_of_mk_eq_mk [T2Space S] (hk : 2 ≤ k) {γ γ' : StringLink I x}
    (h : StringLinkAClass.mk o k γ = StringLinkAClass.mk o k γ') {w : S × unitInterval → Circle}
    (hw : Continuous w) (i : Fin n) : SameAngle w (γ.arc i) (γ'.arc i) :=
  Link.AEquivalent.sameAngle hk (mk_eq_mk_iff.1 h) hw i

/-- Example (distinct classes in dimension three).  In the thickened punctured plane the
vertical arc and the result of an `A_1`-move on it, which winds once around the puncture, have
the same class for `k = 1` and different classes for every `k ≥ 2`. -/
theorem exists_mk_one_eq_forall_mk_ne :
    ∃ (U : TopologicalSpace.Opens ℂ) (o : Manifold.Orientation 𝓘(ℝ, ℂ) U) (x : U)
      (γ γ' : StringLink 𝓘(ℝ, ℂ) (fun _ : Fin 1 => x)),
      StringLinkAClass.mk o 1 γ = StringLinkAClass.mk o 1 γ' ∧
        ∀ k, 2 ≤ k → StringLinkAClass.mk o k γ ≠ StringLinkAClass.mk o k γ' := by
  obtain ⟨U, o, x, w, γ, γ', -, hw, h1, hne, -⟩ := exists_mk_one_eq_not_sameAngle
  exact ⟨U, o, x, γ, γ', h1, fun k hk h => hne (sameAngle_of_mk_eq_mk hk h hw 0)⟩

end Clasper.StringLinkAClassSanity
