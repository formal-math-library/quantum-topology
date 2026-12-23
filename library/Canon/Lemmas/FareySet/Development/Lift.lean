/-
The Farey set of a table of glued triangles: a lifted triangulation, with its map of corners,
over every connected table.
-/
import Canon.Lemmas.FareySet.Development.Cusps
import Canon.Lemmas.FareySet.FareyUnique
import Canon.Lemmas.Surface.IdealVertex

/-!
# The Farey set of a table of glued triangles

Let `side : Fin n → Fin 3 → ι` label the sides of `n` triangles, no label being used three
times, in such a way that any two triangles are joined by a chain of triangles with a common
label.  The surface glued from the triangles is then connected, and this file constructs its
Farey set together with the lift of its triangulation:

* the set `C` of the cusps of the unfolding of the table into the Farey triangulation, with the
  cyclic order of the rational projective line;
* the group `G` of the permutations of `C` given by the matrices of the closed walks, which acts
  on `C` as a Farey action: it is the fundamental group of the surface;
* the labelling of the pairs of cusps joined by an edge of the unfolding, which has the laws of
  the lifted edges of an ideal triangulation (`FareySet.IdealTriangulation.IsLabelling`);
* the map from the corners of the unfolding to the corners of the table, which has the four
  properties of the map of corners of a lift (`FareySet.IdealTriangulation.IsCornerMap`).

By `FareySet.IdealTriangulation.exists_equiv_of_isCornerMap` this lift is the only one, so that
this is *the* Farey set of the surface glued from the table.

## Main statements

* `FareySet.Development.isFareyAction`: the group of the closed walks acts on the cusps of the
  unfolding as a Farey action.
* `FareySet.Development.isLabelling`, `FareySet.Development.isCornerMap`: the laws of the lift.
* `FareySet.Development.exists_isLabelling_isCornerMap`: every connected table of glued
  triangles has a lift.
-/

open scoped MatrixGroups

namespace FareySet

namespace Development

open Modular IdealTriangulation

variable {F ι : Type*} (side : F → Fin 3 → ι) (a₀ : F × Fin 3)

/-- The cusps of the unfolding of the table `side` from the corner `a₀`, as a type. -/
def UnfoldedCusp : Type := {x : Cusp // IsCusp side a₀ x}

/-- The cusps of the unfolding are ordered as the rational numbers, with the cusp at infinity
last. -/
noncomputable instance : LinearOrder (UnfoldedCusp side a₀) :=
  inferInstanceAs (LinearOrder {x : Cusp // IsCusp side a₀ x})

/-- The cyclic order of the cusps of the unfolding: that of the rational projective line. -/
noncomputable instance : CircularOrder (UnfoldedCusp side a₀) :=
  LinearOrder.toCircularOrder (UnfoldedCusp side a₀)

variable {side a₀}

/-- The cyclic order of the cusps of the unfolding is that of the rational projective line. -/
theorem sbtw_iff_coe {a b c : UnfoldedCusp side a₀} :
    sbtw a b c ↔ sbtw (a.1 : Cusp) b.1 c.1 :=
  Iff.rfl

variable (side a₀)

/-- The matrices of the closed walks at the corner `a₀`, as a subgroup of the modular group. -/
def loopGroup : Subgroup SL(2, ℤ) where
  carrier := {h | Walk side a₀ a₀ h}
  mul_mem' := fun h h' => Walk.trans h h'
  one_mem' := Walk.refl
  inv_mem' := fun h => Walk.symm h

/-- The matrices of the closed walks permute the cusps of the unfolding. -/
instance : MulAction (loopGroup side a₀) (UnfoldedCusp side a₀) where
  smul h x := ⟨(h : SL(2, ℤ)) • x.1, x.2.smul h.2⟩
  one_smul x := Subtype.ext (one_smul SL(2, ℤ) x.1)
  mul_smul h h' x := Subtype.ext (mul_smul (h : SL(2, ℤ)) (h' : SL(2, ℤ)) x.1)

/-- The group of the deck transformations of the unfolding: the permutations of its cusps given
by the matrices of the closed walks.  A matrix and its opposite give the same permutation. -/
def deckGroup : Subgroup (Equiv.Perm (UnfoldedCusp side a₀)) :=
  (MulAction.toPermHom (loopGroup side a₀) (UnfoldedCusp side a₀)).range

variable {side a₀}

/-- A deck transformation is given by the matrix of a closed walk. -/
theorem exists_walk_of_deck (g : deckGroup side a₀) :
    ∃ h : SL(2, ℤ), Walk side a₀ a₀ h ∧
      ∀ x : UnfoldedCusp side a₀, (g • x).1 = h • x.1 := by
  obtain ⟨g, h, rfl⟩ := g
  exact ⟨h, h.2, fun _ => rfl⟩

/-- The matrix of a closed walk gives a deck transformation. -/
theorem exists_deck_of_walk {h : SL(2, ℤ)} (hh : Walk side a₀ a₀ h) :
    ∃ g : deckGroup side a₀,
      ∀ x : UnfoldedCusp side a₀, (g • x).1 = h • x.1 :=
  ⟨⟨_, ⟨⟨h, hh⟩, rfl⟩⟩, fun _ => rfl⟩

/-- A deck transformation given by a matrix that is the identity up to sign is the identity. -/
theorem deck_eq_one {g : deckGroup side a₀} {h : SL(2, ℤ)}
    (hg : ∀ x : UnfoldedCusp side a₀, (g • x).1 = h • x.1) (hh : EqSign h 1) : g = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Subtype.ext
  have := hg x
  rw [hh.smul_eq, one_smul] at this
  exact this

/-- The cusp at infinity, as a cusp of the unfolding. -/
def cuspInfty : UnfoldedCusp side a₀ :=
  ⟨infty, ⟨a₀, 1, Walk.refl, one_smul _ _⟩⟩

/-- The cusp `0`, as a cusp of the unfolding. -/
def cuspZero : UnfoldedCusp side a₀ :=
  ⟨ofRat 0, ⟨next a₀, 1 * turn, Walk.refl.rot, by rw [mul_turn_smul_infty, one_smul]⟩⟩

/-- The cusp `1`, as a cusp of the unfolding. -/
def cuspOne : UnfoldedCusp side a₀ :=
  ⟨ofRat 1, ⟨next (next a₀), 1 * turn * turn, Walk.refl.rot.rot, by
    rw [mul_turn_turn_smul_infty, one_smul]⟩⟩

/-- **The closed walks act on the cusps of the unfolding as a Farey action**: the action
preserves the cyclic order, an element other than the identity fixes at most one cusp, and it
has infinite order. -/
theorem isFareyAction (hs : Surface.SideLeTwo side) :
    IsFareyAction (deckGroup side a₀) (UnfoldedCusp side a₀) where
  btw_smul g a b c habc := by
    obtain ⟨h, -, hg⟩ := exists_walk_of_deck g
    rw [btw_iff_not_sbtw] at habc ⊢
    intro h'
    apply habc
    rw [sbtw_iff_coe] at h' ⊢
    rw [hg, hg, hg] at h'
    exact (Modular.sbtw_smul_iff h _ _ _).mp h'
  eq_one_of_smul_eq g a b hab ha hb := by
    obtain ⟨h, -, hg⟩ := exists_walk_of_deck g
    refine deck_eq_one hg (eqSign_one_of_smul_eq_of_ne (fun e => hab (Subtype.ext e)) ?_ ?_)
    · rw [← hg, ha]
    · rw [← hg, hb]
  eq_one_of_pow_eq_one g n hn hgn := by
    obtain ⟨h, hh, hg⟩ := exists_walk_of_deck g
    have hpow : ∀ (m : ℕ) (x : UnfoldedCusp side a₀), ((g ^ m) • x).1 = (h ^ m) • x.1 := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih => intro x; rw [pow_succ, pow_succ, mul_smul, mul_smul, ih, hg]
    have h1 : EqSign (h ^ n) 1 := by
      refine eqSign_one_of_smul_eq ?_ ?_
      · have := hpow n (cuspInfty (side := side) (a₀ := a₀))
        rw [hgn, one_smul] at this
        exact this.symm
      · have := hpow n (cuspZero (side := side) (a₀ := a₀))
        rw [hgn, one_smul] at this
        exact this.symm
    exact deck_eq_one hg (hh.eqSign_one_of_isTorsion hs ⟨n, hn, h1⟩)

/-! ### The labelling of the pairs of cusps -/

variable (side a₀)

open Classical in
/-- The labelling of the pairs of cusps of the unfolding: a pair of cusps joined by an edge of
the unfolding has the label of that edge, and the other pairs have none. -/
noncomputable def label (s : Sym2 (UnfoldedCusp side a₀)) : Option ι :=
  if h : ∃ e, ∃ x y : UnfoldedCusp side a₀, s = s(x, y) ∧ IsEdge side a₀ x.1 y.1 e then
    some h.choose
  else none

variable {side a₀}

/-- A pair of cusps has the label `e` exactly when an edge of the unfolding with the label `e`
joins them. -/
theorem label_eq_some_iff (hs : Surface.SideLeTwo side) {x y : UnfoldedCusp side a₀} {e : ι} :
    label side a₀ s(x, y) = some e ↔ IsEdge side a₀ x.1 y.1 e := by
  have key : ∀ e', (∃ x' y' : UnfoldedCusp side a₀, s(x, y) = s(x', y') ∧
      IsEdge side a₀ x'.1 y'.1 e') → IsEdge side a₀ x.1 y.1 e' := by
    rintro e' ⟨x', y', hxy, he'⟩
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he'
    · exact he'.symm
  unfold label
  split_ifs with h
  · have h1 := key _ h.choose_spec
    constructor
    · intro he
      rw [← Option.some.inj he]
      exact h1
    · intro he
      rw [h1.unique hs he]
  · constructor
    · intro he
      exact absurd he (by simp)
    · intro he
      exact absurd ⟨e, x, y, rfl, he⟩ h

/-- A pair of cusps has a label exactly when an edge of the unfolding joins them. -/
theorem label_isSome_iff (hs : Surface.SideLeTwo side) {x y : UnfoldedCusp side a₀} :
    (label side a₀ s(x, y)).isSome ↔ ∃ e, IsEdge side a₀ x.1 y.1 e := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun e => label_eq_some_iff hs

/-- **The labelled pairs of cusps of the unfolding have the laws of the lifted edges of an ideal
triangulation.** -/
theorem isLabelling (hs : Surface.SideLeTwo side) :
    IsLabelling (deckGroup side a₀) (label side a₀) where
  label_smul g s := by
    obtain ⟨h, hh, hg⟩ := exists_walk_of_deck g
    induction s using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk]
      ext e
      rw [label_eq_some_iff hs, label_eq_some_iff hs, hg, hg]
      constructor
      · intro he
        have := he.smul hh.symm
        rwa [inv_smul_smul, inv_smul_smul] at this
      · exact fun he => he.smul hh
  exists_smul_eq s t i hs' ht := by
    induction s using Sym2.ind with
    | _ x y =>
      induction t using Sym2.ind with
      | _ x' y' =>
        rw [label_eq_some_iff hs] at hs' ht
        obtain ⟨m, hm, h⟩ := hs'.exists_walk_smul ht
        obtain ⟨g, hg⟩ := exists_deck_of_walk hm
        refine ⟨g, ?_⟩
        rw [Sym2.map_mk, Sym2.eq_iff]
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext ((hg x).trans h1), Subtype.ext ((hg y).trans h2)⟩
        · exact Or.inr ⟨Subtype.ext ((hg x).trans h1), Subtype.ext ((hg y).trans h2)⟩
  label_eq_none_of_isDiag s hd := by
    induction s using Sym2.ind with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      rw [Option.eq_none_iff_forall_ne_some]
      intro e he
      exact ((label_eq_some_iff hs).mp he).ne rfl
  not_crosses s t hs' ht hc := by
    obtain ⟨a, b, c, d, rfl, rfl, h1, h2⟩ := hc
    obtain ⟨e, he⟩ := (label_isSome_iff hs).mp hs'
    obtain ⟨e', he'⟩ := (label_isSome_iff hs).mp ht
    exact not_linked_of_abs_det_eq_one he.abs_det he'.abs_det h1 h2
  finite_crosses s := by
    induction s using Sym2.ind with
    | _ a b =>
      have hfin := (finite_linked_abs_det_eq_one a.1 b.1).image
        (fun p : Cusp × Cusp => s(p.1, p.2))
      refine Set.Finite.of_finite_image (f := Sym2.map Subtype.val) (hfin.subset ?_)
        (Sym2.map.injective Subtype.val_injective).injOn
      rintro _ ⟨t, ⟨ht, hc⟩, rfl⟩
      induction t using Sym2.ind with
      | _ c d =>
        obtain ⟨e, he⟩ := (label_isSome_iff hs).mp ht
        rcases crosses_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(c.1, d.1), ⟨he.abs_det, h1, h2⟩, rfl⟩
        · refine ⟨(d.1, c.1), ⟨he.symm.abs_det, h1, h2⟩, ?_⟩
          change s(d.1, c.1) = s(c.1, d.1)
          exact Sym2.eq_swap
  exists_crosses s hd hn := by
    induction s using Sym2.ind with
    | _ x y =>
      have hxy : x.1 ≠ y.1 := fun e => hd (Sym2.mk_isDiag_iff.mpr (Subtype.ext e))
      have hno : ∀ e, ¬ IsEdge side a₀ x.1 y.1 e := fun e he => by
        rw [(label_eq_some_iff hs).mpr he] at hn
        exact absurd hn (by simp)
      obtain ⟨c, d, e, he, h1, h2⟩ := exists_isEdge_sbtw hs x.2 y.2 hxy hno
      refine ⟨s(⟨c, he.isCusp_left⟩, ⟨d, he.isCusp_right⟩), ?_, x, y, _, _, rfl, rfl, h1, h2⟩
      exact (label_isSome_iff hs).mpr ⟨e, he⟩
  exists_three := by
    refine ⟨cuspInfty, cuspZero, cuspOne, ?_, ?_, ?_⟩
    · exact fun e => infty_ne_ofRat_zero (congrArg Subtype.val e)
    · exact fun e => by
        have := ofRat_injective (congrArg Subtype.val e)
        norm_num at this
    · exact fun e => (ofRat_ne_infty 1) (congrArg Subtype.val e).symm

/-! ### The map of corners -/

variable (side a₀)

open Classical in
/-- The map of corners of the unfolding: a corner of the unfolding goes to the corner of the
table over which it lies, and the other triples of cusps go to the corner `a₀`. -/
noncomputable def cornerMap (c : UnfoldedCusp side a₀ × UnfoldedCusp side a₀ ×
    UnfoldedCusp side a₀) : F × Fin 3 :=
  if h : ∃ b, IsCornerOver side a₀ c.1.1 c.2.1.1 c.2.2.1 b then h.choose else a₀

variable {side a₀}

/-- The map of corners sends a corner of the unfolding to the corner of the table under it. -/
theorem cornerMap_eq (hs : Surface.SideLeTwo side) {v x y : UnfoldedCusp side a₀}
    {b : F × Fin 3} (h : IsCornerOver side a₀ v.1 x.1 y.1 b) :
    cornerMap side a₀ (v, x, y) = b := by
  have h' : ∃ b, IsCornerOver side a₀ v.1 x.1 y.1 b := ⟨b, h⟩
  unfold cornerMap
  rw [dif_pos h']
  exact h'.choose_spec.unique hs h

/-- The corners of the labelling are the corners of the unfolding. -/
theorem isCorner_iff (hs : Surface.SideLeTwo side) {v x y : UnfoldedCusp side a₀} :
    IsCorner (label side a₀) v x y ↔ ∃ b, IsCornerOver side a₀ v.1 x.1 y.1 b := by
  constructor
  · rintro ⟨h, h1, h2, h3⟩
    obtain ⟨e₁, he₁⟩ := (label_isSome_iff hs).mp h1
    obtain ⟨e₂, he₂⟩ := (label_isSome_iff hs).mp h2
    obtain ⟨e₃, he₃⟩ := (label_isSome_iff hs).mp h3
    exact exists_isCornerOver hs he₁ he₂ he₃ h
  · rintro ⟨b, hb⟩
    exact ⟨hb.sbtw, (label_isSome_iff hs).mpr ⟨_, hb.isEdge⟩,
      (label_isSome_iff hs).mpr ⟨_, hb.next.isEdge⟩,
      (label_isSome_iff hs).mpr ⟨_, hb.next.next.isEdge⟩⟩

/-- Every corner of the table is reached by a walk from `a₀` when any two triangles are joined
by a chain of triangles with a common label. -/
theorem exists_walk_of_faceLinked
    (hconn : ∀ f, Relation.ReflTransGen (Surface.FaceLinked side) a₀.1 f) (b : F × Fin 3) :
    ∃ g, Walk side a₀ b g := by
  have hface : ∀ c : F × Fin 3, (∃ g, Walk side a₀ c g) → ∀ k, ∃ g, Walk side a₀ (c.1, k) g := by
    rintro c ⟨g, hg⟩ k
    have h3 : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 1 + 1 := by decide
    rcases h3 c.2 k with rfl | rfl | rfl
    · exact ⟨g, hg⟩
    · exact ⟨_, hg.rot⟩
    · exact ⟨_, hg.rot.rot⟩
  have key : ∀ f, Relation.ReflTransGen (Surface.FaceLinked side) a₀.1 f →
      ∀ k, ∃ g, Walk side a₀ (f, k) g := by
    intro f hf
    induction hf with
    | refl => exact hface a₀ ⟨1, Walk.refl⟩
    | @tail f f' _ hff' ih =>
      obtain ⟨k, l, hkl⟩ := hff'
      obtain ⟨g, hg⟩ := ih k
      refine hface (f', l) ?_
      by_cases hne : ((f, k) : F × Fin 3) = (f', l)
      · rw [← hne]
        exact ⟨g, hg⟩
      · exact ⟨_, hg.flip ⟨hkl, hne⟩⟩
  exact key b.1 (hconn b.1) b.2

/-- **The map of corners of the unfolding has the four properties of the map of corners of a
lift**, when every corner of the table is reached by a walk. -/
theorem isCornerMap {n : ℕ} {side : Fin n → Fin 3 → ι} {a₀ : Fin n × Fin 3}
    (hs : Surface.SideLeTwo side) (hconn : ∀ b : Fin n × Fin 3, ∃ g, Walk side a₀ b g) :
    IsCornerMap (deckGroup side a₀) (label side a₀) side (cornerMap side a₀) where
  label_eq v x y h := by
    obtain ⟨b, hb⟩ := (isCorner_iff hs).mp h
    rw [cornerMap_eq hs hb]
    exact (label_eq_some_iff hs).mpr hb.isEdge
  rotate v x y h := by
    obtain ⟨b, hb⟩ := (isCorner_iff hs).mp h
    rw [cornerMap_eq hs hb, cornerMap_eq hs hb.next]
    rfl
  surj c := by
    obtain ⟨g, hg⟩ := hconn c
    refine ⟨⟨g • infty, hg.isCusp⟩, ⟨g • ofRat 0, hg.isCusp_zero⟩,
      ⟨g • ofRat 1, ⟨_, _, hg.rot.rot, mul_turn_turn_smul_infty g⟩⟩, ?_, ?_⟩
    · exact (isCorner_iff hs).mpr ⟨c, hg.isCornerOver⟩
    · exact cornerMap_eq hs hg.isCornerOver
  eq_iff v x y v' x' y' h h' := by
    obtain ⟨b, hb⟩ := (isCorner_iff hs).mp h
    obtain ⟨b', hb'⟩ := (isCorner_iff hs).mp h'
    rw [cornerMap_eq hs hb, cornerMap_eq hs hb']
    constructor
    · rintro rfl
      obtain ⟨m, hm, h1, h2, h3⟩ := hb.exists_walk_smul hb'
      obtain ⟨g, hg⟩ := exists_deck_of_walk hm
      refine ⟨g, ?_⟩
      rw [Prod.smul_mk, Prod.smul_mk]
      exact Prod.ext (Subtype.ext ((hg v).trans h1))
        (Prod.ext (Subtype.ext ((hg x).trans h2)) (Subtype.ext ((hg y).trans h3)))
    · rintro ⟨g, hg⟩
      obtain ⟨m, hm, hgm⟩ := exists_walk_of_deck g
      rw [Prod.smul_mk, Prod.smul_mk, Prod.mk.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl, rfl⟩ := hg
      have hsm := hb.smul hm
      rw [← hgm, ← hgm, ← hgm] at hsm
      exact hsm.unique hs hb'

/-- **Every connected table of glued triangles has a lift to a Farey set.**  Let `side` label
the sides of `n` triangles, no label being used three times, any two triangles being joined by a
chain of triangles with a common label.  Then there are a group `G` acting on a cyclically
ordered set `C` as a Farey action, a labelling of the pairs of points of `C` with the laws of the
lifted edges of an ideal triangulation, and a map of its corners onto the corners of the
triangles with the four properties of the map of corners of a lift. -/
theorem exists_isLabelling_isCornerMap {n : ℕ} {ι : Type*} (side : Fin n → Fin 3 → ι)
    (hs : Surface.SideLeTwo side) (f₀ : Fin n)
    (hconn : ∀ f, Relation.ReflTransGen (Surface.FaceLinked side) f₀ f) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (_ : IsFareyAction G C) (label : Sym2 C → Option ι) (π : C × C × C → Fin n × Fin 3),
      IsLabelling G label ∧ IsCornerMap G label side π :=
  ⟨deckGroup side (f₀, 0), UnfoldedCusp side (f₀, 0), inferInstance, inferInstance,
    inferInstance, isFareyAction hs, label side (f₀, 0), cornerMap side (f₀, 0), isLabelling hs,
    isCornerMap hs (exists_walk_of_faceLinked hconn)⟩

end Development

end FareySet
