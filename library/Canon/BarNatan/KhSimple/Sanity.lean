/-
Tests for Kh-simple tangle diagrams.
-/
import Canon.BarNatan.KhSimple
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.KhSimple
import Canon.Lemmas.BarNatan.LocalEquivComp
import Canon.Lemmas.BarNatan.MovieLocalChainMap
import Canon.Lemmas.BarNatan.MovieReidemeisterThreeSign
import Canon.Lemmas.BarNatan.PlanarCrossingless

/-!
# Tests for Kh-simple tangle diagrams

Pairings are Kh-simple (Lemma 8.6 of the source): a diagram without crossings and without
closed curves has no automorphisms of degree `0` of its bracket but the identity and its
negative; so are a strand, two strands across a disk with
four ends in their two positions, and the empty diagram.  In a Kh-simple diagram without
crossings the automorphisms of degree `0` of the smoothing are the identity and its negative,
nothing being lost modulo homotopy; two circles are not Kh-simple, because exchanging them is
another automorphism.  With crossings: the strand with a curl, two strands of which one passes
over the other and back, and the three strands that cross around a triangle are Kh-simple.  The order in which the states of the
diagram are listed plays no part.
-/

namespace BarNatan.KhSimpleSanity

open CategoryTheory
open OrientedTangleDiagram (strand parallel turnback circles)

/-! ### Pairings -/

/-- Reversing the numbering of the marked points turns one direction of rotation into the other. -/
theorem rev_finRotate_symm : ∀ {k : ℕ} (q : Fin k),
    Fin.rev ((finRotate k).symm q) = finRotate k (Fin.rev q)
  | 0, q => q.elim0
  | k + 1, q => by
    obtain ⟨p, rfl⟩ := (finRotate (k + 1)).surjective q
    rw [Equiv.symm_apply_apply, finRotate_apply, finRotate_apply, Fin.rev_add]
    simp [sub_add_cancel]

/-- **A disk with a picture in it can be closed up**: the mirror image of the arcs of a smoothing
is a planar arc diagram whose only hole carries the marked points. -/
theorem exists_isDrawable_closing {k : ℕ} (O : Smoothing k) :
    ∃ D : ArcDiagram (Fin 1) (fun _ => k) 0, D.IsDrawable := by
  let D : ArcDiagram (Fin 1) (fun _ => k) 0 :=
    { pair := Sum.elim (fun q => q.elim0) fun y => Sum.inr ⟨0, Fin.rev (O.pair (Fin.rev y.2))⟩
      pair_pair := by
        rintro (q | ⟨i, p⟩)
        · exact q.elim0
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          simp [O.pair_pair]
      pair_ne := by
        rintro (q | ⟨i, p⟩) h
        · exact q.elim0
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          have h' : Fin.rev (O.pair (Fin.rev p)) = p := by simpa using h
          exact O.pair_ne (Fin.rev p) (Fin.rev_injective (h'.trans (Fin.rev_rev p).symm))
      loops := 0 }
  let φ : ArcEnd (Fin 0) (fun i => i.elim0) k ≃ ArcEnd (Fin 1) (fun _ => k) 0 :=
    { toFun := Sum.elim (fun q => Sum.inr ⟨0, Fin.rev q⟩) fun y => y.1.elim0
      invFun := Sum.elim (fun q => q.elim0) fun y => Sum.inl (Fin.rev y.2)
      left_inv := by
        rintro (q | ⟨i, _⟩)
        · simp
        · exact i.elim0
      right_inv := by
        rintro (q | ⟨i, p⟩)
        · exact q.elim0
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          simp }
  refine ⟨D, (ArcDiagram.isDrawable_congr φ ?_ ?_).1 O.toArcDiagram_isDrawable⟩
  · rintro (q | ⟨i, _⟩)
    · exact congrArg (fun p : Fin k =>
        (Sum.inr ⟨0, p⟩ : ArcEnd (Fin 1) (fun _ => k) 0)) (rev_finRotate_symm q)
    · exact i.elim0
  · rintro (q | ⟨i, _⟩)
    · exact congrArg (fun p : Fin k =>
        (Sum.inr ⟨0, Fin.rev (O.pair p)⟩ : ArcEnd (Fin 1) (fun _ => k) 0)) (Fin.rev_rev q).symm
    · exact i.elim0

section Pairing

variable {s : List Bool} {P : OrientedTangleDiagram s}

/-- **Pairings are Kh-simple** (Lemma 8.6 of the source): a diagram without crossings whose
smoothing has no closed curves is Kh-simple. -/
theorem isKhSimple_of_isEmpty_loop (hP : P.numCrossings = 0)
    [IsEmpty (P.smoothing (crossinglessState hP)).Loop] : P.IsKhSimple := by
  intro φ so
  obtain ⟨n, hn, h⟩ := φ.exists_map_bracketHom_eq_zsmul_id hP
    (exists_isDrawable_closing (P.smoothing (crossinglessState hP))) so
  rcases hn with rfl | rfl
  · exact Or.inl (h.trans (one_smul ℤ _))
  · exact Or.inr (h.trans (neg_one_zsmul _))

/-- In a Kh-simple diagram without crossings, the only automorphisms of degree `0` of the
smoothing, in `Cob3l`, are the identity and minus the identity: the bracket is the smoothing in
degree `0`, and nothing is lost modulo homotopy. -/
theorem eq_id_or_eq_neg_id_of_isKhSimple (hP : P.numCrossings = 0) (h : P.IsKhSimple)
    (f g : Cob3l.of (P.smoothing (crossinglessState hP)) ⟶
      Cob3l.of (P.smoothing (crossinglessState hP)))
    (hf : f ∈ Cob3l.homogeneous (P.smoothing (crossinglessState hP))
      (P.smoothing (crossinglessState hP)) 0)
    (hfg : f ≫ g = 𝟙 _) (hgf : g ≫ f = 𝟙 _) : f = 𝟙 _ ∨ f = -𝟙 _ := by
  let so : LinearOrder P.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rcases h (LocalEquiv.ofCrossingless hP f g hf hfg hgf) so with h1 | h1
  · refine Or.inl ((eq_of_map_bracketHom_crossinglessEntry_eq hP so (h1.trans ?_)).trans
      (one_smul ℤ _))
    exact ((map_bracketHom_crossinglessEntry_zsmul_id hP so 1).trans (one_smul ℤ _)).symm
  · refine Or.inr ((eq_of_map_bracketHom_crossinglessEntry_eq hP so (h1.trans ?_)).trans
      (neg_one_zsmul _))
    exact ((map_bracketHom_crossinglessEntry_zsmul_id hP so (-1)).trans (neg_one_zsmul _)).symm

end Pairing

/-- A strand across a disk with two ends is Kh-simple, in either direction. -/
theorem isKhSimple_strand (a : Bool) : (strand a).IsKhSimple :=
  have := isEmpty_loop_of_strand (strand a) rfl (crossinglessState (X := strand a) rfl)
  isKhSimple_of_isEmpty_loop (P := strand a) rfl

/-- Two parallel strands across a disk with four ends are Kh-simple, in all directions. -/
theorem isKhSimple_parallel (a c : Bool) : (parallel a c).IsKhSimple :=
  have := isEmpty_loop_of_parallel (parallel a c) rfl
    (crossinglessState (X := parallel a c) rfl)
  isKhSimple_of_isEmpty_loop (P := parallel a c) rfl

/-- The smoothing of two strands that turn back has no closed curves. -/
theorem isEmpty_loop_turnback (a : Bool) (v : (turnback a).State) :
    IsEmpty ((turnback a).smoothing v).Loop := by
  have : IsEmpty (turnback a).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  obtain rfl : v = ![] := Subsingleton.elim _ _
  exact Fintype.card_eq_zero_iff.1
    (by decide +kernel : Fintype.card (TangleDiagram.turnback.smoothing ![]).Loop = 0)

/-- Two strands that turn back across a disk with four ends, the other pairing of its ends
without crossings, are Kh-simple. -/
theorem isKhSimple_turnback (a : Bool) : (turnback a).IsKhSimple :=
  have := isEmpty_loop_turnback a (crossinglessState (X := turnback a) rfl)
  isKhSimple_of_isEmpty_loop (P := turnback a) rfl

/-- The empty diagram is Kh-simple. -/
theorem isKhSimple_circles_zero (ccw : Fin 0 → Bool) : (circles 0 ccw).IsKhSimple :=
  have : IsEmpty ((circles 0 ccw).smoothing (crossinglessState (X := circles 0 ccw) rfl)).Loop :=
    Fintype.card_eq_zero_iff.1 (by decide +kernel +revert)
  isKhSimple_of_isEmpty_loop (P := circles 0 ccw) rfl

/-! ### Closed curves -/

/-- The renaming of the two closed curves of the smoothing of two circles that exchanges
them. -/
def swapLoops (ccw : Fin 2 → Bool) :
    ((circles 2 ccw).smoothing (crossinglessState (X := circles 2 ccw) rfl)).Iso
      ((circles 2 ccw).smoothing (crossinglessState (X := circles 2 ccw) rfl)) :=
  ⟨fun _ => rfl, Equiv.sumCongr (Equiv.swap (0 : Fin 2) (1 : Fin 2)) (Equiv.refl _)⟩

/-- Khovanov's topological field theory on the product cobordism that exchanges two circles:
the state in which the first circle carries `v₋` goes to the state in which the second one
does, and not to itself. -/
theorem khovanovEntry_swapLoops (ccw : Fin 2 → Bool) :
    (Cobordism.ofIso (swapLoops ccw)).khovanovEntry
        {Sum.inl (0 : Fin 2)} {Sum.inl (0 : Fin 2)} = 0 ∧
      (Cobordism.ofIso (swapLoops ccw)).khovanovEntry
        {Sum.inl (0 : Fin 2)} {Sum.inl (1 : Fin 2)} = 1 := by
  decide +kernel +revert

/-- **Two circles are not Kh-simple**: the product cobordism that exchanges them is an
automorphism of degree `0` of their bracket, and it is neither the identity nor minus the
identity, as one sees on the states of Khovanov's topological field theory in which one of the
two circles carries `v₋`. -/
theorem not_isKhSimple_circles_two (ccw : Fin 2 → Bool) : ¬ (circles 2 ccw).IsKhSimple := by
  intro h
  rcases eq_id_or_eq_neg_id_of_isKhSimple (P := circles 2 ccw) rfl h
    (Cob3l.homMk (Cobordism.ofIso (swapLoops ccw)))
    (Cob3l.homMk (Cobordism.ofIso (swapLoops ccw).symm))
    (by
      have h0 := Cob3l.homMk_mem_homogeneous (Cobordism.ofIso (swapLoops ccw))
      rwa [Cobordism.degree_ofIso] at h0)
    (by rw [Cob3l.homMk_comp, Cobordism.ofIso_comp_ofIso_symm, Cob3l.homMk_id])
    (by rw [Cob3l.homMk_comp, Cobordism.ofIso_symm_comp_ofIso, Cob3l.homMk_id]) with h1 | h1
  · rw [← Cob3l.homMk_id] at h1
    refine Cob3l.homMk_ne_of_khovanovEntry_ne (C := Cobordism.ofIso (swapLoops ccw))
      (C' := Cobordism.id _) {Sum.inl (0 : Fin 2)} {Sum.inl (0 : Fin 2)} ?_ h1
    rw [(khovanovEntry_swapLoops ccw).1, Cobordism.khovanovEntry_id, if_pos rfl]
    exact zero_ne_one
  · refine Cob3l.homMk_ne_neg_homMk_ofIso _ (Smoothing.Iso.refl _) (h1.trans ?_)
    rw [Cobordism.ofIso, Cobordism.transport_refl, Cob3l.homMk_id]

/-! ### Crossings -/

/-- **A homotopy equivalence of degree `0` acts by a chain map that is never a default value**:
on every diagram, with crossings or without, the class of `bracketHom` with its entries is an
isomorphism. -/
theorem isIso_map_bracketHom {s : List Bool} {T : OrientedTangleDiagram s} (φ : LocalEquiv T T)
    (so : LinearOrder T.State) :
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom T T so so φ.entry)) :=
  φ.isIso_bracketHom so so

/-- A diagram is Kh-simple when the chain maps of degree `0` that are homotopy equivalences onto
another diagram are unique up to sign and up to homotopy and one exists. -/
theorem isKhSimple_of_unique {s : List Bool} {T T' : OrientedTangleDiagram s}
    (E : LocalEquiv T T')
    (h : ∀ (ψ : LocalEquiv T T') (so : LinearOrder T.State) (so' : LinearOrder T'.State),
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom T T' so so' ψ.entry) =
          (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom T T' so so' E.entry) ∨
        (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom T T' so so' ψ.entry) =
          -(KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom T T' so so' E.entry)) :
    T.IsKhSimple := by
  intro φ so
  let so' : LinearOrder T'.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have := E.isIso_bracketHom so so'
  have e := congrArg (KomH.quotient (Mat_ (Cob3l s.length))).map
    (φ.bracketHom_comp_entry E so so so')
  rw [Functor.map_comp] at e
  rcases h (φ.comp E) so so' with h1 | h1
  · refine Or.inl ((cancel_mono ((KomH.quotient (Mat_ (Cob3l s.length))).map
      (bracketHom T T' so so' E.entry))).1 ?_)
    exact (e.trans h1).trans (Category.id_comp _).symm
  · refine Or.inr ((cancel_mono ((KomH.quotient (Mat_ (Cob3l s.length))).map
      (bracketHom T T' so so' E.entry))).1 ?_)
    exact (e.trans h1).trans ((Preadditive.neg_comp _ _).trans
      (congrArg (fun f => -f) (Category.id_comp _))).symm

/-- **A strand with a curl is Kh-simple**: its bracket is homotopy equivalent to the bracket of
the strand, by a chain map that is unique up to sign. -/
theorem isKhSimple_kink (b a : Bool) : (OrientedTangleDiagram.kink b a).IsKhSimple := by
  obtain ⟨E, -⟩ := LocalStep.exists_localEquiv_r1 b a
  exact isKhSimple_of_unique E fun ψ so so' => map_bracketHom_eq_or_eq_neg_of_kink b rfl rfl so so'
    ψ.comm ψ.degree (ψ.isIso_bracketHom so so') E.comm E.degree (E.isIso_bracketHom so so')

/-- **Two strands of which one passes over the other and back are Kh-simple**, in all
directions. -/
theorem isKhSimple_bigon (a c : Bool) : (OrientedTangleDiagram.bigon a c).IsKhSimple := by
  obtain ⟨E, -⟩ := LocalStep.exists_localEquiv_r2 a c
  exact isKhSimple_of_unique E fun ψ so so' => map_bracketHom_eq_or_eq_neg_of_bigon rfl rfl so so'
    ψ.comm ψ.degree (ψ.isIso_bracketHom so so') E.comm E.degree (E.isIso_bracketHom so so')

/-- **The three strands that cross around a triangle are Kh-simple**, at all heights and for all
directions of the strands: the tangle of the third Reidemeister move (Lemma 8.9 of the source).
Its bracket is a complex of eight smoothings in four degrees; every chain endomorphism of
degree `0` is homotopic to an integer multiple of the identity, and the multiple is invertible
up to homotopy only if the integer is `1` or `-1`. -/
theorem isKhSimple_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (OrientedTangleDiagram.triangle h a b c).IsKhSimple := by
  intro φ so
  have hK := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (OrientedTangleDiagram.triangle h a b c).toTangleDiagram
  obtain ⟨hrig, hunit⟩ := exists_homotopy_zsmul_id_triangle h
    (OrientedTangleDiagram.triangle h a b c) rfl (hK.map_functor (Cob3l.quotient _)) so
    (OrientedTangleDiagram.triangle h a b c).numNegative
  exact φ.map_bracketHom_eq_id_or_eq_neg_id_of_rigid hK so hrig hunit

/-! ### The order of the states -/

/-- **Being Kh-simple does not depend on the order in which the states are listed**: a diagram
is Kh-simple as soon as every automorphism of degree `0` of its bracket is the identity or
minus the identity, up to homotopy, for some order of the states.  The brackets for two orders
are isomorphic by the chain map with the entries of the identity matrix, and the chain maps
with the same entries correspond. -/
theorem isKhSimple_iff_exists_order {s : List Bool} (T : OrientedTangleDiagram s) :
    T.IsKhSimple ↔ ∀ φ : LocalEquiv T T, ∃ so : LinearOrder T.State,
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom T T so so φ.entry) = 𝟙 _ ∨
        (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom T T so so φ.entry) = -𝟙 _ := by
  have hK := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable T.toTangleDiagram
  constructor
  · intro h φ
    exact ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective, h φ _⟩
  · intro h φ so'
    obtain ⟨so, h1 | h1⟩ := h φ
    · exact Or.inl ((map_bracketHom_eq_zsmul_id_of_order hK so so' φ.entry φ.comm 1
        (h1.trans (one_smul ℤ _).symm)).trans (one_smul ℤ _))
    · exact Or.inr ((map_bracketHom_eq_zsmul_id_of_order hK so so' φ.entry φ.comm (-1)
        (h1.trans (neg_one_zsmul _).symm)).trans (neg_one_zsmul _))

end BarNatan.KhSimpleSanity
