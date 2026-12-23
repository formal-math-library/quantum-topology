import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.OpenPoints
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FibreProductCover
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineOpens

/-!
# Initial dg points of opens are charts

A dg point that is initial among those over a Zariski open of a prestack lies over an affine open
point.  The sets of a family of opens over the preimage of an open of the target are such sets.

## Main results

* `DerivedGeometry.Prestack.isAffineOpenPoint_of_isStronglyInitial_dgPoint`: initial dg points;
* `DerivedGeometry.Prestack.isZariskiOpen_coverOpen`: the intersections are open.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  {X : Prestack k} {O : Set (X.points _⦋0⦌)}
  (hO : IsZariskiOpen (animatedAlgebras.piZero k) X.proj O)

omit [CharZero k] in
include hT hO in
/-- An initial dg point of an open lies over an initial point of the open. -/
theorem exists_isStronglyInitial_of_dgPoint
    {d : (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) {v | v.1.1 ∈ O} :
      SSet.{u + 1}) _⦋0⦌}
    (hd : IsStronglyInitial d) :
    ∃ h : d.1.1.1 ∈ (InfinityCat.fullSubcomplex X.points O).obj (op ⦋0⦌),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex X.points O : SSet.{u + 1}))
        ⟨d.1.1.1, h⟩ := by
  obtain ⟨v, hv⟩ := d
  have hP : ∀ a b, Edge a b → a ∈ O → b ∈ O := fun _ _ e h => hO.mem_of_edge e h
  have hvO : v.1.1 ∈ O := (vertex_mem_fullSubcomplex_iff
    (P := {v : (dgPoints X : SSet.{u + 1}) _⦋0⦌ | v.1.1 ∈ O}) _).1 hv
  let x : (dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(⟨v.1.1, (vertex_mem_fullSubcomplex_iff _).2 hvO⟩, v.1.2), v.2⟩
  have hS : ∀ a, (dgPointsMap (subprestackMap X hP)).app _ a ∈
      {v : (dgPoints X : SSet.{u + 1}) _⦋0⦌ | v.1.1 ∈ O} := dgPointsMap_subprestackMap_mem hP
  let A : SSet.{u + 1} := dgPoints (subprestack X hP)
  have hi := (isStronglyInitial_subprestack_iff hP subset_rfl (x := x)
    (h := (vertex_mem_fullSubcomplex_iff _).2 (hS x)) (h' := hv)).1 hd
  let ι := (InfinityCat.fullSubcomplex A {v | (dgPointsMap (subprestackMap X hP)).app _ v ∈
      {v : (dgPoints X : SSet.{u + 1}) _⦋0⦌ | v.1.1 ∈ O}}).ι
  have : ∀ n, IsIso (ι.app n) := fun n => (isIso_iff_bijective (ι.app n)).2
    ⟨fun _ _ h => Subtype.ext h, fun a => ⟨⟨a, fun w => hS _⟩, rfl⟩⟩
  have : IsIso ι := NatIso.isIso_of_isIso_app ι
  have hx : IsStronglyInitial x := (isStronglyInitial_app_iff_of_isIso ι _).2 hi
  exact ⟨(vertex_mem_fullSubcomplex_iff _).2 hvO,
    (isEquivalence_dgPoints_fst hT (subprestack X hP)).isStronglyInitial_app hx⟩

omit [CharZero k] in
include hT hO in
/-- **An initial dg point of an open lies over an affine open point.** -/
theorem isAffineOpenPoint_of_isStronglyInitial_dgPoint
    {d : (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) {v | v.1.1 ∈ O} :
      SSet.{u + 1}) _⦋0⦌}
    (hd : IsStronglyInitial d) : IsAffineOpenPoint X d.1.1.1 :=
  ⟨O, hO, exists_isStronglyInitial_of_dgPoint hT hO hd⟩

section CoverSet

variable {Y : Prestack k} (f : X ⟶ Y) {κ : Type*} (P : κ → Set (X.points _⦋0⦌))
  (Q : Set (Y.points _⦋0⦌))

/-- The points of `X` in the members of `s` over `Q`. -/
def coverOpen (s : Finset κ) : Set (X.points _⦋0⦌) :=
  {x | (∀ i ∈ s, x ∈ P i) ∧ f.hom.left.app _ x ∈ Q}

variable {P Q} (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i))
  (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q)

omit [CharZero k] in
include hP hQ in
/-- **Intersections of opens with the preimage of an open are open.** -/
theorem isZariskiOpen_coverOpen (s : Finset κ) :
    IsZariskiOpen (animatedAlgebras.piZero k) X.proj (coverOpen f P Q s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : coverOpen f P Q ∅ = f.hom.left.app _ ⁻¹' Q :=
      Set.ext fun x => ⟨fun h => h.2, fun h => ⟨fun i hi => absurd hi (Finset.notMem_empty i), h⟩⟩
    exact e ▸ isZariskiOpen_preimage_map f hQ
  | insert i s _ ih =>
    have e : coverOpen f P Q (insert i s) = P i ∩ coverOpen f P Q s :=
      Set.ext fun x => ⟨fun h => ⟨h.1 i (Finset.mem_insert_self i s),
          fun l hl => h.1 l (Finset.mem_insert_of_mem hl), h.2⟩,
        fun h => ⟨fun l hl => (Finset.mem_insert.1 hl).elim (fun h' => h' ▸ h.1) (h.2.1 l), h.2.2⟩⟩
    exact e ▸ (hP i).inter ih

omit [CharZero k] in
include hT hP hQ in
/-- The dg points initial in the sets of such a cover lie over affine opens. -/
theorem isAffineOpenPoint_of_isStronglyInitial_coverSet {s : Finset κ}
    {d : (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
      (coverSet f P {v | v.1.1 ∈ Q} s) : SSet.{u + 1}) _⦋0⦌}
    (hd : IsStronglyInitial d) : IsAffineOpenPoint X d.1.1.1 :=
  isAffineOpenPoint_of_isStronglyInitial_dgPoint hT (O := coverOpen f P Q s)
    (isZariskiOpen_coverOpen f hP hQ s) hd

end CoverSet

end DerivedGeometry.Prestack

end
