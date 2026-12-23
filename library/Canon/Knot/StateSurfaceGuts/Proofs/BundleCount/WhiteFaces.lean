/-
The bundle part of the characteristic submanifold, by the white faces of a code.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.CutExterior
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.Characteristic
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.KeptSlots
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Induction
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Bumps

/-!
# The characteristic submanifold of a system of white faces

The disc system of the white faces of a code is compressed as far as possible and loses its bumps.
The prime system that is left gives the characteristic submanifold, and counts its bundle part.

Route: Futer–Kalfagianni–Purcell, Theorem 5.14.  Departure: the complex discs are not drawn, but
counted by the gaps of the discs and the pairs of faces along the strips.

## Main definitions

* `FurtherTheory.WhiteSystem P o A`: the prime systems that are left.

## Main results

* `FurtherTheory.exists_whiteSystem`
* `FurtherTheory.WhiteSystem.exists_isCharacteristicSubmanifold`
* `FurtherTheory.WhiteSystem.neg_eulerCharacteristic_intervalBundlePart`
-/

open Set Equiv Equiv.Perm Relation Diagram AlgebraicTopology Manifold3
open SkeinStructure.Guts SkeinStructure.Guts.StateMap

noncomputable section

namespace FurtherTheory

/-- A **white system** of a code in a pair `(X, A)`: a prime disc system with two sides in every
ball, labelled by slots.  The white faces of the code are cut into its discs and bigons with the
other slots, each of them alone in its lower ball. -/
structure WhiteSystem (P : PD) (o : P.Orientation) {X : Type} [TopologicalSpace X] (A : Set X) where
  /-- The number of discs. -/
  numDiscs : ℕ
  /-- The discs. -/
  discs : DiscSystem A numDiscs
  /-- The walk round the white faces after the cuts. -/
  walk : Perm (Slot (slotCode P o))
  /-- The slots of the discs. -/
  keep : Slot (slotCode P o) → Prop
  /-- The slot of an edge. -/
  slot : (Σ i, Fin (discs.sides i)) ≃ {x // keep x}
  /-- The lower sides. -/
  down : Fin numDiscs → Bool
  numDiscs_pos : 0 < numDiscs
  isPrime : discs.IsPrime
  hasTwoSides : discs.HasTwoSides
  cuts : ReflTransGen (IsWalkCut (lo (slotCode P o))) (faceWalk _) walk
  eq_of_lo_eq : ∀ a b, walk.SameCycle a b → lo _ a = lo _ b → a = b
  ker_upperFace : Setoid.ker (upperFace (slotCode P o)) = SameCycle.setoid (walk * upperPartner _)
  sup_eq_top : SameCycle.setoid walk ⊔ SameCycle.setoid (upperPartner (slotCode P o)) = ⊤
  keep_walk : ∀ x, keep (walk x) ↔ keep x
  keep_across : ∀ x, keep x → keep (across _ x)
  isLabelled : DiscSystem.IsLabelled discs slot down (fun x => lo _ x.1) (walk.subtypePerm keep_walk)
    (fun x => ⟨across _ x.1, keep_across x x.2⟩) fun x y => upperFace _ x.1 = upperFace _ y.1
  slotFace_eq : ∀ x y : {x // keep x}, upperFace _ x.1 = upperFace _ y.1 →
    discs.slotFace slot (fun i => !down i) x = discs.slotFace slot (fun i => !down i) y
  of_not_keep : ∀ x, ¬keep x → across _ x = walk x ∧ walk (walk x) = x

variable {P : PD} {o : P.Orientation} {X : Type} [TopologicalSpace X] {A : Set X}

/-- **The white system of a labelled system.**  A system labelled by the slots of a connected
adequate code, in a pared incompressible pair, is compressed to a white system.  The lower balls
only shrink. -/
theorem exists_whiteSystem [T2Space X] {m : ℕ} {D : DiscSystem A m}
    {slot : (Σ i, Fin (D.sides i)) ≃ Slot (slotCode P o)} {down : Fin m → Bool}
    {up : Slot (slotCode P o) → Slot (slotCode P o) → Prop} (hX : IsPared A)
    (hP : IsIncompressiblePair A) (hc : P.IsConnected) (hn : P.numCrossings ≠ 0)
    (hU : (slotCode P o).IsPlanar) (hA : P.IsAAdequate)
    (hvc : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings)
    (hχ : eulerCharacteristic X =
      (Nat.card (P.Circle fun _ : Fin P.numCrossings => false) : ℤ) - P.numCrossings)
    (hχ' : eulerCharacteristic ↥A =
      2 * ((Nat.card (P.Circle fun _ : Fin P.numCrossings => false) : ℤ) - P.numCrossings))
    (hN : D.HasNoMonogon)
    (hL : DiscSystem.IsLabelled D slot down (lo _) (faceWalk _) (across _) up)
    (hup : ∀ x y, up x y → upperFace _ x = upperFace _ y)
    (hsep : ∀ i i', D.sideBall i (down i) ≠ D.sideBall i' (!down i'))
    (hone : ∀ i i', D.sideBall i (!down i) = D.sideBall i' (!down i')) :
    ∃ W : WhiteSystem P o A,
      ∀ i, ∃ l, W.discs.sideBall i (W.down i) ⊆ D.sideBall l (down l) := by
  classical
  have := hX.connectedSpace
  have hA' : (slotCode P o).IsAAdequate := (P.isAAdequate_toLinkDiagram_iff o).2 hA
  have hN' := isUpperNodes hU hA'
  -- the fully compressed system
  obtain ⟨m₁, D₁, slot₁, down₁, σ, up₁, hN₁, hL₁, ⟨hcut, hup₁⟩, hsep₁, hlow₁, hsub, hone₁, -⟩ :=
    DiscSystem.exists_isLabelled_injective hX D hN hL hsep
      (fun σ up => ReflTransGen (IsWalkCut (lo _)) (faceWalk _) σ ∧
        ∀ x y, up x y → upperFace _ x = upperFace _ y)
      ⟨.refl, hup⟩ fun σ up p q ⟨hcut, hr⟩ hne hpq hlo =>
        ⟨hcut.tail ⟨p, q, hne, hpq, hlo, rfl⟩, by
          rintro x y (h | ⟨rfl, rfl⟩)
          · exact hr x y h
          · exact congrArg (upperGraph _).connectedComponentMk ((hN'.node_eq_iff _ _).2
              ⟨((isPrimed_of_cuts (isPrimed hU) hcut).faces.le hpq).1, hlo⟩)⟩
  have hS := isPrimed_of_cuts (isPrimed hU) hcut
  have hinj : ∀ a b, σ.SameCycle a b → lo _ a = lo _ b → a = b := fun a b =>
    hL₁.eq_of_sameCycle hlow₁
  have hblock : ∀ x y, DiscSystem.SameBlock σ (across (slotCode P o)) x y ↔
      pieces σ (across _) x y := sameBlock_iff_of_injective (e := id) Function.injective_id
    (fun _ => rfl) (fun _ => rfl) across_across
  -- its upper faces are those of the code
  have hm₁ : 0 < m₁ := D₁.zero_lt_of_eulerCharacteristic_nonpos (by omega)
  have hcard := ncard_range_slotFace_add_le hX hP hm₁
    (fun i => (two_pos.trans_le (hN₁.two_le_sides i)).ne') hL₁
  have hW : (range (D₁.slotFace slot₁ down₁)).ncard =
      Nat.card (Quotient (SameCycle.setoid (σ * across (slotCode P o)))) := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr ((Setoid.quotientKerEquivRange _).symm.trans
      (Quotient.congrRight fun x y => (hL₁.lowerFace_eq_iff x y).trans ?_))
    rw [hblock]
    exact (Setoid.ext_iff.1 hS.vertices x y).symm
  obtain ⟨hr, hker, htop⟩ := upperFace_of_card_le hc hn hU hA' hcut hinj
    (r := Setoid.ker (D₁.slotFace slot₁ fun i => !down₁ i)) (fun x y h =>
      Setoid.eqvGen_le (s := Setoid.ker (upperFace _)) hup₁ (hL₁.upperFace_eq x y h)) (by
      have hS' : Nat.card (Slot (slotCode P o)) = 2 * P.numCrossings := card_slot
      rw [Nat.card_congr (Setoid.quotientKerEquivRange _), Nat.card_coe_set_eq, ← hW]
      omega)
  -- without the bumps every ball has two sides
  have hD₁ := hL₁.isPrime hN₁ hlow₁ hS hN' fun x y h =>
    SimpleGraph.ConnectedComponent.eq.1 (hup₁ x y h)
  have h₁ : DiscSystem.IsLabelled D₁ (slot₁.trans (Equiv.subtypeUnivEquiv fun _ => trivial).symm)
      down₁ (fun x : {x : Slot (slotCode P o) // True} => lo _ x.1) (σ.subtypePerm fun _ => Iff.rfl)
      (fun x => ⟨across _ x.1, trivial⟩) fun x y => upperFace _ x.1 = upperFace _ y.1 := by
    refine ⟨fun i => (hL₁.next_slot i).imp (fun q j => Subtype.ext (q j))
      fun q j => Subtype.ext (q j), fun x => hL₁.lo_next_ne x.1, fun x => hL₁.lo_across x.1,
      fun x => hL₁.lo_next_across x.1, fun x y => ?_, fun x y q => .rel _ _ (hr.le q),
      fun x y => hL₁.slotFace_ne x.1 y.1⟩
    rw [sameBlock_iff_of_injective Subtype.val_injective (fun _ => rfl) (fun _ => rfl)
      across_across x y, ← hblock]
    exact hL₁.lowerFace_eq_iff x.1 y.1
  obtain ⟨m', D', keep, slot', down', hσ, hτ, hL', hface, hD', h2, hdrop, hballs⟩ :=
    exists_hasTwoSides_of_injective hX.isManifold hinj
      (r := fun x y => upperFace _ x = upperFace _ y) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ m₁ D₁
      (fun _ => True) _ down₁ (fun _ => Iff.rfl) (fun _ _ => trivial) h₁ (fun x y h => hr.ge h)
      hD₁ hsep₁ (hone₁ hone) fun x h => absurd trivial h
  exact ⟨⟨m', D', σ, keep, slot', down', D'.zero_lt_of_eulerCharacteristic_nonpos (by omega), hD',
    h2, hcut, hinj, hker, htop, hσ, hτ, hL', hface, hdrop⟩, fun i =>
      let ⟨l, hl⟩ := hballs i; (hsub l).imp fun _ h => hl.subset.trans h⟩

namespace WhiteSystem

variable (W : WhiteSystem P o A)

/-- The discs, the lower balls and the upper faces in the clusters of the code. -/
theorem clusters_spec (hU : (slotCode P o).IsPlanar) (hA : (slotCode P o).IsAAdequate) :
    let K := (isPrimed_of_cuts (isPrimed hU) W.cuts).clusters (isUpperNodes hU hA) W.eq_of_lo_eq
    K.IsBanded (across _) ∧
      (∀ x y : {x // W.keep x}, K.disc x = K.disc y ↔ (W.slot.symm x).1 = (W.slot.symm y).1) ∧
      (∀ x y : {x // W.keep x}, DiscSystem.SameBlock (W.walk.subtypePerm W.keep_walk)
        (fun x => ⟨across _ x.1, W.keep_across x x.2⟩) x y → K.block x = K.block y) ∧
      ∀ x y : {x // W.keep x}, EqvGen (fun x y => upperFace _ x.1 = upperFace _ y.1) x y →
        K.UpRel x y := by
  have hS := isPrimed_of_cuts (isPrimed hU) W.cuts
  refine ⟨hS.isBanded _ W.eq_of_lo_eq across_across, fun x y => ?_, fun x y h => Quotient.sound
    ((sameBlock_iff_of_injective Subtype.val_injective (fun _ => rfl) (fun _ => rfl) across_across
      x y).1 h), fun x y h => ?_⟩
  · rw [← W.isLabelled.sameCycle_iff, sameCycle_subtypePerm]
    exact Quotient.eq
  · have hr := SimpleGraph.ConnectedComponent.eq.1 (Setoid.eqvGen_le
      (s := Setoid.ker fun x : {x // W.keep x} => upperFace _ x.1) (fun _ _ q => q) h)
    simpa [Clusters.UpRel, Clusters.upper, IsPrimed.clusters, upperGraph] using hr

/-- A chord of the greatest set with two partners on one side is facial. -/
theorem isFacial_of_not_subsingleton (hU : (slotCode P o).IsPlanar)
    (hA : (slotCode P o).IsAAdequate) {c : W.discs.Chord} (hc : c ∈ W.discs.chords) {b : Bool}
    (h : ¬(DiscSystem.partners c b).Subsingleton) : DiscSystem.IsFacial c :=
  let ⟨hK, hdisc, hblock, hup⟩ := W.clusters_spec hU hA
  W.isLabelled.isFacial_of_two_le_ncard_partners hK Subtype.val_injective (fun _ => rfl) hdisc
    hblock hup hc (one_lt_ncard_iff_nontrivial.2 (not_subsingleton_iff.1 h))

variable [T2Space X]

include W

/-- **A characteristic submanifold exists** when there is a white system. -/
theorem exists_isCharacteristicSubmanifold (hX : IsPared A) (hP : IsIncompressiblePair A) :
    ∃ C, IsCharacteristicSubmanifold A C := by
  obtain ⟨C₀, h₀, hC₀, -⟩ :=
    DiscSystem.exists_isNormalFibred_realises hX hP W.isPrime W.hasTwoSides
  refine DiscSystem.exists_isCharacteristicSubmanifold_of_engulfing hX hP h₀ (fun C' hC' => ?_)
    fun C' hC' => exists_keepsSet_subset_of_realises hX hP W.numDiscs_pos W.discs W.isPrime
      W.hasTwoSides h₀ hC₀ hC'
  obtain ⟨h, -, hh, -, hn, -⟩ := exists_keepsSet_isNormalFibred_of_normalisation hX W.discs
    (fun H hqA => exists_keepsSet_isNormal hX hP W.discs W.isPrime H hqA) hC'
    (fun j : Fin 0 => j.elim0) ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
      fun i => i.elim Fin.elim0 Fin.elim0⟩ (fun j => j.elim0) fun j => j.elim0
  exact ⟨h, hh, hn⟩

/-- **The bundle part** of a characteristic submanifold counts the crossings, the edges of the
reduced state graph and the complex discs. -/
theorem neg_eulerCharacteristic_intervalBundlePart (hX : IsPared A) (hP : IsIncompressiblePair A)
    (hc : P.IsConnected) (hn : P.numCrossings ≠ 0) (hU : (slotCode P o).IsPlanar)
    (hA : P.IsAAdequate) (hle : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤
      (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard)
    {C : Set X} (hC : IsCharacteristicSubmanifold A C) :
    -eulerCharacteristic ↥(intervalBundlePart A C) =
      (P.numCrossings : ℤ) -
          (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard +
        complexDiscNumber P := by
  obtain ⟨hK, hdisc, hblock, hup⟩ :=
    W.clusters_spec hU ((P.isAAdequate_toLinkDiagram_iff o).2 hA)
  rw [neg_eulerCharacteristic_intervalBundlePart_eq_of_isLabelled hX hP W.numDiscs_pos W.isPrime
    W.hasTwoSides Subtype.val_injective (fun _ => rfl) W.isLabelled hK hdisc hblock hup hC]
  exact ncard_gapEdges_sub hU hA W.cuts W.eq_of_lo_eq W.ker_upperFace W.sup_eq_top
    (exists_apply_apply_ne hn hc hA (isPrimed_of_cuts (isPrimed hU) W.cuts) hle) hX W.isPrime
    W.numDiscs_pos W.keep_walk W.keep_across W.isLabelled W.slotFace_eq W.of_not_keep

end WhiteSystem

end FurtherTheory

end
