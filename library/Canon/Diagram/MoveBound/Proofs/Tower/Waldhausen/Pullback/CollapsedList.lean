/-
The list of a cut complex read in two namings of the corners, and its twins.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.MirrorFaces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.RelabelledFaces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PulledCut
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.RelabelledNumbers
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SubdivisionWalks
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Lemmas.LowDimensionalTopology.Tower.CutRetriangulate

/-!
# The list of a collapsed cut

The list of chains of faces of a cut complex is made in the sorted names of the corners, the
collapse is read in a coherent naming with the same bands.  The members of the list are the
nested faces of one cell in either naming.  Two labels are twins when the collapse takes them to
one point, and with twins identified the list subdivides the old one.

## Main definitions

* `LowDimensionalTopology.Tower.IsRenamed`: the two namings.
* `LowDimensionalTopology.Tower.IsRenamed.collapse`: the collapse on the list.
* `LowDimensionalTopology.Tower.IsRenamed.rep`: one label of every class of twins.

## Main results

* `LowDimensionalTopology.Tower.IsRenamed.exists_cell_of_listFace`: members are nested faces of a cell.
* `LowDimensionalTopology.Tower.IsRenamed.exists_twin_member`: the member over the twins of a member.
* `LowDimensionalTopology.Tower.IsRenamed.isSubdividedTarget`: the identified list.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open LowDimensionalTopology.Tower.Bundle (pushWeights pushWeights_apply)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {Vd v : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x₀ x : Fin (tetraList d).length × Fin 10 → ℕ}

/-- The faces named by the labels of the list of chains. -/
abbrev chainFace (d : ℕ × List (List ℕ)) (x₀ : Fin (tetraList d).length × Fin 10 → ℕ) :
    Fin ((cutChains d x₀).1 + 1) → Finset (Fin (d.1 + 1) → ℝ) :=
  IsCellListing.labelFace (cutCells d (coordinateList x₀)) (keyPoint (d.1 + 1))

/-- Numbers in the sorted names and numbers in other names with the same bands. -/
structure IsRenamed (d : ℕ × List (List ℕ))
    (Vd v : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
    (x₀ x : Fin (tetraList d).length × Fin 10 → ℕ) : Prop where
  isList : IsTetrahedronList d
  label : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = Vd t b
  sorted : IsLabelledNumbers Vd x₀
  numbers : IsLabelledNumbers v x
  range_eq : ∀ t, range (Vd t) = range (v t)
  band_eq : ∀ R : Set ℝ, (∀ r ∈ R, -r ∈ R) → placedBand Vd x₀ R = placedBand v x R
  complement_eq : cutComplement Vd x₀ = cutComplement v x

namespace IsRenamed

variable (H : IsRenamed d Vd v x₀ x)
include H

/-- The list is that of the weights on nested faces of the renamed cells. -/
theorem space_eq :
    tetrahedraSpace (cutChains d x₀) = cutWeights v x (chainFace d x₀) :=
  ((IsLabelledNumbers.isCellListing (x := x₀) H.label).tetrahedraSpace_chainList
    H.sorted.isCellFamily).trans (cutWeights_eq_of_bands H.numbers H.sorted H.range_eq
      H.complement_eq (H.band_eq _ fun r hr => by simpa using hr) _)

/-- Different labels name different faces. -/
theorem injective_face : Injective (chainFace d x₀) :=
  (IsLabelledNumbers.isCellListing (x := x₀) H.label).labelFace_spec.1

/-- Every face of a cell has a label. -/
theorem exists_face (c : Σ t, Position x t) (C : Finset (Fin (d.1 + 1) → ℝ))
    (hC : IsFaceOf positionSides positionPoint (fun p => placeMap v p.1) c C) :
    ∃ a, chainFace d x₀ a = C := by
  obtain ⟨q, hq⟩ := (exists_isFaceOf_iff H.numbers H.sorted H.range_eq H.complement_eq
    (H.band_eq _ fun r hr => by simpa using hr) C).2 ⟨c, hC⟩
  exact exists_labelFace_eq H.label q C hq

/-- The weight of a label in a member is a point of the list. -/
theorem single_mem {a : Fin ((cutChains d x₀).1 + 1)}
    (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten) :
    Pi.single a 1 ∈ cutWeights v x (chainFace d x₀) := by
  obtain ⟨m, hm, ham⟩ := List.mem_flatten.1 ha
  rw [← H.space_eq]
  exact Conjugacy.mem_tetrahedraSpace.2 ⟨m, hm, single_mem_stdSimplex ℝ a,
    fun u hu => Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : u = a => hu (e ▸ ham)) _⟩

/-- A label in a member names a face of a cell. -/
theorem exists_isFaceOf {a : Fin ((cutChains d x₀).1 + 1)}
    (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten) :
    ∃ c : Σ t, Position x t,
      IsFaceOf positionSides positionPoint (fun p => placeMap v p.1) c (chainFace d x₀ a) :=
  (H.single_mem ha).2.1 a (by simp)

/-- Every label but zero is in a member. -/
theorem mem_flatten {a : Fin ((cutChains d x₀).1 + 1)} (ha : (a : ℕ) ≠ 0) :
    (a : ℕ) ∈ (cutChains d x₀).2.flatten := by
  classical
  have hl := IsLabelledNumbers.isCellListing (x := x₀) H.label
  obtain ⟨l, hl', hal⟩ := hl.exists_member H.sorted.isCellFamily (s := {a})
    (Finset.singleton_nonempty a) ⟨fun b hb => by
      rw [Finset.mem_singleton] at hb
      exact hb ▸ hl.labelFace_spec.2 a ha, by simp⟩
  exact List.mem_flatten.2 ⟨l, hl', hal a (Finset.mem_singleton_self a)⟩

/-- A point of the list has its labels in one member. -/
theorem exists_member {y : Fin ((cutChains d x₀).1 + 1) → ℝ}
    (hy : y ∈ cutWeights v x (chainFace d x₀)) :
    ∃ m ∈ (cutChains d x₀).2, ∀ a : Fin ((cutChains d x₀).1 + 1), y a ≠ 0 → (a : ℕ) ∈ m := by
  rw [← H.space_eq] at hy
  obtain ⟨m, hm, -, hm0⟩ := Conjugacy.mem_tetrahedraSpace.1 hy
  exact ⟨m, hm, fun a ha => by_contra fun h => ha (hm0 a h)⟩

/-- The weight spread evenly over labels of a member. -/
theorem exists_weights {m : List ℕ} (hm : m ∈ (cutChains d x₀).2)
    {s : Finset (Fin ((cutChains d x₀).1 + 1))} (hs : s.Nonempty)
    (hsm : ∀ a ∈ s, (a : ℕ) ∈ m) :
    ∃ y ∈ cutWeights v x (chainFace d x₀), ∀ a, y a ≠ 0 ↔ a ∈ s := by
  classical
  have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hs)
  refine ⟨fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0, ?_, fun a => by
    by_cases h : a ∈ s <;> simp [h, hc.ne']⟩
  rw [← H.space_eq]
  refine Conjugacy.mem_tetrahedraSpace.2 ⟨m, hm, ⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
  · dsimp only
    split_ifs <;> positivity
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hc.ne']
  · exact if_neg fun h => ha (hsm a h)

/-- **Members are nested faces of one cell.** -/
theorem exists_cell_of_listFace {a b e : Fin ((cutChains d x₀).1 + 1)}
    (h : listFace (cutChains d x₀) a b e) :
    ∃ c : Σ t, Position x t, (∀ u ∈ [a, b, e], IsFaceOf positionSides positionPoint
        (fun p => placeMap v p.1) c (chainFace d x₀ u)) ∧
      (chainFace d x₀ a ⊆ chainFace d x₀ b ∨ chainFace d x₀ b ⊆ chainFace d x₀ a) := by
  classical
  obtain ⟨m, hm, ha, hb, he⟩ := h
  obtain ⟨y, hy, hys⟩ := H.exists_weights hm (s := {a, b, e}) (by simp) (by simp [ha, hb, he])
  obtain ⟨c, hc⟩ := H.numbers.isCellFamily.exists_cell_of_mem_chainSpace hy
  refine ⟨c, fun u hu => hc u ((hys u).2 (by simpa [or_assoc] using hu)),
    hy.2.2 a b ((hys a).2 (by simp)) ((hys b).2 (by simp))⟩

omit H in
/-- The collapse of the list onto the old space. -/
def collapse (H : IsRenamed d Vd v x₀ x) :
    (Fin ((cutChains d x₀).1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ :=
  collapseMap H.numbers (chainFace d x₀)

/-- The collapse of a label is the centre of its moved corners. -/
theorem collapse_single (a : Fin ((cutChains d x₀).1 + 1)) :
    H.collapse (Pi.single a 1) =
      centreOf ((chainFace d x₀ a).image (collapseMark H.numbers)) := by
  classical
  exact collapseMap_single H.numbers a

/-- The collapse of a point of the list is a point of the old space. -/
theorem collapse_mem {y : Fin ((cutChains d x₀).1 + 1) → ℝ}
    (hy : y ∈ cutWeights v x (chainFace d x₀)) : H.collapse y ∈ tetrahedraSpace d := by
  rw [← iUnion_placeMap_eq_space H.isList H.label]
  obtain ⟨t, w, hw, e⟩ := mem_iUnion.1 (collapseMap_mem H.numbers hy)
  obtain ⟨hw0, hw1⟩ := placeMap_mem_stdSimplex (v := v) t hw
  obtain ⟨w', hw', e'⟩ := mem_placeMap_image_of_zero H.sorted.label_injective t hw0 hw1
    fun i hi => placeMap_apply_of_notMem _ _ fun b hb => by
      obtain ⟨b', hb'⟩ := (H.range_eq t).superset ⟨b, hb⟩
      exact hi b' hb'
  exact mem_iUnion.2 ⟨t, w', hw', e'.trans e⟩

/-- The collapse is onto. -/
theorem exists_collapse_eq {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ tetrahedraSpace d) :
    ∃ y ∈ cutWeights v x (chainFace d x₀), H.collapse y = z := by
  rw [← iUnion_placeMap_eq_space H.isList H.label] at hz
  obtain ⟨t, w, hw, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨hw0, hw1⟩ := placeMap_mem_stdSimplex (v := Vd) t hw
  obtain ⟨w', hw', e'⟩ := mem_placeMap_image_of_zero H.numbers.label_injective t hw0 hw1
    fun i hi => placeMap_apply_of_notMem _ _ fun b hb => by
      obtain ⟨b', hb'⟩ := (H.range_eq t).subset ⟨b, hb⟩
      exact hi b' hb'
  exact surjOn_collapseMap H.numbers H.injective_face H.exists_face
    (mem_iUnion.2 ⟨t, w', hw', e'⟩)

/-- The collapse of the weight of a label in a member has sum one. -/
theorem sum_collapse {a : Fin ((cutChains d x₀).1 + 1)}
    (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten) : ∑ i, H.collapse (Pi.single a 1) i = 1 := by
  obtain ⟨m, hm, h1, -⟩ := Conjugacy.mem_tetrahedraSpace.1 (H.collapse_mem (H.single_mem ha))
  exact h1.2

/-- A twin of a label in a member is in a member. -/
theorem mem_flatten_of_twin {a b : Fin ((cutChains d x₀).1 + 1)}
    (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten) (hab : IsTwin H.collapse a b) :
    (b : ℕ) ∈ (cutChains d x₀).2.flatten := by
  classical
  refine H.mem_flatten fun hb => ?_
  have h1 := H.sum_collapse ha
  rw [show H.collapse (Pi.single a 1) = _ from hab.trans (H.collapse_single b),
    show chainFace d x₀ b = ∅ from if_pos hb] at h1
  simp [centreOf] at h1

/-- Twins share no corner. -/
theorem disjoint_of_twin {a b : Fin ((cutChains d x₀).1 + 1)}
    (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten) (hab : IsTwin H.collapse a b) (hne : a ≠ b) :
    Disjoint (chainFace d x₀ a) (chainFace d x₀ b) := by
  classical
  exact disjoint_of_collapse_eq H.numbers H.injective_face H.exists_face (H.single_mem ha)
    (H.single_mem (H.mem_flatten_of_twin ha hab)) hab hne

/-- Twins are in no common member. -/
theorem eq_of_twin_member {a b : Fin ((cutChains d x₀).1 + 1)}
    (hab : IsTwin H.collapse a b) (h : listFace (cutChains d x₀) a a b) : a = b := by
  classical
  by_contra hne
  obtain ⟨m, hm, ha, -, hb⟩ := h
  have hm' : (a : ℕ) ∈ (cutChains d x₀).2.flatten := List.mem_flatten.2 ⟨m, hm, ha⟩
  obtain ⟨c, hc, hnest⟩ :=
    H.exists_cell_of_listFace (show listFace (cutChains d x₀) a b b from ⟨m, hm, ha, hb, hb⟩)
  have hd := H.disjoint_of_twin hm' hab hne
  obtain ⟨z, hz⟩ := IsFaceOf.nonempty (hc a (by simp))
  obtain ⟨z', hz'⟩ := IsFaceOf.nonempty (hc b (by simp))
  rcases hnest with e | e
  · exact Finset.disjoint_left.1 hd hz (e hz)
  · exact Finset.disjoint_left.1 hd (e hz') hz'

/-- **The twins of the band labels of a member are in one member.** -/
theorem exists_twin_member {m : List ℕ} (hm : m ∈ (cutChains d x₀).2) :
    ∃ m' ∈ (cutChains d x₀).2, ∀ b : Fin ((cutChains d x₀).1 + 1), (b : ℕ) ∈ m →
      H.collapse (Pi.single b 1) ∈ placedBand v x {0} →
        ∃ b' : Fin ((cutChains d x₀).1 + 1), (b' : ℕ) ∈ m' ∧ b' ≠ b ∧
          IsTwin H.collapse b b' := by
  classical
  set s : Finset (Fin ((cutChains d x₀).1 + 1)) := Finset.univ.filter fun b =>
    (b : ℕ) ∈ m ∧ H.collapse (Pi.single b 1) ∈ placedBand v x {0} with hsdef
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨m, hm, fun b hb hband =>
      absurd (show b ∈ s by simp [hsdef, hb, hband]) (by simp [hs])⟩
  obtain ⟨y, hy, hys⟩ := H.exists_weights hm hs fun a ha => (Finset.mem_filter.1 ha).2.1
  have hband : H.collapse y ∈ placedBand v x {0} :=
    (collapseMap_mem_disc_iff_forall H.numbers hy).2 fun a ha =>
      (Finset.mem_filter.1 ((hys a).1 ha)).2.2
  obtain ⟨y', hy', hne, e⟩ : ∃ y' ∈ cutWeights v x (chainFace d x₀), y' ≠ y ∧
      H.collapse y' = H.collapse y := by
    have h2 := ncard_collapseMap_preimage H.numbers H.injective_face H.exists_face hband
    obtain ⟨y₁, y₂, h12, heq⟩ := Set.ncard_eq_two.1 h2
    have h₁ := heq.superset (Set.mem_insert _ _)
    have h₂ := heq.superset (Set.mem_insert_of_mem y₁ (Set.mem_singleton y₂))
    by_cases e₁ : y₁ = y
    · exact ⟨y₂, h₂.1, fun e => h12 (e₁.trans e.symm), h₂.2⟩
    · exact ⟨y₁, h₁.1, e₁, h₁.2⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_pushWeights_eq H.numbers H.injective_face H.exists_face hy hy'
    e.symm hne.symm
  obtain ⟨m', hm', hm''⟩ := H.exists_member hy'
  refine ⟨m', hm', fun b hb hbb => ?_⟩
  have hb0 : y b ≠ 0 := (hys b).2 (by simp [hsdef, hb, hbb])
  have hnonneg : ∀ i : Fin ((cutChains d x₀).1 + 1),
      0 ≤ (Pi.single (σ i) (y i) : Fin ((cutChains d x₀).1 + 1) → ℝ) (σ b) := fun i => by
    rw [Pi.single_apply]
    split_ifs
    exacts [hy.1.1 i, le_rfl]
  have hle : y b ≤ y' (σ b) := by
    rw [← hσ, pushWeights_apply, Finset.sum_apply]
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun i =>
      (Pi.single (σ i) (y i) : Fin ((cutChains d x₀).1 + 1) → ℝ) (σ b))
      (fun i _ => hnonneg i) (Finset.mem_univ b)
    simp only [Pi.single_eq_same] at h
    exact h
  have h1 : ((σ b : Fin ((cutChains d x₀).1 + 1)) : ℕ) ∈ m' :=
    hm'' (σ b) (((hy.1.1 b).lt_of_ne' hb0).trans_le hle).ne'
  have h2 : H.collapse (Pi.single (σ b) 1) = H.collapse (Pi.single b 1) := by
    have h := (hσ' b hb0).2
    unfold collapse
    convert h using 3
  exact ⟨σ b, h1, (hσ' b hb0).1, h2.symm⟩

/-! ### Twins identified -/

omit H in
/-- One label of every class of twins. -/
def rep (H : IsRenamed d Vd v x₀ x) (a : Fin ((cutChains d x₀).1 + 1)) :
    Fin ((cutChains d x₀).1 + 1) :=
  have : Nonempty (Fin ((cutChains d x₀).1 + 1)) := ⟨0⟩
  Classical.epsilon fun b => H.collapse (Pi.single b 1) = H.collapse (Pi.single a 1)

/-- The chosen label is a twin. -/
theorem collapse_rep (a : Fin ((cutChains d x₀).1 + 1)) :
    H.collapse (Pi.single (H.rep a) 1) = H.collapse (Pi.single a 1) :=
  Classical.epsilon_spec (p := fun b => H.collapse (Pi.single b 1) = H.collapse (Pi.single a 1))
    ⟨a, rfl⟩

/-- Twins have one chosen label. -/
theorem rep_eq_iff (a b : Fin ((cutChains d x₀).1 + 1)) :
    H.rep a = H.rep b ↔ IsTwin H.collapse a b := by
  refine ⟨fun e => ((H.collapse_rep a).symm.trans (e ▸ H.collapse_rep b) :), fun e => ?_⟩
  simp only [rep, show H.collapse (Pi.single a 1) = H.collapse (Pi.single b 1) from e]

/-- Choosing twice is choosing once. -/
theorem rep_rep (a : Fin ((cutChains d x₀).1 + 1)) : H.rep (H.rep a) = H.rep a :=
  (H.rep_eq_iff _ _).2 (H.collapse_rep a)

omit H in
/-- The list with twins identified. -/
abbrev identifiedList (H : IsRenamed d Vd v x₀ x) : ℕ × List (List ℕ) :=
  ((cutChains d x₀).1, (cutChains d x₀).2.map fun m => m.map fun k =>
    if h : k < (cutChains d x₀).1 + 1 then (H.rep ⟨k, h⟩ : ℕ) else k)

/-- A member of the identified list holds the chosen labels of a member. -/
theorem mem_image_iff {m : List ℕ} (hm : m ∈ (cutChains d x₀).2)
    {b : Fin ((cutChains d x₀).1 + 1)} :
    (b : ℕ) ∈ (m.map fun k => if h : k < (cutChains d x₀).1 + 1 then (H.rep ⟨k, h⟩ : ℕ) else k) ↔
      ∃ a : Fin ((cutChains d x₀).1 + 1), (a : ℕ) ∈ m ∧ H.rep a = b := by
  have hlist := IsLabelledNumbers.isTetrahedronList_cutList (x := x₀) H.label H.sorted m hm
  rw [List.mem_map]
  refine ⟨fun ⟨k, hk, e⟩ => ?_, fun ⟨a, ha, e⟩ => ⟨a, ha, by
    rw [dif_pos a.isLt]; exact congrArg Fin.val e⟩⟩
  have hlt : k < (cutChains d x₀).1 + 1 := Nat.lt_succ_of_le (hlist.2.2 k hk).2
  rw [dif_pos hlt] at e
  exact ⟨⟨k, hlt⟩, hk, Fin.ext e⟩

/-- **With twins identified the faces are those of the identified list.** -/
theorem twinFace_iff (a b e : Fin ((cutChains d x₀).1 + 1)) :
    twinFace (cutChains d x₀) H.collapse a b e ↔
      listFace H.identifiedList (H.rep a) (H.rep b) (H.rep e) := by
  constructor
  · rintro ⟨a', b', e', ha, hb, he, m, hm, hma, hmb, hme⟩
    exact ⟨_, List.mem_map_of_mem hm,
      (H.mem_image_iff hm).2 ⟨a', hma, ((H.rep_eq_iff _ _).2 ha).symm⟩,
      (H.mem_image_iff hm).2 ⟨b', hmb, ((H.rep_eq_iff _ _).2 hb).symm⟩,
      (H.mem_image_iff hm).2 ⟨e', hme, ((H.rep_eq_iff _ _).2 he).symm⟩⟩
  · rintro ⟨l, hl, ha, hb, he⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (show l ∈ List.map _ _ from hl)
    obtain ⟨a', hma, ea⟩ := (H.mem_image_iff hm).1 ha
    obtain ⟨b', hmb, eb⟩ := (H.mem_image_iff hm).1 hb
    obtain ⟨e', hme, ee⟩ := (H.mem_image_iff hm).1 he
    exact ⟨a', b', e', (H.rep_eq_iff _ _).1 ea.symm, (H.rep_eq_iff _ _).1 eb.symm,
      (H.rep_eq_iff _ _).1 ee.symm, m, hm, hma, hmb, hme⟩

/-- The labels of the identified list are chosen ones. -/
theorem rep_eq_self {b : Fin ((cutChains d x₀).1 + 1)}
    (hb : (b : ℕ) ∈ H.identifiedList.2.flatten) : H.rep b = b := by
  obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (show l ∈ List.map _ _ from hl)
  obtain ⟨a, -, rfl⟩ := (H.mem_image_iff hm).1 hbl
  exact H.rep_rep a

/-- Pushing to the chosen labels keeps the collapse. -/
theorem collapse_push (y : Fin ((cutChains d x₀).1 + 1) → ℝ) :
    H.collapse (pushWeights H.rep y) = H.collapse y := by
  rw [pushWeights_apply, map_sum, linearMap_eq_sum H.collapse y]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (Pi.single (H.rep a) (y a) : Fin ((cutChains d x₀).1 + 1) → ℝ) =
    y a • Pi.single (H.rep a) 1 by rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul,
    H.collapse_rep]

/-- **The identified list subdivides the old one.** -/
theorem isSubdividedTarget {s : ℕ} (hs₁ : (cutChains d x₀).2.length ≤ s)
    (hs₂ : (cutChains d x₀).1 ≤ s) : IsSubdividedTarget s d H.identifiedList H.collapse := by
  classical
  have hlist := IsLabelledNumbers.isTetrahedronList_cutList (x := x₀) H.label H.sorted
  have hinj : ∀ m ∈ (cutChains d x₀).2, ∀ a b : Fin ((cutChains d x₀).1 + 1), (a : ℕ) ∈ m →
      (b : ℕ) ∈ m → H.rep a = H.rep b → a = b := fun m hm a b ha hb e =>
    H.eq_of_twin_member ((H.rep_eq_iff a b).1 e) ⟨m, hm, ha, ha, hb⟩
  have hdown : ∀ z ∈ tetrahedraSpace H.identifiedList,
      ∃ y ∈ cutWeights v x (chainFace d x₀), pushWeights H.rep y = z := by
    intro z hz
    obtain ⟨l, hl, hz1, hz0⟩ := Conjugacy.mem_tetrahedraSpace.1 hz
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (show l ∈ List.map _ _ from hl)
    let y : Fin ((cutChains d x₀).1 + 1) → ℝ := fun a =>
      if (a : ℕ) ∈ m then z (H.rep a) else 0
    have hpush : pushWeights H.rep y = z := by
      funext b
      rw [pushWeights_apply, Finset.sum_apply]
      by_cases hb : ∃ a : Fin ((cutChains d x₀).1 + 1), (a : ℕ) ∈ m ∧ H.rep a = b
      · obtain ⟨a, ha, rfl⟩ := hb
        refine (Finset.sum_eq_single a (fun c _ hca => ?_) (by simp)).trans (by simp [y, ha])
        by_cases hc : (c : ℕ) ∈ m
        · exact Pi.single_eq_of_ne (M := fun _ => ℝ)
            (fun e => hca (hinj m hm c a hc ha e.symm)) _
        · simp [y, hc]
      · rw [show z b = 0 from hz0 b fun h => hb ((H.mem_image_iff hm).1 h)]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : (c : ℕ) ∈ m
        · exact Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e => hb ⟨c, hc, e.symm⟩) _
        · simp [y, hc]
    refine ⟨y, ?_, hpush⟩
    rw [← H.space_eq]
    refine Conjugacy.mem_tetrahedraSpace.2 ⟨m, hm, ⟨fun a => ?_, ?_⟩, fun a ha => if_neg ha⟩
    · simp only [y]
      split_ifs
      exacts [hz1.1 _, le_rfl]
    · have h := hz1.2
      rw [← hpush] at h
      simp only [pushWeights_apply, Finset.sum_apply] at h
      rw [Finset.sum_comm] at h
      simpa using h
  refine ⟨fun l hl => ?_, (length_tetraList_le _).trans (le_trans (le_of_eq (List.length_map ..))
    hs₁), hs₂, fun z₁ hz₁ z₂ hz₂ e => ?_, Subset.antisymm ?_ fun z hz => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (show l ∈ List.map _ _ from hl)
    obtain ⟨h4, hnd, hle⟩ := hlist m hm
    refine ⟨by simpa using h4, hnd.map_on fun i hi j hj e => ?_, fun k hk => ?_⟩
    · have hi' : i < (cutChains d x₀).1 + 1 := Nat.lt_succ_of_le (hle i hi).2
      have hj' : j < (cutChains d x₀).1 + 1 := Nat.lt_succ_of_le (hle j hj).2
      rw [dif_pos hi', dif_pos hj'] at e
      exact congrArg Fin.val (hinj m hm ⟨i, hi'⟩ ⟨j, hj'⟩ hi hj (Fin.ext e))
    · obtain ⟨k', hk', e⟩ := List.mem_map.1 hk
      have hlt : k' < (cutChains d x₀).1 + 1 := Nat.lt_succ_of_le (hle k' hk').2
      rw [dif_pos hlt] at e
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, e ▸ Nat.le_of_lt_succ (Fin.isLt _)⟩
      have ha : ((⟨k', hlt⟩ : Fin ((cutChains d x₀).1 + 1)) : ℕ) ∈
          (cutChains d x₀).2.flatten := List.mem_flatten.2 ⟨m, hm, hk'⟩
      obtain ⟨m₀, hm₀, hr₀⟩ := List.mem_flatten.1
        (H.mem_flatten_of_twin ha (H.collapse_rep _).symm)
      exact absurd ((hlist m₀ hm₀).2.2 _ hr₀).1 (by rw [e, h0]; exact lt_irrefl 0)
  · obtain ⟨y₁, hy₁, rfl⟩ := hdown z₁ hz₁
    obtain ⟨y₂, hy₂, rfl⟩ := hdown z₂ hz₂
    rw [H.collapse_push, H.collapse_push] at e
    by_cases hy : y₁ = y₂
    · rw [hy]
    obtain ⟨σ, rfl, hσ⟩ :=
      exists_pushWeights_eq H.numbers H.injective_face H.exists_face hy₁ hy₂ e hy
    rw [pushWeights_apply σ, map_sum, pushWeights_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : y₁ a = 0
    · simp [ha]
    rw [(H.rep_eq_iff a (σ a)).2 ((hσ a ha).2).symm, show (Pi.single (σ a) (y₁ a) :
      Fin ((cutChains d x₀).1 + 1) → ℝ) = y₁ a • Pi.single (σ a) 1 by
      rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul]
    simp [pushWeights, Fintype.linearCombination_apply_single, ← Pi.single_smul']
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hdown z hz
    rw [H.collapse_push y]
    exact H.collapse_mem hy
  · obtain ⟨y, hy, rfl⟩ := H.exists_collapse_eq hz
    refine ⟨pushWeights H.rep y, ?_, H.collapse_push y⟩
    obtain ⟨m, hm, hym⟩ := H.exists_member hy
    refine Conjugacy.mem_tetrahedraSpace.2 ⟨_, List.mem_map_of_mem hm, ⟨fun b => ?_, ?_⟩,
      fun b hb => ?_⟩
    · rw [pushWeights_apply, Finset.sum_apply]
      exact Finset.sum_nonneg fun a _ => by
        rw [Pi.single_apply]
        split_ifs <;> simp [hy.1.1 a]
    · simp only [pushWeights_apply, Finset.sum_apply]
      rw [Finset.sum_comm, ← hy.1.2]
      exact Finset.sum_congr rfl fun a _ => by simp
    · rw [pushWeights_apply, Finset.sum_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : y a = 0
      · simp [ha]
      · exact Pi.single_eq_of_ne (M := fun _ => ℝ)
          (fun e => hb ((H.mem_image_iff hm).2 ⟨a, hym a ha, e.symm⟩)) _

/-- **A track with twins identified runs through members and twins.** -/
theorem exists_chain_of_track : ∀ {B : ℕ} {w : List (Fin ((cutChains d x₀).1 + 1))}
    {a b : Fin ((cutChains d x₀).1 + 1)}, IsTrack (twinFace (cutChains d x₀) H.collapse) B w a b →
    ∃ l, (a :: l).IsChain (fun u z => listFace (cutChains d x₀) u u z ∨
        IsTwin H.collapse u z ∧ (z : ℕ) ∈ (cutChains d x₀).2.flatten) ∧
      (a :: l).getLast? = some b ∧
      ∃ n, MovesWithin (twinFace (cutChains d x₀) H.collapse) n (a :: l) w
  | _, [], _, _, hw => by simpa using hw.head
  | _, [z], a, b, hw => by
    obtain rfl : z = a := by simpa using hw.head
    exact ⟨[], List.isChain_singleton _, hw.last, 0, .refl _ _⟩
  | B, z :: z' :: w, a, b, hw => by
    obtain rfl : z = a := by simpa using hw.head
    obtain ⟨⟨h₁, -⟩, hc⟩ := List.isChain_cons_cons.1 hw.chain
    obtain ⟨l, hl, hlast, n, hn⟩ := exists_chain_of_track (B := B) (w := z' :: w) (a := z') (b := b)
      ⟨rfl, by simpa [List.getLast?_cons_cons] using hw.last, hc,
        (Nat.le_succ _).trans hw.length_le⟩
    obtain ⟨u, u', -, hu, hu', -, m, hm, hum, hum', -⟩ := h₁
    have hflat : ∀ {k : Fin ((cutChains d x₀).1 + 1)}, (k : ℕ) ∈ m →
        (k : ℕ) ∈ (cutChains d x₀).2.flatten := fun hk => List.mem_flatten.2 ⟨m, hm, hk⟩
    refine ⟨u :: u' :: z' :: l, ?_, by simpa [List.getLast?_cons_cons] using hlast, n + 2, ?_⟩
    · refine List.isChain_cons_cons.2 ⟨Or.inr ⟨hu, hflat hum⟩, List.isChain_cons_cons.2
        ⟨Or.inl ⟨m, hm, hum, hum, hum'⟩, List.isChain_cons_cons.2
          ⟨Or.inr ⟨hu'.symm, H.mem_flatten_of_twin (hflat hum') hu'.symm⟩, hl⟩⟩⟩
    · have e₁ : MovesWithin (twinFace (cutChains d x₀) H.collapse) 1
          (z :: u :: u' :: z' :: l) (z :: u' :: z' :: l) :=
        .of_move (.face [] (z' :: l) z u u'
          ⟨u, u, u', hu, rfl, rfl, m, hm, hum, hum, hum'⟩)
      have e₂ : MovesWithin (twinFace (cutChains d x₀) H.collapse) 1
          (z :: u' :: z' :: l) (z :: z' :: l) :=
        .of_move (.face [] l z u' z' ⟨u, u', u', hu, rfl, hu', m, hm, hum, hum', hum'⟩)
      have e₃ := hn.congr [z] []
      simp only [List.cons_append, List.nil_append, List.append_nil] at e₃
      exact ((e₁.trans e₂).trans e₃).mono (by omega)

end IsRenamed

end LowDimensionalTopology.Tower
