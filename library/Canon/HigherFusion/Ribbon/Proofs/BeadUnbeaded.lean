import Canon.HigherFusion.Ribbon.Proofs.BeadLevels
import Canon.HigherFusion.Ribbon.Proofs.DisjointFamilies
import Canon.HigherFusion.Ribbon.Proofs.OneFramedPoint
import Canon.Lemmas.HigherFusion.Ribbon.DirectionLevels
import Canon.TangleGeneral.DimensionOne.Proofs
import Canon.TangleGeneral.Slices.Proofs.RegularTheories

/-!
# The transformations out of families without beads

Families without beads are tangles with labels in the colours and heights outside the middles.
These labels fall into disjoint contractible pieces, one for each colour and each zone between
middles, so transformations into a rigid braided category are families of objects over the
pieces, by the values at a labelled point of each.

## Main definitions

* `HigherFusion.Bead.beadPiece`: the piece of a colour and a zone.
* `HigherFusion.Bead.labelsToUnbeaded`: the families without beads as labelled families.
* `HigherFusion.Bead.unbeadedPoint`: the labelled point as such a family.

## Main results

* `HigherFusion.Bead.isWeakEquivalence_evalAt_memberLabelSub`: one contractible piece.
* `HigherFusion.Bead.isWeakEquivalence_pi_lift_evalAt_unbeaded`: all of them.
* `HigherFusion.Bead.isWeakEquivalence_precomp_unbeaded_of_points`: subdiagrams with these
  values see the same.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set
open TopologicalSpace HigherCat HigherBord HigherTangle
open TangleGeneral TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace pathStart labelModel memberLabelSub regridLabels openSub
  emptyIn pieceDesc evPiece labelledPoint toMemberLabelSub)
open TangleGeneral.Local (Sub)
open scoped Topology unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

/-! ### One contractible piece -/

section Piece

variable {X : Type} [TopologicalSpace X] (π : C(X, Plane 2 1)) {Y : NUpleSimplicialSpace.{0} 3}

/-- A labelled point of a piece, among the families with labels there. -/
def labelVertex (U : Set X) (z : PathSpace π) (hz : pathStart π z = basePoint 0 2 1)
    (hU : z.1.1 ∈ U) :
    ((memberLabelSub π U).toDiagram.obj (op (cellIndex (2 + 1) 2))) _⦋0⦌ :=
  ((toMemberLabelSub π U).app _).app (op ⦋0⦌) ⟨labelledPoint (pathStart π) z hz, fun _ ↦ hU⟩

/-- For a rigid braided category evaluation at the origin of framed tangles is an equivalence. -/
theorem isWeakEquivalence_evOrigin_of_rigid (hY : IsKMonoidal 2 0 Y) (hA : HasAdjoints Y)
    (x : Y.Obj) : HigherCat.IsWeakEquivalence (evOrigin 2 1 Y x) := by
  refine (CubeBoundary.isWeakEquivalence_toCell hY.1.2.1 (fun S hS ↦ ?_) x).of_comp_right ?_
  · obtain ⟨-, i, hik, hi⟩ := hS
    exact Free.isWeakEquivalence_toUnit_of_zero hY.1.1 hY.2 (by omega) S hik hi
  · rw [evOrigin_comp_toCell]
    exact isWeakEquivalence_evalAt_point_dimension_one_proved 2 (by norm_num) Y hY
      (hA 2 (by norm_num) (by norm_num)) (fun j h h' ↦ absurd h (by omega)) x

/-- Transformations out of the families with labels in no piece form a contractible space. -/
theorem isWeakEquivalence_toUnit_coherentNat_memberLabelSub_empty
    (hK : ∀ d, SSet.KanComplex (Y.obj d))
    (h₀ : HigherCat.IsWeakEquivalence (toUnit (Y.obj (op (zeroIndex 3))))) :
    HigherCat.IsWeakEquivalence (toUnit (coherentNat (memberLabelSub π (∅ : Set X)).toDiagram Y)) :=
      by
  have : IsEmpty ((∅ : Set X) : Type) := Set.isEmpty_coe_sort.2 rfl
  have := Labels.isIso_toPathLabelSub (r := 0) π (∅ : Set X)
  have := Descent.isIso_emptyLabelled_of_isEmpty (π.restrict (∅ : Set X))
  let φ : IntN 3 ⟶ (memberLabelSub π (∅ : Set X)).toDiagram :=
    (Labels.emptyLabelled (pathStart (π.restrict (∅ : Set X))) ≫ Labels.toPathLabelSub π ∅) ≫
      toMemberLabelSub π ∅
  have hφ : ∀ d, HigherCat.IsWeakEquivalence (φ.app d) := fun d ↦
    (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1
        (Labels.isWeakEquivalence_toMemberLabelSub π ∅ d))
  rw [toUnit_unique (toUnit _) (coherentNat.precomp φ Y ≫ toUnit _)]
  exact (HigherCat.Bridge.isWeakEquivalence_precomp hφ hK).comp
    (isWeakEquivalence_toUnit_coherentNat_intN hK h₀)

/-- **Over a contractible piece the values at any labelled point are all transformations.** -/
theorem isWeakEquivalence_evalAt_memberLabelSub (hY : IsKMonoidal 2 0 Y) (hA : HasAdjoints Y)
    (U : Opens X) [ContractibleSpace U] (z : PathSpace π)
    (hz : pathStart π z = basePoint 0 2 1) (hU : z.1.1 ∈ U) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := (memberLabelSub π (U : Set X)).toDiagram)
      (G := Y) _ (labelVertex π (U : Set X) z hz hU)) := by
  have hK : ∀ d, SSet.KanComplex (Y.obj d) := fun d ↦ hY.1.1.kanComplex_level d
  have h₀ : HigherCat.IsWeakEquivalence (toUnit (Y.obj (op (zeroIndex 3)))) :=
    isWeakEquivalence_toUnit_zero hY.1.1 (hY.2 1 rfl) (k := zeroIndex 3) rfl
  have := hK (op (zeroIndex 3))
  obtain ⟨g, -, -⟩ := h₀.exists_homotopyInverse
  let x : Y.Obj := g.app (op ⦋0⦌) PUnit.unit
  let p : ((openSub π U).toDiagram.obj (op (cellIndex (2 + 1) 2))) _⦋0⦌ :=
    ⟨labelledPoint (pathStart π) z hz, fun _ ↦ hU⟩
  have hp : ((pieceDesc π U z hz hU).app (op (cellIndex (2 + 1) 2))).app (op ⦋0⦌)
      (ULift.up (𝟙 (cellIndex (2 + 1) 2))) = p :=
    Subtype.ext (Slices.desc_app_id (X := Labels.Labelled (pathStart π))
      (labelledPoint (pathStart π) z hz))
  have e : evPiece π Y x U z hz hU ≫ kEnd.toCell 2 Y x =
      pointedMapSpace.forget (emptyIn π U) Y x ≫ coherentNat.evalAt _ p := by
    rw [evPiece, kEnd.toCell, ← Category.assoc, pointedMapSpace.map_forget, Category.assoc]
    refine congrArg (pointedMapSpace.forget (emptyIn π U) Y x ≫ ·) ?_
    exact (coherentNat.precomp_evalAt _ _ _).trans (congrArg (coherentNat.evalAt _) hp)
  have hp' : HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := (openSub π U).toDiagram)
      (G := Y) _ p) := by
    refine (Local.isWeakEquivalence_forget (emptyIn π U) hK
      (isWeakEquivalence_toUnit_coherentNat_intN hK h₀) x).of_comp_left ?_
    rw [← e]
    exact (Labels.isWeakEquivalence_evPiece_of_contractible π x hK
      (isWeakEquivalence_evOrigin_of_rigid hY hA x) U z hz hU).comp
      (CubeBoundary.isWeakEquivalence_toCell hY.1.2.1 (fun S hS ↦ by
        obtain ⟨-, i, hik, hi⟩ := hS
        exact Free.isWeakEquivalence_toUnit_of_zero hY.1.1 hY.2 (by omega) S hik hi) x)
  refine (congrArg HigherCat.IsWeakEquivalence
    (coherentNat.precomp_evalAt (toMemberLabelSub π (U : Set X)) _ p)).mp ?_
  exact (HigherCat.Bridge.isWeakEquivalence_precomp (fun d ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Labels.isWeakEquivalence_toMemberLabelSub π (U : Set X) d)) hK).comp hp'

end Piece

/-! ### The zones between the middles -/

variable {S : Type} [TopologicalSpace S] {c : ℕ}

/-- The labels outside the middles. -/
def unbeadedLabels (S : Type) [TopologicalSpace S] (c : ℕ) : Opens (S × ℝ) :=
  ⟨{x | ¬ IsMiddle c x.2}, by
    have h : ({x | IsMiddle c x} : Set ℝ) = (fun j : ℕ ↦ (j : ℝ) + 1 / 2) '' Iio c := by
      ext x
      exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, hx.symm⟩, fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, hx.symm⟩⟩
    exact (h ▸ ((finite_Iio c).image _).isClosed).isOpen_compl.preimage continuous_snd⟩

/-- The heights between the middles before and after `j`. -/
def beadZone (c j : ℕ) : Set ℝ :=
  ⋂ i : Fin c, if (i : ℕ) < j then Ioi ((i : ℝ) + 1 / 2) else Iio ((i : ℝ) + 1 / 2)

/-- A zone is open. -/
theorem isOpen_beadZone (c j : ℕ) : IsOpen (beadZone c j) :=
  isOpen_iInter_of_finite fun i ↦ by split <;> [exact isOpen_Ioi; exact isOpen_Iio]

/-- A zone is convex. -/
theorem convex_beadZone (c j : ℕ) : Convex ℝ (beadZone c j) :=
  convex_iInter fun i ↦ by split <;> [exact convex_Ioi _; exact convex_Iio _]

/-- The integer of a zone lies in it. -/
theorem natCast_mem_beadZone (c j : ℕ) : (j : ℝ) ∈ beadZone c j := by
  refine mem_iInter.2 fun i ↦ ?_
  split <;> rename_i h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    simp only [mem_Ioi]
    linarith
  · have : (j : ℝ) ≤ i := by exact_mod_cast not_lt.1 h
    simp only [mem_Iio]
    linarith

/-- Zones have no middles. -/
theorem not_isMiddle_of_mem_beadZone {j : ℕ} {x : ℝ} (h : x ∈ beadZone c j) : ¬ IsMiddle c x := by
  rintro ⟨i, hi, rfl⟩
  have h' := mem_iInter.1 h ⟨i, hi⟩
  split at h' <;> simp at h'

/-- Different zones are disjoint. -/
theorem disjoint_beadZone {j j' : ℕ} (h : j < j') (h' : j' ≤ c) :
    Disjoint (beadZone c j) (beadZone c j') := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  have a := mem_iInter.1 hx ⟨j, h.trans_le h'⟩
  have b := mem_iInter.1 hx' ⟨j, h.trans_le h'⟩
  simp only [lt_irrefl, if_false, h, if_true, mem_Iio, mem_Ioi] at a b
  exact lt_asymm a b

/-- Outside the middles every height is in a zone. -/
theorem exists_mem_beadZone {x : ℝ} (h : ¬ IsMiddle c x) :
    ∃ j : Fin (c + 1), x ∈ beadZone c j := by
  classical
  have hex : ∃ j, c ≤ j ∨ x < (j : ℝ) + 1 / 2 := ⟨c, Or.inl le_rfl⟩
  refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (Or.inl le_rfl))⟩,
    mem_iInter.2 fun i ↦ ?_⟩
  split <;> rename_i hi
  · exact lt_of_le_of_ne (not_lt.1 fun h' ↦ Nat.find_min hex hi (Or.inr h'))
      fun e ↦ h ⟨i, i.2, e.symm⟩
  · rcases Nat.find_spec hex with h' | h'
    · exact absurd (i.2.trans_le h') hi
    · refine h'.trans_le ?_
      have : ((Nat.find hex : ℕ) : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      linarith

section Discrete

variable [DiscreteTopology S]

/-- The piece of a colour and a zone. -/
def beadPiece (p : S × Fin (c + 1)) : Opens (S × ℝ) :=
  ⟨{p.1} ×ˢ beadZone c p.2, (isOpen_discrete _).prod (isOpen_beadZone c p.2)⟩

/-- A piece is contractible. -/
theorem contractibleSpace_beadPiece (p : S × Fin (c + 1)) :
    ContractibleSpace (beadPiece p) := by
  have : ContractibleSpace (beadZone c p.2) :=
    (convex_beadZone c p.2).contractibleSpace ⟨_, natCast_mem_beadZone c p.2⟩
  exact (Homeomorph.Set.prod ({p.1} : Set S) (beadZone c p.2)).contractibleSpace

/-- The pieces are disjoint. -/
theorem pairwise_beadPiece :
    Pairwise fun p q : S × Fin (c + 1) ↦ beadPiece p ⊓ beadPiece q = ⊥ := by
  intro p q hpq
  refine Opens.ext (Set.eq_empty_of_forall_notMem ?_)
  rintro x ⟨⟨hp, hp'⟩, hq, hq'⟩
  have h₁ : p.1 = q.1 := hp.symm.trans hq
  have h₂ : (p.2 : ℕ) ≠ q.2 := fun e ↦ hpq (Prod.ext h₁ (Fin.ext e))
  rcases h₂.lt_or_gt with h | h
  · exact Set.disjoint_left.1 (disjoint_beadZone h (Nat.le_of_lt_succ q.2.2)) hp' hq'
  · exact Set.disjoint_left.1 (disjoint_beadZone h (Nat.le_of_lt_succ p.2.2)) hq' hp'

/-- A piece avoids the middles. -/
theorem beadPiece_le (p : S × Fin (c + 1)) : beadPiece p ≤ unbeadedLabels S c :=
  fun _ hx ↦ not_isMiddle_of_mem_beadZone hx.2

/-- The pieces fill the labels outside the middles. -/
theorem unbeadedLabels_le : unbeadedLabels S c ≤ ⨆ p : S × Fin (c + 1), beadPiece p :=
  fun x hx ↦ Opens.mem_iSup.2 <| by
    obtain ⟨j, hj⟩ := exists_mem_beadZone (show ¬ IsMiddle c x.2 from hx)
    exact ⟨(x.1, j), rfl, hj⟩

end Discrete

/-! ### The families without beads -/

/-- A member without beads has no circles. -/
theorem beadBase_of_isUnbeaded {K : Fin (2 + 1) → ℕ} {μ : TangMember (beadPlane S) K}
    (h : IsUnbeaded c μ) : beadBase c μ = μ.base := by
  have e : beadRings c μ = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ⟨_, z, hz, hm⟩ ↦ h _ z hz hm
  refine FamilyMember.ext rfl rfl (funext fun β ↦ ?_)
  change μ.base.part β ∪ beadRings c μ = μ.base.part β
  rw [e, union_empty]

/-- Families with labels outside the middles are families with beads, none of them. -/
def labelsToUnbeaded (S : Type) [TopologicalSpace S] (c : ℕ) :
    (memberLabelSub (beadPlane S) (unbeadedLabels S c : Set (S × ℝ))).toDiagram ⟶
      (unbeadedSub S c).toDiagram where
  app d :=
    { app := fun _ ↦ ↾fun v ↦ ⟨⟨v.1.1,
          { isTangFamily := v.1.2
            passingUp := fun s e z hz hm ↦ absurd hm (v.2 s e z hz)
            isMemberFamily := by
              rw [show (fun s ↦ beadBase c (v.1.1 s)) = fun s ↦ (v.1.1 s).base from
                funext fun s ↦ beadBase_of_isUnbeaded fun e z hz ↦ v.2 s e z hz]
              exact (labelModel (beadPlane S)).isMemberFamily v.1.2 },
          fun s e z hz hm ↦ absurd hm (v.2 s e z hz)⟩, fun s e z hz ↦ v.2 s e z hz⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The families without beads are exactly these labelled families. -/
theorem isIso_labelsToUnbeaded : IsIso (labelsToUnbeaded S c) :=
  have : ∀ d, IsIso ((labelsToUnbeaded S c).app d) := fun d ↦
    have : ∀ L, IsIso (((labelsToUnbeaded S c).app d).app L) := fun _ ↦
      (isIso_iff_bijective _).2
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u ↦ u.1.1) h :)),
          fun w ↦ ⟨⟨⟨w.1.1, w.1.2.1.isTangFamily⟩, fun s e z hz ↦ w.2 s e z hz⟩, rfl⟩⟩
    NatIso.isIso_of_isIso_app _
  NatIso.isIso_of_isIso_app _

/-- A labelled point outside the middles as a family without beads. -/
def unbeadedPoint (z : PathSpace (beadPlane S)) (hz : pathStart (beadPlane S) z = basePoint 0 2 1)
    (hU : z.1.1 ∈ unbeadedLabels S c) :
    ((unbeadedSub S c).toDiagram.obj (op (cellIndex (2 + 1) 2))) _⦋0⦌ :=
  ((labelsToUnbeaded S c).app _).app (op ⦋0⦌) (labelVertex (beadPlane S) _ z hz hU)

variable [DiscreteTopology S] [Finite S] {Y : NUpleSimplicialSpace.{0} 3}

/-- **Transformations out of families without beads** into a rigid braided category are, by the
values at one labelled point in each piece, families of objects over the pieces. -/
theorem isWeakEquivalence_pi_lift_evalAt_unbeaded (hY : IsKMonoidal 2 0 Y) (hA : HasAdjoints Y)
    (z : S × Fin (c + 1) → PathSpace (beadPlane S))
    (hz : ∀ p, pathStart (beadPlane S) (z p) = basePoint 0 2 1)
    (hp : ∀ p, (z p).1.1 ∈ beadPiece p) :
    HigherCat.IsWeakEquivalence (Pi.lift fun p ↦ coherentNat.evalAt
      (F := (unbeadedSub S c).toDiagram) (G := Y) _
      (unbeadedPoint (z p) (hz p) (beadPiece_le p (hp p)))) := by
  have hK : ∀ d, SSet.KanComplex (Y.obj d) := fun d ↦ hY.1.1.kanComplex_level d
  have h₀ : HigherCat.IsWeakEquivalence (toUnit (Y.obj (op (zeroIndex 3)))) :=
    isWeakEquivalence_toUnit_zero hY.1.1 (hY.2 1 rfl) (k := zeroIndex 3) rfl
  have hF := isExcisive_memberMaps (beadPlane S) hK hY.1.1.1
  have hbot : HigherCat.IsWeakEquivalence
      (toUnit ((memberMaps (beadPlane S) Y).obj (op ⊥))) :=
    isWeakEquivalence_toUnit_coherentNat_memberLabelSub_empty (beadPlane S) hK h₀
  have h₁ := isWeakEquivalence_pi_lift_of_disjoint hF hbot beadPiece
    (pairwise_beadPiece (S := S) (c := c)) beadPiece_le unbeadedLabels_le
  have := isIso_labelsToUnbeaded (S := S) (c := c)
  have h₂ := @HigherCat.isWeakEquivalence_pi_map _ _ _ _
    (fun p : S × Fin (c + 1) ↦ hF.kanComplex (beadPiece p))
    (fun _ : S × Fin (c + 1) ↦ hK (op (cellIndex (2 + 1) 2)))
    (fun p : S × Fin (c + 1) ↦ (coherentNat.evalAt _
      (labelVertex (beadPlane S) (beadPiece p : Set (S × ℝ)) (z p) (hz p) (hp p)) :
        (memberMaps (beadPlane S) Y).obj (op (beadPiece p)) ⟶ Y.obj (op (cellIndex (2 + 1) 2))))
    fun p ↦ have := contractibleSpace_beadPiece p
      isWeakEquivalence_evalAt_memberLabelSub (beadPlane S) hY hA _ (z p) (hz p) (hp p)
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
    (((HigherCat.Bridge.isWeakEquivalence_precomp
      (fun d ↦ HigherCat.isWeakEquivalence_of_isIso ((labelsToUnbeaded S c).app d)) hK).comp
        h₁).comp h₂)
  refine Limits.Pi.hom_ext _ _ fun p ↦ ?_
  refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) (Pi.map_π _ p)).trans (Pi.lift_π_assoc _ p _))))).trans
    (Eq.trans ?_ (Pi.lift_π (fun p ↦ coherentNat.evalAt (F := (unbeadedSub S c).toDiagram)
      (G := Y) _ (unbeadedPoint (z p) (hz p) (beadPiece_le p (hp p)))) p).symm)
  change coherentNat.precomp (labelsToUnbeaded S c) Y ≫
    coherentNat.precomp (Sub.homOfLE (memberPieces_mono (beadPlane S) (beadPiece_le p))) Y ≫
      coherentNat.evalAt _ (labelVertex (beadPlane S) (beadPiece p : Set (S × ℝ)) (z p) (hz p)
        (hp p)) = _
  exact (congrArg (_ ≫ ·) (coherentNat.precomp_evalAt _ _ _)).trans
    (coherentNat.precomp_evalAt _ _ _)

/-- **A subdiagram with the same values sees the same.** -/
theorem isWeakEquivalence_precomp_unbeaded_of_points (hY : IsKMonoidal 2 0 Y)
    (hA : HasAdjoints Y) {R : Sub (uprightBeadModel S c).diagram} (hR : R ≤ unbeadedSub S c)
    (z : S × Fin (c + 1) → PathSpace (beadPlane S))
    (hz : ∀ p, pathStart (beadPlane S) (z p) = basePoint 0 2 1)
    (hp : ∀ p, (z p).1.1 ∈ beadPiece p)
    (hzR : ∀ p, R.Mem (unbeadedPoint (z p) (hz p) (beadPiece_le p (hp p))).1)
    (h : HigherCat.IsWeakEquivalence (Pi.lift fun p ↦ coherentNat.evalAt (F := R.toDiagram)
      (G := Y) _ ⟨(unbeadedPoint (z p) (hz p) (beadPiece_le p (hp p))).1, hzR p⟩)) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE hR) Y) := by
  refine h.of_comp_right ?_
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
    (isWeakEquivalence_pi_lift_evalAt_unbeaded hY hA z hz hp)
  refine Limits.Pi.hom_ext _ _ fun p ↦ ?_
  rw [Category.assoc, Pi.lift_π, Pi.lift_π]
  have e : ((Sub.homOfLE hR).app _).app (op ⦋0⦌)
      ⟨(unbeadedPoint (z p) (hz p) (beadPiece_le p (hp p))).1, hzR p⟩ =
        unbeadedPoint (z p) (hz p) (beadPiece_le p (hp p)) := Subtype.ext rfl
  exact ((coherentNat.precomp_evalAt (Sub.homOfLE hR) _ _).trans
    (congrArg (coherentNat.evalAt _) e)).symm

end HigherFusion.Bead

end
