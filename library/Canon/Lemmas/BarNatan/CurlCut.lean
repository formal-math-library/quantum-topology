/-
A link diagram cut open at a small disk crossed by one strand.
-/
import Canon.Lemmas.BarNatan.HoleCut
import Canon.Lemmas.Graph.Planar.Subdivide

/-!
# A disk crossed by one strand

A record without ends is cut into small disks around its crossings and one more small disk that
meets the diagram in a piece of one arc, or of one closed curve without crossings.

## Main definitions

* `BarNatan.OrientedTangleDiagram.arcCutCode`: the diagram outside these disks, the extra disk on
  an arc.
* `BarNatan.OrientedTangleDiagram.loopCutCode`: the same, the extra disk on a closed curve.
-/

noncomputable section

open CombinatorialMapB

namespace BarNatan.OrientedTangleDiagram

open ArcDiagram

variable (R : OrientedTangleDiagram []) (a : Bool)

/-- The strings around the holes: a passing strand at the first. -/
abbrev cutStrings : Fin (R.numCrossings + 1) → List Bool :=
  withActiveString [a, !a] R.crossingStrings

/-- The marked points at the crossings and the two at the extra disk, as marked points at the
holes. -/
def cutEnd : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool ≃
    ArcEnd (Fin (R.numCrossings + 1)) (fun i => (R.cutStrings a i).length) 0 where
  toFun := Sum.elim (Sum.elim Sum.inl fun y => Sum.inr ⟨y.1.succ, y.2⟩)
    fun t => Sum.inr ⟨0, if t then (1 : Fin 2) else (0 : Fin 2)⟩
  invFun := Sum.elim (fun q => Fin.elim0 q) fun y =>
    Fin.cases (motive := fun i => Fin (R.cutStrings a i).length →
        ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool)
      (fun p : Fin 2 => Sum.inr (decide (p = 1))) (fun j p => Sum.inl (Sum.inr ⟨j, p⟩)) y.1 y.2
  left_inv x := by
    rcases x with (q | ⟨j, p⟩) | t
    · exact q.elim0
    · rfl
    · cases t <;> rfl
  right_inv x := by
    rcases x with q | ⟨i, p⟩
    · exact Fin.elim0 q
    · cases i using Fin.cases with
      | zero =>
        rcases (show p = (0 : Fin 2) ∨ p = (1 : Fin 2) from
          (by decide : ∀ p : Fin 2, p = 0 ∨ p = 1) p) with rfl | rfl <;> rfl
      | succ j => rfl

theorem rotPerm_cutEnd (x : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool) :
    R.cutEnd a (cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0) x) =
      rotPerm _ _ _ (R.cutEnd a x) := by
  rcases x with (q | ⟨j, p⟩) | t
  · exact q.elim0
  · rfl
  · cases t <;> rfl

variable (f : Equiv.Perm (ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool))
  (hinv : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) (L : ℕ)

/-- Arcs outside the disks, given on the points at the crossings and at the extra disk. -/
def cutArcs : ArcDiagram (Fin (R.numCrossings + 1)) (fun i => (R.cutStrings a i).length) 0 where
  pair x := R.cutEnd a (f ((R.cutEnd a).symm x))
  pair_pair x := by simp [hinv]
  pair_ne x h := hne _ ((Equiv.eq_symm_apply _).2 h)
  loops := L

theorem cutArcs_counts :
    Diagram.numCycles (rotPerm (Fin (R.numCrossings + 1))
        (fun i => (R.cutStrings a i).length) 0) =
      numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0)} ∧
    Diagram.numCycles (R.cutArcs a f hinv hne L).pairPerm = numOrbits {f} ∧
    (R.cutArcs a f hinv hne L).numFaces =
      numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0) * f} ∧
    (R.cutArcs a f hinv hne L).numPieces =
      numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0), f} := by
  set φ := R.cutEnd a
  have h1 : rotPerm (Fin (R.numCrossings + 1)) (fun i => (R.cutStrings a i).length) 0 =
      φ.permCongr (cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0)) := by
    ext y
    rw [Equiv.permCongr_apply, rotPerm_cutEnd, Equiv.apply_symm_apply]
  have h2 : (R.cutArcs a f hinv hne L).pairPerm = φ.permCongr f := by
    ext y
    rw [Equiv.permCongr_apply]
    rfl
  have h3 : rotPerm (Fin (R.numCrossings + 1)) (fun i => (R.cutStrings a i).length) 0 *
      (R.cutArcs a f hinv hne L).pairPerm =
      φ.permCongr (cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0) * f) := by
    rw [h1, h2]
    ext y
    simp [Equiv.permCongr_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Diagram.numCycles_eq_numOrbits, h1, ← numOrbits_image_permCongr φ {cutRot _},
      Set.image_singleton]
  · rw [Diagram.numCycles_eq_numOrbits, h2, ← numOrbits_image_permCongr φ {f},
      Set.image_singleton]
  · show Diagram.numCycles _ = _
    rw [Diagram.numCycles_eq_numOrbits, h3, ← numOrbits_image_permCongr φ {cutRot _ * f},
      Set.image_singleton]
  · rw [numPieces_eq_numOrbits, h1, h2, ← numOrbits_image_permCongr φ {cutRot _, f},
      Set.image_pair]

/-- The directions at the points at the crossings and at the extra disk. -/
def cutStart : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool → Bool :=
  Sum.elim R.start fun t => if t then a else !a

theorem isStart_cutEnd (x : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool) :
    isStart (R.cutStrings a) [] (R.cutEnd a x) = R.cutStart a x := by
  rcases x with (q | ⟨j, p⟩) | t
  · exact q.elim0
  · exact (isStart_dartString_eq (s := []) (fun j p => R.start (Sum.inr ⟨j, p⟩))
      (Sum.inr ⟨j, p⟩))
  · cases t
    · rfl
    · exact Bool.not_not a

variable {n : ℕ} (reg : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool → Fin n)
  (b₀ : Fin n)
  (sides : Fin L → Sym2 (Fin n))

theorem isRegions_cut
    (hd : numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0)} +
      numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0) * f} =
      numOrbits {f} +
        2 * numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0), f})
    (hrot : ∀ x, reg (cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0) (f x)) = reg x)
    (hconn : ∀ c : Fin n → Bool, (∀ x, c (reg (f x)) = c (reg x)) →
      (∀ l, ((sides l).map c).IsDiag) → ∀ r r', c r = c r')
    (hcount : numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0) * f} + L + 1 =
      numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0), f} + n) :
    (R.cutArcs a f hinv hne L).IsRegions n (fun x => reg ((R.cutEnd a).symm x))
      (fun c => c.elim b₀ (Fin.cases (reg (Sum.inr false))
        fun j => reg (Sum.inl (Sum.inr ⟨j, 0⟩)))) sides := by
  obtain ⟨h1, h2, h3, h4⟩ := R.cutArcs_counts a f hinv hne L
  refine ⟨?_, fun x => ?_, ⟨fun q => q.elim0, fun i p hp => ?_⟩, fun c hc => hconn c ?_, ?_⟩
  · show _ + _ = _ + _
    rw [h1, h2, h3, h4]
    exact hd
  · obtain ⟨x, rfl⟩ := (R.cutEnd a).surjective x
    show reg ((R.cutEnd a).symm (rotPerm _ _ _ (R.cutEnd a (f ((R.cutEnd a).symm _))))) = _
    rw [Equiv.symm_apply_apply, ← rotPerm_cutEnd, Equiv.symm_apply_apply]
    exact (hrot x).trans (congrArg reg ((R.cutEnd a).symm_apply_apply x).symm)
  · cases i using Fin.cases with
    | zero =>
      obtain rfl : p = (0 : Fin 2) := Fin.ext hp
      rfl
    | succ j =>
      obtain rfl : p = (0 : Fin 4) := Fin.ext hp
      rfl
  · intro x
    have h := hc (R.cutEnd a x)
    beta_reduce at h
    simpa [cutArcs] using h
  · show _ + L + 1 = _
    rw [h3, h4]
    exact hcount

/-- The diagram outside the disks, from arcs and regions on the points at the crossings and at
the extra disk. -/
def cutCode (hreg : (R.cutArcs a f hinv hne L).IsRegions n (fun x => reg ((R.cutEnd a).symm x))
      (fun c => c.elim b₀ (Fin.cases (reg (Sum.inr false))
        fun j => reg (Sum.inl (Sum.inr ⟨j, 0⟩)))) sides)
    (left : Fin L → Fin n) (hleft : ∀ l, left l ∈ sides l)
    (hstart : ∀ x, R.cutStart a (f x) = !R.cutStart a x) :
    OrientedPlanarArcCode (Fin (R.numCrossings + 1)) (R.cutStrings a) [] :=
  .mk (.mk (R.cutArcs a f hinv hne L) n (fun x => reg ((R.cutEnd a).symm x)) _ sides hreg)
    left hleft fun x => by
      obtain ⟨y, rfl⟩ := (R.cutEnd a).surjective x
      show isStart (R.cutStrings a) [] (R.cutEnd a (f ((R.cutEnd a).symm (R.cutEnd a y)))) = _
      rw [Equiv.symm_apply_apply, isStart_cutEnd, isStart_cutEnd]
      exact hstart y

/-- The counts of the record, as numbers of orbits. -/
theorem counts_eq_numOrbits :
    numOrbits {rotPerm (Fin R.numCrossings) (fun _ => 4) 0} +
        numOrbits {rotPerm (Fin R.numCrossings) (fun _ => 4) 0 * R.arcs.pairPerm} =
      numOrbits {R.arcs.pairPerm} +
        2 * numOrbits {rotPerm (Fin R.numCrossings) (fun _ => 4) 0, R.arcs.pairPerm} ∧
    numOrbits {rotPerm (Fin R.numCrossings) (fun _ => 4) 0 * R.arcs.pairPerm} + R.arcs.loops + 1 =
      numOrbits {rotPerm (Fin R.numCrossings) (fun _ => 4) 0, R.arcs.pairPerm} + R.regions := by
  have hd := R.isRegions.1
  have hcount := R.isRegions.2.2.2.2
  unfold IsDrawable at hd
  rw [numFaces] at hd hcount
  rw [numPieces_eq_numOrbits] at hd hcount
  simp only [Diagram.numCycles_eq_numOrbits] at hd hcount
  exact ⟨hd, hcount⟩

section Arc

variable (x₀ : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0)

/-- The arcs with the arc at `x₀` cut: `x₀` goes to the first point of the extra disk. -/
abbrev arcCutPerm : Equiv.Perm (ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool) :=
  cutFlip R.arcs.pairPerm x₀ true

theorem arcCutPerm_apply :
    R.arcCutPerm x₀ (Sum.inl x₀) = Sum.inr false ∧
    R.arcCutPerm x₀ (Sum.inr false) = Sum.inl x₀ ∧
    R.arcCutPerm x₀ (Sum.inl (R.arcs.pair x₀)) = Sum.inr true ∧
    R.arcCutPerm x₀ (Sum.inr true) = Sum.inl (R.arcs.pair x₀) ∧
    ∀ z, z ≠ x₀ → z ≠ R.arcs.pair x₀ →
      R.arcCutPerm x₀ (Sum.inl z) = Sum.inl (R.arcs.pair z) :=
  ⟨cutFlip_inl_self _ _ _, cutFlip_inr_not _ _ true,
    cutFlip_inl_of_apply_eq _ (R.arcs.pair_pair x₀) (R.arcs.pair_ne x₀),
    cutFlip_inr true (R.arcs.pair_ne x₀),
    fun z hz hz' => cutFlip_inl_of_ne true hz fun h => hz'
      (h ▸ (R.arcs.pair_pair z).symm)⟩

theorem arcCutPerm_involutive (z : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool) :
    R.arcCutPerm x₀ (R.arcCutPerm x₀ z) = z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := R.arcCutPerm_apply x₀
  rcases z with z | t
  · by_cases hz : z = x₀
    · subst hz; rw [h1, h2]
    by_cases hz' : z = R.arcs.pair x₀
    · subst hz'; rw [h3, h4]
    rw [h5 z hz hz', h5, R.arcs.pair_pair]
    · exact fun h => hz' (h ▸ (R.arcs.pair_pair z).symm)
    · exact fun h => hz (R.arcs.pair_pair z ▸ h ▸ R.arcs.pair_pair x₀)
  · cases t
    · rw [h2, h1]
    · rw [h4, h3]

theorem arcCutPerm_ne (z : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool) :
    R.arcCutPerm x₀ z ≠ z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := R.arcCutPerm_apply x₀
  rcases z with z | t
  · by_cases hz : z = x₀
    · subst hz; rw [h1]; exact Sum.inr_ne_inl
    by_cases hz' : z = R.arcs.pair x₀
    · subst hz'; rw [h3]; exact Sum.inr_ne_inl
    rw [h5 z hz hz']
    exact fun h => R.arcs.pair_ne z (Sum.inl_injective h)
  · cases t
    · rw [h2]; exact Sum.inl_ne_inr
    · rw [h4]; exact Sum.inl_ne_inr

/-- The regions at the points of the cut arc. -/
def arcCutRegion : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool → Fin R.regions :=
  Sum.elim R.region fun t => if t then R.region x₀ else R.region (R.arcs.pair x₀)

/-- The diagram outside the disks, the extra one on the arc at `x₀`, run through from `x₀` in the
direction given there. -/
def arcCutCode :
    OrientedPlanarArcCode (Fin (R.numCrossings + 1)) (R.cutStrings (R.start x₀)) [] :=
  R.cutCode (R.start x₀) (R.arcCutPerm x₀) (R.arcCutPerm_involutive x₀) (R.arcCutPerm_ne x₀)
    R.arcs.loops (R.arcCutRegion x₀) (R.base none) R.sides
    (by
      obtain ⟨hd, hcount⟩ := R.counts_eq_numOrbits
      have hab : R.arcs.pairPerm (R.arcs.pair x₀) = x₀ := R.arcs.pair_pair x₀
      have hba : R.arcs.pairPerm x₀ = R.arcs.pair x₀ := rfl
      have hne := R.arcs.pair_ne x₀
      have hflip : numOrbits {R.arcCutPerm x₀} = numOrbits {R.arcs.pairPerm} + 1 := by
        rw [← numOrbits_cutRot, ← numOrbits_image_permCongr
          (Equiv.swap (Sum.inl x₀) (Sum.inr true)) {cutRot R.arcs.pairPerm}, Set.image_singleton]
        congr 2
      refine R.isRegions_cut _ _ _ _ _ _ _ _ ?_
        (fun z => ?_) (fun c hc hl => R.isRegions.2.2.2.1 c (fun z => ?_) hl) ?_
      · rw [numOrbits_cutRot, numOrbits_cutRot_mul_cutFlip hab hba hne,
          numOrbits_cutRot_cutFlip hab hba hne, hflip]
        omega
      · obtain ⟨h1, h2, h3, h4, h5⟩ := R.arcCutPerm_apply x₀
        have hr := R.isRegions.2.1
        rcases z with z | t
        · by_cases hz : z = x₀
          · subst hz; rw [h1]; rfl
          by_cases hz' : z = R.arcs.pair x₀
          · subst hz'; rw [h3]; rfl
          rw [h5 z hz hz']
          exact hr z
        · cases t
          · rw [h2]
            have h := hr (R.arcs.pair x₀)
            rwa [R.arcs.pair_pair] at h
          · rw [h4]
            exact hr x₀
      · obtain ⟨h1, h2, h3, h4, h5⟩ := R.arcCutPerm_apply x₀
        by_cases hz : z = x₀
        · subst hz
          have h := hc (Sum.inl z)
          rwa [h1] at h
        by_cases hz' : z = R.arcs.pair x₀
        · subst hz'
          have h := hc (Sum.inl (R.arcs.pair x₀))
          rw [h3] at h
          rw [R.arcs.pair_pair]
          exact h
        have h := hc (Sum.inl z)
        rwa [h5 z hz hz'] at h
      · rw [numOrbits_cutRot_mul_cutFlip hab hba hne, numOrbits_cutRot_cutFlip hab hba hne]
        exact hcount)
    R.left R.left_mem fun z => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := R.arcCutPerm_apply x₀
      rcases z with z | t
      · by_cases hz : z = x₀
        · subst hz; rw [h1]; simp [cutStart]
        by_cases hz' : z = R.arcs.pair x₀
        · subst hz'; rw [h3]; simp [cutStart, R.start_pair]
        rw [h5 z hz hz']
        exact R.start_pair z
      · cases t
        · rw [h2]; simp [cutStart]
        · rw [h4]
          exact R.start_pair x₀

end Arc

section Loop

variable (l₀ : Fin R.arcs.loops)

/-- The closed curves without crossings other than the cut one. -/
def keptLoop : Fin (Fintype.card {l // l ≠ l₀}) ≃ {l // l ≠ l₀} :=
  (Fintype.equivFin _).symm

theorem card_keptLoop : Fintype.card {l // l ≠ l₀} + 1 = R.arcs.loops := by
  have := R.arcs.loops.eq_zero_or_pos
  simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have := l₀.isLt
  omega

/-- The diagram outside the disks, the extra one on the closed curve `l₀`, whose two sides are
`u` and `v`. -/
def loopCutCode (u v : Fin R.regions) (huv : R.sides l₀ = s(u, v)) :
    OrientedPlanarArcCode (Fin (R.numCrossings + 1)) (R.cutStrings a) [] :=
  R.cutCode a (cutRot R.arcs.pairPerm)
    (fun z => by
      rcases z with z | t
      · exact congrArg Sum.inl (R.arcs.pair_pair z)
      · cases t <;> rfl)
    (fun z => by
      rcases z with z | t
      · exact fun h => R.arcs.pair_ne z (Sum.inl_injective h)
      · cases t <;> exact fun h => Bool.noConfusion (Sum.inr_injective h))
    (Fintype.card {l // l ≠ l₀}) (Sum.elim R.region fun t => if t then v else u) (R.base none)
    (fun l => R.sides (R.keptLoop l₀ l).1)
    (by
      obtain ⟨hd, hcount⟩ := R.counts_eq_numOrbits
      have hcard := R.card_keptLoop l₀
      have hfaces : numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0) *
          cutRot R.arcs.pairPerm} =
          numOrbits {(rotPerm (Fin R.numCrossings) (fun _ => 4) 0) * R.arcs.pairPerm} + 2 := by
        have h1 : numOrbits ({1} : Set (Equiv.Perm Bool)) = 2 := by
          rw [numOrbits_one]; simp
        rw [← h1]
        refine numOrbits_eq_add_of_map Sum.inl Sum.inr id ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl)
          fun y => by rcases y with _ | _ <;> exact Setoid.refl' _ _
        · rintro g rfl x
          exact orbitRel_closure_of_mem (Set.mem_singleton _)
            (Sum.inl x : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool)
        · rintro g rfl x
          exact Setoid.refl' _ _
        · rintro g rfl (d | t)
          · exact Sum.LiftRel.inl (orbitRel_closure_of_mem (Set.mem_singleton _) d)
          · cases t <;> exact Sum.LiftRel.inr (Setoid.refl' _ _)
      have hpieces : numOrbits {cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0),
          cutRot R.arcs.pairPerm} =
          numOrbits {(rotPerm (Fin R.numCrossings) (fun _ => 4) 0), R.arcs.pairPerm} + 1 := by
        have h1 : numOrbits ({Equiv.boolNot} : Set (Equiv.Perm Bool)) = 1 := by
          refine numOrbits_eq_one false fun t => ?_
          cases t
          · exact ⟨1, one_mem _, rfl⟩
          · exact ⟨Equiv.boolNot, Subgroup.subset_closure (Set.mem_singleton _), rfl⟩
        rw [← h1]
        have hr : cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0) ∈
            ({cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0),
              cutRot R.arcs.pairPerm} : Set (Equiv.Perm _)) := Set.mem_insert _ _
        have hf : cutRot R.arcs.pairPerm ∈
            ({cutRot (rotPerm (Fin R.numCrossings) (fun _ => 4) 0),
              cutRot R.arcs.pairPerm} : Set (Equiv.Perm _)) :=
          Set.mem_insert_of_mem _ (Set.mem_singleton _)
        refine numOrbits_eq_add_of_map Sum.inl Sum.inr id ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl)
          fun y => by rcases y with _ | _ <;> exact Setoid.refl' _ _
        · rintro g (rfl | rfl) x
          · exact orbitRel_closure_of_mem hr (Sum.inl x)
          · exact orbitRel_closure_of_mem hf (Sum.inl x)
        · rintro g rfl x
          exact orbitRel_closure_of_mem hr (Sum.inr x)
        · rintro g (rfl | rfl) (d | t)
          · exact Sum.LiftRel.inl (orbitRel_closure_of_mem (Set.mem_insert _ _) d)
          · exact Sum.LiftRel.inr (orbitRel_closure_of_mem (Set.mem_singleton _) t)
          · exact Sum.LiftRel.inl
              (orbitRel_closure_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _)) d)
          · exact Sum.LiftRel.inr (orbitRel_closure_of_mem (Set.mem_singleton _) t)
      refine R.isRegions_cut _ _ _ _ _ _ _ _ ?_
        (fun z => ?_) (fun c hc hl => R.isRegions.2.2.2.1 c (fun z => hc (Sum.inl z))
          fun l => ?_) ?_
      · rw [numOrbits_cutRot, numOrbits_cutRot, hfaces, hpieces]
        omega
      · rcases z with z | t
        · exact R.isRegions.2.1 z
        · cases t <;> rfl
      · by_cases h : l = l₀
        · subst h
          rw [huv, Sym2.map_mk, Sym2.mk_isDiag_iff]
          exact hc (Sum.inr true)
        · have := hl ((R.keptLoop l₀).symm ⟨l, h⟩)
          rwa [Equiv.apply_symm_apply] at this
      · rw [hfaces, hpieces]
        omega)
    (fun l => R.left (R.keptLoop l₀ l).1) (fun l => R.left_mem _) fun z => by
      rcases z with z | t
      · exact R.start_pair z
      · cases t <;> simp [cutStart]

end Loop

end BarNatan.OrientedTangleDiagram

end
