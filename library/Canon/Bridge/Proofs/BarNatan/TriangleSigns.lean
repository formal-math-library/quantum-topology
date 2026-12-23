/-
The signs of a third move named with the apex last, read in the hole.
-/
import Canon.Bridge.Proofs.BarNatan.HoleSigns
import Canon.Bridge.Proofs.BarNatan.TriangleUnderlies
import Canon.Bridge.Proofs.BarNatan.TriangleEquation

/-!
# The signs of a third move in a hole

A numbering of the crossings of a composite with the first diagram of a third move in the hole
that has the corners last, the apex as the very last, and the numbering of the second composite
in which the two crossings of the sliding strand exchange their places have, at states that agree
outside the hole, the signs of the places of the corners.  These are the signs of the
identification of the smoothings that are not contracted.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.cornerPlace`, `slidPlace`: the places of the corners;
* `BarNatan.OrientedTangleDiagram.signs_three`, `signs_mirror`: the signs in the hole;
* `BarNatan.OrientedPlanarArcCode.neg_one_pow_sum_hole`: sums of places;
* `BarNatan.OrientedPlanarArcCode.slidNumbering_holeCrossing`: the second numbering in the hole;
* `Canon.LinkHomology.pulledSign_image_inverse`, `mirrorSign_image`: the signs as sums;
* `BarNatan.OrientedPlanarArcCode.numbering_sign_firstRecord`, `numbering_sign_secondRecord`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkHomology

/-- A state and the renamed complement of it have together the sum of all numbers. -/
theorem neg_one_pow_sum_compl {n : ℕ} (S : Finset (Fin n)) :
    (-1 : ℤ) ^ (∑ x ∈ Sᶜ, (x : ℕ)) = (-1) ^ (∑ x : Fin n, (x : ℕ)) * (-1) ^ (∑ x ∈ S, (x : ℕ)) := by
  rw [← pow_add, ← Finset.sum_compl_add_sum S, Nat.add_assoc, pow_add, pow_add, ← pow_add _ _ _,
    ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The sign between mirror images by the sums of the numbers in the states. -/
theorem mirrorSign_eq_sum {E E' : LinkDiagram} (hn : E.numCrossings = E'.numCrossings)
    (B : Finset (Fin E.numCrossings)) (J : Finset (Fin E'.numCrossings)) :
    mirrorSign B J = (-1) ^ ((∑ x ∈ B, (x : ℕ)) + ∑ x ∈ J, (x : ℕ)) := by
  have key : ∀ {m m' : ℕ}, m = m' → (∑ x : Fin m, (x : ℕ)) = ∑ x : Fin m', (x : ℕ) := by
    rintro m _ rfl
    rfl
  unfold mirrorSign
  rw [pow_add, neg_one_pow_sum_compl, neg_one_pow_sum_compl, key hn, mul_mul_mul_comm, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]

/-- The sign of renaming a state forth and another back, by the two numberings. -/
theorem pulledSign_image_inverse {D D₁ D₂ D' : LinkDiagram} (M : D.Relabelling D₁)
    (N : D₂.Relabelling D') (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    pulledSign M N B (B'.image N.inverse.crossing) =
      (-1) ^ (inversionsOn M.crossing B + inversionsOn N.crossing.symm B') :=
  congrArg (fun n => (-1 : ℤ) ^ (_ + n))
    (inversionsOn_symm_image (e := N.crossing.symm) B')

/-- The sign between mirror images of renamed states, by the sums of the new numbers. -/
theorem mirrorSign_image {D D₁ D' D₂ : LinkDiagram} (hn : D₁.numCrossings = D₂.numCrossings)
    (M : D.Relabelling D₁) (N : D'.Relabelling D₂) (B : Finset (Fin D.numCrossings))
    (J : Finset (Fin D'.numCrossings)) :
    mirrorSign (B.image M.crossing) (J.image N.crossing) =
      (-1) ^ ((∑ x ∈ B, (M.crossing x : ℕ)) + ∑ x ∈ J, (N.crossing x : ℕ)) := by
  rw [mirrorSign_eq_sum hn, Finset.sum_image fun x _ y _ e => M.crossing.injective e,
    Finset.sum_image fun x _ y _ e => N.crossing.injective e]

end Canon.LinkHomology

namespace BarNatan.OrientedTangleDiagram

open Canon.LinkHomology (inversionsOn)

variable (o : Fin 3 → Bool)

/-- The place of a crossing among the corners, the apex being last. -/
def cornerPlace (x : Fin 3) : Fin 3 :=
  if x = frameCorner o 0 then 0 else if x = frameCorner o 1 then 1 else 2

/-- The place of a crossing of the second diagram: the two crossings of the sliding strand
exchange theirs. -/
def slidPlace (x : Fin 3) : Fin 3 := Equiv.swap 0 1 (cornerPlace o x)

/-- The crossings with a `1`-smoothing. -/
def stateOnes (s : Fin 3 → Bool) : Finset (Fin 3) := Finset.univ.filter fun x => s x = true

/-- The sign of the reversed pairs of two placings. -/
def placeSign (κ κ' : Fin 3 → Fin 3) (s t : Fin 3 → Bool) : ℤ :=
  (-1) ^ (inversionsOn κ (stateOnes s) + inversionsOn κ' (stateOnes t))

/-- The parity of the sums of two placings. -/
def placeParity (κ κ' : Fin 3 → Fin 3) (s t : Fin 3 → Bool) : ℤ :=
  (-1) ^ ((∑ x ∈ stateOnes s, (κ x : ℕ)) + ∑ x ∈ stateOnes t, (κ' x : ℕ))

/-- With the apex `0`-smoothed in the state with the circle: the signs at the identified states,
and at the state opposite to the circle and the one with it. -/
theorem signs_three (hv : o 0 = o 1 ∨ o 1 = o 2)
    (ha : triangleCircle o (triangleApex o) = false) (s : Fin 3 → Bool)
    (hs : ¬ IsContractedState o s) :
    placeSign (cornerPlace o) (slidPlace o) s (triangleIdent o s) = triangleSign o s ∧
      (s = triangleOpposite o →
        placeSign (cornerPlace o) (cornerPlace o) s (triangleCircle o) = 1 ∧
        placeSign (cornerPlace o) (slidPlace o) s (triangleCircle o) = triangleSign o s) := by
  revert o s
  decide +kernel

/-- With the apex `1`-smoothed in the state with the circle: the signs between mirror images. -/
theorem signs_mirror (hv : o 0 = o 1 ∨ o 1 = o 2)
    (ha : triangleCircle o (triangleApex o) = true) (c : Fin 3 → Bool)
    (hc : ¬ IsContractedState o c) :
    placeParity (slidPlace o) (cornerPlace o) (triangleIdent o c) c *
        placeSign (slidPlace o) (cornerPlace o) (triangleIdent o c) c = triangleSign o c ∧
      (c = triangleOpposite o →
        placeParity (slidPlace o) (cornerPlace o) (triangleCircle o) c *
            placeSign (slidPlace o) (cornerPlace o) (triangleCircle o) c =
          -triangleOppositeSign o ∧
        placeParity (cornerPlace o) (cornerPlace o) (triangleCircle o) c *
            placeSign (cornerPlace o) (cornerPlace o) (triangleCircle o) c =
          triangleOppositeSign o) := by
  revert o c
  decide +kernel

/-- The placings undo the naming of the corners and the identified states have as many
`1`-smoothings. -/
theorem place_facts (hv : o 0 = o 1 ∨ o 1 = o 2) :
    (∀ i, cornerPlace o (frameCorner o i) = i) ∧ (∀ x, frameCorner o (cornerPlace o x) = x) ∧
    (∀ s, ¬ IsContractedState o s → (stateOnes (triangleIdent o s)).card = (stateOnes s).card) ∧
    (stateOnes (triangleCircle o)).card = (stateOnes (triangleOpposite o)).card := by
  revert o
  decide +kernel

end BarNatan.OrientedTangleDiagram

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open OrientedTangleDiagram (triangle triangle' numCrossings_triangle frameCorner cornerPlace
  slidPlace stateOnes placeSign placeParity place_facts)
open Canon.LinkHomology (inversionsOn lastThreeCrossing)
open Canon.LinkDiagram.SlidTriangle (slidNumbering)

section Sums

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- **The parity of the sums of two numberings** that move the crossings in the hole behind `q`
and number the crossings outside alike. -/
theorem neg_one_pow_sum_hole {k n n' q : ℕ}
    {f : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Fin n}
    {g : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Fin n'}
    {κ : Fin L.numCrossings → Fin k} {κ' : Fin L'.numCrossings → Fin k}
    (hf : ∀ x, (f (D.holeCrossing T J ν hJ x) : ℕ) = q + κ x)
    (hg : ∀ x, (g (D.holeCrossing T J' ν' hJ' x) : ℕ) = q + κ' x)
    (hn : L.numCrossings = L'.numCrossings)
    (hfg : ∀ (o : Fin (D.composite (withActive L T) J ν hJ).numCrossings)
      (o' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings),
      L.numCrossings ≤ (o : ℕ) → (o' : ℕ) = o → (g o' : ℕ) = f o)
    {s : (D.composite (withActive L T) J ν hJ).State}
    {s' : (D.composite (withActive L' T) J' ν' hJ').State}
    (hs : ∀ j : Fin d, pieceState (withActive L T) s j.succ =
      pieceState (withActive L' T) s' j.succ)
    (hc : (D.holeOnes T J ν hJ s).card = (D.holeOnes T J' ν' hJ' s').card) :
    (-1 : ℤ) ^ ((∑ x ∈ (D.composite (withActive L T) J ν hJ).stateSet s, (f x : ℕ)) +
        ∑ x ∈ (D.composite (withActive L' T) J' ν' hJ').stateSet s', (g x : ℕ)) =
      (-1) ^ ((∑ x ∈ D.holeOnes T J ν hJ s, (κ x : ℕ)) +
        ∑ x ∈ D.holeOnes T J' ν' hJ' s', (κ' x : ℕ)) := by
  classical
  have hout := D.image_cast_outside T J ν hJ J' ν' hJ' hn hs
  rw [D.stateSet_eq_hole_union T J ν hJ s, D.stateSet_eq_hole_union T J' ν' hJ' s',
    Finset.sum_union, Finset.sum_union,
    Finset.sum_image fun x _ y _ h => (D.strictMono_holeCrossing T J ν hJ).injective h,
    Finset.sum_image fun x _ y _ h => (D.strictMono_holeCrossing T J' ν' hJ').injective h, ← hout,
    Finset.sum_image fun x _ y _ h => Fin.cast_injective _ h]
  · simp only [hf, hg, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← hc]
    rw [Finset.sum_congr rfl (s₁ := ((D.composite (withActive L T) J ν hJ).stateSet s).filter
      fun x : Fin (D.composite (withActive L T) J ν hJ).numCrossings => L.numCrossings ≤ (x : ℕ))
      fun x hx => hfg x (Fin.cast _ x) (Finset.mem_filter.1 hx).2 rfl]
    rw [neg_one_pow_eq_pow_mod_two]
    refine Eq.trans (congrArg _ ?_) (neg_one_pow_eq_pow_mod_two _).symm
    omega
  all_goals
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    have := (Finset.mem_filter.1 hy').2
    rw [val_holeCrossing] at this
    exact absurd x.isLt this.not_gt

/-- A crossing outside the hole keeps its number. -/
theorem val_actCrossingEquiv_outside (hn : L.numCrossings = L'.numCrossings)
    (o : Fin (∑ i, (withActive L T i).numCrossings)) (ho : L.numCrossings ≤ (o : ℕ)) :
    (actCrossingEquiv T hn o : ℕ) = o := by
  obtain ⟨⟨i, k⟩, rfl⟩ :=
    (finSigmaFinEquiv (n := fun i => (withActive L T i).numCrossings)).surjective o
  rw [actCrossingEquiv_apply]
  cases i using Fin.cases with
  | zero =>
    exact absurd ho (Nat.not_le.2
      ((finSigmaFinEquiv_zero_val (n := fun i => (withActive L T i).numCrossings) k).trans_lt
        k.isLt))
  | succ j =>
    exact (val_outside (L := L') T j _).trans
      ((congrArg (· + _) hn.symm).trans (val_outside (L := L) T j k).symm)

end Sums

/-- The last three crossings come in their order. -/
theorem strictMono_lastThree {n : ℕ} (h3 : 3 ≤ n) : StrictMono (lastThreeCrossing h3) :=
  fun _ _ e => Nat.add_lt_add_left e _

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')

/-- The corner of the named triangle is the crossing in the hole. -/
theorem corner_frameTriangle (i : Fin 3) :
    (frameTriangle D T J ν hJ J' ν' hJ').corner i =
      D.holeCrossing (L := triangle h a b c) T J ν hJ (frameCorner (heightBits h) i) := by
  show (frameSlot D T J ν hJ i).1 = _
  unfold frameSlot
  erw [slotOf_eq]
  rfl

variable (σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
  (h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings)
  (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)

/-- The numbering of the second composite. -/
abbrev secondNumbering :
    Fin (secondRecord D T J' ν' hJ').numCrossings ≃ Fin (firstRecord D T J ν hJ).numCrossings :=
  slidNumbering (D := (firstRecord D T J ν hJ).linkCode)
    (D' := (secondRecord D T J' ν' hJ').linkCode)
    (e := triangleCrossing D T J ν hJ J' ν' hJ') σ h3

include hσ in
/-- In the hole the numbering has the corners in their places at the end. -/
theorem numbering_holeCrossing (x : Fin 3) :
    σ (D.holeCrossing (L := triangle h a b c) T J ν hJ x) =
      lastThreeCrossing h3 (cornerPlace (heightBits h) x) := by
  have e := hσ (cornerPlace (heightBits h) x)
  rw [corner_frameTriangle, (place_facts _ (TriangleEntryValues.oddOver_cases h)).2.1 x] at e
  exact e

/-- The crossing of the same strands of a crossing in the hole. -/
theorem triangleCrossing_holeCrossing (x : Fin 3) :
    triangleCrossing D T J ν hJ J' ν' hJ' (D.holeCrossing (L := triangle h a b c) T J ν hJ x) =
      D.holeCrossing (L := triangle' h a b c) T J' ν' hJ' x := by
  refine (actCrossingEquiv_apply T (numCrossings_triangle h a b c) 0 x).trans ?_
  exact Fin.ext rfl

include hσ in
/-- In the hole the second numbering has the crossings of the sliding strand exchanged. -/
theorem slidNumbering_holeCrossing (x : Fin 3) :
    secondNumbering D T J ν hJ J' ν' hJ' σ h3
        (D.holeCrossing (L := triangle' h a b c) T J' ν' hJ' x) =
      lastThreeCrossing h3 (slidPlace (heightBits h) x) := by
  rw [← triangleCrossing_holeCrossing D T J ν hJ J' ν' hJ' x]
  refine (Canon.LinkDiagram.SlidTriangle.slidNumbering_apply σ h3 _).trans ?_
  rw [numbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ x]
  exact Function.Injective.swap_apply
    (fun i j e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))) 0 1 _

include hσ in
/-- Outside the hole the numbers are below the last three. -/
theorem numbering_outside (o : Fin (firstRecord D T J ν hJ).numCrossings) (ho : 3 ≤ (o : ℕ))
    (i : Fin 3) : σ o < lastThreeCrossing h3 i := by
  by_contra hle
  have h1 : (firstRecord D T J ν hJ).numCrossings - 3 + (i : ℕ) ≤ (σ o : ℕ) := Nat.not_lt.1 hle
  have h2 := (σ o).isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, σ o = lastThreeCrossing h3 j :=
    ⟨⟨(σ o : ℕ) - ((firstRecord D T J ν hJ).linkCode.numCrossings - 3), by
      change (σ o : ℕ) < (firstRecord D T J ν hJ).linkCode.numCrossings at h2
      change (firstRecord D T J ν hJ).linkCode.numCrossings - 3 + (i : ℕ) ≤ _ at h1
      omega⟩, Fin.ext (by
      change (σ o : ℕ) < (firstRecord D T J ν hJ).linkCode.numCrossings at h2
      change (firstRecord D T J ν hJ).linkCode.numCrossings - 3 + (i : ℕ) ≤ _ at h1
      show (σ o : ℕ) = _ + ((σ o : ℕ) - _)
      omega)⟩
  rw [← hσ j, corner_frameTriangle] at hj
  have h4 : (o : ℕ) = frameCorner (heightBits h) j :=
    (congrArg Fin.val (σ.injective hj)).trans
      (D.val_holeCrossing (L := triangle h a b c) T J ν hJ _)
  have := (frameCorner (heightBits h) j).isLt
  omega

/-- The crossing of the same strands of a crossing outside the hole has its number. -/
theorem val_triangleCrossing (o : Fin (firstRecord D T J ν hJ).numCrossings) (ho : 3 ≤ (o : ℕ)) :
    (triangleCrossing D T J ν hJ J' ν' hJ' o : ℕ) = o :=
  val_actCrossingEquiv_outside (L := triangle h a b c) (L' := triangle' h a b c) T
    (numCrossings_triangle h a b c) o ho

include hσ in
/-- Outside the hole the two numberings agree. -/
theorem slidNumbering_outside (o : Fin (firstRecord D T J ν hJ).numCrossings)
    (o' : Fin (secondRecord D T J' ν' hJ').numCrossings) (ho : 3 ≤ (o : ℕ)) (he : (o' : ℕ) = o) :
    (secondNumbering D T J ν hJ J' ν' hJ' σ h3 o' : ℕ) = σ o := by
  obtain rfl : o' = triangleCrossing D T J ν hJ J' ν' hJ' o :=
    Fin.ext (he.trans (val_triangleCrossing D T J ν hJ J' ν' hJ' o ho).symm)
  refine congrArg Fin.val ((Canon.LinkDiagram.SlidTriangle.slidNumbering_apply σ h3 _).trans
    (Equiv.swap_apply_of_ne_of_ne ?_ ?_))
  all_goals exact (numbering_outside D T J ν hJ J' ν' hJ' σ h3 hσ o ho _).ne

include hσ in
/-- The hypotheses of the sums of places for the two numberings. -/
theorem val_numberings_holeCrossing (x : Fin 3) :
    (σ (D.holeCrossing (L := triangle h a b c) T J ν hJ x) : ℕ) =
        (firstRecord D T J ν hJ).linkCode.numCrossings - 3 + cornerPlace (heightBits h) x ∧
      (secondNumbering D T J ν hJ J' ν' hJ' σ h3
          (D.holeCrossing (L := triangle' h a b c) T J' ν' hJ' x) : ℕ) =
        (firstRecord D T J ν hJ).linkCode.numCrossings - 3 + slidPlace (heightBits h) x :=
  ⟨congrArg Fin.val (numbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ x),
    congrArg Fin.val (slidNumbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ x)⟩

variable {s u : (firstRecord D T J ν hJ).State} {t : (secondRecord D T J' ν' hJ').State}

include hσ in
/-- **The signs between states of the first composite.** -/
theorem numbering_sign_firstRecord
    (hs : D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u)
    (hc : (stateOnes (pieceState (withActive (triangle h a b c) T) s 0)).card =
      (stateOnes (pieceState (withActive (triangle h a b c) T) u 0)).card) :
    (-1 : ℤ) ^ (inversionsOn σ ((firstRecord D T J ν hJ).stateSet s) +
          inversionsOn σ ((firstRecord D T J ν hJ).stateSet u)) =
        placeSign (cornerPlace (heightBits h)) (cornerPlace (heightBits h))
          (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle h a b c) T) u 0) ∧
      (-1 : ℤ) ^ ((∑ x ∈ (firstRecord D T J ν hJ).stateSet s, (σ x : ℕ)) +
          ∑ x ∈ (firstRecord D T J ν hJ).stateSet u, (σ x : ℕ)) =
        placeParity (cornerPlace (heightBits h)) (cornerPlace (heightBits h))
          (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle h a b c) T) u 0) := by
  have hf := numbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ
  have hv := fun x => (val_numberings_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ x).1
  exact ⟨D.neg_one_pow_inversionsOn_hole (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ
      J ν hJ (strictMono_lastThree h3) (strictMono_lastThree h3) hf hf rfl
      (numbering_outside D T J ν hJ J' ν' hJ' σ h3 hσ) (fun o o' _ e => by rw [Fin.ext e])
      (fun _ => rfl) hs hc,
    D.neg_one_pow_sum_hole (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ
      J ν hJ hv hv rfl (fun o o' _ e => by rw [Fin.ext e]) hs hc⟩

include hσ in
/-- **The signs between states of the two composites.** -/
theorem numbering_sign_secondRecord
    (hs : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t)
    (hc : (stateOnes (pieceState (withActive (triangle h a b c) T) s 0)).card =
      (stateOnes (pieceState (withActive (triangle' h a b c) T) t 0)).card) :
    (-1 : ℤ) ^ (inversionsOn σ ((firstRecord D T J ν hJ).stateSet s) +
          inversionsOn (secondNumbering D T J ν hJ J' ν' hJ' σ h3)
            ((secondRecord D T J' ν' hJ').stateSet t)) =
        placeSign (cornerPlace (heightBits h)) (slidPlace (heightBits h))
          (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle' h a b c) T) t 0) ∧
      (-1 : ℤ) ^ ((∑ x ∈ (firstRecord D T J ν hJ).stateSet s, (σ x : ℕ)) +
          ∑ x ∈ (secondRecord D T J' ν' hJ').stateSet t,
            (secondNumbering D T J ν hJ J' ν' hJ' σ h3 x : ℕ)) =
        placeParity (cornerPlace (heightBits h)) (slidPlace (heightBits h))
          (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle' h a b c) T) t 0) := by
  have hf := numbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ
  have hg := slidNumbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ
  have hout := slidNumbering_outside D T J ν hJ J' ν' hJ' σ h3 hσ
  exact ⟨D.neg_one_pow_inversionsOn_hole (L := triangle h a b c) (L' := triangle' h a b c) T J
      ν hJ J' ν' hJ' (strictMono_lastThree h3) (strictMono_lastThree h3) hf hg
      (numCrossings_triangle h a b c) (numbering_outside D T J ν hJ J' ν' hJ' σ h3 hσ)
      hout (fun _ => rfl) hs hc,
    D.neg_one_pow_sum_hole (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ
      J' ν' hJ' (fun x => congrArg Fin.val (hf x)) (fun x => congrArg Fin.val (hg x))
      (numCrossings_triangle h a b c) hout hs hc⟩

end BarNatan.OrientedPlanarArcCode

end
