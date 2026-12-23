/-
Signs of renumberings that move the crossings in the hole last, at two states that agree outside.
-/
import Canon.Bridge.Proofs.BarNatan.BigonStates
import Canon.Bridge.Proofs.BarNatan.MovingLast

/-!
# Moving the crossings in the hole last

The crossings in the hole `0` of a composite come first.  Two renumberings that move them last
and number the crossings outside alike have together, at two states that agree outside and have
as many `1`-smoothings in the hole, the sign of the moves of the crossings in the hole alone.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.holeCrossing`, `holeOnes`: crossings in the hole;
* `BarNatan.OrientedPlanarArcCode.stateSet_eq_hole_union`: a state inside and outside;
* `BarNatan.OrientedPlanarArcCode.AgreeOutside`, `image_cast_outside`: agreeing states;
* `BarNatan.OrientedPlanarArcCode.neg_one_pow_inversionsOn_hole`: the sign.
-/

noncomputable section

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.LinkHomology (inversionsOn)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- A crossing in the hole `0`, in the composite. -/
abbrev holeCrossing (x : Fin L.numCrossings) :
    Fin (D.composite (withActive L T) J ν hJ).numCrossings :=
  finSigmaFinEquiv (n := fun i => (withActive L T i).numCrossings) ⟨0, x⟩

/-- The crossings in the hole come first. -/
theorem val_holeCrossing (x : Fin L.numCrossings) :
    (D.holeCrossing T J ν hJ x : ℕ) = x :=
  finSigmaFinEquiv_zero_val (n := fun i => (withActive L T i).numCrossings) x

/-- They keep their order. -/
theorem strictMono_holeCrossing : StrictMono (D.holeCrossing T J ν hJ) := fun x y h => by
  rw [Fin.lt_def, val_holeCrossing, val_holeCrossing]
  exact h

/-- The crossings outside come after those in the hole. -/
theorem val_outside (j : Fin d) (c : Fin (T j).numCrossings) :
    ((finSigmaFinEquiv (n := fun i => (withActive L T i).numCrossings) ⟨j.succ, c⟩ :
        Fin (D.composite (withActive L T) J ν hJ).numCrossings) : ℕ) =
      L.numCrossings + (finSigmaFinEquiv (n := fun j => (T j).numCrossings) ⟨j, c⟩ : ℕ) := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, ← Nat.add_assoc]
  refine congrArg (· + (c : ℕ)) ?_
  exact Fin.sum_univ_succ _

/-- The crossings in the hole with a `1`-smoothing. -/
def holeOnes (s : (D.composite (withActive L T) J ν hJ).State) : Finset (Fin L.numCrossings) :=
  Finset.univ.filter fun x => s (D.holeCrossing T J ν hJ x) = true

/-- A state is its part in the hole and its part outside. -/
theorem stateSet_eq_hole_union (s : (D.composite (withActive L T) J ν hJ).State) :
    (D.composite (withActive L T) J ν hJ).stateSet s =
      (D.holeOnes T J ν hJ s).image (D.holeCrossing T J ν hJ) ∪
        ((D.composite (withActive L T) J ν hJ).stateSet s).filter
          fun x : Fin (D.composite (withActive L T) J ν hJ).numCrossings =>
            L.numCrossings ≤ (x : ℕ) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, holeOnes, Finset.mem_univ,
    true_and, OrientedTangleDiagram.mem_stateSet]
  constructor
  · intro hx
    by_cases hle : L.numCrossings ≤ (x : ℕ)
    · exact .inr ⟨hx, hle⟩
    have he : D.holeCrossing T J ν hJ ⟨x, Nat.lt_of_not_le hle⟩ = x :=
      Fin.ext (D.val_holeCrossing T J ν hJ _)
    exact .inl ⟨_, he.symm ▸ hx, he⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨hx, -⟩)
    · exact hy
    · exact hx

/-- Two states agree outside the hole. -/
abbrev AgreeOutside (s : (D.composite (withActive L T) J ν hJ).State)
    (s' : (D.composite (withActive L' T) J' ν' hJ').State) : Prop :=
  ∀ j : Fin d, pieceState (withActive L T) s j.succ = pieceState (withActive L' T) s' j.succ

/-- The crossings of two composites are as many when those in the hole are. -/
theorem numCrossings_withActive_eq (hn : L.numCrossings = L'.numCrossings) :
    (D.composite (withActive L T) J ν hJ).numCrossings =
      (D.composite (withActive L' T) J' ν' hJ').numCrossings := by
  show ∑ i, (withActive L T i).numCrossings = ∑ i, (withActive L' T i).numCrossings
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact congrArg (· + _) hn

/-- Two states that agree outside the hole have the same `1`-smoothings there. -/
theorem image_cast_outside (hn : L.numCrossings = L'.numCrossings)
    {s : (D.composite (withActive L T) J ν hJ).State}
    {s' : (D.composite (withActive L' T) J' ν' hJ').State}
    (hs : ∀ j : Fin d, pieceState (withActive L T) s j.succ =
      pieceState (withActive L' T) s' j.succ) :
    (((D.composite (withActive L T) J ν hJ).stateSet s).filter
        fun x : Fin (D.composite (withActive L T) J ν hJ).numCrossings =>
          L.numCrossings ≤ (x : ℕ)).image
        (Fin.cast (D.numCrossings_withActive_eq T J ν hJ J' ν' hJ' hn)) =
      ((D.composite (withActive L' T) J' ν' hJ').stateSet s').filter
        fun x : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings =>
          L'.numCrossings ≤ (x : ℕ) := by
  have hN := D.numCrossings_withActive_eq T J ν hJ J' ν' hJ' hn
  have key : ∀ (j : Fin d) (c : Fin (T j).numCrossings),
      s (finSigmaFinEquiv (n := fun i => (withActive L T i).numCrossings) ⟨j.succ, c⟩) =
        s' (finSigmaFinEquiv (n := fun i => (withActive L' T i).numCrossings) ⟨j.succ, c⟩) :=
    fun j c => congrFun (hs j) c
  ext y
  obtain ⟨⟨i, c⟩, rfl⟩ := (finSigmaFinEquiv
    (n := fun i => (withActive L' T i).numCrossings)).surjective y
  obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
  · have h4 : (finSigmaFinEquiv (n := fun i => (withActive L' T i).numCrossings) ⟨0, c⟩ : ℕ) <
        L'.numCrossings :=
      (D.val_holeCrossing T J' ν' hJ' c).trans_lt c.isLt
    refine iff_of_false (fun hy => ?_) fun hy => ?_
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.1 hy
      have h1 : L.numCrossings ≤ (x : ℕ) := (Finset.mem_filter.1 hx).2
      have h2 : (x : ℕ) = (finSigmaFinEquiv (n := fun i => (withActive L' T i).numCrossings)
        ⟨0, c⟩ : ℕ) := congrArg Fin.val he
      omega
    · exact absurd (Finset.mem_filter.1 hy).2 (Nat.not_le.2 h4)
  · have hx : Fin.cast hN
        (finSigmaFinEquiv (n := fun i => (withActive L T i).numCrossings) ⟨j.succ, c⟩) =
        finSigmaFinEquiv (n := fun i => (withActive L' T i).numCrossings) ⟨j.succ, c⟩ :=
      Fin.ext ((val_outside (L := L) T j c).trans
        ((congrArg (· + _) hn).trans (val_outside (L := L') T j c).symm))
    rw [← hx]
    refine ((Fin.cast_injective hN).mem_finset_image).trans ?_
    rw [hx]
    refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
    refine and_congr ((OrientedTangleDiagram.mem_stateSet
      (D.composite (withActive L T) J ν hJ)).trans (Iff.trans
      (iff_of_eq (congrArg (· = true) (key j c)))
      (OrientedTangleDiagram.mem_stateSet (D.composite (withActive L' T) J' ν' hJ')).symm))
      (iff_of_true
      ((Nat.le_add_right _ _).trans (val_outside (L := L) T j c).ge)
      ((Nat.le_add_right _ _).trans (val_outside (L := L') T j c).ge))

/-- **The sign of two renumberings that move the crossings in the hole last.** -/
theorem neg_one_pow_inversionsOn_hole {k n n' : ℕ}
    {f : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Fin n}
    {g : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Fin n'}
    {ψ : Fin k → Fin n} (hψ : StrictMono ψ) {ψ' : Fin k → Fin n'} (hψ' : StrictMono ψ')
    {κ : Fin L.numCrossings → Fin k} {κ' : Fin L'.numCrossings → Fin k}
    (hf : ∀ x, f (D.holeCrossing T J ν hJ x) = ψ (κ x))
    (hg : ∀ x, g (D.holeCrossing T J' ν' hJ' x) = ψ' (κ' x))
    (hn : L.numCrossings = L'.numCrossings)
    (hf' : ∀ o : Fin (D.composite (withActive L T) J ν hJ).numCrossings, L.numCrossings ≤ (o : ℕ) →
      ∀ i, f o < ψ i)
    (hfg : ∀ (o : Fin (D.composite (withActive L T) J ν hJ).numCrossings)
      (o' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings),
      L.numCrossings ≤ (o : ℕ) → (o' : ℕ) = o → (g o' : ℕ) = f o)
    (hψψ : ∀ i, (ψ' i : ℕ) = ψ i)
    {s : (D.composite (withActive L T) J ν hJ).State}
    {s' : (D.composite (withActive L' T) J' ν' hJ').State}
    (hs : ∀ j : Fin d, pieceState (withActive L T) s j.succ =
      pieceState (withActive L' T) s' j.succ)
    (hc : (D.holeOnes T J ν hJ s).card =
      (D.holeOnes T J' ν' hJ' s').card) :
    (-1 : ℤ) ^ (inversionsOn f ((D.composite (withActive L T) J ν hJ).stateSet s) +
        inversionsOn g ((D.composite (withActive L' T) J' ν' hJ').stateSet s')) =
      (-1) ^ (inversionsOn κ (D.holeOnes T J ν hJ s) +
        inversionsOn κ' (D.holeOnes T J' ν' hJ' s')) := by
  classical
  have hN := D.numCrossings_withActive_eq T J ν hJ J' ν' hJ' hn
  have hout := D.image_cast_outside T J ν hJ J' ν' hJ' hn hs
  rw [D.stateSet_eq_hole_union T J ν hJ s, D.stateSet_eq_hole_union T J' ν' hJ' s',
    Canon.LinkHomology.neg_one_pow_inversionsOn_add,
    Canon.LinkHomology.inversionsOn_image_of_strictMono (D.strictMono_holeCrossing T J ν hJ) hψ hf,
    Canon.LinkHomology.inversionsOn_image_of_strictMono (D.strictMono_holeCrossing T J' ν' hJ')
      hψ' hg]
  · intro h hh o ho
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hh
    rw [Fin.lt_def, val_holeCrossing]
    exact x.isLt.trans_le (Finset.mem_filter.1 ho).2
  · intro h hh o ho
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hh
    rw [hf]
    exact hf' o (Finset.mem_filter.1 ho).2 _
  · intro h hh o ho
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hh
    rw [Fin.lt_def, val_holeCrossing]
    exact x.isLt.trans_le (Finset.mem_filter.1 ho).2
  · intro h hh o ho
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hh
    rw [← hout] at ho
    obtain ⟨o, ho', rfl⟩ := Finset.mem_image.1 ho
    have h1 := (Finset.mem_filter.1 ho').2
    rw [hg, Fin.lt_def, hfg o _ h1 rfl, hψψ]
    exact hf' o h1 _
  · rw [Finset.card_image_of_injective _ (D.strictMono_holeCrossing T J ν hJ).injective,
      Finset.card_image_of_injective _ (D.strictMono_holeCrossing T J' ν' hJ').injective, hc]
  · rw [← hout, Finset.card_image_of_injective _ (Fin.cast_injective hN)]
  · rw [← hout]
    unfold inversionsOn
    simp only [Finset.sum_image fun x _ y _ h => Fin.cast_injective hN h]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => if_congr ?_ rfl rfl
    rw [Fin.lt_def, Fin.lt_def, Fin.lt_def, Fin.lt_def,
      hfg x (Fin.cast hN x) (Finset.mem_filter.1 hx).2 rfl,
      hfg y (Fin.cast hN y) (Finset.mem_filter.1 hy).2 rfl, Fin.val_cast, Fin.val_cast]

end BarNatan.OrientedPlanarArcCode
