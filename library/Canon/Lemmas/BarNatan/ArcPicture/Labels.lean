/-
The places on the circles of a picture and their regions.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Flows
import Canon.Lemmas.BarNatan.RegionCocycle

/-!
# The places of a record

To draw a record of a planar arc diagram, every closed arc is given a small circle with two places,
and the base points of the other circles are places too, before the marked points.  The arcs pair
the places, except for the base points, and every place has a region.

## Main results

* `BarNatan.PlanarArcCode.exists_isLabelling`: these regions label the faces of the pairing.
-/

open Equiv

namespace BarNatan.PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} (c : PlanarArcCode ι ks k)

/-- The number of places on each circle besides its base point, every closed arc having a circle of
its own with two places. -/
def numPlaces : Option (ι ⊕ Fin c.toArcDiagram.loops) → ℕ
  | none => k
  | some (Sum.inl i) => ks i
  | some (Sum.inr _) => 1

/-- The place of a marked point.  The places on the outer circle are numbered clockwise. -/
def placeOf : ArcEnd ι ks k → Σ d, Fin (c.numPlaces d + 1)
  | Sum.inl q => ⟨none, q.rev.succ⟩
  | Sum.inr y => ⟨some (Sum.inl y.1), y.2.succ⟩

/-- The places are the marked points, the base points of the circles and two places for every closed
arc. -/
def allPlaces : ArcEnd ι ks k ⊕ Option ι ⊕ Fin c.toArcDiagram.loops × Fin 2 ≃
    Σ d, Fin (c.numPlaces d + 1) where
  toFun := Sum.elim c.placeOf <| Sum.elim (fun d => ⟨d.map Sum.inl, 0⟩)
    fun y => ⟨some (Sum.inr y.1), y.2⟩
  invFun
    | ⟨none, p⟩ => Fin.cases (n := k) (Sum.inr (Sum.inl none)) (fun q => Sum.inl (Sum.inl q.rev)) p
    | ⟨some (Sum.inl i), p⟩ =>
      Fin.cases (n := ks i) (Sum.inr (Sum.inl (some i))) (fun q => Sum.inl (Sum.inr ⟨i, q⟩)) p
    | ⟨some (Sum.inr l), p⟩ => Sum.inr (Sum.inr (l, p))
  left_inv := by
    rintro ((q | ⟨i, p⟩) | (_ | i) | ⟨l, p⟩)
    · exact congrArg (fun q => Sum.inl (Sum.inl q)) (Fin.rev_rev q)
    all_goals rfl
  right_inv := by
    rintro ⟨_ | (i | l), p⟩
    · induction p using Fin.cases with
      | zero => rfl
      | succ q =>
        exact congrArg (fun q : Fin k => (⟨none, q.succ⟩ : Σ d, Fin (c.numPlaces d + 1)))
          (Fin.rev_rev q)
    · induction p using Fin.cases with
      | zero => rfl
      | succ q => rfl
    · rfl

/-- The pairing of the places by the arcs, which leaves the base points alone. -/
def placePair : Perm (Σ d, Fin (c.numPlaces d + 1)) :=
  c.allPlaces.permCongr <| sumCongr c.toArcDiagram.pairPerm <|
    sumCongr (Equiv.refl _) (prodCongr (Equiv.refl _) (swap 0 1))

/-- The region of the piece of circle that ends at a place. -/
noncomputable def placeLabel (d : Σ d, Fin (c.numPlaces d + 1)) : Fin c.regions :=
  Sum.elim c.region (Sum.elim c.base fun y =>
    if y.2 = 0 then (c.sides y.1).out.1 else (c.sides y.1).out.2) (c.allPlaces.symm d)

theorem placePair_allPlaces (x) : c.placePair (c.allPlaces x) = c.allPlaces
    (Sum.map c.toArcDiagram.pair (Sum.map id (Prod.map id (swap 0 1))) x) := by
  rw [placePair, permCongr_apply, symm_apply_apply]
  rfl

theorem placeLabel_allPlaces (x) : c.placeLabel (c.allPlaces x) =
    Sum.elim c.region (Sum.elim c.base fun y =>
      if y.2 = 0 then (c.sides y.1).out.1 else (c.sides y.1).out.2) x := by
  rw [placeLabel, symm_apply_apply]

/-- After the last marked point of a circle comes its base point. -/
private theorem finRotate_succ_of_eq {n : ℕ} {p : Fin n} (hp : (p : ℕ) + 1 = n) :
    finRotate (n + 1) p.succ = 0 := by
  rw [show p.succ = Fin.last n from Fin.ext hp, finRotate_last]

private theorem finRotate_succ_of_lt {n : ℕ} {p q : Fin n} (hp : (p : ℕ) + 1 = q) :
    finRotate (n + 1) p.succ = q.succ := by
  refine Fin.ext ((coe_finRotate_of_ne_last fun h => ?_).trans ?_)
  · have := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_last] at this
    omega
  · simp only [Fin.val_succ]
    omega

private theorem val_finRotate_of_eq : ∀ {n : ℕ} {p : Fin n}, (p : ℕ) + 1 = n →
    (finRotate n p : ℕ) = 0
  | 0, p, _ => p.elim0
  | n + 1, p, hp => by
    rw [show p = Fin.last n from Fin.ext (Nat.succ.inj hp), finRotate_last]
    rfl

/-- The place after a marked point. -/
theorem placeLabel_next (x : ArcEnd ι ks k) :
    c.placeLabel (sigmaCongrRight (fun d => finRotate (c.numPlaces d + 1)) (c.placeOf x)) =
      c.region (ArcDiagram.rotPerm ι ks k x) := by
  rcases x with q | ⟨i, p⟩
  · obtain ⟨q, rfl⟩ := (finRotate k).surjective q
    have hr : ArcDiagram.rotPerm ι ks k (Sum.inl (finRotate k q)) = Sum.inl q :=
      congrArg Sum.inl ((finRotate k).symm_apply_apply q)
    rw [hr]
    have hrev := Fin.val_rev (finRotate k q)
    rcases Nat.lt_or_ge ((q : ℕ) + 1) k with h | h
    · have h1 : finRotate (k + 1) (finRotate k q).rev.succ = q.rev.succ := finRotate_succ_of_lt (by
        rw [hrev, val_finRotate_of_lt q h, Fin.val_rev]
        omega)
      exact (congrArg (fun p : Fin (k + 1) => c.placeLabel ⟨none, p⟩) h1).trans
        (c.placeLabel_allPlaces (Sum.inl (Sum.inl q)))
    · have hq : (q : ℕ) + 1 = k := by omega
      have h1 : finRotate (k + 1) (finRotate k q).rev.succ = 0 := finRotate_succ_of_eq (by
        rw [hrev, val_finRotate_of_eq hq]
        omega)
      exact ((congrArg (fun p : Fin (k + 1) => c.placeLabel ⟨none, p⟩) h1).trans
        (c.placeLabel_allPlaces (Sum.inr (Sum.inl none)))).trans (c.region_base.1 q hq).symm
  · rcases Nat.lt_or_ge ((p : ℕ) + 1) (ks i) with h | h
    · have h1 : finRotate (ks i + 1) p.succ = (finRotate (ks i) p).succ :=
        finRotate_succ_of_lt (val_finRotate_of_lt p h).symm
      exact (congrArg (fun p : Fin (ks i + 1) => c.placeLabel ⟨some (Sum.inl i), p⟩) h1).trans
        (c.placeLabel_allPlaces (Sum.inl (Sum.inr ⟨i, finRotate (ks i) p⟩)))
    · have hp : (p : ℕ) + 1 = ks i := by omega
      exact ((congrArg (fun p : Fin (ks i + 1) => c.placeLabel ⟨some (Sum.inl i), p⟩)
        (finRotate_succ_of_eq hp)).trans
          (c.placeLabel_allPlaces (Sum.inr (Sum.inl (some i))))).trans
            (c.region_base.2 i (finRotate (ks i) p) (val_finRotate_of_eq hp)).symm

/-- The place after a base point. -/
theorem placeLabel_next_base (d : Option ι) :
    c.placeLabel (sigmaCongrRight (fun d => finRotate (c.numPlaces d + 1)) ⟨d.map Sum.inl, 0⟩) =
      c.base d := by
  have h0 : ∀ n : ℕ, finRotate (n + 1) 0 = 0 ∨ ∃ q : Fin n, (q : ℕ) = 0 ∧
      finRotate (n + 1) 0 = q.succ
    | 0 => Or.inl rfl
    | n + 1 => Or.inr ⟨0, rfl, finRotate_apply_zero⟩
  rcases d with _ | i
  · rcases h0 k with h | ⟨q, hq, h⟩
    · exact (congrArg (fun p : Fin (k + 1) => c.placeLabel ⟨none, p⟩) h).trans
        (c.placeLabel_allPlaces (Sum.inr (Sum.inl none)))
    · have h1 : q.succ = q.rev.rev.succ := by rw [Fin.rev_rev]
      exact ((congrArg (fun p : Fin (k + 1) => c.placeLabel ⟨none, p⟩) (h.trans h1)).trans
        (c.placeLabel_allPlaces (Sum.inl (Sum.inl q.rev)))).trans
          (c.region_base.1 q.rev (by rw [Fin.val_rev]; omega))
  · rcases h0 (ks i) with h | ⟨q, hq, h⟩
    · exact (congrArg (fun p : Fin (ks i + 1) => c.placeLabel ⟨some (Sum.inl i), p⟩) h).trans
        (c.placeLabel_allPlaces (Sum.inr (Sum.inl (some i))))
    · exact ((congrArg (fun p : Fin (ks i + 1) => c.placeLabel ⟨some (Sum.inl i), p⟩) h).trans
        (c.placeLabel_allPlaces (Sum.inl (Sum.inr ⟨i, q⟩)))).trans (c.region_base.2 i q hq)

/-- The sum over the places of one circle. -/
private theorem sum_fst_eq {A : Type*} [Fintype A] [DecidableEq A] {F : A → Type*}
    [∀ a, Fintype (F a)] (z : (Σ a, F a) → ZMod 2) (a : A) :
    ∑ d with d.1 = a, z d = ∑ p, z ⟨a, p⟩ := by
  rw [Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_eq_single a fun b hb => by simp [hb]]
  simp

private theorem sum_mul_eq_zero {n : ℕ} {u w : Fin n → ZMod 2} (hu : ∀ p, u (finRotate n p) = u p)
    (hw : ∑ p, w p = 0) : ∑ p, u p * w p = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨q⟩⟩
  · simp
  · rw [Finset.sum_congr rfl fun p _ => by
      rw [CombinatorialMapB.eq_of_sameCycle hu (sameCycle_finRotate n p q)], ← Finset.mul_sum, hw,
      mul_zero]

/-- A flow through the places is a cycle of the pairing of the marked points. -/
theorem mem_oneCycles_of_isFlow {z : (Σ d, Fin (c.numPlaces d + 1)) → ZMod 2}
    (hz : IsFlow Sigma.fst c.placePair z) :
    (fun x => z (c.placeOf x)) ∈
      CombinatorialMapB.oneCycles (ZMod 2) (ArcDiagram.rotPerm ι ks k) c.toArcDiagram.pairPerm := by
  have h0 : ∀ d : Option ι, z ⟨d.map Sum.inl, 0⟩ = 0 := fun d =>
    hz.fixed _ (c.placePair_allPlaces (Sum.inr (Sum.inl d)))
  refine CombinatorialMapB.mem_oneCycles c.toArcDiagram.pair_pair c.toArcDiagram.pair_ne
    (fun x => ?_) fun u hu => ?_
  · rw [CharTwo.neg_eq, ← hz.flip (c.placeOf x)]
    exact congrArg z (c.placePair_allPlaces (Sum.inl x)).symm
  · have hn : ∑ q : Fin k, z ⟨none, q.succ⟩ = 0 := by
      have h := (Fin.sum_univ_succ fun p : Fin (k + 1) => z ⟨none, p⟩).symm.trans
        ((sum_fst_eq z none).symm.trans (hz.sum none))
      exact (zero_add _).symm.trans ((congrArg (· + _) (h0 none).symm).trans h)
    have hs : ∀ i, ∑ p : Fin (ks i), z ⟨some (Sum.inl i), p.succ⟩ = 0 := fun i => by
      have h := (Fin.sum_univ_succ fun p : Fin (ks i + 1) => z ⟨some (Sum.inl i), p⟩).symm.trans
        ((sum_fst_eq z (some (Sum.inl i))).symm.trans (hz.sum _))
      exact (zero_add _).symm.trans ((congrArg (· + _) (h0 (some i)).symm).trans h)
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    refine (congrArg₂ (· + ·)
      (sum_mul_eq_zero (fun q => ?_) ((Equiv.sum_comp Fin.revPerm _).trans hn))
      (Finset.sum_eq_zero fun i _ => sum_mul_eq_zero (fun p => hu (Sum.inr ⟨i, p⟩)) (hs i))).trans
        (zero_add 0)
    exact (hu (Sum.inl (finRotate k q))).symm.trans
      (congrArg (fun q => u (Sum.inl q)) ((finRotate k).symm_apply_apply q))

/-- **The places of a record.**  The arcs pair the places, and the regions are labels of the faces
of this pairing, whose flows are all differences of functions on the regions. -/
theorem exists_isLabelling :
    ∃ (α : Perm (Σ d, Fin (c.numPlaces d + 1)))
      (ρ : (Σ d, Fin (c.numPlaces d + 1)) → Fin c.regions),
      IsLabelling Sigma.fst (sigmaCongrRight fun d => finRotate (c.numPlaces d + 1)) α ρ ∧
      (∀ f : Fin c.regions → ZMod 2, (∀ d, f (ρ (α d)) = f (ρ d)) → ∀ d e, f (ρ d) = f (ρ e)) ∧
      (∀ x, α (c.placeOf x) = c.placeOf (c.toArcDiagram.pair x) ∧
        ρ (c.placeOf x) = c.region x) ∧
      (∀ d : Option ι, α ⟨d.map Sum.inl, 0⟩ = ⟨d.map Sum.inl, 0⟩ ∧
        ρ ⟨d.map Sum.inl, 0⟩ = c.base d) ∧
      ∀ l, α ⟨some (Sum.inr l), 0⟩ = ⟨some (Sum.inr l), 1⟩ ∧
        s(ρ ⟨some (Sum.inr l), 0⟩, ρ ⟨some (Sum.inr l), 1⟩) = c.sides l := by
  have h1 : ∀ x, c.placePair (c.placeOf x) = c.placeOf (c.toArcDiagram.pair x) ∧
      c.placeLabel (c.placeOf x) = c.region x := fun x =>
    ⟨c.placePair_allPlaces (Sum.inl x), c.placeLabel_allPlaces (Sum.inl x)⟩
  have h2 : ∀ d : Option ι, c.placePair ⟨d.map Sum.inl, 0⟩ = ⟨d.map Sum.inl, 0⟩ ∧
      c.placeLabel ⟨d.map Sum.inl, 0⟩ = c.base d := fun d =>
    ⟨c.placePair_allPlaces (Sum.inr (Sum.inl d)), c.placeLabel_allPlaces (Sum.inr (Sum.inl d))⟩
  have h3 : ∀ l, c.placePair ⟨some (Sum.inr l), 0⟩ = ⟨some (Sum.inr l), 1⟩ ∧
      s(c.placeLabel ⟨some (Sum.inr l), 0⟩, c.placeLabel ⟨some (Sum.inr l), 1⟩) = c.sides l :=
    fun l => ⟨c.placePair_allPlaces (Sum.inr (Sum.inr (l, 0))),
      (congrArg₂ (fun a b => s(a, b)) (c.placeLabel_allPlaces (Sum.inr (Sum.inr (l, 0))))
        (c.placeLabel_allPlaces (Sum.inr (Sum.inr (l, 1))))).trans (Quot.out_eq (c.sides l))⟩
  refine ⟨c.placePair, c.placeLabel, ⟨fun d => ?_, fun d => ?_, fun z hz => ?_⟩,
    fun f hf d e => ?_, h1, h2, h3⟩
  · obtain ⟨x, rfl⟩ := c.allPlaces.surjective d
    rw [placePair_allPlaces, placePair_allPlaces]
    refine congrArg c.allPlaces ?_
    rcases x with x | d | ⟨l, j⟩
    · exact congrArg Sum.inl (c.toArcDiagram.pair_pair x)
    · rfl
    · exact congrArg (fun j => Sum.inr (Sum.inr (l, j))) (swap_apply_self 0 1 j)
  · obtain ⟨x | d | ⟨l, j⟩, rfl⟩ := c.allPlaces.surjective d
    · rw [placePair_allPlaces]
      exact (c.placeLabel_next (c.toArcDiagram.pair x)).trans
        ((c.region_face x).trans (h1 x).2.symm)
    · rw [placePair_allPlaces]
      exact (c.placeLabel_next_base d).trans (h2 d).2.symm
    · rw [placePair_allPlaces]
      exact congrArg (fun p : Fin 2 => c.placeLabel ⟨some (Sum.inr l), p⟩)
        ((by decide : ∀ j : Fin 2, finRotate 2 (swap 0 1 j) = j) j)
  · obtain ⟨f, hf, hf'⟩ := c.exists_regionPotential (c.mem_oneCycles_of_isFlow hz)
      fun l => z ⟨some (Sum.inr l), 0⟩
    refine ⟨f, fun d => ?_⟩
    obtain ⟨x | d | ⟨l, j⟩, rfl⟩ := c.allPlaces.surjective d
    · exact (congrArg₂ (fun a b => f a + f b) (h1 x).2
        ((congrArg c.placeLabel (h1 x).1).trans (h1 _).2)).trans (hf x)
    · have hd := (h2 d).1
      exact ((congrArg (fun a => f (c.placeLabel ⟨d.map Sum.inl, 0⟩) + f (c.placeLabel a))
        hd).trans (CharTwo.add_self_eq_zero _)).trans (hz.fixed _ hd).symm
    · have hl := hf' l
      rw [← (h3 l).2, sideSum_mk] at hl
      have hz1 := hz.flip ⟨some (Sum.inr l), 0⟩
      rw [(h3 l).1] at hz1
      fin_cases j
      · exact (congrArg (fun a => f (c.placeLabel ⟨some (Sum.inr l), 0⟩) + f (c.placeLabel a))
          (h3 l).1).trans hl
      · have h4 := c.placePair_allPlaces (Sum.inr (Sum.inr (l, 1)))
        exact (congrArg (fun a => f (c.placeLabel ⟨some (Sum.inr l), 1⟩) + f (c.placeLabel a))
          h4).trans ((add_comm _ _).trans (hl.trans hz1.symm))
  · have h := c.connected (fun s => decide (f s = f (c.placeLabel e))) (fun x => by
      rw [← (h1 x).2, ← (h1 (c.toArcDiagram.pair x)).2, ← (h1 x).1, hf]) (fun l => by
      rw [← (h3 l).2, Sym2.map_mk, Sym2.mk_isDiag_iff, ← (h3 l).1, hf]) (c.placeLabel d)
      (c.placeLabel e)
    simpa using h

end BarNatan.PlanarArcCode
