import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.CobordismSingularities.Stratum

/-!
# Bordisms of a shorter shape and bordisms without singularities

A bordism of the truncation of a shape, moved off the new hyperplane, is a bordism of the shape;
a bordism with its body coordinates moved is one again; a framed bordism with a label is a
bordism of a shape of length `0`.

## Main results

* `CobordismSingularities.SingularityShape.isTuple_shiftGraphs`: the move off a new hyperplane.
* `CobordismSingularities.SingularityShape.IsTuple.move`: the move of body coordinates.
* `CobordismSingularities.SingularityShape.isTuple_label`: framed bordisms with a label.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

variable {n k l m : ℕ} {K : Fin n → ℕ}

/-- The radial coordinates move by one when a new one is put in front. -/
theorem radialCoord_succ {i : ℕ} (h : i < k) : radialCoord (k + 1) i = radialCoord k i + 1 := by
  unfold radialCoord
  omega

/-- A point of the product with a cone, moved off a new hyperplane. -/
theorem single_add_linkEmb_add_shiftInf {i : ℕ} (h : i < k) (c a : ℝ) (v w : ℕ → ℝ) :
    Pi.single (radialCoord (k + 1) i) a + linkEmb (k + 1) i v + shiftInf c w =
      shiftInf c (Pi.single (radialCoord k i) a + linkEmb k i v + w) := by
  funext p
  rw [radialCoord_succ h, linkEmb_succ h.le]
  cases p with
  | zero => simp [shiftInf, Pi.single_eq_of_ne]
  | succ p =>
    simp only [Pi.add_apply, shiftInf, add_left_inj]
    by_cases hp : p = radialCoord k i
    · subst hp
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne fun e => hp (Nat.succ_injective e)]

/-- A point of the product with a cone, its body coordinates moved. -/
theorem linkEmb_self_single_add_linkEmb_add {i : ℕ} (h : i < k) (a : ℝ) (v w : ℕ → ℝ) :
    linkEmb k k (Pi.single (radialCoord k i) a + linkEmb k i v + w) =
      Pi.single (radialCoord k i) a + linkEmb k i v + linkEmb k k w := by
  rw [linkEmb_add le_rfl, linkEmb_add le_rfl,
    linkEmb_self_single (show radialCoord k i < k by unfold radialCoord; omega),
    linkEmb_linkEmb_self h]

namespace SingularityShape

/-- The product with the cones commutes with the move off a new hyperplane. -/
theorem coneGraph_shift (X : SingularityShape n (k + 1)) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set ((X.truncate k (Nat.le_succ k)).Graph i.succ l)) :
    X.coneGraph i.castSucc j (GraphInf.shift 1 '' G) =
      GraphInf.shift 1 '' (X.truncate k (Nat.le_succ k)).coneGraph i j G := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    refine ⟨(((Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + w.1.1.1, w.1.1.2),
      (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + w.1.2.1, w.1.2.2)), zE.2),
      ⟨w, hw, zE, hE, a, b, ha, rfl, rfl, h3, rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) h4.symm
    · exact (Prod.ext (single_add_linkEmb_add_shiftInf i.isLt 1 a _ _).symm rfl :
        ((_, _) : TotalInf n l) = (_, _)).trans h1.symm
    · exact (Prod.ext (single_add_linkEmb_add_shiftInf i.isLt 0 b _ _).symm rfl :
        ((_, _) : (ℕ → ℝ) × (Fin n → ℝ)) = (_, _)).trans h2.symm
  · rintro ⟨z', ⟨w, hw, zE, hE, a, b, ha, h1, h2, h3, h4⟩, rfl⟩
    refine ⟨_, ⟨w, hw, rfl⟩, zE, hE, a, b, ha, ?_, ?_, h3, h4⟩
    · show ((shiftInf 1 z'.1.1.1, z'.1.1.2) : TotalInf n l) = _
      rw [h1]
      exact Prod.ext (single_add_linkEmb_add_shiftInf i.isLt 1 a _ _).symm rfl
    · show ((shiftInf 0 z'.1.2.1, z'.1.2.2) : (ℕ → ℝ) × (Fin n → ℝ)) = _
      rw [h2]
      exact Prod.ext (single_add_linkEmb_add_shiftInf i.isLt 0 b _ _).symm rfl

/-- A bordism of the truncation, moved off the new hyperplane, with empty new stratum, is a
bordism of the shape. -/
theorem isTuple_shiftGraphs (X : SingularityShape n (k + 1)) (hk : k + 1 ≤ n)
    (hX : ∀ i x, X.IsLink i x)
    (p : (X.truncate k (Nat.le_succ k)).Tuple m K l) :
    X.IsTuple p.1.1 (X.shiftGraphs p.1.2) := by
  have hcast : ∀ (j : Fin (k + 1)) (β : Fin m),
      X.shiftGraphs p.1.2 j.castSucc β = GraphInf.shift 1 '' p.1.2 j β := fun j β => by
    simp only [shiftGraphs, Fin.lastCases_castSucc]
    rfl
  have hlast : ∀ β : Fin m, X.shiftGraphs p.1.2 (Fin.last (k + 1)) β = ∅ := fun β => by
    simp only [shiftGraphs, Fin.lastCases_last]
  refine ⟨fun j => ?_, ⟨fun j β z hz q hq => ?_, fun i j β => ?_⟩, hX, hk⟩
  · induction j using Fin.lastCases with
    | last =>
      rw [show X.shiftGraphs p.1.2 (Fin.last (k + 1)) = fun _ => ∅ from funext hlast]
      exact isStratum_empty _
    | cast j =>
      rw [show X.shiftGraphs p.1.2 j.castSucc = fun β => GraphInf.shift 1 '' p.1.2 j β from
        funext (hcast j)]
      have hj : k + 1 - (j.castSucc : ℕ) = k - (j : ℕ) + 1 := by
        rw [Fin.val_castSucc]
        omega
      rw [hj]
      exact (p.2.1 j).shift
  · induction j using Fin.lastCases with
    | last =>
      rw [hlast] at hz
      exact hz.elim
    | cast j =>
      rw [hcast] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
      cases q with
      | zero => exact absurd (zero_mem_stratumCoords hjk) hq
      | succ q => exact p.2.2.1 j β w hw q fun h => hq ((succ_mem_stratumCoords_iff hjk).2 h)
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z hz => iff_of_false ?_ ?_⟩
      · intro hmem
        have hmem' : z ∈ X.shiftGraphs p.1.2 (Fin.castSucc (j.castLE le_rfl)) β := hmem
        rw [hcast] at hmem'
        obtain ⟨w, -, rfl⟩ := hmem'
        have h0 : radialCoord (k + 1) (Fin.last k : ℕ) = 0 := by simp [radialCoord]
        rw [h0] at hz
        exact lt_irrefl (1 : ℝ) hz
      · rintro ⟨zS, hS, -⟩
        have hS' : zS ∈ X.shiftGraphs p.1.2 (Fin.last (k + 1)) β := hS
        rw [hlast] at hS'
        exact hS'
    | cast i =>
      obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i j β
      refine ⟨ε, hc, hpos, fun z hz => ?_⟩
      have e : X.shiftGraphs p.1.2 i.castSucc.succ β = GraphInf.shift 1 '' p.1.2 i.succ β :=
        hcast i.succ β
      rw [e]
      have e' := X.coneGraph_shift i j (p.1.2 i.succ β)
      refine Iff.trans ?_ (Set.ext_iff.1 e' z).symm
      show z ∈ X.shiftGraphs p.1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)).castSucc β ↔ _
      rw [hcast]
      have hlt : ∀ w : (X.truncate k (Nat.le_succ k)).Graph
            (j.castLE (Nat.succ_le_succ i.isLt.le)) l,
          GraphInf.shift 1 w = z → w.1.1.1 (radialCoord k i) < ε w.1.1.2 := by
        rintro w rfl
        have hz' : shiftInf 1 w.1.1.1 (radialCoord (k + 1) i) < ε w.1.1.2 := hz
        rwa [radialCoord_succ i.isLt] at hz'
      exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, (hε w (hlt w hwz)).1 hw, hwz⟩,
        fun ⟨w, hw, hwz⟩ => ⟨w, (hε w (hlt w hwz)).2 hw, hwz⟩⟩

/-- The product with the cones commutes with the move of body coordinates. -/
theorem coneGraph_move (X : SingularityShape n k) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.Graph i.succ l)) :
    X.coneGraph i j (linkGraph k k '' G) = linkGraph k k '' X.coneGraph i j G := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    refine ⟨(((Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + w.1.1.1, w.1.1.2),
      (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + w.1.2.1, w.1.2.2)), zE.2),
      ⟨w, hw, zE, hE, a, b, ha, rfl, rfl, h3, rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) h4.symm
    · exact (Prod.ext (linkEmb_self_single_add_linkEmb_add i.isLt a _ _) rfl :
        ((_, _) : TotalInf n l) = (_, _)).trans h1.symm
    · exact (Prod.ext (linkEmb_self_single_add_linkEmb_add i.isLt b _ _) rfl :
        ((_, _) : (ℕ → ℝ) × (Fin n → ℝ)) = (_, _)).trans h2.symm
  · rintro ⟨z', ⟨w, hw, zE, hE, a, b, ha, h1, h2, h3, h4⟩, rfl⟩
    refine ⟨_, ⟨w, hw, rfl⟩, zE, hE, a, b, ha, ?_, ?_, h3, h4⟩
    · show ((linkEmb k k z'.1.1.1, z'.1.1.2) : TotalInf n l) = _
      rw [h1]
      exact Prod.ext (linkEmb_self_single_add_linkEmb_add i.isLt a _ _) rfl
    · show ((linkEmb k k z'.1.2.1, z'.1.2.2) : (ℕ → ℝ) × (Fin n → ℝ)) = _
      rw [h2]
      exact Prod.ext (linkEmb_self_single_add_linkEmb_add i.isLt b _ _) rfl

/-- A bordism with its body coordinates moved for a link of codimension `k + 1` is a bordism. -/
theorem IsTuple.move {X : SingularityShape n k} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)} (h : X.IsTuple I G) :
    X.IsTuple I fun j β => linkGraph k k '' G j β := by
  refine ⟨fun j => (h.1 j).move (Nat.sub_le _ _), ⟨fun j β z hz q hq => ?_, fun i j β => ?_⟩,
    h.links, h.length_le⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    exact ⟨linkEmb_mem_stratumCoords hj le_rfl _ (fun p hp => (h.2.1 j β w hw p hp).1) hq,
      linkEmb_mem_stratumCoords hj le_rfl _ (fun p hp => (h.2.1 j β w hw p hp).2) hq⟩
  · obtain ⟨ε, hc, hpos, hε⟩ := h.2.2 i j β
    refine ⟨ε, hc, hpos, fun z hz => ?_⟩
    rw [X.coneGraph_move]
    have hlt : ∀ w : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l,
        linkGraph k k w = z → w.1.1.1 (radialCoord k i) < ε w.1.1.2 := by
      rintro w rfl
      have hr : radialCoord k i < k := by
        unfold radialCoord
        omega
      have hz' : linkEmb k k w.1.1.1 (radialCoord k i) < ε w.1.1.2 := hz
      rwa [← linkCoord_self_of_lt hr, linkEmb_apply_linkCoord le_rfl] at hz'
    exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, (hε w (hlt w hwz)).1 hw, hwz⟩,
      fun ⟨w, hw, hwz⟩ => ⟨w, (hε w (hlt w hwz)).2 hw, hwz⟩⟩

/-- Framed bordisms, every point with the label `x`, are bordisms of a shape of length `0`. -/
theorem isTuple_label (X : SingularityShape n 0) (x : X.Label 0)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m K l) :
    X.IsTuple p.1.1 (Fin.cases
      (fun β => (fun z => ((z.1, ⟨WithTopology.toTopology ⊥ x, z.2.snd⟩) : X.Graph 0 l)) ''
        p.1.2 β) fun j => j.elim0) := by
  refine ⟨fun j => ?_, ⟨fun j β z _ q hq => ?_, fun i => i.elim0⟩, fun i => i.elim0,
    Nat.zero_le n⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact isStratum_label (n := n) (j := 0) x p
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact absurd (Or.inr ⟨Nat.zero_le q, one_dvd _⟩) hq

end SingularityShape

end CobordismSingularities
