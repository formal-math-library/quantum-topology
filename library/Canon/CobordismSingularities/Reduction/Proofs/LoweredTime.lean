import Canon.CobordismSingularities.Reduction.Proofs.Translation
import Canon.Lemmas.CobordismSingularities.RadialTime

/-!
# The time of a bordism of the shorter datum

A bordism with empty stratum of the greatest codimension becomes one of the shorter datum.  If its
time grows with a radial coordinate, then so does that of the new bordism.

## Main results

* `CobordismSingularities.Reduction.hasRadialTime_lowerTuple`: the statement.
-/

open Bundle HigherBord
open CobordismSingularities.Collar (bulkBody bulkCoord)

noncomputable section

namespace CobordismSingularities.Reduction

variable {n k l m : ℕ}

/-- The radial coordinates of smaller codimension stay. -/
theorem lowerTriple_radialCoord {X F : Type} {E : X → Type} {d : ℕ} {i : ℕ} (hi : i < k) (a : ℝ)
    (z : GraphInf F E d l) :
    (lowerTriple k a z).1.1.1 (radialCoord k i) = z.1.1.1 (radialCoord (k + 1) i) ∧
      (lowerTriple k a z).1.2.1 (radialCoord k i) = z.1.2.1 (radialCoord (k + 1) i) := by
  have h : ∀ (c : ℝ) (v : ℕ → ℝ), topTail k c v (radialCoord k i) = v (radialCoord (k + 1) i) :=
    fun c v => by
      show enumShift (bulkCoord k) c v (radialCoord k i + 1) = _
      rw [← radialCoord_succ hi, enumShift_apply_of_notMem (radialCoord_ne_bulkCoord hi)]
  refine ⟨?_, h 0 _⟩
  show (Pi.single (bulkBody k 0) a + topTail k 1 z.1.1.1 : ℕ → ℝ) (radialCoord k i) = _
  rw [Pi.add_apply, Pi.single_eq_of_ne (radialCoord_ne_bulkBody hi 0).symm, zero_add, h]

/-- Lowering commutes with the products with cones. -/
theorem coneGraph_lowerTriple (X : SingularityShape n (k + 1)) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (a : ℝ) (G : Set (X.Graph (i.castLE (Nat.le_succ k)).succ l)) :
    (X.truncate k (Nat.le_succ k)).coneGraph i j (lowerTriple k a '' G) =
      lowerTriple k a '' X.coneGraph (i.castLE (Nat.le_succ k)) j G :=
  (congrArg ((X.truncate k (Nat.le_succ k)).coneGraph i j)
    (image_translate_topRetract a G).symm).trans ((coneGraph_translate _ i j _ a _).trans
      ((congrArg (translateTriple (bulkBody k 0) (fun _ => 1) a '' ·)
        (coneGraph_topRetract X i j G)).trans (image_translate_topRetract a _)))

/-- Lowering takes a shifted graph of points and vectors zero to this graph. -/
theorem image_lowerTriple_shift {X F : Type} {E : X → Type} {d : ℕ} (a : ℝ)
    {G : Set (GraphInf F E d l)} (hG : ∀ z ∈ G, z.1.1.1 = 0 ∧ z.1.2.1 = 0) :
    lowerTriple k (-a) '' (GraphInf.shift a '' G) = G := by
  have h : ∀ b : ℝ, enumShift (bulkBody k) b 0 = Pi.single (bulkBody k 0) b := fun b => by
    have he := (strictMono_bulkBody k).injective
    funext p
    by_cases hp : ∃ q, bulkBody k q = p
    · obtain ⟨q, rfl⟩ := hp
      cases q with
      | zero => rw [enumShift_apply_zero he, Pi.single_eq_same]
      | succ q =>
        rw [enumShift_apply_succ he, Pi.single_eq_of_ne (he.ne q.succ_ne_zero)]
        rfl
    · rw [not_exists] at hp
      rw [enumShift_apply_of_notMem hp, Pi.single_eq_of_ne (Ne.symm (hp 0))]
      rfl
  rw [Set.image_image]
  refine (Set.image_congr fun z hz => ?_).trans (Set.image_id _)
  obtain ⟨h₁, h₂⟩ := hG z hz
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
  · show (Pi.single (bulkBody k 0) (-a) + topTail k 1 (shiftInf a z.1.1.1) : ℕ → ℝ) = z.1.1.1
    rw [topTail_shiftInf, h₁, h, ← Pi.single_add, neg_add_cancel, Pi.single_zero]
  · show topTail k 0 (shiftInf 0 z.1.2.1) = z.1.2.1
    rw [topTail_shiftInf, h₂, h, Pi.single_zero]

variable {K : Fin n → ℕ} {X : SingularityDatum n (k + 1)} {p : X.toShape.Tuple m K 0}

/-- Lowering keeps the products with cones where a radial coordinate is less than a constant. -/
theorem mem_lowerTuple_iff_coneGraph (hp : TopEmpty p) (a : ℝ) {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {β : Fin m} {ε : ℝ}
    (h : ∀ z : X.toShape.Graph (j.castLE (Nat.succ_le_succ i.castSucc.isLt.le)) 0,
      z.1.1.1 (radialCoord (k + 1) i.castSucc) < ε →
        (z ∈ p.1.2 (j.castLE (Nat.succ_le_succ i.castSucc.isLt.le)) β ↔
          z ∈ X.toShape.coneGraph i.castSucc j (p.1.2 i.castSucc.succ β)))
    {z : X.below.toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0}
    (hz : z.1.1.1 (radialCoord k i) < ε) :
    z ∈ (lowerTuple hp a).1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β ↔
      z ∈ X.below.toShape.coneGraph i j ((lowerTuple hp a).1.2 i.succ β) := by
  refine Iff.trans ?_ (Set.ext_iff.1 (coneGraph_lowerTriple X.toShape i j a _).symm z)
  exact mem_image_iff_of_small (fun y => y.1.1.1 (radialCoord (k + 1) (i : ℕ)))
    (fun y => y.1.1.1 (radialCoord k (i : ℕ))) (fun _ => ε) (fun _ => ε)
    (fun y => (lowerTriple_radialCoord i.isLt a y).1) (fun _ => rfl) h hz

/-- **The time of the lowered bordism grows with a radial coordinate.** -/
theorem hasRadialTime_lowerTuple (hp : TopEmpty p) (a : ℝ) {i : Fin k} {e : Fin n}
    (h : p.HasRadialTime i.castSucc e) : (lowerTuple hp a).HasRadialTime i e where
  span := h.span
  outer := h.outer
  top j hj β := by
    show lowerTriple k a '' p.1.2 (upIndex j) β = ∅
    rw [h.top (upIndex j) hj β, Set.image_empty]
  cones a' j := by
    obtain ⟨ε, hε, h'⟩ := h.cones a'.castSucc j
    exact ⟨ε, hε, fun β z hz => mem_lowerTuple_iff_coneGraph hp a (h' β) hz⟩
  lower d hd a' j β z hz := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact h.lower d hd a' (upIndex j) β y hy
  half_le j β z hz := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact h.half_le (upIndex j) β y hy
  near := by
    obtain ⟨δ, hδ, h'⟩ := h.near
    refine ⟨δ, hδ, fun j β z hz ht hr => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hz
    rw [(lowerTriple_radialCoord i.isLt a y).1] at hr
    obtain ⟨τ, hτ, hv⟩ := h' (upIndex j) β y hy ht hr
    refine ⟨τ, hτ, fun r w => ?_⟩
    obtain ⟨z', hz', h₁, h₂, h₃, h₄⟩ := hv r w
    refine ⟨lowerTriple k a z', ⟨z', hz', rfl⟩, ?_, ?_, h₃, h₄⟩
    · show (Pi.single (bulkBody k 0) a + topTail k 1 z'.1.1.1, z'.1.1.2) = _
      rw [h₁]
      rfl
    · exact (lowerTriple_radialCoord i.isLt a z').2.trans h₂
  regular j β z hz ht w := by
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨z', hz', h₁, h₂⟩ := h.regular (upIndex j) β y hy ht w
    refine ⟨lowerTriple k a z', ⟨z', hz', rfl⟩, ?_, h₂⟩
    show (Pi.single (bulkBody k 0) a + topTail k 1 z'.1.1.1, z'.1.1.2) = _
    rw [h₁]
    rfl

end CobordismSingularities.Reduction
