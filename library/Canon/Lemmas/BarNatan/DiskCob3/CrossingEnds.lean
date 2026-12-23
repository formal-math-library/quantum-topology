/-
Which darts the smoothings of a crossing join.
-/
import Canon.BarNatan.PlanarSmoothing
import Canon.Lemmas.BarNatan.DiskCob3.CrossingPicture

/-!
# The strands of the smoothings of a crossing

The two smoothings of a crossing, as curves in the disc, join the darts of the crossing in the same
way as the abstract smoothings `BarNatan.crossingSmoothing`.

## Main results

* `BarNatan.DiskCob3.connectedComponentIn_crossing`: the strand through a dart.
* `BarNatan.DiskCob3.mem_connectedComponentIn_crossing_iff`: which darts are joined.
-/

open Set Metric Topology Real

noncomputable section

namespace BarNatan.DiskCob3

/-- A connected closed set is a component of its union with a disjoint closed set. -/
theorem connectedComponentIn_union_closed {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) (hAc : IsPreconnected A) {x : X}
    (hx : x ∈ A) : connectedComponentIn (A ∪ B) x = A := by
  refine Subset.antisymm ?_ (hAc.subset_connectedComponentIn hx subset_union_left)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn A B hA
    hB (connectedComponentIn_subset _ _) (by rw [hd.inter_eq, inter_empty])).resolve_right
    fun h => disjoint_left.1 hd hx (h (mem_connectedComponentIn (Or.inl hx)))

/-- The number of the arc of a smoothing of a crossing that ends in the dart `p`. -/
def arcNumber (oddOver b : Bool) (p : Fin 4) : Fin 4 :=
  if (p : ℕ) % 2 = (oddOver != b).toNat then p else p + 1

/-- The two arcs of a smoothing of a crossing. -/
theorem curve_crossing (oddOver b : Bool) (q : Fin 4)
    (h : (-1 : ℝ) ^ (q : ℕ) = crossingLevel oddOver b) :
    (crossing oddOver b).curve = turnedArc q ∪ turnedArc (q + 2 : Fin 4) := by
  have hq : ∀ q : Fin 4, ((q + 2 : Fin 4) : ℕ) + 4 * ((q : ℕ) / 2) = q + 2 := by decide
  have h1 : (-1 : ℝ) ^ ((q + 2 : Fin 4) : ℕ) = (-1) ^ (q : ℕ) := by
    have := congrArg ((-1 : ℝ) ^ ·) (hq q)
    simpa [pow_add, pow_mul, show (-1 : ℝ) ^ 4 = 1 by norm_num] using this
  have h2 : (-Complex.I) ^ ((q + 2 : Fin 4) : ℕ) = -(-Complex.I) ^ (q : ℕ) := by
    have := congrArg ((-Complex.I) ^ ·) (hq q)
    simpa [pow_add, pow_mul, show (-Complex.I) ^ 4 = 1 by norm_num [pow_succ]] using this
  ext z
  rw [mem_union, mem_turnedArc, mem_turnedArc, h1, h2, h, neg_mul, Complex.neg_re,
    neg_nonneg, ← and_or_left, ← and_or_left, and_iff_left (le_total _ _)]
  rfl

theorem disjoint_turnedArc_fin (q : Fin 4) :
    Disjoint (turnedArc q) (turnedArc (q + 2 : Fin 4)) := by
  fin_cases q
  exacts [disjoint_turnedArc 0, disjoint_turnedArc 1, (disjoint_turnedArc 0).symm,
    (disjoint_turnedArc 1).symm]

/-- The component of a smoothing of a crossing through the dart `p`. -/
theorem connectedComponentIn_crossing (oddOver b : Bool) (p : Fin 4) :
    connectedComponentIn (crossing oddOver b).curve (Circle.exp (markAngle 4 p)) =
      turnedArc (arcNumber oddOver b p) := by
  have h1 : (-1 : ℝ) ^ (arcNumber oddOver b p : ℕ) = crossingLevel oddOver b := by
    have h : ∀ (oddOver b : Bool) (p : Fin 4), (arcNumber oddOver b p : ℕ) % 2 =
      (oddOver != b).toNat := by decide
    rw [neg_one_pow_eq_pow_mod_two, h]
    cases oddOver <;> cases b <;> simp [crossingLevel]
  have h2 : (Circle.exp (markAngle 4 p) : ℂ) ∈ turnedArc (arcNumber oddOver b p) := by
    unfold arcNumber
    split_ifs
    · exact (isArc_turnedArc p).right_mem
    · have := (isArc_turnedArc (p + 1)).left_mem
      rwa [add_sub_cancel_right] at this
  rw [curve_crossing oddOver b _ h1]
  exact connectedComponentIn_union_closed (isArc_turnedArc _).isClosed
    (isArc_turnedArc _).isClosed (disjoint_turnedArc_fin _) (isArc_turnedArc _).isPreconnected h2

/-- **Which darts are joined**: the smoothings of a crossing join the darts as the abstract
smoothings do. -/
theorem mem_connectedComponentIn_crossing_iff (oddOver b : Bool) (p q : Fin 4) :
    (Circle.exp (markAngle 4 q) : ℂ) ∈
      connectedComponentIn (crossing oddOver b).curve (Circle.exp (markAngle 4 p)) ↔
        q = p ∨ q = (crossingSmoothing oddOver b).pair p := by
  have hinj : ∀ {p q : Fin 4}, (Circle.exp (markAngle 4 p) : ℂ) = Circle.exp (markAngle 4 q) →
      p = q := fun {p q} h => (strictMono_markAngle 4).injective
    (Circle.exp_injOn_Ico (by rw [sub_zero]) (Ioo_subset_Ico_self (markAngle_mem p))
      (Ioo_subset_Ico_self (markAngle_mem q)) (Circle.ext h))
  have key : ∀ (oddOver b : Bool) (p q : Fin 4), q = p ∨ q = (crossingSmoothing oddOver b).pair p ↔
      q = arcNumber oddOver b p - 1 ∨ q = arcNumber oddOver b p := by decide
  rw [connectedComponentIn_crossing, key]
  generalize arcNumber oddOver b p = r
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    have h1 := turnedArc_subset r ⟨h, fun h' => hne (h'.imp hinj hinj)⟩
    rw [mem_ball_zero_iff, Circle.norm_coe] at h1
    exact lt_irrefl _ h1
  · rintro (rfl | rfl)
    exacts [(isArc_turnedArc r).left_mem, (isArc_turnedArc q).right_mem]

end BarNatan.DiskCob3
