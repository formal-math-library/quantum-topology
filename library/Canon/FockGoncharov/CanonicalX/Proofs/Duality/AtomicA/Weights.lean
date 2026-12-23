import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Band
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IAStates

/-!
# The shear of whole classes of curves

A weight on the strands of a lamination that is constant along the curves and does not depend on
their directions gives multiplicities of the edges. The shear of these multiplicities along a
strand is twice the growth of the height of the strand, the signed weight between the strand and
the place where the strands that turn left and those that turn right separate. The whole classes
of parallel curves that occur in the equality case of the velocity lemma are of this kind.

## Main results

* `shear_edgeTotal_eq_height`: the shear along a strand.
* `edgeTotal_classWeight`: the multiplicities of whole classes.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IA

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ) (W : (E × Bool) × ℕ → ℤ)

/-- The weight is constant along the curves and does not depend on their directions. -/
structure IsCurveWeight : Prop where
  /-- A strand and the next one have one weight. -/
  map_next : ∀ t ∈ l.strands, W (l.next t) = W t
  /-- A strand and the same strand run in the opposite direction have one weight. -/
  map_srev : ∀ t ∈ l.strands, W (srev l t) = W t

/-- The weight of the strands that turn left after `d`. -/
def bundleTotal (d : E × Bool) : ℤ :=
  ∑ j ∈ Finset.range (l.bundle d), W (d, j)

/-- The weight of the strands along an edge. -/
def edgeTotal (e : E) : ℤ :=
  ∑ j ∈ Finset.range (l.width (e, false)), W ((e, false), j)

/-- The signed weight between a strand and the place where the left and the right turns
separate. -/
def height (s : (E × Bool) × ℕ) : ℤ :=
  ∑ j ∈ Finset.range s.2, W (s.1, j) - bundleTotal l W s.1

variable {l W}

/-- The weight along an edge can be read from either end. -/
theorem sum_range_width (hW : IsCurveWeight l W) (d : E × Bool) :
    ∑ j ∈ Finset.range (l.width d), W (d, j) = edgeTotal l W d.1 := by
  rcases d with ⟨e, b⟩
  cases b
  · rfl
  · have hw : l.width (e, true) = l.width (e, false) := width_otherEnd l (e, false)
    unfold edgeTotal
    rw [← Finset.sum_range_reflect _ (l.width (e, false)), hw]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← hW.map_srev ((e, true), j) ((mem_strands l _).2 (by simp only; omega))]
    show W (otherEnd (e, true), l.width (e, true) - 1 - j) = _
    rw [hw]
    rfl

/-- The strands that turn right after `d` are those that turn left after the edge behind. -/
theorem sum_right_turns (hW : IsCurveWeight l W) (d : E × Bool) :
    ∑ j ∈ Finset.range (l.bundle (otherEnd (Γ.right d))), W (d, l.bundle d + j) =
      bundleTotal l W (otherEnd (Γ.right d)) := by
  unfold bundleTotal
  rw [← Finset.sum_range_reflect _ (l.bundle (otherEnd (Γ.right d)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  set i := l.bundle (otherEnd (Γ.right d)) - 1 - j with hi
  have hw : l.width d = l.bundle d + l.bundle (otherEnd (Γ.right d)) := rfl
  have hw' := width_right l d
  have hs : (d, l.bundle d + i) ∈ l.strands := (mem_strands l _).2 (by simp only; omega)
  have h1 : l.next (d, l.bundle d + i) =
      (Γ.right d, l.width (Γ.right d) + (l.bundle d + i) - l.width d) :=
    if_neg (by simp only; omega)
  rw [← hW.map_next _ hs, ← hW.map_srev _ (next_mem_strands l hs), h1]
  unfold srev
  simp only
  congr 2
  omega

/-- The weight along an edge, split at its end. -/
theorem edgeTotal_eq (hW : IsCurveWeight l W) (d : E × Bool) :
    edgeTotal l W d.1 = bundleTotal l W d + bundleTotal l W (otherEnd (Γ.right d)) := by
  rw [← sum_range_width hW d, ← sum_right_turns hW d,
    show l.width d = l.bundle d + l.bundle (otherEnd (Γ.right d)) from rfl, Finset.sum_range_add]
  rfl

/-- The weight along the edge reached by a left turn. -/
theorem edgeTotal_left (hW : IsCurveWeight l W) (d : E × Bool) :
    edgeTotal l W (Γ.left d).1 =
      bundleTotal l W (otherEnd (Γ.left d)) + bundleTotal l W d := by
  rw [show (Γ.left d).1 = (otherEnd (Γ.left d)).1 from rfl, edgeTotal_eq hW,
    right_otherEnd_left, otherEnd_otherEnd_eq]

/-- The weight along the edge reached by a right turn. -/
theorem edgeTotal_right (hW : IsCurveWeight l W) (d : E × Bool) :
    edgeTotal l W (Γ.right d).1 =
      bundleTotal l W (otherEnd (Γ.right d)) + bundleTotal l W (otherEnd (Γ.left d)) := by
  rw [show (Γ.right d).1 = (otherEnd (Γ.right d)).1 from rfl, edgeTotal_eq hW,
    right_otherEnd_right]

/-- The shear of the multiplicities at the edge reached by a left turn. -/
theorem shear_edgeTotal_left (hW : IsCurveWeight l W) (d : E × Bool) :
    shear Γ (edgeTotal l W) (Γ.left d).1 =
      2 * (bundleTotal l W d - bundleTotal l W (Γ.left d)) := by
  have h2 : Γ.rot (Γ.rot (Γ.left d)) = Γ.right d := by rw [rot_left]; rfl
  have h4 : Γ.rot (Γ.rot (otherEnd (Γ.left d))) = Γ.left (Γ.left d) := by
    apply Γ.rot.injective
    rw [rot_left, Γ.rot_rot_rot]
  rw [shear_fst, h4, h2, rot_left, ← right_apply, edgeTotal_right hW d,
    edgeTotal_left hW (Γ.left d), edgeTotal_right hW (Γ.left d), show (otherEnd d).1 = d.1 from rfl,
    edgeTotal_eq hW d]
  have h5 := (edgeTotal_eq hW (Γ.left d)).symm.trans (edgeTotal_left hW d)
  linear_combination h5

/-- The shear of the multiplicities at the edge reached by a right turn. -/
theorem shear_edgeTotal_right (hW : IsCurveWeight l W) (d : E × Bool) :
    shear Γ (edgeTotal l W) (Γ.right d).1 =
      2 * (bundleTotal l W (otherEnd (Γ.left d)) - bundleTotal l W (Γ.right d)) := by
  have h := shear_edgeTotal_left hW (otherEnd (Γ.right (Γ.right d)))
  rw [left_otherEnd_right, show (otherEnd (Γ.right d)).1 = (Γ.right d).1 from rfl] at h
  have h5 := (edgeTotal_eq hW (Γ.right d)).symm.trans (edgeTotal_right hW d)
  linear_combination h + 2 * h5

/-- **The shear of the multiplicities along a strand is twice the growth of the height.** -/
theorem shear_edgeTotal_eq_height (hW : IsCurveWeight l W) {s : (E × Bool) × ℕ}
    (hs : s ∈ l.strands) :
    shear Γ (edgeTotal l W) (l.next s).1.1 = 2 * (height l W (l.next s) - height l W s) := by
  obtain ⟨d, j⟩ := s
  have hj : j < l.width d := (mem_strands l _).1 hs
  have hw : l.width d = l.bundle d + l.bundle (otherEnd (Γ.right d)) := rfl
  by_cases h : j < l.bundle d
  · have h1 : l.next (d, j) = (Γ.left d, j) := if_pos h
    have h2 : ∑ i ∈ Finset.range j, W (Γ.left d, i) = ∑ i ∈ Finset.range j, W (d, i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [← hW.map_next (d, i) ((mem_strands l _).2 (by simp only; omega)),
        show l.next (d, i) = (Γ.left d, i) from if_pos (show i < l.bundle d by omega)]
    rw [h1, shear_edgeTotal_left hW]
    simp only [height, h2]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, j = l.bundle d + k := ⟨j - l.bundle d, by omega⟩
    have hw' := width_right l d
    have hnext : ∀ i < l.bundle (otherEnd (Γ.right d)),
        l.next (d, l.bundle d + i) = (Γ.right d, l.bundle (otherEnd (Γ.left d)) + i) := by
      intro i hi
      refine (if_neg (by simp only; omega)).trans (Prod.ext rfl ?_)
      simp only
      omega
    have hshift : ∀ i < l.bundle (otherEnd (Γ.right d)),
        W (Γ.right d, l.bundle (otherEnd (Γ.left d)) + i) = W (d, l.bundle d + i) := by
      intro i hi
      rw [← hnext i hi, hW.map_next _ ((mem_strands l _).2 (by simp only; omega))]
    have hfirst : ∑ i ∈ Finset.range (l.bundle (otherEnd (Γ.left d))), W (Γ.right d, i) =
        bundleTotal l W (otherEnd (Γ.left d)) := by
      have h1 := (sum_range_width hW (Γ.right d)).trans (edgeTotal_right hW d)
      rw [show l.width (Γ.right d) =
          l.bundle (otherEnd (Γ.left d)) + l.bundle (otherEnd (Γ.right d)) by omega,
        Finset.sum_range_add,
        Finset.sum_congr rfl fun i hi => hshift i (Finset.mem_range.1 hi),
        sum_right_turns hW] at h1
      linarith
    rw [hnext k (by omega), shear_edgeTotal_right hW]
    simp only [height, Finset.sum_range_add,
      Finset.sum_congr rfl fun i (hi : i ∈ Finset.range k) =>
        hshift i (lt_of_lt_of_le (Finset.mem_range.1 hi) (by omega)), hfirst]
    unfold bundleTotal
    ring

/-- Along several steps the shear of the multiplicities telescopes. -/
theorem sum_shear_edgeTotal (hW : IsCurveWeight l W) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands)
    (m : ℕ) : ∑ i ∈ Finset.range m, shear Γ (edgeTotal l W) (l.next^[i + 1] s).1.1 =
      2 * (height l W (l.next^[m] s) - height l W s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply',
      shear_edgeTotal_eq_height hW (iterate_mem_strands l m hs)]
    ring

section Classes

/-- Strands with one closed path have one closed path backwards. -/
theorem route_srev_eq_iff {t u : (E × Bool) × ℕ} (ht : t ∈ l.strands) (hu : u ∈ l.strands) :
    l.route (srev l t) = l.route u ↔ l.route t = l.route (srev l u) := by
  have key : ∀ {a b : (E × Bool) × ℕ}, a ∈ l.strands → b ∈ l.strands →
      l.route a = l.route b → l.route (srev l a) = l.route (srev l b) := by
    intro a b ha hb h
    refine List.rotate_injective 1 ?_
    show (l.route (srev l a)).rotate 1 = (l.route (srev l b)).rotate 1
    rw [route_srev l ha, route_srev l hb, h]
  constructor
  · intro h
    have h1 := key (srev_mem_strands l ht) hu h
    rwa [srev_srev l ht] at h1
  · intro h
    have h1 := key ht (srev_mem_strands l hu) h
    rwa [srev_srev l hu] at h1

/-- Strands are followed by strands with one closed path exactly when they have one closed
path. -/
theorem route_next_eq_iff {t u : (E × Bool) × ℕ} (ht : t ∈ l.strands) (hu : u ∈ l.strands) :
    l.route (l.next t) = l.route (l.next u) ↔ l.route t = l.route u := by
  rw [route_next l ht, route_next l hu]
  exact ⟨fun h => List.rotate_injective 1 h, fun h => by rw [h]⟩

variable (l)

/-- The weight of the whole classes through the strands of `R`. -/
noncomputable def classWeight (R : Finset ((E × Bool) × ℕ)) (t : (E × Bool) × ℕ) : ℤ :=
  ∑ r ∈ R, ∑ i ∈ Finset.range (l.route r).length,
    ((if l.route t = l.route (l.next^[i] r) then 1 else 0) +
      (if l.route t = l.route (srev l (l.next^[i] r)) then 1 else 0))

variable {l}

/-- The sum over one turn round a closed strand can start at the next step. -/
theorem sum_route_length_shift {r : (E × Bool) × ℕ} (hr : r ∈ l.strands)
    (f : (E × Bool) × ℕ → ℤ) :
    ∑ i ∈ Finset.range (l.route r).length, f (l.next^[i + 1] r) =
      ∑ i ∈ Finset.range (l.route r).length, f (l.next^[i] r) := by
  have h := Finset.sum_range_succ' (fun i => f (l.next^[i] r)) (l.route r).length
  rw [Finset.sum_range_succ, (next_iterate_length_route l hr).1] at h
  simpa using h.symm

/-- The weight of whole classes is constant along the curves and in both directions. -/
theorem isCurveWeight_classWeight {R : Finset ((E × Bool) × ℕ)} (hR : R ⊆ l.strands) :
    IsCurveWeight l (classWeight l R) := by
  constructor
  · intro t ht
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hu : ∀ i, l.next^[i] r ∈ l.strands := fun i => iterate_mem_strands l i (hR hr)
    congr 1
    · refine Eq.trans (sum_route_length_shift (hR hr)
        fun u => if l.route (l.next t) = l.route u then 1 else 0).symm ?_
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [Function.iterate_succ_apply', route_next_eq_iff ht (hu i)]
    · refine Eq.trans ?_ (sum_route_length_shift (hR hr)
        fun u => if l.route t = l.route (srev l u) then 1 else 0)
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [← route_next_eq_iff ht (srev_mem_strands l (hu (i + 1))),
        Function.iterate_succ_apply', next_srev_next l (hu i)]
  · intro t ht
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun i _ => ?_
    have hu : l.next^[i] r ∈ l.strands := iterate_mem_strands l i (hR hr)
    rw [add_comm]
    congr 1
    · refine if_congr ?_ rfl rfl
      rw [route_srev_eq_iff ht (srev_mem_strands l hu), srev_srev l hu]
    · exact if_congr (route_srev_eq_iff ht hu) rfl rfl

/-- The strands along one oriented edge with the closed path of a given strand. -/
theorem sum_route_eq {u : (E × Bool) × ℕ} (hu : u ∈ l.strands) (d : E × Bool) :
    ∑ j ∈ Finset.range (l.width d), (if l.route (d, j) = l.route u then (1 : ℤ) else 0) =
      if u.1 = d then (l.mult u : ℤ) else 0 := by
  have h := sum_strands l fun t => if t.1 = d ∧ l.route t = l.route u then (1 : ℤ) else 0
  rw [Finset.sum_eq_single d (fun d' _ hne => by simp [hne]) (by simp)] at h
  simp only [true_and] at h
  rw [← h]
  split_ifs with hud
  · rw [ATropicalPoint.mult, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    by_cases hr : l.route t = l.route u
    · simp [hr, (fst_eq_of_route_eq l ht hu hr).trans hud]
    · simp [hr]
  · refine Finset.sum_eq_zero fun t ht => if_neg ?_
    rintro ⟨h1, h2⟩
    exact hud ((fst_eq_of_route_eq l ht hu h2).symm.trans h1)

/-- **The multiplicities of whole classes of parallel curves.** -/
theorem edgeTotal_classWeight {R : Finset ((E × Bool) × ℕ)} (hR : R ⊆ l.strands) (e : E) :
    edgeTotal l (classWeight l R) e = ∑ r ∈ R, (curveCount l r e : ℤ) := by
  unfold edgeTotal classWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hper, hpos, -⟩ := next_iterate_length_route l (hR hr)
  rw [(curveCount_eq_strandCount l (hR hr)).1, strandCount_mul l hper, Finset.sum_comm,
    Finsupp.smul_apply, strandCount, Finsupp.finsetSum_apply, smul_eq_mul, Nat.cast_mul,
    Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := iterate_mem_strands l i (hR hr)
  rw [Finset.sum_add_distrib, sum_route_eq hu, sum_route_eq (srev_mem_strands l hu),
    mult_srev l hu, mult_iterate l i (hR hr), Finsupp.single_apply]
  generalize l.next^[i] r = u
  obtain ⟨⟨e', b⟩, j⟩ := u
  by_cases he : e' = e
  · subst he
    cases b <;> simp [srev, otherEnd]
  · simp [srev, otherEnd, he]

end Classes

end ConjectureProofs.FGDuality
