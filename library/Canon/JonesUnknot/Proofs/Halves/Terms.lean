/-
The state sum of a disc of a knot diagram as a formal sum of matchings.
-/
import Canon.JonesUnknot.Proofs.Halves.SmoothedRim

/-!
# The terms of a disc

The state sum of a disc is a combination of matchings of the places of its rim.  A new crossing on
the rim replaces each of its terms by two.

* `RefinedNotions.JonesUnknot.Disc.HasTerms`: the terms of the state sum.
* `RefinedNotions.JonesUnknot.Disc.HasTerms.attach`: a new crossing.
* `RefinedNotions.JonesUnknot.Disc.HasTerms.rotate`: a turn of the rim.
-/

namespace RefinedNotions.JonesUnknot

open EndMatching

namespace Disc

variable {R : Type*} [CommRing R] {x : Rˣ} {A : Disc} {r : ℕ} {b : Bool} {ts : List (R × (ℕ → ℕ))}

/-- The state sum of a disc is a combination of matchings of the places of its rim: each term has a
coefficient and the partners of the places. -/
def HasTerms (A : Disc) (x : Rˣ) (ts : List (R × (ℕ → ℕ))) : Prop :=
  (∀ t ∈ ts, IsFree {i | i < A.rim.length} t.2) ∧
    ∀ ⦃X : Type⦄ [DecidableEq X] ⦃φ : ℕ → X⦄ ⦃M : X → X⦄ ⦃F : (X → X) → R⦄, A.HasArcs φ M →
      (∀ N N' : X → X, (∀ z, (∀ d < 4 * A.size, φ d ≠ z) → N z = N' z) → F N = F N') →
      totalWith (-(x : R) - ((x⁻¹ : Rˣ) : R)) F M (A.steps (x : R) φ) =
        (ts.map fun t => t.1 * F (rejoin M (A.outer φ M) t.2)).sum

/-- A term after a smoothing of a new crossing. -/
def smoothedTerm (x : Rˣ) (r : ℕ) (b s : Bool) (t : R × (ℕ → ℕ)) : R × (ℕ → ℕ) :=
  (t.1 * ((if s then (x : R) else 1) *
    (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ closed (extended r t.2) (smoothed b s 0)), attached r b s t.2)

/-- The crossings of a disc with one more crossing. -/
theorem steps_attach {X : Type*} {x : R} (hA : A.IsWellFormed) (φ : ℕ → X) :
    (A.attach r b).steps x φ = A.steps x φ ++
      [((1, renamed φ (smoothed b false A.size)), (x, renamed φ (smoothed b true A.size)))] := by
  simp [steps, Disc.attach, List.zipIdx_append, hA.length_over]

/-- **The terms of a disc with one more crossing.** -/
theorem HasTerms.attach (h : A.HasTerms x ts) (hA : A.IsWellFormed) (hnd : A.rim.Nodup)
    (hr : r < 4) (hrm : r ≤ A.rim.length) (b : Bool) :
    (A.attach r b).HasTerms x
      (ts.flatMap fun t => [smoothedTerm x r b false t, smoothedTerm x r b true t]) := by
  have hlen := length_rim_attach_sub (A := A) (b := b) hr.le hrm
  refine ⟨fun t ht => ?_, fun X _ φ M F hM hF => ?_⟩
  · obtain ⟨t', ht', ht⟩ := List.mem_flatMap.1 ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rw [hlen]
    obtain rfl | rfl := ht
    · exact (isFree_attached (h.1 t' ht') hr.le hrm).1
    · exact (isFree_attached (h.1 t' ht') hr.le hrm).1
  set δ : R := -(x : R) - ((x⁻¹ : Rˣ) : R)
  have hM' := hM.of_attach hr.le hrm
  have hsize : 4 * (A.attach r b).size = 4 * A.size + 4 := rfl
  have hends : ∀ s, ∃ l : List ℕ, l.Perm [0, 1, 2, 3] ∧
      endsOf (renamed φ (smoothed b s A.size)) = l.map fun i => φ (4 * A.size + i) := fun s =>
    ⟨_, perm_endsOf_smoothed b s, by cases b <;> cases s <;> rfl⟩
  have hlt : ∀ s, ∀ z ∈ endsOf (renamed φ (smoothed b s A.size)), ∃ i < 4,
      φ (4 * A.size + i) = z := fun s z hz => by
    obtain ⟨l, hl, e⟩ := hends s
    rw [e] at hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    refine ⟨i, ?_, rfl⟩
    have := hl.mem_iff.1 hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  have hnodup : ∀ s, (endsOf (renamed φ (smoothed b s A.size))).Nodup := fun s => by
    obtain ⟨l, hl, e⟩ := hends s
    rw [e]
    refine List.Nodup.map_on (fun i hi j hj e => ?_) (hl.nodup_iff.2 (by decide))
    have hi := hl.mem_iff.1 hi
    have hj := hl.mem_iff.1 hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    have := hM.injOn _ (by omega) _ (by omega) e
    lia
  rw [steps_attach hA, totalWith_append, h.2 hM' fun N N' hN => ?_]
  · have key : ∀ s, ∀ t ∈ ts,
        closed (rejoin M (A.outer φ M) t.2) (renamed φ (smoothed b s A.size)) =
          closed (extended r t.2) (smoothed b s 0) ∧
        F (glueAll (rejoin M (A.outer φ M) t.2) (renamed φ (smoothed b s A.size))) =
          F (rejoin M ((A.attach r b).outer φ M) (attached r b s t.2)) := fun s t ht => by
      obtain ⟨h1, h2⟩ := rejoin_attach (t := b) (s := s) hA hnd hM hr.le hrm (h.1 t ht)
      exact ⟨h1, hF _ _ h2⟩
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply, totalWith, (key _ t ht).1, (key _ t ht).2, smoothedTerm,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true, if_false,
      Bool.false_eq_true]
    ring
  · have key : ∀ s, closed N (renamed φ (smoothed b s A.size)) =
          closed N' (renamed φ (smoothed b s A.size)) ∧
        F (glueAll N (renamed φ (smoothed b s A.size))) =
          F (glueAll N' (renamed φ (smoothed b s A.size))) := fun s => by
      obtain ⟨h1, h2⟩ := glueAll_congr_of_free (A := {z | ∀ d < 4 * A.size, φ d ≠ z})
        (renamed φ (smoothed b s A.size)) (M' := N) (M := N') hN (hnodup s) fun z hz => by
          obtain ⟨i, hi, rfl⟩ := hlt s z hz
          exact fun d hd e => by
            have := hM.injOn _ (by lia) _ (by lia) e
            lia
      refine ⟨h2, hF _ _ fun z hz => h1 z ⟨fun d hd => hz d (by lia), fun hz' => ?_⟩⟩
      obtain ⟨i, hi, e⟩ := hlt s z hz'
      exact hz _ (by lia) e
    simp only [totalWith, (key false).1, (key false).2, (key true).1, (key true).2]

/-- The partners of the `m` places of a rim, when it is read from the place `p`. -/
def turnedPartner (m p : ℕ) (κ : ℕ → ℕ) (i : ℕ) : ℕ := (κ ((i + p) % m) + (m - p)) % m

/-- A turned list, matched in the same way. -/
theorem rejoin_turnedPartner {X : Type*} [DecidableEq X] {M : X → X} {l : List X} (hl : l.Nodup)
    {p : ℕ} (hp : p < l.length) {κ : ℕ → ℕ} (hκ : ∀ i < l.length, κ i < l.length) :
    rejoin M (l.rotate p) (turnedPartner l.length p κ) = rejoin M l κ := by
  set m := l.length with hm
  have hmod : ∀ j < m, ((j + (m - p)) % m + p) % m = j := fun j hj => by
    rw [Nat.mod_add_mod, show j + (m - p) + p = j + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  have hget : ∀ j (hj : j < m), (l.rotate p)[(j + (m - p)) % m]'(by
      rw [List.length_rotate]
      exact Nat.mod_lt _ (by lia)) = l[j] := fun j hj => by
    rw [List.getElem_rotate]
    simp only [← hm, hmod j hj]
  funext z
  by_cases hz : z ∈ l
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hz
    have hi : (j + (m - p)) % m < m := Nat.mod_lt _ (by omega)
    have hturn : turnedPartner m p κ ((j + (m - p)) % m) = (κ j + (m - p)) % m := by
      rw [turnedPartner, hmod j hj]
    rw [rejoin_getElem hl hj (hκ j hj), ← hget j hj,
      rejoin_getElem (List.nodup_rotate.2 hl) (by rw [List.length_rotate]; exact hi)
        (by rw [List.length_rotate, hturn]; exact Nat.mod_lt _ (by lia))]
    simp only [hturn]
    exact hget _ (hκ j hj)
  · rw [rejoin_of_notMem hz, rejoin_of_notMem (mt List.mem_rotate.1 hz)]

/-- The places are matched from wherever the rim is read. -/
theorem _root_.RefinedNotions.EndMatching.IsFree.turnedPartner {m p : ℕ} {κ : ℕ → ℕ}
    (h : IsFree {i | i < m} κ) (hp : p < m) : IsFree {i | i < m} (turnedPartner m p κ) := by
  have hlt : ∀ i, i % m < m := fun i => Nat.mod_lt i (by lia)
  have h1 : ∀ j < m, ((j + (m - p)) % m + p) % m = j := fun j hj => by
    rw [Nat.mod_add_mod, show j + (m - p) + p = j + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  have h2 : ∀ i < m, ((i + p) % m + (m - p)) % m = i := fun i hi => by
    rw [Nat.mod_add_mod, show i + p + (m - p) = i + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  refine ⟨fun i _ => hlt _, fun i hi e => h.ne _ (hlt (i + p)) ?_, fun i hi => ?_⟩
  · have h3 := h1 _ (h.mem _ (hlt (i + p)))
    rw [← h3]
    exact congrArg (fun k => (k + p) % m) e
  · rw [Disc.turnedPartner, Disc.turnedPartner, h1 _ (h.mem _ (hlt (i + p))),
      h.inv _ (hlt (i + p)), h2 i hi]

/-- **The terms of a disc whose rim is turned.** -/
theorem HasTerms.rotate (h : A.HasTerms x ts) (hA : A.IsWellFormed) (hnd : A.rim.Nodup) {p : ℕ}
    (hp : p < A.rim.length) :
    (A.rotate p).HasTerms x (ts.map fun t => (t.1, turnedPartner A.rim.length p t.2)) := by
  have hlen : (A.rotate p).rim.length = A.rim.length := List.length_rotate _ _
  refine ⟨fun t ht => ?_, fun X _ φ M F hM hF => ?_⟩
  · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht
    rw [hlen]
    exact (h.1 t ht').turnedPartner hp
  · have hM' : A.HasArcs φ M := ⟨hM.injOn, hM.edge, fun d hd => hM.rim d (List.mem_rotate.2 hd)⟩
    have hlen' : (A.outer φ M).length = A.rim.length := by simp [outer]
    have hout : (A.rotate p).outer φ M = (A.outer φ M).rotate p := List.map_rotate _ _ _
    refine (h.2 hM' hF).trans ?_
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply]
    rw [hout, ← hlen', rejoin_turnedPartner (hM'.nodup_outer hA hnd) (by lia)
      (hlen' ▸ (h.1 t ht).mem)]

end Disc

end RefinedNotions.JonesUnknot
