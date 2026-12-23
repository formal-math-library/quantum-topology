/-
Tuples with one point near a flat crossing.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovedCircles
import Canon.Lemmas.FloerAnalysis.GenericCurves.OnePoint

/-!
# Tuples near a flat crossing

Near a flat crossing the circles of each of the two families are one diameter of a disc.  So a tuple
of the torus of a family has at most one point in this disc, and a tuple with one point there stays
in the torus when this point moves along the diameter.

## Main definitions and results

* `FloerAnalysis.GenericCurves.lonePoint φ c d`: the tuples with exactly one point in the closed
  disc of radius one about `c`, near its centre.
* `FloerAnalysis.GenericCurves.one_lt_of_mem_torus`: a tuple of a torus has at most one point near a
  crossing, and this is on the diameter.
* `FloerAnalysis.GenericCurves.moveIn_mem_torus`: moves along the diameter.
-/

open Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ}

/-- The tuples with exactly one point in the closed disc of radius one about `c` in the chart `φ`,
at a distance less than `3 / 4` from the centre. -/
def lonePoint (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (d : ℕ) : Set (SymmetricProductSpace S d) :=
  {s | ∃ p t, points s = p ::ₘ t ∧ p ∈ φ.source ∧ ‖φ p - c‖ < 3 / 4 ∧
    ∀ q ∈ t, q ∈ φ.source → 1 < ‖φ q - c‖}

/-- The tuples with one point in the disc as an intersection. -/
theorem lonePoint_eq : lonePoint φ c d = onePoint φ c 1 d ∩ onePoint φ c (3 / 4) d := by
  ext s
  refine ⟨fun ⟨p, t, h, hp, hpc, ht⟩ => ⟨⟨p, t, h, hp, by linarith, ht⟩, p, t, h, hp, hpc,
    fun q hq hqs => by linarith [ht q hq hqs]⟩, ?_⟩
  rintro ⟨⟨p, t, h, hp, -, ht⟩, p', t', h', hp', hpc', -⟩
  have hmem : p' ∈ p ::ₘ t := by rw [← h, h']; exact Multiset.mem_cons_self _ _
  rcases Multiset.mem_cons.1 hmem with rfl | hmem
  · exact ⟨p', t, h, hp, hpc', ht⟩
  · linarith [ht p' hmem hp']

/-- The tuple with one point in the disc does not change when this point is moved by zero. -/
theorem moveIn_zero {r : ℝ} (s : SymmetricProductSpace S d) : moveIn φ c r 0 s = s := by
  classical
  refine SymmetricProductSpace.ext ?_
  rw [moveIn, points_map]
  conv_rhs => rw [← Multiset.map_id (points s)]
  refine Multiset.map_congr rfl fun q hq => ?_
  rw [shift, id]
  by_cases hqs : q ∈ φ.source
  · rw [if_pos hqs, ite_self, add_zero, φ.left_inv hqs]
  · rw [if_neg hqs]

section Torus

variable {γ : Fin d → Circle → S} {D : Set S} {s : SymmetricProductSpace S d} {p : S}
  {t : Multiset S}

/-- The points of a tuple of the torus are on the circles. -/
theorem mem_circleSet_of_mem_torus (hs : s ∈ torus (range ∘ γ)) (hp : p ∈ points s) :
    p ∈ Manifold3.circleSet γ := by
  obtain ⟨f, hf, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
  exact mem_iUnion.2 ⟨k, hf k⟩

/-- A tuple with one entry split off. -/
theorem points_mk_eq_cons (f : Fin d → S) (k : Fin d) :
    points (SymmetricProductSpace.mk f) = f k ::ₘ (Finset.univ.erase k).val.map f := by
  rw [points_mk, ← Fin.univ_val_map, ← Multiset.map_cons, Finset.erase_val,
    Multiset.cons_erase (Finset.mem_univ k)]

/-- A point of a tuple is an entry, and the other points are the other entries. -/
theorem exists_eq_of_points_mk {f : Fin d → S} (h : points (SymmetricProductSpace.mk f) = p ::ₘ t) :
    ∃ k, f k = p ∧ t = (Finset.univ.erase k).val.map f := by
  have hp : p ∈ points (SymmetricProductSpace.mk f) := by rw [h]; exact Multiset.mem_cons_self _ _
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
  exact ⟨k, rfl, (Multiset.cons_inj_right (f k)).1 (by rw [← h, points_mk_eq_cons f k])⟩

/-- The tuples with one point in a closed set and all others in another closed set are closed. -/
theorem isClosed_setOf_cons {K E : Set S} (hK : IsClosed K) (hE : IsClosed E) :
    IsClosed {s : SymmetricProductSpace S d |
      ∃ p t, points s = p ::ₘ t ∧ p ∈ K ∧ ∀ q ∈ t, q ∈ E} := by
  rw [← isQuotientMap_mk.isClosed_preimage]
  have h1 : SymmetricProductSpace.mk ⁻¹' {s : SymmetricProductSpace S d |
      ∃ p t, points s = p ::ₘ t ∧ p ∈ K ∧ ∀ q ∈ t, q ∈ E} =
      ⋃ k, {f : Fin d → S | f k ∈ K} ∩ ⋂ i, {f : Fin d → S | i ≠ k → f i ∈ E} := by
    ext f
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨p, t, h, hp, ht⟩
      obtain ⟨k, rfl, rfl⟩ := exists_eq_of_points_mk h
      exact ⟨k, hp, fun i hi => ht _ (Multiset.mem_map_of_mem f
        (Finset.mem_def.1 (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)))⟩
    · rintro ⟨k, hk, h⟩
      refine ⟨f k, _, points_mk_eq_cons f k, hk, fun q hq => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hq
      exact h i (Finset.ne_of_mem_erase (Finset.mem_def.2 hi))
  rw [h1]
  refine isClosed_iUnion_of_finite fun k => (hK.preimage (continuous_apply k)).inter
    (isClosed_iInter fun i => ?_)
  by_cases hi : i = k
  · simp [hi]
  · simp only [ne_eq, hi, not_false_eq_true, forall_const]
    exact hE.preimage (continuous_apply i)

variable {w : ℂ} (hc : closedBall c 1 ⊆ φ.target)
  (hw : ∀ z ∈ closedBall c 1, φ.symm z ∈ Manifold3.circleSet γ ↔ ((z - c) * w).im = 0)

include hc hw in
/-- Where the circles of a family are a diameter of a disc, this is a connected part of them. -/
theorem isPreconnected_diameter :
    IsPreconnected (φ.symm '' {z ∈ closedBall c 1 | ((z - c) * w).im = 0}) ∧
      φ.symm '' {z ∈ closedBall c 1 | ((z - c) * w).im = 0} ⊆ Manifold3.circleSet γ := by
  refine ⟨((convex_closedBall c 1).inter (convex_setOf_im_eq_zero c w)).isPreconnected.image _
    (φ.continuousOn_symm.mono fun z hz => hc hz.1), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hw z hz.1).2 hz.2

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- A tuple of the torus has at most one point in a connected part of the circles. -/
theorem notMem_of_mem_torus (hγ : CurveFamily.IsCurveFamily γ)
    (hD : IsPreconnected D) (hDγ : D ⊆ Manifold3.circleSet γ) (hs : s ∈ torus (range ∘ γ))
    (h : points s = p ::ₘ t) (hp : p ∈ D) : ∀ q ∈ t, q ∉ D := by
  obtain ⟨f, hf, rfl⟩ := hs
  obtain ⟨k, rfl, rfl⟩ := exists_eq_of_points_mk h
  intro q hq hqD
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hq
  exact disjoint_left.1 (hγ.disjoint (Finset.ne_of_mem_erase (Finset.mem_def.2 hi))) (hf i)
    (subset_range_of_isPreconnected hγ hD hDγ hp (hf k) hqD)

/-- A tuple of the torus stays there when one of its points moves in a connected part of the
circles. -/
theorem mem_torus_of_cons (hγ : CurveFamily.IsCurveFamily γ)
    (hD : IsPreconnected D) (hDγ : D ⊆ Manifold3.circleSet γ) (hs : s ∈ torus (range ∘ γ))
    (h : points s = p ::ₘ t) (hp : p ∈ D) {s' : SymmetricProductSpace S d} {p' : S}
    (h' : points s' = p' ::ₘ t) (hp' : p' ∈ D) : s' ∈ torus (range ∘ γ) := by
  classical
  obtain ⟨f, hf, rfl⟩ := hs
  obtain ⟨k, rfl, rfl⟩ := exists_eq_of_points_mk h
  refine ⟨Function.update f k p', fun i => ?_, SymmetricProductSpace.ext ?_⟩
  · by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      exact subset_range_of_isPreconnected hγ hD hDγ hp (hf i) hp'
    · rw [Function.update_of_ne hik]
      exact hf i
  · rw [h', points_mk_eq_cons _ k, Function.update_self]
    congr 1
    exact Multiset.map_congr rfl fun i hi =>
      Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.2 hi)) _ _

include hc hw in
/-- Where the circles of a family are a diameter of a disc, a tuple of the torus with a point in the
disc has it on the diameter and has no other point in the disc. -/
theorem one_lt_of_mem_torus (hγ : CurveFamily.IsCurveFamily γ)
    (hs : s ∈ torus (range ∘ γ)) (h : points s = p ::ₘ t) (hp : p ∈ φ.source)
    (hpc : ‖φ p - c‖ ≤ 1) :
    ((φ p - c) * w).im = 0 ∧ ∀ q ∈ t, q ∈ φ.source → 1 < ‖φ q - c‖ := by
  have hmem : ∀ q ∈ points s, q ∈ φ.source → ‖φ q - c‖ ≤ 1 →
      φ q ∈ {z ∈ closedBall c 1 | ((z - c) * w).im = 0} := fun q hq hqs hqc => by
    have h1 : φ q ∈ closedBall c 1 := mem_closedBall_iff_norm.2 hqc
    refine ⟨h1, (hw _ h1).1 ?_⟩
    rw [φ.left_inv hqs]
    exact mem_circleSet_of_mem_torus hs hq
  have hps : p ∈ points s := by rw [h]; exact Multiset.mem_cons_self _ _
  refine ⟨(hmem p hps hp hpc).2, fun q hq hqs => not_le.1 fun hle => ?_⟩
  obtain ⟨hD, hDγ⟩ := isPreconnected_diameter hc hw
  refine notMem_of_mem_torus hγ hD hDγ hs h ⟨φ p, hmem p hps hp hpc, φ.left_inv hp⟩ q hq
    ⟨φ q, hmem q ?_ hqs hle, φ.left_inv hqs⟩
  rw [h]
  exact Multiset.mem_cons_of_mem hq

include hc hw in
/-- Where the circles of a family are a diameter of a disc, a tuple of the torus with one point in
the disc stays in the torus when this point is moved along the diameter. -/
theorem moveIn_mem_torus (hγ : CurveFamily.IsCurveFamily γ)
    (hs : s ∈ torus (range ∘ γ)) (h : points s = p ::ₘ t) (hp : p ∈ φ.source) {r : ℝ} (hr : r ≤ 1)
    (hpc : ‖φ p - c‖ < r) {z : ℂ} (hz : (z * w).im = 0) (hz' : ‖φ p - c + z‖ ≤ 1) :
    moveIn φ c r z s ∈ torus (range ∘ γ) := by
  obtain ⟨h0, ht⟩ := one_lt_of_mem_torus hc hw hγ hs h hp (hpc.le.trans hr)
  obtain ⟨hD, hDγ⟩ := isPreconnected_diameter hc hw
  refine mem_torus_of_cons hγ hD hDγ hs h
    ⟨φ p, ⟨mem_closedBall_iff_norm.2 (hpc.le.trans hr), h0⟩, φ.left_inv hp⟩
    (points_moveIn h hp hpc (fun q hq hqs => hr.trans_lt (ht q hq hqs)) z)
    ⟨φ p + z, ⟨mem_closedBall_iff_norm.2 (by rwa [add_sub_right_comm]), ?_⟩, rfl⟩
  rw [add_sub_right_comm, add_mul, add_im, h0, hz, add_zero]

end Torus

end FloerAnalysis.GenericCurves
