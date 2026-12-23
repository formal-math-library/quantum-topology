import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Cones
open scoped Classical

section Cone

variable {N : ℕ} {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
  {lam : EuclideanSpace ℝ (Fin N) → K.space → ℝ}

/-- the barycentric-coordinate property of `lam` on `K` -/
def IsBary (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
    (lam : EuclideanSpace ℝ (Fin N) → K.space → ℝ) : Prop :=
  ∀ s ∈ K.faces, ∀ y : K.space,
    (y : EuclideanSpace ℝ (Fin N)) ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) →
    (∀ p, p ∉ s → lam p y = 0) ∧ (∀ p, 0 ≤ lam p y) ∧ ∑ p ∈ s, lam p y = 1 ∧
      ∑ p ∈ s, lam p y • p = (y : EuclideanSpace ℝ (Fin N))

/-- weights `≥ 0` with sum `1` on a face representing `y` are the coordinates `lam p y` -/
lemma uniq (hB : IsBary K lam) {s : Finset (EuclideanSpace ℝ (Fin N))} (hs : s ∈ K.faces)
    (y : K.space) (w : EuclideanSpace ℝ (Fin N) → ℝ) (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hw2 : ∑ p ∈ s, w p • p = (y : EuclideanSpace ℝ (Fin N))) :
    ∀ p ∈ s, w p = lam p y := by
  have hy : (y : EuclideanSpace ℝ (Fin N)) ∈ convexHull ℝ (s : Set _) := by
    rw [← hw2]
    exact (convex_convexHull ℝ _).sum_mem hw0 hw1 fun p hp => subset_convexHull ℝ _ hp
  obtain ⟨-, -, h1, h2⟩ := hB s hs y hy
  exact (K.indep hs).eq_of_sum_eq_sum_subtype (by rw [hw1, h1]) (by rw [hw2, h2])

lemma vmem (hB : IsBary K lam) {u : Finset (EuclideanSpace ℝ (Fin N))} (hu : u ∈ K.faces)
    {y : K.space} (hy : (y : EuclideanSpace ℝ (Fin N)) ∈ convexHull ℝ (u : Set _))
    {v : EuclideanSpace ℝ (Fin N)} (hv : 0 < lam v y) : v ∈ u := by
  by_contra h
  have := (hB u hu y hy).1 v h
  linarith

lemma le_one (hB : IsBary K lam) (y : K.space) (v : EuclideanSpace ℝ (Fin N)) :
    lam v y ≤ 1 := by
  obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 y.2
  obtain ⟨-, h0, h1, -⟩ := hB u hu y hyu
  by_cases hvu : v ∈ u
  · rw [← h1]
    exact Finset.single_le_sum (fun p _ => h0 p) hvu
  · rw [(hB u hu y hyu).1 v hvu]
    norm_num

lemma eq_v (hB : IsBary K lam) (y : K.space) (v : EuclideanSpace ℝ (Fin N))
    (hv : lam v y = 1) : (y : EuclideanSpace ℝ (Fin N)) = v := by
  obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 y.2
  obtain ⟨-, h0, h1, h2⟩ := hB u hu y hyu
  have hvu : v ∈ u := vmem hB hu hyu (by rw [hv]; norm_num)
  rw [← Finset.add_sum_erase _ _ hvu, hv] at h1
  have hz : ∀ p ∈ u.erase v, lam p y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p _ => h0 p).1 (by linarith)
  rw [← h2, Finset.sum_eq_single_of_mem v hvu, hv, one_smul]
  intro p hp hpv
  rw [hz p (Finset.mem_erase.2 ⟨hpv, hp⟩), zero_smul]

/-- the radial projection of the open star of `v` minus `v` onto the link -/
def piv (lam : EuclideanSpace ℝ (Fin N) → K.space → ℝ) (v : EuclideanSpace ℝ (Fin N))
    (y : K.space) : EuclideanSpace ℝ (Fin N) :=
  (1 - lam v y)⁻¹ • ((y : EuclideanSpace ℝ (Fin N)) - lam v y • v)

lemma projmem (hB : IsBary K lam) {v : EuclideanSpace ℝ (Fin N)} {y : K.space}
    (hv : 0 < lam v y) (hs : 0 < 1 - lam v y) : piv lam v y ∈ (K.link {v}).space := by
  obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 y.2
  obtain ⟨-, h0, h1, h2⟩ := hB u hu y hyu
  have hvu : v ∈ u := vmem hB hu hyu hv
  rw [← Finset.add_sum_erase _ _ hvu] at h1 h2
  have hsum : ∑ p ∈ u.erase v, lam p y = 1 - lam v y := by linarith
  have hne : (u.erase v).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := fun p => lam p y) (by rw [hsum]; exact hs.ne')
  have ht : u.erase v ∈ (K.link {v}).faces := by
    refine ⟨K.down_closed hu (Finset.erase_subset _ _) hne,
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase v u), ?_⟩
    rw [← Finset.insert_eq, Finset.insert_erase hvu]
    exact hu
  refine mem_space_iff.2 ⟨u.erase v, ht, ?_⟩
  have he : piv lam v y = ∑ p ∈ u.erase v, ((1 - lam v y)⁻¹ * lam p y) • p := by
    rw [piv, ← h2, add_sub_cancel_left, Finset.smul_sum]
    simp only [smul_smul]
  rw [he]
  refine (convex_convexHull ℝ _).sum_mem (fun p _ => mul_nonneg (inv_nonneg.2 hs.le) (h0 p))
    ?_ fun p hp => subset_convexHull ℝ _ hp
  rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hs.ne']

/-- the cone of `ψ`: `s y * ψ (π y)` off `v`, and `0` at `v` -/
def Psi (hB : IsBary K lam) (v : EuclideanSpace ℝ (Fin N)) (ψ : (K.link {v}).space → ℂ)
    (y : K.space) : ℂ :=
  if hy : 0 < lam v y ∧ 0 < 1 - lam v y then
    ((1 - lam v y : ℝ) : ℂ) * ψ ⟨piv lam v y, projmem hB hy.1 hy.2⟩
  else 0

lemma norm_Psi_le (hB : IsBary K lam) (v : EuclideanSpace ℝ (Fin N))
    (ψ : (K.link {v}).space → ℂ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ l, ‖ψ l‖ ≤ M) (y : K.space) :
    ‖Psi hB v ψ y‖ ≤ M * |1 - lam v y| := by
  unfold Psi
  split_ifs with hy
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg hM0 (abs_nonneg _)

lemma continuousOn_Psi (hB : IsBary K lam) (hc : ∀ p, Continuous (lam p))
    (v : EuclideanSpace ℝ (Fin N)) (ψ : (K.link {v}).space → ℂ) (hψ : Continuous ψ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ l, ‖ψ l‖ ≤ M) :
    ContinuousOn (Psi hB v ψ) {y | 0 < lam v y} := by
  refine (isOpen_lt continuous_const (hc v)).continuousOn_iff.2 fun y hy => ?_
  by_cases hs : 0 < 1 - lam v y
  · have hU : IsOpen {z : K.space | 0 < lam v z ∧ 0 < 1 - lam v z} :=
      (isOpen_lt continuous_const (hc v)).inter
        (isOpen_lt continuous_const (continuous_const.sub (hc v)))
    refine (ContinuousOn.continuousAt ?_ (hU.mem_nhds ⟨hy, hs⟩))
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Set.domRestrict {z : K.space | 0 < lam v z ∧ 0 < 1 - lam v z} (Psi hB v ψ) =
        fun z : {z : K.space | 0 < lam v z ∧ 0 < 1 - lam v z} =>
          ((1 - lam v z : ℝ) : ℂ) * ψ ⟨piv lam v z, projmem hB z.2.1 z.2.2⟩ :=
      funext fun z => dif_pos z.2
    rw [he]
    have hl : Continuous fun z : {z : K.space | 0 < lam v z ∧ 0 < 1 - lam v z} =>
        lam v (z : K.space) := (hc v).comp continuous_subtype_val
    have hp : Continuous fun z : {z : K.space | 0 < lam v z ∧ 0 < 1 - lam v z} =>
        piv lam v (z : K.space) :=
      ((continuous_const.sub hl).inv₀ fun z => z.2.2.ne').smul
        ((continuous_subtype_val.comp continuous_subtype_val).sub (hl.smul continuous_const))
    exact (Complex.continuous_ofReal.comp (continuous_const.sub hl)).mul
      (hψ.comp (hp.subtype_mk _))
  · have h1 : lam v y = 1 := le_antisymm (le_one hB y v) (by linarith)
    have h0 : Psi hB v ψ y = 0 := dif_neg fun h => hs h.2
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (norm_Psi_le hB v ψ hM0 hM) ?_
    have : Continuous fun z : K.space => M * |1 - lam v z| :=
      continuous_const.mul (continuous_const.sub (hc v)).abs
    simpa [h1] using this.tendsto y

/-- the cone point `(1 - s) v + s l` over a point `l` of the link lies in `|K|`, with
`lam v = 1 - s` and radial projection `l` -/
lemma cone_pt (hB : IsBary K lam) (v : EuclideanSpace ℝ (Fin N)) (l : (K.link {v}).space)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ z : K.space, (z : EuclideanSpace ℝ (Fin N)) = (1 - s) • v + s • (l : EuclideanSpace ℝ (Fin N))
      ∧ lam v z = 1 - s := by
  obtain ⟨t, ht, hlt⟩ := mem_space_iff.1 l.2
  obtain ⟨htK, hdis, hu⟩ := ht
  have hvt : v ∉ t := Finset.disjoint_singleton_left.1 hdis
  rw [← Finset.insert_eq] at hu
  have hz : (1 - s) • v + s • (l : EuclideanSpace ℝ (Fin N)) ∈
      convexHull ℝ ((insert v t : Finset _) : Set (EuclideanSpace ℝ (Fin N))) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_insert_self v t))
      (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert v t)) hlt)
      (by linarith) hs0 (by ring)
  let lK : K.space := ⟨l, mem_space_iff.2 ⟨t, htK, hlt⟩⟩
  obtain ⟨-, h0, h1, h2⟩ := hB t htK lK hlt
  refine ⟨⟨_, mem_space_iff.2 ⟨_, hu, hz⟩⟩, rfl, ?_⟩
  have hw := uniq hB hu ⟨_, mem_space_iff.2 ⟨_, hu, hz⟩⟩
    (fun p => if p = v then 1 - s else s * lam p lK) ?_ ?_ ?_ v (Finset.mem_insert_self v t)
  · simpa using hw.symm
  · intro p _
    split_ifs
    · linarith
    · exact mul_nonneg hs0 (h0 p)
  · rw [Finset.sum_insert hvt, if_pos rfl,
      Finset.sum_congr rfl fun p hp => if_neg (ne_of_mem_of_not_mem hp hvt), ← Finset.mul_sum,
      h1]
    ring
  · rw [Finset.sum_insert hvt, if_pos rfl,
      Finset.sum_congr rfl fun p hp => by rw [if_neg (ne_of_mem_of_not_mem hp hvt)]]
    simp only [← smul_smul, ← Finset.smul_sum, h2]
    rfl

end Cone
end Cones

namespace Cones
theorem coneMap (h : BaryCoord) : ConeMap := by
  intro Y v _ ψ hψ
  obtain ⟨lam, hc, hB⟩ := h Y
  by_cases hne : (Y.pl.complex.link {v}).space.Nonempty
  swap
  · exact ⟨∅, 0, isOpen_empty, continuousOn_empty _, by simp, fun l => absurd ⟨l.1, l.2⟩ hne⟩
  obtain ⟨l0, hl0⟩ := hne
  have hfin : (Y.pl.complex.link {v}).faces.Finite :=
    Y.pl.isCombinatorialManifoldWithBoundary.1.subset fun t ht => ht.1
  have hcpt : IsCompact (Y.pl.complex.link {v}).space :=
    hfin.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have := isCompact_iff_compactSpace.1 hcpt
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
  have hM' : ∀ l, ‖ψ l‖ ≤ M := fun l => hM l (Set.mem_univ l)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' ⟨l0, hl0⟩)
  refine ⟨{y | 0 < lam v y}, Psi hB v ψ, isOpen_lt continuous_const (hc v),
    continuousOn_Psi hB hc v ψ hψ hM0 hM', fun y hy => ?_, fun l s hs0 hs1 => ?_⟩
  · by_cases hs : 0 < 1 - lam v y
    · refine ⟨⟨piv lam v y, projmem hB hy hs⟩, 1 - lam v y, hs.le, by linarith [hy.out], ?_⟩
      simp only [piv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, sub_sub_cancel]
      abel
    · have h1 : lam v y = 1 := le_antisymm (le_one hB y v) (by linarith)
      exact ⟨⟨l0, hl0⟩, 0, le_rfl, one_pos, by simp [eq_v hB y v h1]⟩
  · obtain ⟨z, hz, hlz⟩ := cone_pt hB v l hs0 hs1
    refine ⟨z, show 0 < lam v z by rw [hlz]; linarith, hz, ?_⟩
    rcases hs0.eq_or_lt with rfl | hpos
    · have : Psi hB v ψ z = 0 := dif_neg fun h' => by linarith [h'.2]
      simp [this]
    · have hcond : 0 < lam v z ∧ 0 < 1 - lam v z := ⟨by linarith, by linarith⟩
      have hp : piv lam v z = l := by
        rw [piv, hz, hlz, sub_sub_cancel, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hpos.ne', one_smul]
      have e : (⟨piv lam v z, projmem hB hcond.1 hcond.2⟩ : (Y.pl.complex.link {v}).space) = l :=
        Subtype.ext hp
      simp only [Psi, e, hlz, sub_sub_cancel]
      rw [dif_pos ⟨by linarith, hpos⟩]

end Cones

end DijkgraafWitten
