/-
Piecewise linear homeomorphisms of a simplex extended to space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ShiftMaps
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# From a simplex to space

A piecewise linear homeomorphism of a simplex onto itself extends to space homogeneously about the
centre: a point goes with the scale at which it sees the boundary.  The extension is affine where
the map on the boundary is, for each facet, so it has at most as many more pieces as facets times
pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_homeomorph_extension`.
-/

open Set Bornology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scale of a point seen from the centre of a simplex: one on the boundary. -/
def facetLevel (b : AffineBasis ι ℝ E) (i : ι) : E →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ E 1 - (Fintype.card ι : ℝ) • b.coord i

/-- The value of the level of a facet. -/
theorem facetLevel_apply (b : AffineBasis ι ℝ E) (i : ι) (x : E) :
    facetLevel b i x = 1 - (Fintype.card ι : ℝ) * b.coord i x := by
  simp [facetLevel]

/-- The gauge of a simplex about its centre. -/
def simplexGauge (b : AffineBasis ι ℝ E) (x : E) : ℝ :=
  have := b.nonempty
  Finset.univ.sup' Finset.univ_nonempty fun i => facetLevel b i x

/-- The centre of a simplex. -/
def simplexCentre (b : AffineBasis ι ℝ E) : E :=
  Finset.univ.affineCombination ℝ b fun _ => (Fintype.card ι : ℝ)⁻¹

/-- The coordinates of the centre. -/
theorem coord_simplexCentre (b : AffineBasis ι ℝ E) (i : ι) :
    b.coord i (simplexCentre b) = (Fintype.card ι : ℝ)⁻¹ := by
  have := b.nonempty
  exact b.coord_apply_combination_of_mem (Finset.mem_univ i) (by simp)

/-- The gauge is the largest level. -/
theorem exists_simplexGauge_eq (b : AffineBasis ι ℝ E) (x : E) :
    ∃ i, simplexGauge b x = facetLevel b i x := by
  have := b.nonempty
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => facetLevel b i x
  exact ⟨i, hi⟩

/-- Every level is at most the gauge. -/
theorem facetLevel_le (b : AffineBasis ι ℝ E) (i : ι) (x : E) :
    facetLevel b i x ≤ simplexGauge b x :=
  Finset.le_sup' (fun i => facetLevel b i x) (Finset.mem_univ i)

/-- Levels grow linearly along rays from the centre. -/
theorem facetLevel_ray (b : AffineBasis ι ℝ E) (i : ι) (t : ℝ) (v : E) :
    facetLevel b i (simplexCentre b + t • v) = t * facetLevel b i (simplexCentre b + v) := by
  have := b.nonempty
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h : ∀ w, facetLevel b i (simplexCentre b + w) = (facetLevel b i).linear w := fun w => by
    have h0 : facetLevel b i (simplexCentre b) = 0 := by
      rw [facetLevel_apply, coord_simplexCentre, mul_inv_cancel₀ hc, sub_self]
    rw [add_comm, ← vadd_eq_add, AffineMap.map_vadd, h0, vadd_eq_add, add_zero]
  rw [h, h, map_smul, smul_eq_mul]

/-- The gauge grows linearly along rays from the centre. -/
theorem simplexGauge_ray (b : AffineBasis ι ℝ E) {t : ℝ} (ht : 0 ≤ t) (v : E) :
    simplexGauge b (simplexCentre b + t • v) = t * simplexGauge b (simplexCentre b + v) := by
  obtain ⟨i, hi⟩ := exists_simplexGauge_eq b (simplexCentre b + t • v)
  obtain ⟨j, hj⟩ := exists_simplexGauge_eq b (simplexCentre b + v)
  refine le_antisymm ?_ ?_
  · rw [hi, facetLevel_ray]
    exact mul_le_mul_of_nonneg_left (facetLevel_le b i _) ht
  · rw [hj, ← facetLevel_ray]
    exact facetLevel_le b j _


/-- The simplex is where the gauge is at most one. -/
theorem mem_convexHull_iff (b : AffineBasis ι ℝ E) {x : E} :
    x ∈ convexHull ℝ (range b) ↔ simplexGauge b x ≤ 1 := by
  have := b.nonempty
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [b.convexHull_eq_nonneg_coord, mem_ofPred_eq, simplexGauge, Finset.sup'_le_iff]
  exact forall_congr' fun i => by
    rw [facetLevel_apply]
    simp [hc]

variable [FiniteDimensional ℝ E]

/-- The gauge is continuous. -/
theorem continuous_simplexGauge (b : AffineBasis ι ℝ E) : Continuous (simplexGauge b) := by
  have := b.nonempty
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    (facetLevel b i).continuous_of_finiteDimensional

omit [FiniteDimensional ℝ E] in
/-- The boundary of the simplex is where the gauge is one. -/
theorem mem_frontier_iff (b : AffineBasis ι ℝ E) {x : E} :
    x ∈ frontier (convexHull ℝ (range b)) ↔ simplexGauge b x = 1 := by
  have := b.nonempty
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [frontier, ((finite_range b).isCompact_convexHull ℝ).isClosed.closure_eq, Set.mem_sdiff,
    b.interior_convexHull, mem_convexHull_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hle, hn⟩
    rw [not_forall] at hn
    obtain ⟨i, hi⟩ := hn
    refine le_antisymm hle (le_trans ?_ (facetLevel_le b i x))
    rw [facetLevel_apply]
    nlinarith [not_lt.1 hi]
  · intro h
    obtain ⟨i, hi⟩ := exists_simplexGauge_eq b x
    refine ⟨h.le, fun hall => ?_⟩
    rw [h, facetLevel_apply] at hi
    nlinarith [hall i]

omit [FiniteDimensional ℝ E] in
/-- The ray from the centre through a point meets the boundary. -/
theorem toBoundary_mem_frontier (b : AffineBasis ι ℝ E) {x : E} (hx : 0 < simplexGauge b x) :
    simplexCentre b + (simplexGauge b x)⁻¹ • (x - simplexCentre b) ∈
      frontier (convexHull ℝ (range b)) := by
  rw [mem_frontier_iff, simplexGauge_ray b (inv_nonneg.2 hx.le), add_sub_cancel,
    inv_mul_cancel₀ hx.ne']

/-- **A homeomorphism of a simplex with boundedly many pieces extends to space** with a piece more
for each facet and piece. -/
theorem exists_homeomorph_extension (b : AffineBasis ι ℝ E) {N : ℕ} {f : E → E}
    (hf : ContinuousOn f (convexHull ℝ (range b)))
    (hbij : BijOn f (convexHull ℝ (range b)) (convexHull ℝ (range b)))
    (hfr : BijOn f (frontier (convexHull ℝ (range b))) (frontier (convexHull ℝ (range b))))
    (hN : HasPiecesOn N f (convexHull ℝ (range b))) :
    ∃ g : E ≃ₜ E, HasPieces ((Fintype.card ι + 1) * N) g ∧
      EqOn g f (convexHull ℝ (range b)) := by
  classical
  set D := convexHull ℝ (range b)
  set o := simplexCentre b
  set ν := simplexGauge b
  let π : E → E := fun x => o + (ν x)⁻¹ • (x - o)
  let G : E → E := fun x => o + ν x • (f (π x) - o)
  let g : E → E := fun x => if ν x ≤ 1 then f x else G x
  have hν := continuous_simplexGauge b
  have hπfr : ∀ x, 0 < ν x → π x ∈ frontier D := fun x hx => toBoundary_mem_frontier b hx
  have hDc : IsCompact D := (finite_range b).isCompact_convexHull ℝ
  have hray : ∀ (y : E) (t : ℝ), y ∈ frontier D → 0 ≤ t → ν (o + t • (y - o)) = t := by
    intro y t hy ht
    show simplexGauge b (simplexCentre b + t • (y - o)) = t
    rw [simplexGauge_ray b ht, add_sub_cancel, (mem_frontier_iff b).1 hy, mul_one]
  have hone : ∀ x, ν x = 1 → G x = f x := fun x hx => by simp [G, π, hx]
  have hout : ∀ x, 1 < ν x → g x = G x ∧ ν (g x) = ν x := fun x hx => by
    have h : g x = G x := if_neg (not_le.2 hx)
    exact ⟨h, by rw [h]; exact hray _ _ (hfr.mapsTo (hπfr x (by linarith))) (by linarith)⟩
  have hin : ∀ x, ν x ≤ 1 → g x = f x ∧ ν (g x) ≤ 1 := fun x hx => by
    have h : g x = f x := if_pos hx
    exact ⟨h, h ▸ (mem_convexHull_iff b).1 (hbij.mapsTo ((mem_convexHull_iff b).2 hx))⟩
  have hgc : Continuous g := by
    refine continuous_if_le hν continuous_const (hf.mono fun x hx => (mem_convexHull_iff b).2 hx)
      ?_ fun x hx => (hone x hx).symm
    have hπc : ContinuousOn π {x | 1 ≤ ν x} := by
      refine continuousOn_const.add (ContinuousOn.smul (hν.continuousOn.inv₀ fun x hx => ?_)
        (by fun_prop))
      exact (zero_lt_one.trans_le hx).ne'
    have hmaps : MapsTo π {x | 1 ≤ ν x} D := fun x hx =>
      hDc.isClosed.frontier_subset (hπfr x (zero_lt_one.trans_le hx))
    exact continuousOn_const.add (hν.continuousOn.smul ((hf.comp hπc hmaps).sub continuousOn_const))
  have hgb : Function.Bijective g := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · rcases le_or_gt (ν x) 1 with hx | hx <;> rcases le_or_gt (ν y) 1 with hy | hy
      · rw [(hin x hx).1, (hin y hy).1] at hxy
        exact hbij.injOn ((mem_convexHull_iff b).2 hx) ((mem_convexHull_iff b).2 hy) hxy
      · linarith [(hin x hx).2, hxy ▸ (hout y hy).2]
      · linarith [(hin y hy).2, hxy ▸ (hout x hx).2]
      · have hνxy : ν x = ν y := by rw [← (hout x hx).2, hxy, (hout y hy).2]
        have hx0 : ν x ≠ 0 := by linarith
        rw [(hout x hx).1, (hout y hy).1] at hxy
        have : f (π x) = f (π y) := by
          have := smul_right_injective E hx0 (add_left_cancel (hxy.trans (by rw [hνxy])) :
            ν x • (f (π x) - o) = ν x • (f (π y) - o))
          exact sub_left_injective this
        have := hfr.injOn (hπfr x (by linarith)) (hπfr y (by linarith)) this
        simp only [π, ← hνxy, add_right_inj] at this
        exact sub_left_injective (smul_right_injective E (inv_ne_zero hx0) this)
    · rcases le_or_gt (ν y) 1 with hy | hy
      · obtain ⟨x, hx, rfl⟩ := hbij.surjOn ((mem_convexHull_iff b).2 hy)
        exact ⟨x, (hin x ((mem_convexHull_iff b).1 hx)).1⟩
      · obtain ⟨z, hz, hfz⟩ := hfr.surjOn (hπfr y (by linarith))
        refine ⟨o + ν y • (z - o), ?_⟩
        have h := hray z (ν y) hz (by linarith)
        rw [(hout _ (by rw [h]; exact hy)).1]
        have h0 : ν y ≠ 0 := by linarith
        simp only [G, π, h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h0, one_smul,
          add_sub_cancel, hfz, mul_inv_cancel₀ h0]
  have hproper : IsProperMap g := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hgc, fun K hK => ?_⟩
    obtain ⟨C, hC⟩ := (hK.image hν).bddAbove
    refine (hDc.image (f := fun z => o + max C 1 • (z - o)) (by fun_prop)).of_isClosed_subset
      (hK.isClosed.preimage hgc) fun x hx => ?_
    have hνx : ν x ≤ max C 1 := by
      rcases le_or_gt (ν x) 1 with h | h
      · exact h.trans (le_max_right _ _)
      · rw [← (hout x h).2]
        exact (hC (mem_image_of_mem ν hx)).trans (le_max_left _ _)
    have hpos : (0 : ℝ) < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨o + (max C 1)⁻¹ • (x - o), (mem_convexHull_iff b).2 ?_, ?_⟩
    · rw [simplexGauge_ray b (inv_nonneg.2 hpos.le), add_sub_cancel]
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hνx
    · simp [smul_smul, mul_inv_cancel₀ hpos.ne']
  refine ⟨(Equiv.ofBijective g hgb).toHomeomorphOfContinuousClosed hgc hproper.isClosedMap, ?_,
    fun x hx => (hin x ((mem_convexHull_iff b).1 hx)).1⟩
  obtain ⟨A, hA⟩ := hN
  let B : Option ι × Fin N → E →ᵃ[ℝ] E := fun p => match p.1 with
    | none => A p.2
    | some i => AffineMap.const ℝ E o +
        (A p.2).linear.toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E o) +
        (LinearMap.toSpanSingleton ℝ E (A p.2 o - o)).toAffineMap.comp (facetLevel b i)
  have hcard : Fintype.card (Option ι × Fin N) = (Fintype.card ι + 1) * N := by simp
  refine ⟨fun q => B ((Fintype.equivFinOfCardEq hcard).symm q), fun x _ => ?_⟩
  suffices ∃ p, g x = B p x by
    obtain ⟨p, hp⟩ := this
    exact ⟨Fintype.equivFinOfCardEq hcard p, by simp only [Equiv.symm_apply_apply]; exact hp⟩
  rcases le_or_gt (ν x) 1 with hx | hx
  · obtain ⟨j, hj⟩ := hA x ((mem_convexHull_iff b).2 hx)
    exact ⟨(none, j), by rw [(hin x hx).1, hj]⟩
  · obtain ⟨j, hj⟩ := hA (π x) (hDc.isClosed.frontier_subset (hπfr x (by linarith)))
    obtain ⟨i, hi⟩ := exists_simplexGauge_eq b x
    refine ⟨(some i, j), ?_⟩
    rw [(hout x hx).1]
    simp only [G, hj]
    have hlin : A j (π x) = (ν x)⁻¹ • (A j).linear (x - o) + A j o := by
      simp only [π]
      rw [add_comm o, ← vadd_eq_add, AffineMap.map_vadd, map_smul, vadd_eq_add]
    simp only [B, AffineMap.coe_add, Pi.add_apply, AffineMap.const_apply, AffineMap.comp_apply,
      AffineMap.coe_sub, Pi.sub_apply, AffineMap.id_apply, LinearMap.coe_toAffineMap,
      LinearMap.toSpanSingleton_apply, ← hi]
    rw [hlin, add_sub_assoc, smul_add, smul_smul, mul_inv_cancel₀ (by linarith), one_smul,
      add_assoc]

end LowDimensionalTopology.Tower
