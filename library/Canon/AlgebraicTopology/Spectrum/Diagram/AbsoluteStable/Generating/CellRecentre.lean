import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.SmashShift

open Set Metric Topology

noncomputable section

namespace CWRecentre

section Recentre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `x ↦ x + max 0 (1 - ‖x‖) • q`: it moves the centre `0` of the unit ball to `q` and
fixes every point of norm `≥ 1`. For `‖q‖ < 1` it is a homeomorphism (`recentre`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6
(p. 13), where cells are reparametrized.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def recentreFun (q x : E) : E := x + max 0 (1 - ‖x‖) • q

/-- The re-centring map sends `0` to `q`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem recentreFun_zero (q : E) : recentreFun q 0 = q := by
  simp [recentreFun]

/-- The re-centring map fixes every point of norm `≥ 1`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem recentreFun_of_one_le (q : E) {x : E} (hx : 1 ≤ ‖x‖) : recentreFun q x = x := by
  simp [recentreFun, max_eq_left (sub_nonpos.2 hx)]

/-- The re-centring map is continuous.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_recentreFun (q : E) : Continuous (recentreFun q) :=
  continuous_id.add ((continuous_const.max (continuous_const.sub continuous_norm)).smul
    continuous_const)

/-- For `‖q‖ < 1` the re-centring map sends the open unit ball into itself.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_recentreFun_lt {q x : E} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    ‖recentreFun q x‖ < 1 := by
  have hc : max 0 (1 - ‖x‖) = 1 - ‖x‖ := max_eq_right (by linarith)
  unfold recentreFun
  rw [hc]
  calc ‖x + (1 - ‖x‖) • q‖ ≤ ‖x‖ + (1 - ‖x‖) * ‖q‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    _ < 1 := by nlinarith [norm_nonneg q]

/-- For `‖q‖ < 1` the re-centring map is injective: `x - y = (b - a) • q` with
`|b - a| ≤ ‖x - y‖` forces `x = y`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem recentreFun_injective {q : E} (hq : ‖q‖ < 1) : Function.Injective (recentreFun q) := by
  intro x y hxy
  have hsub : x - y = max 0 (1 - ‖y‖) • q - max 0 (1 - ‖x‖) • q :=
    sub_eq_sub_iff_add_eq_add.2 (hxy.trans (add_comm _ _))
  have hab : |max 0 (1 - ‖y‖) - max 0 (1 - ‖x‖)| ≤ ‖x - y‖ := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - ‖y‖ - (1 - ‖x‖) = ‖x‖ - ‖y‖ by ring]
    exact abs_norm_sub_norm_le x y
  have hle : ‖x - y‖ ≤ ‖x - y‖ * ‖q‖ := by
    calc ‖x - y‖ = |max 0 (1 - ‖y‖) - max 0 (1 - ‖x‖)| * ‖q‖ := by
          rw [hsub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ * ‖q‖ := mul_le_mul_of_nonneg_right hab (norm_nonneg q)
  have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y), norm_nonneg q]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- The re-centring map is surjective (for every `q`): a point `y` of the open ball is reached
from `y - (1 - t) • q`, where `t ∈ [0, 1]` solves `‖y - (1 - t) • q‖ = t` (intermediate
values).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem recentreFun_surjective (q : E) :
    Function.Surjective (recentreFun q) := by
  intro y
  by_cases hy : 1 ≤ ‖y‖
  · exact ⟨y, recentreFun_of_one_le q hy⟩
  have hy' : ‖y‖ < 1 := not_le.1 hy
  have hg : ContinuousOn (fun t : ℝ => ‖y - (1 - t) • q‖ - t) (Icc 0 1) :=
    (((continuous_const.sub ((continuous_const.sub continuous_id).smul continuous_const)).norm).sub
      continuous_id).continuousOn
  have h0 : (0 : ℝ) ∈ Icc (‖y - ((1 : ℝ) - 1) • q‖ - 1) (‖y - ((1 : ℝ) - 0) • q‖ - 0) := by
    constructor
    · rw [sub_self, zero_smul, sub_zero]
      linarith
    · have h1 : ‖y - ((1 : ℝ) - 0) • q‖ - 0 = ‖y - q‖ := by simp
      rw [h1]
      exact norm_nonneg _
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hg h0
  have hn : ‖y - (1 - t) • q‖ = t := by
    simp only at hgt
    linarith
  refine ⟨y - (1 - t) • q, ?_⟩
  unfold recentreFun
  rw [hn, max_eq_right (by linarith [ht.2])]
  exact sub_add_cancel _ _

/-- For `‖q‖ < 1` the re-centring map is proper: the preimage of a bounded set is bounded.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isProperMap_recentreFun [ProperSpace E] {q : E} (hq : ‖q‖ < 1) :
    IsProperMap (recentreFun q) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_recentreFun q, fun K hK => ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : E) (r + 1)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_recentreFun q)) fun x hx => ?_
  have hxr : ‖recentreFun q x‖ ≤ r := mem_closedBall_zero_iff.1 (hr hx)
  have hc : max 0 (1 - ‖x‖) ≤ 1 := max_le zero_le_one (by linarith [norm_nonneg x])
  have hc0 : 0 ≤ max 0 (1 - ‖x‖) := le_max_left _ _
  rw [mem_closedBall_zero_iff]
  have hx' : x = recentreFun q x - max 0 (1 - ‖x‖) • q := by
    unfold recentreFun
    exact (add_sub_cancel_right _ _).symm
  calc ‖x‖ = ‖recentreFun q x - max 0 (1 - ‖x‖) • q‖ := congrArg norm hx'
    _ ≤ ‖recentreFun q x‖ + max 0 (1 - ‖x‖) * ‖q‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hc0]
    _ ≤ r + 1 := by nlinarith [norm_nonneg q]

/-- The re-centring homeomorphism `x ↦ x + max 0 (1 - ‖x‖) • q` of a finite-dimensional normed
space, for `‖q‖ < 1`: it fixes the complement of the open unit ball pointwise and sends `0` to
`q`; that it maps the open unit ball onto itself is shown for the sup norm on `ℝⁿ`, the space of
the cells (`image_ball`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def recentre [ProperSpace E] (q : E) (hq : ‖q‖ < 1) : E ≃ₜ E :=
  (Equiv.ofBijective _ ⟨recentreFun_injective hq, recentreFun_surjective q⟩)
    |>.toHomeomorphOfContinuousClosed (continuous_recentreFun q)
      (isProperMap_recentreFun hq).isClosedMap

/-- The re-centring homeomorphism is the re-centring map.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem recentre_apply [ProperSpace E] (q : E) (hq : ‖q‖ < 1) (x : E) :
    recentre q hq x = recentreFun q x := rfl

end Recentre

section Ball

variable {n : ℕ} (h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))

/-- A homeomorphism of `ℝⁿ` (sup norm) that fixes every point of norm `≥ 1` and maps the open
unit ball into itself maps the open unit ball onto itself.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem image_ball (hfix : ∀ x, 1 ≤ ‖x‖ → h x = x) (hball : ∀ x, ‖x‖ < 1 → ‖h x‖ < 1) :
    h '' ball 0 1 = ball 0 1 := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 (hball x (mem_ball_zero_iff.1 hx))
  · refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
    rw [mem_ball_zero_iff]
    by_contra hc
    have := hfix _ (not_lt.1 hc)
    rw [h.apply_symm_apply] at this
    rw [mem_ball_zero_iff, this] at hy
    linarith

/-- Such a homeomorphism has the open unit ball as the preimage of the open unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem preimage_ball (hfix : ∀ x, 1 ≤ ‖x‖ → h x = x) (hball : ∀ x, ‖x‖ < 1 → ‖h x‖ < 1) :
    h ⁻¹' ball 0 1 = ball 0 1 := by
  ext x
  simp only [mem_preimage, mem_ball_zero_iff]
  refine ⟨fun hx => ?_, hball x⟩
  by_contra hc
  rw [hfix x (not_lt.1 hc)] at hx
  exact hc hx

/-- Such a homeomorphism maps the closed unit ball onto itself.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem image_closedBall (hfix : ∀ x, 1 ≤ ‖x‖ → h x = x)
    (hball : ∀ x, ‖x‖ < 1 → ‖h x‖ < 1) : h '' closedBall 0 1 = closedBall 0 1 := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    rcases lt_or_ge ‖x‖ 1 with hlt | hge
    · exact ball_subset_closedBall (mem_ball_zero_iff.2 (hball x hlt))
    · rwa [hfix x hge]
  · rcases lt_or_ge ‖y‖ 1 with hlt | hge
    · have hy' : y ∈ h '' ball 0 1 := by
        rw [image_ball h hfix hball]
        exact mem_ball_zero_iff.2 hlt
      obtain ⟨x, hx, rfl⟩ := hy'
      exact ⟨x, ball_subset_closedBall hx, rfl⟩
    · exact ⟨y, hy, hfix y hge⟩

end Ball

section Reparam

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]
  (h : ∀ n, RelCWComplex.cell C n → (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
  (hfix : ∀ n i x, 1 ≤ ‖x‖ → h n i x = x) (hball : ∀ n i x, ‖x‖ < 1 → ‖h n i x‖ < 1)

/-- The characteristic map of the cell `i` composed with the homeomorphism `h n i` of its ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def reparamMap (n : ℕ) (i : RelCWComplex.cell C n) : PartialEquiv (Fin n → ℝ) X :=
  (h n i).toEquiv.toPartialEquiv.trans (RelCWComplex.map n i)

/-- The re-parametrised characteristic map is the old one after `h n i`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem reparamMap_apply (n : ℕ) (i : RelCWComplex.cell C n) (x : Fin n → ℝ) :
    reparamMap h n i x = RelCWComplex.map n i (h n i x) := rfl

include hfix hball in
/-- The re-parametrised open cell is the old open cell.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem reparamMap_image_ball (n : ℕ) (i : RelCWComplex.cell C n) :
    reparamMap h n i '' ball 0 1 = RelCWComplex.map n i '' ball 0 1 := by
  show (RelCWComplex.map n i ∘ h n i) '' ball 0 1 = _
  rw [image_comp, image_ball (h n i) (hfix n i) (hball n i)]

include hfix hball in
/-- The re-parametrised closed cell is the old closed cell.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem reparamMap_image_closedBall (n : ℕ) (i : RelCWComplex.cell C n) :
    reparamMap h n i '' closedBall 0 1 = RelCWComplex.map n i '' closedBall 0 1 := by
  show (RelCWComplex.map n i ∘ h n i) '' closedBall 0 1 = _
  rw [image_comp, image_closedBall (h n i) (hfix n i) (hball n i)]

/-- The CW structure on `C` with the same cells, each characteristic map composed with a
homeomorphism of its ball that fixes the boundary sphere and maps the open ball into itself.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6
(p. 13), where cells are reparametrized.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
@[instance_reducible]
def reparam : CWComplex C where
  cell := RelCWComplex.cell C
  map := reparamMap h
  source_eq n i := by
    rw [reparamMap, PartialEquiv.trans_source, RelCWComplex.source_eq,
      Equiv.toPartialEquiv_source, univ_inter]
    exact preimage_ball (h n i) (hfix n i) (hball n i)
  continuousOn n i := by
    refine (RelCWComplex.continuousOn n i).comp (h n i).continuous.continuousOn fun x hx => ?_
    rw [← image_closedBall (h n i) (hfix n i) (hball n i)]
    exact mem_image_of_mem _ hx
  continuousOn_symm n i := by
    rw [reparamMap, PartialEquiv.trans_target, Equiv.toPartialEquiv_target, preimage_univ,
      inter_univ]
    exact (h n i).symm.continuous.comp_continuousOn (RelCWComplex.continuousOn_symm n i)
  pairwiseDisjoint' := by
    simp_rw [reparamMap_image_ball h hfix hball]
    exact CWComplex.pairwiseDisjoint'
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := CWComplex.mapsTo' (C := C) n i
    refine ⟨I, fun x hx => ?_⟩
    simp_rw [reparamMap_image_closedBall h hfix hball]
    rw [reparamMap_apply, hfix n i x (mem_sphere_zero_iff_norm.1 hx).ge]
    exact hI hx
  closed' A hA hcl := by
    refine CWComplex.closed' A hA fun n j => ?_
    have hj := hcl n j
    rw [reparamMap_image_closedBall h hfix hball] at hj
    exact hj
  union' := by
    simp_rw [reparamMap_image_closedBall h hfix hball]
    exact CWComplex.union'

/-- The re-parametrised CW structure is finite when the first one is (it has the same cells).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13: ⸢finite CW complexes⸣).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem finite_reparam [hC : RelCWComplex.Finite C] :
    letI := reparam h hfix hball
    RelCWComplex.Finite C :=
  letI := reparam h hfix hball
  { eventually_isEmpty_cell := hC.eventually_isEmpty_cell
    finite_cell := hC.finite_cell }

end Reparam

section Centre

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The family of centres that is `q` at the cell `(n, i)` and `0` at every other cell.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def centreAt {n : ℕ} (i : RelCWComplex.cell C n) (q : Fin n → ℝ) :
    ∀ ni : Σ m, RelCWComplex.cell C m, Fin ni.1 → ℝ :=
  open Classical in
  Function.update (β := fun ni : Σ m, RelCWComplex.cell C m => Fin ni.1 → ℝ) (fun _ => 0)
    ⟨n, i⟩ q

/-- The centres of `centreAt` lie in the open unit ball when `q` does.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_centreAt_lt {n : ℕ} (i : RelCWComplex.cell C n) {q : Fin n → ℝ} (hq : ‖q‖ < 1)
    (ni : Σ m, RelCWComplex.cell C m) : ‖centreAt i q ni‖ < 1 := by
  classical
  unfold centreAt
  by_cases hni : ni = ⟨n, i⟩
  · subst hni
    rw [Function.update_self]
    exact hq
  · rw [Function.update_of_ne hni]
    simp

/-- The CW structure on `C` with the same cells in which the characteristic map of the cell
`(n, i)` is re-centred at `q` (`‖q‖ < 1`): its centre `0` goes to the old point `map n i q`;
every other characteristic map is unchanged.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
@[instance_reducible]
def recentreAt {n : ℕ} (i : RelCWComplex.cell C n) {q : Fin n → ℝ} (hq : ‖q‖ < 1) :
    CWComplex C :=
  reparam (fun m j => recentre (centreAt i q ⟨m, j⟩) (norm_centreAt_lt i hq ⟨m, j⟩))
    (fun _ _ _ hx => recentreFun_of_one_le _ hx)
    (fun m j _ hx => norm_recentreFun_lt (norm_centreAt_lt i hq ⟨m, j⟩) hx)

/-- Under `recentreAt i hq`, the centre of the cell `i` goes to `map n i q`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem recentreAt_map_zero {n : ℕ} (i : RelCWComplex.cell C n) {q : Fin n → ℝ} (hq : ‖q‖ < 1) :
    @RelCWComplex.map X _ C ∅ (@CWComplex.instRelCWComplex X _ C (recentreAt i hq)) n i 0 =
      RelCWComplex.map n i q := by
  classical
  show RelCWComplex.map n i (recentreFun (centreAt i q ⟨n, i⟩) 0) = _
  rw [recentreFun_zero]
  unfold centreAt
  rw [Function.update_self]

/-- Every point `x` of a CW complex `C` is the image of the centre `0` of a cell under a CW
structure on `C` with the same cells (re-centre the open cell that holds `x`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_map_zero_eq {x : X} (hx : x ∈ C) :
    ∃ (n : ℕ) (i : RelCWComplex.cell C n) (q : Fin n → ℝ) (hq : ‖q‖ < 1),
      @RelCWComplex.map X _ C ∅ (@CWComplex.instRelCWComplex X _ C (recentreAt i hq)) n i 0 =
        x := by
  rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hn
  obtain ⟨q, hq, rfl⟩ := hi
  exact ⟨n, i, q, mem_ball_zero_iff.1 hq, recentreAt_map_zero i _⟩

end Centre

end CWRecentre

namespace PointedTop

/-- For `A` in `W`, the basepoint is the image of the centre of a cell of some finite CW
structure on `A`. This reduces the `0`-cell clause of `W₀` to the centre of an `n`-cell: when
the cell is a `0`-cell, `A` lies in `W₀` (`isFiniteCWBased_of_centre_zero`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_base_eq_centre {A : PointedTop.{0}} (hA : IsFiniteCW A) :
    ∃ _ : CWComplex (univ : Set A), RelCWComplex.Finite (univ : Set A) ∧
      ∃ (n : ℕ) (i : RelCWComplex.cell (univ : Set A) n), RelCWComplex.map n i 0 = A.base := by
  obtain ⟨_, _C, hC⟩ := hA
  obtain ⟨n, i, q, hq, h⟩ := CWRecentre.exists_map_zero_eq (C := (univ : Set A)) (mem_univ A.base)
  exact ⟨CWRecentre.recentreAt i hq, CWRecentre.finite_reparam _ _ _, n, i, h⟩

/-- A space of `W` whose basepoint is the centre of a `0`-cell of a finite CW structure lies in
`W₀`: the `0`-cell clause holds.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_of_centre_zero {A : PointedTop.{0}} [T2Space A]
    (C : CWComplex (univ : Set A)) (hC : RelCWComplex.Finite (univ : Set A))
    (i : RelCWComplex.cell (univ : Set A) 0) (hi : RelCWComplex.map 0 i 0 = A.base) :
    IsFiniteCWBased A :=
  ⟨inferInstance, C, hC, i, hi⟩

end PointedTop

universe u

namespace CWSplit

/-- The sup norm on `ℝ¹` is the absolute value of the coordinate.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem norm_fin_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => ?_) ?_
  · rw [Subsingleton.elim k 0, Real.norm_eq_abs]
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x 0

/-- Two vectors of `ℝ¹` with the same coordinate are equal.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem fin_one_ext {x y : Fin 1 → ℝ} (h : x 0 = y 0) : x = y :=
  funext fun k => by rw [Subsingleton.elim k 0]; exact h

/-- The affine homeomorphism `t ↦ (t + s) / 2` of `ℝ¹`; for `s = -1` it carries `[-1, 1]` onto
`[-1, 0]`, for `s = 1` onto `[0, 1]`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def half (s : ℝ) : (Fin 1 → ℝ) ≃ₜ (Fin 1 → ℝ) where
  toFun x := fun _ => (x 0 + s) / 2
  invFun y := fun _ => 2 * y 0 - s
  left_inv x := fin_one_ext (by show 2 * ((x 0 + s) / 2) - s = x 0; ring)
  right_inv y := fin_one_ext (by show (2 * y 0 - s + s) / 2 = y 0; ring)
  continuous_toFun :=
    continuous_pi fun _ => ((continuous_apply 0).add continuous_const).div_const 2
  continuous_invFun := continuous_pi fun _ => (continuous_const.mul (continuous_apply 0)).sub
    continuous_const

/-- The coordinate of `half s x`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem half_apply (s : ℝ) (x : Fin 1 → ℝ) (k : Fin 1) : half s x k = (x 0 + s) / 2 := rfl

/-- For `|s| ≤ 1`, `half s` maps the closed unit ball into itself.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem half_mem_closedBall {s : ℝ} (hs : |s| ≤ 1) {x : Fin 1 → ℝ} (hx : x ∈ closedBall 0 1) :
    half s x ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, norm_fin_one] at hx ⊢
  rw [half_apply, abs_div, abs_two, div_le_one two_pos]
  exact (abs_add_le _ _).trans (by linarith)

/-- For `|s| ≤ 1`, `half s` maps the open unit ball into itself.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem half_mem_ball {s : ℝ} (hs : |s| ≤ 1) {x : Fin 1 → ℝ} (hx : x ∈ ball 0 1) :
    half s x ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, norm_fin_one] at hx ⊢
  rw [half_apply, abs_div, abs_two, div_lt_one two_pos]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- The sign `1` (for `true`) or `-1` (for `false`) has absolute value `1`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem abs_sign (b : Bool) : |(if b then 1 else -1 : ℝ)| = 1 := by
  cases b <;> simp

/-- On the open ball, the two halves lie on the two sides of `0`: `half 1` lands in `(0, 1)`,
`half (-1)` in `(-1, 0)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem half_sign (b : Bool) {x : Fin 1 → ℝ} (hx : x ∈ ball 0 1) :
    (if b then 0 < half (if b then 1 else -1) x 0 else half (if b then 1 else -1) x 0 < 0) := by
  rw [mem_ball_zero_iff, norm_fin_one, abs_lt] at hx
  cases b
  · simp only [Bool.false_eq_true, if_false, half_apply]
    linarith
  · simp only [if_true, half_apply]
    linarith

variable {X : Type u} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The characteristic map of a new `0`-cell at the point `p`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def pointAt (p : X) : PartialEquiv (Fin 0 → ℝ) X where
  toFun _ := p
  invFun _ := 0
  source := ball 0 1
  target := {p}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self zero_lt_one
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hy := hy.symm

/-- The characteristic map of a half of the `1`-cell `i`: the old map after `half s`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def halfMap (i : RelCWComplex.cell C 1) (s : ℝ) : PartialEquiv (Fin 1 → ℝ) X :=
  ((half s).toEquiv.toPartialEquiv.trans (RelCWComplex.map 1 i)).restr (ball 0 1)

/-- The half map is the old map after `half s`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem halfMap_apply (i : RelCWComplex.cell C 1) (s : ℝ) (x : Fin 1 → ℝ) :
    halfMap i s x = RelCWComplex.map 1 i (half s x) := rfl

/-- The new cells added by the split: one `0`-cell and two `1`-cells.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def Extra : ℕ → Type u
  | 0 => PUnit
  | 1 => ULift Bool
  | _ + 2 => PEmpty

/-- The cells of the split of the `1`-cell `i`: every old cell but `i`, and the new cells.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def splitCell (i : RelCWComplex.cell C 1) (m : ℕ) : Type u :=
  {j : RelCWComplex.cell C m // (⟨m, j⟩ : Σ n, RelCWComplex.cell C n) ≠ ⟨1, i⟩} ⊕ Extra.{u} m

/-- The characteristic maps of the new cells: the centre of `i`, and the two halves of `i`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def pieceMap (i : RelCWComplex.cell C 1) : ∀ m, Extra.{u} m → PartialEquiv (Fin m → ℝ) X
  | 0, _ => pointAt (RelCWComplex.map 1 i 0)
  | 1, ⟨b⟩ => halfMap i (if b then 1 else -1)
  | _ + 2, e => (e : PEmpty).elim

/-- The characteristic maps of the split: the old ones, and those of the new cells.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def splitMap (i : RelCWComplex.cell C 1) (m : ℕ) : splitCell i m → PartialEquiv (Fin m → ℝ) X
  | .inl j => RelCWComplex.map m j.1
  | .inr e => pieceMap i m e

variable (i : RelCWComplex.cell C 1)

/-- A point of the old closed cell `(m, j)` lies in a new closed cell of the same dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_mem_split {m : ℕ} (j : RelCWComplex.cell C m) {x : X}
    (hx : x ∈ RelCWComplex.map m j '' closedBall 0 1) :
    ∃ c : splitCell i m, x ∈ splitMap i m c '' closedBall 0 1 := by
  by_cases h : (⟨m, j⟩ : Σ n, RelCWComplex.cell C n) = ⟨1, i⟩
  · cases h
    obtain ⟨y, hy, rfl⟩ := hx
    rw [mem_closedBall_zero_iff, norm_fin_one, abs_le] at hy
    rcases le_or_gt (y 0) 0 with h0 | h0
    · refine ⟨.inr ⟨false⟩, fun _ => 2 * y 0 + 1, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_fin_one, abs_le]
        constructor <;> linarith
      · show RelCWComplex.map 1 i (half (if false then 1 else -1) _) = _
        congr 1
        exact fin_one_ext (by rw [half_apply]; simp only [Bool.false_eq_true, if_false]; ring)
    · refine ⟨.inr ⟨true⟩, fun _ => 2 * y 0 - 1, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_fin_one, abs_le]
        constructor <;> linarith
      · show RelCWComplex.map 1 i (half (if true then 1 else -1) _) = _
        congr 1
        exact fin_one_ext (by rw [half_apply]; simp only [if_true]; ring)
  · exact ⟨.inl ⟨j, h⟩, hx⟩

/-- The characteristic maps of the new cells have the open unit ball as source.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pieceMap_source : ∀ (m : ℕ) (e : Extra.{u} m), (pieceMap i m e).source = ball 0 1
  | 0, _ => rfl
  | 1, ⟨b⟩ => by
    show ((half _).toEquiv.toPartialEquiv.trans (RelCWComplex.map 1 i)).source ∩ ball 0 1 = _
    rw [PartialEquiv.trans_source, RelCWComplex.source_eq, Equiv.toPartialEquiv_source,
      univ_inter]
    exact inter_eq_right.2 fun x hx => half_mem_ball (abs_sign b).le hx
  | _ + 2, e => (e : PEmpty).elim

/-- The characteristic maps of the new cells are continuous on the closed unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pieceMap_continuousOn :
    ∀ (m : ℕ) (e : Extra.{u} m), ContinuousOn (pieceMap i m e) (closedBall 0 1)
  | 0, _ => continuousOn_const
  | 1, ⟨b⟩ => by
    show ContinuousOn (RelCWComplex.map 1 i ∘ half _) _
    exact (RelCWComplex.continuousOn 1 i).comp (half _).continuous.continuousOn
      fun x hx => half_mem_closedBall (abs_sign b).le hx
  | _ + 2, e => (e : PEmpty).elim

/-- The inverses of the characteristic maps of the new cells are continuous on their targets.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pieceMap_continuousOn_symm :
    ∀ (m : ℕ) (e : Extra.{u} m), ContinuousOn (pieceMap i m e).symm (pieceMap i m e).target
  | 0, _ => continuousOn_const
  | 1, ⟨_⟩ => by
    show ContinuousOn ((half _).symm ∘ (RelCWComplex.map 1 i).symm) _
    exact (half _).symm.continuous.comp_continuousOn
      ((RelCWComplex.continuousOn_symm 1 i).mono fun _ hy => hy.1.1)
  | _ + 2, e => (e : PEmpty).elim

/-- The new open cells lie in the old open cell `i`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pieceMap_image_ball_subset : ∀ (m : ℕ) (e : Extra.{u} m),
    pieceMap i m e '' ball 0 1 ⊆ RelCWComplex.map 1 i '' ball 0 1
  | 0, _ => by
    rintro _ ⟨_, _, rfl⟩
    exact ⟨0, mem_ball_self zero_lt_one, rfl⟩
  | 1, ⟨b⟩ => by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨half _ x, half_mem_ball (abs_sign b).le hx, rfl⟩
  | _ + 2, e => (e : PEmpty).elim

/-- The new closed cells lie in the old closed cell `i`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pieceMap_image_closedBall_subset : ∀ (m : ℕ) (e : Extra.{u} m),
    pieceMap i m e '' closedBall 0 1 ⊆ RelCWComplex.map 1 i '' closedBall 0 1
  | 0, _ => by
    rintro _ ⟨_, _, rfl⟩
    exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  | 1, ⟨b⟩ => by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨half _ x, half_mem_closedBall (abs_sign b).le hx, rfl⟩
  | _ + 2, e => (e : PEmpty).elim

/-- The old characteristic map of `i` is injective on the open unit ball.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem injOn_map : InjOn (RelCWComplex.map 1 i) (ball 0 1) := by
  rw [← RelCWComplex.source_eq 1 i]
  exact (RelCWComplex.map 1 i).injOn

/-- The new `0`-cell (the centre of `i`) misses the two open halves.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem disjoint_point_half (e : Extra.{u} 0) (b : Bool) :
    Disjoint (pieceMap i 0 e '' ball 0 1) (pieceMap i 1 ⟨b⟩ '' ball 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, _, rfl⟩ ⟨x, hx, hxe⟩
  have hx' := half_mem_ball (abs_sign b).le hx
  have h0 : half (if b then 1 else -1) x = 0 :=
    injOn_map i hx' (mem_ball_self zero_lt_one) hxe
  have hs := half_sign b hx
  rw [h0] at hs
  cases b <;> simp at hs

/-- The two open halves are disjoint.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem disjoint_halves :
    Disjoint (pieceMap i 1 ⟨false⟩ '' ball 0 1) (pieceMap i 1 ⟨true⟩ '' ball 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have h := injOn_map i (half_mem_ball (abs_sign true).le hy)
    (half_mem_ball (abs_sign false).le hx) hyx
  have h1 := half_sign true hy
  have h2 := half_sign false hx
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  simp only [if_true, Bool.false_eq_true, if_false] at h
  rw [h] at h1
  linarith

/-- The open cells of the new cells are pairwise disjoint.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem pieceMap_disjoint : ∀ (m : ℕ) (e : Extra.{u} m) (m' : ℕ) (e' : Extra.{u} m'),
    (⟨m, e⟩ : Σ n, Extra.{u} n) ≠ ⟨m', e'⟩ →
      Disjoint (pieceMap i m e '' ball 0 1) (pieceMap i m' e' '' ball 0 1)
  | 0, PUnit.unit, 0, PUnit.unit, h => absurd rfl h
  | 0, e, 1, ⟨b⟩, _ => disjoint_point_half i e b
  | 1, ⟨b⟩, 0, e, _ => (disjoint_point_half i e b).symm
  | 1, ⟨false⟩, 1, ⟨false⟩, h => absurd rfl h
  | 1, ⟨true⟩, 1, ⟨true⟩, h => absurd rfl h
  | 1, ⟨false⟩, 1, ⟨true⟩, _ => disjoint_halves i
  | 1, ⟨true⟩, 1, ⟨false⟩, _ => (disjoint_halves i).symm
  | _ + 2, e, _, _, _ => (e : PEmpty).elim
  | 0, _, _ + 2, e, _ => (e : PEmpty).elim
  | 1, _, _ + 2, e, _ => (e : PEmpty).elim

/-- The open cells of the split are pairwise disjoint: old cells by the old structure, new cells
inside the old cell `i` by the injectivity of its characteristic map.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem splitMap_pairwiseDisjoint :
    (univ : Set (Σ m, splitCell i m)).PairwiseDisjoint
      (fun ni => splitMap i ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨m, c⟩ - ⟨m', c'⟩ - hne
  rcases c with ⟨j, hj⟩ | e <;> rcases c' with ⟨j', hj'⟩ | e'
  · have h : (⟨m, j⟩ : Σ n, RelCWComplex.cell C n) ≠ ⟨m', j'⟩ := by
      rintro h
      cases h
      exact hne rfl
    exact RelCWComplex.disjoint_openCell_of_ne h
  · exact (RelCWComplex.disjoint_openCell_of_ne hj).mono_right
      (pieceMap_image_ball_subset i m' e')
  · exact (RelCWComplex.disjoint_openCell_of_ne hj').symm.mono_left
      (pieceMap_image_ball_subset i m e)
  · refine pieceMap_disjoint i m e m' e' fun h => hne ?_
    cases h
    rfl

/-- The boundary of a new cell lies in the new closed cells of lower dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem splitMap_mapsTo (m : ℕ) (c : splitCell i m) :
    MapsTo (splitMap i m c) (sphere 0 1)
      (⋃ (k < m) (c' : splitCell i k), splitMap i k c' '' closedBall 0 1) := by
  have key : ∀ {m k : ℕ} (_ : k < m) (j : RelCWComplex.cell C k) {y : X}
      (_ : y ∈ RelCWComplex.map k j '' closedBall 0 1),
      y ∈ ⋃ (k < m) (c' : splitCell i k), splitMap i k c' '' closedBall 0 1 := by
    intro m k hk j y hy
    obtain ⟨c', hc'⟩ := exists_mem_split i j hy
    exact mem_iUnion₂.2 ⟨k, hk, mem_iUnion.2 ⟨c', hc'⟩⟩
  have old : ∀ (m : ℕ) (j : RelCWComplex.cell C m),
      MapsTo (RelCWComplex.map m j) (sphere 0 1)
        (⋃ (k < m) (c' : splitCell i k), splitMap i k c' '' closedBall 0 1) := by
    intro m j x hx
    obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := C) m j
    have := hI hx
    simp only [mem_iUnion] at this
    obtain ⟨k, hk, j', -, hj'⟩ := this
    exact key hk j' hj'
  rcases c with ⟨j, -⟩ | e
  · exact old m j
  · match m, e with
    | 0, _ =>
      intro x hx
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
      exact absurd hx zero_ne_one
    | 1, ⟨b⟩ =>
      intro x hx
      rw [mem_sphere_zero_iff_norm, norm_fin_one] at hx
      have hx' := (abs_eq zero_le_one).1 hx
      by_cases hz : half (if b then 1 else -1) x 0 = 0
      · have h0 : half (if b then 1 else -1) x = 0 := fin_one_ext hz
        refine mem_iUnion₂.2 ⟨0, zero_lt_one, mem_iUnion.2 ⟨.inr PUnit.unit, 0, ?_, ?_⟩⟩
        · exact mem_closedBall_self zero_le_one
        · show RelCWComplex.map 1 i 0 = RelCWComplex.map 1 i (half _ x)
          rw [h0]
      · have hz1 : half (if b then 1 else -1) x ∈ sphere 0 1 := by
          rw [mem_sphere_zero_iff_norm, norm_fin_one]
          rw [half_apply] at hz ⊢
          cases b <;> rcases hx' with h1 | h1 <;> rw [h1] at hz ⊢ <;>
            first | (exfalso; norm_num at hz; done) | norm_num
        exact old 1 i hz1
    | _ + 2, e => exact (e : PEmpty).elim

/-- The closed cells of the split cover `C` and lie in it.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem splitMap_union :
    ⋃ (m : ℕ) (c : splitCell i m), splitMap i m c '' closedBall 0 1 = C := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun m c => ?_
    rcases c with ⟨j, -⟩ | e
    · exact RelCWComplex.closedCell_subset_complex m j
    · exact (pieceMap_image_closedBall_subset i m e).trans
        (RelCWComplex.closedCell_subset_complex 1 i)
  · intro x hx
    rw [← CWComplex.union' (C := C)] at hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    obtain ⟨c, hc⟩ := exists_mem_split i j hj
    exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨c, hc⟩⟩

/-- The split of a finite complex has finitely many cells in each dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13: ⸢finite CW complexes⸣).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem finite_splitCell [RelCWComplex.Finite C] (m : ℕ) : Finite (splitCell i m) := by
  have : Finite (RelCWComplex.cell C m) := RelCWComplex.FiniteType.finite_cell m
  have : Finite (Extra.{u} m) := by
    match m with
    | 0 => exact inferInstanceAs (Finite PUnit)
    | 1 => exact inferInstanceAs (Finite (ULift Bool))
    | _ + 2 => exact inferInstanceAs (Finite PEmpty)
  unfold splitCell
  infer_instance

/-- The split of a finite complex adds no cell in dimension `2` or more, so it has no cells
beyond the old top dimension.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13: ⸢finite CW complexes⸣).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem splitCell_eventually_isEmpty [RelCWComplex.Finite C] :
    ∀ᶠ m in Filter.atTop, IsEmpty (splitCell i m) := by
  filter_upwards [RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅),
    Filter.eventually_ge_atTop 2] with m hm h2
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have : IsEmpty (Extra.{u} (k + 2)) := inferInstanceAs (IsEmpty PEmpty)
  unfold splitCell
  infer_instance

variable [RelCWComplex.Finite C]

/-- The split of the `1`-cell `i` of a finite CW complex at its centre: the same set `C` with
the old cells other than `i`, a new `0`-cell at the centre `map 1 i 0`, and the two halves of
`i` as new `1`-cells.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
@[instance_reducible]
def splitCW : CWComplex C :=
  CWComplex.mkFinite C (splitCell i) (splitMap i) (splitCell_eventually_isEmpty i)
    (finite_splitCell i) (fun m c => by rcases c with ⟨j, -⟩ | e
                                        · exact RelCWComplex.source_eq m j
                                        · exact pieceMap_source i m e)
    (fun m c => by rcases c with ⟨j, -⟩ | e
                   · exact RelCWComplex.continuousOn m j
                   · exact pieceMap_continuousOn i m e)
    (fun m c => by rcases c with ⟨j, -⟩ | e
                   · exact RelCWComplex.continuousOn_symm m j
                   · exact pieceMap_continuousOn_symm i m e)
    (splitMap_pairwiseDisjoint i) (splitMap_mapsTo i) (splitMap_union i)

/-- The split is a finite CW structure.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13: ⸢finite CW complexes⸣).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem finite_splitCW :
    letI := splitCW i
    RelCWComplex.Finite C :=
  CWComplex.finite_mkFinite C (splitCell i) (splitMap i) (splitCell_eventually_isEmpty i)
    (finite_splitCell i) _ _ _ (splitMap_pairwiseDisjoint i) (splitMap_mapsTo i)
    (splitMap_union i)

/-- In the split, the centre `map 1 i 0` of the old `1`-cell `i` is a `0`-cell.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem splitCW_centre :
    @RelCWComplex.map X _ C ∅ (@CWComplex.instRelCWComplex X _ C (splitCW i)) 0
      (Sum.inr PUnit.unit) 0 = RelCWComplex.map 1 i 0 := rfl

end CWSplit

namespace PointedTop

/-- A based finite CW complex whose basepoint lies in an open `1`-cell lies in `W₀`: re-centre
the cell at the basepoint, then split it there; the basepoint becomes a `0`-cell.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_of_mem_openCell_one {A : PointedTop.{u}} [T2Space A]
    [CWComplex (univ : Set A)] [RelCWComplex.Finite (univ : Set A)]
    (i : RelCWComplex.cell (univ : Set A) 1) (h : A.base ∈ RelCWComplex.openCell 1 i) :
    IsFiniteCWBased A := by
  obtain ⟨q, hq, hqb⟩ := h
  have hq' : ‖q‖ < 1 := mem_ball_zero_iff.1 hq
  have hfin := CWRecentre.finite_reparam (C := (univ : Set A))
    (fun m j => CWRecentre.recentre (CWRecentre.centreAt i q ⟨m, j⟩)
      (CWRecentre.norm_centreAt_lt i hq' ⟨m, j⟩))
    (fun _ _ _ hx => CWRecentre.recentreFun_of_one_le _ hx)
    (fun m j _ hx =>
      CWRecentre.norm_recentreFun_lt (CWRecentre.norm_centreAt_lt i hq' ⟨m, j⟩) hx)
  refine ⟨inferInstance, @CWSplit.splitCW A _ univ (CWRecentre.recentreAt i hq') i hfin,
    @CWSplit.finite_splitCW A _ univ (CWRecentre.recentreAt i hq') i hfin, Sum.inr PUnit.unit,
    ?_⟩
  exact (CWRecentre.recentreAt_map_zero i hq').trans hqb

/-- A based finite CW complex whose basepoint lies in the `1`-skeleton (an open `0`- or `1`-cell)
lies in `W₀`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_of_mem_openCell_le_one {A : PointedTop.{u}} [T2Space A]
    [CWComplex (univ : Set A)] [RelCWComplex.Finite (univ : Set A)] {n : ℕ} (hn : n ≤ 1)
    (i : RelCWComplex.cell (univ : Set A) n) (h : A.base ∈ RelCWComplex.openCell n i) :
    IsFiniteCWBased A := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · obtain ⟨q, -, hq⟩ := h
    refine ⟨inferInstance, inferInstance, inferInstance, i, ?_⟩
    rw [Subsingleton.elim (0 : Fin 0 → ℝ) q]
    exact hq
  · exact isFiniteCWBased_of_mem_openCell_one i h

/-- A based space with a finite CW structure of dimension at most `1` (a finite graph) lies in
`W₀`, whatever its basepoint: the basepoint lies in an open `0`- or `1`-cell.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isFiniteCWBased_of_dim_le_one {A : PointedTop.{u}} [T2Space A]
    [CWComplex (univ : Set A)] [RelCWComplex.Finite (univ : Set A)]
    (hdim : ∀ n, 2 ≤ n → IsEmpty (RelCWComplex.cell (univ : Set A) n)) :
    IsFiniteCWBased A := by
  have hb : A.base ∈ (univ : Set A) := mem_univ _
  rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set A))] at hb
  obtain ⟨n, hn⟩ := mem_iUnion.1 hb
  obtain ⟨i, hi⟩ := mem_iUnion.1 hn
  have hn1 : n ≤ 1 := by
    by_contra h
    exact (hdim n (by omega)).false i
  exact isFiniteCWBased_of_mem_openCell_le_one hn1 i hi

end PointedTop
