import Canon.Lemmas.FusionFieldTheory.Closed.GridExtension

/-!
# Maps of discs and of prisms over discs into weakly contractible spaces

The unit ball of `ℝᵏ` for the maximum norm is a cube, and so is its product with an interval. A
map of the boundary of such a cube into a space with trivial homotopy groups extends to the
cube.

## Main statements

* `Checks.FrameBundle.exists_extend_disc`: maps of spheres extend to discs.
* `Checks.FrameBundle.exists_extend_prism`: two maps of a disc and a family of paths between
  them over the sphere extend to a family of paths over the disc.
-/

open Set Metric Topology unitInterval

namespace Checks.FrameBundle

open FusionFieldTheory

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y]

/-- The affine map from the cube `[0, 1]ᵏ` to the cube `[-1, 1]ᵏ`. -/
def toBall (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => 2 * x i - 1

/-- The affine map is continuous. -/
theorem continuous_toBall : Continuous (toBall (k := k)) := by
  unfold toBall
  fun_prop

/-- The cube `[0, 1]ᵏ` is the part of space that goes to the unit ball. -/
theorem toBall_mem_closedBall_iff {x : Fin k → ℝ} :
    toBall x ∈ closedBall (0 : Fin k → ℝ) 1 ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i => ?_
  rw [Real.norm_eq_abs, abs_le, toBall]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The points of the cube `[0, 1]ᵏ` that go to the unit sphere are those with a coordinate `0` or
`1`. -/
theorem toBall_mem_sphere_iff {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    toBall x ∈ sphere (0 : Fin k → ℝ) 1 ↔ ∃ i, x i = 0 ∨ x i = 1 := by
  have h := mem_closedBall_zero_iff.1 (toBall_mem_closedBall_iff.2 hx)
  rw [mem_sphere_zero_iff_norm, ← not_lt.trans h.ge_iff_eq, pi_norm_lt_iff zero_lt_one, not_forall]
  refine exists_congr fun i => ?_
  rw [Real.norm_eq_abs, abs_lt, toBall, not_and_or, not_lt, not_lt]
  obtain ⟨h1, h2⟩ := hx i
  constructor <;> rintro (h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The inverse affine map, from the cube `[-1, 1]ᵏ` to the cube `[0, 1]ᵏ`. -/
noncomputable def ofBall (z : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (z i + 1) / 2

/-- The inverse affine map is continuous. -/
theorem continuous_ofBall : Continuous (ofBall (k := k)) := by
  unfold ofBall
  fun_prop

/-- The two affine maps are inverse to each other. -/
theorem toBall_ofBall (z : Fin k → ℝ) : toBall (ofBall z) = z := by
  ext i
  simp only [toBall, ofBall]
  ring

/-- The cube `[0, 1]ᵏ` as a face of the integral grid. -/
theorem mem_gridFace_iff {x : Fin k → ℝ} :
    x ∈ gridFace (fun _ => 0) Finset.univ ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  simp [gridFace]

/-- The boundary of the cube `[0, 1]ᵏ`. -/
theorem mem_gridBoundary_iff {x : Fin k → ℝ} :
    x ∈ gridBoundary (fun _ => 0) Finset.univ ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i = 0 ∨ x i = 1 := by
  simp [gridBoundary, mem_gridFace_iff]

variable [Nonempty Y] (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))

include hπ in
/-- A map of the sphere into a weakly contractible space extends to the disc. -/
theorem exists_extend_disc (w : C(sphere (0 : Fin k → ℝ) 1, Y)) :
    ∃ w' : C(closedBall (0 : Fin k → ℝ) 1, Y),
      ∀ s : sphere (0 : Fin k → ℝ) 1, w' ⟨s.1, sphere_subset_closedBall s.2⟩ = w s := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let f : (Fin k → ℝ) → Y := fun x =>
    if h : toBall x ∈ sphere (0 : Fin k → ℝ) 1 then w ⟨toBall x, h⟩ else y₀
  have hfs : ∀ x (h : toBall x ∈ sphere (0 : Fin k → ℝ) 1), f x = w ⟨toBall x, h⟩ :=
    fun x h => dif_pos h
  have hf : ContinuousOn f {x | toBall x ∈ sphere (0 : Fin k → ℝ) 1} :=
    continuousOn_iff_continuous_domRestrict.2 ((w.continuous.comp
      ((continuous_toBall.comp continuous_subtype_val).subtype_mk fun x => x.2)).congr
        fun x => (hfs x.1 x.2).symm)
  obtain ⟨g, hg, hgf⟩ := exists_extend_gridFace hπ (fun _ => 0) Finset.univ f
    (hf.mono fun x hx => (toBall_mem_sphere_iff (mem_gridBoundary_iff.1 hx).1).2
      (mem_gridBoundary_iff.1 hx).2)
  have hball : ∀ z ∈ closedBall (0 : Fin k → ℝ) 1, ∀ i, 0 ≤ ofBall z i ∧ ofBall z i ≤ 1 :=
    fun z hz => toBall_mem_closedBall_iff.1 ((toBall_ofBall z).symm ▸ hz)
  refine ⟨⟨fun z => g (ofBall z.1), hg.comp_continuous (continuous_ofBall.comp
    continuous_subtype_val) fun z => mem_gridFace_iff.2 (hball z.1 z.2)⟩, fun s => ?_⟩
  have hs : toBall (ofBall s.1) ∈ sphere (0 : Fin k → ℝ) 1 := (toBall_ofBall s.1).symm ▸ s.2
  have hs' := hball s.1 (sphere_subset_closedBall s.2)
  refine (hgf (mem_gridBoundary_iff.2 ⟨hs', (toBall_mem_sphere_iff hs').1 hs⟩)).trans ?_
  exact (hfs _ hs).trans (congrArg w (Subtype.ext (toBall_ofBall s.1)))

include hπ in
/-- Two maps of the disc into a weakly contractible space and a continuous family of paths between
them over the sphere extend to a continuous family of paths over the disc. -/
theorem exists_extend_prism (b₀ b₁ : C(closedBall (0 : Fin k → ℝ) 1, Y))
    (w : C(sphere (0 : Fin k → ℝ) 1, C(I, Y)))
    (h₀ : ∀ s : sphere (0 : Fin k → ℝ) 1, w s 0 = b₀ ⟨s.1, sphere_subset_closedBall s.2⟩)
    (h₁ : ∀ s : sphere (0 : Fin k → ℝ) 1, w s 1 = b₁ ⟨s.1, sphere_subset_closedBall s.2⟩) :
    ∃ w' : C(closedBall (0 : Fin k → ℝ) 1, C(I, Y)),
      (∀ x, w' x 0 = b₀ x) ∧ (∀ x, w' x 1 = b₁ x) ∧
      ∀ s : sphere (0 : Fin k → ℝ) 1, w' ⟨s.1, sphere_subset_closedBall s.2⟩ = w s := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  -- the values on the boundary of the cube with coordinates `(t, x)`
  let v : (Fin (k + 1) → ℝ) → Fin k → ℝ := fun x => toBall (Fin.tail x)
  have hv : Continuous v := continuous_toBall.comp (continuous_pi fun i => continuous_apply _)
  let f : (Fin (k + 1) → ℝ) → Y := fun x =>
    if h : v x ∈ sphere (0 : Fin k → ℝ) 1 then w ⟨v x, h⟩ (projIcc 0 1 zero_le_one (x 0))
    else if h : v x ∈ closedBall (0 : Fin k → ℝ) 1 then
      if x 0 = 0 then b₀ ⟨v x, h⟩ else b₁ ⟨v x, h⟩
    else y₀
  have hfs : ∀ x (h : v x ∈ sphere (0 : Fin k → ℝ) 1),
      f x = w ⟨v x, h⟩ (projIcc 0 1 zero_le_one (x 0)) := fun x h => dif_pos h
  have hf₀ : ∀ x (h : v x ∈ closedBall (0 : Fin k → ℝ) 1), x 0 = 0 → f x = b₀ ⟨v x, h⟩ := by
    intro x h h0
    by_cases hs : v x ∈ sphere (0 : Fin k → ℝ) 1
    · rw [hfs x hs, h0, projIcc_left]
      exact h₀ ⟨v x, hs⟩
    · exact (dif_neg hs).trans ((dif_pos h).trans (if_pos h0))
  have hf₁ : ∀ x (h : v x ∈ closedBall (0 : Fin k → ℝ) 1), x 0 = 1 → f x = b₁ ⟨v x, h⟩ := by
    intro x h h1
    by_cases hs : v x ∈ sphere (0 : Fin k → ℝ) 1
    · rw [hfs x hs, h1, projIcc_right]
      exact h₁ ⟨v x, hs⟩
    · exact (dif_neg hs).trans ((dif_pos h).trans (if_neg (by rw [h1]; exact one_ne_zero)))
  have hv' : ∀ S : Set (Fin (k + 1) → ℝ), Continuous fun x : S => v x.1 := fun S =>
    hv.comp continuous_subtype_val
  have hS : ContinuousOn f {x | v x ∈ sphere (0 : Fin k → ℝ) 1} := by
    refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr ?_
      fun x => (hfs x.1 x.2).symm)
    exact continuous_eval.comp ((w.continuous.comp ((hv' _).subtype_mk
      fun x : {x | v x ∈ sphere (0 : Fin k → ℝ) 1} => x.2)).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp
        ((continuous_apply 0).comp continuous_subtype_val)))
  have hB₀ : ContinuousOn f {x | v x ∈ closedBall (0 : Fin k → ℝ) 1 ∧ x 0 = 0} :=
    continuousOn_iff_continuous_domRestrict.2 ((b₀.continuous.comp
      ((hv' _).subtype_mk fun x => x.2.1)).congr fun x => (hf₀ x.1 x.2.1 x.2.2).symm)
  have hB₁ : ContinuousOn f {x | v x ∈ closedBall (0 : Fin k → ℝ) 1 ∧ x 0 = 1} :=
    continuousOn_iff_continuous_domRestrict.2 ((b₁.continuous.comp
      ((hv' _).subtype_mk fun x => x.2.1)).congr fun x => (hf₁ x.1 x.2.1 x.2.2).symm)
  have hcS : IsClosed {x | v x ∈ sphere (0 : Fin k → ℝ) 1} := isClosed_sphere.preimage hv
  have hcB : ∀ c : ℝ, IsClosed {x | v x ∈ closedBall (0 : Fin k → ℝ) 1 ∧ x 0 = c} := fun c =>
    (isClosed_closedBall.preimage hv).inter (isClosed_eq (continuous_apply 0) continuous_const)
  have hf : ContinuousOn f ({x | v x ∈ sphere (0 : Fin k → ℝ) 1} ∪
      ({x | v x ∈ closedBall (0 : Fin k → ℝ) 1 ∧ x 0 = 0} ∪
        {x | v x ∈ closedBall (0 : Fin k → ℝ) 1 ∧ x 0 = 1})) :=
    hS.union_of_isClosed (hB₀.union_of_isClosed hB₁ (hcB 0) (hcB 1)) hcS ((hcB 0).union (hcB 1))
  -- the extension to the cube
  have htail : ∀ x : Fin (k + 1) → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      v x ∈ closedBall (0 : Fin k → ℝ) 1 := fun x hx =>
    toBall_mem_closedBall_iff.2 fun i => hx i.succ
  obtain ⟨g, hg, hgf⟩ := exists_extend_gridFace hπ (fun _ => 0) Finset.univ f <| hf.mono <| by
    intro x hx
    obtain ⟨hx, i, hi⟩ := mem_gridBoundary_iff.1 hx
    cases i using Fin.cases with
    | zero => exact Or.inr (hi.imp (fun h => ⟨htail x hx, h⟩) fun h => ⟨htail x hx, h⟩)
    | succ i => exact Or.inl ((toBall_mem_sphere_iff fun i => hx i.succ).2 ⟨i, hi⟩)
  let c : closedBall (0 : Fin k → ℝ) 1 × I → Fin (k + 1) → ℝ := fun p =>
    Fin.cons (p.2 : ℝ) (ofBall p.1.1)
  have hc : Continuous c := continuous_pi fun i => by
    cases i using Fin.cases with
    | zero => exact continuous_subtype_val.comp continuous_snd
    | succ i => exact (continuous_apply i).comp (continuous_ofBall.comp
        (continuous_subtype_val.comp continuous_fst))
  have hcv : ∀ p, v (c p) = p.1.1 := fun p => toBall_ofBall p.1.1
  have hcmem : ∀ p i, 0 ≤ c p i ∧ c p i ≤ 1 := fun p i => by
    cases i using Fin.cases with
    | zero => exact ⟨p.2.2.1, p.2.2.2⟩
    | succ i => exact toBall_mem_closedBall_iff.1 ((toBall_ofBall p.1.1).symm ▸ p.1.2) i
  let W : C(closedBall (0 : Fin k → ℝ) 1 × I, Y) :=
    ⟨fun p => g (c p), hg.comp_continuous hc fun p => mem_gridFace_iff.2 (hcmem p)⟩
  have hW : ∀ p, (∃ i, c p i = 0 ∨ c p i = 1) → W p = f (c p) := fun p h =>
    hgf (mem_gridBoundary_iff.2 ⟨hcmem p, h⟩)
  refine ⟨W.curry, fun x => ?_, fun x => ?_, fun s => ContinuousMap.ext fun t => ?_⟩
  · refine (hW (x, 0) ⟨0, Or.inl rfl⟩).trans ((hf₀ _ ((hcv (x, 0)).symm ▸ x.2) rfl).trans ?_)
    exact congrArg b₀ (Subtype.ext (hcv (x, 0)))
  · refine (hW (x, 1) ⟨0, Or.inr rfl⟩).trans ((hf₁ _ ((hcv (x, 1)).symm ▸ x.2) rfl).trans ?_)
    exact congrArg b₁ (Subtype.ext (hcv (x, 1)))
  · have hs : v (c (⟨s.1, sphere_subset_closedBall s.2⟩, t)) ∈ sphere (0 : Fin k → ℝ) 1 :=
      (hcv (⟨s.1, sphere_subset_closedBall s.2⟩, t)).symm ▸ s.2
    obtain ⟨i, hi⟩ := (toBall_mem_sphere_iff fun i => hcmem _ (Fin.succ i)).1 hs
    refine (hW _ ⟨i.succ, hi⟩).trans ((hfs _ hs).trans ?_)
    rw [show (⟨_, hs⟩ : sphere (0 : Fin k → ℝ) 1) = s from Subtype.ext (hcv _)]
    exact congrArg (w s) (projIcc_val zero_le_one t)

end Checks.FrameBundle
