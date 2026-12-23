/-
Blocks from germs at the holed rectangle, and blocks extended to more holes.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.BlockShear

/-!
# Longer blocks

An injective map of the holed rectangle that is an oriented local diffeomorphism at each of its
points is a block.  A block of `g` holes is the germ of a block of any larger number of holes,
squeezed into its margin.

## Main results

* `FieldTheoryResults.Orbifold.isBlock_of_injOn`: blocks from germs.
* `FieldTheoryResults.Orbifold.IsBlock.exists_neighbourhood`: the open set about the rectangle.
* `FieldTheoryResults.Orbifold.IsBlock.exists_extend`: **longer blocks**.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- **Blocks from germs.** -/
theorem isBlock_of_injOn {g : ℕ} {e : EuclideanSpace ℝ (Fin 3) → M} (hinj : InjOn e (holedRect g))
    (he : ∀ x ∈ holedRect g, IsLocalDiffeomorphAt (𝓡 3) I ∞ e x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o e x) : IsBlock o g e := by
  have hK := isCompact_holedRect g
  obtain ⟨U, hUo, hU, hUinj⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => (he x hx).1.contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := (he x hx).1
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun a ha b hb hab =>
        Φ.toPartialEquiv.injOn ha hb ((hΦ ha).symm.trans (hab.trans (hΦ hb)))⟩
  have hgood : ∀ x ∈ holedRect g, {y | IsLocalDiffeomorphAt (𝓡 3) I ∞ e y ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o e y} ∈ 𝓝 x := fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := (he x hx).1
    filter_upwards [(he x hx).2.eventually ((he x hx).1.contMDiffAt.of_le (by simp)),
      Φ.open_source.mem_nhds hxΦ] with y hy hyΦ
    exact ⟨⟨Φ, hyΦ, hΦ⟩, hy⟩
  obtain ⟨d, hd, hsub⟩ := hK.exists_thickening_subset_open
    (hUo.inter (isOpen_interior (s := {y | IsLocalDiffeomorphAt (𝓡 3) I ∞ e y ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o e y})))
    (fun x hx => ⟨hU hx, mem_interior_iff_mem_nhds.2 (hgood x hx)⟩)
  exact ⟨d, hd, hUinj.mono fun x hx => (hsub hx).1, fun x hx =>
    interior_subset (s := {y | IsLocalDiffeomorphAt (𝓡 3) I ∞ e y ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o e y}) (hsub hx).2⟩

omit [T2Space M] in
/-- A block is good on an open set about the rectangle which it carries into a given one. -/
theorem IsBlock.exists_neighbourhood {g : ℕ} {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsBlock o g e)
    {O : Set M}
    (hO : IsOpen O) (heO : MapsTo e (holedRect g) O) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ InjOn e (thickening (4 * δ) (holedRect g)) ∧
      ∀ x ∈ thickening (4 * δ) (holedRect g), e x ∈ O ∧ IsLocalDiffeomorphAt (𝓡 3) I ∞ e x ∧
        (Manifold.Orientation.euclidean 3).PreservesAt o e x := by
  obtain ⟨d, hd, hinj, hloc⟩ := he
  have hcont : ContinuousOn e (thickening d (holedRect g)) := fun x hx =>
    (hloc x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨r, hr, hsub⟩ := (isCompact_holedRect g).exists_thickening_subset_open
    (hcont.isOpen_inter_preimage isOpen_thickening hO)
    fun x hx => ⟨self_subset_thickening hd _ hx, heO hx⟩
  refine ⟨min (r / 4) (1 / 8), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_, ?_⟩
  all_goals have hle : 4 * min (r / 4) (1 / 8) ≤ r := by linarith [min_le_left (r / 4) (1 / 8)]
  · exact hinj.mono fun x hx => (hsub (thickening_mono hle _ hx)).1
  · exact fun x hx => ⟨(hsub (thickening_mono hle _ hx)).2,
      hloc x (hsub (thickening_mono hle _ hx)).1⟩

/-- The right side of the rectangle. -/
theorem mem_holedRect_right (g : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    !₂[(g : ℝ) - 1 / 2, 0, t] ∈ holedRect g := by
  refine ⟨by simp, ?_, by simpa using ht, fun i => ?_⟩
  · have hg : (0 : ℝ) ≤ g := g.cast_nonneg
    simp only [Matrix.cons_val_zero, mem_Icc]
    constructor <;> linarith
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    simp
    nlinarith

/-- The left side of the rectangle. -/
theorem mem_holedRect_left (g : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    !₂[(-1 / 2 : ℝ), 0, t] ∈ holedRect g := by
  refine ⟨by simp, ?_, by simpa using ht, fun i => ?_⟩
  · have hg : (0 : ℝ) ≤ g := g.cast_nonneg
    simp only [Matrix.cons_val_zero, mem_Icc]
    constructor <;> linarith
  · have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    simp
    nlinarith

/-- Points near a point of a set, coordinate by coordinate, are in its thickening. -/
theorem mem_thickening_of_sum_abs_lt {S : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 3)} (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ S) {η : ℝ}
    (h : |x 0 - p 0| + |x 1 - p 1| + |x 2 - p 2| < η) : x ∈ thickening η S := by
  refine mem_thickening_iff.2 ⟨p, hp, lt_of_le_of_lt ?_ h⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, sq_abs]
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (x 0 - p 0), sq_abs (x 1 - p 1), sq_abs (x 2 - p 2),
    mul_nonneg (abs_nonneg (x 0 - p 0)) (abs_nonneg (x 1 - p 1)),
    mul_nonneg (abs_nonneg (x 0 - p 0)) (abs_nonneg (x 2 - p 2)),
    mul_nonneg (abs_nonneg (x 1 - p 1)) (abs_nonneg (x 2 - p 2))]

/-- The rectangle of more holes: left of its last columns, and those columns. -/
theorem holedRect_cases {g G : ℕ} (hgG : g ≤ G) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ holedRect G) :
    x ∈ holedRect g ∨ ((g : ℝ) - 1 / 2 < x 0 ∧ x 1 = 0 ∧ |x 2| ≤ 1 / 2) := by
  obtain ⟨h1, h0, h2, hi⟩ := hx
  rcases le_or_gt (x 0) ((g : ℝ) - 1 / 2) with h | h
  · exact Or.inl ⟨h1, ⟨h0.1, h⟩, h2, fun i => hi (i.castLE hgG)⟩
  · exact Or.inr ⟨h, h1, abs_le.2 ⟨by linarith [h2.1], h2.2⟩⟩

/-- **Longer blocks**: a block is the germ of a block of `m` more holes in the same margin. -/
theorem IsBlock.exists_extend {g : ℕ} {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsBlock o g e)
    (m : ℕ) {O : Set M}
    (hO : IsOpen O) (heO : MapsTo e (holedRect g) O) :
    ∃ e' : EuclideanSpace ℝ (Fin 3) → M, IsBlock o (g + m) e' ∧ MapsTo e' (holedRect (g + m)) O ∧
      ∀ x ∈ holedRect g, e' =ᶠ[𝓝 x] e := by
  obtain ⟨δ, hδ, -, hinj, hgood⟩ := he.exists_neighbourhood hO heO
  set a : ℝ := g - 1 / 2 with ha
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  obtain ⟨φ, hφ, hd, hid, hsq⟩ := exists_increasing_squeeze (A := -1) (B := a + δ)
    (by linarith) (L := (m : ℝ) + 1) (by positivity) hδ
  obtain ⟨hs, hsinj, hsloc⟩ := blockShear_spec hφ (contDiff_const (c := (0 : ℝ)))
    (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (1 : ℝ))) hd fun _ => one_pos
  set S := blockShear φ (fun _ => (0 : ℝ)) (fun _ => 0) fun _ => 1 with hS
  have hSid : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ∈ Icc (-1) (a + δ) → S x = x := fun x hx => by
    ext j
    fin_cases j <;> simp [hS, blockShear, hid _ hx]
  have hmaps : ∀ x ∈ holedRect (g + m), S x ∈ thickening (4 * δ) (holedRect g) := fun x hx => by
    rcases holedRect_cases (Nat.le_add_right g m) hx with h | ⟨h0, h1, h2⟩
    · rw [hSid x ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩]
      exact self_subset_thickening (by linarith) _ h
    · obtain ⟨s0, s1, s2⟩ := blockShear_apply φ (fun _ => (0 : ℝ)) (fun _ => 0) (fun _ => 1) x
      have hx0 : x 0 ≤ (g : ℝ) + m - 1 / 2 := by
        have := hx.2.1.2
        push_cast at this
        exact this
      have hlow : a < φ (x 0) := by
        rcases le_or_gt (x 0) (a + δ) with h' | h'
        · rw [hid _ ⟨by linarith, h'⟩]; exact h0
        · have h3 := strictMono_of_deriv_pos hd h'
          rw [hid (a + δ) ⟨by linarith, le_rfl⟩] at h3
          linarith
      have hup : φ (x 0) ≤ a + δ + δ := (hsq (x 0) ⟨by linarith, by linarith⟩).2
      refine mem_thickening_of_sum_abs_lt _ (mem_holedRect_right g
        (t := x 2) ⟨by linarith [(abs_le.1 h2).1], (abs_le.1 h2).2⟩) ?_
      simp only [hS, s0, s1, s2, h1]
      simp
      rw [abs_lt]
      constructor <;> linarith
  refine ⟨e ∘ S, isBlock_of_injOn (fun x hx y hy h => hsinj (hinj (hmaps x hx) (hmaps y hy) h))
    (fun x hx => ?_), fun x hx => (hgood _ (hmaps x hx)).1, fun x hx => ?_⟩
  · obtain ⟨-, hl, hp⟩ := hgood _ (hmaps x hx)
    exact ⟨IsLocalDiffeomorphAt.comp (hf := (hsloc x).1) (hg := hl),
      hp.comp (hsloc x).2 (hl.mdifferentiableAt (by simp))
        ((hsloc x).1.mdifferentiableAt (by simp))⟩
  · filter_upwards [(PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (a := -1) (b := a + δ) (x := x 0) (by linarith [hx.2.1.1])
        (by linarith [hx.2.1.2]))] with y hy
    rw [comp_apply, hSid y hy]

end FieldTheoryResults.Orbifold

end
