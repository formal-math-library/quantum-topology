/-
Paths for small free pairs exist.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeMarks
import Canon.Lemmas.FloerAnalysis.LINK.FreePathFields
import Canon.Lemmas.FloerAnalysis.LINK.FreeRegions
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathParams

/-!
# The paths of a small free pair

About the crossing tuples an open set and a cut-off of the other points are fixed.  For every
small parameter the split path, changed on the zone, is then a path of data of the diagram with
the pair whose marked points are the old ones and the three marks, and has all the properties
that the count of discs uses.

## Main results

* `FloerAnalysis.Link.FreeSetup.hasFreeNeckModels`: the paths exist.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open FloerAnalysis.Stab

/-! ### Tuples with two distinguished indices -/

section Indices

variable {X : Type*} [TopologicalSpace X] [Nonempty X]

omit [Nonempty X] in
/-- The points of a tuple with one index apart. -/
theorem points_mk_succAbove {n : ℕ} (p : Fin (n + 1) → X) (j : Fin (n + 1)) :
    points (SymmetricProductSpace.mk p) =
      p j ::ₘ points (SymmetricProductSpace.mk fun k => p (j.succAbove k)) := by
  have he : Function.Injective (Fin.cons j j.succAbove : Fin (n + 1) → Fin (n + 1)) :=
    Fin.cons_injective_iff.2
      ⟨fun ⟨k, hk⟩ => Fin.succAbove_ne j k hk, Fin.succAbove_right_injective⟩
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 he)
  have hp : SymmetricProductSpace.mk p =
      SymmetricProductSpace.mk (Fin.cons (p j) fun k => p (j.succAbove k)) :=
    (mk_eq_mk_iff _ _).2 ⟨σ, funext (Fin.cases rfl fun k => rfl)⟩
  rw [hp, ← appendPoint_mk, points_appendPoint]

omit [Nonempty X] in
/-- With the point at `j` left out and that at `i` moved to `z`, the points are `z` and the
others. -/
theorem points_mk_collapse {m : ℕ} (p : Fin (m + 1 + 1) → X) (j : Fin (m + 1 + 1))
    (i : Fin (m + 1)) (z : X) :
    points (SymmetricProductSpace.mk
        fun n => if j.succAbove n = j.succAbove i then z else p (j.succAbove n)) =
      z ::ₘ points (SymmetricProductSpace.mk fun k => p (j.succAbove (i.succAbove k))) := by
  rw [points_mk_succAbove _ i]
  simp [Fin.succAbove_ne i]

end Indices

/-! ### The zone in a coordinate -/

/-- An ordered tuple lies in the zone of `c` over `O`: the condition of `FreeSetup.IsZoneLift`. -/
def IsZoneOver {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d : ℕ}
    (c : BoundaryCoordinates X 1) (O : Set (SymmetricProductSpace X d)) (t : ℝ)
    (p : Fin (d + 1) → X) (i j : Fin (d + 1)) : Prop :=
  i ≠ j ∧ p i ∈ (c.coord 0).source ∧ p j ∈ (c.coord 0).source ∧
    ‖c.coord 0 (p i)‖ ∈ Icc (t ^ 10) (2 * t ^ 10) ∧ ‖c.coord 0 (p j)‖ ∈ Icc (t ^ 32) (t ^ 28) ∧
    SymmetricProductSpace.mk
      (fun n => if j.succAbove n = i then c.point 0 else p (j.succAbove n)) ∈ O

/-- The old marked points and the points over the three marks. -/
def markedWith {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (c : BoundaryCoordinates X 1)
    (Mk : Set X) (marks : Fin 3 → ℂ) (l : ℝ) : Set X :=
  Mk ∪ range fun m => freePoint c l (marks m)

/-- The twist at a tuple of the zone is small. -/
theorem isUnit_zoneTwist {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [Nonempty X] {c : BoundaryCoordinates X 1} {t : ℝ} {m : ℕ}
    {χ₃ : SymmetricProductSpace X m → ℝ} {K₃ : Set (SymmetricProductSpace X m)}
    (h : IsFreeInput c t χ₃ K₃) {B : ℝ} (hB : ∀ r, |deriv (freeBeta t) r| ≤ B / t ^ 10)
    (hhalf : 4 * B * t ^ 18 ≤ 1 / 2) (x : SymmetricProductSpace X m) {a w : ℂ}
    (ha : ‖a‖ ∈ Icc (t ^ 10) (2 * t ^ 10)) (hw : ‖w‖ ∈ Icc (t ^ 32) (t ^ 28)) :
    IsUnit (1 + (χ₃ x * freeKappa t ‖w‖) • pairTwist (freeBeta t) (a, w)) := by
  refine isUnit_one_add_of_norm_le ?_
  have hB0 : 0 ≤ B / t ^ 10 := (abs_nonneg _).trans (hB 0)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (h.others_mem _).1 (freeKappa_mem _ _).1)]
  refine (mul_le_of_le_one_left (norm_nonneg (pairTwist (freeBeta t) _))
    (mul_le_one₀ (h.others_mem _).2 (freeKappa_mem _ _).1 (freeKappa_mem _ _).2)).trans ?_
  have ht10 := pow_pos h.pos 10
  refine (norm_pairTwist_le (q := (a, w)) (freeBeta_mem _ _) (by
      linarith [ha.1, hw.2, pow_ordering h.pos h.lt_half (show 10 < 28 by norm_num)])
    (norm_pos_iff.1 (by linarith [ha.1]))).trans ?_
  calc 2 * |deriv (freeBeta t) ‖a‖| * ‖w‖ ≤ 2 * (B / t ^ 10) * t ^ 28 := by
        gcongr
        · exact hB _
        · exact hw.2
    _ = 2 * B * t ^ 18 := by field_simp
    _ ≤ 1 / 2 := by
        have : 0 ≤ B := by
          have := (le_div_iff₀ ht10).1 hB0
          linarith
        nlinarith [mul_nonneg this (pow_nonneg h.pos.le 18)]

section Core

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  [CompactSpace X] {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4) {d : ℕ}
  {V : Set (SymmetricProductSpace X d)} (hVo : IsOpen V)
  (hVd : SymmetricProductSpace.mk '' {p : Fin d → X | ¬ Function.Injective p} ⊆ V)
  (hVs : ∀ x : SymmetricProductSpace X d, (∃ a ∈ points x, a ∈ (c.coord 0).source) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : IsInvariantI g)
  {J : ℝ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) {Mk : Set X}
  (hMk : Mk.Finite) (hMks : Disjoint (c.coord 0).source Mk)
  (hVB : SymmetricProductSpace.mk '' {p : Fin d → X | ∃ k, p k ∈ Mk} ⊆ V)
  {Ξ : Set (SymmetricProductSpace X d)} (hΞ : Ξ.Finite)
  (hcentre : ∀ ξ ∈ Ξ, c.point 0 ∈ points ξ ∧ (points ξ).Nodup ∧
    ∀ a ∈ points ξ, a ∈ (c.coord 0).source → a = c.point 0)
  (hMkΞ : ∀ ξ ∈ Ξ, ∀ a ∈ points ξ, a ≠ c.point 0 → a ∉ Mk)

open Classical in
include hc hVo hVd hVs hg hJ hMk hMks hVB hΞ hcentre hMkΞ in
/-- **The paths of the zone**, for any marks. -/
theorem exists_freePaths (hd : 0 < d) :
    ∃ O O' : Set (SymmetricProductSpace X d), IsOpen O ∧ Ξ ⊆ O ∧ O ⊆ O' ∧ O' ⊆ V ∧
      (∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc c 3) = 1) ∧
      (∃ W, IsOpen W ∧ Mk ⊆ W ∧ ∀ x ∈ O', ∀ a ∈ points x, a ∉ W) ∧
      ∀ marks : Fin 3 → ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (χ : X → ℝ)
        (V' : Set (SymmetricProductSpace X (d + 1)))
        (J' : ℝ → ∀ y : SymmetricProductSpace X (d + 1),
          TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y),
        0 < t ∧ t < 1 / 2 ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ (c.coord 0).source, ‖c.coord 0 x‖ ≤ t ^ 26 →
          (∀ m, t ≤ ‖c.coord 0 x / (t ^ 40 : ℝ) - marks m‖) → χ x = 1) ∧
        (∀ x, (x ∉ coordDisc c (t ^ 25) ∨
          ∃ m, ‖c.coord 0 x / (t ^ 40 : ℝ) - marks m‖ < t ^ 2) → χ x = 0) ∧
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g J' ∧ IsOpen V' ∧
        SymmetricProductSpace.mk '' {p : Fin (d + 1) → X | ¬ Function.Injective p} ⊆ V' ∧
        SymmetricProductSpace.mk '' {p : Fin (d + 1) → X | ∃ k, p k ∈
          markedWith c Mk marks (t ^ 40)} ⊆ V' ∧
        (∀ x ∉ closure V, ∀ e ∈ (c.coord 0).source, ‖c.coord 0 e‖ < 2 * t ^ 26 →
          (∀ m, t ^ 2 < ‖c.coord 0 e / (t ^ 40 : ℝ) - marks m‖) →
          gluePoint (coordOuter c (t ^ 6)) (x, e) ∉ closure V') ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace X (d + 1),
          (∃ a ∈ points y, a ∈ coordBand c (t ^ 7) 2) →
          ∀ v : Fin (d + 1) → ℂ, J' s y v = Complex.I • v) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin (d + 1) → X,
          (points (SymmetricProductSpace.mk p)).countP (· ∈ coordDisc c (t ^ 6)) ≠ 1 →
          (∀ i j, ¬ IsZoneOver c O' t p i j) →
          ∀ v : Fin (d + 1) → ℂ, J' s (SymmetricProductSpace.mk p) v = Complex.I • v) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ (splitChart (d := d) (coordOuter c (t ^ 6))
            (isOpen_coordDisc c (t ^ 6)) (disjoint_coordOuter_coordDisc c _)).target,
          ∀ v : Fin (d + 1) → ℂ, J' s y v = splitPath (coordOuter c (t ^ 6))
            (isOpen_coordDisc c (t ^ 6)) (disjoint_coordOuter_coordDisc c _) χ J s y v) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : Fin (d + 1) → X) (i j : Fin (d + 1)),
          IsZoneOver c O' t p i j → ∀ v w : Fin (d + 1) → ℂ,
          J' s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
          (∀ n, n ≠ i → n ≠ j → w n = Complex.I * v n) ∧
          c.coord 0 (p i) * Stab.planeDeriv (c.coord 0) (p j) (w j) +
              c.coord 0 (p j) * Stab.planeDeriv (c.coord 0) (p i) (w i) =
            Complex.I * (c.coord 0 (p i) * Stab.planeDeriv (c.coord 0) (p j) (v j) +
              c.coord 0 (p j) * Stab.planeDeriv (c.coord 0) (p i) (v i))) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : Fin (d + 1) → X) (i j : Fin (d + 1)),
          IsZoneOver c O t p i j → ‖c.coord 0 (p j)‖ ∈ Icc (t ^ 31) (t ^ 29) →
          ∀ v w : Fin (d + 1) → ℂ,
          J' s (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
          fderiv ℝ (fun q : ℂ × ℂ => q.1 + freeBeta t ‖q.1‖ * q.2)
              (c.coord 0 (p i), c.coord 0 (p j))
              (Stab.planeDeriv (c.coord 0) (p i) (w i), Stab.planeDeriv (c.coord 0) (p j) (w j)) =
            Complex.I * fderiv ℝ (fun q : ℂ × ℂ => q.1 + freeBeta t ‖q.1‖ * q.2)
              (c.coord 0 (p i), c.coord 0 (p j))
              (Stab.planeDeriv (c.coord 0) (p i) (v i),
                Stab.planeDeriv (c.coord 0) (p j) (v j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨χ₃, K₃, O, hχ₃, hχ₃I, hχ₃0, hK₃, hK₃nd, hK₃far, hOo, hΞO, hOpts⟩ :=
    exists_othersCutoff (c₀ := c) hc hMk.isClosed hΞ hcentre hMkΞ
  obtain ⟨μ, M, hμ, hμM, hsize⟩ := exists_neckSize (c₀ := c) hc hg
  obtain ⟨B, hB0, hB⟩ := exists_deriv_freeBeta_le
  have hM : 0 ≤ M := le_trans (by linarith [hμM.1]) hμM.2
  have hfar : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ (c.coord 0).source → 3 < ‖c.coord 0 a‖ :=
    fun x hx a ha has => norm_coord_of_mem_farSide (hK₃far x hx a ha).1 has
  have hpoint : c.point 0 ∈ coordDisc c 3 := ⟨c.point_mem 0, by
    rw [mem_preimage, c.coord_point, mem_ball_zero_iff, norm_zero]; norm_num⟩
  have hK₃disc : ∀ x ∈ K₃, ∀ a ∈ points x, a ∉ coordDisc c 3 := fun x hx a ha h =>
    (mem_ball_zero_iff.1 h.2).not_gt (hfar x hx a ha h.1)
  have hOK : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m),
      points x = b ::ₘ points x₃ ∧ b ∈ coordDisc c 3 ∧ χ₃ x₃ = 1 ∧ x₃ ∈ K₃ := fun x hx => by
    obtain ⟨b, x₃, hp, ⟨hbs, hb1⟩, h1, -⟩ := hOpts x hx
    exact ⟨b, x₃, hp, ⟨hbs, mem_ball_zero_iff.2 (by linarith)⟩, h1,
      by_contra fun h => by rw [hχ₃0 _ h] at h1; exact zero_ne_one h1⟩
  set O' : Set (SymmetricProductSpace X (m + 1)) :=
    O ∪ (fun x₃ => appendPoint (x₃, c.point 0)) '' K₃ with hO'
  have hO'pts : ∀ x ∈ O', ∃ (b : X) (x₃ : SymmetricProductSpace X m),
      points x = b ::ₘ points x₃ ∧ b ∈ coordDisc c 3 ∧ x₃ ∈ K₃ := by
    rintro x (hx | ⟨x₃, hx₃, rfl⟩)
    · obtain ⟨b, x₃, hp, hb, -, hK⟩ := hOK x hx
      exact ⟨b, x₃, hp, hb, hK⟩
    · exact ⟨c.point 0, x₃, points_appendPoint _, hpoint, hx₃⟩
  -- the others of a zone tuple
  have hothers : ∀ {O₁ : Set (SymmetricProductSpace X (m + 1))}
      {P : SymmetricProductSpace X m → Prop},
      (∀ x ∈ O₁, ∃ (b : X) (x₃ : SymmetricProductSpace X m),
        points x = b ::ₘ points x₃ ∧ b ∈ coordDisc c 3 ∧ x₃ ∈ K₃ ∧ P x₃) →
      ∀ (p : Fin (m + 1 + 1) → X) (j : Fin (m + 1 + 1)) (i : Fin (m + 1)),
      SymmetricProductSpace.mk (fun n =>
        if j.succAbove n = j.succAbove i then c.point 0 else p (j.succAbove n)) ∈ O₁ →
      SymmetricProductSpace.mk (fun k => p (j.succAbove (i.succAbove k))) ∈ K₃ ∧
        P (SymmetricProductSpace.mk fun k => p (j.succAbove (i.succAbove k))) := by
    intro O₁ P hO₁ p j i hx
    obtain ⟨b, x₃, hp, -, hK, hP⟩ := hO₁ _ hx
    rw [points_mk_collapse] at hp
    have hmem : c.point 0 ∈ b ::ₘ points x₃ := hp ▸ Multiset.mem_cons_self _ _
    have hb : c.point 0 = b := (Multiset.mem_cons.1 hmem).resolve_right fun h =>
      hK₃disc x₃ hK _ h hpoint
    rw [← hb, Multiset.cons_inj_right] at hp
    rw [SymmetricProductSpace.ext hp]
    exact ⟨hK, hP⟩
  refine ⟨O, O', hOo, hΞO, subset_union_left, fun x hx => ?_, fun x hx => ?_, ?_, fun marks => ?_⟩
  · obtain ⟨b, x₃, hp, hb, -⟩ := hO'pts x hx
    exact hVs x ⟨b, hp ▸ Multiset.mem_cons_self _ _, hb.1⟩
  · obtain ⟨b, x₃, hp, hb, hK⟩ := hO'pts x hx
    rw [hp]
    exact ⟨Multiset.nodup_cons.2 ⟨fun h => hK₃disc x₃ hK b h hb, hK₃nd x₃ hK⟩, by
      rw [Multiset.countP_cons_of_pos _ hb, Multiset.countP_eq_zero.2 (hK₃disc x₃ hK)]⟩
  · -- the points of the tuples of `O'` lie in a closed set off the marked points
    set C := (c.coord 0).symm '' closedBall 0 3 ∪ ⋃ k, (fun q : Fin m → X => q k) ''
      (SymmetricProductSpace.mk ⁻¹' K₃) with hC
    have hball : closedBall (0 : ℂ) 3 ⊆ (c.coord 0).target :=
      hc ▸ closedBall_subset_ball (by norm_num)
    have hCcl : IsClosed C :=
      ((isCompact_closedBall 0 3).image_of_continuousOn
        ((c.coord 0).continuousOn_symm.mono hball)).isClosed.union
        (isClosed_iUnion_of_finite fun k =>
          ((hK₃.isClosed.preimage SymmetricProductSpace.mk.continuous).isCompact.image
            (continuous_apply k)).isClosed)
    refine ⟨Cᶜ, hCcl.isOpen_compl, fun a ha hC => ?_, fun x hx a ha => not_not.2 ?_⟩
    · rcases hC with ⟨ζ, hζ, rfl⟩ | hC
      · exact Set.disjoint_left.1 hMks ((c.coord 0).map_target (hball hζ)) ha
      · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hC
        exact (hK₃far _ hq _ (mem_points_mk.2 ⟨k, rfl⟩)).2 ha
    · obtain ⟨b, x₃, hp, hb, hK⟩ := hO'pts x hx
      rw [hp, Multiset.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Or.inl ⟨c.coord 0 a, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hb.2).le,
          (c.coord 0).left_inv hb.1⟩
      · obtain ⟨q, rfl⟩ := mk_surjective x₃
        obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
        exact Or.inr (mem_iUnion.2 ⟨k, q, hK, rfl⟩)
  set R := 1 + ∑ i, ‖marks i‖ with hR
  have hR0 : 0 < R := by
    have : 0 ≤ ∑ i, ‖marks i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  have hRm : ∀ i, ‖marks i‖ < R := fun i => by
    have := Finset.single_le_sum (f := fun i => ‖marks i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  have hT : ∀ (a : ℝ) (n : ℕ) (b : ℝ), n ≠ 0 → 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, a * t ^ n < b :=
    fun a n b hn hb => (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => a * t ^ n).tendsto' 0 0
        (by simp [hn]))).eventually (Iio_mem_nhds hb)
  filter_upwards [self_mem_nhdsWithin, hT 1 1 (1 / 2) one_ne_zero (by norm_num),
    hT R 8 1 (by norm_num) one_pos, hT (4 * B) 18 (1 / 2) (by norm_num) (by norm_num),
    hT (8 * M * (4 * B)) 18 μ (by norm_num) hμ] with t (ht : 0 < t) ht2 hR8 hhalf hsmall
  rw [pow_one, one_mul] at ht2
  have hp := fun a b (hab : a < b) => pow_ordering ht ht2 (a := a) (b := b) hab
  have h : IsFreeInput c t χ₃ K₃ := ⟨hc, ht, ht2, hχ₃, hχ₃I, hχ₃0, hK₃, hK₃nd, hfar⟩
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_freeCutoff hc ht ht2 marks
  have hBt := hB t ht
  have hmark : ∀ i, ‖((t ^ 40 : ℝ) : ℂ) * marks i‖ < t ^ 32 := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.le 40)]
    calc t ^ 40 * ‖marks i‖ ≤ t ^ 40 * R := mul_le_mul_of_nonneg_left (hRm i).le (by positivity)
      _ = t ^ 32 * (R * t ^ 8) := by ring
      _ < t ^ 32 := mul_lt_of_lt_one_right (by positivity) hR8
  have hmarkpt : ∀ i, freePoint c (t ^ 40) (marks i) ∈ (c.coord 0).source ∧
      c.coord 0 (freePoint c (t ^ 40) (marks i)) = ((t ^ 40 : ℝ) : ℂ) * marks i := fun i =>
    coord_freePoint (by
      rw [hc, mem_ball_zero_iff]
      linarith [hmark i, hp 0 32 (by norm_num), pow_zero t, pow_pos ht 32])
  obtain ⟨hK₀, hK₀f⟩ := isCompact_freeOldCore (c := c) hc ht ht2
  obtain ⟨hK₁, hK₁W⟩ := isCompact_freeNewCore (marks := marks) hc ht ht2
  have hK₁W' : freeNewCore c marks t ⊆ coordDisc c (t ^ 6) := hK₁W.trans fun x hx =>
    ⟨hx.1, ball_subset_ball (by linarith [hp 6 25 (by norm_num), pow_pos ht 25]) hx.2⟩
  have hVK := IsFreeInput.mem_of_notMem_oldCore (t := t) hVs
  have hB₁ : Disjoint (markedWith c Mk marks (t ^ 40)) (freeNewCore c marks t) := by
    refine Set.disjoint_left.2 ?_
    rintro a (ha | ⟨i, rfl⟩) hK
    · exact Set.disjoint_left.1 hMks (hK₁W hK).1 ha
    · obtain ⟨ζ, ⟨hζ, hζm⟩, hζe⟩ := hK
      have hζt : ζ ∈ (c.coord 0).target := by
        rw [hc, mem_ball_zero_iff]
        linarith [hp 0 26 (by norm_num), pow_zero t]
      have hζv := congrArg (c.coord 0) hζe
      rw [(c.coord 0).right_inv hζt, (hmarkpt i).2] at hζv
      have := hζm i
      rw [hζv, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (pow_pos ht 40).ne'), sub_self,
        norm_zero] at this
      linarith [pow_pos ht 2]
  have hB₀ : ∀ x : SymmetricProductSpace X (m + 1), (∀ a ∈ points x, a ∈ freeOldCore c t) →
      (∃ a ∈ points x, coordOuter c (t ^ 6) a ∈ markedWith c Mk marks (t ^ 40)) → x ∈ V := by
    rintro x hx ⟨a, ha, haM | ⟨i, hi⟩⟩
    · obtain ⟨q, rfl⟩ := mk_surjective x
      obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
      exact hVB ⟨q, ⟨k, haM⟩, rfl⟩
    · refine absurd ?_ (hx a ha)
      rw [show a = freePoint c (t ^ 40) (marks i) from hi.symm]
      refine ⟨(hmarkpt i).1, mem_ball_zero_iff.2 ?_⟩
      rw [(hmarkpt i).2]
      linarith [hmark i, hp 5 32 (by norm_num), pow_pos ht 32]
  have hcoreB : ∀ q ∈ freeCore t K₃, ∀ a ∈ points (freeZoneChart c h.pos h.lt_half q),
      a ∉ markedWith c Mk marks (t ^ 40) := by
    intro q hq a ha
    obtain ⟨b, hb, a', ha', hbv, hav, hpts⟩ := h.points_eq (h.core_subset hq)
    obtain ⟨hx₃, ⟨hζ, hζ2⟩, u, ⟨hu, hu2⟩, huq⟩ := hq
    have hun : t ^ 32 ≤ ‖AngleTorus.chart torusCenter q.2.2‖ := by
      rw [← huq, (AngleTorus.chart torusCenter).right_inv]
      · exact hu
      · exact ⟨abs_lt.1 ((Complex.abs_re_le_norm u).trans_lt (by
            linarith [Real.pi_gt_three, hp 0 28 (by norm_num), pow_zero t])),
          abs_lt.1 ((Complex.abs_im_le_norm u).trans_lt (by
            linarith [Real.pi_gt_three, hp 0 28 (by norm_num), pow_zero t]))⟩
    rw [hpts, Multiset.mem_cons, Multiset.mem_cons] at ha
    rintro (haM | ⟨i, rfl⟩)
    · rcases ha with rfl | rfl | ha
      · exact Set.disjoint_left.1 hMks hb haM
      · exact Set.disjoint_left.1 hMks ha' haM
      · exact (hK₃far _ hx₃ a ha).2 haM
    · rcases ha with ha | ha | ha
      · have := hmark i
        rw [← (hmarkpt i).2, show freePoint c (t ^ 40) (marks i) = b from ha, hbv] at this
        linarith
      · have := hmark i
        rw [← (hmarkpt i).2, show freePoint c (t ^ 40) (marks i) = a' from ha, hav] at this
        linarith [hp 10 32 (by norm_num), pow_pos ht 32]
      · have := hfar _ hx₃ _ ha (hmarkpt i).1
        rw [(hmarkpt i).2] at this
        linarith [hmark i, hp 0 32 (by norm_num), pow_zero t, pow_pos ht 32]
  have hdata : IsNearlySymmetricData SymmetricProductSpace.mk (markedWith c Mk marks (t ^ 40)) ∅
      (freeNearDiagonal c marks t V) g :=
    ⟨isOpen_splitNearDiagonal _ _ _ hK₀ hK₀f hK₁ hK₁W' hVo,
      diagonal_subset_splitNearDiagonal _ _ _ hK₀f hK₁W' hVd,
      divisor_subset_splitNearDiagonal _ _ _ hK₀f hK₁W' hB₁ hB₀, disjoint_empty _, hg⟩
  obtain ⟨hV'o, hV'd, hV'B, -, -⟩ := isNearlySymmetricData_sdiff_zone _ _ _ _ _ _ _
    h.isCompact_core h.core_subset (fun q hq => hK₃nd _ hq.1) hdata hcoreB
  refine ⟨χ, _, freePath c h.pos h.lt_half χ χ₃ J, ht, ht2, hχI, hχ1, fun x hx => hχ0 x ?_,
    h.isNearlySymmetricPathFor_freePath hVd hVs hg hJ hχ hχI hχ0 hBt hhalf.le hμ hM
      (by linarith) hsize, hV'o, hV'd, hV'B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hK
    rcases hx with hx | ⟨i, hi⟩
    · exact hx (hK₁W hK)
    · obtain ⟨ζ, ⟨hζ, hζm⟩, rfl⟩ := hK
      rw [(c.coord 0).right_inv] at hi
      · linarith [hζm i]
      · rw [hc, mem_ball_zero_iff]
        linarith [hp 0 26 (by norm_num), pow_zero t]
  · intro x hx e he hen hem hcl
    exact notMem_closure_splitNearDiagonal (coordOuter c (t ^ 6)) _ _ hK₀f hK₁W' hVK hx
      (mem_interior_freeNewCore he hen hem) (closure_mono sdiff_subset hcl)
  · exact fun s hs y hy v => h.freePath_eq_I_band hVd hVs hg hJ hχ hχI hχ0 hBt hhalf.le hs hy v
  · intro s hs p h2 hnot v
    refine h.freePath_eq_I_many hVd hVs hg hJ hχ hχI hχ0 hBt hhalf.le hs h2 ?_ v
    rintro ⟨q, hq, hqp⟩
    obtain ⟨b, hb, a, ha, hbv, hav, hpts⟩ := h.points_eq (h.core_subset hq)
    obtain ⟨hx₃, ⟨hζ₁, hζ₂⟩, u, ⟨hu₁, hu₂⟩, huq⟩ := hq
    have hu : AngleTorus.chart torusCenter q.2.2 = u := by
      rw [← huq]
      refine (AngleTorus.chart torusCenter).right_inv ?_
      exact ⟨abs_lt.1 ((Complex.abs_re_le_norm u).trans_lt (by
          linarith [Real.pi_gt_three, hp 0 28 (by norm_num), pow_zero t, pow_pos ht 28])),
        abs_lt.1 ((Complex.abs_im_le_norm u).trans_lt (by
          linarith [Real.pi_gt_three, hp 0 28 (by norm_num), pow_zero t, pow_pos ht 28]))⟩
    rw [hqp] at hpts
    obtain ⟨j, hj⟩ := mem_points_mk.1 (show b ∈ points (SymmetricProductSpace.mk p) from
      hpts ▸ Multiset.mem_cons_self _ _)
    rw [points_mk_succAbove p j, hj, Multiset.cons_inj_right] at hpts
    obtain ⟨i, hi⟩ := mem_points_mk.1 (show a ∈
      points (SymmetricProductSpace.mk fun k => p (j.succAbove k)) from
      hpts ▸ Multiset.mem_cons_self _ _)
    rw [points_mk_succAbove _ i, show p (j.succAbove i) = a from hi,
      Multiset.cons_inj_right] at hpts
    refine hnot (j.succAbove i) j ⟨Fin.succAbove_ne j i, hi ▸ ha, hj ▸ hb, ?_, ?_, Or.inr ?_⟩
    · rw [show p (j.succAbove i) = a from hi, hav]
      exact ⟨hζ₁, hζ₂⟩
    · rw [hj, hbv, hu]
      exact ⟨hu₁, hu₂⟩
    · refine ⟨q.1, hx₃, SymmetricProductSpace.ext ?_⟩
      rw [points_appendPoint, points_mk_collapse, hpts]
  · exact fun s hs y hy v => h.freePath_eq_split hVd hVs hg hJ hχ hχI hχ0 hBt hhalf.le hs hy v
  · rintro s hs p i j ⟨hij, hi, hj, hni, hnj, hmem⟩ v w hw
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hij
    obtain ⟨hr, -⟩ := hothers (P := fun _ => True)
      (fun x hx => by
        obtain ⟨b, x₃, hp, hb, hK⟩ := hO'pts x hx
        exact ⟨b, x₃, hp, hb, hK, trivial⟩) p j i hmem
    obtain ⟨hrest, hpair⟩ := h.freePath_formula s hr hi hj hni hnj v w hw
    refine ⟨fun n hni' hnj' => ?_, ?_⟩
    · obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq hnj'
      obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq (fun e => hni' (congrArg j.succAbove e))
      exact hrest n
    · rw [show Stab.planeDeriv (c.coord 0) (p j) (w j) = _ from congrArg Prod.snd hpair,
        show Stab.planeDeriv (c.coord 0) (p (j.succAbove i)) (w (j.succAbove i)) = _ from
          congrArg Prod.fst hpair]
      exact product_conjI (q := (c.coord 0 (p (j.succAbove i)), c.coord 0 (p j))) _
        (isUnit_zoneTwist h hBt hhalf.le _ hni hnj) _
  · rintro s hs p i j ⟨hij, hi, hj, hni, hnj, hmem⟩ hmid v w hw
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hij
    obtain ⟨hr, h1⟩ := hothers (P := fun x => χ₃ x = 1)
      (fun x hx => by
        obtain ⟨b, x₃, hp, hb, h1, hK⟩ := hOK x hx
        exact ⟨b, x₃, hp, hb, hK, h1⟩) p j i hmem
    obtain ⟨-, hpair⟩ := h.freePath_formula s hr hi hj hni hnj v w hw
    have hu := isUnit_zoneTwist h hBt hhalf.le
      (SymmetricProductSpace.mk fun k => p (j.succAbove (i.succAbove k))) hni hnj
    rw [freeKappa_eq_one ht (by linarith) hmid, h1, one_mul, one_smul] at hpair hu
    rw [hpair]
    exact fderiv_sum_conjI (q := (c.coord 0 (p (j.succAbove i)), c.coord 0 (p j)))
      (contDiff_freeBeta t) (freeBeta_mem _ _) (by
        linarith [hni.1, hnj.2, hp 10 28 (by norm_num)])
      (norm_pos_iff.1 (by linarith [hni.1, pow_pos ht 10])) hu _

end Core

/-! ### The data -/

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}

/-- **Paths for small free pairs exist.** -/
theorem FreeSetup.hasFreeNeckModels (S : FreeSetup P A J j₀) : S.HasFreeNeckModels := by
  classical
  obtain ⟨J₀, ⟨hBf, hBoff, hVo, hVd, hVB, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨O, O', hOo, hΞO, hOO, hOV, hO'1, hW, hmodels⟩ := exists_freePaths S.target hVo hVd
    S.mem_nearDiagonal hg S.good.1 hBf S.disjoint_marked hVB (Ξ := ↑S.crossings)
    (Finset.finite_toSet _) S.points_crossing S.notMem_marked P.D.d_pos
  refine ⟨O, O', hOo, fun ξ hξ => hΞO hξ, hOO, hOV, hO'1, hW, fun τ hτ η hη => ?_⟩
  obtain ⟨hτ0, hτ1⟩ := id hτ
  have hμ := isFreeMarks_freeMark hτ hη
  -- the distance of the marks from the circles
  have hδ : ∃ δ > (0 : ℝ), ∀ i, ∀ e : ℂ, (lowerFn τ e = 0 ∨ upperFn τ e = 0) →
      δ ≤ ‖e - freeMark τ η i‖ := by
    have hcl : IsClosed {e : ℂ | lowerFn τ e = 0 ∨ upperFn τ e = 0} := by
      refine IsClosed.union (isClosed_eq (?_ : Continuous (lowerFn τ)) continuous_const)
        (isClosed_eq (?_ : Continuous (upperFn τ)) continuous_const)
      exacts [continuous_lowerFn, continuous_upperFn]
    have hex : ∀ i, ∃ δ > (0 : ℝ), ball (freeMark τ η i) δ ⊆
        {e : ℂ | lowerFn τ e = 0 ∨ upperFn τ e = 0}ᶜ := fun i =>
      Metric.isOpen_iff.1 hcl.isOpen_compl _ fun h =>
        h.elim (hμ.forms_ne_zero i).1 (hμ.forms_ne_zero i).2
    choose δ hδ0 hδ using hex
    refine ⟨min (δ 0) (min (δ 1) (δ 2)), lt_min (hδ0 0) (lt_min (hδ0 1) (hδ0 2)),
      fun i e he => ?_⟩
    have h1 : δ i ≤ ‖e - freeMark τ η i‖ := le_of_not_gt fun h =>
      hδ i (show e ∈ ball (freeMark τ η i) (δ i) by rwa [mem_ball, dist_eq_norm]) he
    refine le_trans ?_ h1
    fin_cases i
    exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  have hT : ∀ (a : ℝ) (n : ℕ) (b : ℝ), n ≠ 0 → 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, a * t ^ n < b :=
    fun a n b hn hb => (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => a * t ^ n).tendsto' 0 0
        (by simp [hn]))).eventually (Iio_mem_nhds hb)
  obtain ⟨B, -, hB⟩ := exists_deriv_freeBeta_le
  filter_upwards [hmodels (freeMark τ η), hT B 1 1 one_ne_zero one_pos, hT 1 2 δ two_ne_zero hδ0,
    hT 4 40 τ (by norm_num) hτ0, hT 3 14 (2 * τ) (by norm_num) (by linarith)] with t hmodel hBt hδt ht40 ht14
  obtain ⟨χ, V', J', ht, ht2, hχI, hχ1, hχ0, hJ', hV'o, hV'd, hV'B, hclos, hband, hmany, hsplit,
    hzone, hexact⟩ := hmodel
  rw [one_mul] at hδt
  have hderiv : ∀ r, |deriv (freeBeta t) r| ≤ 1 / t ^ 11 := fun r => by
    refine (hB t ht r).trans ?_
    rw [div_le_div_iff₀ (pow_pos ht 10) (pow_pos ht 11), pow_succ _ 10]
    nlinarith [pow_pos ht 10]
  have h : IsFreeScale τ (t ^ 40) :=
    ⟨pow_pos ht 40, hτ0.ne', (abs_of_pos hτ0).trans_le hτ1, by rwa [abs_of_pos hτ0]⟩
  set marked' := markedWith S.coord A.marked (freeMark τ η) (t ^ 40) with hmarked'
  have hmarkt : ∀ i, ((t ^ 40 : ℝ) : ℂ) * freeMark τ η i ∈ (S.coord.coord 0).target := fun i => by
    rw [S.target, mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_pos ht 40).le]
    have hn : ‖freeMark τ η i‖ ≤ 3 / τ := by
      fin_cases i
      · change ‖freeMark τ η 0‖ ≤ _
        rw [hμ.zero, norm_zero]
        positivity
      · exact (norm_lt_radius hτ0 hτ1 (Or.inl hμ.one.1.le)).le
      · exact (norm_lt_radius hτ0 hτ1 (Or.inr hμ.two.2.le)).le
    rw [le_div_iff₀ hτ0] at hn
    nlinarith [mul_le_mul_of_nonneg_left hn (pow_pos ht 40).le]
  have hcircle : ∀ e ∈ range (freeLower S.coord τ (t ^ 40)) ∪
      range (freeUpper S.coord τ (t ^ 40)),
      e ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 e‖ < 2 * t ^ 26 ∧
        ∀ i, t ^ 2 < ‖S.coord.coord 0 e / (t ^ 40 : ℝ) - freeMark τ η i‖ := by
    intro e he
    obtain ⟨z, hz, hzt, rfl⟩ := exists_of_mem_range_free S.target h hτ0 he
    obtain ⟨hzs, hzv⟩ := coord_freePoint hzt
    refine ⟨hzs, ?_, fun i => ?_⟩
    · rw [hzv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos ht 40).le]
      have hn := (norm_lt_radius hτ0 hτ1 (hz.imp le_of_eq le_of_eq)).le
      calc t ^ 40 * ‖z‖ ≤ t ^ 40 * (3 / τ) := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = t ^ 26 * (3 * t ^ 14) / τ := by ring
        _ < t ^ 26 * (2 * τ) / τ :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht14 (by positivity)) hτ0
        _ = 2 * t ^ 26 := by field_simp
    · rw [hzv, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (pow_pos ht 40).ne')]
      exact hδt.trans_le (hδ i z hz)
  have hcl : Disjoint (closure V')
      (torus (range ∘ Fin.cons (freeLower S.coord τ (t ^ 40)) P.D.lower) ∪
        torus (range ∘ Fin.cons (freeUpper S.coord τ (t ^ 40)) P.D.upper)) := by
    have key : ∀ (a : Fin P.D.d → Set P.D.Surface) (B : Set P.D.Surface),
        B ⊆ range (freeLower S.coord τ (t ^ 40)) ∪ range (freeUpper S.coord τ (t ^ 40)) →
        Disjoint (closure A.nearDiagonal) (torus a) →
        Disjoint (closure V') (torus (Fin.cons B a)) := by
      intro a B hB ha
      have hid : (fun k => coordOuter S.coord (t ^ 6) '' a k) = a := funext fun k => image_id _
      rw [← hid, torus_cons]
      refine Set.disjoint_right.2 ?_
      rintro _ ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hcircle e (hB he)
      exact hclos x (fun h' => Set.disjoint_left.1 ha h' hx) e h1 h2 h3
    rw [Fin.comp_cons, Fin.comp_cons, disjoint_union_right]
    exact ⟨key _ _ subset_union_left (A.disjoint_closure.mono_right subset_union_left),
      key _ _ subset_union_right (A.disjoint_closure.mono_right subset_union_right)⟩
  have hoff : Disjoint marked'
      (⋃ n, (range ∘ Fin.cons (freeLower S.coord τ (t ^ 40)) P.D.lower) n ∪
        (range ∘ Fin.cons (freeUpper S.coord τ (t ^ 40)) P.D.upper) n) := by
    rw [Fin.comp_cons, Fin.comp_cons, iUnion_cons_union]
    refine Set.disjoint_left.2 ?_
    rintro a (ha | ⟨i, rfl⟩) (hnew | hold)
    · exact Set.disjoint_left.1 S.disjoint_marked (hcircle a hnew).1 ha
    · exact Set.disjoint_left.1 hBoff ha hold
    · have := (hcircle _ hnew).2.2 i
      rw [(coord_freePoint (hmarkt i)).2,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (pow_pos ht 40).ne'), sub_self,
        norm_zero] at this
      linarith [pow_pos ht 2]
    · refine Set.disjoint_left.1 S.disjoint (coord_freePoint (hmarkt i)).1 (Or.inl ?_)
      obtain ⟨n, hn⟩ := mem_iUnion.1 hold
      exact hn.imp (fun h => mem_iUnion.2 ⟨n, h⟩) fun h => mem_iUnion.2 ⟨n, h⟩
  have hcircles : Disjoint (S.coord.coord 0).source
      (⋃ n, range (P.D.lower n) ∪ range (P.D.upper n)) := by
    rw [iUnion_union_distrib]
    exact S.disjoint.mono_right fun x hx => Or.inl hx
  have hregions : MeetsEveryRegion (range ∘ Fin.cons (freeLower S.coord τ (t ^ 40)) P.D.lower)
      (range ∘ Fin.cons (freeUpper S.coord τ (t ^ 40)) P.D.upper) marked' := by
    rw [Fin.comp_cons, Fin.comp_cons]
    refine meetsEveryRegion_free S.target h hτ0 hcircles ?_ A.meetsEveryRegion
      S.disjoint_marked (z₀ := P.z j₀) ?_ hμ
    · exact isClosed_iUnion_of_finite fun n => (P.D.isClosed_circles n).1.union
        (P.D.isClosed_circles n).2
    · show _ ⊆ connectedComponentIn (⋃ n, range (P.D.lower n) ∪ range (P.D.upper n))ᶜ _
      rw [iUnion_union_distrib]
      exact S.source_subset
  refine ⟨h, χ, freeBeta t,
    { marked := marked'
      nearDiagonal := V'
      metric := A.metric
      isData := ⟨(hBf.union (finite_range _)), hoff, hV'o, hV'd, hV'B,
        hcl.mono_left subset_closure, hg⟩
      meetsEveryRegion := hregions
      disjoint_closure := hcl
      w_mem := fun n => Fin.cases (Or.inr ⟨0, ?_⟩) (fun n => Or.inl (A.w_mem n)) n },
    J', ⟨ht, ht2, hJ', rfl, hχI, hχ1, hχ0, contDiff_freeBeta t, fun r => freeBeta_eq_one ht,
      fun r => freeBeta_eq_zero ht, freeBeta_mem t, hderiv, hband, hmany, hsplit, hzone, hexact⟩⟩
  show freePoint S.coord (t ^ 40) (freeMark τ η 0) = S.coord.point 0
  conv_rhs => rw [← (S.coord.coord 0).left_inv (S.coord.point_mem 0), S.coord.coord_point]
  rw [freePoint, hμ.zero, mul_zero]

end FloerAnalysis.Link

end
