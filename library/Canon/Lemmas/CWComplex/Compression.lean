import Canon.Lemmas.CobordismLow.CW.Puncture
import Canon.Lemmas.HomotopyGroup.SphereConnectivity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.TietzeExtension

/-!
# Compressing cubes into a skeleton

A map of a cube of dimension `k` into a CW complex is homotopic, relative to the points sent to
the `k`-skeleton, to a map into the `k`-skeleton.  The image lies in a finite subcomplex.  Over
the middle of a cell of greatest dimension `n > k` the map is replaced by a continuously
differentiable one, so it misses a point of the cell; the rest is pushed onto the other cells.

## Main results

* `CobordismGeneral.StructureGroup.exists_homotopicRel_of_cellMotion`: a motion in a top cell is a
  homotopy relative to the other cells.
* `CobordismGeneral.StructureGroup.exists_homotopicRel_map_zero_notMem_range`: a cube is moved
  off the centre of a top cell of larger dimension.
* `CobordismGeneral.StructureGroup.exists_homotopicRel_erase`: it is moved off the whole cell.
* `CobordismGeneral.StructureGroup.exists_homotopicRel_skeleton`: it is moved into the skeleton.
-/

open Set Metric Module Topology Topology.RelCWComplex unitInterval

namespace CobordismGeneral.StructureGroup

open CobordismLow

section Approximation

/-- A continuous map from a cube to a coordinate space of larger dimension is uniformly close to
one that omits the origin. -/
theorem exists_forall_ne_zero_near {k n : ℕ} (hkn : k < n) (f : C(Fin k → I, Fin n → ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : C(Fin k → I, Fin n → ℝ), (∀ x, ‖g x - f x‖ < ε) ∧ ∀ x, g x ≠ 0 := by
  choose P hP hPf using fun j : Fin n =>
    SphereConnectivity.exists_contDiff_approx_real
      ⟨fun x => f x j, (continuous_apply j).comp f.continuous⟩ (half_pos hε)
  let F : (Fin k → ℝ) → Fin n → ℝ := fun v j => P j v
  have hF : ContDiff ℝ 1 F := contDiff_pi.2 hP
  obtain ⟨z, hz, hzε⟩ := (hF.dense_compl_range_of_finrank_lt_finrank (by simpa using hkn)
    ).exists_mem_open isOpen_ball (⟨0, mem_ball_self (half_pos hε)⟩ :
      (ball (0 : Fin n → ℝ) (ε / 2)).Nonempty)
  refine ⟨⟨fun x => F (fun i => x i) - z,
    (hF.continuous.comp (by fun_prop)).sub continuous_const⟩, fun x => ?_,
    fun x h => hz ⟨fun i => x i, sub_eq_zero.1 h⟩⟩
  have hz' : ‖z‖ < ε / 2 := mem_ball_zero_iff.1 hzε
  have hF' : ‖F (fun i => x i) - f x‖ < ε / 2 := (pi_norm_lt_iff (half_pos hε)).2 fun j => by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hPf j x
  calc ‖F (fun i => x i) - z - f x‖ = ‖(F (fun i => x i) - f x) - z‖ := by
        rw [sub_right_comm]
    _ ≤ ‖F (fun i => x i) - f x‖ + ‖z‖ := norm_sub_le _ _
    _ < ε := by linarith

end Approximation

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  [DecidableEq (Σ n, cell C n)] {S : Finset (Σ n, cell C n)} {k n : ℕ} {i : cell C n}

/-- The pairs of a time and a point of the cube, with a point of the closed ball that the cell
sends to the image of the point of the cube. -/
abbrev CellLift (i : cell C n) (a : C(Fin k → I, X)) : Type :=
  {q : (I × (Fin k → I)) × closedBall (0 : Fin n → ℝ) 1 // map n i q.2.1 = a q.1.2}

/-- A motion in a cell of greatest dimension, fixed at time zero and on the boundary of the cell,
is a homotopy of a map into the subcomplex, relative to the points sent to the other cells. -/
theorem exists_homotopicRel_of_cellMotion (hS : IsClosedCells S)
    (he : (⟨n, i⟩ : Σ n, cell C n) ∈ S) (htop : ∀ f ∈ S, f.1 ≤ n)
    (a : C(Fin k → I, X)) (ha : ∀ y, a y ∈ cellUnion S)
    (F : CellLift i a → closedBall (0 : Fin n → ℝ) 1) (hF : Continuous F)
    (hzero : ∀ q, q.1.1.1 = 0 → F q = q.1.2)
    (hsphere : ∀ q, ‖q.1.2.1‖ = 1 → F q = q.1.2) :
    ∃ a' : C(Fin k → I, X), a.HomotopicRel a' {y | a y ∈ cellUnion (S.erase ⟨n, i⟩)} ∧
      ∀ y, a y ∈ cellUnion (S.erase ⟨n, i⟩) ∧ a' y = a y ∨
        ∃ q : CellLift i a, q.1.1 = (1, y) ∧ a' y = map n i (F q).1 := by
  set A : Set X := cellUnion (S.erase ⟨n, i⟩) with hA
  have : CompactSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcont : Continuous fun d : closedBall (0 : Fin n → ℝ) 1 => map n i d.1 :=
    (continuousOn n i).comp_continuous continuous_subtype_val fun d => d.2
  let R : Set ((I × (Fin k → I)) × closedBall (0 : Fin n → ℝ) 1) :=
    {q | map n i q.2.1 = a q.1.2}
  let M : R → X := fun q => map n i (F q).1
  have hfix : ∀ q : R, ‖q.1.2.1‖ = 1 → M q = a q.1.1.2 := fun q hq => by
    simp only [M, hsphere q hq]
    exact q.2
  have hwd : ∀ q q' : R, q.1.1 = q'.1.1 → M q = M q' := fun q q' hqq => by
    have hmap : map n i q.1.2.1 = map n i q'.1.2.1 := by rw [q.2, q'.2, hqq]
    rcases eq_or_mem_sphere_of_map_eq q.1.2.2 q'.1.2.2 hmap with h | ⟨h₁, h₂⟩
    · exact congrArg M (Subtype.ext (Prod.ext hqq (Subtype.ext h)))
    · rw [hfix q (mem_sphere_zero_iff_norm.1 h₁), hfix q' (mem_sphere_zero_iff_norm.1 h₂), hqq]
  have hcov : ∀ q : I × (Fin k → I), a q.2 ∈ A ∨ ∃ d, (q, d) ∈ R := fun q => by
    rcases cellUnion_eq_union_erase he ▸ ha q.2 with hq | hq
    · exact Or.inl hq
    · obtain ⟨d, hd, hdq⟩ := openCell_subset_closedCell _ _ hq
      exact Or.inr ⟨⟨d, hd⟩, hdq⟩
  obtain ⟨L, hL, hLR, hLA⟩ := exists_continuous_of_lifts (R := R) (A := {q | a q.2 ∈ A})
    (isClosed_eq (hcont.comp continuous_snd)
      (a.continuous.comp (continuous_snd.comp continuous_fst)))
    ((hS.erase htop).isCompact.isClosed.preimage (a.continuous.comp continuous_snd))
    (hcont.comp hF) hwd (f := fun q => a q.2) (a.continuous.comp continuous_snd)
    (fun q hq => hfix q (norm_eq_one_of_map_mem_cellUnion_erase q.1.2.2
      ((congrArg (· ∈ A) q.2).mpr hq))) hcov
  refine ⟨⟨fun y => L (1, y), hL.comp (by fun_prop)⟩, ⟨{
      toFun := L
      continuous_toFun := hL
      map_zero_left := fun y => ?_
      map_one_left := fun _ => rfl
      prop' := fun t y hy => hLA (t, y) hy }⟩, fun y => ?_⟩
  · rcases hcov (0, y) with hy | ⟨d, hd⟩
    · exact hLA _ hy
    · rw [hLR ⟨((0, y), d), hd⟩]
      exact (congrArg (fun d : closedBall (0 : Fin n → ℝ) 1 => map n i d.1)
        (hzero ⟨((0, y), d), hd⟩ rfl)).trans (show map n i d.1 = a y from hd)
  · rcases hcov (1, y) with hy | ⟨d, hd⟩
    · exact Or.inl ⟨hy, hLA (1, y) hy⟩
    · exact Or.inr ⟨⟨((1, y), d), hd⟩, rfl, hLR ⟨((1, y), d), hd⟩⟩

/-- A map of a cube of dimension `k` into a finite subcomplex with a cell of greatest dimension
`n > k` is homotopic to one that misses the centre of the cell, relative to the points sent to
the other cells. -/
theorem exists_homotopicRel_map_zero_notMem_range (hS : IsClosedCells S)
    (he : (⟨n, i⟩ : Σ n, cell C n) ∈ S) (htop : ∀ f ∈ S, f.1 ≤ n) (hkn : k < n)
    (a : C(Fin k → I, X)) (ha : ∀ y, a y ∈ cellUnion S) :
    ∃ a' : C(Fin k → I, X), (∀ y, a' y ∈ cellUnion S \ {map n i 0}) ∧
      a.HomotopicRel a' {y | a y ∈ cellUnion (S.erase ⟨n, i⟩)} := by
  have hhalf : closedBall (0 : Fin n → ℝ) (1 / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  -- the coordinates on the part of the cube sent to the middle of the cell
  let T : Set (Fin k → I) := a ⁻¹' (map n i '' closedBall 0 (1 / 2))
  have hT : IsClosed T := (((isCompact_closedBall (0 : Fin n → ℝ) (1 / 2)).image_of_continuousOn
    ((continuousOn n i).mono (hhalf.trans ball_subset_closedBall))).isClosed).preimage
    a.continuous
  have hTsymm : ∀ y ∈ T, a y ∈ (map n i).target := by
    rintro y ⟨d, hd, hdy⟩
    exact hdy ▸ (map n i).map_source ((source_eq n i).symm ▸ hhalf hd)
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hT
    ⟨fun y : T => (map n i).symm (a y.1), (continuousOn_symm n i).comp_continuous
      (a.continuous.comp continuous_subtype_val) fun y => hTsymm y.1 y.2⟩
  have hfT : ∀ y (d : Fin n → ℝ), ‖d‖ ≤ 1 / 2 → map n i d = a y → f y = d := fun y d hd hdy => by
    have hy : y ∈ T := ⟨d, mem_closedBall_zero_iff.2 hd, hdy⟩
    have h := DFunLike.congr_fun hf ⟨y, hy⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk] at h
    rw [h, ← hdy, (map n i).left_inv ((source_eq n i).symm ▸ hhalf (mem_closedBall_zero_iff.2 hd))]
  obtain ⟨g, hgf, hg₀⟩ := exists_forall_ne_zero_near hkn f (by norm_num : (0 : ℝ) < 1 / 8)
  -- the cut-off, one near the centre and zero outside the middle
  let w : (Fin n → ℝ) → ℝ := fun d => max 0 (min 1 (2 - 4 * ‖d‖))
  let F : CellLift i a → Fin n → ℝ := fun q =>
    q.1.2.1 + ((q.1.1.1 : ℝ) * w q.1.2.1) • (g q.1.1.2 - q.1.2.1)
  have hw : ∀ q : CellLift i a, 1 / 2 ≤ ‖q.1.2.1‖ → F q = q.1.2.1 := fun q hq => by
    have hw0 : w q.1.2.1 = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [F, hw0]
  have hdist : ∀ q : CellLift i a, ‖F q - q.1.2.1‖ ≤ 1 / 8 := fun q => by
    rcases le_total (1 / 2) ‖q.1.2.1‖ with h | h
    · simp [hw q h]
    · have h0 : 0 ≤ (q.1.1.1 : ℝ) * w q.1.2.1 := mul_nonneg q.1.1.1.2.1 (le_max_left _ _)
      have h1 : (q.1.1.1 : ℝ) * w q.1.2.1 ≤ 1 :=
        mul_le_one₀ q.1.1.1.2.2 (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
      calc ‖F q - q.1.2.1‖ = (q.1.1.1 : ℝ) * w q.1.2.1 * ‖g q.1.1.2 - q.1.2.1‖ := by
            simp only [F, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
        _ ≤ 1 * (1 / 8) := mul_le_mul h1 (hfT _ _ h q.2 ▸ (hgf _).le) (norm_nonneg _) zero_le_one
        _ = 1 / 8 := one_mul _
  have hball : ∀ q : CellLift i a, F q ∈ closedBall (0 : Fin n → ℝ) 1 := fun q => by
    rcases le_total (1 / 2) ‖q.1.2.1‖ with h | h
    · rw [hw q h]
      exact q.1.2.2
    · refine mem_closedBall_zero_iff.2 ?_
      linarith [hdist q, norm_le_norm_add_norm_sub' (F q) q.1.2.1]
  obtain ⟨b, hab, hb⟩ := exists_homotopicRel_of_cellMotion hS he htop a ha
    (fun q => ⟨F q, hball q⟩) (Continuous.subtype_mk (by simp only [F, w]; fun_prop) _)
    (fun q hq => Subtype.ext (by simp [F, hq]))
    (fun q hq => Subtype.ext (hw q (by rw [hq]; norm_num)))
  refine ⟨b, fun y => ?_, hab⟩
  rcases hb y with ⟨hy, hby⟩ | ⟨q, hq, hby⟩
  · rw [hby]
    exact ⟨ha y, fun h => notMem_cellUnion_erase (S := S) (e := ⟨n, i⟩)
      (map_zero_mem_openCell n i) (h ▸ hy)⟩
  rw [hby]
  refine ⟨?_, fun h => ?_⟩
  · have hr := hball q
    rw [← ball_union_sphere] at hr
    rcases hr with hr | hr
    · exact cellUnion_eq_union_erase he ▸ Or.inr ⟨_, hr, rfl⟩
    · exact cellUnion_eq_union_erase he ▸
        Or.inl (cellFrontier_subset_cellUnion_erase hS he ⟨_, hr, rfl⟩)
  · rcases eq_or_mem_sphere_of_map_eq (hball q) (mem_closedBall_self zero_le_one) h with h0 | h0
    · rcases le_total ‖q.1.2.1‖ (1 / 4) with h4 | h4
      · have hw1 : w q.1.2.1 = 1 := by
          simp only [w]
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        exact hg₀ y (by simpa [F, hw1, hq] using h0)
      · have hd := hdist q
        rw [h0, zero_sub, norm_neg] at hd
        linarith
    · simpa using h0.2

/-- A map of a cube of dimension `k` into a finite subcomplex with a cell of greatest dimension
`n > k` is homotopic to one into the other cells, relative to the points sent to them. -/
theorem exists_homotopicRel_erase (hS : IsClosedCells S)
    (he : (⟨n, i⟩ : Σ n, cell C n) ∈ S) (htop : ∀ f ∈ S, f.1 ≤ n) (hkn : k < n)
    (a : C(Fin k → I, X)) (ha : ∀ y, a y ∈ cellUnion S) :
    ∃ a' : C(Fin k → I, X), (∀ y, a' y ∈ cellUnion (S.erase ⟨n, i⟩)) ∧
      a.HomotopicRel a' {y | a y ∈ cellUnion (S.erase ⟨n, i⟩)} := by
  obtain ⟨b, hb, hab⟩ := exists_homotopicRel_map_zero_notMem_range hS he htop hkn a ha
  have hne : ∀ q : CellLift i b, q.1.2.1 ≠ 0 := fun q h =>
    (hb q.1.1.2).2 (q.2.symm.trans (congrArg (map n i) h))
  obtain ⟨c, hbc, hc⟩ := exists_homotopicRel_of_cellMotion hS he htop b (fun y => (hb y).1)
    (fun q => ⟨radialPush (q.1.1.1 : ℝ) q.1.2.1,
      radialPush_mem_closedBall (hne q) q.1.2.2 q.1.1.1.2.1 q.1.1.1.2.2⟩)
    (Continuous.subtype_mk (continuousOn_radialPush.comp_continuous
      (f := fun q : CellLift i b => ((q.1.1.1 : ℝ), q.1.2.1)) (by fun_prop) hne) _)
    (fun q hq => Subtype.ext (by simp [hq, radialPush_zero]))
    (fun q hq => Subtype.ext (radialPush_of_norm_eq_one _ hq))
  refine ⟨c, fun y => ?_, ?_⟩
  · rcases hc y with ⟨hy, hcy⟩ | ⟨q, hq, hcy⟩
    · rwa [hcy]
    · rw [hcy]
      refine cellFrontier_subset_cellUnion_erase hS he ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [norm_radialPush q.1.1.1.2 (hne q)]
      simp [hq]
  · obtain ⟨hab⟩ := hab
    obtain ⟨hbc⟩ := hbc
    have hbc' : b.HomotopicRel c {y | a y ∈ cellUnion (S.erase ⟨n, i⟩)} :=
      ⟨{ toHomotopy := hbc.toHomotopy
         prop' := fun t y hy => hbc.eq_fst t
           ((congrArg (· ∈ cellUnion (S.erase ⟨n, i⟩)) (hab.fst_eq_snd hy)).mp hy) }⟩
    exact ContinuousMap.HomotopicRel.trans ⟨hab⟩ hbc'

/-- **Compression.** A map of the cube of dimension `k` into a CW complex is homotopic, relative
to the points sent to the `k`-skeleton, to a map into the `k`-skeleton. -/
theorem exists_homotopicRel_skeleton {X : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {k : ℕ} (a : C(Fin k → I, X)) :
    ∃ a' : C(Fin k → I, X), range a' ⊆ (skeleton (univ : Set X) (k : ℕ∞) : Set X) ∧
      a.HomotopicRel a' {y | a y ∈ (skeleton (univ : Set X) (k : ℕ∞) : Set X)} := by
  classical
  obtain ⟨S, hS, hSa⟩ := exists_isClosedCells_of_isCompact (C := (univ : Set X))
    (isCompact_range a.continuous) (subset_univ _)
  induction hm : S.card using Nat.strong_induction_on generalizing S a with
  | _ m ih =>
    subst hm
    by_cases hle : ∀ e ∈ S, e.1 ≤ k
    · refine ⟨a, fun x hx => ?_, ContinuousMap.HomotopicRel.refl a⟩
      obtain ⟨e, he, hxe⟩ := mem_cellUnion.1 (hSa hx)
      exact skeleton_mono (by exact_mod_cast hle e he) (openCell_subset_skeleton e.1 e.2 hxe)
    · obtain ⟨f, hf, hfk⟩ : ∃ f ∈ S, k < f.1 := by simpa only [not_forall, not_le, exists_prop]
        using hle
      obtain ⟨⟨n, i⟩, he, htop⟩ := Finset.exists_max_image S (fun e => e.1) ⟨f, hf⟩
      have hkn : k < n := hfk.trans_le (htop f hf)
      obtain ⟨b, hb, hab⟩ :=
        exists_homotopicRel_erase hS he htop hkn a fun y => hSa ⟨y, rfl⟩
      obtain ⟨c, hc, hbc⟩ := ih _ (Finset.card_erase_lt_of_mem he) b (S.erase ⟨n, i⟩)
        (hS.erase htop) (range_subset_iff.2 hb) rfl
      have hsub : ∀ y, a y ∈ (skeleton (univ : Set X) (k : ℕ∞) : Set X) →
          a y ∈ cellUnion (S.erase ⟨n, i⟩) := fun y hy => by
        rcases cellUnion_eq_union_erase he ▸ hSa ⟨y, rfl⟩ with h | h
        · exact h
        · exact absurd h (disjoint_left.1 (disjoint_skeleton_openCell (C := (univ : Set X))
            (n := (k : ℕ∞)) (j := i) (by exact_mod_cast hkn)) hy)
      obtain ⟨hab⟩ := hab
      obtain ⟨hbc⟩ := hbc
      have hab' : a.HomotopicRel b {y | a y ∈ (skeleton (univ : Set X) (k : ℕ∞) : Set X)} :=
        ⟨{ toHomotopy := hab.toHomotopy, prop' := fun t y hy => hab.eq_fst t (hsub y hy) }⟩
      have hbc' : b.HomotopicRel c {y | a y ∈ (skeleton (univ : Set X) (k : ℕ∞) : Set X)} :=
        ⟨{ toHomotopy := hbc.toHomotopy
           prop' := fun t y hy => hbc.eq_fst t
             ((congrArg (· ∈ (skeleton (univ : Set X) (k : ℕ∞) : Set X))
               (hab.fst_eq_snd (hsub y hy))).mp hy) }⟩
      exact ⟨c, hc, hab'.trans hbc'⟩

end CobordismGeneral.StructureGroup
