import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Flat
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Iterate

/-!
# Iterates of a clutched bundle

The disk bundle over the interval that is clutched by a diffeomorphism `g` has as its `N`-fold
iterate the bundle clutched by `g ^ N`.

## Main results

* `ComplementaryLemmas.isDiskBundleMap_flat`: maps of disk bundles with a global coordinate.
* `ComplementaryLemmas.isIterate_clutched`: the iterates of a clutched bundle.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

section Map

variable {EB HB EB' HB' : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {J : ModelWithCorners ℝ EB HB} {J' : ModelWithCorners ℝ EB' HB'} {B B' : Type*}
  [TopologicalSpace B] [TopologicalSpace B'] [ChartedSpace HB B] [ChartedSpace HB' B'] {d : ℕ}
  {ι ι' : Type} {U : ι → TopologicalSpace.Opens B} {indexAt : B → ι}
  {mem_at : ∀ b, b ∈ U (indexAt b)} {h : ι → diffDiskBoundary d}
  {U' : ι' → TopologicalSpace.Opens B'} {indexAt' : B' → ι'} {mem_at' : ∀ b, b ∈ U' (indexAt' b)}
  {h' : ι' → diffDiskBoundary d}

/-- A smooth map of the bases and a diffeomorphism of the disk give a map of disk bundles with a
global coordinate. -/
theorem isDiskBundleMap_flat {φ : B → B'} (hφ : ContMDiff J J' ∞ φ) (m : diffDiskBoundary d) :
    IsDiskBundleMap (DiskBundle.flat J U indexAt mem_at h)
      (DiskBundle.flat J' U' indexAt' mem_at' h') φ fun x ↦ ⟨φ x.proj,
        (h' (indexAt' (φ x.proj)) * m * (h (indexAt x.proj))⁻¹ :
          Equiv.Perm (EuclideanSpace ℝ (Fin d))) x.2⟩ where
  contMDiff := by
    obtain ⟨ψ, hψ⟩ := m.2.1
    have h1 := ((DiskBundle.flatDiffeomorph J' U' indexAt' mem_at' h').contMDiff.comp
      (hφ.prodMap ψ.contMDiff)).comp (DiskBundle.flatDiffeomorph J U indexAt mem_at h).symm.contMDiff
    refine h1.congr fun x ↦ ?_
    simp only [hψ]
    rfl
  proj _ := rfl
  fibre b := ⟨h' (indexAt' (φ b)) * m * (h (indexAt b))⁻¹, fun _ ↦ rfl⟩

end Map

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant 1) B] {d : ℕ}
  (cube : Diffeomorph (modelWithCornersEuclideanQuadrant 1)
    (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓡∂ 1) B (I^(Fin 1)) ∞)

/-- The position of a point of the base in the interval. -/
def position : C(B, I) :=
  ⟨fun b ↦ cube b 0, (continuous_apply 0).comp cube.continuous⟩

/-- A point over the boundary of the interval has position `0` or `1`. -/
theorem position_eq {b : B} (hb : cube b ∈ Cube.boundary (Fin 1)) :
    position cube b = 0 ∨ position cube b = 1 := by
  obtain ⟨i, hi⟩ := hb
  rwa [Subsingleton.elim i 0] at hi

/-- A clutched bundle is standard over the boundary of the interval. -/
theorem isStandardOn_clutched (g : diffDiskBoundary d) :
    (DiskBundle.clutched (modelWithCornersEuclideanQuadrant 1) (position cube) g).IsStandardOn
      (cube ⁻¹' Cube.boundary (Fin 1)) := by
  intro b hb b' hb' h
  replace h : if decide (1 / 2 ≤ (position cube b' : ℝ)) then 1 / 3 < (position cube b : ℝ) else
    (position cube b : ℝ) < 2 / 3 := (DiskBundle.mem_baseSet_clutched _).1 h
  suffices hi : decide (1 / 2 ≤ (position cube b' : ℝ)) = decide (1 / 2 ≤ (position cube b : ℝ)) by
    change (if decide (1 / 2 ≤ (position cube b' : ℝ)) then g else 1) *
      (if decide (1 / 2 ≤ (position cube b : ℝ)) then g else 1)⁻¹ = 1
    rw [hi, mul_inv_cancel]
  rcases position_eq cube hb with h0 | h0 <;> rcases position_eq cube hb' with h1 | h1
  · rw [h0, h1]
  · norm_num [h0, h1] at h
  · norm_num [h0, h1] at h
  · rw [h0, h1]

/-- The `N`-fold iterate of the bundle clutched by `g` is the bundle clutched by `g ^ N`. -/
theorem isIterate_clutched (g : diffDiskBoundary d) {N : ℕ} (hN : 0 < N) :
    DiskBundle.IsIterate cube N (DiskBundle.clutched _ (position cube) g)
      (DiskBundle.clutched _ (position cube) (g ^ N)) := by
  have hs (j : Fin N) : ContMDiff (modelWithCornersEuclideanQuadrant 1)
      (modelWithCornersEuclideanQuadrant 1) ∞
      fun b ↦ cube.symm (DiskBundle.cubeSlab N j (cube b)) :=
    cube.symm.contMDiff.comp ((contMDiff_cubeSlab j).comp cube.contMDiff)
  have hp (j : Fin N) (b : B) : (position cube (cube.symm (DiskBundle.cubeSlab N j (cube b))) : ℝ) =
      ((j : ℕ) + position cube b) / N := by
    change (cube (cube.symm (DiskBundle.cubeSlab N j (cube b))) 0 : ℝ) = _
    rw [cube.apply_symm_apply, cubeSlab_zero]
    rfl
  let Z := DiskBundle.clutched (modelWithCornersEuclideanQuadrant 1) (position cube) g
  let Z' := DiskBundle.clutched (modelWithCornersEuclideanQuadrant 1) (position cube) (g ^ N)
  have hΦ (j : Fin N) : IsDiskBundleMap Z Z' _ _ :=
    isDiskBundleMap_flat (hs j) ((g ^ (j : ℕ))⁻¹)
  refine ⟨_, isStandardOn_clutched cube g, isStandardOn_clutched cube _, hΦ, fun y ↦ ?_, ?_,
    eq_iff_of_wall hΦ ?_⟩
  · obtain ⟨j, t, ht⟩ := exists_cubeSlab_eq (cube y.proj) hN
    refine ⟨j, (hΦ j).exists_eq (b := cube.symm t) ?_⟩
    rw [cube.apply_symm_apply, ht, cube.symm_apply_apply]
  · intro j b v h
    have hj : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have h0 := (position cube b).2.1
    have h1 := (position cube b).2.2
    have h2 := hp j b
    suffices hg : (if decide (1 / 2 ≤ (position cube (cube.symm (DiskBundle.cubeSlab N j (cube b))) :
        ℝ)) then g ^ N else 1) * (g ^ (j : ℕ))⁻¹ *
        (if decide (1 / 2 ≤ (position cube b : ℝ)) then g else 1)⁻¹ = 1 from
      congrArg (fun m : diffDiskBoundary d ↦ (m : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v) hg
    have h4 : (position cube (cube.symm (DiskBundle.cubeSlab N j (cube b))) : ℝ) * N =
        (j : ℕ) + position cube b := by rw [h2, div_mul_cancel₀ _ hN']
    have h5 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rcases position_eq cube h with h3 | h3
    · replace h3 : (position cube (cube.symm (DiskBundle.cubeSlab N j (cube b))) : ℝ) = 0 :=
        congrArg Subtype.val h3
      rw [h3, zero_mul] at h4
      have hj0 : (j : ℕ) = 0 := by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = 0)
      have hb0 : (position cube b : ℝ) = 0 := by linarith
      norm_num [h3, hj0, hb0]
    · replace h3 : (position cube (cube.symm (DiskBundle.cubeSlab N j (cube b))) : ℝ) = 1 :=
        congrArg Subtype.val h3
      rw [h3, one_mul] at h4
      have hb1 : (position cube b : ℝ) = 1 := by linarith
      have hj1 : N = (j : ℕ) + 1 := by exact_mod_cast (by linarith : (N : ℝ) = (j : ℕ) + 1)
      have hg : g ^ N = g * g ^ (j : ℕ) := (congrArg (g ^ ·) hj1).trans (pow_succ' g j)
      norm_num [h3, hb1, hg]
  · intro j j' b b' v hj hb hb' h
    have h1 : cube.symm (DiskBundle.cubeSlab N j (cube b)) =
        cube.symm (DiskBundle.cubeSlab N j' (cube b')) :=
      congrArg cube.symm (cubeSlab_eq_cubeSlab j _ hj hb hb' h)
    refine DiskBundle.ext_totalSpace h1 ?_
    have hb1 : (position cube b : ℝ) = 1 := congrArg Subtype.val hb
    have hb0 : (position cube b' : ℝ) = 0 := congrArg Subtype.val hb'
    have hg : g ^ (j' : ℕ) = g * g ^ (j : ℕ) := by rw [hj, pow_succ']
    suffices hm : (if decide (1 / 2 ≤ (position cube (cube.symm (DiskBundle.cubeSlab N j (cube b))) :
        ℝ)) then g ^ N else 1) * (g ^ (j : ℕ))⁻¹ *
        (if decide (1 / 2 ≤ (position cube b : ℝ)) then g else 1)⁻¹ =
        (if decide (1 / 2 ≤ (position cube (cube.symm (DiskBundle.cubeSlab N j' (cube b'))) :
        ℝ)) then g ^ N else 1) * (g ^ (j' : ℕ))⁻¹ *
        (if decide (1 / 2 ≤ (position cube b' : ℝ)) then g else 1)⁻¹ from
      congrArg (fun m : diffDiskBoundary d ↦ (m : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v) hm
    rw [h1]
    norm_num [hb0, hb1, hg, mul_assoc]

end ComplementaryLemmas
