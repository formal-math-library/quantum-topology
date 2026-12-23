import Canon.Lemmas.ComplementaryLemmas.DiskBundle.CubeSlab
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Trivial

/-!
# Iterates of iterates

The `M`-fold iterate of the `N`-fold iterate of a disk bundle over the cube is its `M N`-fold
iterate.

## Main results

* `ComplementaryLemmas.IsDiskBundleMap.comp`: maps of disk bundles compose.
* `ComplementaryLemmas.isIterate_mul`: the iterate of an iterate is an iterate.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

section Map

variable {EB HB EB' HB' EC HC : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC] {J : ModelWithCorners ℝ EB HB}
  {J' : ModelWithCorners ℝ EB' HB'} {K : ModelWithCorners ℝ EC HC} {B B' C : Type*}
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace C] [ChartedSpace HB B]
  [ChartedSpace HB' B'] [ChartedSpace HC C] {d : ℕ} {Z : _root_.DiskBundle J B d}
  {Z' : _root_.DiskBundle J' B' d} {Z'' : _root_.DiskBundle K C d}

/-- Maps of disk bundles compose. -/
theorem IsDiskBundleMap.comp {φ : B → B'} {ψ : B' → C}
    {Φ : Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
    {Ψ : Z'.toFiberBundleCore.TotalSpace → Z''.toFiberBundleCore.TotalSpace}
    (hΨ : IsDiskBundleMap Z' Z'' ψ Ψ) (hΦ : IsDiskBundleMap Z Z' φ Φ) :
    IsDiskBundleMap Z Z'' (ψ ∘ φ) (Ψ ∘ Φ) where
  contMDiff := hΨ.contMDiff.comp hΦ.contMDiff
  proj x := (hΨ.proj _).trans (congrArg ψ (hΦ.proj x))
  fibre b := by
    obtain ⟨g, hg⟩ := hΦ.fibre b
    obtain ⟨g', hg'⟩ := hΨ.fibre (φ b)
    refine ⟨g' * g, fun v ↦ ?_⟩
    have h : Φ ⟨b, v⟩ = ⟨φ b, (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v⟩ :=
      DiskBundle.ext_totalSpace (hΦ.proj _) (hg v)
    exact (congrArg (fun x : Z'.toFiberBundleCore.TotalSpace ↦
      (show EuclideanSpace ℝ (Fin d) from (Ψ x).2)) h).trans (hg' _)

/-- A map of disk bundles is onto on the fibres. -/
theorem IsDiskBundleMap.exists_eq {φ : B → B'}
    {Φ : Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
    (h : IsDiskBundleMap Z Z' φ Φ) {b : B} {y : Z'.toFiberBundleCore.TotalSpace}
    (hb : φ b = y.proj) : ∃ x, Φ x = y := by
  obtain ⟨g, hg⟩ := h.fibre b
  refine ⟨⟨b, (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))).symm y.2⟩,
    DiskBundle.ext_totalSpace ((h.proj _).trans hb) ((hg _).trans (Equiv.apply_symm_apply _ _))⟩

/-- A smooth map of the bases gives a map of trivial disk bundles. -/
theorem isDiskBundleMap_trivial {φ : B → B'} (hφ : ContMDiff J J' ∞ φ) :
    IsDiskBundleMap (DiskBundle.trivial J B d) (DiskBundle.trivial J' B' d) φ
      fun x ↦ ⟨φ x.proj, x.2⟩ where
  contMDiff := by
    have h1 : ContMDiff (J.prod (𝓡 d)) (J'.prod (𝓡 d)) ∞
        (Prod.map φ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :=
      hφ.prodMap contMDiff_id
    exact ((DiskBundle.trivialDiffeomorph J' B' d).contMDiff.comp h1).comp
      (DiskBundle.trivialDiffeomorph J B d).symm.contMDiff
  proj _ := rfl
  fibre _ := ⟨1, fun _ ↦ rfl⟩

end Map

variable {k d : ℕ} [NeZero k] {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanQuadrant k) B]
  {cube : Diffeomorph (modelWithCornersEuclideanQuadrant k)
    (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1) B (I^(Fin k)) ∞} {M N : ℕ}
  {Z Z' Z'' : _root_.DiskBundle (modelWithCornersEuclideanQuadrant k) B d}

/-- The position in the cube of the image of a point under a map of an iteration. -/
theorem IsIteration.cube_proj
    {Φ : Fin N → Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
    (h : IsIteration cube N Z Z' Φ) (j : Fin N) (x) :
    cube (Φ j x).proj = DiskBundle.cubeSlab N j (cube x.proj) := by
  rw [(h.isDiskBundleMap j).proj, cube.apply_symm_apply]

/-- Two copies are glued at the points over the wall between them. -/
theorem IsIteration.wall
    {Φ : Fin N → Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
    (h : IsIteration cube N Z Z' Φ) (j j' : Fin N) (b b' : B) (v : EuclideanSpace ℝ (Fin d))
    (hj : (j' : ℕ) = j + 1) (hb : cube b 0 = 1) (hb' : cube b' 0 = 0)
    (hi : ∀ i, i ≠ 0 → cube b i = cube b' i) : Φ j ⟨b, v⟩ = Φ j' ⟨b', v⟩ :=
  (h.eq_iff j j' b b' v v).2 ⟨rfl, by rw [hb, hb', hj]; simp, hi⟩

/-- If maps of disk bundles agree over the walls between neighbouring slabs, then two points are
identified only there. -/
theorem eq_iff_of_wall
    {Φ : Fin N → Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
    (h : ∀ j, IsDiskBundleMap Z Z' (fun b ↦ cube.symm (DiskBundle.cubeSlab N j (cube b))) (Φ j))
    (hw : ∀ (j j' : Fin N) b b' v, (j' : ℕ) = j + 1 → cube b 0 = 1 → cube b' 0 = 0 →
      (∀ i, i ≠ 0 → cube b i = cube b' i) → Φ j ⟨b, v⟩ = Φ j' ⟨b', v⟩) (j j' : Fin N) (b b' : B)
    (v v' : EuclideanSpace ℝ (Fin d)) : Φ j ⟨b, v⟩ = Φ j' ⟨b', v'⟩ ↔ v = v' ∧
      ((j : ℕ) + cube b 0 : ℝ) = (j' : ℕ) + cube b' 0 ∧ ∀ i, i ≠ 0 → cube b i = cube b' i := by
  have key (j j' : Fin N) (b b' : B) (hjj : (j : ℕ) ≤ j')
      (h0 : ((j : ℕ) + cube b 0 : ℝ) = (j' : ℕ) + cube b' 0)
      (hi : ∀ i, i ≠ 0 → cube b i = cube b' i) (v : EuclideanSpace ℝ (Fin d)) :
      Φ j ⟨b, v⟩ = Φ j' ⟨b', v⟩ := by
    have h1 := (cube b 0).2.2
    have h2 := (cube b' 0).2.1
    rcases hjj.eq_or_lt with h3 | h3
    · obtain rfl : j = j' := Fin.ext h3
      have h4 : cube b = cube b' := funext fun i ↦ by
        rcases eq_or_ne i 0 with rfl | h4
        · exact Subtype.ext (add_left_cancel h0)
        · exact hi i h4
      rw [cube.injective h4]
    · have h4 : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast h3
      exact hw j j' b b' v (by exact_mod_cast (by linarith : ((j' : ℕ) : ℝ) = (j : ℕ) + 1))
        (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith))
        (Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)) hi
  have key' (h0 : ((j : ℕ) + cube b 0 : ℝ) = (j' : ℕ) + cube b' 0)
      (hi : ∀ i, i ≠ 0 → cube b i = cube b' i) : Φ j ⟨b, v⟩ = Φ j' ⟨b', v⟩ :=
    (le_total (j : ℕ) j').elim (key j j' b b' · h0 hi v)
      fun hj ↦ (key j' j b' b hj h0.symm (fun i h ↦ (hi i h).symm) v).symm
  constructor
  · intro hv
    have h1 : DiskBundle.cubeSlab N j (cube b) = DiskBundle.cubeSlab N j' (cube b') :=
      cube.symm.injective (((h j).proj _).symm.trans ((congrArg _ hv).trans ((h j').proj _)))
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
    have h0 : ((j : ℕ) + cube b 0 : ℝ) = (j' : ℕ) + cube b' 0 := by
      have := congrArg (fun t : I^(Fin k) ↦ (t 0 : ℝ)) h1
      simp only [cubeSlab_zero] at this
      exact (div_left_inj' hN).1 this
    have hi (i) (hi : i ≠ 0) : cube b i = cube b' i := by
      rw [← cubeSlab_of_ne j (cube b) hi, h1, cubeSlab_of_ne _ _ hi]
    refine ⟨?_, h0, hi⟩
    obtain ⟨g, hg⟩ := (h j').fibre b'
    have h2 : (show EuclideanSpace ℝ (Fin d) from (Φ j' ⟨b', v⟩).2) = (Φ j' ⟨b', v'⟩).2 := by
      rw [← key' h0 hi, hv]
    exact (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))).injective
      ((hg v).symm.trans (h2.trans (hg v')))
  · rintro ⟨rfl, h0, hi⟩
    exact key' h0 hi

/-- An iteration of an iteration is an iteration. -/
theorem IsIteration.comp
    {Φ : Fin N → Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
    {Ψ : Fin M → Z'.toFiberBundleCore.TotalSpace → Z''.toFiberBundleCore.TotalSpace}
    (hΨ : IsIteration cube M Z' Z'' Ψ) (hΦ : IsIteration cube N Z Z' Φ) :
    IsIteration cube (M * N) Z Z'' fun l ↦
      Ψ (finProdFinEquiv.symm l).1 ∘ Φ (finProdFinEquiv.symm l).2 := by
  have hd (l : Fin (M * N)) : IsDiskBundleMap Z Z''
      (fun b ↦ cube.symm (DiskBundle.cubeSlab (M * N) l (cube b)))
      (Ψ (finProdFinEquiv.symm l).1 ∘ Φ (finProdFinEquiv.symm l).2) := by
    have h := (hΨ.isDiskBundleMap (finProdFinEquiv.symm l).1).comp
      (hΦ.isDiskBundleMap (finProdFinEquiv.symm l).2)
    convert h using 1
    funext b
    simp only [comp_apply, cube.apply_symm_apply, cubeSlab_cubeSlab, Prod.mk.eta,
      Equiv.apply_symm_apply]
  refine ⟨hΦ.isStandardOn, hΨ.isStandardOn_iterate, hd, fun y ↦ ?_, fun l b v hl ↦ ?_,
    eq_iff_of_wall hd fun l l' b b' v hl hb hb' h ↦ ?_⟩
  · obtain ⟨i, x, rfl⟩ := hΨ.exists_eq y
    obtain ⟨j, x, rfl⟩ := hΦ.exists_eq x
    exact ⟨finProdFinEquiv (i, j), x, by simp only [Equiv.symm_apply_apply, comp_apply]⟩
  · have h1 := hΨ.boundary (finProdFinEquiv.symm l).1 _
      (Φ (finProdFinEquiv.symm l).2 ⟨b, v⟩).2 hl
    refine h1.trans (hΦ.boundary _ b v (mem_boundary_of_cubeSlab (finProdFinEquiv.symm l).1 _ ?_))
    rw [← hΨ.cube_proj]
    exact hl
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective l
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective l'
    simp only [finProdFinEquiv_apply_val, Equiv.symm_apply_apply, comp_apply] at hl ⊢
    have hN : 0 < N := j.pos
    have h0 : ((j' : ℕ) + N * i') / N = i' := by
      rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt j'.isLt, zero_add]
    have h1 : ((j : ℕ) + N * i + 1) / N = (j + 1) / N + i := by
      rw [add_right_comm, Nat.add_mul_div_left _ _ hN]
    rcases lt_or_ge ((j : ℕ) + 1) N with hj | hj
    · obtain rfl : i' = i := Fin.ext (by
        rw [← h0, hl, h1, Nat.div_eq_of_lt hj, zero_add])
      exact congrArg (Ψ i') (hΦ.wall j j' b b' v (by omega) hb hb' h)
    · have hj1 : (j : ℕ) + 1 = N := le_antisymm j.isLt hj
      have hi : (i' : ℕ) = i + 1 := by
        rw [← h0, hl, h1, hj1, Nat.div_self hN, add_comm]
      have hj0 : (j' : ℕ) = 0 := by
        rw [hi, Nat.mul_add] at hl
        omega
      have hc := hΦ.cube_proj j ⟨b, v⟩
      have hc' := hΦ.cube_proj j' ⟨b', v⟩
      have hb0 : cube (Φ j ⟨b, v⟩).proj 0 = 1 := Subtype.ext (by
        rw [hc, cubeSlab_zero, hb, Set.Icc.coe_one]
        have : ((j : ℕ) : ℝ) + 1 = N := by exact_mod_cast hj1
        rw [this, div_self (by exact_mod_cast hN.ne')])
      have hb0' : cube (Φ j' ⟨b', v⟩).proj 0 = 0 := Subtype.ext (by
        rw [hc', cubeSlab_zero, hb', hj0, Set.Icc.coe_zero, Nat.cast_zero, add_zero, zero_div])
      have hΦb : Φ j ⟨b, v⟩ = ⟨(Φ j ⟨b, v⟩).proj, v⟩ :=
        DiskBundle.ext_totalSpace rfl (hΦ.boundary j b v ⟨0, Or.inr hb0⟩)
      have hΦb' : Φ j' ⟨b', v⟩ = ⟨(Φ j' ⟨b', v⟩).proj, v⟩ :=
        DiskBundle.ext_totalSpace rfl (hΦ.boundary j' b' v ⟨0, Or.inl hb0'⟩)
      rw [hΦb, hΦb']
      refine hΨ.wall i i' _ _ v hi hb0 hb0' fun l hl0 ↦ ?_
      rw [hc, hc', cubeSlab_of_ne _ _ hl0, cubeSlab_of_ne _ _ hl0]
      exact h l hl0

/-- The slabs of the trivial bundle are trivial bundles. -/
theorem isIteration_trivial (hN : 0 < N) : IsIteration cube N
    (DiskBundle.trivial (modelWithCornersEuclideanQuadrant k) B d)
    (DiskBundle.trivial (modelWithCornersEuclideanQuadrant k) B d)
    fun j x ↦ ⟨cube.symm (DiskBundle.cubeSlab N j (cube x.proj)), x.2⟩ := by
  have hd (j : Fin N) := isDiskBundleMap_trivial (d := d)
    (cube.symm.contMDiff.comp ((contMDiff_cubeSlab j).comp cube.contMDiff))
  refine ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, hd, fun y ↦ ?_, fun _ _ _ _ ↦ rfl,
    eq_iff_of_wall hd fun j _ _ _ _ hj hb hb' h ↦
      DiskBundle.ext_totalSpace (congrArg cube.symm (cubeSlab_eq_cubeSlab j _ hj hb hb' h)) rfl⟩
  obtain ⟨j, t, ht⟩ := exists_cubeSlab_eq (cube y.proj) hN
  refine ⟨j, ⟨cube.symm t, y.2⟩, DiskBundle.ext_totalSpace ?_ rfl⟩
  rw [cube.apply_symm_apply, ht, cube.symm_apply_apply]

/-- The `M`-fold iterate of the `N`-fold iterate of a bundle is its `M N`-fold iterate. -/
theorem isIterate_mul (h : DiskBundle.IsIterate cube M Z' Z'')
    (h' : DiskBundle.IsIterate cube N Z Z') : DiskBundle.IsIterate cube (M * N) Z Z'' := by
  obtain ⟨Ψ, hΨ⟩ := h
  obtain ⟨Φ, hΦ⟩ := h'
  exact ⟨_, hΨ.comp hΦ⟩

end ComplementaryLemmas
