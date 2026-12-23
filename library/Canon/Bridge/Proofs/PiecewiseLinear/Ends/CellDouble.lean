/-
Two cells along their common boundary make a piecewise-linear sphere.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Shell

/-!
# Two cells along their boundaries make a sphere

The surface of a cube without its open top is a cell: the cube of half the size goes to the bottom
and the shell around it, a product of the sphere with an interval, to the sides.  So a bijection of
the rim extends over the top and over the rest to any two cells with a common boundary.

## Main results

* `Canon.Ends.IsPLCell.exists_bijOn_plSphere_union`: the sphere, in every dimension.
-/

noncomputable section

open Set Metric

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {A B R : Set E}

/-- A point of the wall over a cube, the heights from zero to one half running from the bottom to
the top. -/
def wallPoint (n : ℕ) : (Fin (n + 1) → ℝ) × ℝ →ᴬ[ℝ] (Fin (n + 2) → ℝ) :=
  let c : Fin (n + 2) → ℝ := Fin.snoc (0 : Fin (n + 1) → ℝ) 1
  let l : Fin (n + 2) → (Fin (n + 1) → ℝ) × ℝ →L[ℝ] ℝ :=
    Fin.lastCases ((4 : ℝ) • ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) ℝ)
      fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) ℝ)
  (ContinuousLinearMap.pi l).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ c

/-- Its value. -/
theorem wallPoint_apply (p : (Fin (n + 1) → ℝ) × ℝ) :
    wallPoint n p = Fin.snoc p.1 (4 * p.2 - 1) := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [wallPoint]

/-- It is injective. -/
theorem wallPoint_injective : Function.Injective (wallPoint n) := fun p q h ↦ by
  rw [wallPoint_apply, wallPoint_apply, Fin.snoc_inj] at h
  exact Prod.ext h.1 (by linarith [h.2])

/-- The wall points over the bottom, the sides and the top fill the sphere. -/
theorem wallPoint_image_union :
    wallPoint n '' (plBall (n + 1) ×ˢ {1 / 2}) ∪ wallPoint n '' (plBall (n + 1) ×ˢ {0} ∪
      plSphere n ×ˢ Icc 0 (1 / 2)) = plSphere (n + 1) := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rw [← image_union]
    rintro _ ⟨⟨y, u⟩, hp, rfl⟩
    rw [wallPoint_apply]
    have hy : y ∈ plBall (n + 1) ∧ u ∈ Icc (0 : ℝ) (1 / 2) ∧
        (y ∈ plSphere n ∨ u = 0 ∨ u = 1 / 2) := by
      rcases hp with ⟨hy, rfl : u = _⟩ | ⟨hy, rfl : u = _⟩ | ⟨hy, hu⟩
      exacts [⟨hy, by norm_num, .inr (.inr rfl)⟩, ⟨hy, by norm_num, .inr (.inl rfl)⟩,
        ⟨plSphere_subset_plBall n hy, hu, .inl hy⟩]
    refine ⟨fun k ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [Fin.snoc_last, abs_le]
        constructor <;> linarith [hy.2.1.1, hy.2.1.2]
      · rw [Fin.snoc_castSucc]
        exact hy.1 i
    · rcases hy.2.2 with ⟨-, i, hi⟩ | rfl | rfl
      · exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]; exact hi⟩
      all_goals exact ⟨Fin.last _, by rw [Fin.snoc_last]; norm_num⟩
  · obtain ⟨hball, k, hk⟩ := hx
    have hy : Fin.init x ∈ plBall (n + 1) := fun i ↦ hball i.castSucc
    have he : wallPoint n (Fin.init x, (x (Fin.last _) + 1) / 4) = x := by
      rw [wallPoint_apply, show (4 : ℝ) * ((x (Fin.last _) + 1) / 4) - 1 = x (Fin.last _) by ring]
      exact Fin.snoc_init_self x
    rw [← image_union]
    refine ⟨_, ?_, he⟩
    revert hk
    refine Fin.lastCases (fun hk ↦ ?_) (fun i hk ↦ ?_) k
    · rcases eq_or_eq_neg_of_abs_eq hk with h | h
      · exact .inl ⟨hy, show _ = (1 / 2 : ℝ) by rw [h]; norm_num⟩
      · exact .inr (.inl ⟨hy, show _ = (0 : ℝ) by rw [h]; norm_num⟩)
    · obtain ⟨h1, h2⟩ := abs_le.1 (hball (Fin.last _))
      exact .inr (.inr ⟨⟨hy, i, hk⟩, by linarith, by linarith⟩)

/-- The bottom with the sides is a cell with the upper rim as boundary. -/
theorem isPLCell_cup (n : ℕ) :
    IsPLCell n (wallPoint n '' (plBall (n + 1) ×ˢ {0} ∪ plSphere n ×ˢ Icc 0 (1 / 2)))
      (wallPoint n '' (plSphere n ×ˢ {1 / 2})) := by
  obtain ⟨σ, τ, hσ, hτ, hinv, hσ0, hnorm⟩ :=
    exists_shell_chart (m := n) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hσ hτ hinv hnorm
  let b : (Fin (n + 1) → ℝ) →ᴬ[ℝ] (Fin (n + 1) → ℝ) × ℝ :=
    (((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prod 0).toContinuousAffineMap
  have hb : ∀ x, b x = ((2 : ℝ) • x, (0 : ℝ)) := fun x ↦ rfl
  have hbn : ∀ x : Fin (n + 1) → ℝ, ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := fun x ↦ by simp [norm_smul]
  have hlow : IsPiecewiseAffineBijOn b (closedBall 0 (1 / 2)) (plBall (n + 1) ×ˢ {0}) := by
    refine .of_affine b ⟨fun x hx ↦ ⟨?_, rfl⟩,
      fun x _ y _ h ↦ smul_right_injective _ (two_ne_zero (α := ℝ)) (congrArg Prod.fst h :), ?_⟩
    · rw [hb, plBall_eq_closedBall, mem_closedBall_zero_iff, hbn]
      rw [mem_closedBall_zero_iff] at hx
      linarith
    · rintro ⟨y, u⟩ ⟨hy, rfl : u = 0⟩
      refine ⟨(1 / 2 : ℝ) • y, ?_, by rw [hb, smul_smul]; norm_num⟩
      rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at hy
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
  have hmeet : ∀ x ∈ sphere (0 : Fin (n + 1) → ℝ) (1 / 2), τ x = b x := by
    intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    have hy : (2 : ℝ) • x ∈ plSphere n := by
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, hbn, hx]; norm_num
    have h0 := hinv.1 (x := ((2 : ℝ) • x, (0 : ℝ))) ⟨hy, by norm_num⟩
    rw [hσ0 _ hy, smul_smul] at h0
    simpa [hb] using h0
  have hunion : closedBall (0 : Fin (n + 1) → ℝ) (1 / 2) ∪ cubeShell n (1 / 2) = plBall (n + 1) := by
    ext x
    simp only [plBall_eq_closedBall, mem_union, cubeShell, mem_ofPred_eq, mem_closedBall_zero_iff]
    refine ⟨fun h ↦ h.elim (fun h ↦ h.trans (by norm_num)) (·.2), fun h ↦ ?_⟩
    exact (le_total ‖x‖ (1 / 2)).imp id fun h' ↦ ⟨h', h⟩
  obtain ⟨k, hk, -, hkshell⟩ := IsPiecewiseAffineBijOn.exists_union isClosed_closedBall
    isCompact_cubeShell.isClosed hlow hτ
    (fun x ⟨hx, hx'⟩ ↦ (hmeet x (by
      rw [mem_closedBall_zero_iff] at hx
      exact mem_sphere_zero_iff_norm.2 (le_antisymm hx hx'.1))).symm)
    (by
      rintro ⟨y, u⟩ ⟨⟨-, rfl : u = 0⟩, hy, -⟩
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hy
      have hn : ‖(1 / 2 : ℝ) • y‖ = 1 / 2 := by simp [norm_smul, hy]
      exact ⟨(1 / 2 : ℝ) • y,
        ⟨mem_closedBall_zero_iff.2 hn.le, hn.ge, hn.le.trans (by norm_num)⟩,
        by rw [hb, smul_smul]; norm_num⟩)
  rw [hunion] at hk
  refine ⟨wallPoint n ∘ k,
    (IsPiecewiseAffineBijOn.of_affine _ wallPoint_injective.injOn.bijOn_image).comp hk, ?_⟩
  rw [image_comp]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hx
    have hs : x ∈ cubeShell n (1 / 2) := ⟨by rw [hx]; norm_num, hx.le⟩
    rw [hkshell hs]
    refine ⟨(hτ.bijOn.mapsTo hs).1, ?_⟩
    have := hnorm _ (hτ.bijOn.mapsTo hs)
    rw [hinv.2 hs, hx] at this
    show (τ x).2 = 1 / 2
    linarith
  · rintro ⟨y, u⟩ ⟨hy, rfl : u = 1 / 2⟩
    have hp : ((y, (1 / 2 : ℝ))) ∈ plSphere n ×ˢ Icc (0 : ℝ) (1 / 2) := ⟨hy, by norm_num⟩
    have hn := hnorm _ hp
    refine ⟨σ (y, 1 / 2), ?_, ?_⟩
    · rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, hn]; norm_num
    · rw [hkshell (hσ.bijOn.mapsTo hp), hinv.1 hp]

/-- **Two cells meeting in their common boundary make a sphere.** -/
theorem IsPLCell.exists_bijOn_plSphere_union (hA : IsPLCell n A R) (hB : IsPLCell n B R)
    (hinter : A ∩ B ⊆ R) :
    ∃ φ, IsPiecewiseAffineBijOn φ (plSphere (n + 1)) (A ∪ B) := by
  obtain ⟨j, hj, hjR⟩ := hA
  obtain ⟨j', hj', hjR'⟩ := hB
  obtain ⟨h0, h0'⟩ := zero_mem_plBall_sdiff n
  let f : (Fin (n + 2) → ℝ) →ᴬ[ℝ] (Fin (n + 1) → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin (n + 1) ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ ℝ) i.castSucc)
      |>.toContinuousAffineMap
  have hf : ∀ p, f (wallPoint n p) = p.1 := fun p ↦ funext fun i ↦ by
    show wallPoint n p i.castSucc = p.1 i
    rw [wallPoint_apply, Fin.snoc_castSucc]
  have hproj : ∀ S : Set (Fin (n + 1) → ℝ),
      IsPiecewiseAffineBijOn f (wallPoint n '' (S ×ˢ {1 / 2})) S := by
    intro S
    refine .of_affine f ⟨?_, ?_, fun y hy ↦
      ⟨wallPoint n (y, 1 / 2), mem_image_of_mem _ (mk_mem_prod hy rfl), hf (y, 1 / 2)⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hf p).symm ▸ hp.1
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
      rw [hf, hf] at h
      exact congrArg _ (Prod.ext h (hp.2.trans hq.2.symm))
  have hjs : IsPiecewiseAffineBijOn j (plSphere n) R :=
    ⟨hj.isPiecewiseAffineOn.mono (plSphere_subset_plBall n),
      hjR ▸ (hj.bijOn.injOn.mono (plSphere_subset_plBall n)).bijOn_image⟩
  have hout : j' 0 ∉ R := fun h ↦ by
    obtain ⟨z, hz, he⟩ := hjR'.ge h
    exact h0' (hj'.bijOn.injOn (plSphere_subset_plBall n hz) h0 he ▸ hz)
  obtain ⟨g, hg, hgφ, -⟩ := (isPLCell_cup n).exists_extend ⟨j', hj', hjR'⟩
    (hjs.comp (hproj (plSphere n))) (x₀ := wallPoint n (0, 0))
    (mem_image_of_mem _ (.inl ⟨h0, rfl⟩))
    (fun h ↦ h0' (wallPoint_injective.mem_set_image.1 h).1) (hj'.bijOn.mapsTo h0) hout
  have hc : IsCompact (wallPoint n '' (plBall (n + 1) ×ˢ {(1 / 2 : ℝ)})) ∧
      IsCompact (wallPoint n '' (plBall (n + 1) ×ˢ {0} ∪ plSphere n ×ˢ Icc (0 : ℝ) (1 / 2))) :=
    ⟨((isCompact_plBall _).prod isCompact_singleton).image (wallPoint n).continuous,
      (((isCompact_plBall _).prod isCompact_singleton).union
        ((isCompact_plSphere _).prod isCompact_Icc)).image (wallPoint n).continuous⟩
  obtain ⟨φ, hφ, -, -⟩ := IsPiecewiseAffineBijOn.exists_union hc.1.isClosed hc.2.isClosed
    (hj.comp (hproj (plBall (n + 1)))) hg
    (by
      rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
      refine (hgφ (mem_image_of_mem _ ⟨?_, hp.2⟩)).symm
      rcases wallPoint_injective.mem_set_image.1 hx with h | h
      · exact absurd (hp.2.symm.trans h.2) (by norm_num)
      · exact h.1)
    (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hjR.ge (hinter hy)
      exact ⟨wallPoint n (z, 1 / 2), ⟨mem_image_of_mem _ ⟨plSphere_subset_plBall n hz, rfl⟩,
        mem_image_of_mem _ (.inr ⟨hz, by norm_num⟩)⟩, congrArg j (hf (z, 1 / 2))⟩)
  rw [wallPoint_image_union] at hφ
  exact ⟨φ, hφ⟩

end Canon.Ends
