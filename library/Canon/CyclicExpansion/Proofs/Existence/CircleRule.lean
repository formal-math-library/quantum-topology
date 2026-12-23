import Canon.CyclicExpansion.Proofs.Existence.CircleTube
import Canon.CyclicExpansion.Proofs.Existence.LiftValue

/-!
# A circle round a free disc is a ratio of quantum dimensions

Leaving out a circle that bounds a disc free of the other curves multiplies the value of a coloured
curve system by the quantum dimension of the colour inside over that of the colour outside. Beside
the fibre of the centre of the disc the circle acts as a transform of the polynomial of the fibre,
and the new fibre merges with one of the surrounding region.

## Main result

* `Canon.CurveSystem.sectorValue_circle`
-/

noncomputable section

open Set Filter Function Topology Polynomial Metric
open scoped Manifold ContDiff

namespace Canon.CurveSystem

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ} {r : ℕ}
  {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}

/-- A scalar on the polynomial of one fibre comes out. -/
theorem pointsValue_update_smul [DecidableEq X] {C : CurveSystem X} {b : Fin C.numCurves → ℤ}
    {S : Finset X} {p : X} (hp : p ∈ S) (hpC : p ∉ C.support) (c : X → ℂ[X]) (w : ℂ) (P : ℂ[X]) :
    pointsValue Ψ C b S (update c p (w • P)) = w * pointsValue Ψ C b S (update c p P) := by
  set m := fibreMarksOf C.support S
  obtain ⟨j, hj⟩ := (range_proj_fibreMarksOf C.support S).symm.subset ⟨hp, hpC⟩
  have e : ∀ Q, (fun i => update c p Q (m.frame i).proj) =
      update (fun i => c (m.frame i).proj) j Q := fun Q => by
    subst hj
    funext i
    rcases eq_or_ne i j with rfl | hi
    · rw [update_self, update_self]
    · rw [update_of_ne hi, update_of_ne (fun h => hi (m.injective h))]
  have hF : ∀ Q, pointsValue Ψ C b S (update c p Q) =
      markedMap Ψ C b m (update (fun i => c (m.frame i).proj) j Q) := fun Q =>
    congrArg (markedValue Ψ C b m) (e Q)
  rw [hF, hF, MultilinearMap.map_update_smul, smul_eq_mul]

/-- A second fibre in the region of an idempotent is seen through its value at the colour. -/
theorem pointsValue_update_idempotent [DecidableEq X] (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (hr : 1 ≤ r) (hΨ : SkeinModule.KillsTop r Ψ) {C : CurveSystem X}
    {b : Fin C.numCurves → ℤ} {σ : X → ℤ} (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x)
    {S : Finset X} {p j : X} (hp : p ∉ C.support) (hpS : p ∉ S) (hj : j ∈ S)
    (hjp : j ∈ connectedComponentIn C.supportᶜ p) (P : ℂ[X]) :
    pointsValue Ψ C b (insert p S) (update (fun x => colourIdempotent A r (σ x)) p P) =
      P.eval (colourEigen A (σ p)) *
        pointsValue Ψ C b S (fun x => colourIdempotent A r (σ x)) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  set c : X → ℂ[X] := fun x => colourIdempotent A r (σ x)
  set Q := colourIdempotent A r (σ p)
  have hjC : j ∉ C.support := connectedComponentIn_subset _ _ hjp
  have hjne : j ≠ p := fun h => hpS (h ▸ hj)
  have hcj : c j = Q := congrArg (colourIdempotent A r) (eq_of_mem_connectedComponentIn hσ hjp)
  have hpj : p ∈ connectedComponentIn C.supportᶜ j := by
    rw [← connectedComponentIn_eq hjp]
    exact mem_connectedComponentIn hp
  set S₁ := S.erase j with hS₁
  have hS : insert j S₁ = S := Finset.insert_erase hj
  have hU : (C.support ∪ ↑S)ᶜ ∩ connectedComponentIn C.supportᶜ p ∈ 𝓝 p :=
    inter_mem ((C.isCompact_support.isClosed.union S.finite_toSet.isClosed).isOpen_compl.mem_nhds
      (fun h => h.elim hp hpS))
      (C.isOpen_compl_support.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp))
  obtain ⟨V, hV, hVU, hband⟩ := AnnulusBand.exists_smallBand o hU
  have := neBot_nhdsWithin_compl_singleton p
  obtain ⟨q, hqV, hqp⟩ := (Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hV)
    (self_mem_nhdsWithin : _ ∈ 𝓝[≠] p)))
  replace hqp : q ≠ p := hqp
  obtain ⟨B, hBU, hBp, hBq⟩ := hband q hqV hqp
  have hqS : q ∉ S := fun h => (hVU hqV).1 (.inr h)
  have hB : Disjoint B.core (C.support ∪ ↑S₁) := Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨v, -, rfl⟩ := hx
    exact (hBU ⟨v, rfl⟩).1 (hx'.imp id fun h => Finset.mem_of_mem_erase h)
  have hqj : q ∈ connectedComponentIn C.supportᶜ j := by
    rw [← connectedComponentIn_eq hjp]
    exact (hVU hqV).2
  -- move the idempotent next to the new fibre and merge
  have h1 := pointsValue_move o (Ψ := Ψ) (b := b) (S := insert p S₁) (p := j) (q := q) hjC
    (by simp [hjne, hS₁]) (by simp [hqp, hS₁, hqS]) hqj (update c p P) Q
  have h1' : pointsValue Ψ C b (insert j (insert p S₁)) (update (update c p P) j Q) =
      pointsValue Ψ C b (insert p S) (update c p P) := by
    rw [Finset.insert_comm, hS, ← hcj, ← update_of_ne hjne P c, update_eq_self]
  have h2 := pointsValue_merge (Ψ := Ψ) (b := b) B hB
    (c := update (update c p P) q Q) (c' := update c p (P * Q)) (fun x hx => by
      have hxp : x ≠ p := fun h => hpS (h ▸ Finset.mem_of_mem_erase hx)
      have hxq : x ≠ q := fun h => hqS (h ▸ Finset.mem_of_mem_erase hx)
      rw [update_of_ne hxq, update_of_ne hxp, update_of_ne hxp])
    (by rw [hBp, hBq, update_self, update_self, update_of_ne hqp.symm, update_self])
  rw [hBp, hBq] at h2
  have hdvd : Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P * Q - P.eval (colourEigen A (σ p)) • Q :=
    chebyshevS_dvd_of_eval_colourEigen hA hr fun t ht => by
      rw [eval_sub, eval_mul, eval_smul, eval_colourIdempotent hA _ ht]
      split_ifs with h <;> simp [h]
  have h3 : pointsValue Ψ C b (insert p S₁) (update c p (P * Q)) =
      pointsValue Ψ C b (insert p S₁) (update c p (P.eval (colourEigen A (σ p)) • Q)) :=
    pointsValue_dvd_congr hΨ fun x _ => by
      rcases eq_or_ne x p with rfl | hx
      · rwa [update_self, update_self]
      · rw [update_of_ne hx, update_of_ne hx, sub_self]; exact dvd_zero _
  have h4 := pointsValue_move o (Ψ := Ψ) (b := b) (S := S₁) (p := j) (q := p) hjC
    (by simp [hS₁]) (by simp [hS₁, hpS]) hpj c Q
  rw [hS, ← hcj, update_eq_self j c, hcj] at h4
  rw [← h1', ← h1, Finset.insert_comm, h2, h3,
    pointsValue_update_smul (Finset.mem_insert_self _ _) hp, h4]

variable [CompactSpace X] [ConnectedSpace X]

/-- A circle round a free disc is a ratio of quantum dimensions. -/
theorem sectorValue_circle (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r)
    (hΨ : SkeinModule.KillsTop r Ψ) (C C' : CurveSystem X) (σ σ' : X → ℤ) (f : ℂ → X)
    (hfc : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (hσ : C.IsColouring σ) (hσ' : C'.IsColouring σ')
    (hsupp : C.support = C'.support ∪ f '' sphere 0 1)
    (hdisj : Disjoint C'.support (f '' closedBall 0 1))
    (heq : EqOn σ σ' (C.support ∪ f '' closedBall 0 1)ᶜ) :
    quantumDim A (σ' (f 0)) * sectorValue r Ψ C σ =
      quantumDim A (σ (f 0)) * sectorValue r Ψ C' σ' := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hA2 : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0 := (colourEigen_step hA hr 0 0).1
  -- the curve of the circle
  have hsC : f '' sphere 0 1 ⊆ C.support := hsupp ▸ subset_union_right
  have hsC' : Disjoint C'.support (f '' sphere 0 1) :=
    hdisj.mono_right (image_mono sphere_subset_closedBall)
  have hsconn : IsPreconnected (f '' sphere 0 1) :=
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image _
      (hfc.mono sphere_subset_closedBall)
  have hsplit : ∀ {s u v : Set X}, IsPreconnected s → IsClosed u → IsClosed v → Disjoint u v →
      s ⊆ u ∪ v → (s ∩ u).Nonempty → s ⊆ u := fun hs hu hv huv hsub hne x hx =>
    (hsub hx).resolve_right fun hxv => by
      obtain ⟨y, -, hyu, hyv⟩ := isPreconnected_closed_iff.1 hs _ _ hu hv hsub hne ⟨x, hx, hxv⟩
      exact huv.notMem_of_mem_left hyu hyv
  obtain ⟨i, hfγ⟩ : ∃ i, f '' sphere 0 1 = (C.curve i).range := by
    have h1 : f 1 ∈ f '' sphere 0 1 := ⟨1, by simp, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsC h1)
    set Rest := ⋃ j ∈ {j | j ≠ i}, (C.curve j).range
    have hR : IsClosed Rest := (Set.toFinite _).isClosed_biUnion fun j _ =>
      (C.curve j).isCompact_range.isClosed
    have hiR : Disjoint (C.curve i).range Rest :=
      disjoint_iUnion₂_right.2 fun j hj => C.disjoint (Ne.symm hj)
    have hle : f '' sphere 0 1 ⊆ (C.curve i).range := by
      refine hsplit hsconn
        (C.curve i).isCompact_range.isClosed hR hiR (hsC.trans ?_) ⟨_, h1, hi⟩
      refine iUnion_subset fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · exact subset_union_left
      · exact (subset_biUnion_of_mem (u := fun j => (C.curve j).range) hj).trans subset_union_right
    refine ⟨i, hle.antisymm ?_⟩
    refine hsplit (isConnected_range (C.curve i).contMDiff_toFun.continuous).isPreconnected
        ((isCompact_sphere _ _).image_of_continuousOn (hfc.mono sphere_subset_closedBall)).isClosed
        C'.isCompact_support.isClosed hsC'.symm ?_ ⟨_, hi, h1⟩
    exact (show (C.curve i).range ⊆ C.support from
      subset_iUnion (fun j => (C.curve j).range) i).trans (by rw [hsupp, union_comm])
  -- points in the regions, and the tube
  choose! rep hrep using fun V (hV : V ∈ C.regions) => (isConnected_region hV).1.nonempty
  set D := f '' closedBall 0 1
  set T := ((C.finite_regions o).toFinset.image rep).filter (· ∉ D) with hT
  have hTC : ∀ x ∈ T, x ∉ C.support ∧ x ∉ D := fun x hx => by
    obtain ⟨hx, hxD⟩ := Finset.mem_filter.1 hx
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hx
    have hV' := (C.finite_regions o).mem_toFinset.1 hV
    exact ⟨(isConnected_region hV').2 (hrep V hV'), hxD⟩
  obtain ⟨h, ρ, hρ, ho, hs, hp, hD, hS, hK⟩ := exists_discTube o (C.curve i) hfc hfi hfγ
    (C'.isCompact_support.isClosed.union T.finite_toSet.isClosed)
    (disjoint_union_left.2 ⟨hdisj, Set.disjoint_left.2 fun x hx => (hTC x hx).2⟩)
  have hmem : ∀ z, h z ∈ D ↔ ‖z‖ ≤ ρ := fun z => by
    change h z ∈ f '' closedBall 0 1 ↔ _
    rw [← hD, ho.injective.mem_set_image, mem_closedBall_zero_iff]
  have hoff' : ∀ z, h z ∉ C'.support := fun z hz =>
    hK.notMem_of_mem_left (.inl hz) (subset_closure (mem_range_self z))
  have hsupp' : C.support = C'.support ∪ h '' sphere 0 ρ := by rw [hS, hsupp]
  have hmemC : ∀ z, h z ∈ C.support ↔ ‖z‖ = ρ := fun z => by
    rw [hsupp', mem_union, ho.injective.mem_set_image, mem_sphere_zero_iff_norm]
    exact or_iff_right (hoff' z)
  have hball : ∀ z, ‖z‖ < ρ → h z ∈ connectedComponentIn C.supportᶜ (h 0) := fun z hz =>
    ((convex_ball (0 : ℂ) ρ).isPreconnected.image h ho.continuous.continuousOn
      ).subset_connectedComponentIn ⟨0, mem_ball_self hρ, rfl⟩ (by
        rintro _ ⟨w, hw, rfl⟩ hwC
        exact (mem_ball_zero_iff.1 hw).ne ((hmemC w).1 hwC)) ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
  have hrange : ∀ z w, h z ∈ connectedComponentIn C'.supportᶜ (h w) := fun z w =>
    (isPreconnected_range ho.continuous).subset_connectedComponentIn (mem_range_self w)
      (range_subset_iff.2 hoff') (mem_range_self z)
  set a := σ (h 0)
  set a' := σ' (h 0)
  have hin : ∀ z, ‖z‖ < ρ → σ (h z) = a := fun z hz =>
    eq_of_mem_connectedComponentIn hσ.eventually_eq (hball z hz)
  have hout' : ∀ z, σ' (h z) = a' := fun z =>
    eq_of_mem_connectedComponentIn hσ'.eventually_eq (hrange z 0)
  have hout : ∀ z, ρ < ‖z‖ → σ (h z) = a' := fun z hz => by
    rw [← hout' z]
    refine heq fun hz' => ?_
    rcases hz' with hz' | hz'
    · exact hz.ne' ((hmemC z).1 hz')
    · exact hz.not_ge ((hmem z).1 hz')
  have hstep : a - a' = 1 ∨ a - a' = -1 := by
    obtain ⟨a₀, -, h0, h1⟩ := hσ.exists_step (h ρ) ((hmemC _).2 (by simp [abs_of_pos hρ]))
    have hval : ∀ᶠ y in 𝓝[C.supportᶜ] (h ρ), σ y = a ∨ σ y = a' := by
      filter_upwards [nhdsWithin_le_nhds (ho.isOpen_range.mem_nhds (mem_range_self (ρ : ℂ))),
        self_mem_nhdsWithin] with y hy hyC
      obtain ⟨z, rfl⟩ := hy
      rcases lt_trichotomy ‖z‖ ρ with hz | hz | hz
      exacts [.inl (hin z hz), absurd ((hmemC z).2 hz) hyC, .inr (hout z hz)]
    obtain ⟨y, hy, hy'⟩ := (h0.and_eventually hval).exists
    obtain ⟨y₁, hy₁, hy₁'⟩ := (h1.and_eventually hval).exists
    omega
  obtain ⟨z₀, hz₀, hfz⟩ : f 0 ∈ h '' closedBall 0 ρ :=
    hD ▸ mem_image_of_mem f (mem_closedBall_self zero_le_one)
  have hz₀' : ‖z₀‖ < ρ := (mem_closedBall_zero_iff.1 hz₀).lt_of_ne fun e => by
    obtain ⟨w, hw, hwe⟩ : f 0 ∈ f '' sphere 0 1 :=
      hS ▸ ⟨z₀, mem_sphere_zero_iff_norm.2 e, hfz⟩
    rw [hfi (sphere_subset_closedBall hw) (mem_closedBall_self zero_le_one) hwe,
      mem_sphere_zero_iff_norm, norm_zero] at hw
    exact zero_ne_one hw
  rw [← hfz, hin z₀ hz₀', hout' z₀]
  have hqr : quantumDim A r = 0 := quantumDim_level (by exact_mod_cast hA.pow_eq_one) hA2
  have hq0 : quantumDim A 0 = 0 := by simp [quantumDim]
  -- colours out of range
  by_cases hσr : ∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ)
  swap
  · rw [sectorValue, dif_neg fun h' => hσr h'.1, mul_zero]
    by_cases hσr' : ∀ x ∉ C'.support, σ' x ∈ Ioo 0 (r : ℤ)
    · obtain ⟨x, hx⟩ := not_forall.1 hσr
      obtain ⟨hxC, hxr⟩ := Classical.not_imp.1 hx
      have hx' : x ∉ C'.support := fun hh => hxC (hsupp ▸ .inl hh)
      by_cases hxD : x ∈ D
      · rw [show D = h '' closedBall 0 ρ from hD.symm] at hxD
        obtain ⟨z, hz, rfl⟩ := hxD
        rw [hin z ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => hxC ((hmemC z).2 e))] at hxr
        obtain ⟨h0, h1⟩ : 0 < a' ∧ a' < r := hout' z ▸ hσr' _ hx'
        rcases (show a = 0 ∨ a = r by simp only [mem_Ioo] at hxr; omega) with e | e <;>
          rw [e] <;> simp [hq0, hqr]
      · exact absurd (heq (show x ∈ (C.support ∪ D)ᶜ from fun hh => hh.elim hxC hxD) ▸ hσr' x hx')
          hxr
    · rw [sectorValue, dif_neg fun h' => hσr' h'.1, mul_zero]
  have hout0 : ρ < ‖((2 * ρ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hσr' : ∀ x ∉ C'.support, σ' x ∈ Ioo 0 (r : ℤ) := fun x hx => by
    by_cases hxD : x ∈ D
    · rw [show D = h '' closedBall 0 ρ from hD.symm] at hxD
      obtain ⟨z, -, rfl⟩ := hxD
      rw [hout' z, ← hout _ hout0]
      exact hσr _ fun hh => hout0.ne' ((hmemC _).1 hh)
    · have hxC : x ∉ C.support := fun hh => by
        rw [hsupp] at hh
        exact hh.elim hx fun hh => hxD (image_mono sphere_subset_closedBall hh)
      exact heq (show x ∈ (C.support ∪ D)ᶜ from fun hh => hh.elim hxC hxD) ▸ hσr x hxC
  -- the points meet the regions
  have hmeet : ∀ x ∉ C.support, x ∉ D → ∃ j ∈ T, j ∈ connectedComponentIn C.supportᶜ x := by
    intro x hx hxD
    set V := connectedComponentIn C.supportᶜ x with hV
    have hVr : V ∈ C.regions := connectedComponentIn_mem_regions hx
    refine ⟨rep V, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _
      ((C.finite_regions o).mem_toFinset.2 hVr), fun hjD => ?_⟩, hrep V hVr⟩
    have hsub : V ⊆ Dᶜ ∪ h '' ball 0 ρ := fun y hy => by
      by_cases hyD : y ∈ D
      · rw [show D = h '' closedBall 0 ρ from hD.symm] at hyD
        obtain ⟨z, hz, rfl⟩ := hyD
        exact .inr ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e =>
          connectedComponentIn_subset _ _ hy ((hmemC z).2 e)), rfl⟩
      · exact .inl hyD
    refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (((isCompact_closedBall _ _).image_of_continuousOn hfc).isClosed.isOpen_compl)
      (ho.isOpenMap _ isOpen_ball) (Set.disjoint_left.2 ?_) hsub
      ⟨x, mem_connectedComponentIn hx, hxD⟩ (hrep V hVr)) hjD
    rintro _ hyD ⟨z, hz, rfl⟩
    exact hyD ((hmem z).2 (mem_ball_zero_iff.1 hz).le)
  have hmono : ∀ x, connectedComponentIn C.supportᶜ x ⊆ connectedComponentIn C'.supportᶜ x :=
    fun x => connectedComponentIn_mono x (compl_subset_compl.2 (hsupp ▸ subset_union_left))
  have hmeet' : ∀ x ∉ C'.support, ∃ j ∈ T, j ∈ connectedComponentIn C'.supportᶜ x := fun x hx => by
    by_cases hxD : x ∈ D
    · rw [show D = h '' closedBall 0 ρ from hD.symm] at hxD
      obtain ⟨z, -, rfl⟩ := hxD
      obtain ⟨j, hj, hjc⟩ := hmeet (h ((2 * ρ : ℝ) : ℂ)) (fun hh => hout0.ne' ((hmemC _).1 hh))
        fun hh => hout0.not_ge ((hmem _).1 hh)
      refine ⟨j, hj, ?_⟩
      rw [connectedComponentIn_eq (hrange ((2 * ρ : ℝ) : ℂ) z)]
      exact hmono _ hjc
    · have hxC : x ∉ C.support := fun hh => by
        rw [hsupp] at hh
        exact hh.elim hx fun hh => hxD (image_mono sphere_subset_closedBall hh)
      obtain ⟨j, hj, hjc⟩ := hmeet x hxC hxD
      exact ⟨j, hj, hmono x hjc⟩
  set p := h 0
  have hpD : p ∈ D := (hmem 0).2 (by simpa using hρ.le)
  have hpC : p ∉ C.support := fun hh => by
    have := (hmemC 0).1 hh
    rw [norm_zero] at this
    exact hρ.ne this
  have hpT : p ∉ T := fun hh => (hTC p hh).2 hpD
  have hTC' : ↑T ⊆ C'.supportᶜ := fun x hx hx' => (hTC x hx).1 (hsupp ▸ .inl hx')
  set c : X → ℂ[X] := fun x => colourIdempotent A r (σ' x)
  obtain ⟨P', hP', htube⟩ :=
    SolidTorus.exists_threadEach_movedCoreMeridian_eq_core hA2 (colourIdempotent A r a)
  have hC : sectorValue r Ψ C σ =
      pointsValue Ψ C' 0 (insert p T) (update c p P') := by
    rw [sectorValue_eq_pointsValue o hA (by omega) hΨ hσ.eventually_eq hσr (S := insert p T),
      ← pointsValue_circle Ψ hρ ho hs hp hsupp' (S := T) hK hTC' c htube]
    · refine pointsValue_congr fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [update_self]
      · rw [update_of_ne fun e : x = p => hpT (e ▸ hx)]
        exact congrArg (colourIdempotent A r) (heq fun hh => hh.elim (hTC x hx).1 (hTC x hx).2)
    · rw [Finset.coe_insert, insert_subset_iff]
      exact ⟨hpC, fun x hx => (hTC x hx).1⟩
    · intro x hx
      by_cases hxD : x ∈ D
      · rw [show D = h '' closedBall 0 ρ from hD.symm] at hxD
        obtain ⟨z, hz, rfl⟩ := hxD
        have hb := hball z ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => hx ((hmemC z).2 e))
        exact ⟨p, Finset.mem_insert_self _ _,
          connectedComponentIn_eq hb ▸ mem_connectedComponentIn hpC⟩
      · obtain ⟨j, hj, hjc⟩ := hmeet x hx hxD
        exact ⟨j, Finset.mem_insert_of_mem hj, hjc⟩
  obtain ⟨j, hj, hjp⟩ := hmeet' p (hoff' 0)
  rw [hC, pointsValue_update_idempotent hA (by omega) hΨ hσ'.eventually_eq (hoff' 0) hpT hj hjp,
    ← sectorValue_eq_pointsValue o hA (by omega) hΨ hσ'.eventually_eq hσr' hTC' hmeet',
    ← mul_assoc]
  refine congrArg (· * sectorValue r Ψ C' σ') ?_
  rw [show σ' p = a' from rfl, hP' a']
  obtain ⟨ha0, ha1⟩ : 0 < a ∧ a < r := hσr p hpC
  obtain ⟨ha0', ha1'⟩ : 0 < a' ∧ a' < r := hσr' p (hoff' 0)
  have hterm : ∀ t : ℤ, 0 ≤ t → t ≤ r →
      quantumDim A t * (colourIdempotent A r a).eval (colourEigen A t) =
        if t = a then quantumDim A a else 0 := fun t h0 h1 => by
    rcases h0.eq_or_lt with rfl | h0
    · rw [hq0, zero_mul, if_neg (by omega)]
    rcases h1.eq_or_lt with rfl | h1
    · rw [hqr, zero_mul, if_neg (by omega)]
    rw [eval_colourIdempotent hA _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
    split_ifs with e
    · rw [e, mul_one]
    · rw [mul_zero]
  rw [hterm _ (by omega) (by omega), hterm _ (by omega) (by omega)]
  rcases hstep with e | e
  · rw [if_pos (by omega), if_neg (by omega), add_zero]
  · rw [if_neg (by omega), if_pos (by omega), zero_add]

end Canon.CurveSystem

end
