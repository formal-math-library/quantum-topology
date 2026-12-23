/-
Flattening a small cube of a cell in a capped ball.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Capped
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CubeMoves
import Canon.Bridge.Proofs.PL.Orientable

/-!
# Placing a small cube

A piecewise-affine bijection onto the capped cube can be changed so that on a small cube of a
given cell it is, in a parametrisation of the cell with the same boundary, the inclusion at height
zero: an affine piece of the bijection is moved to the centre by moves of the cube.

## Main results

* `Canon.Ends.exists_placed_cube`: the placement.
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon.Ends

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An injective piecewise-affine map of an open set of the cube to height zero is, near some
point, a linear automorphism up to translations. -/
theorem exists_linear_piece {f : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ}
    (hf : IsPiecewiseAffineOn f (plBall 3)) (hinj : InjOn f (plBall 3)) {O : Set (Fin 3 → ℝ)}
    (hO : IsOpen O) (hne : O.Nonempty) (hsub : O ⊆ plBall 3) (hflat : ∀ x ∈ O, (f x).2 = 0) :
    ∃ q ∈ O, ∃ L : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      ∀ᶠ x in 𝓝 q, f x = flatten ((f q).1 + L (x - q)) := by
  obtain ⟨A, hA, hAf⟩ := hf.exists_finite_selection (isCompact_plBall 3)
  obtain ⟨a, -, W, hWO, hW, ⟨q, hq⟩, hfa⟩ := PL.exists_open_eqOn_of_selection
    (fun a : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) × ℝ ↦ (a : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ)) hA.toFinset
    (fun a _ ↦ a.continuous) hO hne (hf.1.mono hsub) fun x hx ↦ by
      obtain ⟨g, hg, hxg⟩ := hAf x (hsub hx)
      exact ⟨g, hA.mem_toFinset.2 hg, hxg⟩
  let ℓ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp a.contLinear).toLinearMap
  have hℓ : ∀ x ∈ W, f x = flatten ((f q).1 + ℓ (x - q)) := fun x hx ↦ by
    refine Prod.ext ?_ (hflat x (hWO hx))
    have hd : ∀ y, a y = a.contLinear y + a 0 := fun y ↦ congrFun a.decomp y
    show (f x).1 = (f q).1 + (a.contLinear (x - q)).1
    rw [hfa hx, hfa hq, hd x, hd q, map_sub]
    simp only [Prod.fst_add, Prod.fst_sub]
    abel
  have hℓinj : Function.Injective ℓ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hw0
    have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, q + t • w ∈ W := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      refine ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 q ?_).eventually
        (hW.mem_nhds hq)
      simp
    obtain ⟨t, ht, ht0⟩ := (hnear.and self_mem_nhdsWithin).exists
    have he : f (q + t • w) = f q := by
      rw [hℓ _ ht, add_sub_cancel_left, map_smul, hw, smul_zero, add_zero]
      exact Prod.ext rfl (hflat q (hWO hq)).symm
    have := hinj (hsub (hWO ht)) (hsub (hWO hq)) he
    rw [add_eq_left, smul_eq_zero] at this
    exact this.elim ht0 hw0
  exact ⟨q, hWO hq, LinearEquiv.ofInjectiveEndo ℓ hℓinj,
    eventually_of_mem (hW.mem_nhds hq) hℓ⟩

/-- The interior of the cube has a point which an injective piecewise-affine map does not send to
the rim at height zero. -/
theorem exists_notMem_rim {f : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ}
    (hf : IsPiecewiseAffineOn f (plBall 3)) (hinj : InjOn f (plBall 3)) :
    ∃ q ∈ ball (0 : Fin 3 → ℝ) 1, f q ∉ flatten '' plSphere 2 := by
  by_contra! hall
  have hsub : ball (0 : Fin 3 → ℝ) 1 ⊆ plBall 3 := plBall_eq_closedBall 3 ▸ ball_subset_closedBall
  obtain ⟨q, hq, L, hL⟩ := exists_linear_piece hf hinj isOpen_ball ⟨0, mem_ball_self one_pos⟩ hsub
    fun x hx ↦ by
      obtain ⟨y, -, hy⟩ := hall x hx
      rw [← hy]
      rfl
  have hmem : ∀ᶠ z in 𝓝 ((f q).1), z ∈ sphere (0 : Fin 3 → ℝ) 1 := by
    have ht : Tendsto (fun z ↦ q + L.symm (z - (f q).1)) (𝓝 (f q).1) (𝓝 q) := by
      have hc : Continuous fun z ↦ q + L.symm (z - (f q).1) :=
        continuous_const.add ((L.symm.toLinearMap.continuous_of_finiteDimensional).comp
          (continuous_id.sub continuous_const))
      exact hc.tendsto' _ _ (by simp)
    filter_upwards [ht.eventually (hL.and (isOpen_ball.mem_nhds hq))] with z ⟨hz, hzb⟩
    obtain ⟨y, hy, hyz⟩ := hall _ hzb
    rw [hz, add_sub_cancel_left, LinearEquiv.apply_symm_apply, add_sub_cancel] at hyz
    rw [← flatten_injective hyz, ← plSphere_eq_sphere]
    exact hy
  have : (f q).1 ∈ interior (sphere (0 : Fin 3 → ℝ) 1) := mem_interior_iff_mem_nhds.2 hmem
  rw [interior_sphere _ one_ne_zero] at this
  exact this

/-- The cap and the bottom of the capped cube can be exchanged, the rim staying. -/
theorem exists_exchange :
    ∃ k : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ,
      IsPiecewiseAffineBijOn k (capped (plBall 3) (plSphere 2)) (capped (plBall 3) (plSphere 2)) ∧
      ∀ p ∈ capCone (plSphere 2), p ∉ flatten '' plSphere 2 → k p ∉ capCone (plSphere 2) := by
  have hid : IsPiecewiseAffineBijOn (ContinuousAffineMap.id ℝ (Fin 3 → ℝ)) (plSphere 2)
      (plSphere 2) := .of_affine _ (bijOn_id _)
  have hcap := isPLCell_capCone hid
  have hcube : IsPLCell 2 (plBall 3) (plSphere 2) :=
    ⟨ContinuousAffineMap.id ℝ _, .of_affine _ (bijOn_id _), image_id _⟩
  have hbot : IsPLCell 2 (flatten '' plBall 3) (flatten '' plSphere 2) :=
    hcube.image (IsPiecewiseAffineBijOn.of_affine (flatten (E := Fin 3 → ℝ))
      (s := plBall 3) flatten_injective.injOn.bijOn_image)
  have hrim : IsPiecewiseAffineBijOn (ContinuousAffineMap.id ℝ ((Fin 3 → ℝ) × ℝ))
      (flatten '' plSphere 2) (flatten '' plSphere 2) := .of_affine _ (bijOn_id _)
  obtain ⟨j, hj, hjR⟩ := id hcap
  obtain ⟨h0, h0'⟩ := zero_mem_plBall_sdiff 2
  have hj0 : j 0 ∉ flatten '' plSphere 2 := fun h ↦ by
    obtain ⟨z, hz, he⟩ := hjR.ge h
    exact h0' (hj.bijOn.injOn (plSphere_subset_plBall 2 hz) h0 he ▸ hz)
  have hb0 : flatten (0 : Fin 3 → ℝ) ∉ flatten '' plSphere 2 := by
    rintro ⟨z, hz, he⟩
    exact h0' (flatten_injective he ▸ hz)
  obtain ⟨a, ha, hai, -⟩ := hbot.exists_extend hcap hrim (mem_image_of_mem _ h0) hb0
    (hj.bijOn.mapsTo h0) hj0
  obtain ⟨b, hb, hbi, -⟩ := hcap.exists_extend hbot hrim (hj.bijOn.mapsTo h0) hj0
    (mem_image_of_mem _ h0) hb0
  have hmeet : flatten '' plBall 3 ∩ capCone (plSphere 2) ⊆ flatten '' plSphere 2 := by
    rintro p ⟨⟨y, -, rfl⟩, hp⟩
    exact mem_image_of_mem_capCone hp rfl
  have hmeet' : flatten '' plSphere 2 ⊆ flatten '' plBall 3 ∩ capCone (plSphere 2) :=
    subset_inter (image_mono (plSphere_subset_plBall 2)) hcap.subset
  obtain ⟨k, hk, -, hkb⟩ := IsPiecewiseAffineBijOn.exists_union hbot.isCompact.isClosed
    hcap.isCompact.isClosed ha hb (fun x hx ↦ (hai (hmeet hx)).trans (hbi (hmeet hx)).symm)
    fun x hx ↦ ⟨x, hmeet' (hmeet ⟨hx.2, hx.1⟩), hai (hmeet ⟨hx.2, hx.1⟩)⟩
  refine ⟨k, ?_, fun p hp hp' hkp ↦ ?_⟩
  · rw [union_comm (capCone _)] at hk
    exact hk
  · rw [hkb hp] at hkp
    have hbp : b p ∈ flatten '' plSphere 2 := hmeet ⟨hb.bijOn.mapsTo hp, hkp⟩
    exact hp' (hb.bijOn.injOn hp (hcap.subset hbp) (hbi hbp).symm ▸ hbp)

/-- A piecewise-affine bijection onto the capped cube changed to be the inclusion at height zero
on a small cube of a cell. -/
theorem exists_placed_cube [FiniteDimensional ℝ G] {Y W R : Set G} (hWY : W ⊆ Y)
    (hW : IsPLCell 2 W R) {h : G → (Fin 3 → ℝ) × ℝ}
    (hh : IsPiecewiseAffineBijOn h Y (capped (plBall 3) (plSphere 2))) :
    ∃ (h' : G → (Fin 3 → ℝ) × ℝ) (j : (Fin 3 → ℝ) → G) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      IsPiecewiseAffineBijOn h' Y (capped (plBall 3) (plSphere 2)) ∧
      IsPiecewiseAffineBijOn j (plBall 3) W ∧ j '' plSphere 2 = R ∧
      ∀ x, ‖x‖ ≤ ε → h' (j x) = flatten x := by
  obtain ⟨j₀, hj₀, hj₀R⟩ := hW
  have hball : ball (0 : Fin 3 → ℝ) 1 ⊆ plBall 3 := plBall_eq_closedBall 3 ▸ ball_subset_closedBall
  have hcap : IsPLCell 2 (capCone (plSphere 2)) (flatten '' plSphere 2) := isPLCell_capCone
    (ψ := ContinuousAffineMap.id ℝ (Fin 3 → ℝ)) (.of_affine _ (bijOn_id _))
  have hcomp : ∀ {g : G → (Fin 3 → ℝ) × ℝ},
      IsPiecewiseAffineBijOn g Y (capped (plBall 3) (plSphere 2)) →
      IsPiecewiseAffineOn (g ∘ j₀) (plBall 3) ∧ InjOn (g ∘ j₀) (plBall 3) ∧
        MapsTo (g ∘ j₀) (plBall 3) (capped (plBall 3) (plSphere 2)) := fun {g} hg ↦
    ⟨hg.isPiecewiseAffineOn.comp hj₀.isPiecewiseAffineOn fun x hx ↦ hWY (hj₀.bijOn.mapsTo hx),
      hg.bijOn.injOn.comp hj₀.bijOn.injOn fun x hx ↦ hWY (hj₀.bijOn.mapsTo hx),
      fun x hx ↦ hg.bijOn.mapsTo (hWY (hj₀.bijOn.mapsTo hx))⟩
  -- a point of the cell goes off the cap
  obtain ⟨h₁, hh₁, q₀, hq₀, hq₀'⟩ : ∃ h₁ : G → (Fin 3 → ℝ) × ℝ,
      IsPiecewiseAffineBijOn h₁ Y (capped (plBall 3) (plSphere 2)) ∧
        ∃ q ∈ ball (0 : Fin 3 → ℝ) 1, h₁ (j₀ q) ∉ capCone (plSphere 2) := by
    obtain ⟨hf, hinj, hmaps⟩ := hcomp hh
    obtain ⟨q, hq, hqR⟩ := exists_notMem_rim hf hinj
    by_cases hc : h (j₀ q) ∈ capCone (plSphere 2)
    · obtain ⟨k, hk, hkc⟩ := exists_exchange
      exact ⟨k ∘ h, hk.comp hh, q, hq, hkc _ hc hqR⟩
    · exact ⟨h, hh, q, hq, hc⟩
  obtain ⟨hf, hinj, hmaps⟩ := hcomp hh₁
  obtain ⟨q, ⟨hq, hqc⟩, L, hL⟩ := exists_linear_piece hf hinj
    ((hf.1.mono hball).isOpen_inter_preimage isOpen_ball hcap.isCompact.isClosed.isOpen_compl)
    ⟨q₀, hq₀, hq₀'⟩ (inter_subset_left.trans hball) fun x hx ↦ by
      rcases hmaps (hball hx.1) with ⟨y, -, hy⟩ | hy
      · show ((h₁ ∘ j₀) x).2 = 0
        rw [← hy]
        rfl
      · exact absurd hy hx.2
  obtain ⟨b, hb, hbe⟩ := (hmaps (hball hq)).resolve_right hqc
  have hb1 : ‖b‖ < 1 := by
    refine lt_of_le_of_ne (by rwa [plBall_eq_closedBall, mem_closedBall_zero_iff] at hb) fun h ↦ ?_
    exact hqc (hcap.subset ⟨b, by rwa [plSphere_eq_sphere, mem_sphere_zero_iff_norm], hbe⟩)
  rw [show ((h₁ ∘ j₀) q).1 = b by rw [← hbe]; rfl] at hL
  obtain ⟨S, Φ, hΦ, hΦs, hΦ0⟩ := exists_cube_placement (mem_ball_zero_iff.1 hq) L.symm
  obtain ⟨τ, hτ, hτs, hτ0⟩ := exists_translate hb1
  obtain ⟨τ', hτ', hinv⟩ := exists_symm (ι := Unit) (C := fun _ ↦ plBall 3)
    (fun _ ↦ convex_plBall _) (fun _ ↦ isCompact_plBall _) (iUnion_const _).symm hτ
  -- the move of the capped cube
  have hlow : IsPiecewiseAffineBijOn (flatten ∘ τ' ∘ Prod.fst)
      (flatten '' plBall 3) (flatten '' plBall 3) := by
    refine (IsPiecewiseAffineBijOn.of_affine flatten flatten_injective.injOn.bijOn_image).comp
      (hτ'.comp ⟨isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).toContinuousAffineMap _, ?_⟩)
    exact ⟨fun p ⟨y, hy, hyp⟩ ↦ hyp ▸ hy, fun p ⟨y, _, hyp⟩ p' ⟨y', _, hyp'⟩ he ↦ by
      subst hyp hyp'
      exact congrArg flatten he, fun y hy ↦ ⟨flatten y, mem_image_of_mem _ hy, rfl⟩⟩
  obtain ⟨η, hη, hηlow, -⟩ := IsPiecewiseAffineBijOn.exists_union
    (((isCompact_plBall 3).image flatten.continuous).isClosed) hcap.isCompact.isClosed hlow
    (.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id (capCone (plSphere 2))))
    (fun p hp ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image_of_mem_capCone hp.2
        (by obtain ⟨y, -, rfl⟩ := hp.1; rfl)
      show flatten (τ' y) = flatten y
      conv_lhs => rw [show y = τ y from (hτs hy).symm, hinv.1 (plSphere_subset_plBall 2 hy)])
    (fun p hp ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image_of_mem_capCone hp.2
        (by obtain ⟨y, -, rfl⟩ := hp.1; rfl)
      refine ⟨flatten y, ⟨mem_image_of_mem _ (plSphere_subset_plBall 2 hy),
        hcap.subset (mem_image_of_mem _ hy)⟩, ?_⟩
      show flatten (τ' y) = flatten y
      conv_lhs => rw [show y = τ y from (hτs hy).symm, hinv.1 (plSphere_subset_plBall 2 hy)])
  obtain ⟨hS, hSs⟩ := isometry_bijOn S.symm
  have hev : ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), η (h₁ (j₀ (Φ (S.symm x)))) = flatten x := by
    have h1 : Tendsto (S.symm : (Fin 3 → ℝ) → _) (𝓝 0) (𝓝 0) :=
      S.symm.continuous.tendsto' _ _ (map_zero _)
    have h2 : Tendsto (fun x ↦ q + L.symm x) (𝓝 0) (𝓝 q) :=
      (continuous_const.add L.symm.toLinearMap.continuous_of_finiteDimensional).tendsto' _ _
        (by simp)
    filter_upwards [h1.eventually hΦ0, h2.eventually hL, hτ0,
      closedBall_mem_nhds (0 : Fin 3 → ℝ) one_pos] with x hxΦ hxL hxτ hx1
    rw [hxΦ, LinearIsometryEquiv.apply_symm_apply]
    have hx : (h₁ ∘ j₀) (q + L.symm x) = flatten (b + x) := by
      rw [hxL, add_sub_cancel_left, LinearEquiv.apply_symm_apply]
    have hxball : x ∈ plBall 3 := plBall_eq_closedBall 3 ▸ hx1
    have hmem : b + x ∈ plBall 3 := hxτ ▸ hτ.bijOn.mapsTo hxball
    show η ((h₁ ∘ j₀) (q + L.symm x)) = _
    rw [hx, hηlow (mem_image_of_mem _ hmem)]
    show flatten (τ' (b + x)) = _
    rw [← hxτ, hinv.1 hxball]
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η ∘ h₁, j₀ ∘ Φ ∘ S.symm, min (δ / 2) (1 / 2), lt_min (half_pos hδ) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), hη.comp hh₁, hj₀.comp (hΦ.comp hS), ?_,
    fun x hx ↦ hδev (by rw [dist_zero_right]; linarith [min_le_left (δ / 2) (1 / 2)])⟩
  rw [← hj₀R, image_comp]
  refine congrArg _ (Subset.antisymm ?_ fun y hy ↦ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [Function.comp_apply, hΦs (hSs hy)]
    exact hSs hy
  · refine ⟨S y, (isometry_bijOn S).2 hy, ?_⟩
    rw [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, hΦs hy]
    rfl

end Canon.Ends
