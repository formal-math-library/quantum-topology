/-
The side of a sphere level is a piecewise-linear ball.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Collar
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.InteriorChart
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Placement
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Shell
import Canon.Other.Proofs.Lemmas.Manifold.PL.RoundSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel

/-!
# Sides of piecewise-linear sphere levels

A side of a sphere level in an open copy of three-space is a topological ball, so capped it is a
piecewise-linear three-sphere by the Hauptvermutung.  With a small cube of the cap flattened, what
is left is a cell, and it is the side with a collar, hence the side is a cell with the level as its
boundary.  This applies in a cell whose boundary is on the other side and in a sphere.

## Main results

* `Canon.Ends.isPLCell_nonnegSet_of_sphere_level`: the general statement.
* `Canon.Ends.isPLCell_nonnegSet_of_cell`: inside a cell.
* `Canon.Ends.isPLCell_nonnegSet_of_plSphere`: inside a sphere.
-/

noncomputable section

open Set Topology Metric Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {P : E → ℝ}

/-- In a finite connected complex a side of a sphere level which lies in an open copy of
three-space, not the whole space, and consists of interior manifold points is a cell with the
level as its boundary. -/
theorem isPLCell_nonnegSet_of_sphere_level (hK : K.faces.Finite)
    (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) (hKc : IsPreconnected K.space)
    {ψ : (Fin 3 → ℝ) → E} (hψ : IsPiecewiseAffineBijOn ψ (plSphere 2) (levelSet K P))
    {i : (Fin 3 → ℝ) → K.space} (hi : IsOpenEmbedding i)
    (hsub : ∀ y : K.space, 0 ≤ vertexMap K P y → y ∈ range i) {p : K.space} (hp : p ∉ range i)
    (hint : ∀ x ∈ K.space, 0 ≤ vertexMap K P x →
      ∃ U f, IsPLChartOn 3 K.space U f ∧ x ∈ U ∧ 0 < f x 0) :
    IsPLCell 2 (nonnegSet K P) (levelSet K P) := by
  classical
  set X := nonnegSet K P with hXdef
  set L := levelSet K P with hLdef
  obtain ⟨f, hfc, hf, hfS⟩ := exists_ball_nonnegSet hK hP hKc
    (plSphere_eq_sphere 2 ▸ hψ.isPiecewiseAffineOn.1) (plSphere_eq_sphere 2 ▸ hψ.bijOn) hi hsub hp
  -- the side is a manifold with the level as boundary
  obtain ⟨K₁, hK₁, hK₁s, -⟩ := exists_triangulation_superlevel hK P 0 (S := ∅) finite_empty
  have hbdry : L ⊆ plBoundary 3 K₁.space := by
    rw [hK₁s, (isPLManifoldSet_superlevel (n := 3) hK hP fun x hx h0 ↦ by
      obtain ⟨U, φ, hφ, hxU, -⟩ := hint x hx h0
      exact ⟨U, φ, hφ, hxU⟩).2]
    exact subset_union_left
  -- the capped side and the capped cube
  obtain ⟨Q, hQ, hQs⟩ := exists_complex_capped hK₁ hψ
  rw [show K₁.space = X from hK₁s] at hQs
  have hid : IsPiecewiseAffineBijOn (ContinuousAffineMap.id ℝ (Fin 3 → ℝ)) (plSphere 2)
      (plSphere 2) := .of_affine _ (bijOn_id _)
  obtain ⟨C₀, hC₀, hC₀s⟩ := exists_complex_plBall 3
  obtain ⟨M, hM, hMs⟩ := exists_complex_capped hC₀ hid
  rw [hC₀s] at hMs
  obtain ⟨eQ⟩ := nonempty_homeomorph_capped hfc hf hfS hψ
  obtain ⟨eM⟩ := nonempty_homeomorph_capped (X := plBall 3) (L := plSphere 2)
    (f := id) continuousOn_id (plBall_eq_closedBall 3 ▸ bijOn_id _)
    (by rw [image_id, plSphere_eq_sphere]) hid
  obtain ⟨h, hh⟩ := exists_bijOn_of_homeomorph_sphere hQ hM
    ((Homeomorph.setCongr hQs).trans eQ) ((Homeomorph.setCongr hMs).trans eM)
  rw [hMs] at hh
  -- a small cube of the cap flattened
  have hWY : capCone L ⊆ Q.space := hQs ▸ subset_union_right
  obtain ⟨h', j, ε, hε, hε1, hh', hj, hjR, hplace⟩ :=
    exists_placed_cube hWY (isPLCell_capCone hψ) hh
  have := hQ.to_subtype
  obtain ⟨g, hg, hgh⟩ := exists_symm (C := fun s : Q.faces ↦ convexHull ℝ (s.1 : Set (E × ℝ)))
    (fun s ↦ convex_convexHull ℝ _) (fun s ↦ s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (by rw [SimplicialComplex.space, biUnion_eq_iUnion]) hh'
  have hnorm1 : ∀ {x : Fin 3 → ℝ}, x ∈ plSphere 2 → ‖x‖ = 1 := fun {x} hx ↦ by
    rwa [plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hx
  have hball : ∀ {x : Fin 3 → ℝ}, ‖x‖ ≤ 1 → x ∈ plBall 3 := fun {x} hx ↦ by
    rwa [plBall_eq_closedBall, mem_closedBall_zero_iff]
  have hmeet : ∀ {x : Fin 3 → ℝ}, x ∈ plBall 3 → j x ∈ flatten '' X → x ∈ plSphere 2 := by
    intro x hx hxX
    obtain ⟨z, hz, hzx⟩ := hjR.ge (mem_image_of_mem_capCone (hj.bijOn.mapsTo hx)
      (by obtain ⟨y, -, hy⟩ := hxX; rw [← hy]; rfl))
    exact hj.bijOn.injOn (plSphere_subset_plBall 2 hz) hx hzx ▸ hz
  have hsmall : ∀ {x : Fin 3 → ℝ}, ‖x‖ ≤ ε → g (flatten x) = j x := fun {x} hx ↦ by
    rw [← hplace x hx, hgh.1 (hWY (hj.bijOn.mapsTo (hball (hx.trans hε1.le))))]
  -- the capped side without the small cube
  set Y₁ := flatten '' X ∪ j '' cubeShell 2 ε
  set M₁ := capCone (plSphere 2) ∪ flatten '' cubeShell 2 ε
  have hY₁ : Y₁ ⊆ Q.space := union_subset (hQs ▸ subset_union_left)
    ((image_mono cubeShell_subset).trans (hj.bijOn.mapsTo.image_subset.trans hWY))
  have hM₁ : M₁ ⊆ capped (plBall 3) (plSphere 2) :=
    union_subset subset_union_right ((image_mono cubeShell_subset).trans subset_union_left)
  have hnot : ∀ {x : Fin 3 → ℝ}, ‖x‖ < ε → flatten x ∉ M₁ := by
    rintro x hx (hxc | ⟨y, hy, hyx⟩)
    · obtain ⟨y, hy, hyx⟩ := mem_image_of_mem_capCone hxc rfl
      rw [← flatten_injective hyx, hnorm1 hy] at hx
      linarith
    · rw [← flatten_injective hyx] at hx
      linarith [hy.1]
  have hgM : IsPiecewiseAffineBijOn g M₁ Y₁ := by
    refine ⟨hg.isPiecewiseAffineOn.mono hM₁, fun z hz ↦ ?_, hg.bijOn.injOn.mono hM₁,
      fun y hy ↦ ⟨h' y, ?_, hgh.1 (hY₁ hy)⟩⟩
    · rcases hQs.le (hg.bijOn.mapsTo (hM₁ hz)) with hgz | hgz
      · exact .inl hgz
      · obtain ⟨x, hx, hxz⟩ := hj.bijOn.surjOn hgz
        refine .inr ⟨x, ⟨?_, mem_closedBall_zero_iff.1 (plBall_eq_closedBall 3 ▸ hx)⟩, hxz⟩
        by_contra! hlt
        refine hnot hlt ?_
        rwa [← hplace x hlt.le, hxz, hgh.2 (hM₁ hz)]
    · rcases hh'.bijOn.mapsTo (hY₁ hy) with ⟨x, hx, hxy⟩ | hc
      · refine .inr ⟨x, ⟨?_, mem_closedBall_zero_iff.1 (plBall_eq_closedBall 3 ▸ hx)⟩, hxy⟩
        by_contra! hlt
        have hyx : j x = y := by rw [← hsmall hlt.le, hxy, hgh.1 (hY₁ hy)]
        rcases hy with hyX | ⟨x', hx', hxy'⟩
        · linarith [hnorm1 (hmeet hx (hyx.symm ▸ hyX))]
        · rw [hj.bijOn.injOn (cubeShell_subset hx') hx (hxy'.trans hyx.symm)] at hx'
          linarith [hx'.1]
      · exact .inl hc
  -- the collar
  have hLc : IsCompact L :=
    hψ.bijOn.image_eq ▸ (isCompact_plSphere 2).image_of_continuousOn hψ.isPiecewiseAffineOn.1
  obtain ⟨d, hd, hpush⟩ := exists_collar_push (n := 2) hK₁ hLc hbdry isOpen_univ (subset_univ L)
  let δ : E → ℝ := fun x ↦ if x ∈ L then d else 0
  have hbdL : plBoundary 3 K₁.space = L := by
    refine Subset.antisymm (fun x hx ↦ ?_) hbdry
    rw [hK₁s, (isPLManifoldSet_superlevel (n := 3) hK hP fun x hx h0 ↦ by
      obtain ⟨U, φ, hφ, hxU, -⟩ := hint x hx h0
      exact ⟨U, φ, hφ, hxU⟩).2] at hx
    rcases hx with hx | ⟨hx, h0⟩
    · exact hx
    · obtain ⟨U, φ, hφ, hxU, hpos⟩ := hint x hx.1 h0
      exact absurd ((hφ.mem_plBoundary_iff ⟨hx.1, hxU⟩).1 hx) hpos.ne'
  obtain ⟨gc, hgc, hgtop, -⟩ := hpush δ
    ⟨fun x ↦ by simp only [δ]; split_ifs <;> linarith, fun x hx ↦ if_neg hx,
      (isPiecewiseAffineOn_const d _).congr fun x hx ↦ if_pos (hbdL.le hx)⟩
    fun x ↦ by simp only [δ]; split_ifs <;> linarith
  -- the capped side without the small cube onto the raised side
  obtain ⟨σ, τ, hσ, hτ, hστ, hσ0, hσn⟩ := exists_shell_chart (m := 2) hε hε1
  obtain ⟨q, hq, hqj⟩ := exists_symm (ι := Unit) (C := fun _ ↦ plBall 3)
    (fun _ ↦ convex_plBall _) (fun _ ↦ isCompact_plBall _) (iUnion_const _).symm hj
  have hb : 0 < 1 - ε := by linarith
  have houter : ∀ {y : Fin 3 → ℝ}, y ∈ plSphere 2 → σ (y, 1 - ε) ∈ plSphere 2 := fun {y} hy ↦ by
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, hσn _ ⟨hy, hb.le, le_rfl⟩]
    ring
  have hsphere : ∀ {x : Fin 3 → ℝ}, x ∈ plSphere 2 →
      x ∈ cubeShell 2 ε ∧ (τ x).2 = 1 - ε ∧ σ ((τ x).1, 1 - ε) = x := fun {x} hx ↦ by
    have hxs : x ∈ cubeShell 2 ε := ⟨(hnorm1 hx).symm ▸ hε1.le, (hnorm1 hx).le⟩
    have h2 : (τ x).2 = 1 - ε := by
      have := hσn _ (hτ.bijOn.mapsTo hxs)
      rw [hστ.2 hxs, hnorm1 hx] at this
      linarith
    refine ⟨hxs, h2, ?_⟩
    rw [← h2]
    exact hστ.2 hxs
  let θ : (Fin 3 → ℝ) → E := fun y ↦ (j (σ (y, 1 - ε))).1
  have hjL : ∀ {x : Fin 3 → ℝ}, x ∈ plSphere 2 → (j x).1 ∈ L ∧ flatten (j x).1 = j x :=
    fun {x} hx ↦ by
      obtain ⟨z, hz, hzx⟩ := hjR.le (mem_image_of_mem j hx)
      rw [← hzx]
      exact ⟨hz, rfl⟩
  have hθ : IsPiecewiseAffineBijOn θ (plSphere 2) L := by
    refine ⟨?_, fun y hy ↦ (hjL (houter hy)).1, fun y hy y' hy' he ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 : IsPiecewiseAffineOn (fun y : Fin 3 → ℝ ↦ (y, 1 - ε)) (plSphere 2) :=
        (isPiecewiseAffineOn_continuousAffineMap
          ((ContinuousAffineMap.id ℝ (Fin 3 → ℝ)).prod
            (ContinuousAffineMap.const ℝ (Fin 3 → ℝ) (1 - ε))) _).congr fun _ _ ↦ rfl
      exact (isPiecewiseAffineOn_affine_comp
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
        (hj.isPiecewiseAffineOn.comp (hσ.isPiecewiseAffineOn.comp h1
          fun y hy ↦ ⟨hy, hb.le, le_rfl⟩) fun y hy ↦
            plSphere_subset_plBall 2 (houter hy))).congr fun _ _ ↦ rfl
    · have h1 := congrArg flatten he
      rw [(hjL (houter hy)).2, (hjL (houter hy')).2] at h1
      exact congrArg Prod.fst (hσ.bijOn.injOn
        (show (y, 1 - ε) ∈ plSphere 2 ×ˢ Icc 0 (1 - ε) from ⟨hy, hb.le, le_rfl⟩)
        (show (y', 1 - ε) ∈ plSphere 2 ×ˢ Icc 0 (1 - ε) from ⟨hy', hb.le, le_rfl⟩) (hj.bijOn.injOn
          (plSphere_subset_plBall 2 (houter hy)) (plSphere_subset_plBall 2 (houter hy')) h1))
    · obtain ⟨z, hz, hzx⟩ := hjR.ge (mem_image_of_mem flatten hx)
      refine ⟨(τ z).1, (hτ.bijOn.mapsTo (hsphere hz).1).1, ?_⟩
      show (j (σ ((τ z).1, 1 - ε))).1 = x
      rw [(hsphere hz).2.2, hzx]
      rfl
  let lev : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ d - (d / (1 - ε)) • ContinuousAffineMap.id ℝ ℝ
  have hlev : ∀ u, lev u = d - d / (1 - ε) * u := fun u ↦ by simp [lev]
  let V : (Fin 3 → ℝ) × ℝ → E × ℝ := fun p ↦ (θ p.1, lev p.2)
  have hV : IsPiecewiseAffineBijOn V (plSphere 2 ×ˢ Icc 0 (1 - ε)) (L ×ˢ Icc 0 d) := by
    have hc : d / (1 - ε) * (1 - ε) = d := div_mul_cancel₀ _ hb.ne'
    have hcpos : 0 < d / (1 - ε) := div_pos hd hb
    refine ⟨((hθ.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).toContinuousAffineMap _) fun p hp ↦ hp.1).prodMk
        (isPiecewiseAffineOn_continuousAffineMap (lev.comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).toContinuousAffineMap) _)).congr fun _ _ ↦ rfl,
      fun p hp ↦ ⟨hθ.bijOn.mapsTo hp.1, ?_, ?_⟩, fun p hp p' hp' he ↦ ?_, fun z hz ↦ ?_⟩
    · show 0 ≤ lev p.2
      rw [hlev]
      nlinarith [mul_le_mul_of_nonneg_left hp.2.2 hcpos.le]
    · show lev p.2 ≤ d
      rw [hlev]
      nlinarith [mul_nonneg hcpos.le hp.2.1]
    · have h2 : lev p.2 = lev p'.2 := congrArg Prod.snd he
      rw [hlev, hlev] at h2
      have h1 : θ p.1 = θ p'.1 := (Prod.ext_iff.1 he).1
      exact Prod.ext (hθ.bijOn.injOn hp.1 hp'.1 h1)
        (mul_left_cancel₀ hcpos.ne' (by linarith))
    · obtain ⟨y, hy, hyz⟩ := hθ.bijOn.surjOn hz.1
      refine ⟨(y, (d - z.2) / (d / (1 - ε))), ⟨hy, div_nonneg (by linarith [hz.2.2]) hcpos.le, ?_⟩,
        Prod.ext hyz ?_⟩
      · show (d - z.2) / (d / (1 - ε)) ≤ 1 - ε
        rw [div_le_iff₀ hcpos]
        linarith [hz.2.1]
      · show lev _ = z.2
        rw [hlev, mul_div_cancel₀ _ hcpos.ne']
        ring
  have hqs : IsPiecewiseAffineBijOn q (j '' cubeShell 2 ε) (cubeShell 2 ε) := by
    refine ⟨hq.isPiecewiseAffineOn.mono ((image_mono cubeShell_subset).trans
      hj.bijOn.mapsTo.image_subset), ?_, hq.bijOn.injOn.mono ((image_mono cubeShell_subset).trans
      hj.bijOn.mapsTo.image_subset), fun x hx ↦ ⟨j x, mem_image_of_mem j hx,
        hqj.1 (cubeShell_subset hx)⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    rwa [hqj.1 (cubeShell_subset hx)]
  have hK₁c : IsCompact K₁.space :=
    hK₁.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  rw [show K₁.space = X from hK₁s] at hK₁c
  have hXc : IsClosed (flatten '' X) := (hK₁c.image flatten.continuous).isClosed
  have hjc : IsClosed (j '' cubeShell 2 ε) := (isCompact_cubeShell.image_of_continuousOn
    (hj.isPiecewiseAffineOn.1.mono cubeShell_subset)).isClosed
  obtain ⟨u, hu, -, huj⟩ := IsPiecewiseAffineBijOn.exists_union hXc hjc
    (.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id (flatten '' X)))
    (hV.comp (hτ.comp hqs))
    (by
      rintro z ⟨hzX, x, hx, rfl⟩
      have hxS := hmeet (cubeShell_subset hx) hzX
      show j x = V (τ (q (j x)))
      rw [hqj.1 (cubeShell_subset hx)]
      refine Prod.ext ?_ ?_
      · show (j x).1 = (j (σ ((τ x).1, 1 - ε))).1
        rw [(hsphere hxS).2.2]
      · show (j x).2 = lev (τ x).2
        rw [← (hjL hxS).2, (hsphere hxS).2.1, hlev, div_mul_cancel₀ _ hb.ne', sub_self]
        rfl)
    (by
      rintro z ⟨hzX, hz⟩
      obtain ⟨w, hw, rfl⟩ := hzX
      obtain ⟨x, hx, hxw⟩ := hjR.ge (mem_image_of_mem flatten (show w ∈ L from hz.1))
      exact ⟨flatten w, ⟨mem_image_of_mem _ hw, x, (hsphere hx).1, hxw⟩, rfl⟩)
  have hraised : flatten '' X ∪ L ×ˢ Icc 0 d = raised K₁.space δ := by
    rw [show K₁.space = X from hK₁s]
    ext ⟨x, t⟩
    simp only [mem_union, mem_image, mem_prod, mem_Icc, raised, mem_ofPred_eq, flatten_apply,
      Prod.mk.injEq, δ]
    constructor
    · rintro (⟨y, hy, rfl, rfl⟩ | ⟨hx, h0, h1⟩)
      · refine ⟨hy, le_rfl, ?_⟩
        split_ifs <;> linarith
      · exact ⟨⟨hx.1, hx.2.ge⟩, h0, by rwa [if_pos hx]⟩
    · rintro ⟨hx, h0, h1⟩
      split_ifs at h1 with hxL
      · exact .inr ⟨hxL, h0, h1⟩
      · exact .inl ⟨x, hx, rfl, le_antisymm h0 h1⟩
  rw [hraised] at hu
  have hcell : IsPLCell 2 M₁ (flatten '' sphere 0 ε) := exists_cell_cap_shell
    (isPLCell_capCone hid) flatten_injective.injOn
    (by rintro z ⟨hz, y, -, rfl⟩; exact mem_image_of_mem_capCone hz rfl) hε hε1
  have hres := hcell.image (hgc.comp (hu.comp hgM))
  rw [show K₁.space = X from hK₁s] at hres
  have himg : (gc ∘ u ∘ g) '' (flatten '' sphere 0 ε) = L := by
    have hval : ∀ y ∈ plSphere 2, (gc ∘ u ∘ g) (flatten (ε • y)) = θ y := by
      intro y hy
      have hn : ‖ε • y‖ = ε := by
        rw [norm_smul, hnorm1 hy, Real.norm_of_nonneg hε.le, mul_one]
      have hs : ε • y ∈ cubeShell 2 ε := ⟨hn.ge, hn.le.trans hε1.le⟩
      have hτy : τ (ε • y) = (y, 0) := by
        rw [← hσ0 y hy, hστ.1
          (show (y, (0 : ℝ)) ∈ plSphere 2 ×ˢ Icc 0 (1 - ε) from ⟨hy, le_rfl, hb.le⟩)]
      show gc (u (g (flatten (ε • y)))) = θ y
      rw [hsmall hn.le, huj (mem_image_of_mem j hs)]
      show gc (V (τ (q (j (ε • y))))) = θ y
      rw [hqj.1 (cubeShell_subset hs), hτy]
      have hL : θ y ∈ L := hθ.bijOn.mapsTo hy
      show gc (θ y, lev 0) = θ y
      rw [hlev, mul_zero, sub_zero, ← show δ (θ y) = d from if_pos hL]
      exact hgtop _ (hbdry hL)
    refine Subset.antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      have hy : ε⁻¹ • z ∈ plSphere 2 := by
        rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, norm_smul, norm_inv,
          Real.norm_of_nonneg hε.le, hz, inv_mul_cancel₀ hε.ne']
      have := hval _ hy
      rw [smul_inv_smul₀ hε.ne'] at this
      rw [this]
      exact hθ.bijOn.mapsTo hy
    · obtain ⟨y, hy, rfl⟩ := hθ.bijOn.surjOn hx
      exact ⟨_, ⟨ε • y, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, hnorm1 hy, Real.norm_of_nonneg hε.le, mul_one]), rfl⟩, hval y hy⟩
  exact himg ▸ hres

/-- In a cell with the boundary on the negative side the nonnegative side of a sphere level is a
cell with the level as its boundary. -/
theorem isPLCell_nonnegSet_of_cell (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    {R : Set E} (hB : IsPLCell 2 K.space R) (hR : ∀ y ∈ R, vertexMap K P y < 0)
    {ψ : (Fin 3 → ℝ) → E} (hψ : IsPiecewiseAffineBijOn ψ (plSphere 2) (levelSet K P)) :
    IsPLCell 2 (nonnegSet K P) (levelSet K P) := by
  obtain ⟨j, hj, hjR⟩ := id hB
  have hKc : IsPreconnected K.space := hj.bijOn.image_eq ▸
    (convex_plBall 3).isPreconnected.image _ hj.isPiecewiseAffineOn.1
  have : CompactSpace (plBall 3) := isCompact_iff_compactSpace.1 (isCompact_plBall 3)
  let e : plBall 3 ≃ₜ K.space := Continuous.homeoOfEquivCompactToT2 (f := hj.bijOn.equiv j)
    ((hj.isPiecewiseAffineOn.1.comp_continuous continuous_subtype_val fun u ↦ u.2).subtype_mk _)
  -- three-space as the open cube
  let s : (Fin 3 → ℝ) → plBall 3 := fun x ↦ ⟨(Homeomorph.unitBall x : Fin 3 → ℝ), by
    rw [plBall_eq_closedBall]
    exact ball_subset_closedBall (Homeomorph.unitBall x).2⟩
  have hs : IsOpenEmbedding s := by
    refine ⟨IsEmbedding.of_comp (g := Subtype.val)
      ((continuous_subtype_val.comp Homeomorph.unitBall.continuous).subtype_mk _)
      continuous_subtype_val ?_, ?_⟩
    · show IsEmbedding fun x : Fin 3 → ℝ ↦ (Homeomorph.unitBall x : Fin 3 → ℝ)
      exact IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding
    convert (isOpen_ball (x := (0 : Fin 3 → ℝ)) (ε := 1)).preimage
      (continuous_subtype_val (p := fun x ↦ x ∈ plBall 3))
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (Homeomorph.unitBall y).2
    · intro hx
      exact ⟨Homeomorph.unitBall.symm ⟨x.1, hx⟩, Subtype.ext (by simp [s])⟩
  have hrange : ∀ u : plBall 3, u ∈ range s ↔ (u : Fin 3 → ℝ) ∉ plSphere 2 := fun u ↦ by
    have hu : ‖(u : Fin 3 → ℝ)‖ ≤ 1 := by
      rw [← mem_closedBall_zero_iff, ← plBall_eq_closedBall]; exact u.2
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨y, rfl⟩
      exact (mem_ball_zero_iff.1 (Homeomorph.unitBall y).2).ne
    · intro h
      exact ⟨Homeomorph.unitBall.symm ⟨u.1, mem_ball_zero_iff.2 (hu.lt_of_ne h)⟩,
        Subtype.ext (by simp [s])⟩
  have hout : ∀ u : plBall 3, (u : Fin 3 → ℝ) ∈ plSphere 2 → (e u : E) ∈ R := fun u hu ↦
    hjR.le (mem_image_of_mem j hu)
  obtain ⟨z, hz⟩ := (plSphere_eq_sphere 2).symm ▸
    (NormedSpace.sphere_nonempty (E := Fin 3 → ℝ) (x := 0)).2 zero_le_one
  refine isPLCell_nonnegSet_of_sphere_level hK hP hKc hψ (i := e ∘ s)
    (e.isOpenEmbedding.comp hs) (fun y hy ↦ ?_) (p := e ⟨z, plSphere_subset_plBall 2 hz⟩) ?_
    fun x hx h0 ↦ hB.exists_interior_chart hx fun hxR ↦ (hR x hxR).not_ge h0
  · have hu : e.symm y ∈ range s := (hrange _).2 fun h ↦
      (hR _ (hout _ h)).not_ge (by simpa using hy)
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, by rw [Function.comp_apply, hx, e.apply_symm_apply]⟩
  · rintro ⟨x, hx⟩
    exact (hrange _).1 ⟨x, e.injective hx⟩ hz

/-- In a piecewise-linear three-sphere each side of a sphere level is a cell with the level as its
boundary. -/
theorem isPLCell_nonnegSet_of_plSphere (hK : K.faces.Finite)
    (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0) {φ : (Fin 4 → ℝ) → E}
    (hφ : IsPiecewiseAffineBijOn φ (plSphere 3) K.space) {ψ : (Fin 3 → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere 2) (levelSet K P)) :
    IsPLCell 2 (nonnegSet K P) (levelSet K P) := by
  have : CompactSpace (plSphere 3) := isCompact_iff_compactSpace.1 (isCompact_plSphere 3)
  let e : plSphere 3 ≃ₜ K.space := Continuous.homeoOfEquivCompactToT2 (f := hφ.bijOn.equiv φ)
    ((hφ.isPiecewiseAffineOn.1.comp_continuous continuous_subtype_val fun u ↦ u.2).subtype_mk _)
  let h : K.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    e.symm.trans (plSphereHomeomorph 3)
  have hKc : IsPreconnected K.space := by
    rw [← hφ.bijOn.image_eq, plSphere_eq_sphere]
    refine (isPreconnected_sphere ?_ _ _).image _
      (plSphere_eq_sphere 3 ▸ hφ.isPiecewiseAffineOn.1)
    rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
    norm_num
  have hjc : ContinuousOn ψ (sphere 0 1) := plSphere_eq_sphere 2 ▸ hψ.isPiecewiseAffineOn.1
  obtain ⟨c, -, -, hcs⟩ := exists_bicollar hK hP hjc (plSphere_eq_sphere 2 ▸ hψ.bijOn) one_pos
  obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (E := Fin 3 → ℝ) (x := 0)).2 zero_le_one
  set p : K.space := c (⟨z, hz⟩, -1)
  have hpneg : vertexMap K P p < 0 :=
    (neg_iff_of_signs (hcs _).1 (hcs _).2.1).2 (by norm_num)
  -- three-space as the complement of that point
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let st := stereographic' 3 (h p)
  have hsrc : st.symm.source = univ := by simp [st]
  let i : (Fin 3 → ℝ) → K.space :=
    h.symm ∘ st.symm ∘ (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm
  have hi : IsOpenEmbedding i := h.symm.isOpenEmbedding.comp
    ((st.symm.isOpenEmbedding hsrc).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toHomeomorph.isOpenEmbedding)
  have hir : range i = {p}ᶜ := by
    have hr : range st.symm = {h p}ᶜ := by
      rw [← image_univ, ← hsrc, st.symm.image_source_eq_target]
      simp [st]
    rw [range_comp, EquivLike.range_comp (f := (st.symm : _ → _)), hr,
      image_compl_eq h.symm.bijective, image_singleton, h.symm_apply_apply]
  refine isPLCell_nonnegSet_of_sphere_level hK hP hKc hψ hi (fun y hy ↦ hir.ge fun hyp ↦ ?_)
    (p := p) (fun hp ↦ hir.le hp rfl) fun x hx _ ↦ exists_interior_chart_of_plSphere hφ hx
  rw [mem_singleton_iff.1 hyp] at hy
  linarith

end Canon.Ends
