/-
Motions that carry one bicollar of a surface smoothly to another.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Topology.BandCarry
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Carrying a band smoothly to a band

After a motion inside the band, a homeomorphism that carries the middle of one band of a compact
surface to that of another carries a thin part of the band to the other by the product of a
diffeomorphism of the surfaces with the identity: the segments are matched, and then the
homeomorphism of the middles is smoothed and the motion pushed along the segments.

## Main results

* `FieldTheoryResults.RTDefect.exists_smooth_band_motion`.
-/

open Set Function Filter Topology
open DefectTQFT.RTDefect
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {F F' M M' : Type*} [TopologicalSpace F] [TopologicalSpace F'] [TopologicalSpace M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [ChartedSpace (EuclideanHalfSpace 2) F'] [IsManifold (𝓡∂ 2) ∞ F']

/-- A plane chart, inside a given open set, about an interior point of a surface with boundary. -/
theorem exists_planeChart {x : F} (hx : (𝓡∂ 2).IsInteriorPoint x) {U : Set F} (hU : IsOpen U)
    (hxU : x ∈ U) :
    ∃ Φ : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℂ) F ℂ ∞, x ∈ Φ.source ∧ Φ.source ⊆ U := by
  obtain ⟨Φ, hΦ, -⟩ := Canon.isLocalDiffeomorphAt_extChartAt hx
  let Ψ := Φ.trans
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph
  refine ⟨{ toPartialEquiv := (Ψ.toOpenPartialHomeomorph.restrOpen U hU).toPartialEquiv
            open_source := (Ψ.toOpenPartialHomeomorph.restrOpen U hU).open_source
            open_target := (Ψ.toOpenPartialHomeomorph.restrOpen U hU).open_target
            contMDiffOn_toFun := Ψ.contMDiffOn_toFun.mono inter_subset_left
            contMDiffOn_invFun := Ψ.contMDiffOn_invFun.mono inter_subset_left },
    ⟨⟨hΦ, mem_univ _⟩, hxU⟩, inter_subset_right⟩

variable [CompactSpace M] [T2Space M] [T2Space M'] [CompactSpace F] [T2Space F] [CompactSpace F']
  [T2Space F'] {c : F × ℝ → M} {c' : F' × ℝ → M'}

/-- **A band carried smoothly to a band.**  Let `g` carry the middle of the band `c` to that of
`c'` by `ψ` and the positive side to the positive side; over the open set `U` let it be `ψ` on the
segments, with `ψ` smooth there.  If the boundaries and the middle's points in the closed set `A`
lie over `U`, then a motion supported in the band which fixes `A` makes `g` carry a thin part of
`c` to `c'` by a diffeomorphism of the surfaces times the identity. -/
theorem exists_smooth_band_motion (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (g : M ≃ₜ M') (ψ : F ≃ₜ F') (h0 : ∀ x, g (c (x, 0)) = c' (ψ x, 0))
    (hside : ∀ x, ∀ᶠ r in 𝓝[>] (0 : ℝ), g (c (x, r)) ∈ c' '' {q | 0 < q.2})
    {A : Set M} (hA : IsClosed A) {U : Set F} (hU : IsOpen U)
    (hA0 : ∀ x, c (x, 0) ∈ A → x ∈ U)
    (hagree : ∀ x ∈ U, ∀ r, g (c (x, r)) = c' (ψ x, r))
    (hreg : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ x)
    (hbd : (𝓡∂ 2).boundary F ⊆ U) (hbd' : ψ ⁻¹' (𝓡∂ 2).boundary F' ⊆ U) :
    ∃ ρ > (0 : ℝ), ∃ T : M ≃ₜ M, Canon.IsIsotopicToIdRel ((range c)ᶜ ∪ A) T ∧
      ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F', ∀ x r, |r| ≤ ρ → g (T (c (x, r))) = c' (φ x, r) := by
  set A₀ : Set F := {x | c (x, 0) ∈ A} ∪ (𝓡∂ 2).boundary F ∪ ψ ⁻¹' (𝓡∂ 2).boundary F'
  have hA₀ : IsClosed A₀ :=
    ((hA.preimage (hc.continuous.comp (Continuous.prodMk_left 0))).union
      ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))).union
        (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).preimage ψ.continuous)
  obtain ⟨O₂, hO₂, hA₂, hO₂U⟩ := normal_exists_closure_subset hA₀ hU
    (union_subset (union_subset hA0 hbd) hbd')
  obtain ⟨O₁, hO₁, hA₁, hO₁O₂⟩ := normal_exists_closure_subset hA₀ hO₂ hA₂
  have hO₁U : O₁ ⊆ U := (subset_closure.trans hO₁O₂).trans (subset_closure.trans hO₂U)
  obtain ⟨ρ, hρ, T₁, hT₁, hcarry, hmeet⟩ := exists_carry_band hc hc' g ψ h0 hside hA hO₁
    (fun x hx => hA₁ (.inl (.inl hx))) fun x hx => hagree x (hO₁U hx)
  -- the homeomorphism of the middles made smooth
  obtain ⟨τ, hτ, hτb, hτ0, hτfix, hτd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡∂ 2) ψ
    (K := closure O₂) (C := O₂ᶜ) (U := (closure O₁)ᶜ) isClosed_closure
    (fun x hx => hreg x (hO₂U hx)) hO₂.isClosed_compl.isCompact
    (fun x hx => exists_planeChart ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x |>.2
      fun h => hx (hA₂ (.inl (.inr h)))) isClosed_closure.isOpen_compl fun h => hx (hO₁O₂ h))
    fun x hx => (exists_planeChart ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint (ψ x) |>.2
      fun h => hx (hA₂ (.inr h))) isOpen_univ (mem_univ _)).imp fun _ h => h.1
  have hloc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ ∘ τ 1) := fun x =>
    hτd x ((em (x ∈ O₂)).elim (fun h => .inl (subset_closure h)) .inr)
  let φ := hloc.diffeomorphOfBijective (ψ.bijective.comp (hτb 1))
  -- that motion, fading out along the segments
  have hbij : Bijective fun p : I × F => (p.1, τ p.1 p.2) := by
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 ((hτb q.1).1 (h1 ▸ h2))
    · obtain ⟨x, hx⟩ := (hτb p.1).2 p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩
  let G : I × F ≃ₜ I × F := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij) (continuous_fst.prodMk hτ)
  have hG : ∀ p, G p = (p.1, τ p.1 p.2) := fun p => rfl
  have hG' : ∀ p, (G.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← G.apply_symm_apply p, hG]
  let θ : I × ℝ → I := fun p => projIcc 0 1 zero_le_one ((p.1 : ℝ) * (2 - 2 * |p.2| / ρ))
  have hθ : Continuous θ := continuous_projIcc.comp (by fun_prop)
  let Q : I × (F × ℝ) ≃ₜ I × (F × ℝ) :=
    { toFun := fun p => (p.1, (τ (θ (p.1, p.2.2)) p.2.1, p.2.2))
      invFun := fun p => (p.1, ((G.symm (θ (p.1, p.2.2), p.2.1)).2, p.2.2))
      left_inv := fun p => by
        simp only [show (θ (p.1, p.2.2), τ (θ (p.1, p.2.2)) p.2.1) = G (θ (p.1, p.2.2), p.2.1)
          from rfl, G.symm_apply_apply]
      right_inv := fun p => by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        have h := congrArg Prod.snd (G.apply_symm_apply (θ (p.1, p.2.2), p.2.1))
        rwa [hG, hG'] at h
      continuous_toFun := continuous_fst.prodMk (((hτ.comp ((hθ.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))).prodMk (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk (((continuous_snd.comp G.symm.continuous).comp
        ((hθ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)) }
  let f₂ : F × ℝ ≃ₜ F × ℝ :=
    { toFun := fun p => (Q (1, p)).2
      invFun := fun p => (Q.symm (1, p)).2
      left_inv := fun p => congrArg Prod.snd (Q.symm_apply_apply (1, p))
      right_inv := fun p => congrArg Prod.snd (Q.apply_symm_apply (1, p))
      continuous_toFun := continuous_snd.comp (Q.continuous.comp (Continuous.prodMk_right 1))
      continuous_invFun :=
        continuous_snd.comp (Q.symm.continuous.comp (Continuous.prodMk_right 1)) }
  have hθ0 : ∀ s r, ρ ≤ |r| → θ (s, r) = 0 := fun s r hr => by
    refine projIcc_of_le_left _ (mul_nonpos_of_nonneg_of_nonpos s.2.1 ?_)
    rw [sub_nonpos, le_div_iff₀ hρ]
    linarith
  have hiso : Canon.IsIsotopicToIdRel ((univ ×ˢ Icc (-ρ) ρ)ᶜ ∪ closure O₁ ×ˢ univ) f₂ := by
    refine ⟨Q, fun p => rfl, fun p => ?_, fun p => rfl, fun s p hp => ?_⟩
    · refine Prod.ext rfl (Prod.ext ?_ rfl)
      change τ (θ (0, p.2)) p.1 = p.1
      rw [show θ (0, p.2) = 0 from projIcc_of_le_left _ (by simp), hτ0]
    · refine Prod.ext rfl (Prod.ext ?_ rfl)
      change τ (θ (s, p.2)) p.1 = p.1
      rcases hp with hp | hp
      · rw [hθ0 s p.2 (le_of_lt (not_le.1 fun h => hp ⟨mem_univ _, abs_le.1 h⟩)), hτ0]
      · exact hτfix _ _ fun h => h hp.1
  obtain ⟨T₂, hT₂, hT₂c, -⟩ := hiso.exists_extend hc (isCompact_univ.prod isCompact_Icc)
    subset_union_left
  refine ⟨ρ / 2, by positivity, T₂.trans T₁, (hT₂.mono ?_).trans hT₁, φ, fun x r hr => ?_⟩
  · rintro y (hy | hy)
    · exact .inl fun h => hy (image_subset_range _ _ h)
    · by_cases h : y ∈ c '' (univ ×ˢ Icc (-ρ) ρ)
      · obtain ⟨⟨x, r⟩, ⟨-, hr⟩, rfl⟩ := h
        exact .inr ⟨(x, r), .inr ⟨subset_closure (hmeet x r (abs_le.2 hr) hy), mem_univ _⟩, rfl⟩
      · exact .inl h
  · change g (T₁ (T₂ (c (x, r)))) = c' (ψ (τ 1 x), r)
    rw [hT₂c, show f₂ (x, r) = (τ (θ (1, r)) x, r) from rfl,
      show θ (1, r) = 1 from projIcc_of_right_le _ (by
        simp only [Icc.coe_one, one_mul]
        rw [le_sub_comm, div_le_iff₀ hρ]
        linarith), hcarry _ _ (hr.trans (by linarith))]

end FieldTheoryResults.RTDefect

end
