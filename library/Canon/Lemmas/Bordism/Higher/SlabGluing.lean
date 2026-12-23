import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Bordism.Higher.SlabSquare
import Canon.Lemmas.Bordism.LevelCut
import Canon.Lemmas.Bordism.Unoriented.ShrinkCollars
import Canon.Lemmas.Manifold.CollarOfGerm
import Canon.Lemmas.Manifold.EmbeddedCollar

/-!
# Slabs compose

A slab cut at a regular level is glued from its two parts: a neighbourhood of the level is a
product, and its two halves are collars of the parts.

## Main results

* `HigherBord.exists_slab_bicollar`: a neighbourhood of a regular level is a product.
* `HigherBord.IsSlab.comp`: the class of the slab is the composite of those of its parts.
-/

open Set Function CategoryTheory
open scoped Manifold ContDiff Topology

namespace HigherBord

open Unoriented.BordismB (ClosedManifold)
open Unoriented (BordismB)

variable {k r : ℕ} {M N P : ClosedManifold k} {T : Set ((Fin r → ℝ) × ℝ)} {u v w ε : ℝ}

/-- A neighbourhood of a regular level is a product. -/
theorem exists_slab_bicollar (hε : 0 < ε) (hK : IsCompact (T ∩ {y | y.2 ∈ Icc (v - ε) (v + ε)}))
    (hreg : ∀ y ∈ T, y.2 ∈ Icc (v - ε) (v + ε) →
      IsSubmersiveOnAt (k + 1) T (LinearMap.snd ℝ (Fin r → ℝ) ℝ) ⊤ y)
    {e : N.carrier → Fin r → ℝ} (he : IsPlaced {x | (x, v) ∈ T} e) :
    ∃ b : ℝ × N.carrier → (Fin r → ℝ) × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ b ∧ Injective b ∧
      (∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) b p)) ∧
      (∀ p, b p ∈ T) ∧ (∀ y, b (0, y) = (e y, v)) ∧
      ∀ p, (b p).2 = v + 2 * ε / Real.pi * Real.arctan p.1 := by
  obtain ⟨⟨hes, hei, hed⟩, her⟩ := he
  let A : (Fin r → ℝ) × ℝ → (Fin r → ℝ) × ℝ := fun y => (y.1, v - ε + 2 * ε * y.2)
  have hA : ContDiff ℝ ∞ A :=
    contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))
  have hAd : ∀ y z, fderiv ℝ A y z = (z.1, 2 * ε * z.2) := fun y z => by
    have h : HasFDerivAt A ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) ℝ).prod
        ((2 * ε) • ContinuousLinearMap.snd ℝ (Fin r → ℝ) ℝ)) y :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul (2 * ε)).const_add (v - ε))
    rw [h.fderiv]
    rfl
  have h2 : (2 * ε) ≠ 0 := by positivity
  have hAI : ∀ t, v - ε + 2 * ε * t ∈ Icc (v - ε) (v + ε) ↔ t ∈ Icc (0 : ℝ) 1 := fun t => by
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h, h'⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hsub : ∀ y ∈ A ⁻¹' T, y.2 ∈ Icc (0 : ℝ) 1 →
      IsSubmersiveOnAt (k + 1) (A ⁻¹' T) (LinearMap.snd ℝ (Fin r → ℝ) ℝ) ⊤ y := fun y hy hy' =>
    (hreg (A y) hy ((hAI _).2 hy')).preimage_contDiff hA rfl
      (fun K _ z => ⟨(z.1, z.2 / (2 * ε)), 0, K.zero_mem, by
        rw [hAd, add_zero]
        exact Prod.ext rfl (mul_div_cancel₀ _ h2).symm⟩)
      (fun K hK s _ => by
        obtain ⟨z, hz, hzs⟩ := hK (2 * ε * s) trivial
        refine ⟨(z.1, s), ?_, rfl⟩
        rw [hAd]
        exact (show z = (z.1, 2 * ε * s) from Prod.ext rfl hzs) ▸ hz)
      fun _ _ => trivial
  obtain ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, -, hmem⟩ := exists_slab_isotopy (T := A ⁻¹' T)
    (ℓ := (0 : (Fin r → ℝ) →L[ℝ] ℝ)) (by
      have hB : ∀ y, ((A y).1, ((A y).2 - (v - ε)) / (2 * ε)) = y := fun y => Prod.ext rfl <| by
        show (v - ε + 2 * ε * y.2 - (v - ε)) / (2 * ε) = y.2
        field_simp
        ring
      have hB' : ∀ y : (Fin r → ℝ) × ℝ, A (y.1, (y.2 - (v - ε)) / (2 * ε)) = y := fun y =>
        Prod.ext rfl <| by
          show v - ε + 2 * ε * ((y.2 - (v - ε)) / (2 * ε)) = y.2
          field_simp
          ring
      have h := hK.image (f := fun y => (y.1, (y.2 - (v - ε)) / (2 * ε))) (by fun_prop)
      convert h using 1
      refine Set.ext fun y => ⟨fun ⟨hy, _, hy'⟩ => ⟨A y, ⟨hy, (hAI _).2 hy'⟩, hB y⟩, ?_⟩
      rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      have hz2 : z.2 = v - ε + 2 * ε * ((z.2 - (v - ε)) / (2 * ε)) :=
        (congrArg Prod.snd (hB' z)).symm
      have hz3 : A (z.1, (z.2 - (v - ε)) / (2 * ε)) ∈ T := by
        rw [hB']
        exact hz
      refine ⟨hz3, by simp, (hAI _).1 ?_⟩
      rw [← hz2]
      exact hz') (fun y hy => by
      obtain ⟨-, c, F, -, hF, -⟩ := hsub y hy.1 hy.2.2
      exact ⟨c, F, hF⟩) fun y hy => by
      obtain ⟨L, U, hU, hyU, hL, hLt⟩ := IsSubmersiveOnAt.exists_tangent_lift (S := ℝ)
        (P := ContinuousLinearMap.snd ℝ (Fin r → ℝ) ℝ) (W := fun _ => ContinuousLinearMap.id ℝ ℝ)
        (hsub y hy.1 hy.2.2) (fun _ _ _ _ => trivial) (.of_forall fun _ => contDiffAt_const)
        fun _ _ => trivial
      exact ⟨fun z => L z 1, U, hU, hyU, hL.clm_apply contDiffOn_const, fun z hz =>
        ⟨fun hz' => hLt z hz hz' 1, fun _ => rfl⟩⟩
  let σ : ℝ → ℝ := fun s => 1 / 2 + Real.arctan s / Real.pi
  have hπ := Real.pi_pos
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.add (Real.contDiff_arctan.div_const _)
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s => by
    have h1 := Real.neg_pi_div_two_lt_arctan s
    have h2 := Real.arctan_lt_pi_div_two s
    constructor
    · show 0 ≤ 1 / 2 + Real.arctan s / Real.pi
      have : -(1 / 2) ≤ Real.arctan s / Real.pi := by
        rw [le_div_iff₀ hπ]
        linarith
      linarith
    · show 1 / 2 + Real.arctan s / Real.pi ≤ 1
      have : Real.arctan s / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]
        linarith
      linarith
  let c : ℝ → ℝ := fun s => v + 2 * ε / Real.pi * Real.arctan s
  have hcσ : ∀ s, v - ε + 2 * ε * σ s = c s := fun s => by
    show v - ε + 2 * ε * (1 / 2 + Real.arctan s / Real.pi) = v + 2 * ε / Real.pi * Real.arctan s
    ring
  have hcs : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  let a : ℝ → N.carrier → Fin r → ℝ := fun s y => Θ (σ s) (Ξ (1 / 2) (e y))
  have hΞ' : ContDiff ℝ ∞ (Ξ (1 / 2)) := hΞ.comp (contDiff_const.prodMk contDiff_id)
  have has : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, Fin r → ℝ) ∞ fun p : ℝ × N.carrier => a p.1 p.2 :=
    hΘ.contMDiff.comp ((hσs.contMDiff.comp contMDiff_fst).prodMk_space
      (hΞ'.contMDiff.comp (hes.comp contMDiff_snd)))
  have hbs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞
      fun p : ℝ × N.carrier => (a p.1 p.2, c p.1) :=
    has.prodMk_space (hcs.contMDiff.comp contMDiff_fst)
  refine ⟨fun p => (a p.1 p.2, c p.1), hbs, fun p q h => ?_, fun p => ?_, fun p => ?_, fun y => ?_,
    fun p => rfl⟩
  · have h1 : p.1 = q.1 := Real.arctan_injective <| by
      have h' : c p.1 = c q.1 := congrArg Prod.snd h
      have h3 : 2 * ε / Real.pi ≠ 0 := by positivity
      exact mul_left_cancel₀ h3 (add_left_cancel h')
    have h2 : a p.1 p.2 = a q.1 q.2 := congrArg Prod.fst h
    rw [h1] at h2
    refine Prod.ext h1 (hei ?_)
    have h3 := (hΞΘ _ _).symm.trans ((congrArg (Ξ (σ q.1)) h2).trans (hΞΘ _ _))
    exact (hΘΞ _ _).symm.trans ((congrArg (Θ (1 / 2)) h3).trans (hΘΞ _ _))
  · refine injective_mfderiv_of_level (c := c) (hbs.mdifferentiableAt (by simp))
      (hcs.contMDiff.mdifferentiableAt (by simp)) (fun _ => rfl) ?_ ?_
    · have h1 : HasDerivAt c (2 * ε / Real.pi * (1 / (1 + p.1 ^ 2))) p.1 :=
        ((Real.hasDerivAt_arctan p.1).const_mul _).const_add v
      have h3 : 2 * ε / Real.pi * (1 / (1 + p.1 ^ 2)) ≠ 0 := by positivity
      rw [mfderiv_eq_fderiv, h1.hasFDerivAt.fderiv]
      exact fun x y h => mul_right_cancel₀ (M₀ := ℝ) h3 h
    · refine injective_mfderiv_of_comp_eq (g := fun x => Θ (1 / 2) (Ξ (σ p.1) x))
        (has.comp (contMDiff_const.prodMk contMDiff_id))
        ((hΘ.comp (contDiff_const.prodMk contDiff_id)).comp
          (hΞ.comp (contDiff_const.prodMk contDiff_id))) (fun y => ?_) (hed p.2)
      show Θ (1 / 2) (Ξ (σ p.1) (Θ (σ p.1) (Ξ (1 / 2) (e y)))) = e y
      rw [hΞΘ, hΘΞ]
  · have h1 : (Ξ (1 / 2) (e p.2), (0 : ℝ)) ∈ A ⁻¹' T := by
      refine (hmem (1 / 2) ⟨by norm_num, by norm_num⟩ _ (by simp)).1 ?_
      have h2 : e p.2 ∈ {x | (x, v) ∈ T} := her ▸ mem_range_self p.2
      rw [hΘΞ]
      show (e p.2, v - ε + 2 * ε * (1 / 2)) ∈ T
      rwa [show v - ε + 2 * ε * (1 / 2) = v by ring]
    have h3 : (a p.1 p.2, v - ε + 2 * ε * σ p.1) ∈ T := (hmem (σ p.1) (hσ _) _ (by simp)).2 h1
    rwa [hcσ] at h3
  · refine Prod.ext ?_ ?_
    · show Θ (1 / 2 + Real.arctan 0 / Real.pi) (Ξ (1 / 2) (e y)) = e y
      rw [Real.arctan_zero, zero_div, add_zero, hΘΞ]
    · show v + 2 * ε / Real.pi * Real.arctan 0 = v
      rw [Real.arctan_zero, mul_zero, add_zero]

/-- Half of a product neighbourhood of the boundary, taken in an embedded manifold with boundary, is
a collar. -/
theorem exists_collar_of_bicollar {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) X] [IsManifold (𝓡∂ (k + 1)) ∞ X]
    {J : X → (Fin r → ℝ) × ℝ} (hJ : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ J)
    (hJi : Injective J)
    (hJd : ∀ x, Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) J x))
    {b : ℝ × N.carrier → (Fin r → ℝ) × ℝ}
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ b) (hbi : Injective b)
    (hbd : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) b p)) {σ : ℝ}
    (hσ : σ ≠ 0) (hr : ∀ p : EuclideanHalfSpace 1 × N.carrier,
      b (σ * Manifold.halfLineCoord p.1, p.2) ∈ range J)
    (hbX : ∀ x y, J x = b (0, y) → x ∈ (𝓡∂ (k + 1)).boundary X) :
    ∃ c : EuclideanHalfSpace 1 × N.carrier → X,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ c ∧ Injective c ∧
      ∃ δ > (0 : ℝ), ∀ p, Manifold.halfLineCoord p.1 < δ →
        J (c p) = b (σ * Manifold.halfLineCoord p.1, p.2) := by
  choose c₀ hc₀ using hr
  have hz : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  let q : EuclideanHalfSpace 1 × N.carrier → ℝ × N.carrier := fun p =>
    (σ * Manifold.halfLineCoord p.1, p.2)
  have hq : ContMDiff ((𝓡∂ 1).prod (𝓡 k)) (𝓘(ℝ, ℝ).prod (𝓡 k)) ∞ q :=
    (contMDiff_const.mul (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk contMDiff_snd
  have hc₀s : ContMDiff ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ c₀ :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hJ hJi hJd (hb.comp hq) hc₀
  have hfoot : ∀ y, J (c₀ (Manifold.halfLineMk 0, y)) = b (0, y) := fun y => by
    rw [hc₀, hz, mul_zero]
  obtain ⟨c, hc, hci, δ, hδ, hcδ⟩ := Manifold.exists_collar_eq_germ hc₀s.continuous
    (fun x y h => by
      have h' := (hfoot x).symm.trans ((congrArg J h).trans (hfoot y))
      exact congrArg Prod.snd (hbi h')) fun y =>
    Manifold.isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hc₀s y (by
      have h : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) c₀
          (Manifold.halfLineMk 0, y)) := by
        have h1 : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 k)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) (b ∘ q)
            (Manifold.halfLineMk 0, y)) := by
          rw [mfderiv_comp _ (hb.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))]
          exact (hbd _).comp (BordismB.injective_mfderiv_signed_halfLine hσ _)
        rw [← show J ∘ c₀ = b ∘ q from funext hc₀,
          mfderiv_comp _ (hJ.mdifferentiableAt (by simp)) (hc₀s.mdifferentiableAt (by simp))] at h1
        exact Injective.of_comp h1
      let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin k) →L[ℝ]
          EuclideanSpace ℝ (Fin (k + 1)) :=
        mfderiv ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) c₀ (Manifold.halfLineMk 0, y)
      exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
        (by simp [add_comm])).1 h⟩) (.of_forall fun y' => hbX _ _ (hfoot y'))
  exact ⟨c, hc, hci, δ, hδ, fun p hp => (congrArg J (hcδ p hp)).trans (hc₀ p)⟩

variable {e : M.carrier → Fin r → ℝ} {e' : N.carrier → Fin r → ℝ}

/-- The collars of a slab may be replaced by any others. -/
theorem IsSlabEmbedding.exists_collars {W : BordismB M N} {J : W.carrier → (Fin r → ℝ) × ℝ}
    (h : IsSlabEmbedding T u v e e' W J) (huv : u ≠ v)
    {c : EuclideanHalfSpace 1 × M.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ c) (hci : Injective c)
    (hc0 : ∀ x, c (Manifold.halfLineMk 0, x) = W.inEnd x)
    {d : EuclideanHalfSpace 1 × N.carrier → W.carrier}
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ d) (hdi : Injective d)
    (hd0 : ∀ y, d (Manifold.halfLineMk 0, y) = W.outEnd y) :
    ∃ (W' : BordismB M N) (J' : W'.carrier → (Fin r → ℝ) × ℝ), IsSlabEmbedding T u v e e' W' J' ∧
      Unoriented.BordismB.Hom.mk W' = Unoriented.BordismB.Hom.mk W ∧ ∃ ε > (0 : ℝ),
        (∀ p, Manifold.halfLineCoord p.1 < ε → J' (W'.inCollar p) = J (c p)) ∧
        ∀ p, Manifold.halfLineCoord p.1 < ε → J' (W'.outCollar p) = J (d p) := by
  obtain ⟨⟨hJ, hJi, hJd⟩, hJr, hJ0, hJ1⟩ := h
  have hz : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 ↔ t = Manifold.halfLineMk 0 := fun t =>
    ⟨fun h => (Manifold.halfLineMk_coord t).symm.trans (congrArg _ h), fun h => by
      rw [h]
      exact Manifold.halfLineCoord_mk_of_nonneg le_rfl⟩
  have himg : ∀ {L : ClosedManifold k} {a a' : EuclideanHalfSpace 1 × L.carrier → W.carrier},
      (∀ x, a (Manifold.halfLineMk 0, x) = a' (Manifold.halfLineMk 0, x)) →
        a '' {p | p.1.1 0 = 0} = a' '' {p | p.1.1 0 = 0} := fun {L a a'} h => by
    refine image_congr fun p hp => ?_
    rw [show p = (Manifold.halfLineMk 0, p.2) from Prod.ext ((hz _).1 hp) rfl, h]
  obtain ⟨W', ψ, ε, hε, hin, hout⟩ := Unoriented.BordismB.exists_eq_collars_near_boundary hc hci hd
    hdi (fun x y h => huv <| by
      rw [hc0, hd0] at h
      exact congrArg (fun z : (Fin r → ℝ) × ℝ => z.2)
        ((hJ0 x).symm.trans ((congrArg J h).trans (hJ1 y)))) (by
      rw [himg (a := c) (a' := W.inCollar) hc0, himg (a := d) (a' := W.outCollar) hd0]
      exact W.boundary_eq)
  have hz0 : (Manifold.halfLineMk 0).1 0 < ε := by
    rw [(hz _).2 rfl]
    exact hε
  have hin0 : ∀ x, ψ (W'.inEnd x) = W.inEnd x := fun x => (hin _ hz0).trans (hc0 x)
  have hout0 : ∀ y, ψ (W'.outEnd y) = W.outEnd y := fun y => (hout _ hz0).trans (hd0 y)
  refine ⟨W', J ∘ ψ, ⟨⟨hJ.comp ψ.contMDiff, hJi.comp ψ.injective, fun x => ?_⟩, ?_, fun x => ?_,
    fun y => ?_⟩, Unoriented.BordismB.Hom.mk_eq_mk
      (Unoriented.BordismB.equiv_of_boundary ψ hin0 hout0), ε, hε,
    fun p hp => congrArg J (hin p hp), fun p hp => congrArg J (hout p hp)⟩
  · rw [mfderiv_comp x (hJ.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp))]
    exact (hJd _).comp (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective
  · rw [Surjective.range_comp (f := ψ) (fun q => ⟨ψ.symm q, ψ.apply_symm_apply q⟩) J, hJr]
  · rw [comp_apply, hin0, hJ0]
  · rw [comp_apply, hout0, hJ1]

/-- A map is an immersion where it is one after a local diffeomorphism. -/
theorem contMDiffAt_and_injective_of_isLocalDiffeomorphAt {E H E' H' V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Z X : Type*} [TopologicalSpace Z] [ChartedSpace H Z]
    [TopologicalSpace X] [ChartedSpace H' X] {q : Z → X} {J : X → V} {g : Z → V} {z : Z}
    (hq : IsLocalDiffeomorphAt I I' ∞ q z) (hg : ContMDiffAt I 𝓘(ℝ, V) ∞ g z)
    (hgd : Injective (mfderiv I 𝓘(ℝ, V) g z)) (h : J ∘ q =ᶠ[𝓝 z] g) :
    ContMDiffAt I' 𝓘(ℝ, V) ∞ J (q z) ∧ Injective (mfderiv I' 𝓘(ℝ, V) J (q z)) := by
  have hJ : ContMDiffAt I' 𝓘(ℝ, V) ∞ J (q z) :=
    hq.contMDiffAt_comp_iff.1 (hg.congr_of_eventuallyEq h)
  refine ⟨hJ, ?_⟩
  rw [← h.mfderiv_eq, mfderiv_comp z (hJ.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp))] at hgd
  intro v w hvw
  obtain ⟨v', rfl⟩ := (hq.mfderivToContinuousLinearEquiv (by simp)).surjective v
  obtain ⟨w', rfl⟩ := (hq.mfderivToContinuousLinearEquiv (by simp)).surjective w
  exact congrArg _ (hgd hvw)

/-- **Slabs compose.** -/
theorem IsSlab.comp (hε : 0 < ε) (huε : u ≤ v - ε) (hwε : v + ε ≤ w)
    (hK : IsCompact (T ∩ {y | y.2 ∈ Icc (v - ε) (v + ε)}))
    (hreg : ∀ y ∈ T, y.2 ∈ Icc (v - ε) (v + ε) →
      IsSubmersiveOnAt (k + 1) T (LinearMap.snd ℝ (Fin r → ℝ) ℝ) ⊤ y)
    (he' : IsPlaced {x | (x, v) ∈ T} e') {e'' : P.carrier → Fin r → ℝ} {f : M ⟶ N} {g : N ⟶ P}
    (hf : IsSlab T u v e e' f) (hg : IsSlab T v w e' e'' g) : IsSlab T u w e e'' (f ≫ g) := by
  obtain ⟨b, hbs, hbi, hbd, hbT, hb0, hbl⟩ := exists_slab_bicollar hε hK hreg he'
  obtain ⟨W₁, J₁, h₁, rfl⟩ := hf
  obtain ⟨W₂, J₂, h₂, rfl⟩ := hg
  have hz : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hlev : ∀ p, (0 ≤ p.1 → (b p).2 ∈ Icc v w) ∧ (p.1 ≤ 0 → (b p).2 ∈ Icc u v) := fun p => by
    have hπ := Real.pi_pos
    have h1 : 2 * ε / Real.pi * Real.arctan p.1 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hπ]
      nlinarith [Real.arctan_lt_pi_div_two p.1]
    have h2 : -ε ≤ 2 * ε / Real.pi * Real.arctan p.1 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
      nlinarith [Real.neg_pi_div_two_lt_arctan p.1]
    have h3 : 0 ≤ 2 * ε / Real.pi := by positivity
    rw [hbl]
    exact ⟨fun h => ⟨by linarith [mul_nonneg h3 (Real.arctan_nonneg.2 h)], by linarith⟩,
      fun h => ⟨by linarith, by
        linarith [mul_nonpos_of_nonneg_of_nonpos h3
          ((Real.arctan_strictMono.monotone h).trans_eq Real.arctan_zero)]⟩⟩
  obtain ⟨c₁, hc₁, hc₁i, δ₁, hδ₁, hc₁b⟩ := exists_collar_of_bicollar h₁.1.1 h₁.1.2.1 h₁.1.2.2 hbs
    hbi hbd (σ := -1) (by norm_num) (fun p => by
      rw [h₁.2.1]
      exact ⟨hbT _, (hlev _).2 (by linarith [Manifold.halfLineCoord_nonneg p.1])⟩) fun x y h => by
      obtain rfl : x = W₁.outEnd y := h₁.1.2.1 (h.trans ((hb0 y).trans (h₁.2.2.2 y).symm))
      exact W₁.boundary_eq ▸ Or.inr ⟨_, hz, rfl⟩
  obtain ⟨c₂, hc₂, hc₂i, δ₂, hδ₂, hc₂b⟩ := exists_collar_of_bicollar h₂.1.1 h₂.1.2.1 h₂.1.2.2 hbs
    hbi hbd (σ := 1) (by norm_num) (fun p => by
      rw [h₂.2.1]
      exact ⟨hbT _, (hlev _).1 (by linarith [Manifold.halfLineCoord_nonneg p.1])⟩) fun x y h => by
      obtain rfl : x = W₂.inEnd y := h₂.1.2.1 (h.trans ((hb0 y).trans (h₂.2.2.1 y).symm))
      exact W₂.boundary_eq ▸ Or.inl ⟨_, hz, rfl⟩
  obtain ⟨W₁', J₁', h₁', hW₁, ε₁, hε₁, -, ho₁⟩ := h₁.exists_collars (by linarith : u < v).ne
    W₁.isLocalDiffeomorph_inCollar W₁.injective_inCollar (fun _ => rfl) hc₁ hc₁i fun y =>
      h₁.1.2.1 (by rw [hc₁b _ (hz.trans_lt hδ₁), hz, mul_zero, hb0, h₁.2.2.2])
  obtain ⟨W₂', J₂', h₂', hW₂, ε₂, hε₂, hi₂, -⟩ := h₂.exists_collars (by linarith : v < w).ne
    hc₂ hc₂i (fun y => h₂.1.2.1 (by rw [hc₂b _ (hz.trans_lt hδ₂), hz, mul_zero, hb0, h₂.2.2.1]))
    W₂.isLocalDiffeomorph_outCollar W₂.injective_outCollar fun _ => rfl
  rw [← hW₁, ← hW₂]
  obtain ⟨X, j₁, j₂, hG⟩ := Unoriented.BordismB.exists_isGluing W₁' W₂'
  have hJ : ∀ x, ∃ y, (∀ w, j₁ w = x → J₁' w = y) ∧ ∀ w, j₂ w = x → J₂' w = y := fun x => by
    have hs : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ → J₁' w₁ = J₂' w₂ := fun w₁ w₂ h => by
      obtain ⟨y, rfl, rfl⟩ := (hG.eq_iff _ _).1 h
      exact (h₁'.2.2.2 y).trans (h₂'.2.2.1 y).symm
    rcases hG.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨J₁' w, fun w' h => congrArg J₁' (hG.injective_left h),
        fun w' h => (hs _ _ h.symm).symm⟩
    · exact ⟨J₂' w, fun w' h => hs _ _ h, fun w' h => congrArg J₂' (hG.injective_right h)⟩
  choose J hJ₁ hJ₂ using hJ
  have hj₁ : ∀ w, J (j₁ w) = J₁' w := fun w => (hJ₁ _ w rfl).symm
  have hj₂ : ∀ w, J (j₂ w) = J₂' w := fun w => (hJ₂ _ w rfl).symm
  have hbic : ∀ y, J ∘ Unoriented.BordismB.bicollar W₁' W₂' j₁ j₂ =ᶠ[𝓝 (0, y)] b := fun y => by
    have hδ : ∀ δ > (0 : ℝ), ∀ᶠ p : ℝ × N.carrier in 𝓝 (0, y), |p.1| < δ := fun δ hδ =>
      (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (by simpa)
    filter_upwards [hδ δ₁ hδ₁, hδ δ₂ hδ₂, hδ ε₁ hε₁, hδ ε₂ hε₂] with p h1 h2 h3 h4
    rw [Function.comp_apply, Unoriented.BordismB.bicollar]
    split_ifs with hp
    · have ht : Manifold.halfLineCoord (Manifold.halfLineMk (-p.1)) = -p.1 :=
        Manifold.halfLineCoord_mk_of_nonneg (by linarith)
      rw [abs_of_nonpos hp] at h1 h3
      rw [hj₁, ho₁ _ (ht.trans_lt h3), hc₁b _ (ht.trans_lt h1), ht, neg_one_mul, neg_neg]
    · have ht : Manifold.halfLineCoord (Manifold.halfLineMk p.1) = p.1 :=
        Manifold.halfLineCoord_mk_of_nonneg (by linarith)
      rw [abs_of_pos (not_le.1 hp)] at h2 h4
      rw [hj₂, hi₂ _ (ht.trans_lt h4), hc₂b _ (ht.trans_lt h2), ht, one_mul]
  have hbic' := fun y => contMDiffAt_and_injective_of_isLocalDiffeomorphAt
    (hG.isLocalDiffeomorphAt_bicollar y) hbs.contMDiffAt (hbd _) (hbic y)
  have key : ∀ x, ContMDiffAt (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ J x ∧
      Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) J x) := fun x => by
    rcases hG.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W₁'.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (Unoriented.BordismB.IsGluing.mem_outSeam_iff W₁' w).1 hw
        rw [← hG.bicollar_zero y]
        exact hbic' y
      · exact contMDiffAt_and_injective_of_isLocalDiffeomorphAt (hG.isLocalDiffeomorphAt_left w hw)
          h₁'.1.1.contMDiffAt (h₁'.1.2.2 w) (.of_forall hj₁)
    · by_cases hw : w ∈ W₂'.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (Unoriented.BordismB.IsGluing.mem_inSeam_iff W₂' w).1 hw
        rw [← (hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩, ← hG.bicollar_zero y]
        exact hbic' y
      · exact contMDiffAt_and_injective_of_isLocalDiffeomorphAt (hG.isLocalDiffeomorphAt_right w hw)
          h₂'.1.1.contMDiffAt (h₂'.1.2.2 w) (.of_forall hj₂)
  refine ⟨X, J, ⟨⟨fun x => (key x).1, ?_, fun x => (key x).2⟩, ?_, fun x => ?_, fun y => ?_⟩,
    Unoriented.BordismB.Hom.mk_comp_mk_eq_of_isGluing hG⟩
  · have hs : ∀ w₁ w₂, J₁' w₁ = J₂' w₂ → j₁ w₁ = j₂ w₂ := fun w₁ w₂ h => by
      have m₁ : J₁' w₁ ∈ T ∩ {y | y.2 ∈ Icc u v} := h₁'.2.1 ▸ mem_range_self w₁
      have m₂ : J₂' w₂ ∈ T ∩ {y | y.2 ∈ Icc v w} := h₂'.2.1 ▸ mem_range_self w₂
      have hv : (J₁' w₁).2 = v := le_antisymm m₁.2.2 (h ▸ m₂.2.1)
      have hT : (J₁' w₁).1 ∈ {x | (x, v) ∈ T} := by
        rw [← hv]
        exact m₁.1
      obtain ⟨y, hy⟩ := he'.2.ge hT
      have hy' : J₁' w₁ = (e' y, v) := Prod.ext hy.symm hv
      exact (hG.eq_iff _ _).2 ⟨y, h₁'.1.2.1 (hy'.trans (h₁'.2.2.2 y).symm),
        h₂'.1.2.1 (h.symm.trans (hy'.trans (h₂'.2.2.1 y).symm))⟩
    intro x x' h
    rcases hG.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
      rcases hG.exists_eq x' with ⟨w', rfl⟩ | ⟨w', rfl⟩
    · rw [hj₁, hj₁] at h
      rw [h₁'.1.2.1 h]
    · rw [hj₁, hj₂] at h
      exact hs _ _ h
    · rw [hj₁, hj₂] at h
      exact (hs _ _ h.symm).symm
    · rw [hj₂, hj₂] at h
      rw [h₂'.1.2.1 h]
  · have h1 : range J = range J₁' ∪ range J₂' := by
      rw [← image_univ, ← hG.range_union, image_union, ← range_comp, ← range_comp,
        show J ∘ j₁ = J₁' from funext hj₁, show J ∘ j₂ = J₂' from funext hj₂]
    rw [h1, h₁'.2.1, h₂'.2.1, ← inter_union_distrib_left]
    refine congrArg (T ∩ ·) (Set.ext fun y => ?_)
    exact iff_of_eq (congrArg (y.2 ∈ ·) (Icc_union_Icc_eq_Icc (by linarith) (by linarith)))
  · obtain ⟨δ, hδ, h⟩ := hG.exists_inCollar
    exact (congrArg J (h _ (hz.trans_lt hδ))).symm.trans ((hj₁ _).trans (h₁'.2.2.1 x))
  · obtain ⟨δ, hδ, h⟩ := hG.exists_outCollar
    exact (congrArg J (h _ (hz.trans_lt hδ))).symm.trans ((hj₂ _).trans (h₂'.2.2.2 y))

end HigherBord
