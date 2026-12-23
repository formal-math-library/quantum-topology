/-
Framed curves of space straightened near the points where they cross a height.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.PlaneMoves
import Canon.Lemmas.Analysis.DefiningQuotient

/-!
# Straightened crossings of a height

Finitely many framed curves of space that cross a height transversally in distinct points over the
open square are made, by a diffeomorphism supported in a thin slab that keeps the heights,
vertical lines over prescribed points with the framing of the first coordinate near the crossings.

## Main results

* `SkeinStructure.GraphBasis.exists_straightened_germs`.
-/

open RibbonGraphB Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.GraphBasis

/-- The derivative of a map of space at a horizontal vector, from its values on a plane. -/
theorem fderiv_horizontal {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    {F' : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (hF : HasFDerivAt F F' (p.1, p.2.1))
    (heq : ∀ᶠ x in 𝓝 (p.1, p.2.1), f (x.1, x.2, p.2.2) = ((F x).1, (F x).2, p.2.2))
    (v : ℝ × ℝ) : fderiv ℝ f p (v.1, v.2, 0) = ((F' v).1, (F' v).2, 0) := by
  have hline : HasFDerivAt (fun x : ℝ × ℝ => ((x.1, x.2, p.2.2) : ℝ × ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))
      (p.1, p.2.1) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have h1 := hf.hasFDerivAt.comp (p.1, p.2.1) hline
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => ((F x).1, (F x).2, p.2.2))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp F').prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp F').prod 0)) (p.1, p.2.1) :=
    hF.fst.prodMk (hF.snd.prodMk (hasFDerivAt_const _ _))
  have e := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => M v)
    (h1.unique (h2.congr_of_eventuallyEq heq))
  simpa using e

/-- **Curves straightened at a height.** -/
theorem exists_straightened_germs {ι : Type*} [Finite ι] {a η : ℝ} (hη : 0 < η) {I : ι → Set ℝ}
    (hI : ∀ i, IsOpen (I i)) {s : ι → ℝ} (hs : ∀ i, s i ∈ I i) {γ N : ι → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (I i)) (hN : ∀ i, ContDiffOn ℝ ∞ (N i) (I i))
    (ha : ∀ i, (γ i (s i)).2.2 = a) (hd : ∀ i, (deriv (γ i) (s i)).2.2 ≠ 0)
    (hind : ∀ i, LinearIndependent ℝ ![deriv (γ i) (s i), N i (s i)])
    (hc : Injective fun i => ((γ i (s i)).1, (γ i (s i)).2.1))
    (hsq : ∀ i, ((γ i (s i)).1, (γ i (s i)).2.1) ∈ openSquare)
    {q : ι → ℝ × ℝ} (hq : ∀ i, q i ∈ openSquare) (hqi : Injective q) :
    ∃ g : SpaceDiffeo, IsSupportedIn g (squareSlab a η) ∧ (∀ x, (g x).2.2 = x.2.2) ∧
      ∀ i, ∀ᶠ u in 𝓝 (s i), g (γ i u) = ((q i).1, (q i).2, (γ i u).2.2) ∧
        fderiv ℝ g (γ i u) (deriv (γ i) u) = (0, 0, (deriv (γ i) u).2.2) ∧
        fderiv ℝ g (γ i u) (N i u) = (1, 0, (N i u).2.2) := by
  set h : ι → ℝ → ℝ := fun i u => (γ i u).2.2 with hh
  set x : ι → ℝ → ℝ × ℝ := fun i u => ((γ i u).1, (γ i u).2.1) with hx
  have hγd : ∀ i, ∀ u ∈ I i, HasDerivAt (γ i) (deriv (γ i) u) u := fun i u hu =>
    (((hγ i).contDiffAt ((hI i).mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have hhd : ∀ i, ∀ u ∈ I i, HasDerivAt (h i) (deriv (γ i) u).2.2 u := fun i u hu =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u (hγd i u hu)
  set I' : ι → Set ℝ := fun i => I i ∩ (fun u => (deriv (γ i) u).2.2) ⁻¹' {0}ᶜ with hI'
  have hγ' : ∀ i, ContDiffOn ℝ ∞ (deriv (γ i)) (I i) := fun i =>
    (hγ i).deriv_of_isOpen (hI i) (by simp)
  have hI'o : ∀ i, IsOpen (I' i) := fun i =>
    (hγ' i).snd.snd.continuousOn.isOpen_inter_preimage (hI i) isOpen_compl_singleton
  -- the horizontal part of the framing
  set n : ι → ℝ → ℝ × ℝ := fun i u =>
    ((N i u).1 - (N i u).2.2 / (deriv (γ i) u).2.2 * (deriv (γ i) u).1,
      (N i u).2.1 - (N i u).2.2 / (deriv (γ i) u).2.2 * (deriv (γ i) u).2.1) with hn
  have hns : ∀ i, ContDiffOn ℝ ∞ (n i) (I' i) := fun i => by
    have h1 := (hγ' i).mono (inter_subset_left : I' i ⊆ I i)
    have h2 := (hN i).mono (inter_subset_left : I' i ⊆ I i)
    exact (h2.fst.sub ((h2.snd.snd.div h1.snd.snd fun u hu => hu.2).mul h1.fst)).prodMk
      (h2.snd.fst.sub ((h2.snd.snd.div h1.snd.snd fun u hu => hu.2).mul h1.snd.fst))
  have hn0 : ∀ i, n i (s i) ≠ 0 := fun i h0 => by
    have h2 := (LinearIndependent.pair_iff.1 (hind i))
      (-((N i (s i)).2.2 / (deriv (γ i) (s i)).2.2)) 1
    simp only [hn, Prod.mk_eq_zero] at h0
    refine one_ne_zero (h2 ?_).2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      linarith [h0.1]
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        Prod.snd_zero, Prod.fst_zero]
      linarith [h0.2]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
      field_simp [hd i]
      ring
  -- the straightening
  choose φ hφ hφe using fun i => DefiningQuotient.exists_contDiff_eventuallyEq (hI i) (hs i)
    ((hγ i).snd.snd)
  have hφd : ∀ i, deriv (φ i) (s i) ≠ 0 := fun i => by
    rw [(hφe i).deriv_eq, (hhd i _ (hs i)).deriv]
    exact hd i
  choose J A B hJ hlJ hA hB hA0 hB0 hAB using fun i =>
    exists_affine_straightening (γ := x i) (hI'o i) ⟨hs i, hd i⟩ (hφ i) (hφd i)
      ((((hγ i).fst.prodMk (hγ i).snd.fst)).mono inter_subset_left) (hns i) (hn0 i)
  have hφa : ∀ i, φ i (s i) = a := fun i => (hφe i).self_of_nhds.trans (ha i)
  obtain ⟨K, D, hK, hKS, hD, hD0, hDl, hDe⟩ := exists_motions (c := fun i => x i (s i)) hc
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare) hsq (J := ⋂ i, J i)
    (isOpen_iInter_of_finite hJ) (l := a) (mem_iInter.2 fun i => hφa i ▸ hlJ i) (a := A) (B := B)
    (fun i => (hA i).mono (iInter_subset _ i)) (fun i => (hB i).mono (iInter_subset _ i))
    (fun i => hφa i ▸ hA0 i) (fun i => hφa i ▸ hB0 i) (half_pos hη)
  obtain ⟨g₁, hg₁, hg₁e⟩ := exists_shear hD hDl (O := squareSlab a η)
    (K := (fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.1.2, z.2)) '' (K ×ˢ Icc (a - η / 2) (a + η / 2)))
    ((hK.prod isCompact_Icc).image (by fun_prop))
    (by
      rintro _ ⟨z, ⟨hz, h1, h2⟩, rfl⟩
      exact ⟨hKS hz, by linarith, by linarith⟩)
    (fun p hp => hD0 (p.2.2, p.1, p.2.1) (by
      by_contra h'
      push Not at h'
      obtain ⟨h1, h2⟩ := h'
      obtain ⟨h3, h4⟩ := abs_le.1 h2
      exact hp ⟨((p.1, p.2.1), p.2.2), ⟨h1, by linarith, by linarith⟩, rfl⟩))
  have hg₁z : ∀ p, (g₁ p).2.2 = p.2.2 := fun p => by rw [hg₁e]
  obtain ⟨g₂, ρ, hg₂, hρ⟩ := exists_framed_move hsq hq hc hqi hn0 (w := fun _ => (1, 0))
    (fun _ => by simp) (a := a) hη
  obtain ⟨hg₂s, hg₂z, hρs, η', hη', hg₂e⟩ := hg₂
  refine ⟨g₁.trans g₂, hg₁.trans hg₂s, fun p => (hg₂z _).trans (hg₁z p), fun i => ?_⟩
  have hxc : ContinuousAt (fun u => (h i u, x i u)) (s i) := by
    have := ((hγ i).continuousOn.continuousAt ((hI i).mem_nhds (hs i)))
    exact this.snd.snd.prodMk (this.fst.prodMk this.snd.fst)
  have hDi : ∀ᶠ u in 𝓝 (s i), ∀ᶠ y in 𝓝 (x i u),
      D (h i u, y) = A i (h i u) + B i (h i u) (y - x i (s i)) := by
    have h1 := (hDe i).eventually_nhds
    have h2 := hxc.tendsto.eventually (show ∀ᶠ z in 𝓝 (h i (s i), x i (s i)), _ from
      (show (a, x i (s i)) = (h i (s i), x i (s i)) by rw [hh]; simp [ha i]) ▸ h1)
    filter_upwards [h2] with u hu
    exact (Continuous.prodMk_right (h i u)).continuousAt.tendsto.eventually hu
  have hnear : ∀ᶠ u in 𝓝 (s i), |h i u - a| < η' := by
    have h1 : ContinuousAt (fun u => |h i u - a|) (s i) := by
      have := (hhd i _ (hs i)).continuousAt
      fun_prop
    refine h1.eventually_lt_const ?_
    simpa [hh, ha i] using hη'
  have hgd : ∀ f : SpaceDiffeo, Differentiable ℝ f := fun f =>
    f.contMDiff.contDiff.differentiable (by simp)
  have hpos : ∀ᶠ u in 𝓝 (s i), g₁.trans g₂ (γ i u) = ((q i).1, (q i).2, h i u) ∧
      (g₁ (γ i u)) = ((x i (s i)).1, (x i (s i)).2, h i u) := by
    filter_upwards [hDi, hAB i, hφe i, hnear] with u hu hu' hφu hu''
    have e1 : g₁ (γ i u) = ((x i (s i)).1, (x i (s i)).2, h i u) := by
      have e := hu'.1
      rw [hφu, ← hu.self_of_nhds] at e
      rw [hg₁e, ← e]
      rfl
    refine ⟨?_, e1⟩
    show g₂ (g₁ (γ i u)) = _
    rw [e1, hg₂e ((x i (s i)).1, (x i (s i)).2, h i u) hu'']
    show ((ρ (x i (s i))).1, (ρ (x i (s i))).2, h i u) = _
    rw [(hρ i).1]
  filter_upwards [hpos.eventually_nhds, hDi, hAB i, hφe i, hnear, (hI'o i).mem_nhds ⟨hs i, hd i⟩]
    with u hp hu hu' hφu hu'' huI
  have hgg := (hgd (g₁.trans g₂) (γ i u)).hasFDerivAt
  have htan : fderiv ℝ (g₁.trans g₂) (γ i u) (deriv (γ i) u) =
      (0, 0, (deriv (γ i) u).2.2) := by
    have h1 := hgg.comp_hasDerivAt u (hγd i u huI.1)
    have h2 : HasDerivAt (fun u => (((q i).1, (q i).2, h i u) : ℝ × ℝ × ℝ))
        (0, 0, (deriv (γ i) u).2.2) u :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hhd i u huI.1))
    exact h1.unique (h2.congr_of_eventuallyEq (hp.mono fun _ hv => hv.1))
  refine ⟨hp.self_of_nhds.1, htan, ?_⟩
  have hd₁ : fderiv ℝ g₁ (γ i u) ((n i u).1, (n i u).2, 0) =
      ((n i (s i)).1, (n i (s i)).2, 0) := by
    rw [fderiv_horizontal (hgd g₁ _)
      ((hasFDerivAt_id (x i u)).add
        (((B i (h i u)).hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const (x i (s i)))).const_add
          (A i (h i u))))
      (hu.mono fun y hy => by
        simp only [hh] at hy
        rw [hg₁e]
        simp only [Prod.mk.eta, hy, id_eq, Function.comp_apply, Pi.add_apply, Prod.fst_add,
          Prod.snd_add, hh])
      (n i u)]
    have e := hu'.2
    rw [hφu] at e
    simp only [hh] at e ⊢
    rw [← e]
    rfl
  have hd₂ : fderiv ℝ g₂ ((x i (s i)).1, (x i (s i)).2, h i u)
      ((n i (s i)).1, (n i (s i)).2, 0) = (1, 0, 0) := by
    rw [fderiv_horizontal (p := ((x i (s i)).1, (x i (s i)).2, h i u)) (hgd g₂ _)
      (hρs.differentiable (by simp) _).hasFDerivAt
      (Eventually.of_forall fun y => hg₂e (y.1, y.2, h i u) hu'') (n i (s i)), (hρ i).2]
  set r := (N i u).2.2 / (deriv (γ i) u).2.2 with hr
  have hdec : N i u = ((n i u).1, (n i u).2, 0) + r • deriv (γ i) u := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hn, hr]
    rw [div_mul_cancel₀ _ huI.2]
  rw [hdec, map_add, map_smul, htan, Diffeomorph.coe_trans,
    fderiv_comp _ (hgd g₂ _) (hgd g₁ _)]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [hd₁, hp.self_of_nhds.2, hd₂]
  simp

end SkeinStructure.GraphBasis

end
