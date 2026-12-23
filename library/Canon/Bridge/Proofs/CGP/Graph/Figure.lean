/-
Two drawings with one figure in a manifold.
-/
import Canon.Bridge.Proofs.CGP.Graph.Carried
import Canon.Lemmas.RibbonGraph.PositiveDerivative

/-!
# Two drawings with one figure in a manifold

When two diagrams, moved into an oriented manifold by orientation preserving embeddings, have one
figure there, the transition map takes one diagram onto the other, with colours and directions of
the legs; the embedded graphs with colours read from the colourings are then carried by the
identity one onto the other.

## Main results

* `RibbonGraphB.Diagram.IsMoved.map_legs_eq`: the lists of legs agree.
* `RibbonGraphB.Diagram.exists_isMoved_of_image_eq`: the transition map.
* `RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq`: the embedded graphs agree.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

universe v u v' u'

noncomputable section

namespace RibbonGraphB.Diagram

open Canon (EmbeddedRibbonGraph TangleEnd)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {D' : Diagram A' B'} {D : Diagram A B}
  {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)}
  {e : Fin D'.graph.coupons ≃ Fin D.graph.coupons}

namespace IsMoved

variable (h : IsMoved D' D θ V e) (R' : D'.Realisation) (R : D.Realisation)
include h R' R

/-- **Legs in correspondence have the same direction at their coupons.** -/
theorem upward_eq {ℓ' : D'.graph.Leg} {ℓ : D.graph.Leg} (hc : ℓ.coupon = e ℓ'.coupon)
    (ht : ℓ.top = ℓ'.top) (hi : (ℓ.idx : ℕ) = ℓ'.idx)
    (hlen : (D.graph.legs ℓ.coupon ℓ.top).length = (D'.graph.legs ℓ'.coupon ℓ'.top).length)
    (hθ : D.plaque ℓ.coupon (D.legBase ℓ) = θ (D'.plaque ℓ'.coupon (D'.legBase ℓ'))) :
    D.graph.upward (D.graph.legEnd ℓ) (!ℓ.top) = D'.graph.upward (D'.graph.legEnd ℓ') !ℓ'.top := by
  have hIcc : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  obtain ⟨ρ, hρ, hbij, hK, -, hleg⟩ := h.exists_reparam R' R ℓ'.coupon
  obtain ⟨hfix, -⟩ := hleg ℓ' rfl
  have hport : portAt ℓ = portAt ℓ' := by
    unfold portAt
    rw [hi, hlen, ht]
  set q := portAt ℓ'
  have hq : q ∈ unitSquare := portAt_mem ℓ'
  set K' := fun q => D'.plaque ℓ'.coupon (shear (R'.g ℓ'.coupon) q)
  set K := fun q => D.plaque (e ℓ'.coupon) (shear (R.g (e ℓ'.coupon)) q)
  have hKs' : Differentiable ℝ K' := ((D'.plaque_contDiff _).comp
    (contDiff_shear (R'.isSquareShear.contDiff _))).differentiable (by simp)
  have hKs : Differentiable ℝ K := ((D.plaque_contDiff _).comp
    (contDiff_shear (R.isSquareShear.contDiff _))).differentiable (by simp)
  have hpt : K' q = D'.strand (D'.graph.legEnd ℓ').1 (level (D'.graph.legEnd ℓ').2) := by
    rw [D'.strand_legEnd]
    show D'.plaque _ (shear _ (portAt ℓ')) = _
    rw [R'.isSquareShear.shear_port]
  have hpV : K' q ∈ V := hpt ▸
    h.support_subset (D'.strand_mem_support_or _ (Or.inr (hIcc _)))
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  have hd : fderiv ℝ (θ ∘ K') q = fderiv ℝ (K ∘ ρ) q := by
    rw [← ((h.differentiableAt hpV).comp q (hKs' q)).fderivWithin hu,
      ← ((hKs _).comp q (hρ.differentiable (by simp) q)).fderivWithin hu]
    exact fderivWithin_congr (fun x hx => hK x hx) (hK _ hq)
  have hd' : fderiv ℝ θ (K' q) (fderiv ℝ K' q (0, 1)) =
      fderiv ℝ K q (fderiv ℝ ρ q (0, 1)) := by
    rw [fderiv_comp q (h.differentiableAt hpV) (hKs' q),
      fderiv_comp q (hKs _) (hρ.differentiable (by simp) q), hfix] at hd
    exact DFunLike.congr_fun hd _
  -- the derivative along the height does not run out of the square
  have hρy : 0 ≤ (fderiv ℝ ρ q (0, 1)).2 := by
    have hq2 : q.2 = level ℓ'.top := rfl
    have hl : HasDerivAt (fun u : ℝ => (ρ (q.1, u)).2) (fderiv ℝ ρ q (0, 1)).2 (level ℓ'.top) := by
      have hcurve : HasDerivAt (fun u : ℝ => (q.1, u)) ((0 : ℝ), (1 : ℝ)) (level ℓ'.top) :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have hg : HasFDerivAt ρ (fderiv ℝ ρ q) (q.1, level ℓ'.top) := by
        rw [← hq2]
        exact (hρ.differentiable (by simp) q).hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt (l := ρ) _ hg hcurve).snd
    have h0 : (ρ (q.1, level ℓ'.top)).2 = level ℓ'.top := by
      rw [← hq2, Prod.mk.eta, hfix]
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, (ρ (q.1, u)).2 ∈ Icc (0 : ℝ) 1 := fun u hu =>
      (hbij.mapsTo (show (q.1, u) ∈ unitSquare from ⟨hq.1, hu⟩)).2
    rw [hasDerivAt_iff_tendsto_slope] at hl
    cases ht' : ℓ'.top <;> rw [ht'] at hl h0
    · refine ge_of_tendsto (hl.mono_left (nhdsGT_le_nhdsNE _)) ?_
      filter_upwards [Ioo_mem_nhdsGT (show level false < 1 by simp [level])] with u hu
      rw [slope_def_field, h0]
      simp only [level, Bool.false_eq_true, if_false, sub_zero] at hu ⊢
      exact div_nonneg (hmem u ⟨hu.1.le, hu.2.le⟩).1 hu.1.le
    · refine ge_of_tendsto (hl.mono_left (nhdsLT_le_nhdsNE _)) ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < level true by simp [level])] with u hu
      rw [slope_def_field, h0]
      simp only [level, if_true] at hu ⊢
      exact div_nonneg_of_nonpos (by linarith [(hmem u ⟨hu.1.le, hu.2.le⟩).2]) (by linarith [hu.2])
  -- the velocities
  obtain ⟨b', hb', hv'⟩ := R'.isSquareShear.dirVel_leg ℓ'
  obtain ⟨b, hb, hv⟩ := R.isSquareShear.dirVel_leg ℓ
  have hs : D.strand (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) =
      θ (D'.strand (D'.graph.legEnd ℓ').1 (level (D'.graph.legEnd ℓ').2)) := by
    rw [D.strand_legEnd, hθ, D'.strand_legEnd]
  obtain ⟨-, a, ha, hva⟩ := h.det3_pushed_side R' (Or.inr (hIcc _)) (Or.inr (hIcc _)) hs
  have hρ2 : legSign D'.graph ℓ' * b' * (fderiv ℝ ρ q (0, 1)).2 =
      a * (legSign D.graph ℓ * b) := by
    rw [hv', ← hpt, map_smul, hd', hv, hc, hport, smul_smul] at hva
    change _ • fderiv ℝ K q _ = _ • fderiv ℝ K q _ at hva
    have hinj : Function.Injective (fderiv ℝ K q) := R.isSquareShear.plaque_immersion _ hq
    simpa [mul_assoc] using congrArg Prod.snd (hinj
      (((map_smul _ _ _).trans hva).trans (map_smul _ _ _).symm))
  have hsign : ∀ {Γ : RibbonGraphB} (l : Γ.Leg),
      legSign Γ l = outward (Γ.upward (Γ.legEnd l) !l.top) := fun _ => rfl
  rw [hsign, hsign] at hρ2
  have h1 := mul_pos ha hb
  have h2 := mul_nonneg hb'.le hρy
  revert hρ2
  cases D.graph.upward (D.graph.legEnd ℓ) (!ℓ.top) <;>
    cases D'.graph.upward (D'.graph.legEnd ℓ') (!ℓ'.top) <;> intro hρ2 <;>
    first
      | rfl
      | (simp only [outward, Bool.false_eq_true, if_false, if_true] at hρ2; exfalso; nlinarith)

/-- **The lists of legs agree, with colours and directions.** -/
theorem map_legs_eq {κ : Type u'} (col : Fin D.graph.ribbons → κ)
    (col' : Fin D'.graph.ribbons → κ)
    (hcol : ∀ r' s' r s, D'.IsParam r' s' → D.IsParam r s →
      D.strand r s = θ (D'.strand r' s') → col r = col' r')
    (c' : Fin D'.graph.coupons) (top : Bool) :
    ((D.graph.legs (e c') top).map fun b => (col b.1, D.graph.upward b !top)) =
      (D'.graph.legs c' top).map fun b => (col' b.1, D'.graph.upward b !top) := by
  have hIcc : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  have key : ∀ (i : Fin (D'.graph.legs c' top).length),
      ∃ hlen : (D.graph.legs (e c') top).length = (D'.graph.legs c' top).length,
        (col ((D.graph.legs (e c') top)[(i : ℕ)]'(hlen.symm ▸ i.2)).1,
          D.graph.upward ((D.graph.legs (e c') top)[(i : ℕ)]'(hlen.symm ▸ i.2)) !top) =
        (col' ((D'.graph.legs c' top)[(i : ℕ)]).1,
          D'.graph.upward ((D'.graph.legs c' top)[(i : ℕ)]) !top) := by
    intro i
    obtain ⟨⟨c, t, j⟩, hc, ht, hi, hlen, hθ⟩ := h.exists_leg ⟨c', top, i⟩
    simp only at hc ht hi hlen
    subst hc ht
    refine ⟨hlen, ?_⟩
    have hup := h.upward_eq R' R (ℓ := ⟨e c', t, j⟩) (ℓ' := ⟨c', t, i⟩) rfl rfl hi hlen hθ
    have hs := hcol (D'.graph.legEnd ⟨c', t, i⟩).1 (level (D'.graph.legEnd ⟨c', t, i⟩).2)
      (D.graph.legEnd ⟨e c', t, j⟩).1 (level (D.graph.legEnd ⟨e c', t, j⟩).2)
      (Or.inr (hIcc _)) (Or.inr (hIcc _)) (by rw [D.strand_legEnd, hθ, D'.strand_legEnd])
    simp only [legEnd, List.get_eq_getElem, hi] at hup hs
    exact Prod.ext hs hup
  have hlen : (D.graph.legs (e c') top).length = (D'.graph.legs c' top).length := by
    by_cases h0 : (D'.graph.legs c' top).length = 0
    · by_contra hne
      obtain ⟨σ, hσ, hb, -⟩ := h.coupon c'
      have hj : 0 < (D.graph.legs (e c') top).length := by omega
      obtain ⟨r', s', hs', hst⟩ := h.strand_surj (D.graph.legEnd ⟨e c', top, ⟨0, hj⟩⟩).1 _
        (hIcc (D.graph.legEnd ⟨e c', top, ⟨0, hj⟩⟩).2)
      rw [D.strand_legEnd] at hst
      set q := σ.symm (basePoint top (D.legX ⟨e c', top, ⟨0, hj⟩⟩))
      have hqK : θ (D'.plaque c' q) = D.plaque (e c') (D.legBase ⟨e c', top, ⟨0, hj⟩⟩) := by
        refine (hσ q).trans ?_
        rw [σ.apply_symm_apply]
        show D.plaque (e c') _ = _
        rw [basePoint_coe (Ioo_subset_Icc_self (D.legX_mem_Ioo _))]
        rfl
      have heq := h.injOn (h.support_subset (D'.strand_mem_support_or r' (Or.inr hs')))
        (h.plaque_mem c' q.2) (hst.trans hqK.symm)
      obtain ⟨ℓ', hℓ, -, -, hq'⟩ := D'.exists_leg_of_strand_eq_plaque hs' q.2 heq
      have htop : ℓ'.top = top := by
        have h2 : (q : ℝ × ℝ).2 = level top := by
          have hb' := hb q
          rw [σ.apply_symm_apply] at hb'
          cases top
          exacts [hb'.1.1 rfl, hb'.2.1 rfl]
        have h3 : (q : ℝ × ℝ).2 = level ℓ'.top := congrArg Prod.snd hq'
        exact level_inj (h3.symm.trans h2)
      subst hℓ htop
      exact absurd ℓ'.idx.2 (by omega)
    · obtain ⟨hlen, -⟩ := key ⟨0, Nat.pos_of_ne_zero h0⟩
      exact hlen
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  simp only [List.length_map] at h2
  simp only [List.getElem_map]
  exact (key ⟨i, h2⟩).2

end IsMoved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ψ ψ' : ℝ × ℝ × ℝ → M} {U U' : Set (ℝ × ℝ × ℝ)}

omit [IsManifold I ∞ M] [TopologicalSpace M] in
/-- Squares of one diagram whose images are one coupon are one square. -/
private theorem eq_of_isSameCoupon {D : Diagram A B} (hψ : InjOn ψ U) (hU : D.support ⊆ U)
    {c c₂ : Fin D.graph.coupons}
    (h : IsSameCoupon (ψ ∘ unitSquare.domRestrict (D.plaque c))
      (ψ ∘ unitSquare.domRestrict (D.plaque c₂))) : c₂ = c := by
  obtain ⟨ρ, hρ, -, -⟩ := h
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  have hm : ∀ c (q : unitSquare), D.plaque c q ∈ U := fun c q =>
    hU (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩))
  exact (D.plaque_injective c₂ c _ _ hq (ρ ⟨_, hq⟩).2
    (hψ (hm c₂ ⟨_, hq⟩) (hm c (ρ ⟨_, hq⟩)) (hρ ⟨_, hq⟩))).1

omit [IsManifold I ∞ M] in
/-- A point of a strand of one drawing with its vectors, in the other. -/
private theorem exists_strand_of_image_eq
    (hfig : Figure.image I ψ' D'.figure = Figure.image I ψ D.figure)
    (r' : Fin D'.graph.ribbons) {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ψ (D.strand r s) = ψ' (D'.strand r' s') ∧
      D.colouring.ribbon r = D'.colouring.ribbon r' ∧
      (∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand r s) (a • D.dirVel r s) : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (D'.strand r' s') (D'.dirVel r' s')) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand r s)
          (b • D.framing r s + c • D.dirVel r s) : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (D'.strand r' s') (D'.framing r' s') := by
  have hmem := mem_image_of_mem
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      (⟨ψ' z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : M, TangentSpace I x × TangentSpace I x × C))
    (show (D'.strand r' s', D'.dirVel r' s', D'.framing r' s', D'.colouring.ribbon r') ∈
      D'.figure.1 from ⟨r', s', hs', 1, one_pos, 1, one_pos, 0, by simp [dirVel]⟩)
  have heq : (Figure.image I ψ' D'.figure).1 = (Figure.image I ψ D.figure).1 :=
    congrArg Prod.fst hfig
  obtain ⟨z, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hz⟩ := heq.subset hmem
  obtain ⟨h1, h2, h3, h4⟩ : ψ (D.strand r s) = ψ' (D'.strand r' s') ∧ _ ∧ _ ∧ _ :=
    ⟨congrArg Sigma.fst hz, congrArg (fun w => (w.2.1 : E)) hz,
      congrArg (fun w => (w.2.2.1 : E)) hz, congrArg (fun w => w.2.2.2) hz⟩
  have ho : outward (D.graph.dir r) * outward (D.graph.dir r) = 1 := by
    cases D.graph.dir r <;> simp [outward]
  refine ⟨r, s, hs, h1, h4, ⟨a, ha, ?_⟩, b, hb, c * outward (D.graph.dir r), ?_⟩
  · rw [dirVel, smul_smul]
    exact h2
  · rw [dirVel, smul_smul, mul_assoc, ho, mul_one]
    exact h3

/-- **Two drawings with one figure differ by a map of space.** -/
theorem exists_isMoved_of_image_eq {o : Manifold.Orientation I M}
    (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U)
    (ho : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o ψ p)
    (hψ' : IsEmbeddingOn I ψ' U') (hU' : D'.support ⊆ U')
    (ho' : ∀ p ∈ U', (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o ψ' p) [BoundarylessManifold I M]
    (hfig : Figure.image I ψ' D'.figure = Figure.image I ψ D.figure) :
    ∃ (θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (V : Set (ℝ × ℝ × ℝ))
      (e : Fin D'.graph.coupons ≃ Fin D.graph.coupons),
      IsMoved D' D θ V e ∧ MapsTo θ V U ∧ EqOn (ψ ∘ θ) ψ' V ∧
      (∀ r' s' r s, D'.IsParam r' s' → D.IsParam r s → D.strand r s = θ (D'.strand r' s') →
        D.colouring.ribbon r = D'.colouring.ribbon r') ∧
      ∀ c, Arrow.mk (D.colouring.coupon (e c)) = Arrow.mk (D'.colouring.coupon c) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hbij : ∀ p ∈ U, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p) := fun p hp => by
    obtain ⟨L, hL, -⟩ := ho p hp
    exact (funext hL : ⇑L = _) ▸ L.bijective
  have hinv : ∀ p ∈ U, Filter.map ψ (𝓝 p) = 𝓝 (ψ p) ∧
      ContMDiffAt I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (invFunOn ψ U) (ψ p) := fun p hp =>
    Canon.map_nhds_and_contMDiffAt_invFunOn hψ.isOpen hψ.smooth hψ.injOn hp (hbij p hp)
  have hopen : IsOpen (ψ '' U) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    rw [← (hinv p hp).1]
    exact Filter.image_mem_map (hψ.isOpen.mem_nhds hp)
  set V := U' ∩ ψ' ⁻¹' (ψ '' U)
  set θ := invFunOn ψ U ∘ ψ'
  have hVo : IsOpen V := hψ'.smooth.continuousOn.isOpen_inter_preimage hψ'.isOpen hopen
  have hVU : MapsTo θ V U := fun p hp => invFunOn_mem hp.2
  have hcomm : EqOn (ψ ∘ θ) ψ' V := fun p hp => invFunOn_eq hp.2
  have hθeq : ∀ {p' q : ℝ × ℝ × ℝ}, q ∈ U → ψ q = ψ' p' → θ p' = q := fun {p' q} hq hpq => by
    show invFunOn ψ U (ψ' p') = q
    rw [← hpq, hψ.injOn.leftInvOn_invFunOn hq]
  have hθd : ∀ p ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ θ p := by
    rintro p ⟨hp, q, hq, hpq⟩
    have h2 := (hinv q hq).2
    rw [hpq] at h2
    exact h2.comp p (hψ'.smooth.contMDiffAt (hψ'.isOpen.mem_nhds hp))
  have hdiff : ∀ p ∈ V, DifferentiableAt ℝ θ p := fun p hp =>
    (contMDiffAt_iff_contDiffAt.1 (hθd p hp)).differentiableAt (by simp)
  have hmf : ∀ p ∈ V, ∀ {q}, θ p = q → ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' p v : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ q (fderiv ℝ θ p v) := fun p hp q hq v => by
    subst hq
    have hev : ψ' =ᶠ[𝓝 p] ψ ∘ θ :=
      Filter.eventuallyEq_of_mem (hVo.mem_nhds hp) fun x hx => (hcomm hx).symm
    rw [hev.mfderiv_eq]
    exact mfderiv_comp_apply_of_eq rfl
      ((hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds (hVU hp))).mdifferentiableAt (by simp))
      (hdiff p hp) v
  have hdet : ∀ p ∈ V, 0 < det3 (fderiv ℝ θ p (1, 0, 0)) (fderiv ℝ θ p (0, 1, 0))
      (fderiv ℝ θ p (0, 0, 1)) := by
    rintro p hp
    obtain ⟨hp', q, hq, hpq⟩ := hp
    have hid : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (invFunOn ψ U ∘ ψ) q :=
      (Manifold.Orientation.preservesAt_id _ q).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hψ.isOpen.mem_nhds hq) fun x hx =>
          (hψ.injOn.leftInvOn_invFunOn hx).symm)
    have hback := Manifold.Orientation.PreservesAt.of_comp_right (ho q hq) hid
      ((hinv q hq).2.mdifferentiableAt (by simp))
      ((hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds hq)).mdifferentiableAt (by simp))
    have hd2 := (hinv q hq).2
    rw [hpq] at hback hd2
    exact det3_fderiv_pos_of_preservesAt_space (hback.comp (ho' p hp')
      (hd2.mdifferentiableAt (by simp))
      ((hψ'.smooth.contMDiffAt (hψ'.isOpen.mem_nhds hp')).mdifferentiableAt (by simp)))
  -- coupons
  have hsq : ∀ (c' : Fin D'.graph.coupons), ∃ c : Fin D.graph.coupons,
      Arrow.mk (D'.colouring.coupon c') = Arrow.mk (D.colouring.coupon c) ∧
      IsSameCoupon (ψ ∘ unitSquare.domRestrict (D.plaque c))
        (ψ' ∘ unitSquare.domRestrict (D'.plaque c')) := fun c' => by
    have hmem : (ψ' ∘ unitSquare.domRestrict (D'.plaque c'),
        Arrow.mk (D'.colouring.coupon c')) ∈ (Figure.image I ψ' D'.figure).2 :=
      ⟨_, mem_range_self c', rfl, IsSameCoupon.refl _⟩
    rw [hfig] at hmem
    obtain ⟨_, ⟨c, rfl⟩, h1, h2⟩ := hmem
    exact ⟨c, h1, h2⟩
  have hsq' : ∀ (c : Fin D.graph.coupons), ∃ c' : Fin D'.graph.coupons,
      IsSameCoupon (ψ' ∘ unitSquare.domRestrict (D'.plaque c'))
        (ψ ∘ unitSquare.domRestrict (D.plaque c)) := fun c => by
    have hmem : (ψ ∘ unitSquare.domRestrict (D.plaque c),
        Arrow.mk (D.colouring.coupon c)) ∈ (Figure.image I ψ D.figure).2 :=
      ⟨_, mem_range_self c, rfl, IsSameCoupon.refl _⟩
    rw [← hfig] at hmem
    obtain ⟨_, ⟨c', rfl⟩, -, h2⟩ := hmem
    exact ⟨c', h2⟩
  choose f harr hf using hsq
  have hfbij : Bijective f := ⟨fun c₁ c₂ h => by
    refine (eq_of_isSameCoupon hψ'.injOn hU' ((h ▸ hf c₁).symm.trans (hf c₂))).symm,
    fun c => by
      obtain ⟨c', hc'⟩ := hsq' c
      exact ⟨c', eq_of_isSameCoupon hψ.injOn hU ((hc'.symm.trans (hf c').symm))⟩⟩
  -- strands
  have hstr : ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, D'.strand r' s' ∈ V ∧
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = θ (D'.strand r' s') ∧
        D.colouring.ribbon r = D'.colouring.ribbon r' ∧
        (∃ a > (0 : ℝ), fderiv ℝ θ (D'.strand r' s') (D'.dirVel r' s') = a • D.dirVel r s) ∧
        ∃ b > (0 : ℝ), ∃ c : ℝ, fderiv ℝ θ (D'.strand r' s') (D'.framing r' s') =
          b • D.framing r s + c • D.dirVel r s := by
    intro r' s' hs'
    obtain ⟨r, s, hs, h1, h2, ⟨a, ha, h3⟩, b, hb, c, h4⟩ := exists_strand_of_image_eq hfig r' hs'
    have hp : D.strand r s ∈ U := hU (D.strand_mem_support_or r (Or.inr hs))
    have hV : D'.strand r' s' ∈ V :=
      ⟨hU' (D'.strand_mem_support_or r' (Or.inr hs')), _, hp, h1⟩
    have hθ := hθeq hp h1
    refine ⟨hV, r, s, hs, hθ.symm, h2, ⟨a, ha, ?_⟩, b, hb, c, ?_⟩
    · exact hψ.immersed _ hp (h3.trans (hmf _ hV hθ _)).symm
    · exact hψ.immersed _ hp (h4.trans (hmf _ hV hθ _)).symm
  have hplq : ∀ c', ∀ q ∈ unitSquare, D'.plaque c' q ∈ V := fun c' q hq => by
    obtain ⟨ρ, hρ, -, -⟩ := hf c'
    exact ⟨hU' (Or.inr (mem_iUnion.2 ⟨c', mem_image_of_mem _ hq⟩)), _,
      hU (Or.inr (mem_iUnion.2 ⟨f c', mem_image_of_mem _ (ρ ⟨q, hq⟩).2⟩)), (hρ ⟨q, hq⟩).symm⟩
  have hsupp : D'.support ⊆ V := by
    rintro p (hp | hp)
    · obtain ⟨r', s', hs', rfl⟩ := mem_iUnion.1 hp
      exact (hstr r' s' hs').1
    · obtain ⟨c', q, hq, rfl⟩ := mem_iUnion.1 hp
      exact hplq c' q hq
  have hmoved : IsMoved D' D θ V (Equiv.ofBijective f hfbij) := by
    refine ⟨hVo, hsupp, fun p hp => (contMDiffAt_iff_contDiffAt.1 (hθd p hp)).contDiffWithinAt,
      fun p hp p' hp' h => hψ'.injOn hp.1 hp'.1 ?_, hdet, fun r' s' hs' => ?_,
      fun r s hs => ?_, fun c' => ?_⟩
    · rw [← hcomm hp, ← hcomm hp']
      exact congrArg ψ h
    · obtain ⟨r, s, hs, h1, -, h3, h4⟩ := (hstr r' s' hs').2
      exact ⟨r, s, hs, h1, h3, h4⟩
    · obtain ⟨r', s', hs', h1, -⟩ := exists_strand_of_image_eq hfig.symm r hs
      exact ⟨r', s', hs', hθeq (hU (D.strand_mem_support_or r (Or.inr hs))) h1.symm⟩
    · obtain ⟨ρ, hρ, hb, hm⟩ := hf c'
      refine ⟨ρ, fun q => ?_, hb, hm⟩
      exact hθeq (hU (Or.inr (mem_iUnion.2 ⟨f c', mem_image_of_mem _ (ρ q).2⟩))) (hρ q).symm
  refine ⟨θ, V, _, hmoved, hVU, hcomm, fun r' s' r s hs' hs he => ?_, fun c => (harr c).symm⟩
  obtain ⟨s₀, hs₀, hf₀⟩ := D'.exists_param hs'
  obtain ⟨r₁, s₁, hs₁, h1, h2, -⟩ := (hstr r' s₀ hs₀).2
  rw [hf₀ _ fun hr => (D'.annular_periodic r' hr).1, ← he] at h1
  rw [← (D.eq_apply_of_strand_eq (Or.inr hs₁) hs h1).1, h2]

/-- **Drawings with one figure have embedded graphs that the identity carries one onto the
other**, when colours and labels are read from the colourings. -/
theorem Realisation.isCarriedBy_of_image_eq
    [T2Space M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}
    {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}
    {Λ' : D'.graph.Labelling κ Coupon} {Λ : D.graph.Labelling κ Coupon} (F : C → κ)
    (hΛ : ∀ r, Λ.col r = F (D.colouring.ribbon r))
    (hΛ' : ∀ r, Λ'.col r = F (D'.colouring.ribbon r))
    (hlab : ∀ c c', (∀ top, (D.graph.legs c top).map
          (fun b => (D.colouring.ribbon b.1, D.graph.upward b !top)) =
        (D'.graph.legs c' top).map fun b => (D'.colouring.ribbon b.1, D'.graph.upward b !top)) →
      Arrow.mk (D.colouring.coupon c) = Arrow.mk (D'.colouring.coupon c') → Λ.lab c = Λ'.lab c')
    (R' : D'.Realisation) (R : D.Realisation)
    (hψ' : IsEmbeddingOn I ψ' U') (hU' : D'.support ⊆ U') (hfree' : ∀ b, ¬ D'.graph.IsFree b)
    (ho' : ∀ p ∈ U', (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o ψ' p)
    (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U) (hfree : ∀ b, ¬ D.graph.IsFree b)
    (ho : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o ψ p)
    (hfig : Figure.image I ψ' D'.figure = Figure.image I ψ D.figure) :
    EmbeddedRibbonGraph.IsCarriedBy id (R'.embedded Λ' hψ' hU' hfree').1
      (R.embedded Λ hψ hU hfree).1 := by
  obtain ⟨θ, V, e, h, hVU, hcomm, hcol, harr⟩ :=
    exists_isMoved_of_image_eq hψ hU ho hψ' hU' ho' hfig
  have hcol' : ∀ r' s' r s, D'.IsParam r' s' → D.IsParam r s →
      D.strand r s = θ (D'.strand r' s') → Λ.col r = Λ'.col r' := fun r' s' r s h1 h2 h3 => by
    rw [hΛ, hΛ', hcol r' s' r s h1 h2 h3]
  exact h.isCarriedBy R' R hψ' hU' hfree' hψ hU hfree hVU hcomm hcol' fun c =>
    hlab _ _ (h.map_legs_eq R' R _ _ hcol c) (harr c)

end RibbonGraphB.Diagram

end
