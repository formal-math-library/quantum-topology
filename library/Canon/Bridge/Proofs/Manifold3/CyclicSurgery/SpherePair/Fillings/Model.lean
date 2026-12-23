import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Fillings.CoreTube
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Setting
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists

/-!
# Smooth models of two fillings

A filling has a closed oriented smooth model in which the tube about the core is smooth.  Gluing
the tube back by a twist gives a model of the filling along another curve with the same dual
curve, with complements of the cores identified.

## Main results

* `Canon.SpherePair.exists_isCoreTube`
* `Canon.SpherePair.exists_gluing`, `Canon.SpherePair.IsCoreTube.exists_gluing`
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace Manifold3
open scoped Manifold ContDiff

namespace Canon.SpherePair

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : BoundaryTori M 1} {p q k₁ k₂ : ℤ}

/-- The interior of an oriented manifold has an orientation in local homology. -/
theorem nonempty_rOrientation_compl_range [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (T : BoundaryTori M 1) :
    Nonempty (TopManifold.ROrientation ℤ 3 ↥(range (T.torus 0))ᶜ) := by
  let U : Opens M := ⟨(range (T.torus 0))ᶜ,
    (isCompact_range (T.isEmbedding 0).continuous).isClosed.isOpen_compl⟩
  have : IsManifold (𝓡∂ 3) 1 U := IsManifold.of_le (n := ∞) (by simp)
  have : BoundarylessManifold (𝓡∂ 3) U := ⟨fun z =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => z.2 (by
        rw [← T.boundary_eq_range, TopManifold.boundary_eq_modelBoundary]
        exact h))⟩
  have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡∂ 3) (M := U)).1
    ⟨o.restrictOpens U⟩
  rwa [finrank_euclideanSpace_fin] at h

/-- The squeeze fixes the unit circle. -/
theorem shrinkPlane_circle (u : Circle) : shrinkPlane (u : ℂ) = u := by
  rw [shrinkPlane, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, Circle.norm_coe,
    smul_smul, smul_smul, Real.norm_of_nonneg (by positivity), mul_one]
  have h : (2 : ℝ) * (√(1 + (√3)⁻¹ ^ 2))⁻¹ * (√3)⁻¹ = 1 := by
    rw [mul_assoc, ← mul_inv, ← Real.sqrt_mul (by positivity)]
    have : √((1 + (√3)⁻¹ ^ 2) * 3) = 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [this]
    norm_num
  rw [h, one_smul]

variable [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **A filling has a smooth model** with a smooth tube about the core. -/
theorem exists_isCoreTube (o : Manifold.Orientation (𝓡∂ 3) M) (hk : k₁ * p + k₂ * q = 1)
    {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 p q) W) :
    ∃ (N : ClosedOrientedManifold 3) (incl : M → N.carrier) (tube : Circle × ℂ → N.carrier),
      IsCoreTube T p q k₁ k₂ incl tube ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube := by
  have hM := hW.isTopologicalManifold
  have hTb := hW.subset_boundary
  have := hW.isTopologicalManifold_filling.t2Space
  have := hW.compactSpace_filling
  obtain ⟨j, g, hg⟩ := hW.exists_gluing
  have hqp : IsCoprime q p := ⟨k₂, k₁, by linear_combination hk⟩
  have hf := hg.isDehnFillingBy (fun _ => T.isEmbedding 0) (fun _ => rfl)
    (k := fun _ => torusCurve q p) (fun _ _ => rfl) (s := fun _ => Slope.ofCoprime q p hqp)
    fun _ => ⟨isNontrivialSimpleClosedCurve_range_torusCurve hqp, rfl⟩
  obtain ⟨g', hf', hglue⟩ := hf.exists_gluing
    (fun _ => linearGluing q p k₂ k₁ (by linear_combination hk))
    fun _ => isRepresentedBy_linearGluing _ hqp
  let G : Unit → closedBall (0 : ℂ) 1 × Circle → W := fun _ x => g' () (x.2, x.1)
  have hGr : ∀ i, range (G i) = range (g' i) := fun i =>
    (Homeomorph.prodComm (closedBall (0 : ℂ) 1) Circle).surjective.range_comp (g' i)
  have hGb : ∀ i, G i '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' range (T.torus 0) := fun i => by
    rw [hf'.image_torus i, ← prodComm_image_boundary, ← image_comp]
    rfl
  have hG : IsDehnFillingGluing j G (fun _ => range (T.torus 0)) fun _ => T.curve 0 p q :=
    ⟨hf'.isClosedEmbedding,
      fun i => (hf'.isClosedEmbedding_solidTorus i).comp
        (Homeomorph.prodComm _ _).isClosedEmbedding,
      fun i l hil => absurd (Subsingleton.elim i l) hil,
      by simpa only [hGr] using hf'.union_eq_univ,
      fun i => by rw [hGr, hf'.inter_eq i, hf'.image_torus i], hGb, fun i u => by
        refine (hglue i (1, u)).symm.trans (congrArg j ?_)
        simp [linearGluing, BoundaryTori.curve]⟩
  obtain ⟨col, hcol, hcol0, hcolb⟩ := hM.toOther.exists_boundaryCollar
  obtain ⟨σ, hσ, -, -, hin, -⟩ := hG.exists_openTubes_collar hM hTb hcol hcol0 hcolb
  have hσr : range j = (σ () '' {x | ‖x.2‖ < 1})ᶜ := by
    rw [hG.range_eq_compl_open hin]
    exact congrArg compl (ciSup_unique (s := fun i => σ i '' {x : Circle × ℂ | ‖x.2‖ < 1}))
  have hσT : ∀ z u : Circle,
      σ () (z, (u : ℂ)) = j (T.torus 0 (z ^ k₂ * u ^ p, z ^ (-k₁) * u ^ q)) := fun z u => by
    rw [hin () _ (Circle.norm_coe u).le]
    exact (hglue () (z, u)).symm
  have hYb : TopManifold.boundary 3 W = ∅ :=
    hG.boundary_eq_empty hM (by rw [T.boundary_eq_range, iUnion_const])
  obtain ⟨eM⟩ := IsCoreTube.nonempty_homeomorph_compl_core
    (⟨hG.1, hσ (), hσr, hσT⟩ : IsCoreTube T p q k₁ k₂ j (σ ())) hk
  have hc : coreCircle (σ ()) = ⋃ i : Fin 1, (fun _ : Fin 1 => σ ()) i '' {x | x.2 = 0} := by
    rw [iUnion_const]
    exact Subset.antisymm (range_subset_iff.2 fun z => ⟨(z, 0), rfl, rfl⟩)
      (by rintro _ ⟨⟨z, w⟩, rfl, rfl⟩; exact ⟨z, rfl⟩)
  obtain ⟨μ⟩ := nonempty_rOrientation_compl_range o T
  obtain ⟨X, h, τ, hτe, hτl, -, hτY⟩ := exists_smoothTubes
    (fun y => (hW.isTopologicalManifold_filling.2.2 y).resolve_right fun ⟨_, Φ, hΦ, h0⟩ =>
      eq_empty_iff_forall_notMem.1 hYb y ⟨Φ, hΦ, h0⟩)
    (σ := fun _ : Fin 1 => σ ()) (fun _ => hσ ())
    (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (InstantonFloer.nonempty_rOrientation_of_homeomorph
      ((Homeomorph.setCongr (congrArg compl hc.symm)).trans eM.symm) ⟨μ⟩)
  refine ⟨X, h.symm ∘ j, τ 0, ⟨h.symm.isClosedEmbedding.comp hG.1, hτe 0, ?_, fun z u => ?_⟩,
    hτl 0⟩
  · rw [range_comp, hσr, image_compl_eq h.symm.bijective]
    conv_lhs => rw [← image_shrinkTorus]
    simp only [image_image]
    refine congrArg compl (image_congr fun x _ => ?_)
    rw [← hτY, h.symm_apply_apply]
  · refine h.injective ?_
    rw [hτY, comp_apply, h.apply_symm_apply, ← hσT, shrinkTorus, shrinkPlane_circle]

/-- **Gluing a tube back by a twist.** Every tube about a knot in a closed oriented manifold is the
first tube of a pair with a given winding number other than zero. -/
theorem exists_gluing {N : ClosedOrientedManifold 3} {tube : Circle × ℂ → N.carrier}
    (he : IsOpenEmbedding tube)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube) {n : ℤ} (hn : n ≠ 0) :
    ∃ S : Gluing, S.framing = n ∧
      (⟨S.source, S.tube⟩ : Σ N : ClosedOrientedManifold 3, Circle × ℂ → N.carrier) =
        ⟨N, tube⟩ := by
  -- a conjugation makes the tube oriented
  obtain ⟨c, s, hcl, hcc, hcn, hc0, hcg, hτ⟩ : ∃ (c : (Circle × ℂ) ≃ₜ (Circle × ℂ)) (s : ℤ),
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ c ∧
      (∀ x, c (c x) = x) ∧ (∀ x, ‖(c x).2‖ = ‖x.2‖) ∧ (∀ z, c (z, 0) = (z, 0)) ∧
      (∀ x, x.2 ≠ 0 → c (reciprocalTwist s (c x)) = reciprocalTwist (-n) x) ∧
      IsOrientedTube N.orientation (coreCircle tube) (tube ∘ c) := by
    rcases isOrientedTube_or_discConj (o := N.orientation) (K := coreCircle tube) he hl rfl
      with hτ | hτ
    · exact ⟨Homeomorph.refl _, -n, (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ _ => rfl, hτ⟩
    · refine ⟨discConj.toHomeomorph, n, discConj.isLocalDiffeomorph,
        fun x => Prod.ext rfl (Complex.conj_conj _), fun x => Complex.norm_conj _,
        fun z => Prod.ext rfl (map_zero _), fun x hx => ?_, hτ⟩
      refine Prod.ext ?_ (Complex.conj_conj _)
      show x.1 * Circle.exp (Complex.arg (starRingEnd ℂ x.2)) ^ (-n) =
        x.1 * Circle.exp x.2.arg ^ (- -n)
      rw [Complex.arg_conj]
      split_ifs with harg
      · rw [harg, neg_neg, zpow_neg, ← inv_zpow, ← Circle.exp_neg,
          show Circle.exp (-Real.pi) = Circle.exp Real.pi from
            Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩]
      · rw [Circle.exp_neg, inv_zpow', neg_neg]
  have : Nonempty N.carrier := ⟨tube (1, 0)⟩
  obtain ⟨Y, _, _, _, o', σ', ψ, _, _, hσe, hσl, hψ, hinj, himg, hψo, hglue⟩ :=
    hτ.exists_gluing (g := reciprocalTwist s) (g' := reciprocalTwist (-s))
      (fun x hx => contMDiffAt_reciprocalTwist s hx)
      (fun x hx => contMDiffAt_reciprocalTwist (-s) hx) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun x _ => by rw [reciprocalTwist_reciprocalTwist, add_neg_cancel, reciprocalTwist_zero])
      (fun x _ => by rw [reciprocalTwist_reciprocalTwist, neg_add_cancel, reciprocalTwist_zero])
  have hdual : ∀ x, x.2 ≠ 0 → σ' (c x) = ψ (tube (reciprocalTwist (-n) x)) := fun x hx => by
    rw [hglue (c x) (by rwa [← norm_ne_zero_iff, hcn, norm_ne_zero_iff]), comp_apply, hcg x hx]
  have hKo : IsOpen (coreCircle tube)ᶜ := (isCompact_range
    (he.continuous.comp (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  exact ⟨{
    source := N
    target := { carrier := Y, orientation := o' }
    framing := n
    framing_ne_zero := hn
    tube := tube
    dualTube := σ' ∘ c
    tube_isOpenEmbedding := he
    tube_isLocalDiffeomorph := hl
    dualTube_isOpenEmbedding := hσe.comp c.isOpenEmbedding
    dualTube_isLocalDiffeomorph := fun x => (hcl x).comp _ _ (hσl _)
    map := ψ
    isLocalDiffeomorphAt_map := fun x hx =>
      isLocalDiffeomorphAt_of_injOn hKo hψ hinj (fun y hy => (hψo y hy).bijective) hx
    injOn_map := hinj
    image_map := himg.trans
      (congrArg compl (congrArg range (funext fun z => (congrArg σ' (hc0 z)).symm)))
    map_tube := fun z w hw => by
      have e := hdual (reciprocalTwist n (z, w)) hw
      rw [reciprocalTwist_reciprocalTwist, neg_add_cancel, reciprocalTwist_zero] at e
      exact e.symm }, rfl, rfl⟩

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- **Models along two curves.** The model of a filling goes over into one along the curve moved by
`n` times the dual curve, the complements of the cores identified. -/
theorem IsCoreTube.exists_gluing {N : ClosedOrientedManifold 3} {incl : M → N.carrier}
    {tube : Circle × ℂ → N.carrier} (h : IsCoreTube T p q k₁ k₂ incl tube)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube) {n : ℤ} (hn : n ≠ 0) :
    ∃ (S : Gluing) (incl₁ : M → S.source.carrier) (incl₂ : M → S.target.carrier),
      S.framing = n ∧ IsCoreTube T p q k₁ k₂ incl₁ S.tube ∧
      IsCoreTube T (p + n * k₂) (q - n * k₁) k₁ k₂ incl₂ S.dualTube := by
  obtain ⟨S, rfl, hS⟩ := SpherePair.exists_gluing h.isOpenEmbedding hl hn
  cases hS
  have hdual : ∀ x, x.2 ≠ 0 →
      S.dualTube x = S.map (S.tube (reciprocalTwist (-S.framing) x)) := fun x hx =>
    (congrArg S.dualTube (by simp)).trans (S.map_tube _ _ hx).symm
  have hoff : ∀ x : M, incl x ∉ coreCircle S.tube := by
    rintro x ⟨z, hz⟩
    exact h.notMem_range (x := (z, 0)) (by simp) ⟨x, hz.symm⟩
  have hjc : Continuous (S.map ∘ incl) :=
    S.contMDiffOn_map.continuousOn.comp_continuous h.isClosedEmbedding.continuous hoff
  refine ⟨S, incl, S.map ∘ incl, rfl, h, ⟨hjc.isClosedEmbedding fun x y e =>
    h.isClosedEmbedding.injective (S.injOn_map (hoff x) (hoff y) e), S.dualTube_isOpenEmbedding,
    ?_, fun z u => ?_⟩⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩ ⟨v, hv, hvx⟩
      by_cases hv0 : v.2 = 0
      · have : S.map (incl x) ∈ S.map '' (coreCircle S.tube)ᶜ := mem_image_of_mem _ (hoff x)
        rw [S.image_map] at this
        exact this ⟨v.1,
          (congrArg S.dualTube (show (v.1, (0 : ℂ)) = v from Prod.ext rfl hv0.symm)).trans hvx⟩
      · have hw : S.tube (reciprocalTwist (-S.framing) v) ∉ coreCircle S.tube := fun ⟨z, hz⟩ =>
          hv0 (congrArg Prod.snd (h.isOpenEmbedding.injective hz)).symm
        have e := S.injOn_map hw (hoff x) ((hdual v hv0).symm.trans hvx)
        exact h.notMem_range (x := reciprocalTwist (-S.framing) v) hv ⟨x, e.symm⟩
    · intro hy
      have hy' : y ∈ S.map '' (coreCircle S.tube)ᶜ := by
        rw [S.image_map]
        rintro ⟨z, rfl⟩
        exact hy ⟨(z, 0), by simp, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hy'
      by_cases hxr : x ∈ range incl
      · obtain ⟨m, rfl⟩ := hxr
        exact ⟨m, rfl⟩
      · rw [h.range_incl, mem_compl_iff, not_not] at hxr
        obtain ⟨v, hv, rfl⟩ := hxr
        have hv0 : v.2 ≠ 0 := fun h0 => hx ⟨v.1, congrArg S.tube (Prod.ext rfl h0.symm)⟩
        refine absurd ⟨reciprocalTwist S.framing v, show ‖v.2‖ < 1 from hv, ?_⟩ hy
        exact (S.map_tube v.1 v.2 hv0).symm
  · rw [hdual (z, (u : ℂ)) (Circle.coe_ne_zero u)]
    show S.map (S.tube (z * Circle.exp (u : ℂ).arg ^ (- -S.framing), (u : ℂ))) = _
    rw [Circle.exp_arg, neg_neg, h.tube_torus, comp_apply, mul_zpow, mul_zpow, ← zpow_mul,
      ← zpow_mul, mul_assoc, ← zpow_add, mul_assoc, ← zpow_add,
      show S.framing * k₂ + p = p + S.framing * k₂ by ring,
      show S.framing * -k₁ + q = q - S.framing * k₁ by ring]

end Canon.SpherePair

end
