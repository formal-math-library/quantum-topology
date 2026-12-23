/-
An integral two-cocycle dual to the core of a tube.
-/
import Canon.Bridge.Proofs.Manifold.LinkingForm.Values
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.Duality.SmallCochains

/-!
# The dual cocycle of an oriented tube

The winding round the core of a tube is a one-cocycle of the tube without its core.  The
coboundary of its extension by zero, corrected on the small simplices of the tube and of the
complement of the core, is an integral two-cocycle of the manifold which vanishes off the core and
takes the value one on the triangle of the tube.

## Main results

* `Canon.IsOrientedTube.singularCoboundary_extendByZero_disc`: the coboundary of the winding on
  the triangle.
* `Canon.IsOrientedTube.exists_dual_cocycle`: the two-cocycle.
-/

noncomputable section

open Set Module AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Set M}
  {τ : Circle × ℂ → M}

namespace IsOrientedTube

variable (hτ : IsOrientedTube o.toOther K τ)

/-- The direction of the transverse coordinate on the tube without its core. -/
def coreDirection : C(↥(range τ ∩ Kᶜ), Circle) :=
  let θ : ↥(range τ ∩ Kᶜ) → Circle × ℂ :=
    fun x => hτ.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨x, x.2.1⟩
  have hθ : ∀ x, τ (θ x) = x := fun x =>
    congrArg Subtype.val
      (hτ.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply ⟨(x : M), x.2.1⟩)
  have hne : ∀ x, (θ x).2 ≠ 0 := fun x h =>
    x.2.2 (hτ.range_core.subset ⟨(θ x).1, (congrArg τ (show (((θ x).1, 0) : Circle × ℂ) = θ x from Prod.ext rfl h.symm)).trans (hθ x)⟩)
  have hθc : Continuous θ :=
    hτ.isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp (by fun_prop)
  ⟨fun x => ⟨(θ x).2 / ‖(θ x).2‖, mem_sphere_zero_iff_norm.2 (by simp [hne x])⟩,
    Continuous.subtype_mk ((continuous_snd.comp hθc).div
      (Complex.continuous_ofReal.comp (continuous_snd.comp hθc).norm)
      fun x => by simp [hne x]) _⟩

/-- The direction at a point given by its coordinates in the tube. -/
theorem coreDirection_apply (x : ↥(range τ ∩ Kᶜ)) {p : Circle × ℂ} (hp : τ p = x) :
    (hτ.coreDirection x : ℂ) = p.2 / ‖p.2‖ := by
  have h : hτ.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨(x : M), x.2.1⟩ = p := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext hp.symm
  show (hτ.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨(x : M), x.2.1⟩).2 /
    ‖(hτ.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨(x : M), x.2.1⟩).2‖ = _
  rw [h]

/-- The coboundary of the winding round the core, extended by zero, is one on the triangle. -/
theorem singularCoboundary_extendByZero_disc :
    singularCoboundary ℤ M ℤ 1 (extendByZero (range τ ∩ Kᶜ)
      (singularCochainMap ℤ ℤ 1 hτ.coreDirection (circleCochain ℤ 1))) hτ.disc = 1 := by
  set Γ := extendByZero (range τ ∩ Kᶜ)
    (singularCochainMap ℤ ℤ 1 hτ.coreDirection (circleCochain ℤ 1))
  -- a potential of the circle in the angle
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have hsub : Subsingleton (singularCohomologyB ℤ ℝ ℤ 1) :=
    subsingleton_singularCohomology_one ℤ ℝ ℤ
  have hcirc : circleCochain ℤ 1 ∈ singularCocyclesB ℤ Circle ℤ 1 := by
    rw [singularCocycles_one_eq]
    exact circleCochain_mem_oneCocycles ℤ 1
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (@Subsingleton.elim _ hsub
      (Submodule.Quotient.mk (singularCocycleMap ℤ ℤ 1 Circle.exp ⟨_, hcirc⟩)) 0))
  let V : ℝ → ℤ := fun w => ψ (SingularSimplex.vertexAt w)
  have hpoint : ∀ (G : C(ℝ, ℝ)) (P : ℝ),
      SingularSimplex.point G P = SingularSimplex.vertexAt (G P) := fun G P => by
    refine SingularSimplex.ext_toMap fun z => ?_
    simp [SingularSimplex.point, SingularSimplex.affineSimplex, SingularSimplex.vertexAt,
      SingularSimplex.affine_apply]
  have hgV : ∀ G : C(ℝ, ℝ),
      circleCochain ℤ 1 (SingularSimplex.seg (Circle.exp.comp G) 0 1) = V (G 1) - V (G 0) :=
    fun G => by
    have h := congrFun hψ (SingularSimplex.seg G (0 : ℝ) 1)
    rw [singularCoboundary_zero_apply, SingularSimplex.δ_zero_seg, SingularSimplex.δ_one_seg,
      hpoint, hpoint] at h
    exact h.symm
  -- it grows by one in each turn
  have hshift : ∀ w, V (w + 2 * Real.pi) - V w = 1 := fun w => by
    let G : C(ℝ, ℝ) := ⟨fun u => w + u * (2 * Real.pi), by fun_prop⟩
    have hseg : SingularSimplex.seg (Circle.exp.comp G) (0 : ℝ) 1 =
        SingularSimplex.ofPath (Circle.loop w 1) := by
      refine SingularSimplex.seg_eq_ofPath _ _ _ _ fun t => ?_
      show Circle.exp (w + ((1 - (t : ℝ)) • (0 : ℝ) + (t : ℝ) • (1 : ℝ)) * (2 * Real.pi)) =
        Circle.exp (w + ((1 : ℤ) : ℝ) * t * (2 * Real.pi))
      simp
    have h := hgV G
    rw [hseg, circleCochain_ofPath, Circle.fundamentalGroupEquiv_loop] at h
    simp [G] at h
    linarith
  -- the three edges
  have hedge : ∀ (j k : Fin 3) (l r : ℂ), r.im ≠ 0 → Complex.exp l = TubeChain.corner j →
      TubeChain.corner j * r = TubeChain.corner k →
      Γ (SingularSimplex.seg hτ.coordMap (tubePoint 0 (TubeChain.corner j))
        (tubePoint 0 (TubeChain.corner k))) =
        V (l + Complex.log r).im - V l.im := by
    intro j k l r hr hl hjk
    have hmem : ∀ u : ℝ, (1 - (u : ℂ)) + (u : ℂ) * r ∈ Complex.slitPlane := fun u => by
      rcases eq_or_ne u 0 with h | h
      · left; simp [h]
      · right; simp [h, hr]
    let W : C(ℝ, ℂ) := ⟨fun u => l + Complex.log ((1 - (u : ℂ)) + (u : ℂ) * r),
      continuous_const.add (Continuous.clog (by fun_prop) hmem)⟩
    let G : C(ℝ, ℝ) := ⟨fun u => (W u).im, Complex.continuous_im.comp W.continuous⟩
    have hG0 : G 0 = l.im := by simp [G, W]
    have hG1 : G 1 = (l + Complex.log r).im := by simp [G, W]
    set σ := SingularSimplex.seg hτ.coordMap (tubePoint 0 (TubeChain.corner j))
        (tubePoint 0 (TubeChain.corner k))
    have hσ : ∀ t, SingularSimplex.toMap σ t = τ (1, Complex.exp (W (t 1))) := fun t => by
      simp only [σ, SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
        ContinuousMap.comp_apply, SingularSimplex.affine_pair]
      rw [hτ.coordMap_combination]
      simp only [mul_zero, zero_add, Circle.exp_zero]
      refine congrArg (fun z => τ (1, z)) ?_
      show _ = Complex.exp (l + Complex.log _)
      rw [Complex.exp_add, hl, Complex.exp_log (Complex.slitPlane_ne_zero (hmem _)), ← hjk]
      ring
    have hσS : ∀ t, SingularSimplex.toMap σ t ∈ range τ ∩ Kᶜ := fun t => by
      rw [hσ]
      exact ⟨⟨_, rfl⟩, hτ.notMem (Complex.exp_ne_zero _)⟩
    refine (extendByZero_apply_of_mem _ σ hσS).trans ?_
    rw [singularCochainMap_apply]
    have hseg : (TopCat.toSSet.map (TopCat.ofHom hτ.coreDirection)).app (op ⦋1⦌)
        (restrictSimplex σ hσS) = SingularSimplex.seg (Circle.exp.comp G) (0 : ℝ) 1 := by
      refine SingularSimplex.ext_toMap fun t => ?_
      show hτ.coreDirection (SingularSimplex.toMap (restrictSimplex σ hσS) t) = _
      refine Subtype.ext ((hτ.coreDirection_apply _
        ((hσ t).symm.trans (toMap_restrictSimplex σ hσS t).symm)).trans ?_)
      simp only [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
        ContinuousMap.comp_apply, SingularSimplex.affine_pair]
      show Complex.exp (W (t 1)) / ‖Complex.exp (W (t 1))‖ =
        (Circle.exp (W ((1 - t 1) • (0 : ℝ) + t 1 • (1 : ℝ))).im : ℂ)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Circle.coe_exp, Complex.norm_exp,
        Complex.ofReal_exp]
      rw [← Complex.exp_sub]
      congr 1
      apply Complex.ext <;> simp
    rw [hseg, hgV G, hG0, hG1]
  set l₀ := Complex.log Complex.I
  set l₁ := Complex.log (-1 + Complex.I)
  set l₂ := Complex.log ((-1 + Complex.I) / 2)
  set l₃ := Complex.log (-Complex.I)
  have hI : Complex.exp l₀ = TubeChain.corner 0 := Complex.exp_log Complex.I_ne_zero
  have hI₁ : Complex.exp (l₀ + l₁) = TubeChain.corner 1 := by
    rw [Complex.exp_add, hI, Complex.exp_log fun h => by simpa using congrArg Complex.im h]
    apply Complex.ext <;> simp [TubeChain.corner]
  have h01 := hedge 0 1 l₀ (-1 + Complex.I) (by simp) hI (by
    apply Complex.ext <;> simp [TubeChain.corner])
  have h12 := hedge 1 2 (l₀ + l₁) ((-1 + Complex.I) / 2) (by simp) hI₁ (by
    apply Complex.ext <;> simp [TubeChain.corner] <;> norm_num)
  have h02 := hedge 0 2 l₀ (-Complex.I) (by simp) hI (by
    apply Complex.ext <;> simp [TubeChain.corner])
  have hdisc : hτ.disc = SingularSimplex.tri hτ.coordMap (tubePoint 0 (TubeChain.corner 0))
      (tubePoint 0 (TubeChain.corner 1)) (tubePoint 0 (TubeChain.corner 2)) :=
    congrArg (SingularSimplex.affineSimplex hτ.coordMap) (by funext k; fin_cases k <;> rfl)
  have hlog : (l₀ + l₁ + l₂).im = (l₀ + l₃).im + 2 * Real.pi := by
    rw [show l₀ + l₁ + l₂ = l₀ + l₃ + 2 * Real.pi * Complex.I by
      linear_combination log_corners]
    simp
  rw [hdisc, singularCoboundary_apply_eq_sum]
  simp only [Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
    pow_one, one_smul, neg_smul, show ((-1 : ℤ)) ^ 2 = 1 by norm_num,
    SingularSimplex.δ_zero_tri, SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri, h01, h12,
    h02]
  rw [hlog]
  linarith [hshift (l₀ + l₃).im]

include hτ in
/-- **The dual cocycle of a tube.**  An integral two-cocycle vanishes off the core and takes the
value one on the triangle of the tube. -/
theorem exists_dual_cocycle [T2Space M] :
    ∃ α : singularCochain M ℤ 2, singularCoboundary ℤ M ℤ 2 α = 0 ∧
      (∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ Kᶜ) → α σ = 0) ∧ α hτ.disc = 1 := by
  classical
  set S : Set M := range τ ∩ Kᶜ
  set Γ := extendByZero S (singularCochainMap ℤ ℤ 1 hτ.coreDirection (circleCochain ℤ 1))
  have hK : IsClosed K := by
    rw [← hτ.range_core]
    exact (isCompact_range (hτ.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
  have hface : ∀ {n : ℕ} {U : Set M} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n + 1⦌},
      (∀ t, SingularSimplex.toMap σ t ∈ U) → ∀ i t,
        SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) t ∈ U :=
    fun h i t => by
      rw [SingularSimplex.toMap_δ_apply]
      exact h _
  -- the coboundary of the winding vanishes in the tube without its core
  have hS : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ S) →
      singularCoboundary ℤ M ℤ 1 Γ σ = 0 := by
    intro σ hσ
    have h1 := congrFun (singularCochainMap_singularCoboundary ℤ ℤ 1 (subsetInclusion S) Γ)
      (restrictSimplex σ hσ)
    have hg : singularCochainMap ℤ ℤ 1 (subsetInclusion S) Γ =
        singularCochainMap ℤ ℤ 1 hτ.coreDirection (circleCochain ℤ 1) :=
      funext fun s => extendByZero_singularSimplexMap _ s
    have hcirc : circleCochain ℤ 1 ∈ singularCocyclesB ℤ Circle ℤ 1 := by
      rw [singularCocycles_one_eq]
      exact circleCochain_mem_oneCocycles ℤ 1
    rw [hg, ← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 hcirc, map_zero,
      singularCochainMap_apply] at h1
    exact (congrArg (singularCoboundary ℤ M ℤ 1 Γ)
      (singularSimplexMap_restrictSimplex σ hσ)).symm.trans h1
  let ψ₀ : singularCochain M ℤ 2 := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ range τ then singularCoboundary ℤ M ℤ 1 Γ σ else 0
  have hoff : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ Kᶜ) → ψ₀ σ = 0 := fun σ hσ => by
    show (if _ then _ else _) = _
    split_ifs with h
    · exact hS σ fun t => ⟨h t, hσ t⟩
    · rfl
  have hcover : ⋃ V ∈ ({range τ, Kᶜ} : Set (Set M)), interior V = univ := by
    rw [eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ K
    · refine mem_biUnion (x := range τ) (by simp) ?_
      rw [hτ.isOpenEmbedding.isOpen_range.interior_eq]
      rw [← hτ.range_core] at hx
      obtain ⟨z, rfl⟩ := hx
      exact ⟨_, rfl⟩
    · refine mem_biUnion (x := Kᶜ) (by simp) ?_
      rwa [hK.isOpen_compl.interior_eq]
  obtain ⟨h1, -, -⟩ := exists_small_cochain_operators (R := ℤ) (A := ℤ) hcover
  obtain ⟨ψ, hdψ, hψ⟩ := h1 2 ψ₀ fun σ hσ => by
    obtain ⟨V, hV, hσV⟩ := hσ
    have hσV' : ∀ t, SingularSimplex.toMap σ t ∈ V := fun t => hσV ⟨t, rfl⟩
    rw [singularCoboundary_apply_eq_sum]
    rcases hV with rfl | rfl
    · have h0 := congrFun (singularCoboundary_sq_apply ℤ M ℤ 1 Γ) σ
      rw [singularCoboundary_apply_eq_sum] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      exact if_pos (hface hσV' i)
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [hoff _ (hface hσV' i), smul_zero]
  have hsmall : ∀ σ, (∃ V ∈ ({range τ, Kᶜ} : Set (Set M)),
      ∀ t, SingularSimplex.toMap σ t ∈ V) → ψ σ = ψ₀ σ := by
    rintro σ ⟨V, hV, hσ⟩
    exact sub_eq_zero.1 (hψ σ ⟨V, hV, by rintro _ ⟨t, rfl⟩; exact hσ t⟩)
  refine ⟨ψ, hdψ, fun σ hσ => (hsmall σ ⟨Kᶜ, by simp, hσ⟩).trans (hoff σ hσ), ?_⟩
  have hd : ∀ t, SingularSimplex.toMap hτ.disc t ∈ range τ := fun t => by
    simp only [disc, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    exact ⟨_, rfl⟩
  rw [hsmall _ ⟨range τ, by simp, hd⟩]
  exact (if_pos hd).trans hτ.singularCoboundary_extendByZero_disc

end IsOrientedTube

end Canon
