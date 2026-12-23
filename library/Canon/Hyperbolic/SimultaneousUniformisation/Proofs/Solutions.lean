/-
Two representations that uniformise the same pair of complex structures are conjugate.
-/
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Coefficient
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Coverings
import Canon.Lemmas.Kleinian.Uniformisation.Cocompact
import Canon.Lemmas.Kleinian.Uniformisation.Uniformises
import Canon.Lemmas.Kleinian.Uniformisation.Unique.Marking

/-!
# Uniqueness in simultaneous uniformisation

Let `q` be a covering of the surface by the upper half-plane, holomorphic for `X`, with fibres the
orbits of a cocompact subgroup of `PSL(2, ℝ)`.  After a point of its limit set has been moved to
`∞`, a representation that uniformises `X` and `Y` has the planar data of a uniformising map along
the marked deck action of `q`.  So any two of them are conjugate in `PSL(2, ℂ)`.

## Main results

* `Hyperbolic.IsUniformisingCovering.planar`: a covering by a region of the plane.
* `Hyperbolic.UniformisesPair.exists_isUniformisingMap`: the uniformising map.
* `Hyperbolic.UniformisesPair.exists_conj`: uniqueness up to conjugacy.
-/

open Set Filter Topology Hyperbolic Complex
open UpperHalfPlane (ofComplex ofComplex_apply ofComplex_apply_of_im_pos)
open scoped Manifold ContDiff MatrixGroups ComplexConjugate unitInterval UpperHalfPlane

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

universe u

variable {S : Type u} [TopologicalSpace S] {s₀ : S}

/-- The open upper half-plane of `ℂ` is the upper half-plane. -/
def upperHomeomorph : {z : ℂ | 0 < z.im} ≃ₜ ℍ where
  toFun z := ⟨z, z.2⟩
  invFun w := ⟨w, w.im_pos⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := UpperHalfPlane.continuous_coe.subtype_mk _

/-- A covering read in the open upper half-plane of `ℂ` is a covering, as is its mirror. -/
theorem isCoveringMap_planeMap {q : ℍ → S} (hq : IsCoveringMap q) :
    IsCoveringMap ({z : ℂ | 0 < z.im}.domRestrict (planeMap q)) ∧
      IsCoveringMap ({z : ℂ | z.im < 0}.domRestrict (mirrorMap q)) := by
  have h : IsCoveringMap ({z : ℂ | 0 < z.im}.domRestrict (planeMap q)) := by
    convert hq.comp_homeomorph upperHomeomorph using 1
    funext z
    exact congrArg q (ofComplex_apply_of_im_pos z.2)
  refine ⟨h, ?_⟩
  let e : {z : ℂ | z.im < 0} ≃ₜ {z : ℂ | 0 < z.im} :=
    conjCLE.toHomeomorph.subtype fun z => by simp
  exact h.comp_homeomorph e

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)} {q : ℍ → S} {z₀ : ℍ}
  {α : FundamentalGroup S s₀ → SL(2, ℝ)} {L : FundamentalGroup S s₀ → SL(2, ℂ)}

/-- **A covering by a region of the plane.**  A uniformising covering by a region that avoids `∞`,
read in the plane: it is smooth, holomorphic and a covering, the lifts of the deck elements
preserve its fibres, and its marked point is moved as the lifts of `z₀` through any lift of `q`. -/
theorem _root_.Hyperbolic.IsUniformisingCovering.planar {X : Surface.ComplexStructure ℂ S} {D : Set (OnePoint ℂ)}
    {p : OnePoint ℂ → S} (hp : IsUniformisingCovering X ρ D p)
    (hinf : OnePoint.infty ∉ D)
    (hq : IsCoveringMap q) (hz₀ : q z₀ = s₀)
    (hα : ∀ (lp : Path s₀ s₀) (Λ : I → ℍ), Continuous Λ → (∀ t, q (Λ t) = lp t) → Λ 1 = z₀ →
      α (FundamentalGroup.fromPath ⟦lp⟧) • z₀ = Λ 0)
    (hL : ∀ γ, (L γ : PSL(2, ℂ)) = ρ γ) :
    ∃ (W : Set ℂ) (w₀ : ℂ), (↑) '' W = D ∧ w₀ ∈ W ∧ p w₀ = s₀ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => p w) W ∧
      (∀ w ∈ W, ∀ u, planeDeriv (fun w : ℂ => p w) w (Complex.I * u) =
        structureAt X (p w) (planeDeriv (fun w : ℂ => p w) w u)) ∧
      IsCoveringMap (W.domRestrict fun w : ℂ => p w) ∧
      (∀ γ, ∀ z ∈ W, ∃ w ∈ W,
        moebiusAtInfinity (L γ) z = (w : OnePoint ℂ) ∧ p w = p z) ∧
      ∀ F : ℂ → ℂ, ContinuousOn F {z | 0 < z.im} → MapsTo F {z | 0 < z.im} W →
        (∀ z : ℂ, 0 < z.im → p (F z) = planeMap q z) → F z₀ = w₀ → ∀ γ (w : ℂ),
          moebiusAtInfinity (complexMatrix (α γ)) (z₀ : ℂ) = (w : OnePoint ℂ) →
            moebiusAtInfinity (L γ) w₀ = (F w : OnePoint ℂ) := by
  have hinv := hp.image_eq
  have hfib := fun {y z} hy hz => hp.apply_eq_iff (y := y) hy (z := z) hz
  obtain ⟨-, -, hpc, -, hsm, x, hxD, hxs, hmark⟩ := hp
  have hsub : D ⊆ range ((↑) : ℂ → OnePoint ℂ) := fun y hy => by
    induction y using OnePoint.rec with
    | infty => exact absurd hy hinf
    | coe z => exact mem_range_self z
  obtain ⟨w₀, rfl⟩ := hsub hxD
  set W : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' D
  have hW : (↑) '' W = D := image_preimage_eq_of_subset hsub
  have hone : (fun w : ℂ => p (moebiusAtInfinity 1 w)) = fun w : ℂ => p w :=
    funext fun w => by rw [moebiusAtInfinity_one]
  have hhol : ∀ w ∈ W, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => p w) w ∧
      ∀ u, planeDeriv (fun w : ℂ => p w) w (Complex.I * u) =
        structureAt X (p w) (planeDeriv (fun w : ℂ => p w) w u) := fun w hw => by
    have h := hsm 1 w (by rw [moebiusAtInfinity_one]; exact hw)
    rw [hone, moebiusAtInfinity_one] at h
    exact h
  have hWc : IsCoveringMap (W.domRestrict fun w : ℂ => p w) := by
    let e : W ≃ₜ D := (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage W).trans
      (Homeomorph.setCongr hW)
    exact hpc.comp_homeomorph e
  refine ⟨W, w₀, hW, hxD, hxs, fun w hw => (hhol w hw).1.contMDiffWithinAt,
    fun w hw => (hhol w hw).2, hWc, fun γ z hz => ?_, fun F hFc hFm hFp hF0 γ w hw => ?_⟩
  · have hmem : moebiusAtInfinity (L γ) z ∈ D :=
      (hinv _ ⟨γ, (hL γ).symm⟩).subset (mem_image_of_mem _ hz)
    obtain ⟨w, hw⟩ := hsub hmem
    exact ⟨w, show (w : OnePoint ℂ) ∈ D from hw ▸ hmem, hw.symm,
      (((hfib hz hmem).2 ⟨L γ, ⟨γ, (hL γ).symm⟩, rfl⟩).trans (congrArg p hw).symm).symm⟩
  · obtain ⟨c, lp, hcD, hclp, rfl⟩ := hmark γ (L γ) (hL γ)
    set Λ : I → ℍ := fun t =>
      hq.liftPath lp.symm.toContinuousMap z₀ (by simpa using hz₀.symm) (unitInterval.symm t)
    have hΛc : Continuous Λ := (ContinuousMap.continuous _).comp unitInterval.continuous_symm
    have hΛ : ∀ t, q (Λ t) = lp t := fun t =>
      (congrFun (hq.liftPath_lifts _ _ _) _).trans (by simp)
    have hΛ1 : Λ 1 = z₀ := by simp [Λ, hq.liftPath_zero]
    have hw' := hα lp Λ hΛc hΛ hΛ1
    rw [moebiusAtInfinity_complexMatrix, hw'] at hw
    obtain rfl : ((Λ 0 : ℍ) : ℂ) = w := OnePoint.coe_injective hw
    have key := congrFun (hpc.eq_of_comp_eq
      (g₁ := fun t => (⟨c t, hcD t⟩ : D))
      (g₂ := fun t => ⟨(F (Λ t) : ℂ), hFm (Λ t).im_pos⟩)
      (c.continuous.subtype_mk _)
      ((OnePoint.continuous_coe.comp (hFc.comp_continuous
        (UpperHalfPlane.continuous_coe.comp hΛc) fun t => (Λ t).im_pos)).subtype_mk _)
      (funext fun t => ?_) 1 (Subtype.ext ?_)) 0
    · exact c.source.symm.trans (congrArg Subtype.val key)
    · show p (c t) = p (F (Λ t) : ℂ)
      rw [hclp, hFp _ (Λ t).im_pos, planeMap, ofComplex_apply, hΛ]
    · show c 1 = ((F (Λ 1) : ℂ) : OnePoint ℂ)
      rw [c.target, hΛ1, hF0]

variable {X Y : Surface.ComplexStructure ℂ S}

/-- **The uniformising map** of a representation that uniformises the pair, when `∞` is in its
limit set. -/
theorem _root_.Hyperbolic.UniformisesPair.exists_isUniformisingMap (hu : UniformisesPair X Y ρ)
    (hinf : OnePoint.infty ∈ pslLimitSet ρ.range) (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hqc : IsCoveringMap q) (hqs : Function.Surjective q)
    (hX : ∀ w : ℂ, 0 < w.im → ∀ v, pullTensor X (planeMap q) w v = Complex.I * v)
    (hY : ∀ w : ℂ, w.im < 0 → 0 < (pullTensor Y (mirrorMap q) w 1).im)
    {e : ℂ ≃ₜ ℂ} (he : IsDilatationOn (gluedCoefficient Y q) e offLine) (hz₀ : q z₀ = s₀)
    (hαq : ∀ γ u, q (α γ • u) = q u)
    (hα : ∀ (lp : Path s₀ s₀) (Λ : I → ℍ), Continuous Λ → (∀ t, q (Λ t) = lp t) → Λ 1 = z₀ →
      α (FundamentalGroup.fromPath ⟦lp⟧) • z₀ = Λ 0)
    (hL : ∀ γ, (L γ : PSL(2, ℂ)) = ρ γ) :
    ∃ u f, IsUniformisingMap (fun γ => complexMatrix (α γ)) L (gluedCoefficient Y q) u f := by
  obtain ⟨hinj, hdisc, hJ, D, hd, hU, hD⟩ := hu
  obtain ⟨-, P, hP⟩ := hD 0
  obtain ⟨-, P', hP'⟩ := hD 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hP hP'
  have hmem : ∀ {y : OnePoint ℂ}, y ∈ D 0 ∪ D 1 → y ≠ OnePoint.infty := fun hy h =>
    (hU ▸ hy : _ ∈ (pslLimitSet ρ.range)ᶜ) (h ▸ hinf)
  obtain ⟨W, w₀, hW, hw₀, hps, hp, hpX, hpc, hdeck, hmark⟩ :=
    hP.planar (fun h => hmem (Or.inl h) rfl) hqc hz₀ hα hL
  obtain ⟨W', w₀', hW', hw₀', hps', hp', hpY, hpc', hdeck', hmark'⟩ :=
    hP'.planar (fun h => hmem (Or.inr h) rfl) hqc hz₀ hα hL
  have hoW : IsOpen W := OnePoint.isOpen_image_coe.1 (hW ▸ hP.isOpen)
  have hoW' : IsOpen W' := OnePoint.isOpen_image_coe.1 (hW' ▸ hP'.isOpen)
  have hdW : Disjoint W W' :=
    (disjoint_image_iff OnePoint.coe_injective).1 (by rw [hW, hW']; exact hd)
  have hcompl : (((↑) '' W : Set (OnePoint ℂ)) ∪ (↑) '' W')ᶜ = pslLimitSet ρ.range := by
    rw [hW, hW', hU, compl_compl]
  obtain ⟨hWs, hWs'⟩ := isSimplyConnected_of_jordan hJ hoW hoW' hdW hcompl ⟨w₀, hw₀⟩ ⟨w₀', hw₀'⟩
  obtain ⟨hq1, hq1b⟩ := planeMap_facts hq
  obtain ⟨hq2, hq2b⟩ := mirrorMap_facts hq
  obtain ⟨hc1, hc2⟩ := isCoveringMap_planeMap hqc
  have hpb : ∀ w ∈ W, Function.Bijective (planeDeriv (fun w : ℂ => P w) w) := fun w hw =>
    bijective_planeDeriv_of_covering (isOpen_lt continuous_const continuous_im) hoW
      (isSimplyConnected_of_convex (convex_halfSpace_im_gt 0) ⟨z₀, z₀.im_pos⟩) hWs hq1 hq1b
      (fun z hz => by simp [hX z hz]) hc1
      (fun s => by obtain ⟨z, rfl⟩ := hqs s; exact ⟨z, z.im_pos, by simp [planeMap]⟩)
      e.injective.injOn
      ((he.mono fun z (hz : 0 < z.im) => hz.ne').congr fun z (hz : 0 < z.im) => by
        simp only [gluedCoefficient_of_nonneg hz.le,
          tensorDilatation_eq_zero_of_eq_I_mul (hX z hz)])
      hp hpX hpc hw
  have hpb' : ∀ w ∈ W', Function.Bijective (planeDeriv (fun w : ℂ => P' w) w) := fun w hw =>
    bijective_planeDeriv_of_covering (isOpen_lt continuous_im continuous_const) hoW'
      (isSimplyConnected_of_convex (convex_halfSpace_im_lt 0) ⟨conj (z₀ : ℂ), by simpa using z₀.im_pos⟩) hWs' hq2 hq2b
      hY hc2
      (fun s => by
        obtain ⟨z, rfl⟩ := hqs s
        exact ⟨conj (z : ℂ), by simpa using z.im_pos, by simp [mirrorMap, planeMap]⟩)
      e.injective.injOn
      ((he.mono fun z (hz : z.im < 0) => hz.ne).congr fun _ hz => gluedCoefficient_of_neg hz)
      hp' hpY hpc' hw
  refine exists_isUniformisingMap_of_coverings hq1 hq1b hc1 hX hY
    (fun γ => conj_complexMatrix (α γ)) (fun γ z hz => ?_)
    (fun z hz => gluedCoefficient_of_nonneg hz.le) (fun z hz => gluedCoefficient_of_neg hz) hJ
    hoW hoW' hdW hcompl hp hpb hpX hpc hp' hpb' hpY hpc' hdeck hdeck' z₀.im_pos hw₀ hw₀'
    (by rw [hps, planeMap, ofComplex_apply, hz₀]) (by rw [hps', planeMap, ofComplex_apply, hz₀])
    hmark hmark' fun γ hγ => tendsto_lift_cocompact hinj hdisc (fun n => hL (γ n)) hγ
  refine ⟨_, (α γ • (⟨z, hz⟩ : ℍ)).im_pos, moebiusAtInfinity_complexMatrix (α γ) ⟨z, hz⟩, ?_⟩
  rw [planeMap, planeMap, ofComplex_apply, hαq, ofComplex_apply_of_im_pos hz]

/-- **Uniqueness in simultaneous uniformisation.**  Two representations that uniformise the same
pair are conjugate in `PSL(2, ℂ)`. -/
theorem _root_.Hyperbolic.UniformisesPair.exists_conj {ρ₁ ρ₂ : FundamentalGroup S s₀ →* PSL(2, ℂ)}
    (h₁ : UniformisesPair X Y ρ₁) (h₂ : UniformisesPair X Y ρ₂)
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q) (hqc : IsCoveringMap q)
    (hqs : Function.Surjective q) {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : ∀ z w, q z = q w ↔ ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z = w)
    {K : Set ℍ} (hK : IsCompact K)
    (hcov : ∀ z : ℍ, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z ∈ K)
    (hX : ∀ w : ℂ, 0 < w.im → ∀ v, pullTensor X (planeMap q) w v = Complex.I * v)
    (hY : ∀ w : ℂ, w.im < 0 → 0 < (pullTensor Y (mirrorMap q) w 1).im) :
    ∃ a : PSL(2, ℂ), ∀ γ, ρ₂ γ = a * ρ₁ γ * a⁻¹ := by
  have hdeck : ∀ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ → ∀ u, q (M • u) = q u := fun M hM u =>
    ((hΓ u (M • u)).2 ⟨M, hM, rfl⟩).symm
  obtain ⟨k, -, hk1, hk⟩ := exists_norm_gluedCoefficient_le (Y := Y) hq hY hK fun u =>
    let ⟨M, hM, hMu⟩ := hcov u; ⟨M, hdeck M hM, hMu⟩
  obtain ⟨e, -, -, -, he⟩ := exists_lineSolution hk1 (contDiffOn_gluedCoefficient hq hY) hk
  obtain ⟨z₀, hz₀⟩ := hqs s₀
  obtain ⟨α, hαq, hα, hαΓ⟩ := exists_markedAction hqc hΓ hz₀
  have hnorm : ∀ {ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)}, UniformisesPair X Y ρ →
      ∃ (g : PSL(2, ℂ)) (L : FundamentalGroup S s₀ → SL(2, ℂ)) (u : ℂ → ℂ)
        (f : OnePoint ℂ → OnePoint ℂ),
        (∀ γ, (L γ : PSL(2, ℂ)) = g * ρ γ * g⁻¹) ∧
          IsUniformisingMap (fun γ => complexMatrix (α γ)) L (gluedCoefficient Y q) u f := by
    intro ρ hρ
    obtain ⟨c, -, hr⟩ := hρ.2.2.1
    obtain ⟨g, hg⟩ : ∃ g : SL(2, ℂ), moebiusAtInfinity g (c 1) = OnePoint.infty := by
      rcases eq_or_ne (c 1) OnePoint.infty with h | h
      · exact ⟨1, by rw [moebiusAtInfinity_one, h]⟩
      · obtain ⟨g, hg, -⟩ := exists_moebiusAtInfinity_eq h
        exact ⟨g⁻¹, by rw [← hg, moebiusAtInfinity_inv_apply]⟩
    set ρ' := (MulAut.conj (g : PSL(2, ℂ))).toMonoidHom.comp ρ
    have hρ' : ∀ γ, ρ' γ = (g : PSL(2, ℂ)) * ρ γ * (g : PSL(2, ℂ))⁻¹ := fun γ => rfl
    choose L hL using fun γ => QuotientGroup.mk_surjective (ρ' γ)
    obtain ⟨u, f, huf⟩ := (hρ.conj hρ').exists_isUniformisingMap
      (by rw [pslLimitSet_range_conj hρ', ← hr, ← hg]; exact mem_image_of_mem _ (mem_range_self 1))
      hq hqc hqs hX hY he hz₀ hαq hα hL
    exact ⟨g, L, u, f, fun γ => (hL γ).trans (hρ' γ), huf⟩
  obtain ⟨g₁, L₁, u₁, f₁, hL₁, hu₁⟩ := hnorm h₁
  obtain ⟨g₂, L₂, u₂, f₂, hL₂, hu₂⟩ := hnorm h₂
  obtain ⟨M, hM⟩ := hu₁.exists_conj hu₂ hk1 (fun z _ => hk z)
    (fun γ => conj_complexMatrix (α γ)) (fun γ => mapsTo_complexMatrix_upper (α γ))
    (fun γ => mapsTo_complexMatrix_lower (α γ))
    (K := (fun w : ℍ => ((w : ℂ) : OnePoint ℂ)) '' K)
    (hK.image (OnePoint.continuous_coe.comp UpperHalfPlane.continuous_coe))
    (by rintro _ ⟨w, -, rfl⟩; exact ⟨w, w.im_pos, rfl⟩) (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨N, hN, hNK⟩ := hcov ⟨z, hz⟩
      obtain ⟨γ, hγ⟩ := hαΓ N⁻¹ (by rw [QuotientGroup.mk_inv]; exact inv_mem hN)
      refine ⟨γ, _, mem_image_of_mem _ hNK, ?_⟩
      rw [moebiusAtInfinity_complexMatrix, hγ, inv_smul_smul])
  refine ⟨g₂⁻¹ * M * g₁, fun γ => ?_⟩
  have h := hM γ
  rw [hL₁, hL₂] at h
  have h' : ρ₂ γ = g₂⁻¹ * (g₂ * ρ₂ γ * g₂⁻¹) * g₂ := by group
  rw [h', h]
  group

end Kleinian.Uniformisation

end
