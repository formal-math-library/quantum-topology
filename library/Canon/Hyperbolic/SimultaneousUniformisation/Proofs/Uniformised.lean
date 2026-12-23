/-
Uniformisation of a complex structure of a closed surface covered smoothly by the upper half-plane.
-/
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Coefficient
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism
import Canon.Lemmas.Kleinian.Uniformisation.Uniformised.Symmetric

/-!
# A complex structure with a smooth Fuchsian covering is uniformised

Let `q₀` be a smooth covering of a closed surface by the upper half-plane with Möbius deck
transformations, along which the complex structure `X` turns in the positive sense.  The solution
of the symmetric extension of the dilatation of `X` restricts to a diffeomorphism `Φ` of the
half-plane, and `q₀ ∘ Φ⁻¹` pulls `X` back to multiplication by `i`.  Its deck transformations are
holomorphic, so they are Möbius as well.

## Main results

* `Kleinian.Uniformisation.exists_uniformised`: the uniformised covering.
* `Kleinian.Uniformisation.exists_deckGroup`: its group.
-/

open Complex Filter Set Topology
open UpperHalfPlane hiding I continuous_im
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

/-- A homeomorphism of the plane preserving the upper half-plane and its complement restricts to
one of the half-plane. -/
def halfPlaneHomeomorph (h : ℂ ≃ₜ ℂ) (hh : ∀ z, 0 < (h z).im ↔ 0 < z.im) : ℍ ≃ₜ ℍ where
  toFun z := ⟨h z, (hh z).2 z.im_pos⟩
  invFun z := ⟨h.symm z, (hh _).1 (by simpa using z.im_pos)⟩
  left_inv z := UpperHalfPlane.ext (h.symm_apply_apply _)
  right_inv z := UpperHalfPlane.ext (h.apply_symm_apply _)
  continuous_toFun := continuous_induced_rng.2 (h.continuous.comp continuous_coe)
  continuous_invFun := continuous_induced_rng.2 (h.symm.continuous.comp continuous_coe)

/-- A map of the plane which is smooth above the line and keeps the upper half-plane is smooth as
a map of the half-plane. -/
theorem contMDiff_of_contDiffAt {f : ℍ → ℍ} {F : ℂ → ℂ}
    (hF : ∀ z : ℍ, ContDiffAt ℝ ∞ F z) (he : ∀ z : ℍ, (f z : ℂ) = F z) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := by
  intro z
  have hpos : 0 < (F z).im := he z ▸ (f z).im_pos
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ofComplex (F z) :=
    (contMDiffOn_real_of_complex (M := ℂ) (N := ℍ) (s := {w : ℂ | 0 < w.im}) fun w hw =>
      (contMDiffAt_ofComplex hw).contMDiffWithinAt).contMDiffAt
        ((isOpen_lt continuous_const continuous_im).mem_nhds hpos)
  have h3 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℍ → ℂ) :=
    contMDiffOn_univ.1 (contMDiffOn_real_of_complex (contMDiff_coe (n := ω)).contMDiffOn)
  refine ((h2.comp z ((hF z).contMDiffAt.comp z (h3 z)))).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_)
  simp [Function.comp_def, ← he, ofComplex_apply]

/-- The inverse of a smooth homeomorphism of the plane is smooth at the images of the points where
it has a dilatation. -/
theorem contDiffAt_symm_of_isDilatationOn {μ : ℂ → ℂ} {h : ℂ ≃ₜ ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : IsDilatationOn μ h U) (hs : ContDiffOn ℝ ∞ h U) {u : ℂ} (hu : u ∈ U) :
    ContDiffAt ℝ ∞ h.symm (h u) := by
  have hdet : (fderiv ℝ h u).det ≠ 0 := by
    rw [StableMappingClass.Moduli.det_fderiv]
    linarith [hh.normSq_lt _ hu]
  let L : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero
    (fderiv ℝ h u : ℂ →ₗ[ℝ] ℂ) hdet).toContinuousLinearEquiv
  refine h.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := L) (mem_univ _) ?_ ?_
  · rw [show (L : ℂ →L[ℝ] ℂ) = fderiv ℝ h u from ContinuousLinearMap.ext fun _ => rfl]
    simpa using (hh.differentiableAt hU hu).hasFDerivAt
  · simpa using hs.contDiffAt (hU.mem_nhds hu)

/-- A compact space covered by the upper half-plane is covered by a compact subset of it. -/
theorem exists_isCompact_image_eq_univ {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {f : ℍ → S} (hq : IsOpenMap f) (hsurj : Function.Surjective f) :
    ∃ K : Set ℍ, IsCompact K ∧ f '' K = univ := by
  choose z hz using hsurj
  choose K hK hKn using fun x => exists_compact_mem_nhds (z x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => f '' interior (K x))
    (fun x => hq _ isOpen_interior)
    fun x _ => mem_iUnion.2 ⟨x, z x, mem_interior_iff_mem_nhds.2 (hKn x), hz x⟩
  refine ⟨⋃ x ∈ t, K x, t.finite_toSet.isCompact_biUnion fun x _ => hK x, ?_⟩
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨x, hx, u, hu, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact ⟨u, mem_iUnion₂.2 ⟨x, hx, interior_subset hu⟩, rfl⟩

/-- Where every two points of a fibre differ by a Möbius transformation preserving the fibres, those
transformations form a group with the fibres as orbits, and over a compact base a compact set meets
every orbit. -/
theorem exists_deckGroup {S : Type*} [TopologicalSpace S] [CompactSpace S] {q : ℍ → S}
    (hq : IsOpenMap q) (hsurj : Function.Surjective q)
    (hdeck : ∀ z w, q z = q w → ∃ g : SL(2, ℝ), g • z = w ∧ ∀ u, q (g • u) = q u) :
    ∃ (Γ : Subgroup PSL(2, ℝ)) (K : Set ℍ),
      (∀ z w, q z = q w ↔ ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z = w) ∧ IsCompact K ∧
      ∀ z : ℍ, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z ∈ K := by
  let a : PSL(2, ℝ) →* _ := Matrix.ProjectiveSpecialLinearGroup.toPGL
  let Γ : Subgroup PSL(2, ℝ) :=
    { carrier := {x | ∀ u : ℍ, q (a x • u) = q u}
      mul_mem' := fun {x y} hx hy u => by rw [map_mul, mul_smul, hx, hy]
      one_mem' := fun u => by rw [map_one, one_smul]
      inv_mem' := fun {x} hx u => by rw [← hx (a x⁻¹ • u), map_inv, smul_inv_smul] }
  have hmem : ∀ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ↔ ∀ u : ℍ, q (M • u) = q u := fun M =>
    forall_congr' fun u => iff_of_eq
      (congrArg (fun w => q w = q u) (UpperHalfPlane.pglMk_smul M u))
  obtain ⟨K, hK, hKq⟩ := exists_isCompact_image_eq_univ hq hsurj
  refine ⟨Γ, K, fun z w => ⟨fun h => ?_, ?_⟩, hK, fun z => ?_⟩
  · obtain ⟨g, hgz, hg⟩ := hdeck z w h
    exact ⟨g, (hmem g).2 hg, hgz⟩
  · rintro ⟨M, hM, rfl⟩
    exact ((hmem M).1 hM z).symm
  · obtain ⟨u, hu, he⟩ := hKq.symm ▸ mem_univ (q z)
    obtain ⟨g, rfl, hg⟩ := hdeck z u he.symm
    exact ⟨g, (hmem g).2 hg, hu⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {X : Surface.ComplexStructure ℂ S}

/-- Where the covering pulls the structure back to multiplication by `i`, continuous deck maps are
holomorphic. -/
theorem differentiableAt_deck {q : ℍ → S} (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hX : ∀ w : ℂ, 0 < w.im → ∀ v, pullTensor X (planeMap q) w v = I * v) {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℝ g w)
    (hgm : ∀ w : ℂ, 0 < w.im → 0 < (g w).im)
    (hqg : ∀ w : ℂ, 0 < w.im → planeMap q (g w) = planeMap q w) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ g w := by
  obtain ⟨hs, hb⟩ := planeMap_facts hq
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  have hgw := hgm w hw
  have h := (intertwines_iff_comp (X := X) (p := planeMap q) (q := planeMap q)
    ((hs.contMDiffAt (hU.mem_nhds hgw)).mdifferentiableAt (by simp)) (hg w hw)
    (eventually_of_mem (hU.mem_nhds hw) hqg) (hb w hw)).1 fun u => by
      rw [← hqg w hw, ← planeDeriv_pullTensor (hb _ hgw), hX _ hgw]
  refine StableMappingClass.Moduli.differentiableAt_of_wirtingerBar_eq_zero (hg w hw) ?_
  have h1 := h 1
  rw [hX w hw, mul_one] at h1
  rw [StableMappingClass.Moduli.wirtingerBar, h1, ← mul_assoc, I_mul_I]
  ring

variable [CompactSpace S]

/-- **Uniformisation.**  Let a closed surface be covered smoothly by the upper half-plane with
Möbius deck transformations, the complex structure `X` turning in the positive sense along the
covering.  Then it has such a covering which pulls `X` back to multiplication by `i`. -/
theorem exists_uniformised {q₀ : ℍ → S} (hq : IsCoveringMap q₀)
    (hsurj : Function.Surjective q₀) (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q₀)
    (hpos : ∀ w : ℂ, 0 < w.im → 0 < (pullTensor X (planeMap q₀) w 1).im)
    (hdeck : ∀ z w, q₀ z = q₀ w → ∃ γ : SL(2, ℝ), γ • z = w ∧ ∀ u, q₀ (γ • u) = q₀ u) :
    ∃ q : ℍ → S, IsCoveringMap q ∧ Function.Surjective q ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q ∧
      (∀ w : ℂ, 0 < w.im → ∀ v, pullTensor X (planeMap q) w v = I * v) ∧
      ∀ z w, q z = q w → ∃ g : SL(2, ℝ), g • z = w ∧ ∀ u, q (g • u) = q u := by
  set U : Set ℂ := {w | 0 < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hUo : U ⊆ offLine := fun w hw => (show 0 < w.im from hw).ne'
  obtain ⟨hs₀, hb₀⟩ := planeMap_facts hloc
  -- the coefficient
  set μ₀ : ℂ → ℂ := fun w => tensorDilatation (pullTensor X (planeMap q₀) w)
  have hμ₀ : ContDiffOn ℝ ∞ μ₀ U := contDiffOn_tensorDilatation
    (contDiffOn_pullTensor hU hs₀ hb₀) (fun w hw => pullTensor_sq (hb₀ w hw)) hpos
  obtain ⟨K, hK, hKq⟩ := exists_isCompact_image_eq_univ hq.isLocalHomeomorph.isOpenMap hsurj
  obtain ⟨k, -, hk1, hk⟩ := exists_norm_le_of_compact_orbits hμ₀.continuousOn
    (fun w hw => norm_tensorDilatation_lt_one (pullTensor_sq (hb₀ w hw)) (hpos w hw))
    (hK.image continuous_coe) (image_subset_iff.2 fun u _ => u.im_pos) fun w hw => by
      obtain ⟨u, hu, he⟩ := hKq.symm ▸ mem_univ (q₀ ⟨w, hw⟩)
      obtain ⟨γ, rfl, hγ⟩ := hdeck _ _ he.symm
      obtain ⟨hd, hd0⟩ := hasDerivAt_deckMap γ (z := w) hw.ne'
      have hmap := (im_deckMap γ).1 hw
      have hinv := tensorDilatation_pullTensor_deck (X := X) hd.differentiableAt (hd.deriv ▸ hd0)
        ((hs₀.contMDiffAt (hU.mem_nhds hmap)).mdifferentiableAt (by simp))
        (eventually_of_mem (hU.mem_nhds hw) fun v hv => planeMap_deckMap hγ hv)
        (hb₀ w hw) (hb₀ _ hmap)
      rw [hd.deriv] at hinv
      refine ⟨_, mem_image_of_mem _ hu, ?_⟩
      rw [← ofComplex_apply_of_im_pos hw, ← deckMap_of_im_pos γ hw]
      exact (norm_eq_of_invariant hd0 hinv).symm
  obtain ⟨h, -, -, hs, hh, -, him⟩ := exists_symmetric_lineSolution hk1
    (contDiffOn_symmetricExtension hμ₀) (fun z hz => norm_symmetricExtension_le hk hz)
    fun z hz => symmetricExtension_conj μ₀ hz
  have hhU : IsDilatationOn μ₀ h U :=
    (hh.mono hUo).congr fun v hv => if_pos hv
  -- the change of coordinate
  have hsymm : ∀ z : ℍ, ContDiffAt ℝ ∞ h.symm z := fun z => by
    have hzU : h.symm z ∈ U := (him _).1 (by simpa using z.im_pos)
    simpa using contDiffAt_symm_of_isDilatationOn hU hhU (hs.mono hUo) hzU
  set Φ := halfPlaneHomeomorph h him
  let Ψ : ℍ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℍ :=
    { toEquiv := Φ.symm.toEquiv
      contMDiff_toFun := contMDiff_of_contDiffAt (F := h.symm) hsymm fun _ => rfl
      contMDiff_invFun := contMDiff_of_contDiffAt (F := h)
        (fun z => hs.contDiffAt (isOpen_offLine.mem_nhds (hUo z.im_pos))) fun _ => rfl }
  set q : ℍ → S := q₀ ∘ Φ.symm
  have hql : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q := fun z =>
    (Ψ.isLocalDiffeomorph z).comp (K := 𝓘(ℝ, ℂ)) (P := S) (hloc (Φ.symm z))
  obtain ⟨hs₁, hb₁⟩ := planeMap_facts hql
  have he : EqOn (planeMap q ∘ h) (planeMap q₀) U := fun v hv => by
    simp only [Function.comp_apply, planeMap, q]
    rw [ofComplex_apply_of_im_pos ((him v).2 hv), ofComplex_apply_of_im_pos hv]
    exact congrArg q₀ (UpperHalfPlane.ext (h.symm_apply_apply v))
  have hX : ∀ w : ℂ, 0 < w.im → ∀ v, pullTensor X (planeMap q) w v = I * v := by
    intro w hw v
    obtain ⟨z, rfl⟩ := h.surjective w
    have hz : z ∈ U := (him z).1 hw
    refine (hb₁ _ hw).1 ?_
    rw [planeDeriv_pullTensor (hb₁ _ hw), show planeMap q (h z) = planeMap q₀ z from he hz]
    exact (holomorphicAt_of_lift hU hz (hb₀ z hz) (hpos z hz) hhU
      ((hs₁.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)) he v).symm
  refine ⟨q, hq.comp_homeomorph Φ.symm, hsurj.comp Φ.symm.surjective, hql, hX,
    fun z w hzw => ?_⟩
  obtain ⟨γ, hγz, hγ⟩ := hdeck _ _ hzw
  -- the deck map is Möbius
  set G : ℍ ≃ₜ ℍ := (Φ.symm.trans (Homeomorph.smul γ)).trans Φ
  have hG : ∀ (T : ℍ ≃ₜ ℍ) (δ : SL(2, ℝ)), (∀ u, T u = Φ (δ • Φ.symm u)) →
      (∀ u, q₀ (δ • u) = q₀ u) →
      DifferentiableOn ℂ (fun v => ((T (ofComplex v) : ℍ) : ℂ)) U := by
    intro T δ hT hδ v hv
    refine (differentiableAt_deck hql hX (fun u hu => ?_) (fun u _ => UpperHalfPlane.im_pos _)
      (fun u hu => ?_) hv).differentiableWithinAt
    · have h1 : 0 < (h.symm u).im := (him _).1 (by simpa using hu)
      have he' : (fun v => ((T (ofComplex v) : ℍ) : ℂ)) =ᶠ[𝓝 u]
          fun v => h (deckMap δ (h.symm v)) := by
        filter_upwards [hU.mem_nhds hu] with v hv
        have h2 : 0 < (h.symm v).im := (him _).1 (by rw [h.apply_symm_apply]; exact hv)
        rw [hT, deckMap_of_im_pos δ h2, ofComplex_apply_of_im_pos h2,
          ofComplex_apply_of_im_pos hv]
        rfl
      refine DifferentiableAt.congr_of_eventuallyEq ?_ he'
      exact (hhU.differentiableAt hU ((im_deckMap δ).1 h1)).comp u
        (((hasDerivAt_deckMap δ h1.ne').1.differentiableAt.restrictScalars ℝ).comp u
          ((hsymm ⟨u, hu⟩).differentiableAt (by simp)))
    · simp [planeMap, q, hT, hδ]
  obtain ⟨g, hg⟩ := exists_smul_eq_of_differentiableOn G.toEquiv (hG G γ (fun _ => rfl) hγ)
    (hG G.symm γ⁻¹ (fun _ => rfl) fun u => by rw [← hγ, smul_inv_smul])
  have hg' : ∀ u, g • u = Φ (γ • Φ.symm u) := fun u => (hg u).symm
  refine ⟨g, ?_, fun u => ?_⟩
  · rw [hg', hγz, Φ.apply_symm_apply]
  · simp [q, hg', hγ]

end Kleinian.Uniformisation
