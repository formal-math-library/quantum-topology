/-
Thickened spheres read in stereographic discs.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Thickened spheres read in two planes

About any point a thickened sphere is read by two maps of `ℂ × ℂ`, the first centred at the point,
the second at its antipode, which differ by the inversion of the first coordinate.

## Main results

* `DiscEmbedding.exists_stereoDiscs`: the two stereographic parametrisations of the sphere.
* `DiscEmbedding.exists_spherePlanes`: the two readings of a thickened sphere.
-/

open Set Metric Function Complex Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DiscEmbedding

/-- **Stereographic discs.**  The sphere is parametrised off the antipode of `p` and off `p` by
two immersions of the plane which differ by the inversion. -/
theorem exists_stereoDiscs (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ φ ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      φ 0 = p ∧ Injective φ ∧ (∀ u, u ≠ 0 → ψ u = φ u⁻¹) ∧ ψ 0 ≠ p ∧
      ∀ f ∈ ({φ, ψ} : Set (ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
        ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f ∧ ∀ u, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f u) := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      L (EuclideanSpace.single 0 1) = p := by
    refine ⟨Submodule.reflection (Submodule.span ℝ
      {EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - (p : EuclideanSpace ℝ (Fin 3))})ᗮ,
      Submodule.reflection_sub ?_⟩
    rw [mem_sphere_zero_iff_norm.1 p.2, PiLp.norm_single, norm_one]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  -- the standard map, with a sign built in
  obtain ⟨σ, hσt, hσf⟩ : ∃ σ : Bool → ℝ, σ true = 1 ∧ σ false = -1 :=
    ⟨fun b => cond b 1 (-1), rfl, rfl⟩
  have hσ : ∀ b, σ b * σ b = 1 := fun b => by cases b <;> simp [hσt, hσf]
  set st : Bool → ℂ → EuclideanSpace ℝ (Fin 3) := fun b u =>
    (1 + ‖u‖ ^ 2)⁻¹ • !₂[σ b * (1 - ‖u‖ ^ 2), 2 * u.re, σ b * (2 * u.im)] with hst
  have hpos : ∀ u : ℂ, (0 : ℝ) < 1 + ‖u‖ ^ 2 := fun u => by positivity
  have hsq : ∀ u : ℂ, ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := fun u => by
    rw [Complex.sq_norm, normSq_apply]
  have hnorm : ∀ b u, L (st b u) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun b u => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← pow_left_inj₀ (norm_nonneg _)
      zero_le_one two_ne_zero, hst, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    have := hpos u
    simp only [Real.norm_eq_abs, sq_abs, one_pow]
    simp
    field_simp
    rw [hsq u]
    linear_combination ((1 - (u.re * u.re + u.im * u.im)) ^ 2 + 4 * u.im ^ 2) * hσ b
  set S : Bool → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun b u => ⟨_, hnorm b u⟩ with hS
  -- each has a smooth left inverse
  set back : Bool → EuclideanSpace ℝ (Fin 3) → ℂ := fun b x =>
    (((1 + σ b * L.symm x 0)⁻¹ : ℝ) : ℂ) * ((L.symm x 1 : ℂ) + ((σ b * L.symm x 2 : ℝ) : ℂ) * I)
    with hback
  have hval : ∀ b u, L.symm (S b u : EuclideanSpace ℝ (Fin 3)) = st b u := fun b u =>
    L.symm_apply_apply _
  have hden : ∀ b u, 1 + σ b * (L.symm (S b u)) 0 = 2 / (1 + ‖u‖ ^ 2) := by
    intro b u
    have := hpos u
    rw [hval, hst]
    simp
    field_simp
    linear_combination (1 - ‖u‖ ^ 2) * hσ b
  have hleft : ∀ b u, back b (S b u) = u := fun b u => by
    simp only [hback]
    rw [hden, hval, hst]
    have := hpos u
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, inv_div] <;> simp <;> field_simp
    linear_combination u.im * hσ b
  have hsm : ∀ b, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (S b) := fun b => by
    refine ContMDiff.codRestrict_sphere (f := fun u => L (st b u)) ?_ _
    refine (L.toContinuousLinearEquiv.contDiff.comp ?_).contMDiff
    refine ((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun u => (hpos u).ne').smul ?_
    refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun i => ?_)
    fin_cases i <;> simp
    · exact contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
    · exact contDiff_const.mul reCLM.contDiff
    · exact contDiff_const.mul (contDiff_const.mul imCLM.contDiff)
  have himm : ∀ b u, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (S b) u) := by
    intro b u
    have hb : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) (back b) (S b u) := by
      refine DifferentiableAt.mdifferentiableAt ?_
      have hc : ∀ i : Fin 3, Differentiable ℝ fun x => L.symm x i := fun i =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          L.symm.toContinuousLinearEquiv.toContinuousLinearMap).differentiable
      refine DifferentiableAt.fun_mul (ofRealCLM.differentiableAt.comp _
        (DifferentiableAt.fun_inv (((hc 0 _).const_mul _).const_add _) ?_))
        ((ofRealCLM.differentiableAt.comp _ (hc 1 _)).fun_add
          ((ofRealCLM.differentiableAt.comp _ ((hc 2 _).const_mul _)).mul_const _))
      rw [hden]
      have := hpos u
      positivity
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (S b) u := (hsm b).mdifferentiableAt (by simp)
    have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) (S b u) :=
      contMDiff_coe_sphere.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    intro v w hvw
    have hid : back b ∘ (Subtype.val ∘ S b) = id := funext fun u => hleft b u
    have hchain := (mfderiv_comp u hb (hcoe.comp u hd)).symm
    rw [hid, mfderiv_id, mfderiv_comp u hcoe hd] at hchain
    have h1 := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) hchain
    have h2 := congrArg (fun A : ℂ →L[ℝ] ℂ => A w) hchain
    exact h1.symm.trans ((congrArg _ (congrArg _ hvw)).trans h2)
  refine ⟨S true, S false, Subtype.ext ?_, fun u v h => ?_, fun u hu => Subtype.ext ?_, ?_, ?_⟩
  · show L (st true 0) = p
    rw [← hL]
    congr 1
    ext i
    fin_cases i <;> simp [hst, hσt]
  · rw [← hleft true u, h, hleft]
  · show L (st false u) = L (st true u⁻¹)
    congr 1
    have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have := hpos u
    ext i
    fin_cases i <;> simp [hst, hσt, hσf, norm_inv, Complex.inv_re, Complex.inv_im,
      ← Complex.sq_norm] <;> field_simp <;> ring
  · intro h
    have h1 := congrArg (fun a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      L.symm (a : EuclideanSpace ℝ (Fin 3)) 0) h
    simp [hS, hst, hσf, ← hL] at h1
    norm_num at h1
  · rintro f (rfl | rfl) <;> exact ⟨hsm _, himm _⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

/-- **A thickened sphere read in two planes.** -/
theorem exists_spherePlanes
    {G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M}
    (hG : ContMDiff ((𝓡 2).prod (𝓡 2)) J ∞ G)
    (hbij : ∀ a, Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) J G (a, 0)))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K K' : ℂ × ℂ → M, ∃ φ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      φ 0 = p ∧ Injective φ ∧
      (ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ ∧ Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ 0)) ∧
      (∀ u, K (u, 0) = G (φ u, 0)) ∧ (∃ q, q ≠ p ∧ K' (0, 0) = G (q, 0)) ∧
      (∀ u w, u ≠ 0 → K' (u, w) = K (u⁻¹, w)) ∧
      (∀ u, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ K (u, 0)) ∧
      ∀ u, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ K' (u, 0) := by
  obtain ⟨φ, ψ, h0, hinj, hinv, hψ0, hall⟩ := exists_stereoDiscs p
  set π : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have key : ∀ f ∈ ({φ, ψ} : Set (ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), ∀ u,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (fun q : ℂ × ℂ => G (f q.1, π q.2)) (u, 0) := by
    intro f hf u
    obtain ⟨hfs, hfi⟩ := hall f hf
    have h₁ : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡 2) ∞ fun q : ℂ × ℂ => f q.1 :=
      hfs.comp contDiff_fst.contMDiff
    have h₂ : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡 2) ∞ fun q : ℂ × ℂ => π q.2 :=
      (π.contDiff.comp contDiff_snd).contMDiff
    have hP := h₁.prodMk h₂
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall (hG.comp hP)) ?_
    rw [show (fun q : ℂ × ℂ => G (f q.1, π q.2)) = G ∘ fun q : ℂ × ℂ => (f q.1, π q.2) from rfl,
      mfderiv_comp (u, (0 : ℂ)) (hG.mdifferentiableAt (by simp))
        (hP.mdifferentiableAt (by simp))]
    rw [ContinuousLinearMap.coe_comp]
    refine Bijective.comp (g := (mfderiv ((𝓡 2).prod (𝓡 2)) J G (f u, π 0) : _ → _))
      (by rw [map_zero]; exact hbij (f u)) ?_
    have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) f u := hfs.mdifferentiableAt (by simp)
    have hfb : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f u) :=
      ⟨hfi u, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f u).toLinearMap) (by simp)).1 (hfi u)⟩
    rw [mfderiv_prodMk (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp)),
      show (fun q : ℂ × ℂ => f q.1) = f ∘ Prod.fst from rfl,
      mfderiv_comp (u, (0 : ℂ)) hfd (differentiable_fst _).mdifferentiableAt,
      mfderiv_eq_fderiv, fderiv_fst, mfderiv_eq_fderiv,
      show (fun q : ℂ × ℂ => π q.2) = π ∘ Prod.snd from rfl,
      fderiv_comp (u, (0 : ℂ)) π.differentiableAt differentiableAt_snd, π.fderiv, fderiv_snd]
    exact hfb.prodMap π.bijective
  refine ⟨fun q => G (φ q.1, π q.2), fun q => G (ψ q.1, π q.2), φ, h0, hinj,
    ⟨(hall φ (by simp)).1, (hall φ (by simp)).2 0⟩, fun u => by simp,
    ⟨ψ 0, hψ0, by simp⟩, fun u w hu => by simp [hinv u hu], fun u => key φ (by simp) u,
    fun u => key ψ (by simp) u⟩

end DiscEmbedding
