/-
Two charts with one plane part differ by a diffeomorphism.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.ImplantIsotopy
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation.Euclidean
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Germs along compact subsets of the plane

Two oriented parametrisations which agree on a compact subset of the plane `x₁ = 0`, the closure
of its interior in the plane, agree near it after a diffeomorphism of the manifold supported near
its image: read in the first, the second fixes the subset and its tangent planes and is moved to
the identity along straight segments.

## Main results

* `FieldTheoryResults.Orbifold.exists_diffeomorph_germ_eq_of_plane`: the diffeomorphism.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A linear map which fixes the plane `v₁ = 0` has its diagonal entry off it as determinant. -/
theorem det_of_fixes_plane (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), v 1 = 0 → L v = v) :
    LinearMap.det L = L (EuclideanSpace.single 1 1) 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, h (EuclideanSpace.single 0 1) (by simp),
    h (EuclideanSpace.single 2 1) (by simp)]

/-- Such a map of positive determinant is joined to the identity by isomorphisms. -/
theorem bijective_segment (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), v 1 = 0 → L v = v)
    (hdet : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))))
        {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Bijective ((1 - s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + s • L) := by
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  rw [det_of_fixes_plane _ h] at hdet
  have hdet' : 0 < L e₁ 1 := hdet
  have key : ∀ v : EuclideanSpace ℝ (Fin 3), L v = v + v 1 • (L e₁ - e₁) := fun v => by
    have h' := h (v - v 1 • e₁) (by simp [e₁])
    rw [map_sub, map_smul] at h'
    linear_combination (norm := module) h'
  have hinj : Injective ((1 - s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + s • L) :=
      by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, key v] at hv
    have h1 := congrArg (fun w : (EuclideanSpace ℝ (Fin 3)) => w 1) hv
    simp [e₁] at h1
    have hv1 : v 1 = 0 := by
      have hne : 1 - s + s * L e₁ 1 ≠ 0 := by
        rcases hs.1.eq_or_lt with rfl | h0
        · norm_num
        · nlinarith [mul_pos h0 hdet', hs.2]
      refine (mul_eq_zero.1 ?_).resolve_right hne
      simp only [e₁] at *
      linear_combination h1
    simpa [hv1, ← add_smul] using hv
  exact ⟨hinj, LinearMap.surjective_of_injective
    (f := (((1 - s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + s • L : EuclideanSpace ℝ
        (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin 3)))) hinj⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Two parametrisations with one plane part.**  If they agree on a compact subset of the plane
that is the closure of its interior in the plane, then near it a diffeomorphism supported near
its image, which preserves the orientation, carries the one to the other. -/
theorem exists_diffeomorph_germ_eq_of_plane (o : Manifold.Orientation I M)
    {e e' : EuclideanSpace ℝ (Fin 3) → M}
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) {S : Set (EuclideanSpace ℝ (Fin 3))}
        (hS : IsCompact S) (hSV : S ⊆ V)
    (hS1 : ∀ x ∈ S, x 1 = 0)
    (hS2 : S ⊆ closure {x ∈ S | ∀ᶠ y in 𝓝 x, y 1 = 0 → y ∈ S}) (hinj : InjOn e V)
    (he : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) I ∞ e x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o e x)
    (he' : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) I ∞ e' x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o e' x)
    (heq : ∀ x ∈ S, e' x = e x) {N : Set M} (hN : IsOpen N) (hSN : e '' S ⊆ N) :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ M, o.Preserves o Φ ∧
      (∃ C, IsCompact C ∧ C ⊆ N ∧ ∀ x ∉ C, Φ x = x) ∧ ∀ᶠ x in 𝓝ˢ S, Φ (e x) = e' x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hec : ContinuousOn e V := fun x hx =>
    (he x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  have he'c : ContinuousOn e' V := fun x hx =>
    (he' x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  have heV : IsOpen (e '' V) := isOpen_iff_mem_nhds.2 fun y ⟨x, hx, hy⟩ => by
    rw [← hy]
    obtain ⟨Ψ, hxΨ, hΨ⟩ := (he x hx).1
    refine mem_of_superset ((Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hV.inter Ψ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨hx, hxΨ⟩, (hΨ hxΨ).symm⟩) ?_
    rintro _ ⟨z, ⟨hz, hzΨ⟩, rfl⟩
    exact ⟨z, hz, hΨ hzΨ⟩
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := invFunOn e V ∘ e' with hg
  set W : Set (EuclideanSpace ℝ (Fin 3)) := V ∩ e' ⁻¹' (e '' V) with hWdef
  have hW : IsOpen W := he'c.isOpen_inter_preimage hV heV
  have hSW : S ⊆ W := fun x hx =>
    ⟨hSV hx, ⟨x, hSV hx, (heq x hx).symm⟩⟩
  have hfix : ∀ y ∈ S, g y = y := fun y hy => by
    show invFunOn e V (e' y) = y
    rw [heq y hy]
    exact hinj.leftInvOn_invFunOn (hSV hy)
  have hgmem : ∀ y ∈ W, g y ∈ V ∧ e (g y) = e' y := fun y hy =>
    ⟨invFunOn_mem hy.2, invFunOn_eq hy.2⟩
  have hinv : ∀ y ∈ W, IsLocalDiffeomorphAt I (𝓡 3) ∞ (invFunOn e V) (e' y) := fun y hy => by
    rw [← (hgmem y hy).2]
    exact Manifold.isLocalDiffeomorphAt_invFunOn hV hinj (hgmem y hy).1 (he _ (hgmem y hy).1).1
  have hgd : ∀ y ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y := fun y hy =>
    IsLocalDiffeomorphAt.comp (hf := (he' y hy.1).1) (hg := hinv y hy)
  have hgs : ContDiffOn ℝ ∞ g W := fun y hy =>
    (contMDiffAt_iff_contDiffAt.1 (hgd y hy).contMDiffAt).contDiffWithinAt
  -- the differentials on the plane
  have hplane : ∀ y ∈ S, ∀ v : EuclideanSpace ℝ (Fin 3), v 1 = 0 → fderiv ℝ g y v = v := fun y hy v
      hv => by
    have hint : ∀ x ∈ {x ∈ S | ∀ᶠ z in 𝓝 x, z 1 = 0 → z ∈ S}, fderiv ℝ g x v = v := by
      rintro x ⟨hx, hev⟩
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have h2 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
        simpa using ((hgs.differentiableOn (by simp)) x (hSW hx)).differentiableAt
          (hW.mem_nhds (hSW hx)) |>.hasFDerivAt
      have hline : ∀ᶠ t in 𝓝 (0 : ℝ), g (x + t • v) = x + t • v := by
        filter_upwards [(show Continuous fun t : ℝ => x + t • v by fun_prop).tendsto' 0 x
          (by simp) hev] with t ht
        exact hfix _ (ht (by simp [hS1 x hx, hv]))
      exact ((h2.comp_hasDerivAt 0 h1).congr_of_eventuallyEq
        (hline.mono fun t ht => ht.symm)).unique h1
    have hc : ContinuousAt (fun x => fderiv ℝ g x v) y :=
      ((hgs.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt
        (hW.mem_nhds (hSW hy))).clm_apply continuousAt_const
    exact tendsto_nhds_unique_of_frequently_eq hc tendsto_const_nhds
      ((mem_closure_iff_frequently.1 (hS2 hy)).mono hint)
  have hdet : ∀ y ∈ S, 0 < LinearMap.det (fderiv ℝ g y : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3))) := fun y hy => by
    obtain ⟨hy', hey⟩ := hgmem y (hSW hy)
    have hid : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (invFunOn e V ∘ e) (g y) :=
      (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        (eventually_of_mem (hV.mem_nhds hy') fun x hx => (hinj.leftInvOn_invFunOn hx).symm)
    have hp : o.PreservesAt (Manifold.Orientation.euclidean 3) (invFunOn e V) (e (g y)) :=
      (he _ hy').2.of_comp_right hid
        (by rw [hey]; exact (hinv y (hSW hy)).mdifferentiableAt (by simp))
        ((he _ hy').1.mdifferentiableAt (by simp))
    rw [hey] at hp
    exact Manifold.Orientation.det_pos_of_preservesAt_euclidean
      (hp.comp (he' y (hSV hy)).2 ((hinv y (hSW hy)).mdifferentiableAt (by simp))
        ((he' y (hSV hy)).1.mdifferentiableAt (by simp)))
  -- the family from the identity
  set f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s y => (1 - s) • y + s • g
      y with hf
  have hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul (hgs.comp contDiff_snd.contDiffOn fun p hp => hp.2))
  have hfK : ∀ s : ℝ, ∀ y ∈ S, f s y = y := fun s y hy => by
    simp only [hf, hfix y hy, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending (V := ∅)
    hS hW hSW hfs (fun y _ => by simp [hf]) (hec.isOpen_inter_preimage hV hN) isOpen_empty
    (fun _ y hy => absurd hy.1 (notMem_empty y))
    (fun s _ y hy z hz h => by rwa [hfK s y hy, hfK s z hz] at h)
    (fun s hs y hy => by
      have hd : HasFDerivAt (f s) ((1 - s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + s
          • fderiv ℝ g y) y :=
        ((hasFDerivAt_id y).const_smul (1 - s)).add
          (((hgs.differentiableOn (by simp) y (hSW hy)).differentiableAt
            (hW.mem_nhds (hSW hy))).hasFDerivAt.const_smul s)
      rw [hd.fderiv]
      exact bijective_segment _ (hplane y hy) (hdet y hy) hs)
    (fun s _ y hy => Or.inl (by rw [hfK s y hy]; exact ⟨hSV hy, hSN ⟨y, hy, rfl⟩⟩))
  obtain ⟨-, h0, -, C, hC, hCO, hCfix⟩ := id hΘ
  obtain ⟨hiso, hiso1⟩ := CompactFamily.exists_isIsotopy hΘ.1 h0 hC (fun s p hp => hCfix s p hp)
    fun s _ => ⟨hΘ.bijective s, hΘ.det_fderiv_pos s⟩
  obtain ⟨Φ, hΦo, hΦout, hΦ⟩ := Manifold.exists_diffeomorph_implantOn o hV
    (fun x hx => (he x hx).1) hinj hiso (hCO.trans inter_subset_left)
  refine ⟨Φ, hΦo, ⟨e '' C, hC.image_of_continuousOn (hec.mono (hCO.trans inter_subset_left)),
    image_subset_iff.2 (hCO.trans inter_subset_right), hΦout⟩, ?_⟩
  filter_upwards [hev, hW.mem_nhdsSet.2 hSW] with x hx hxW
  rw [hΦ x hxW.1]
  show e (Θ (Real.smoothTransition 1) x) = e' x
  rw [hiso1 x, hx 1, hτ1]
  simp only [hf, sub_self, zero_smul, one_smul, zero_add]
  exact (hgmem x hxW).2

end FieldTheoryResults.Orbifold

end
