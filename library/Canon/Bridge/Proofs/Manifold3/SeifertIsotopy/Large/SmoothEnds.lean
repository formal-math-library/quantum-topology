/-
Standard ends are smooth, and embedded products are smoothed relative to their smooth parts.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.RadialEnds
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternRegion
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular

/-!
# Smooth ends

The standard end of a band is a local diffeomorphism into the open solid torus. An open embedding
of a product into a smooth 3-manifold that is a local diffeomorphism on a closed set becomes one
on a compact set by an isotopy supported near the compact set and off the closed one.

## Main results

* `Manifold3.SeifertIsotopy.isLocalDiffeomorph_radialPoint`
* `Manifold3.SeifertIsotopy.exists_isIsotopicToIdRel_regular_embedding`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A function of the line whose derivative does not vanish is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_deriv_ne_zero {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, deriv h t ≠ 0) : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ h := fun t => by
  refine Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hh.contMDiff.contMDiffOn
    (mem_univ t) ?_
  rw [mfderiv_eq_fderiv]
  have hL : (fderiv ℝ h t : ℝ → ℝ) = fun c => deriv h t * c := funext fun c => by
    rw [show c = c • (1 : ℝ) by simp, map_smul, fderiv_apply_one_eq_deriv]
    simp [mul_comm]
  have hb : Bijective (fderiv ℝ h t : ℝ → ℝ) := hL ▸ (Equiv.mulLeft₀ _ (hd t)).bijective
  exact hb

/-- The standard end of a band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_radialPoint (p : ℤ) {β η : ℝ} (hβ : β ≠ 0) (hη : η ≠ 0) (α : ℝ)
    (a₀ : Circle) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞
      fun q : (Circle × ℝ) × ℝ => radialPoint p (Real.exp (α + β * q.1.2))
        (a₀ * Circle.exp (η * Real.arctan q.2)) (q.1.1 ^ d) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a₀
  have hpow : ∀ n : ℤ, ContMDiff (𝓡 1) (𝓡 1) ∞ fun c : Circle => c ^ n := fun n => by
    cases n with
    | ofNat m => simpa using contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) m
    | negSucc m => simpa using (contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) (m + 1)).inv
  have hcoe : ∀ n : ℤ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun c : Circle => ((c ^ n : Circle) : ℂ) :=
    fun n => by
      have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      exact (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (hpow n)
  have hmul : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ × ℂ => z.1 * z.2 :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  have hdd : ∀ c : Circle, (c ^ d) ^ d = c := fun c => by rcases hd with rfl | rfl <;> simp
  -- the turn of the disc along the circle
  let Sh : (ℂ × Circle) ≃ₘ⟮𝓘(ℝ, ℂ).prod (𝓡 1), 𝓘(ℝ, ℂ).prod (𝓡 1)⟯ (ℂ × Circle) :=
    { toFun := fun x => (x.1 * (((x.2 ^ d) ^ p : Circle) : ℂ), x.2 ^ d)
      invFun := fun x => (x.1 * ((x.2 ^ (-p) : Circle) : ℂ), x.2 ^ d)
      left_inv := fun x => by
        refine Prod.ext ?_ (hdd _)
        dsimp only
        rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
          mul_one]
      right_inv := fun x => by
        refine Prod.ext ?_ (hdd _)
        dsimp only
        rw [hdd, mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Circle.coe_one, mul_one]
      contMDiff_toFun := by
        refine (hmul.comp (contMDiff_fst.prodMk_space ((hcoe (d * p)).comp contMDiff_snd))).prodMk
          ((hpow d).comp contMDiff_snd) |>.congr fun x => ?_
        simp [← zpow_mul]
      contMDiff_invFun := (hmul.comp (contMDiff_fst.prodMk_space ((hcoe (-p)).comp contMDiff_snd))).prodMk
        ((hpow d).comp contMDiff_snd) }
  let R : ((Circle × ℝ) × ℝ) ≃ₘ⟮((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ),
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 1)⟯ ((ℝ × ℝ) × Circle) :=
    { toFun := fun q => ((q.1.2, q.2), q.1.1)
      invFun := fun q => ((q.2, q.1.1), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
        (contMDiff_fst.comp contMDiff_fst)
      contMDiff_invFun := (contMDiff_snd.prodMk (contMDiff_fst.comp contMDiff_fst)).prodMk
        (contMDiff_snd.comp contMDiff_fst) }
  let L : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun w => (w.1 : ℂ) + (w.2 : ℂ) * Complex.I
      invFun := fun z => (z.re, z.im)
      left_inv := fun w => by simp
      right_inv := fun z => Complex.re_add_im z
      contMDiff_toFun := (Complex.ofRealCLM.contMDiff.comp contMDiff_fst).add
        ((hmul.comp ((Complex.ofRealCLM.contMDiff.comp contMDiff_snd).prodMk_space
          (contMDiff_const (c := Complex.I)))))
      contMDiff_invFun := Complex.reCLM.contMDiff.prodMk Complex.imCLM.contMDiff }
  have h1 := isLocalDiffeomorph_of_deriv_ne_zero (h := fun u => α + β * u) (by fun_prop)
    fun t => by simp [hβ]
  have h2 := isLocalDiffeomorph_of_deriv_ne_zero (h := fun r => θ + η * Real.arctan r)
    (contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)) fun t => by
      rw [show deriv (fun r => θ + η * Real.arctan r) t = η * (1 / (1 + t ^ 2)) from
        (((Real.hasDerivAt_arctan t).const_mul η).const_add θ).deriv]
      positivity
  intro q
  have h3 := (((h1 (R q).1.1).prodMap (h2 (R q).1.2)).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
    (L.isLocalDiffeomorph _)).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) (Canon.CompanionTorus.isLocalDiffeomorph_cexp _)
  have h4 := ((R.isLocalDiffeomorph q).comp (K := 𝓘(ℝ, ℂ).prod (𝓡 1)) (P := ℂ × Circle)
    (h3.prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph (R q).2))).comp
    (K := 𝓘(ℝ, ℂ).prod (𝓡 1)) (P := ℂ × Circle) (Sh.isLocalDiffeomorph _)
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  refine Prod.ext ?_ rfl
  show _ = Complex.exp ((↑(α + β * q.1.2) : ℂ) + (↑(θ + η * Real.arctan q.2) : ℂ) * Complex.I) *
    (((q.1.1 ^ d) ^ p : Circle) : ℂ)
  dsimp only [radialPoint]
  rw [Complex.exp_add, ← Circle.exp_add, Complex.ofReal_exp, Circle.coe_mul, Circle.coe_exp]
  exact (mul_assoc _ _ _).symm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace P] [T2Space P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- **Smoothing an embedded product.** An open embedding that is a local diffeomorphism on a
closed set becomes one also on a compact set by an isotopy that keeps in place the closed set and
what is outside the image of a compact neighbourhood. -/
theorem exists_isIsotopicToIdRel_regular_embedding (hdim : Module.finrank ℝ E = 3) {e : P → M}
    (he : IsOpenEmbedding e) {C K U D : Set P} (hC : IsCompact C) (hK : IsClosed K)
    (hKreg : ∀ x ∈ K, IsLocalDiffeomorphAt I (𝓡 3) ∞ e x) (hU : IsOpen U) (hCU : C ⊆ U)
    (hD : IsCompact D) (hUD : U ⊆ D) :
    ∃ T : M ≃ₜ M, Canon.IsIsotopicToIdRel ((e '' D)ᶜ ∪ e '' K) T ∧
      ∀ x ∈ C ∪ K, IsLocalDiffeomorphAt I (𝓡 3) ∞ (T ∘ e) x := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])
  obtain ⟨X, _, _, _, _, ι, hι, hιe, hιr⟩ := Canon.exists_interiorManifold_of_equiv I P L
  have hsurj : Surjective ι := fun x => by
    show x ∈ range ι
    rw [hιr, ModelWithCorners.interior_eq_univ]
    exact mem_univ x
  let V : TopologicalSpace.Opens M := ⟨range (e ∘ ι), (he.comp hιe).isOpen_range⟩
  let f : X ≃ₜ V := (he.comp hιe).isEmbedding.toHomeomorph
  have hval : ∀ y, (f y : M) = e (ι y) := fun y => rfl
  have hreg : ι ⁻¹' K ⊆ Canon.Smoothing.regularSet f := fun y hy =>
    (V.isLocalDiffeomorph_val (f y)).of_comp f.continuous.continuousAt
      (((hι y).comp (K := 𝓡 3) (P := M) (hKreg _ hy)).congr_of_eventuallyEq
        (Eventually.of_forall hval))
  have hcpt : ∀ {A : Set P}, IsCompact A → IsCompact (ι ⁻¹' A) := fun hA =>
    hιe.isInducing.isCompact_preimage' hA fun x _ => hsurj x
  obtain ⟨φ, hφ, -, hφreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f (hcpt hC)
    (hK.preimage hιe.continuous) hreg (hU.preimage hιe.continuous) (preimage_mono hCU)
  obtain ⟨T, hT, hTj, -⟩ := hφ.exists_extend (he.comp hιe) (hcpt hD)
    fun y hy => .inl fun h => hy (hUD h)
  refine ⟨T, hT.mono (union_subset_union ?_ ?_), fun x hx => ?_⟩
  · rw [image_comp]
    exact compl_subset_compl.2 (image_mono (image_preimage_subset _ _))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj x
    exact ⟨y, .inr hx, rfl⟩
  · obtain ⟨y, rfl⟩ := hsurj x
    have hyreg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ.trans f) y := hφreg hx
    exact (hι y).of_comp_right ((hyreg.comp (K := 𝓡 3) (P := M)
      (V.isLocalDiffeomorph_val _)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (hTj z).trans (hval (φ z)).symm))

end Manifold3.SeifertIsotopy
