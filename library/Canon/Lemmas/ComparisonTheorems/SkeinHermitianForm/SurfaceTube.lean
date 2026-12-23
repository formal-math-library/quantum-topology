/-
Links on a Heegaard surface of the 3-sphere: their tubes and linking numbers.
-/
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Lemmas.Manifold.BicollarMap
import Canon.Lemmas.FurtherNotions.QuantumAction.ClosedSurface
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.LinkingDegree
import Canon.Lemmas.Surface.BandAnnulus

/-!
# Links on a Heegaard surface

A link of an oriented surface has disjoint annuli about its components.  On the Heegaard surface of
a splitting of the 3-sphere, thickened by the collar, they are a tube of the link whose parallels
lie on the surface.

## Main statements

* `ComparisonTheorems.SkeinHermitianForm.exists_disjoint_bands`: disjoint annuli about the components.
* `ComparisonTheorems.SkeinHermitianForm.exists_tube_of_link`: the tube of a link on the Heegaard surface.
* `ComparisonTheorems.SkeinHermitianForm.exists_link_of_range_subset`,
  `ComparisonTheorems.SkeinHermitianForm.exists_isBandFamily_of_range_subset`: links and bands of the
  3-sphere on the Heegaard surface are links and bands of the surface.
* `ComparisonTheorems.SkeinHermitianForm.sphereLinkingNumber_eq_zero_of_lower`: a curve on the Heegaard
  surface does not link a disjoint curve on it that bounds a disc in the first handlebody.
-/

open scoped Manifold ContDiff
open Metric Set WRT

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

omit [T2Space F] in
/-- Disjoint annuli on the Heegaard surface, thickened by the collar, are a tube of their cores. -/
theorem exists_tube_of_annuli (s : HeegaardSplitting oF g) {n : ℕ} (α : Fin n → ℝ × ℝ → F)
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J ∞ (α i))
    (hp : ∀ i t x, α i (t + 2 * Real.pi, x) = α i (t, x))
    (hd : ∀ i q, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J (α i) q))
    (hi : ∀ i j t t' x x', α i (t, x) = α j (t', x') →
      i = j ∧ x = x' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi)) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube L),
      ∀ i t w, T i (t, w) = s.bicollar (α i (t, w.re), w.im) := by
  have hb : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ s.bicollar := s.isLocalDiffeomorph.contMDiff
  let T : Fin n → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun i q =>
    s.bicollar (α i (q.1, q.2.re), q.2.im)
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℂ => (q.1, q.2.re) :=
    contMDiff_fst.prodMk (Complex.reCLM.contMDiff.comp contMDiff_snd)
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℂ => q.2.im :=
    Complex.imCLM.contMDiff.comp contMDiff_snd
  have hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (J.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℂ => (α i (q.1, q.2.re), q.2.im) := fun i => ((hs i).comp hu).prodMk hv
  have hT : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) := fun i => hb.comp (hG i)
  have hTi : ∀ i q, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q) := by
    intro i q
    have h1 : Function.Injective (mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) s.bicollar
        (α i (q.1, q.2.re), q.2.im)) :=
      ((s.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective
    have h2 : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (J.prod 𝓘(ℝ, ℝ))
        (fun q : ℝ × ℂ => (α i (q.1, q.2.re), q.2.im)) q) := by
      have e1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J
          (fun q : ℝ × ℂ => α i (q.1, q.2.re)) q :=
        (((hs i).comp hu) q).mdifferentiableAt (by simp)
      have e2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ)
          (fun q : ℝ × ℂ => q.2.im) q := (hv q).mdifferentiableAt (by simp)
      have e3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J (fun q : ℝ × ℂ => α i (q.1, q.2.re)) q =
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J (α i) (q.1, q.2.re)).comp
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
              (fun q : ℝ × ℂ => (q.1, q.2.re)) q) :=
        mfderiv_comp (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := J) q
          ((hs i _).mdifferentiableAt (by simp)) ((hu q).mdifferentiableAt (by simp))
      have e4 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (fun q : ℝ × ℂ => (q.1, q.2.re)) q =
          (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) :=
        ((hasMFDerivAt_fst q).prodMk (HasMFDerivAt.comp q
          (Complex.reCLM.hasFDerivAt.hasMFDerivAt) (hasMFDerivAt_snd q))).mfderiv
      have e5 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) (fun q : ℝ × ℂ => q.2.im) q =
          Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) :=
        (HasMFDerivAt.comp q (Complex.imCLM.hasFDerivAt.hasMFDerivAt) (hasMFDerivAt_snd q)).mfderiv
      rw [mfderiv_prodMk e1 e2, e3, e4, e5]
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have k1 : ((a, b.re) : ℝ × ℝ) = (a', b'.re) :=
        hd i (q.1, q.2.re) (congrArg Prod.fst h)
      have k2 : b.im = b'.im := congrArg Prod.snd h
      obtain ⟨k3, k4⟩ := Prod.mk.inj k1
      exact Prod.ext k3 (Complex.ext k4 k2)
    have h3 := mfderiv_comp (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (I' := J.prod 𝓘(ℝ, ℝ)) (I'' := 𝓡 3) q
      ((hb _).mdifferentiableAt (by simp)) ((hG i q).mdifferentiableAt (by simp))
    change Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (s.bicollar ∘ fun q : ℝ × ℂ => (α i (q.1, q.2.re), q.2.im)) q)
    rw [h3]
    exact h1.comp h2
  have hinj : ∀ i j t t' w w', T i (t, w) = T j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
    intro i j t t' w w' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (s.injective h)
    obtain ⟨h3, h4, h5⟩ := hi _ _ _ _ _ _ h1
    exact ⟨h3, Complex.ext h4 h2, h5⟩
  let K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
    { toFun := fun i t => T i (t, 0)
      contMDiff' := fun i => Knot.Tube.contMDiff_comp_curve (hT i) contDiff_id contDiff_const
      periodic' := fun i t => by simp only [T, hp]
      mfderiv_ne_zero' := fun i t => Knot.Tube.mfderiv_comp_ne_zero (hT i) (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hTi i _)
      injective' := fun i j t t' h => ⟨(hinj _ _ _ _ _ _ h).1, (hinj _ _ _ _ _ _ h).2.2⟩ }
  let U : Knot.Tube K :=
    { toFun := T
      contMDiff' := hT
      periodic' := fun i t w => by simp only [T, hp]
      mfderiv_injective' := hTi
      injective' := fun i j t t' w w' h => hinj _ _ _ _ _ _ h
      core' := fun _ _ => rfl }
  exact ⟨K, U, fun _ _ _ => rfl⟩

omit [FiniteDimensional ℝ E₀] [T2Space F] [IsManifold J ∞ F] in
/-- A component of a link of a surface without boundary, run through in the unit of time. -/
theorem isLoop_of_link [BoundarylessManifold J F] {n : ℕ} (K : Knot.Link J F n) (i : Fin n) :
    Skein.KCF.IsLoop J fun t => K i (2 * Real.pi * t) := by
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  let u : ℝ → ℝ := fun t => 2 * Real.pi * t
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ u := (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨(K.contMDiff i).comp hu, fun t => ?_, fun t h0 => K.mfderiv_ne_zero i (u t) ?_,
    fun t t' h => ?_, fun _ => BoundarylessManifold.isInteriorPoint⟩
  · rw [mul_add, mul_one, K.periodic]
  · have hu' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) u t = (2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]
      exact ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_mul (2 * Real.pi)).fderiv
    change mfderiv 𝓘(ℝ, ℝ) J (K i ∘ u) t = 0 at h0
    rw [mfderiv_comp t ((K.contMDiff i).mdifferentiableAt (by simp))
      (hu.mdifferentiableAt (by simp)), hu'] at h0
    let L : ℝ →L[ℝ] E₀ := mfderiv 𝓘(ℝ, ℝ) J (K i) (u t)
    change L.comp ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) = 0 at h0
    rw [ContinuousLinearMap.comp_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left h2
  · obtain ⟨-, k, hk⟩ := K.injective h
    refine ⟨-k, mul_left_cancel₀ h2 ?_⟩
    push_cast
    linear_combination -hk

/-- The components of a link of an oriented surface are the cores of disjoint annuli. -/
theorem exists_disjoint_bands [BoundarylessManifold J F] (hE : Module.finrank ℝ E₀ = 2)
    (o : Manifold.Orientation J F) {n : ℕ} (K : Knot.Link J F n) :
    ∃ τ : Fin n → ℝ × ℝ → F, Skein.IsBandFamily J τ ∧
      ∀ i t, τ i (t, 0) = K i (2 * Real.pi * t) := by
  have hc : ∀ i, IsClosed (range (K i)) := fun i =>
    ((K.periodic i).compact_of_continuous Real.two_pi_pos.ne' (K.contMDiff i).continuous).isClosed
  have key : ∀ k ≤ n, ∃ τ : Fin n → ℝ × ℝ → F, ∀ i : Fin n, (i : ℕ) < k →
      Skein.IsBandFamily J (fun _ : Fin 1 => τ i) ∧ (∀ t, τ i (t, 0) = K i (2 * Real.pi * t)) ∧
      (∀ j, j ≠ i → ∀ s t, |t| ≤ 1 → τ i (s, t) ∉ range (K j)) ∧
      ∀ j : Fin n, (j : ℕ) < i → ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → τ i (s, t) ≠ τ j (s', t') := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun i p => K i p.1, fun i hi => by simp at hi⟩
    | succ k ih =>
      intro hk
      obtain ⟨τ, hτ⟩ := ih (by omega)
      let a : Fin n := ⟨k, hk⟩
      have hak : ∀ i : Fin n, (i : ℕ) < k → i ≠ a := fun i hi h => by simp [h, a] at hi
      let P : Set F := (⋃ j ∈ {j | j ≠ a}, range (K j)) ∪
        ⋃ j ∈ {j : Fin n | (j : ℕ) < k}, Skein.band (fun _ : Fin 1 => τ j) 0
      have hP : IsClosed P := (Set.toFinite _).isClosed_biUnion (fun j _ => hc j) |>.union
        ((Set.toFinite _).isClosed_biUnion fun j hj => ((hτ j hj).1.isCompact_band 0).isClosed)
      obtain ⟨σ, hσ, hσ0, hσP⟩ := Surface.AnnulusExtension.exists_band_of_isLoop hE o
        (isLoop_of_link K a) hP fun t ht => by
          rcases ht with ht | ht
          · obtain ⟨j, hj, t', ht'⟩ := mem_iUnion₂.1 ht
            exact hj (K.injective ht').1
          · obtain ⟨j, hj, ⟨p, q⟩, hq, htj⟩ := mem_iUnion₂.1 ht
            exact (hτ j hj).2.2.1 a (hak j hj).symm p q (abs_le.2 hq.2) ⟨_, htj.symm⟩
      refine ⟨Function.update τ a σ, fun i hi => ?_⟩
      rcases eq_or_ne i a with rfl | hia
      · simp only [Function.update_self]
        refine ⟨hσ, hσ0, fun j hj s t ht h => ?_, fun j hj s t s' t' ht ht' h => ?_⟩
        · exact hσP s t ht (Or.inl (mem_iUnion₂.2 ⟨j, hj, h⟩))
        · rw [Function.update_of_ne (hak j hj)] at h
          exact hσP s t ht
            (Or.inr (mem_iUnion₂.2 ⟨j, hj, (s', t'), ⟨trivial, abs_le.1 ht'⟩, h.symm⟩))
      · have hik : (i : ℕ) < k := by
          have : (i : ℕ) ≠ k := fun h => hia (Fin.ext h)
          omega
        obtain ⟨h1, h2, h3, h4⟩ := hτ i hik
        simp only [Function.update_of_ne hia]
        refine ⟨h1, h2, h3, fun j hj => ?_⟩
        rw [Function.update_of_ne (hak j (by omega))]
        exact h4 j hj
  obtain ⟨τ, hτ⟩ := key n le_rfl
  refine ⟨τ, ⟨fun i => (hτ i i.2).1.1 0, fun i => (hτ i i.2).1.2.1 0,
    fun i => (hτ i i.2).1.2.2.1 0, fun i j s t s' t' ht ht' h => ?_,
    fun i => (hτ i i.2).1.2.2.2.2 0⟩, fun i => (hτ i i.2).2.1⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h.symm ((hτ j j.2).2.2.2 i hij _ _ _ _ ht' ht)
  · exact ⟨rfl, ((hτ i i.2).1.2.2.2.1 0 0 _ _ _ _ ht ht' h).2⟩
  · exact absurd h ((hτ i i.2).2.2.2 j hij _ _ _ _ ht ht')

/-- **The tube of a link on the Heegaard surface**: a link of the surface, seen in the 3-sphere, has
a tube whose bands lie on the surface. -/
theorem exists_tube_of_link (s : HeegaardSplitting oF g) {n : ℕ} (K : Knot.Link J F n) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube L),
      (∀ i t, L i t = s.bicollar (K i t, 0)) ∧
      ∀ i t, ∀ r : ℝ, T i (t, (r : ℂ)) ∈ range fun x => s.bicollar (x, 0) := by
  obtain ⟨hE, _⟩ := s.finrank_and_boundaryless
  obtain ⟨τ, ⟨hs, hp, hd, hi, -⟩, hc⟩ := exists_disjoint_bands hE oF K
  have hpi := Real.pi_pos
  let φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 / (2 * Real.pi), 2 / Real.pi * Real.arctan q.2)
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_fst.div_const _).prodMk (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))
  have hφ1 : ∀ q, |(φ q).2| ≤ 1 := fun q => by
    have h1 := Real.arctan_lt_pi_div_two q.2
    have h2 := Real.neg_pi_div_two_lt_arctan q.2
    have h3 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
    rw [abs_le, ← h3, ← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left h2.le (by positivity),
      mul_le_mul_of_nonneg_left h1.le (by positivity)⟩
  have hφd : ∀ q, Function.Injective (fderiv ℝ φ q) := fun q => by
    have h1 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi)) (1 / (2 * Real.pi)) q.1 :=
      (hasDerivAt_id _).div_const _
    have h2 := (Real.hasDerivAt_arctan q.2).const_mul (2 / Real.pi)
    have h : HasFDerivAt φ _ q := HasFDerivAt.prodMap q h1.hasFDerivAt h2.hasFDerivAt
    rw [h.fderiv]
    rintro ⟨a, b⟩ ⟨a', b'⟩ e
    have h3 : 1 + q.2 ^ 2 ≠ 0 := by positivity
    simpa [hpi.ne', h3] using e
  have hα : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (τ i ∘ φ) := fun i => (hs i).comp hφ.contMDiff
  have hαd : ∀ i q, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (τ i ∘ φ) q) := fun i q => by
    rw [mfderiv_comp q ((hs i).mdifferentiableAt (by simp))
      (hφ.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hd i _ _ (hφ1 q)).comp (hφd q)
  have hαp : ∀ i t x, (τ i ∘ φ) (t + 2 * Real.pi, x) = (τ i ∘ φ) (t, x) := fun i t x => by
    have : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by field_simp
    simp only [Function.comp_apply, φ, this, hp]
  have hαi : ∀ i j t t' x x', (τ i ∘ φ) (t, x) = (τ j ∘ φ) (t', x') →
      i = j ∧ x = x' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := fun i j t t' x x' h => by
    obtain ⟨h1, h2, k, h3⟩ := hi i j _ _ _ _ (hφ1 (t, x)) (hφ1 (t', x')) h
    refine ⟨h1, Real.arctan_injective (mul_left_cancel₀ (by positivity) h2), -k, ?_⟩
    field_simp at h3
    push_cast
    linarith
  have hαc : ∀ i t, (τ i ∘ φ) (t, 0) = K i t := fun i t => by
    simp [φ, hc, mul_div_cancel₀ t (by positivity : 2 * Real.pi ≠ 0)]
  obtain ⟨L, T, hT⟩ := exists_tube_of_annuli s (fun i => τ i ∘ φ)
    (fun i => by
      have h := hα i
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h) hαp
    (fun i q => by
      have h := hαd i q
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h) hαi
  refine ⟨L, T, fun i t => ?_, fun i t r => ⟨(τ i ∘ φ) (t, r), (hT i t r).symm⟩⟩
  rw [← T.core i t, hT, Complex.zero_re, Complex.zero_im, hαc]

omit [T2Space F] in
/-- A map to the Heegaard surface is smooth if it is smooth as a map to the 3-sphere. -/
theorem contMDiff_of_bicollar (s : HeegaardSplitting oF g) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → F} (hf : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ fun v => s.bicollar (f v, 0)) :
    ContMDiff 𝓘(ℝ, V) J ∞ f := by
  have hfs : ContMDiff 𝓘(ℝ, V) (J.prod 𝓘(ℝ, ℝ)) ∞ fun v => (f v, (0 : ℝ)) := fun v => by
    have hl := s.isLocalDiffeomorph (f v, 0)
    refine (ContMDiffAt.comp (I' := 𝓡 3) v hl.localInverse_contMDiffAt (hf v)).congr_of_eventuallyEq
      ?_
    filter_upwards [hf.continuous.continuousAt.eventually hl.localInverse_eventuallyEq_right]
      with u hu
    exact s.injective hu.symm
  exact contMDiff_fst.comp hfs

/-- A link of the 3-sphere on the Heegaard surface is a link of the surface. -/
theorem exists_link_of_range_subset (s : HeegaardSplitting oF g) {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : ∀ i, range (L i) ⊆ range fun x => s.bicollar (x, 0)) :
    ∃ K : Knot.Link J F n, ∀ i t, s.bicollar (K i t, 0) = L i t := by
  choose x hx using fun i t => h i (mem_range_self t)
  have hxs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (x i) := fun i =>
    contMDiff_of_bicollar s ((L.contMDiff i).congr (hx i))
  have hs : ContMDiff J (𝓡 3) ∞ fun y => s.bicollar (y, 0) :=
    s.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hinj : ∀ y z, s.bicollar (y, 0) = s.bicollar (z, 0) → y = z := fun y z h =>
    congrArg Prod.fst (s.injective h)
  refine ⟨⟨x, hxs', fun i t => hinj _ _ ?_, fun i t h0 => L.mfderiv_ne_zero i t ?_,
    fun i j t t' hij => L.injective ?_⟩, hx⟩
  · exact (hx i _).trans ((L.periodic i t).trans (hx i t).symm)
  · have e : L i = (fun y => s.bicollar (y, 0)) ∘ x i := (funext (hx i)).symm
    rw [e, mfderiv_comp t (hs.mdifferentiableAt (by simp)) ((hxs' i).mdifferentiableAt (by simp)),
      h0]
    exact ContinuousLinearMap.comp_zero _
  · rw [← hx i t, ← hx j t', hij]

omit [T2Space F] in
/-- Bands of the 3-sphere on the Heegaard surface are bands of the surface. -/
theorem exists_isBandFamily_of_range_subset (s : HeegaardSplitting oF g) {n : ℕ}
    {b : Fin n → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hb : Skein.IsBandFamily (𝓡 3) b)
    (h : ∀ i q, b i q ∈ range fun x => s.bicollar (x, 0)) :
    ∃ τ : Fin n → ℝ × ℝ → F, Skein.IsBandFamily J τ ∧ ∀ i q, s.bicollar (τ i q, 0) = b i q := by
  obtain ⟨-, _⟩ := s.finrank_and_boundaryless
  obtain ⟨hb1, hb2, hb3, hb4, -⟩ := hb
  choose τ hτ using h
  have hτ' : ∀ i q, s.bicollar (τ i q, 0) = b i q := hτ
  have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (τ i) := fun i =>
    contMDiff_of_bicollar s ((hb1 i).congr (hτ' i))
  have hι : ContMDiff J (𝓡 3) ∞ fun y => s.bicollar (y, 0) :=
    s.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨τ, ⟨hs, fun i t r => congrArg Prod.fst (s.injective (a₁ := (τ i (t + 1, r), 0))
    (a₂ := (τ i (t, r), 0)) ?_), fun i t r hr => ?_, fun i j t r t' r' hr hr' e =>
      hb4 i j t r t' r' hr hr' (by rw [← hτ', ← hτ', e]),
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩, hτ'⟩
  · rw [hτ', hτ', hb2]
  · have h1 := hb3 i t r hr
    rw [← show (fun y => s.bicollar (y, 0)) ∘ τ i = b i from funext (hτ' i),
      mfderiv_comp _ (hι.mdifferentiableAt (by simp)) ((hs i).mdifferentiableAt (by simp))] at h1
    exact Function.Injective.of_comp h1

omit [T2Space F] in
/-- A curve on the Heegaard surface does not link a disjoint curve on the surface that bounds a
singular disc in the closed first handlebody: the disc is pushed into the open handlebody. -/
theorem sphereLinkingNumber_eq_zero_of_lower (s : HeegaardSplitting oF g) {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {i j : Fin n} (hij : i ≠ j)
    (hi : range (L i) ⊆ range fun x => s.bicollar (x, 0))
    (hj : range (L j) ⊆ range fun x => s.bicollar (x, 0))
    {D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hD : ContinuousOn D (closedBall 0 1))
    (hu : ∀ w ∈ closedBall (0 : ℂ) 1, D w ∉ s.upper) (hDi : InjOn D (sphere 0 1))
    (hDj : D '' sphere 0 1 = range (L j)) : L.sphereLinkingNumber i j = 0 := by
  -- the surface is compact, since its image is closed in the 3-sphere
  have : CompactSpace F := by
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    have hK : IsCompact (((s.lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∪
        s.upper)ᶜ) := (s.lower.isOpen.union s.upper.isOpen).isClosed_compl.isCompact
    rw [← s.image_zero] at hK
    have hb := s.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective s.injective
    have h := (hb.isInducing.isCompact_iff.2 hK).image continuous_fst
    refine ⟨?_⟩
    convert h
    exact Eq.symm (eq_univ_of_forall fun x => ⟨(x, 0), by simp, rfl⟩)
  have : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  -- the curve as a curve on the rim of the disc
  have hex : ∀ t, ∃ w ∈ sphere (0 : ℂ) 1, D w = L j t := fun t => by
    have h : L j t ∈ D '' sphere 0 1 := hDj ▸ mem_range_self t
    exact h
  choose c hc hDc using hex
  have hemb := (((hD.mono sphere_subset_closedBall).domRestrict :
    Continuous ((sphere (0 : ℂ) 1).domRestrict D))).isClosedEmbedding
      fun a b hab => Subtype.ext (hDi a.2 b.2 hab)
  have hcc : Continuous c := continuous_subtype_val.comp (hemb.isEmbedding.continuous_iff.2 (by
    show Continuous fun t => D (c t)
    simp only [hDc]
    exact (L.contMDiff j).continuous) : Continuous fun t => (⟨c t, hc t⟩ : sphere (0 : ℂ) 1))
  have hcp : ∀ t, c (t + 2 * Real.pi) = c t := fun t =>
    hDi (hc _) (hc _) (by rw [hDc, hDc, L.periodic j])
  -- the collar is moved down
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hf0 : f 0 = 1 := f.one_of_mem_closedBall (by simp [f])
  let ψ : ℝ → ℝ → ℝ := fun u x => x - u * f x
  have hψ : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Manifold.bicollarMap s.bicollar (ψ p.1) p.2 :=
    (Manifold.contMDiff_bicollarMap_family s.isLocalDiffeomorph s.injective (ψ := ψ) (a := 1)
      (contDiff_snd.sub (contDiff_fst.mul (f.contDiff.comp contDiff_snd)))
      fun u x hx => by
        have : f x = 0 := f.zero_of_le_dist (by simpa [f] using hx)
        simp [ψ, this]).continuous
  have hsurf : ∀ x, s.bicollar (x, 0) ∉ s.lower ∧ s.bicollar (x, 0) ∉ s.upper := fun x => by
    have h : s.bicollar (x, 0) ∈ ((s.lower : Set _) ∪ s.upper)ᶜ :=
      s.image_zero ▸ ⟨(x, 0), by simp, rfl⟩
    simpa using h
  have hlow : ∀ z ∉ s.upper, Manifold.bicollarMap s.bicollar (ψ 1) z ∈ s.lower := by
    intro z hz
    by_cases hr : z ∈ range s.bicollar
    · obtain ⟨⟨x, t⟩, rfl⟩ := hr
      rw [Manifold.bicollarMap_apply s.injective]
      refine s.mem_lower _ _ ?_
      rcases lt_or_ge 0 t with ht | ht
      · exact absurd (s.mem_upper x t ht) hz
      · rcases ht.lt_or_eq with ht | rfl
        · simp only [ψ]
          linarith [f.nonneg (x := t)]
        · simp [ψ, hf0]
    · rw [Manifold.bicollarMap_of_notMem_range hr]
      by_contra h
      have h' : z ∈ ((s.lower : Set _) ∪ s.upper)ᶜ := by simp [h, hz]
      rw [← s.image_zero] at h'
      exact hr (image_subset_range _ _ h')
  have hoffi : ∀ z ∈ s.lower, z ∉ range (L i) := fun z hz h => by
    obtain ⟨x, rfl⟩ := hi h
    exact (hsurf x).1 hz
  let e : Fin 2 ↪ Fin n := ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have key : (L.sublink e).sphereLinkingNumber 0 1 = 0 := by
    refine SkeinStructure.NullType.sphereLinkingNumber_eq_zero_of_contraction _
      (G := fun p => Manifold.bicollarMap s.bicollar (ψ (min (2 * (p.1 : ℝ)) 1))
        (D ((min 1 (2 - 2 * (p.1 : ℝ)) : ℝ) * c p.2))) ?_ (fun u t => ?_) ?_ (fun t => ?_)
        fun t => ?_
    · refine hψ.comp ((by fun_prop :
        Continuous fun p : unitInterval × ℝ => min (2 * (p.1 : ℝ)) 1).prodMk
        (hD.comp_continuous (by fun_prop) fun p => ?_))
      have h0 : (0 : ℝ) ≤ min 1 (2 - 2 * (p.1 : ℝ)) := le_min zero_le_one (by linarith [p.1.2.2])
      rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.1 (hc _), mul_one,
        Complex.norm_real, Real.norm_of_nonneg h0]
      exact min_le_left _ _
    · simp only [hcp]
    · rintro ⟨u, t⟩
      rcases le_or_gt (u : ℝ) (1 / 2) with h | h
      · obtain ⟨x, hx⟩ := hj (mem_range_self t)
        have hx' : s.bicollar (x, 0) = L j t := hx
        simp only [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - 2 * (u : ℝ)), Complex.ofReal_one,
          one_mul, hDc, ← hx', Manifold.bicollarMap_apply s.injective]
        rcases u.2.1.eq_or_lt with h0 | h0
        · rintro ⟨t', ht'⟩
          rw [← h0] at ht'
          have h1 : L i t' = L j t := by
            rw [← hx']
            refine ht'.trans ?_
            simp [ψ]
          exact hij (L.injective h1).1
        · refine hoffi _ (s.mem_lower _ _ ?_)
          have : (0 : ℝ) < min (2 * (u : ℝ)) 1 := lt_min (by linarith) one_pos
          simp only [ψ, hf0]
          linarith
      · simp only [min_eq_right (by linarith : (1 : ℝ) ≤ 2 * (u : ℝ))]
        refine hoffi _ (hlow _ (hu _ ?_))
        have h0 : (0 : ℝ) ≤ min 1 (2 - 2 * (u : ℝ)) := le_min zero_le_one (by linarith [u.2.2])
        rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.1 (hc _), mul_one,
          Complex.norm_real, Real.norm_of_nonneg h0]
        exact min_le_left _ _
    · have h0 : ψ 0 = id := by
        funext x
        simp [ψ]
      simp only [mul_zero, min_eq_left zero_le_one, sub_zero, min_eq_left one_le_two, h0,
        Manifold.bicollarMap_id s.injective, Complex.ofReal_one, one_mul, hDc, id_eq,
        Set.Icc.coe_zero]
      rfl
    · simp
  exact (L.sphereLinkingNumber_sublink e 0 1).symm.trans key

end ComparisonTheorems.SkeinHermitianForm
