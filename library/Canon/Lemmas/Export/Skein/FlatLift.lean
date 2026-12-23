/-
Flat framed links over curves of an oriented surface.
-/
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Skein.SurfaceFraming

/-!
# Flat lifts of curves

A framed link of the thickened surface `F × ℝ` whose bands all lie in one level `F × {h}` is
turned upright by a rotation of each band about its centre line, so its skein class is the class
of the system of its centre lines framed vertically.  Disjoint curves of an oriented surface
have such flat lifts at every level.

## Main results

* `Export.exists_flat_framedLink`: flat lifts exist.
* `Export.mk_eq_curveClass_of_flat`: the class of a flat lift is the vertically framed class.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Export

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

omit [IsManifold I ∞ F] in
/-- The bands of a surface, copied into a level, are bands of the thickened surface. -/
theorem isBandFamily_levelCopy {n : ℕ} {b : Fin n → ℝ × ℝ → F} (hb : IsBandFamily I b) (h : ℝ) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i p => (b i p, h) := by
  obtain ⟨hsm, hper, hd, hinj, hint⟩ := hb
  refine ⟨fun i => (hsm i).prodMk contMDiff_const, fun i s t => by simp [hper], fun i s t ht => ?_,
    fun i j s t s' t' ht ht' e => hinj i j s t s' t' ht ht' (congrArg Prod.fst e),
    fun i s t ht => isInteriorPoint_prod_real_iff.2 (hint i s t ht)⟩
  rw [mfderiv_prodMk ((hsm i).mdifferentiable (by simp) _) mdifferentiableAt_const]
  intro v w e
  exact hd i s t ht (congrArg Prod.fst e)

omit [IsManifold I ∞ F] in
/-- **Turning a flat band upright.**  A framed link in one level is isotopic to the vertical
bands over the shadows of its centre lines. -/
theorem exists_bandIsotopic_prod_Icc_of_flat [T2Space F] {C : Set F} {h : ℝ}
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : L.IsFramingOf ((fun y : F => (y, h)) '' C))
    (hflat : (L : Set (F × ℝ)) ⊆ univ ×ˢ {h}) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 ∧ L.BandIsotopic L' := by
  obtain ⟨-, -, n, b, ⟨hsm, hper, hd, hinj, hint⟩, hLb, hK⟩ := hL
  have hk : ∀ i s t, |t| ≤ 1 → (b i (s, t)).2 = h := fun i s t ht => by
    have : b i (s, t) ∈ (L : Set (F × ℝ)) := by rw [hLb]; exact ⟨i, s, t, ht, rfl⟩
    simpa using (hflat this).2
  let G : ℝ → Fin n → ℝ × ℝ → F × ℝ := fun u i p =>
    ((b i (p.1, (1 - u) * p.2)).1, (b i (p.1, (1 - u) * p.2)).2 + (u * p.2 - h * u))
  have hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ 1 → |(1 - u) * t| ≤ 1 := fun u hu t ht => by
    rw [abs_mul, abs_of_nonneg (by linarith [hu.2])]
    exact mul_le_one₀ (by linarith [hu.1]) (abs_nonneg _) ht
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 →
      G u i (s, t) = ((b i (s, (1 - u) * t)).1, h + (u * t - h * u)) := fun u hu i s t ht => by
    simp only [G, hk i s _ (hbound u hu t ht)]
  have hG0 : G 0 = b := by funext i p; simp [G]
  have hjoint : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => G q.1 i q.2 := by
    intro i
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        fun q : ℝ × ℝ × ℝ => b i (q.2.1, (1 - q.1) * q.2.2) :=
      (hsm i).comp ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd))).contMDiff
    exact (contMDiff_fst.comp h1).prodMk ((contMDiff_snd.comp h1).add
      ((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).sub
        (contDiff_const.mul contDiff_fst)).contMDiff)
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (G u) := by
    intro u hu
    refine ⟨fun i => (hjoint i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun i s t => by simp [G, hper], fun i s t ht => ?_, fun i j s t s' t' ht ht' e => ?_,
      fun i s t ht => ?_⟩
    · rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [hG0]; exact hd i s t ht
      -- near `(s, t)` the height is `h + (u * τ - h * u)`
      have hlt : |(1 - u) * t| < 1 := by
        rw [abs_mul, abs_of_nonneg (by linarith [hu.2])]
        nlinarith [abs_nonneg t, hu.2]
      let φ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 - u) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      let g : ℝ × ℝ → F := fun p => (b i p).1
      have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g := contMDiff_fst.comp (hsm i)
      have hloc : G u i =ᶠ[nhds (s, t)]
          fun p => (g (φ p), h + (u * p.2 - h * u)) := by
        have hopen : IsOpen {p : ℝ × ℝ | |(1 - u) * p.2| < 1} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with p hp
        have e2 := hk i p.1 _ hp.le
        simp only [G, g, φ, e2]
        rfl
      rw [hloc.mfderiv_eq]
      have hA : HasFDerivAt (fun p : ℝ × ℝ => h + (u * p.2 - h * u))
          (u • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
        (((hasFDerivAt_snd (p := (s, t))).const_mul u).sub_const (h * u)).const_add h
      have hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ (s, t) :=
        φ.differentiableAt.mdifferentiableAt
      have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g (φ (s, t)) := hg.mdifferentiable (by simp) _
      have hgd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun p => g (φ p)) (s, t) := hgd.comp (s, t) hφ
      rw [mfderiv_prodMk hgd' hA.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hA.fderiv, show (fun p => g (φ p)) = g ∘ φ from rfl,
        mfderiv_comp (s, t) hgd hφ, mfderiv_eq_fderiv, φ.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 : u * v.2 = 0 := congrArg Prod.snd hv
      have hv2 : v.2 = 0 := (mul_eq_zero.1 h2).resolve_left hu0.ne'
      have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I g (φ (s, t)) (φ v) = 0 := congrArg Prod.fst hv
      -- the height of the flat band is constant near the parameter `φ (s, t)`
      have hb0 : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (b i) (φ (s, t)) (φ v) = 0 := by
        have hloc' : b i =ᶠ[nhds (φ (s, t))] fun p => (g p, h) := by
          have hopen : IsOpen {p : ℝ × ℝ | |p.2| < 1} := isOpen_lt (by fun_prop) continuous_const
          filter_upwards [hopen.mem_nhds (show φ (s, t) ∈ {p : ℝ × ℝ | |p.2| < 1} from hlt)]
            with p hp
          exact Prod.ext rfl (hk i p.1 p.2 hp.le)
        rw [hloc'.mfderiv_eq, mfderiv_prodMk hgd mdifferentiableAt_const, mfderiv_const]
        exact Prod.ext h1 rfl
      have hv' : φ v = 0 :=
        (injective_iff_map_eq_zero _).1 (hd i s _ (hbound u hu t ht)) _ hb0
      exact Prod.ext (congrArg Prod.fst hv' :) hv2
    · rw [hval u hu i s t ht, hval u hu j s' t' ht'] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨hij, htt, hk'⟩ := hinj i j s _ s' _ (hbound u hu t ht) (hbound u hu t' ht')
        (Prod.ext e1 (by rw [hk i s _ (hbound u hu t ht), hk j s' _ (hbound u hu t' ht')]))
      refine ⟨hij, ?_, hk'⟩
      nlinarith [e2, htt]
    · rw [hval u hu i s t ht]
      refine isInteriorPoint_prod_real_iff.2 ?_
      exact (isInteriorPoint_prod_real_iff (p := b i (s, (1 - u) * t))).1
        (hint i s _ (hbound u hu t ht))
  have h1 := hfam 1 (right_mem_Icc.2 zero_le_one)
  have := L.isManifold
  refine ⟨⟨bandSet (G 1), n, G 1, h1, rfl⟩, ?_,
    n, G, hjoint, hfam, by rw [hG0]; exact hLb, rfl⟩
  show bandSet (G 1) = _
  ext ⟨y, τ⟩
  simp only [bandSet, mem_ofPred_eq, mem_prod, mem_Icc]
  constructor
  · rintro ⟨i, s, t, ht, e⟩
    rw [hval 1 (right_mem_Icc.2 zero_le_one) i s t ht] at e
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    refine ⟨?_, by rw [abs_le] at ht; simp; exact ht⟩
    have hm : b i (s, 0) ∈ (fun y : F => (y, h)) '' C := by rw [hK]; exact ⟨i, s, rfl⟩
    obtain ⟨z, hz, hze⟩ := hm
    simpa [← hze] using hz
  · rintro ⟨hy, hτ⟩
    have hm : (y, h) ∈ {x | ∃ i s, b i (s, 0) = x} := hK ▸ ⟨y, hy, rfl⟩
    obtain ⟨i, s, e⟩ := hm
    refine ⟨i, s, τ, abs_le.2 hτ, ?_⟩
    rw [hval 1 (right_mem_Icc.2 zero_le_one) i s τ (abs_le.2 hτ)]
    simp [e]

/-- The class of a flat lift of a system of curves is its class with the vertical framing. -/
theorem mk_eq_curveClass_of_flat [FiniteDimensional ℝ E] [T2Space F]
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {C : Set F} {h : ℝ}
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : L.IsFramingOf ((fun y : F => (y, h)) '' C))
    (hflat : (L : Set (F × ℝ)) ⊆ univ ×ˢ {h}) :
    SkeinModule.mk (thickenedOrientation o) R A L = curveClass o R A C := by
  obtain ⟨L', hset, hiso⟩ := exists_bandIsotopic_prod_Icc_of_flat hL hflat
  rw [curveClass_eq_mk_of_coe_eq o R A hset]
  exact SkeinModule.mk_eq_of_isotopic _ R A hiso.isotopic

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Flat lifts exist.**  A smooth multicurve of an oriented surface has a framing inside each
level of the thickened surface. -/
theorem exists_flat_framedLink (o : Manifold.Orientation (𝓡∂ 2) S) {C : Set S}
    (hC : Surface.IsSmoothMulticurve C) (h : ℝ) :
    ∃ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (L : Set (S × ℝ)) ⊆ univ ×ˢ {h} ∧ L.IsFramingOf ((fun y : S => (y, h)) '' C) := by
  obtain ⟨n, c, hc, hd, rfl⟩ := hC
  obtain ⟨b, hb, hbc⟩ := exists_isBandFamily_range_eq o (fun i => (hc i).1) hd
  refine ⟨⟨bandSet fun i p => (b i p, h), n, _, isBandFamily_levelCopy hb h, rfl⟩, ?_,
    inferInstance, inferInstance, n, _, isBandFamily_levelCopy hb h, rfl, ?_⟩
  · rintro x ⟨i, s, t, -, rfl⟩
    exact ⟨trivial, rfl⟩
  ext x
  simp only [mem_image, mem_iUnion, mem_ofPred_eq, ← hbc, mem_range]
  constructor
  · rintro ⟨_, ⟨i, s, rfl⟩, rfl⟩
    exact ⟨i, s, rfl⟩
  · rintro ⟨i, s, rfl⟩
    exact ⟨_, ⟨i, s, rfl⟩, rfl⟩

/-- **The flat multicurve basis.**  One basis of the skein algebra has at each class the class of
every flat lift, at the given level, of every multicurve of the class. -/
theorem exists_basis_flat (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ)
    (h : ℝ) :
    ∃ b : Module.Basis (Surface.SmoothMulticurveClass S) R (SkeinAlgebra o R A),
      ∀ (c : Surface.SmoothMulticurveClass S) (C : Set S), C ∈ c →
        ∀ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
          (L : Set (S × ℝ)) ⊆ univ ×ˢ {h} → L.IsFramingOf ((fun y : S => (y, h)) '' C) →
          b c = SkeinModule.mk (thickenedOrientation o) R A L := by
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  exact ⟨b, fun c C hC L hflat hL => (hb c C hC).trans
    (mk_eq_curveClass_of_flat o R A hL hflat).symm⟩

end Surface

end Export
