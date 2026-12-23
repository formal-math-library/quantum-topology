/-
Links through the cylinder framed by one field.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughSystems

/-!
# Links through the cylinder

A filling, the cylinder over a surface with banded points and a test are glued.  There is one
field and one set of framed points outside the cylinder such that, for all flat pictures carried
into the windows at the points and all closed bands beside them, the union is swept out by bands
whose link is framed by these points, by the field along the pictures and by the fields of the
closed bands.

## Main results

* `GilmerMasbaum.FramesThrough.exists_pictureLink`: the link of pictures and closed bands.
* `GilmerMasbaum.exists_throughLinks`: the field and the points for all of them.
-/

noncomputable section

open Set Function Filter Module Bundle BordismB Manifold
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BoxAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A field along a piece is one along a piece with the same germ there. -/
theorem IsFieldAlong.of_germ {r f : ℝ × ℝ → M} {σ : ℝ} {W : M → E}
    (h : IsFieldAlong I r σ W) (he : f =ᶠ[𝓝 ((σ, 0) : ℝ × ℝ)] r) : IsFieldAlong I f σ W :=
  h.of_eventuallyEq one_ne_zero one_ne_zero (he.trans (Eventually.of_forall fun q => by simp))

end Canon.Skein.BoxAlgebra

namespace GilmerMasbaum

open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open Canon.Skein.BoxAlgebra (IsFieldAlong IsTransverseField flatPt coreSet isFieldAlong_of_flat)
open _root_.Skein (productEnd seamStrip endGerm)
open _root_.Skein.KRel (coreDom)

variable {S : ExtendedSurface} (P : WRT.BandedPoints S)

/-- A periodic band takes all its values over the unit interval. -/
theorem band_fract {Y : Type*} {f : ℝ × ℝ → Y} (hf : ∀ s t, f (s + 1, t) = f (s, t)) (s : ℝ) :
    f (Int.fract s, 0) = f (s, 0) := by
  have := (show Periodic (fun s => f (s, 0)) 1 from fun s => hf s 0).int_mul ⌊s⌋ (Int.fract s)
  rw [mul_one, Int.fract_add_floor] at this
  exact this.symm

/-- The open strip is a neighbourhood of a point of the middle line. -/
theorem strip_mem_nhds (σ : ℝ) : {q : ℝ × ℝ | |q.2| ≤ 1} ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
  mem_of_superset (prod_mem_nhds univ_mem (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos))
    fun _ hq => abs_le.2 hq.2

/-- An inner point of the strip is off its edges. -/
theorem snd_mem_of_interior {p : ℝ × ℝ} (hp : p ∈ interior pictureRegion) :
    p.2 ∈ Ioo (-24 : ℝ) 24 := by
  rwa [show pictureRegion = Prod.snd ⁻¹' Icc (-24 : ℝ) 24 from rfl,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd, interior_Icc] at hp

/-- **Pictures in the cylinder make framed links** with the points and the field which frame all
tangles through it, and so do closed bands with fields beside them. -/
theorem FramesThrough.exists_pictureLink {P : WRT.BandedPoints S} {θ : Fin P.count → ℝ → ℝ}
    (hθ : ∀ i, IsPictureLevels (θ i) 1) {φ : Fin P.count → Space → (cylinder S.surface).carrier}
    {c c' : Fin P.count → ℕ} {F : WRT.PointFilling (P.recolour c')}
    {t : WRT.PointFilling.Test (P.recolour c)} {WZ : ExtendedBordismB F.1.1 S}
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂) (hg : WZ.IsGluing t.2.1 X g₁ g₂)
    {O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier)}
    {V : X.toBordismB.toOther.carrier → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)}
    (hV : FramesThrough θ φ F t j₁ j₂ g₁ g₂ (X.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂) O V)
    {N M : Fin P.count → ℕ} {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ} {S₀ : Fin P.count → Set (ℝ × ℝ)}
    (hpic : ∀ i, IsFlatPicture (c i) (c' i) (S₀ i) (b i) (a i))
    (hS₀ : ∀ i, ∀ z ∈ S₀ i, |z.2| ≤ 43 / 2 ∨
      z ∈ strandLines (c i) (Icc (-24) (-21)) ∪ strandLines (c' i) (Icc 21 24))
    {k : ℕ} {b₀ : Fin k → ℝ × ℝ → (cylinder S.surface).carrier}
    {W₀ : (cylinder S.surface).carrier → Space} (hb₀ : Skein.IsBandFamily (𝓡∂ (2 + 1)) b₀)
    (hi₀ : ∀ j u t, |t| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ j (u, t)))
    (hW₀ : ∀ j u, IsFieldAlong (𝓡∂ (2 + 1)) (b₀ j) u W₀)
    (hd : ∀ i, Disjoint (Skein.bandSet b₀)
      (pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)))) :
    let Ψ : (cylinder S.surface).carrier → X.toBordismB.toOther.carrier :=
      X.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂
    ∃ L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier,
      WRT.IsSwept X L (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (Skein.bandSet b₀ ∪
        ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)))) ∪
          g₂ '' t.2.2.1) ∧
      L.support = O ∪
        (fun z => (⟨z, V z⟩ :
            TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier)) ''
          (Ψ '' ⋃ i, pictureChart P (θ i) i '' S₀ i) ∪
        tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) Ψ ''
          ((fun x => (⟨x, W₀ x⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder S.surface).carrier)) ''
            coreSet b₀) := by
  classical
  intro Ψ
  have h := hj.1
  have h' := hg.1
  obtain ⟨n', l', b', a', hp', hset', hcore', hb', ha', -, hpr'⟩ :=
    exists_cylinderBands (P := P) hθ c c' hpic hb₀ hi₀ hd
  -- the field of the meridians on their cores
  let V' : X.toBordismB.toOther.carrier →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun z =>
    if hz : ∃ x ∈ coreSet b₀, Ψ x = z then
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) Ψ hz.choose (W₀ hz.choose) else V z
  have hΨi : Injective Ψ := X.toBordismB.toOtherDiffeomorph.injective.comp
    (h'.injective_left.comp h.injective_right)
  have hΨs : ContMDiff (𝓡∂ (2 + 1)) (Canon.collarModel 2) ∞ Ψ :=
    X.toBordismB.toOtherDiffeomorph.contMDiff.comp (h'.contMDiff_left.comp h.contMDiff_right)
  have hV'₀ : ∀ x ∈ coreSet b₀,
      V' (Ψ x) = mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) Ψ x (W₀ x) := by
    intro x hx
    have hex : ∃ y ∈ coreSet b₀, Ψ y = Ψ x := ⟨x, hx, rfl⟩
    exact (dif_pos hex).trans (by rw [hΨi hex.choose_spec.2])
  have hV' : ∀ z, z ∉ Ψ '' coreSet b₀ → V' z = V z := fun z hz =>
    dif_neg fun ⟨x, hx, e⟩ => hz ⟨x, hx, e⟩
  have hKc : IsCompact (coreSet b₀) := by
    have e : coreSet b₀ = ⋃ j, (fun s => b₀ j (s, 0)) '' Icc 0 1 := by
      ext x
      simp only [coreSet, mem_ofPred_eq, mem_iUnion, mem_image]
      exact ⟨fun ⟨j, s, hs⟩ => ⟨j, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        (band_fract (hb₀.2.1 j) s).trans hs⟩, fun ⟨j, s, _, hs⟩ => ⟨j, s, hs⟩⟩
    rw [e]
    exact isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn
      ((hb₀.1 j).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hz0 : |(0 : ℝ)| ≤ 1 := by simp
  have hΨinj : ∀ w, Injective (mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) Ψ w) := fun w =>
    injective_mfderiv_comp (g := X.toBordismB.toOtherDiffeomorph) (f := g₁ ∘ j₂)
      ((X.toBordismB.toOtherDiffeomorph.contMDiff _).mdifferentiableAt (by simp))
      (((h'.contMDiff_left.comp h.contMDiff_right) _).mdifferentiableAt (by simp))
      (X.toBordismB.injective_mfderiv_toOtherDiffeomorph _)
      (injective_mfderiv_comp ((h'.contMDiff_left _).mdifferentiableAt (by simp))
        ((h.contMDiff_right _).mdifferentiableAt (by simp)) (h'.injective_mfderiv_left _)
        (h.injective_mfderiv_right _))
  have hfr : ∀ i, ∀ z ∈ Skein.bandSet (b i) ∪ Skein.arcSet (a i),
      pictureChart P (θ i) i z ∉ coreSet b₀ := fun i z hz ⟨j, s, e⟩ =>
    (hd i).notMem_of_mem_left ⟨j, s, 0, hz0, e⟩ ⟨z, hz, rfl⟩
  have hpiece : ∀ i {f : ℝ × ℝ → ℝ × ℝ} {σ : ℝ}, f (σ, 0) ∈ S₀ i →
      f (σ, 0) ∈ Skein.bandSet (b i) ∪ Skein.arcSet (a i) → (f (σ, 0)).2 ∈ Ioo (-24 : ℝ) 24 →
      ContDiffAt ℝ ∞ f (σ, 0) → Injective (fderiv ℝ f (σ, 0)) →
      IsFieldAlong (Canon.collarModel 2)
        (fun q => Ψ (pictureChart P (θ i) i (f q))) σ V' := by
    intro i f σ hS hmem hv hf hfi
    obtain ⟨u1, u2⟩ := abs_lt.1 ((hpic i).over_interval _ hmem)
    have hr := hV.flat i (f := f) (σ := σ) ⟨by linarith, by linarith⟩ hv (hS₀ i _ hS) hf hfi
    have hcont : ContinuousAt (fun s : ℝ => Ψ (pictureChart P (θ i) i (f (s, 0)))) σ :=
      ContinuousAt.comp (g := fun q => Ψ (pictureChart P (θ i) i (f q)))
        hr.piece_smooth.continuousAt ((continuous_id.prodMk continuous_const).continuousAt)
    have hcl : (Ψ '' coreSet b₀)ᶜ ∈ 𝓝 (Ψ (pictureChart P (θ i) i (f (σ, 0)))) :=
      (hKc.image hΨs.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨x, hx, e⟩ => hfr i _ hmem (hΨi e ▸ hx)
    exact hr.congr (mem_of_superset (hcont.preimage_mem_nhds hcl) fun s hs => hV' _ hs)
  have hbf : ∀ j σ, IsFieldAlong (Canon.collarModel 2) (fun q => Ψ (b' j q)) σ V' := fun j σ => by
    rcases hb' j with ⟨j₀, hj₀⟩ | ⟨i, j₀, hj₀⟩
    · refine ((hW₀ j₀ σ).map (f := Ψ) hΨs (hΨinj _) (W' := V')
        (Eventually.of_forall fun s => hV'₀ _ ⟨j₀, s, rfl⟩)).of_germ ?_
      filter_upwards [strip_mem_nhds σ] with q hq
      exact congrArg Ψ (hj₀ q.1 q.2 hq)
    · refine (hpiece i (f := b i j₀) (σ := σ) ((hpic i).core_eq.le (Or.inl ⟨j₀, σ, rfl⟩))
        (Or.inl ⟨j₀, σ, 0, hz0, rfl⟩) ?_ ((hpic i).param.1.1 j₀).contMDiffAt.contDiffAt
        (by rw [← mfderiv_eq_fderiv]; exact (hpic i).param.1.2.2.1 j₀ σ 0 hz0)).of_germ ?_
      · exact snd_mem_of_interior ((hpic i).param.2.1 j₀ σ 0 hz0)
      · filter_upwards [strip_mem_nhds σ] with q hq
        exact congrArg Ψ (hj₀ q.1 q.2 hq)
  have haf : ∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1,
      IsFieldAlong (Canon.collarModel 2) (fun q => Ψ (a' j q)) σ V' := fun j σ hσ => by
    obtain ⟨i, j₀, hj₀⟩ := ha' j
    have hrect : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hσ.1 hσ.2) (Icc_mem_nhds (by norm_num) (by norm_num))
    have hσI : ((σ, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := mem_of_mem_nhds hrect
    obtain ⟨hreg, hbd⟩ := (hpic i).param.2.2.2.2.2.2.1 j₀ _ hσI
    refine (hpiece i (f := a i j₀) (σ := σ)
      ((hpic i).core_eq.le (Or.inr ⟨j₀, σ, ⟨hσ.1.le, hσ.2.le⟩, rfl⟩))
      (Or.inr ⟨j₀, σ, 0, hσ.1.le, hσ.2.le, hz0, rfl⟩) ?_
      (((hpic i).param.2.2.1 j₀).contMDiffAt hrect).contDiffAt ?_).of_germ ?_
    · refine ⟨lt_of_le_of_ne hreg.1 fun e => ?_, lt_of_le_of_ne hreg.2 fun e => ?_⟩
      · rcases hbd.1 ((mem_regionBoundary_pictureRegion_iff _).2 (Or.inl e.symm)) with e' | e'
        · exact hσ.1.ne' e'
        · exact hσ.2.ne e'
      · rcases hbd.1 ((mem_regionBoundary_pictureRegion_iff _).2 (Or.inr e)) with e' | e'
        · exact hσ.1.ne' e'
        · exact hσ.2.ne e'
    · rw [← mfderiv_eq_fderiv, ← mfderivWithin_of_mem_nhds hrect]
      exact (hpic i).param.2.2.2.1 j₀ _ hσI
    · filter_upwards [hrect] with q hq
      exact congrArg Ψ (hj₀ q hq)
  obtain ⟨L, hL, hLs⟩ := hV.exists_link ⟨hp', hpr'⟩ (V' := V') hKc
    (by rintro _ ⟨j, s, rfl⟩; exact hi₀ j s 0 hz0) hV' hbf haf
  refine ⟨L, by rwa [hset'] at hL, hLs.trans ?_⟩
  rw [show middleLines b' a' = _ from hcore',
    show (range fun p : Fin k × ℝ => b₀ p.1 (p.2, 0)) = coreSet b₀ by ext x; simp [coreSet],
    union_comm (coreSet b₀), image_union, image_union, ← union_assoc]
  refine congrArg₂ _ (congrArg _ (image_congr ?_)) ?_
  · rintro _ ⟨_, hu, rfl⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hu
    refine congrArg (TotalSpace.mk _) (hV' _ fun ⟨y, hy, e⟩ => hfr i z ?_ (hΨi e ▸ hy))
    rcases (hpic i).core_eq.ge hz with ⟨j, s, rfl⟩ | ⟨j, s, hs, rfl⟩
    · exact Or.inl ⟨j, s, 0, hz0, rfl⟩
    · exact Or.inr ⟨j, s, 0, hs.1, hs.2, hz0, rfl⟩
  · rw [image_image, image_image]
    exact image_congr fun x hx => congrArg (TotalSpace.mk _) (hV'₀ x hx)

/-- **Links through the cylinder framed by one field.** -/
theorem exists_throughLinks {θ : Fin P.count → ℝ → ℝ} (hθ : ∀ i, IsPictureLevels (θ i) 1)
    {φ : Fin P.count → Space → (cylinder S.surface).carrier}
    (hφ : ∀ i, IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ φ i))
    (hφd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hφI : ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (φ i p))
    (hflat : ∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
      φ i (flatPt z) = pictureChart P (θ i) i z)
    (c c' : Fin P.count → ℕ) (F : WRT.PointFilling (P.recolour c'))
    (t : WRT.PointFilling.Test (P.recolour c)) (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂) (hg : WZ.IsGluing t.2.1 X g₁ g₂) :
    let Ψ : (cylinder S.surface).carrier → X.toBordismB.toOther.carrier :=
      X.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂
    ∃ (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
      (V : X.toBordismB.toOther.carrier → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      (∀ z ∈ TotalSpace.proj '' O, ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → z ≠ Ψ w) ∧
      (∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2),
        V (Ψ (φ i (flatPt z))) =
          mfderiv (𝓡 3) (Canon.collarModel 2) (Ψ ∘ φ i) (flatPt z) Canon.Skein.vertical) ∧
      ∀ {N M : Fin P.count → ℕ} {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ}
        {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ} {S₀ : Fin P.count → Set (ℝ × ℝ)},
        (∀ i, IsFlatPicture (c i) (c' i) (S₀ i) (b i) (a i)) →
        (∀ i, ∀ z ∈ S₀ i, |z.2| ≤ 43 / 2 ∨
          z ∈ strandLines (c i) (Icc (-24) (-21)) ∪ strandLines (c' i) (Icc 21 24)) →
      ∀ {k : ℕ} {b₀ : Fin k → ℝ × ℝ → (cylinder S.surface).carrier}
        {W₀ : (cylinder S.surface).carrier → Space},
        Skein.IsBandFamily (𝓡∂ (2 + 1)) b₀ →
        (∀ j u t, |t| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ j (u, t))) →
        (∀ j u, IsFieldAlong (𝓡∂ (2 + 1)) (b₀ j) u W₀) →
        (∀ i, Disjoint (Skein.bandSet b₀)
          (pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)))) →
        ∃ L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier,
          WRT.IsSwept X L (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (Skein.bandSet b₀ ∪
            ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)))) ∪
              g₂ '' t.2.2.1) ∧
          L.support = O ∪
            (fun z => (⟨z, V z⟩ :
                TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier)) ''
              (Ψ '' ⋃ i, pictureChart P (θ i) i '' S₀ i) ∪
            tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) Ψ ''
              ((fun x => (⟨x, W₀ x⟩ : TangentBundle (𝓡∂ (2 + 1)) (cylinder S.surface).carrier)) ''
                coreSet b₀) := by
  intro Ψ
  obtain ⟨O, V, hV⟩ := exists_framesThrough P hθ hφ hφd hφI hflat c c' F t WZ hj hg
  exact ⟨O, V, hV.outside, hV.upright, fun hpic hS₀ _ _ _ hb₀ hi₀ hW₀ hd =>
    hV.exists_pictureLink hθ hj hg hpic hS₀ hb₀ hi₀ hW₀ hd⟩

end GilmerMasbaum

end
