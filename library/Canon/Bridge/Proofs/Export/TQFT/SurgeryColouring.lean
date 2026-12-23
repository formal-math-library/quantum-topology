/-
The vector of a surgered filling as a coloured vector of the filling.
-/
import Canon.Bridge.Proofs.Export.TQFT.LinkVectors
import Canon.Lemmas.Skein.Stack
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryAxiom

/-!
# Surgery as colouring by the Kirby colour

If a filling is surgered along tubes, the vector of the surgered filling with the image of a link
is, up to `η ^ n κ ^ s`, the combination of the vectors of the filling with the link and the cables
of the bands of the tubes, by the coefficients of the Kirby colour.

## Main results

* `Export.isBandFamily_coreBands`
* `Export.exists_mk_eq_sum_cable_of_isSurgeryAlong`
-/

open scoped Manifold ContDiff Topology Polynomial
open Set Function Filter BordismB Skein Skein.OtherBridge

noncomputable section

namespace Export

variable {p : ℕ} {A : ℂˣ} {S S' : BordismB.ExtendedSurface} [IsEmpty S'.surface.carrier]
  {M M' : ExtendedBordismB S' S} {n : ℕ}
  {τ : Fin n → Circle × ℂ → M.toBordismB.toOther.carrier}
  {σ : Fin n → Circle × ℂ → M'.toBordismB.toOther.carrier}
  {ψ : M.toBordismB.toOther.carrier → M'.toBordismB.toOther.carrier}

/-- The bands across the cores of tubes in the copy of a filling, read in the filling. -/
def coreBands (τ : Fin n → Circle × ℂ → M.toBordismB.toOther.carrier) (j : Fin n) (x : ℝ × ℝ) :
    M.toBordismB.carrier :=
  M.toBordismB.toOtherDiffeomorph.symm (τ j (Canon.Link.tubeCover (x.1, (x.2 : ℂ))))

omit [IsEmpty S'.surface.carrier] in
/-- The bands across the cores of the tubes of a surgery form a family of bands. -/
theorem isBandFamily_coreBands (h : M.toBordismB.toOther.IsSurgeryAlong M'.toBordismB.toOther τ σ ψ) :
    IsBandFamily (𝓡∂ (2 + 1)) (coreBands τ) := by
  have hloc : ∀ (j : Fin n) (z : ℝ × ℂ), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) ∞
      (M.toBordismB.toOtherDiffeomorph.symm ∘ τ j ∘ Canon.Link.tubeCover) z := fun j z =>
    ((Canon.CircleSurgery.isLocalDiffeomorph_tubeCover z).comp _ _
      ((h.gluing.link.tube j).isLocalDiffeomorph _)).comp _ _
      (M.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)
  have hι : ∀ x : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => ((p.1, (p.2 : ℂ)) : ℝ × ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) x := fun x =>
    hasFDerivAt_fst.prodMk (Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_snd)
  refine ⟨fun j x => ((hloc j _).contMDiffAt).comp x
      (contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd)).contMDiff.contMDiffAt,
    fun j s t => ?_, fun j s t _ => ?_, fun i j s t s' t' _ _ hst => ?_, fun j s t _ => ?_⟩
  · refine congrArg (fun z => M.toBordismB.toOtherDiffeomorph.symm (τ j z)) (Prod.ext ?_ rfl)
    show Circle.exp (2 * Real.pi * (s + 1)) = Circle.exp (2 * Real.pi * s)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · have hh := ((hloc j (s, (t : ℂ))).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      ((s, t) : ℝ × ℝ) (hι (s, t)).hasMFDerivAt
    unfold coreBands
    erw [hh.mfderiv]
    intro x y hxy
    have hxy' := ((hloc j (s, (t : ℂ))).mfderivToContinuousLinearEquiv (by simp)).injective hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy'
    exact Prod.ext h1 (Complex.ofReal_injective h2)
  · have hij' := M.toBordismB.toOtherDiffeomorph.symm.injective hst
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (h.gluing.link.disjoint hne) ⟨_, rfl⟩ ⟨_, hij'.symm⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((h.gluing.link.tube i).isOpenEmbedding.injective hij')
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1.symm
    refine ⟨rfl, Complex.ofReal_injective h2, k, ?_⟩
    have h2π : (2 * Real.pi) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2π
    linarith
  · exact ((M.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _).isInteriorPoint_iff
      (by simp)).1 (h.range_subset j (mem_range_self _))

/-- Bands that agree on the strips have the same cables. -/
theorem cable_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] {m : ℕ} {b b' : Fin m → ℝ × ℝ → N}
    (h : ∀ i s t, |t| ≤ 1 → b i (s, t) = b' i (s, t)) (k : Fin m → ℕ) :
    cable I b k = cable I b' k := by
  refine congrArg (FramedLink.ofSet I) (Set.ext fun x => ?_)
  refine exists_congr fun i => exists_congr fun s => exists_congr fun t =>
    and_congr_right fun ht => ?_
  rw [h i s t (parallelStrip_subset _ ht)]

/-- **Surgery along tubes colours their cores by the Kirby colour.** -/
theorem exists_mk_eq_sum_cable_of_isSurgeryAlong (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [ConnectedSpace M.toBordismB.carrier]
    (h : M.toBordismB.toOther.IsSurgeryAlong M'.toBordismB.toOther τ σ ψ) :
    ∃ s : ℤ, ∀ {m : ℕ} (b : Fin m → ℝ × ℝ → M.toBordismB.carrier),
      IsBandFamily (𝓡∂ (2 + 1)) b → Disjoint (bandSet b) (bandSet (coreBands τ)) →
      ∀ L' : FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier,
        (L' : Set M'.toBordismB.carrier) = (fun u => M'.toBordismB.toOtherDiffeomorph.symm
          (ψ (M.toBordismB.toOtherDiffeomorph u))) '' bandSet b →
        WRT.StateSpace.mk p A M' L' =
          (Canon.LinkDiagram.so3Eta p A ^ n * Canon.LinkDiagram.bhmvKappa p A ^ s) •
            ∑ k ∈ Fintype.piFinset fun c => ((Fin.append (fun _ : Fin m => Polynomial.X)
                fun _ : Fin n => Canon.Skein.levelKirbyColour A p) c).support,
              (∏ c, ((Fin.append (fun _ : Fin m => Polynomial.X)
                fun _ : Fin n => Canon.Skein.levelKirbyColour A p) c).coeff (k c)) •
                WRT.StateSpace.mk p A M
                  (cable (𝓡∂ (2 + 1)) (Fin.append b (coreBands τ)) k) := by
  obtain ⟨θ, hθ⟩ := Classical.axiom_of_choice fun W =>
    ((Canon.exists_bhmv_tqft_proved p hp A hA).1 W).exists
  have hinv : ∀ W W' : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty,
      W.IsEquivalent W' → θ W = θ W' := fun _ _ hW => WRT.thetaValue_congr hp hA hθ hW
  have hlin : ∀ B : Canon.ClosedOrientedManifold 3, ConnectedSpace B.carrier →
      ∃ Φ : Canon.SkeinModule B.orientation ℂ A →ₗ[ℂ] ℂ, ∀ (K : Canon.FramedLink (𝓡 3) B.carrier) v,
        B.IsPairValue p A K v → v = Φ (Canon.SkeinModule.mk B.orientation ℂ A K) := fun B _ =>
    (B.exists_pairFunctional hp hA).imp fun _ hΦ => hΦ.1
  let x := fillingWeighted M
  let x' := fillingWeighted M'
  have : ConnectedSpace x.bordism.carrier := inferInstanceAs (ConnectedSpace M.toBordismB.carrier)
  have h' : x.bordism.IsSurgeryAlong x'.bordism τ σ ψ :=
    ⟨h.gluing, h.range_subset, h.range_newTube_subset, fun q => isEmptyElim q, h.comp_outCollar⟩
  -- the interior as a manifold without boundary
  obtain ⟨N, _, _, _, _, o, f, hf, hfe, hfr, hfo⟩ := Canon.exists_interiorModel_of_equiv
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin 3)) (by simp)) x.bordism.orientation
  obtain ⟨w, hw⟩ :=
    (Canon.MorseExample.dense_interior (Canon.collarModel 2) (M := x.bordism.carrier)).nonempty
  obtain ⟨w₀, -⟩ : w ∈ range f := hfr ▸ hw
  have : Nonempty N := ⟨w₀⟩
  have hinvf : ∀ u ∈ range f, _ := fun u hu =>
    Canon.isLocalDiffeomorphAt_and_preservesOrientationAt_invFun hfe.injective hf hfo hu
  have hτr : ∀ i, range (τ i) ⊆ range f := fun i => hfr ▸ h'.range_subset i
  let τM : Fin n → Circle × ℂ → N := fun i => invFun f ∘ τ i
  have hfτ : ∀ i r, f (τM i r) = τ i r := fun i r => invFun_eq (hτr i (mem_range_self r))
  have hτM : Canon.IsFramedLinkTubes o τM := by
    refine ⟨fun i => (h'.gluing.link.tube i).comp_of_range_subset (hτr i)
      (fun u hu v hv huv => ?_) (fun u hu => (hinvf u hu).1) (fun u hu => (hinvf u hu).2),
      fun i j hij => disjoint_left.2 fun z ⟨r, hr⟩ ⟨r', hr'⟩ =>
        disjoint_left.1 (h'.gluing.link.disjoint hij)
          ⟨r, (hfτ i r).symm.trans (congrArg f hr)⟩ ⟨r', (hfτ j r').symm.trans (congrArg f hr')⟩,
      h'.gluing.link.finite⟩
    exact (invFun_eq hu).symm.trans ((congrArg f huv).trans (invFun_eq hv))
  obtain ⟨q, hq⟩ := x.exists_skeinVector hθ hinv hlin
  obtain ⟨s, hs⟩ := Canon.WeightedBordism.exists_vector_withLink_eq_smul hp hA hθ hf.contMDiff
    hfe.injective hfo hτM hfτ h'
  refine ⟨s, fun {m} b₀ hb₀ hd₀ L' hL' => ?_⟩
  -- bands of the link inside the interior of the exterior of the cores
  let Φ := M.toBordismB.toOtherDiffeomorph
  let U : Set M.toBordismB.carrier :=
    Φ ⁻¹' ((Canon.collarModel 2).interior M.toBordismB.toOther.carrier ∩ Canon.coresExterior τ)
  have hU : IsOpen U := (((Canon.collarModel 2).isOpen_interior (n := ∞)
    (M := M.toBordismB.toOther.carrier) (by simp)).inter
      h.gluing.link.isEmbeddedTubeFamily.isOpen_coresExterior).preimage Φ.continuous
  have hstrip : ∀ i s t, |t| ≤ 1 → b₀ i (s, t) ∈ U := fun i s t ht => by
    refine ⟨((Φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
      (hb₀.2.2.2.2 i s t ht), fun hc => ?_⟩
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hc
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    refine disjoint_left.1 hd₀ ⟨i, s, t, ht, rfl⟩ ⟨j, u / (2 * Real.pi), 0, by simp, ?_⟩
    have hz' : τ j (Circle.exp u, 0) = Φ (b₀ i (s, t)) := hz
    show Φ.symm (τ j (Circle.exp (2 * Real.pi * (u / (2 * Real.pi))), ((0 : ℝ) : ℂ))) = b₀ i (s, t)
    rw [mul_div_cancel₀ _ (by positivity), Complex.ofReal_zero, hz', Φ.symm_apply_apply]
  obtain ⟨b, hb, hbU, hbb⟩ := Canon.exists_bandFamily_mem hb₀ hU hstrip
  have hbeq : ∀ i s t, |t| ≤ 1 → b i (s, t) = b₀ i (s, t) := fun i s t ht =>
    (hbb i s t ht).eq_of_nhds
  have hset : bandSet b = bandSet b₀ := by
    ext y
    constructor <;> rintro ⟨i, s, t, ht, rfl⟩
    · exact ⟨i, s, t, ht, (hbeq i s t ht).symm⟩
    · exact ⟨i, s, t, ht, hbeq i s t ht⟩
  rw [← hset] at hd₀ hL'
  -- all bands, in the filling and in its interior model
  have hB : IsBandFamily (𝓡∂ (2 + 1)) (Fin.append b (coreBands τ)) :=
    hb.append (isBandFamily_coreBands h) hd₀
  have hBr : ∀ l y, Φ (Fin.append b (coreBands τ) l y) ∈ range f := by
    refine Fin.addCases (fun i y => ?_) (fun j y => ?_)
    · rw [Fin.append_left, hfr]
      exact (hbU i y).1
    · rw [Fin.append_right]
      exact hτr j ⟨_, (Φ.apply_symm_apply _).symm⟩
  let e : Fin (m + n) → ℝ × ℝ → N := fun l y => invFun f (Φ (Fin.append b (coreBands τ) l y))
  have hfe' : ∀ l y, f (e l y) = Φ (Fin.append b (coreBands τ) l y) := fun l y =>
    invFun_eq (hBr l y)
  have he : IsBandFamily (𝓡 3) e := by
    have hsm : ∀ l, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (e l) := fun l y =>
      ContMDiffAt.comp (g := invFun f) (f := Φ ∘ Fin.append b (coreBands τ) l) y
        (hinvf _ (hBr l y)).1.contMDiffAt (Φ.contMDiff.comp (hB.1 l) y)
    refine ⟨hsm, fun l u t => congrArg (fun y => invFun f (Φ y)) (hB.2.1 l u t),
      fun l u t ht => ?_, fun l l' u t u' t' ht ht' hll => ?_,
      fun l u t _ => BoundarylessManifold.isInteriorPoint⟩
    · have h1 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (Canon.collarModel 2)
          (fun y => Φ (Fin.append b (coreBands τ) l y)) (u, t)) := by
        show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (Canon.collarModel 2)
          (Φ ∘ Fin.append b (coreBands τ) l) (u, t))
        rw [mfderiv_comp _ (Φ.mdifferentiable (by simp) _)
          ((hB.1 l).mdifferentiableAt (by simp))]
        exact (M.toBordismB.injective_mfderiv_toOtherDiffeomorph _).comp (hB.2.2.1 l u t ht)
      rw [← funext (hfe' l)] at h1
      rw [show (fun y => f (e l y)) = f ∘ e l from rfl] at h1
      erw [mfderiv_comp _ (hf.contMDiff.mdifferentiableAt (by simp))
          ((hsm l).mdifferentiableAt (by simp))] at h1
      exact Injective.of_comp h1
    · exact hB.2.2.2.1 l l' u t u' t' ht ht'
        (Φ.injective ((hfe' l _).symm.trans ((congrArg f hll).trans (hfe' l' _))))
  -- the link and the cores in the model
  let eL : Fin m → ℝ × ℝ → N := fun i => e (Fin.castAdd n i)
  let eC : Fin n → ℝ × ℝ → N := fun j => e (Fin.natAdd m j)
  have hsub : ∀ {k : ℕ} (ι : Fin k → Fin (m + n)), Injective ι →
      IsBandFamily (𝓡 3) fun i => e (ι i) := fun ι hι =>
    ⟨fun i => he.1 _, fun i => he.2.1 _, fun i => he.2.2.1 _,
      fun i j s t s' t' ht ht' hij =>
        (he.2.2.2.1 _ _ s t s' t' ht ht' hij).imp (fun h => hι h) id,
      fun i => he.2.2.2.2 _⟩
  have heL : IsBandFamily (𝓡 3) eL := hsub _ (Fin.castAdd_injective _ _)
  have heC : IsBandFamily (𝓡 3) eC := hsub _ (Fin.natAdd_injective _ _)
  let L₀ := bandLink heL.isBandGerm
  let C := bandLink heC.isBandGerm
  have hL₀ : ∀ i t, f (L₀.band i t).proj ∈ Canon.coresExterior τ := fun i t => by
    show f (e (Fin.castAdd n i) (t, 0)) ∈ Canon.coresExterior τ
    rw [hfe']
    erw [Fin.append_left]
    exact (hbU i _).2
  have heCeq : ∀ j (y : ℝ × ℝ), eC j y = τM j (Canon.Link.tubeCover (y.1, (y.2 : ℂ))) := fun j y => by
    show invFun f (Φ (Fin.append b (coreBands τ) (Fin.natAdd m j) y)) = _
    rw [Fin.append_right]
    exact congrArg (invFun f) (Φ.apply_symm_apply _)
  have hC : ∀ j t, C.band ((Equiv.refl (Fin n)) j) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (τM j ∘ Canon.Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := fun j t => by
    have hd : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, (p.2 : ℂ)) : ℝ × ℂ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) ((t, 0) : ℝ × ℝ) :=
      hasFDerivAt_fst.prodMk (Complex.ofRealCLM.hasFDerivAt.comp _ hasFDerivAt_snd)
    have hh := ((hτM.isTubeSystem_tubeCover.isLocalDiffeomorph j (t, ((0 : ℝ) : ℂ))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp ((t, 0) : ℝ × ℝ) hd.hasMFDerivAt
    show tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (eC j) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = _
    rw [show eC j = (τM j ∘ Canon.Link.tubeCover) ∘ fun p : ℝ × ℝ => ((p.1, (p.2 : ℂ)) : ℝ × ℂ)
      from funext (heCeq j)]
    refine Bundle.TotalSpace.ext (by simp [tangentMap]) ?_
    simp only [tangentMap]
    erw [hh.mfderiv]
    simp
    rfl
  have hCi : C.image = ⋃ j, Canon.coreCircle (τM j) := by
    ext y
    rw [Canon.FramedLink.mem_image, mem_iUnion]
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨j, Circle.exp (2 * Real.pi * t), ((heCeq j (t, 0)).trans (by simp [Canon.Link.tubeCover])).symm⟩
    · rintro ⟨j, z, rfl⟩
      obtain ⟨u, rfl⟩ := Circle.exp_surjective z
      refine ⟨j, u / (2 * Real.pi), ?_⟩
      show eC j (u / (2 * Real.pi), 0) = τM j (Circle.exp u, 0)
      rw [heCeq]
      simp [Canon.Link.tubeCover, mul_div_cancel₀ u (show (2 * Real.pi) ≠ 0 by positivity)]
  have hd : Disjoint L₀.image C.image := disjoint_left.2 fun y hy hy' => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hy
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 (hCi.subset hy')
    exact hL₀ i t (mem_iUnion.2 ⟨j, z, (hfτ j _).symm.trans (congrArg f hz)⟩)
  -- the link in the surgered filling
  have hψb : ∀ i y, ψ (Φ (b i y)) ∈ (Canon.collarModel 2).interior M'.toBordismB.toOther.carrier :=
    fun i y => ((h.isLocalDiffeomorphAt (hbU i y).2).isInteriorPoint_iff (by simp)).1 (hbU i y).1
  have hb' : IsBandFamily (𝓡∂ (2 + 1)) fun i y =>
      M'.toBordismB.toOtherDiffeomorph.symm (ψ (Φ (b i y))) := by
    have hcomp : ∀ i y, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
        (M'.toBordismB.toOtherDiffeomorph.symm ∘ ψ ∘ Φ) (b i y) := fun i y =>
      ((Φ.isLocalDiffeomorph _).comp _ _ (h.isLocalDiffeomorphAt (hbU i y).2)).comp _ _
        (M'.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)
    refine ⟨fun i y => (hcomp i y).contMDiffAt.comp y (hb.1 i y),
      fun i u t => congrArg (fun y => M'.toBordismB.toOtherDiffeomorph.symm (ψ (Φ y)))
        (hb.2.1 i u t), fun i u t ht => ?_, fun i j u t u' t' ht ht' hij => ?_,
      fun i u t _ => ((M'.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph
        _).isInteriorPoint_iff (by simp)).1 (hψb i _)⟩
    · show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        ((M'.toBordismB.toOtherDiffeomorph.symm ∘ ψ ∘ Φ) ∘ b i) (u, t))
      rw [mfderiv_comp _ ((hcomp i _).mdifferentiableAt (by simp))
        ((hb.1 i).mdifferentiableAt (by simp))]
      exact ((hcomp i _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (hb.2.2.1 i u t ht)
    · exact hb.2.2.2.1 i j u t u' t' ht ht' (Φ.injective (h.gluing.injOn (hbU i _).2 (hbU j _).2
        (M'.toBordismB.toOtherDiffeomorph.symm.injective hij)))
  let L'' := bandLink (M'.toBordismB.isBandFamily_toOther hb').isBandGerm
  have hsupp : L''.support = tangentMap (Canon.collarModel 2) (Canon.collarModel 2) ψ ''
      (tangentMap (𝓡 3) (Canon.collarModel 2) f '' L₀.support) := by
    simp only [Canon.FramedLink.support, image_iUnion, ← range_comp]
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    show tangentMap 𝓘(ℝ, ℝ × ℝ) (Canon.collarModel 2) (fun y => M'.toBordismB.toOtherDiffeomorph
        (M'.toBordismB.toOtherDiffeomorph.symm (ψ (Φ (b i y))))) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ =
      tangentMap (Canon.collarModel 2) (Canon.collarModel 2) ψ (tangentMap (𝓡 3)
        (Canon.collarModel 2) f (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (e (Fin.castAdd n i))
          ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩))
    have hfe₂ : f ∘ e (Fin.castAdd n i) = fun y => Φ (b i y) := funext fun y =>
      (hfe' _ y).trans (by erw [Fin.append_left])
    erw [← tangentMap_comp_at _ (hf.contMDiff.mdifferentiableAt (by simp))
        ((he.1 _).mdifferentiableAt (by simp)), hfe₂,
      ← tangentMap_comp_at _ ((h.isLocalDiffeomorphAt (hbU i _).2).mdifferentiableAt (by simp))
        ((Φ.contMDiff.comp (hb.1 i)).mdifferentiableAt (by simp))]
    simp only [Diffeomorph.apply_symm_apply]
    rfl
  have key := hs L₀ hL₀ C (Equiv.refl _) hC hCi hd L'' (band_proj_mem_interior M' _) hsupp q hq
  apply (WRT.stateSpaceEquiv hp hA hθ S).injective
  rw [map_smul]
  simp only [← fun k => cable_congr (I := 𝓡∂ (2 + 1)) (b := Fin.append b (coreBands τ))
    (b' := Fin.append b₀ (coreBands τ)) (fun l u t ht => Fin.addCases
      (fun i => by rw [Fin.append_left, Fin.append_left]; exact hbeq i u t ht)
      (fun j => by rw [Fin.append_right, Fin.append_right]) l) k]
  rw [← stateSpaceEquiv_sum_cable hp hA hθ M hf.contMDiff hfe.injective hfo q hq he hB hfe']
  refine ((vector_withLink_bandLink hp hA hθ M' hb' L' ?_ _).symm.trans key).trans ?_
  · rw [hL', ← bandSet_comp]
  refine congrArg _ (congrArg q (congrArg _ ?_))
  refine (Canon.SkeinModule.threadEach_of_band_eq (K := bandLink he.isBandGerm)
    (K' := L₀.union C hd) (Equiv.refl _) (fun _ => false) (fun c t => ?_) _).trans rfl
  refine Fin.addCases (fun i => ?_) (fun j => ?_) c
  · exact congrFun (Fin.append_left _ _ i) t
  · exact congrFun (Fin.append_right _ _ j) t

end Export
