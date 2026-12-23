/-
Adding a trivial circle in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.SameImage
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.TrivialUnionThin
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# The trivial circle relation in the two parts of the library

The other part of the library adds a trivial circle as the round circle of radius `1/2` of a positively
embedded cube, framed vertically; here a trivial knot is the flat annulus of a coordinate ball.
Shrinking the circle while its band is tilted to the horizontal is an isotopy inside the cube, so
the thickenings of a link and of its extension by a circle form a trivial union.

## Main results

* `Skein.OtherBridge.preserves_of_isPositiveEmbedding`: positive embeddings of space preserve
  orientation.
* `Skein.OtherBridge.isOrientedBall_comp_smul`: shrunk, they are oriented coordinate balls.
* `Skein.OtherBridge.exists_isTrivialUnion`: the circle relation.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- A positive embedding of space preserves orientation. -/
theorem preserves_of_isPositiveEmbedding {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Canon.Skein.IsPositiveEmbedding o.toOther φ) :
    (Manifold.Orientation.euclidean 3).Preserves o φ :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).1
    (by rw [Manifold.Orientation.toOther_euclidean]; exact hφ.isOrientationPreserving)

/-- A positive homothety preserves the orientation of space. -/
theorem isOrientationPreserving_smul {c : ℝ} (hc : 0 < c) :
    Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3)
      fun x : EuclideanSpace ℝ (Fin 3) => c • x := fun x => by
  show Canon.PreservesOrientation _ (Canon.euclideanOrientation 3) (Canon.euclideanOrientation 3)
  have hd : Canon.differential (𝓡 3) (𝓡 3) (fun x : EuclideanSpace ℝ (Fin 3) => c • x) x =
      c • ContinuousLinearMap.id ℝ _ :=
    ((hasFDerivAt_id x).const_smul c).hasMFDerivAt.mfderiv
  rw [Canon.preservesOrientation_self_iff_det_pos, hd]
  simp [LinearMap.det_smul, pow_pos hc]

/-- A positive embedding of space precomposed with a positive homothety is an oriented
coordinate ball. -/
theorem isOrientedBall_comp_smul {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Canon.Skein.IsPositiveEmbedding o.toOther φ) {c : ℝ} (hc : 0 < c) :
    IsOrientedBall o fun x => φ (c • x) := by
  have hs : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => c • x := contDiff_id.const_smul c
  have hso := isOrientationPreserving_smul hc
  refine ⟨hφ.2.1.comp hs.contMDiff, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
    fun x _ y _ h => smul_right_injective _ hc.ne' (hφ.1.injective h)⟩
  rw [Manifold.Orientation.toOther_euclidean]
  exact hφ.isOrientationPreserving.comp hso (hφ.2.1.mdifferentiable (by simp))
    (hs.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Germs with disjoint cores together form a germ. -/
theorem isBandGerm_append {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {c : Fin n → ℝ × ℝ → M}
    (hb : IsBandGerm I b) (hc : IsBandGerm I c) (hne : ∀ i j s s', b i (s, 0) ≠ c j (s', 0)) :
    IsBandGerm I (Fin.append b c) := by
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hb.1 i
    | right i => simpa using hc.1 i
  · induction i using Fin.addCases with
    | left i => simpa using hb.2.1 i s t
    | right i => simpa using hc.2.1 i s t
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hb.2.2.1 i s
    | right i => rw [Fin.append_right]; exact hc.2.2.1 i s
  · induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at h
        exact ⟨congrArg _ (hb.2.2.2.1 i j s s' h).1, (hb.2.2.2.1 i j s s' h).2⟩
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at h
        exact absurd h (hne i j s s')
    | right i => induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at h
        exact absurd h.symm (hne j i s' s)
      | right j =>
        simp only [Fin.append_right] at h
        exact ⟨congrArg _ (hc.2.2.2.1 i j s s' h).1, (hc.2.2.2.1 i j s s' h).2⟩
  · induction i using Fin.addCases with
    | left i => simpa using hb.2.2.2.2 i s
    | right i => simpa using hc.2.2.2.2 i s

/-- The band of the trivial circle seen through `φ`, shrunk by `c` and tilted by the angle `a`. -/
def circleBand (φ : EuclideanSpace ℝ (Fin 3) → M) (c a : ℝ) (_ : Fin 1) (q : ℝ × ℝ) : M :=
  φ (c • tiltedBand a q)

/-- A core point of a shrunk tilted band. -/
theorem smul_tiltedBand_core (c a s : ℝ) :
    c • tiltedBand a (s, 0) =
      !₂[c * (3 / 2) * cos (2 * π * s), c * (3 / 2) * sin (2 * π * s), 0] := by
  ext i
  fin_cases i <;> simp [tiltedBand, mul_assoc]

/-- The core of a band shrunk by at most `1/3` lies in the cube. -/
theorem smul_tiltedBand_core_mem_modelBox {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 3) (a s : ℝ) :
    c • tiltedBand a (s, 0) ∈ Canon.Skein.modelBox := by
  have h : ∀ x : ℝ, |x| ≤ 1 → |c * (3 / 2) * x| < 1 := fun x hx => by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * (3 / 2))]
    nlinarith [abs_nonneg x]
  intro i
  rw [smul_tiltedBand_core]
  fin_cases i
  · simpa using h _ (abs_cos_le_one _)
  · simpa using h _ (abs_sin_le_one _)
  · simp

/-- The vertical band of radius `1/2` has the circle of the other part of the library as core. -/
theorem range_smul_tiltedBand_core :
    (range fun s => (1 / 3 : ℝ) • tiltedBand (π / 2) (s, 0)) = Canon.Skein.unknotModel := by
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [smul_tiltedBand_core]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 / 4 : ℝ) * cos_sq_add_sin_sq (2 * π * s)
    · simp [smul_tiltedBand_core]
  · rintro ⟨h, h2⟩
    have hz : ‖(⟨2 * p 0, 2 * p 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]
      linarith
    have hne : (⟨2 * p 0, 2 * p 1⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    refine ⟨Complex.arg ⟨2 * p 0, 2 * p 1⟩ / (2 * π), ?_⟩
    simp only [smul_tiltedBand_core]
    rw [mul_div_cancel₀ _ two_pi_pos.ne', Complex.cos_arg hne, Complex.sin_arg, hz]
    ext i
    fin_cases i <;> simp [h2] <;> ring

/-- The derivative of the vertical band across its core is vertical. -/
theorem fderiv_smul_tiltedBand_core (c s : ℝ) :
    fderiv ℝ (fun q => c • tiltedBand (π / 2) q) (s, 0) (0, 1) =
      (c / 2) • Canon.Skein.vertical := by
  have hd : DifferentiableAt ℝ (fun q => c • tiltedBand (π / 2) q) (s, 0) :=
    (differentiable_tiltedBand _ _).const_smul c
  have h1 : HasDerivAt (fun t => c • tiltedBand (π / 2) (s, t))
      (fderiv ℝ (fun q => c • tiltedBand (π / 2) q) (s, 0) (0, 1)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id _))
  have h2 : (fun t => c • tiltedBand (π / 2) (s, t)) =
      fun t => c • tiltedBand (π / 2) (s, 0) + t • (c / 2) • Canon.Skein.vertical := by
    funext t
    ext i
    fin_cases i <;> simp [tiltedBand, Canon.Skein.vertical]
    ring
  rw [h2] at h1
  refine h1.unique ?_
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((c / 2) • Canon.Skein.vertical)).const_add
    (c • tiltedBand (π / 2) (s, 0))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The width of the vertical band through `φ` is a multiple of the image of the vertical. -/
theorem coreWidth_circleBand {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff (𝓡 3) I ∞ φ) (c s : ℝ) :
    coreWidth (I := I) (circleBand φ c (π / 2)) 0 s =
      (c / 2) • Canon.differential (𝓡 3) I φ (c • tiltedBand (π / 2) (s, 0))
        Canon.Skein.vertical := by
  have hd : DifferentiableAt ℝ (fun q => c • tiltedBand (π / 2) q) (s, 0) :=
    (differentiable_tiltedBand _ _).const_smul c
  have h := ((hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (f := fun q => c • tiltedBand (π / 2) q) ((s, 0) : ℝ × ℝ) hd.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))).trans ?_
  show Canon.differential (𝓡 3) I φ (c • tiltedBand (π / 2) (s, 0))
    (fderiv ℝ (fun q => c • tiltedBand (π / 2) q) (s, 0) (0, 1)) = _
  rw [fderiv_smul_tiltedBand_core, map_smul]

variable [T2Space M]

/-- **The trivial circle relation.**  If a link of the other part of the library is extended by a trivial
circle, the thickenings of the two links form a trivial union. -/
theorem exists_isTrivialUnion {L L' : Canon.FramedLink I M} (hL : IsInterior L)
    (h : Canon.Skein.IsTrivialCircleExtension o.toOther L L') :
    ∃ K K' : FramedLink I M, linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
      linkClass L' = Quotient.mk (FramedLink.isotopySetoid I M) K' ∧ IsTrivialUnion o K K' := by
  obtain ⟨φ, hφ, hdisj, hsupp⟩ := h
  obtain ⟨b, hb⟩ := exists_isGermOf hL
  have hball := fun {c : ℝ} (hc : 0 < c) => isOrientedBall_comp_smul hφ hc
  have hcirc : ∀ c a : ℝ, 0 < c → IsBandGerm I (circleBand φ c a) := fun c a hc =>
    (SkeinModule.isBandFamily_comp_tiltedBand (hball hc) a).isBandGerm
  have hbcore : ∀ j s, b j (s, 0) ∈ L.image := fun j s => by
    rw [hb.core]
    exact L.proj_band_mem_image j s
  -- the cores of the shrinking circle miss the link
  have hne : ∀ c a : ℝ, 0 ≤ c → c ≤ 1 / 3 → ∀ i j s s', circleBand φ c a i (s, 0) ≠ b j (s', 0) :=
    fun c a hc hc' i j s s' e => hdisj.notMem_of_mem_left (hbcore j s')
      ⟨_, smul_tiltedBand_core_mem_modelBox hc hc' a s, e⟩
  -- the link with the vertical circle of radius one half
  set B := Fin.append (circleBand φ (1 / 3) (π / 2)) b with hB
  have hBg : IsBandGerm I B :=
    isBandGerm_append (hcirc _ _ (by norm_num)) hb.1 (hne _ _ (by norm_num) le_rfl)
  have hmodel : Canon.Skein.unknotModel ∩ Canon.Skein.modelBox = Canon.Skein.unknotModel := by
    rw [← range_smul_tiltedBand_core, inter_eq_left]
    rintro _ ⟨s, rfl⟩
    exact smul_tiltedBand_core_mem_modelBox (by norm_num) le_rfl _ s
  have himage : L'.image = L.image ∪ φ '' Canon.Skein.unknotModel := by
    show Bundle.TotalSpace.proj '' L'.support = _
    rw [hsupp, Canon.Skein.localPiece, hmodel, image_union, image_image]
    rfl
  have hint' : IsInterior L' := by
    intro x hx
    rw [himage] at hx
    rcases hx with hx | ⟨p, -, rfl⟩
    · exact hL x hx
    · exact isInteriorPoint_of_preserves hφ.2.1 (preserves_of_isPositiveEmbedding hφ)
        BoundarylessManifold.isInteriorPoint
  have himg : {x | ∃ i s, B i (s, 0) = x} = L'.image := by
    rw [himage, ← range_smul_tiltedBand_core]
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨i, s, rfl⟩
      induction i using Fin.addCases with
      | left i => exact .inr ⟨_, ⟨s, rfl⟩, by rw [hB, Fin.append_left]; rfl⟩
      | right i => exact .inl (by rw [hB, Fin.append_right]; exact hbcore i s)
    · rintro (hx | ⟨p, ⟨s, rfl⟩, rfl⟩)
      · obtain ⟨i, s, rfl⟩ := Canon.FramedLink.mem_image.1 hx
        exact ⟨Fin.natAdd 1 i, s, by rw [hB, Fin.append_right, hb.core]; rfl⟩
      · exact ⟨Fin.castAdd _ 0, s, by rw [hB, Fin.append_left]; rfl⟩
  -- its widths are positive multiples of the framing
  have hwidth : ∀ i s j t, B i (s, 0) = (L'.band j t).proj →
      ∃ lam : ℝ, 0 < lam ∧ coreWidth (I := I) B i s = lam • framingVec L' j t := by
    intro i s j t e
    have hmem : L'.band j t ∈ L.support ∪ Canon.Skein.localPiece φ Canon.Skein.unknotModel :=
      hsupp ▸ mem_iUnion.2 ⟨j, t, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hw : coreWidth (I := I) B (Fin.castAdd _ 0) s =
          coreWidth (I := I) (circleBand φ (1 / 3) (π / 2)) 0 s := by
        rw [coreWidth, coreWidth, hB, Fin.append_left]
      have hc : B (Fin.castAdd _ 0) (s, 0) = φ ((1 / 3 : ℝ) • tiltedBand (π / 2) (s, 0)) := by
        rw [hB, Fin.append_left]
        rfl
      rw [hc] at e
      rcases hmem with hm | ⟨p, -, hp⟩
      · exact absurd ⟨_, smul_tiltedBand_core_mem_modelBox (by norm_num) le_rfl (π / 2) s, e⟩
          (hdisj.notMem_of_mem_left ⟨_, hm, rfl⟩)
      · rw [← hp] at e
        have hpq : (1 / 3 : ℝ) • tiltedBand (π / 2) (s, 0) = p := hφ.1.injective e
        refine ⟨1 / 3 / 2, by norm_num, ?_⟩
        rw [hw, coreWidth_circleBand hφ.2.1, hpq]
        exact congrArg (fun v : E => (1 / 3 / 2 : ℝ) • v)
          (congrArg (fun q : TangentBundle I M => (q.2 : E)) hp)
    | right i =>
      have hw : coreWidth (I := I) B (Fin.natAdd 1 i) s = coreWidth (I := I) b i s := by
        rw [coreWidth, coreWidth, hB, Fin.append_right]
      have hc : B (Fin.natAdd 1 i) (s, 0) = b i (s, 0) := by rw [hB, Fin.append_right]
      rw [hc] at e
      rcases hmem with hm | ⟨p, hp, hp'⟩
      · obtain ⟨k, t', hk⟩ := mem_iUnion.1 hm
        refine ⟨1, one_pos, ?_⟩
        rw [one_smul, hw, hb.width]
        have hproj : (L.band i s).proj = (L.band k t').proj := by
          rw [hk, ← e, hb.core]
          rfl
        obtain ⟨rfl, n, rfl⟩ := L.isFramedLinkBand.injective i k s t' hproj
        have hper := (L.isFramedLinkBand.periodic i).int_mul n s
        rw [mul_one] at hper
        exact congrArg (fun q : TangentBundle I M => (q.2 : E)) (hper.symm.trans hk)
      · rw [← hp'] at e
        exact absurd ⟨p, hp.2, e.symm⟩ (hdisj.notMem_of_mem_left (hbcore i s))
  have hL' : linkClass L' = germClass (I := I) B := by
    refine linkClass_eq_germClass_of_image hint' hBg himg fun i =>
      ⟨1, .inl rfl, fun s j t e u hu => ?_⟩
    obtain ⟨lam, hlam, hw⟩ := hwidth i s j t e
    have hind := linearIndependent_core hBg i s
    rw [hw] at hind ⊢
    rw [LinearIndependent.pair_iff] at hind ⊢
    intro x y hxy
    have hpos : 0 < (1 - u) + u * lam := by
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [hu.2, mul_pos h0 hlam]
    obtain ⟨hx, hy⟩ := hind x (y * ((1 - u) + u * lam) / lam) (by
      rw [← hxy, smul_smul, div_mul_cancel₀ _ hlam.ne']
      module)
    refine ⟨hx, ?_⟩
    simpa [hlam.ne', hpos.ne'] using hy
  -- the thin flat annulus next to thin bands
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily hb.1
  have hmiss : ∀ j s, thinBand ε b j (s, 0) ∉
      (fun x => φ ((1 / 6 : ℝ) • x)) '' standardBall := by
    rintro j s ⟨x, hx, e⟩
    refine hdisj.notMem_of_mem_left (hbcore j s) ⟨(1 / 6 : ℝ) • x, fun k => ?_, ?_⟩
    · have := hx k
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
      norm_num
      linarith
    · rw [thinBand_apply, mul_zero] at e
      exact e
  obtain ⟨w, K, K', hw, hw1, -, hK, hfam', hK', hunion⟩ :=
    exists_isTrivialUnion_thinBand (hfam ε hε le_rfl) (hball (by norm_num : (0 : ℝ) < 1 / 6)) hmiss
  rw [thinBand_thinBand] at hK hfam' hK'
  have hwε : 0 < ε * w := mul_pos hε hw
  refine ⟨K, K', ?_, ?_, hunion⟩
  · rw [linkClass_eq_germClass hb]
    refine germClass_eq hb.1 hwε ?_ K hK
    rw [← thinBand_thinBand]
    exact (hfam ε hε le_rfl).thinBand hw hw1
  -- the isotopy
  set Φ : ℝ → Fin (1 + L.numComponents) → ℝ × ℝ → M := fun u =>
    Fin.append (circleBand φ (1 / 3 - smoothTransition u / 6)
        ((1 - smoothTransition u) * (π / 2)))
      (thinBand ((1 - smoothTransition u) + smoothTransition u * (ε * w)) b) with hΦ
  have hσ := fun u => And.intro (smoothTransition.nonneg u) (smoothTransition.le_one u)
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2 := by
    have := smoothTransition.contDiff (n := (⊤ : ℕ∞))
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [hΦ, Fin.append_left, circleBand]
      have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 / 3 - smoothTransition p.1 / 6 := by fun_prop
      refine hφ.2.1.comp (ContDiff.contMDiff (hc.smul ?_))
      exact contDiff_tiltedBand.comp (f := fun p : ℝ × ℝ × ℝ =>
        ((1 - smoothTransition p.1) * (π / 2), p.2)) (by fun_prop)
    | right i =>
      simp only [hΦ, Fin.append_right]
      refine ((hb.1.1 i).comp (f := fun p : ℝ × ℝ × ℝ =>
        (p.2.1, ((1 - smoothTransition p.1) + smoothTransition p.1 * (ε * w)) * p.2.2))
        (ContDiff.contMDiff (by fun_prop))).congr fun p => thinBand_apply _ _ _ p.2.1 p.2.2
  have hg : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u) := fun u _ => by
    have hpos : 0 < (1 - smoothTransition u) + smoothTransition u * (ε * w) := by
      rcases (hσ u).1.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [(hσ u).2, mul_pos h0 hwε]
    refine isBandGerm_append (hcirc _ _ (by linarith [(hσ u).2]))
      (IsBandGerm.thinBand hb.1 hpos.ne') fun i j s s' e => hne _ _ (by linarith [(hσ u).2])
        (by linarith [(hσ u).1]) i j s s' (e.trans ?_)
    rw [thinBand_apply, mul_zero]
  have h0 : Φ 0 = B := by simp [hΦ, hB, thinBand_one]
  have h1 : Φ 1 = Fin.append (fun _ : Fin 1 => fun q => φ ((1 / 6 : ℝ) • tiltedBand 0 q))
      (thinBand (ε * w) b) := by
    simp only [hΦ, smoothTransition.one]
    norm_num
    rfl
  rw [hL', ← h0, germClass_eq_of_family hsm hg, h1]
  exact germClass_eq_of_isBandFamily hfam' K' hK'

end Skein.OtherBridge
