/-
Lemmas only: circles in general position and radial bands for an angle on a tube with tunnels.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.CircleSmoothing
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.AngleLevel
import Mathlib.Analysis.Real.Cardinality

/-!
# Radial bands keeping an angle

On the surface of a tube with tunnels let an angle be the direction of the disc coordinate on the
torus and depend on the first coordinate alone in the charts of the tunnels, and let topological
circles bound discs of the exterior without separating the surface, one being the zero of the
angle and the others avoiding it.  The first is a smooth circle transverse to the cores.  The
others become smooth and transverse by an isotopy that fixes it.  Bands about the cores, their
phases chosen off the zero, then have all circles and a parallel as radii.

Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, Section 4.

## Main results

* `FarFloer.LensSpace.isPreconnected_and_boundsSingularDisc_of_homotopy`: nonseparation and discs
  under a homeomorphism homotopic to the identity.
* `FarFloer.LensSpace.exists_shift_notMem`: phases off a finite set.
* `FarFloer.LensSpace.exists_radialBands_of_angle`: the bands.
-/

open Set Filter Function Topology Manifold3 Manifold3.TunnelFilling
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FarFloer.LensSpace

open HeegaardFloer (velocity)
open FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- A homeomorphism at the end of a homotopy from the identity carries circles that do not
separate and bound singular discs to such circles. -/
theorem isPreconnected_and_boundsSingularDisc_of_homotopy {S : Type*} [TopologicalSpace S]
    {Y : Type*} [TopologicalSpace Y] {ι : S → Y} (hι : IsEmbedding ι) {E : Set Y}
    (hE : ∀ x, ι x ∈ E) {H : ℝ → S → S} (hH : Continuous fun p : ℝ × S => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) (e : S ≃ₜ S) (h1 : H 1 = e) {n : ℕ} {a : Fin n → Circle → S}
    (ha : ∀ i, IsEmbedding (a i)) {α : Fin n → Circle → S}
    (hα : ∀ i, range (α i) = e '' range (a i)) (hc : IsPreconnected (⋃ i, range (a i))ᶜ)
    (hD : ∀ i, Bridge.BoundsSingularDisc E (ι '' range (a i))) :
    IsPreconnected (⋃ i, range (α i))ᶜ ∧
      ∀ i, Bridge.BoundsSingularDisc E (ι '' range (α i)) := by
  refine ⟨?_, fun i => ?_⟩
  · have h : (⋃ i, range (α i))ᶜ = e '' (⋃ i, range (a i))ᶜ := by
      rw [image_compl_eq e.bijective, image_iUnion]
      simp only [hα]
    rw [h]
    exact hc.image _ e.continuous.continuousOn
  · rw [hα, ← h1]
    exact Bridge.BoundsSingularDisc.of_homotopy hι hE hH h0 (h1 ▸ e.isEmbedding) (ha i) rfl (hD i)

/-- Moving the angle of a band keeps it a band with the same orientation and core. -/
theorem isBand_phase {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) (c : ℝ) :
    IsBand (fun p : ℝ × ℝ => G (p.1 + c, p.2)) ∧
      (∀ p : ℝ × ℝ, bandDeriv (fun p : ℝ × ℝ => G (p.1 + c, p.2)) p =
        bandDeriv G (p.1 + c, p.2)) ∧
      range (graphCircle (fun p : ℝ × ℝ => G (p.1 + c, p.2)) 0) = range (graphCircle G 0) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + c, p.2) with hA
  have hAd : ∀ p, HasFDerivAt A (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := fun p => by
    simpa [hA] using ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const c).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hAs : ContDiff ℝ ∞ A := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hB : IsBand (G ∘ A) :=
    { contMDiff := hG.contMDiff.comp hAs.contMDiff
      periodic := fun s u => by
        show G (s + 2 * π + c, u) = G (s + c, u)
        rw [add_right_comm, hG.periodic]
      isLocalDiffeomorphAt := fun p hp => IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
        (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
          BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hAs.contMDiff y)
          (by rw [mfderiv_eq_fderiv, (hAd p).fderiv]; exact bijective_id))
        (hG.isLocalDiffeomorphAt (A p) hp)
      injective := fun p q hp hq h => by
        obtain ⟨h1, k, hk⟩ := hG.injective (A p) (A q) hp hq h
        exact ⟨h1, k, by simpa [hA] using hk⟩ }
  refine ⟨hB, fun p => ?_, ?_⟩
  · show bandDeriv (G ∘ A) p = _
    rw [bandDeriv, mfderiv_comp p (hG.contMDiff.mdifferentiableAt (by simp))
      (hAd p).hasMFDerivAt.mdifferentiableAt, (hAd p).hasMFDerivAt.mfderiv]
    exact ContinuousLinearMap.comp_id _
  · show range (graphCircle (G ∘ A) 0) = _
    rw [← Circle.exp_surjective.range_comp (graphCircle G 0),
      ← Circle.exp_surjective.range_comp (graphCircle (G ∘ A) 0)]
    refine subset_antisymm (range_subset_iff.2 fun s => ⟨s + c, ?_⟩)
      (range_subset_iff.2 fun s => ⟨s - c, ?_⟩)
    · show graphCircle G 0 (Circle.exp (s + c)) = graphCircle (G ∘ A) 0 (Circle.exp s)
      rw [graphCircle_zero_exp hG, graphCircle_zero_exp hB]
      rfl
    · show graphCircle (G ∘ A) 0 (Circle.exp (s - c)) = graphCircle G 0 (Circle.exp s)
      rw [graphCircle_zero_exp hG, graphCircle_zero_exp hB]
      simp [hA]

/-- **A phase off a finite set.**  Some angle of a band is, with all its half turns, off a given
set that meets the core finitely. -/
theorem exists_shift_notMem {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) {Z : Set S} (hZ : (Z ∩ range (graphCircle G 0)).Finite) :
    ∃ c : ℝ, ∀ m : ℤ, G (c + m * π, 0) ∉ Z := by
  set P : Set ℝ := {s | G (s, 0) ∈ Z} with hP
  have hPc : P.Countable := by
    have hsub : P ⊆ ⋃ x ∈ Z ∩ range (graphCircle G 0), {s | G (s, 0) = x} := fun s hs =>
      mem_iUnion₂.2 ⟨G (s, 0), ⟨hs, Circle.exp s, graphCircle_zero_exp hG s⟩, rfl⟩
    refine Countable.mono hsub (hZ.countable.biUnion fun x _ => ?_)
    rcases eq_empty_or_nonempty {s | G (s, (0 : ℝ)) = x} with h | ⟨s₀, hs₀⟩
    · rw [h]
      exact countable_empty
    · refine (countable_range fun k : ℤ => s₀ + k * (2 * π)).mono fun s hs => ?_
      obtain ⟨-, k, hk⟩ := hG.injective (s, 0) (s₀, 0) (by simp) (by simp) (hs.trans hs₀.symm)
      exact ⟨k, by simp only at hk; linarith⟩
  by_contra h
  push Not at h
  refine Cardinal.not_countable_real ((countable_iUnion fun m : ℤ =>
    hPc.image fun s => s - m * π).mono fun c _ => ?_)
  obtain ⟨m, hm⟩ := h c
  exact mem_iUnion.2 ⟨m, c + m * π, hm, by ring⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **Radial bands keeping an angle.**  Topological circles on the surface, the last the zero of
the angle and the others avoiding it, which do not separate and bound singular discs of the
exterior, give lower circles with radial bands and the angle on the surface. -/
theorem exists_radialBands_of_angle (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ) {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ : oS.Preserves oX Φ) {a₀ δ θ₀ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hθ₀ : θ₀ ∈ Ioo 0 π) {A : Y → Circle}
    (hA : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => (A y : ℂ)) K.complement)
    (hAT : ∀ a s : ℝ, A (T 0 (a, (Circle.exp s : ℂ))) = Circle.exp s) {τ : ℝ → ℝ}
    (hτ : deriv τ 0 ≠ 0) (hτ0 : ∀ x, τ x = 0 → x = 0) (hτb : ∀ x, |τ x| < θ₀)
    (hAφ : ∀ i q, A (φ i q) = Circle.exp (τ (q 0))) {a : Fin (t + 1) → Circle → Y}
    (ha : ∀ i, IsEmbedding (a i)) (hsub : ∀ i, range (a i) ⊆ frontier (tunnelBody T φ))
    (hfib : range (a (Fin.last t)) = frontier (tunnelBody T φ) ∩ {p | A p = 1})
    (hoff : ∀ i : Fin t, ∀ u, A (a i.castSucc u) ≠ 1)
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hac : IsPreconnected (frontier (tunnelBody T φ) \ ⋃ i, range (a i)))
    (haD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) (range (a i))) :
    ∃ (α : Fin (t + 1) → Circle → S) (B : Fin (t + 1) → ℝ × ℝ → S) (c : Circle → S) (δ' : ℝ)
      (ξ : ℝ × ℝ → ℝ) (g : C(X, Circle)),
      IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B c δ' ξ ∧
      IsPreconnected (⋃ i, range (α i))ᶜ ∧
      (∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α i))) ∧
      (∀ x, g x = A (level C x)) ∧
      (∀ u, g (Φ (α (Fin.last t) u)) = 1) ∧
      (∀ i : Fin t, ∀ u, g (Φ (α i.castSucc u)) ≠ 1) ∧
      (∀ (i : Fin t) (s : ℝ), g (Φ (B i.castSucc (s, 0))) ≠ -1) ∧
      (∀ s, g (Φ (B (Fin.last t) (s, 0))) = Circle.exp s) ∧
      ∀ u, g (Φ (c u)) = Circle.exp θ₀ := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  set ι : S → Y := level C ∘ Φ with hιd
  have hιs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι :=
    (contMDiff_level h.isLocalDiffeomorph).comp Φ.contMDiff
  have hι : IsEmbedding ι := (hιs.continuous.isClosedEmbedding fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))).isEmbedding
  have hιr : range ι = frontier (tunnelBody T φ) := by
    rw [hιd, (show Surjective (Φ : S → X) from Φ.surjective).range_comp, h.range_level]
  have hιK : ∀ x, level C x ∈ K.complement := fun x => h.mem_complement (x, 0)
  -- the angle and its sine
  have hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (A (level C x) : ℂ) :=
    hA.comp_contMDiff (contMDiff_level h.isLocalDiffeomorph) hιK
  let g : C(X, Circle) := ⟨fun x => A (level C x),
    IsEmbedding.subtypeVal.continuous_iff.2 hgs.continuous⟩
  set hS : S → ℝ := fun x => ((A (ι x) : Circle) : ℂ).im with hhS
  have hSs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ hS :=
    Complex.imCLM.contDiff.contMDiff.comp (hgs.comp Φ.contMDiff)
  set Z : Set S := {x | A (ι x) = 1} with hZ
  have hZc : IsClosed Z := isClosed_eq (g.continuous.comp Φ.continuous) continuous_const
  have hτπ : ∀ x, |τ x| < π := fun x => (hτb x).trans hθ₀.2
  have hθne : ∀ m : ℤ, Circle.exp (θ₀ + m * π) ≠ 1 := fun m he => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 he
    have h1 : ((2 * k - m : ℤ) : ℝ) * π = θ₀ := by push_cast; linarith
    have h2 : (0 : ℝ) < ((2 * k - m : ℤ) : ℝ) := by nlinarith [hθ₀.1, Real.pi_pos]
    have h3 : ((2 * k - m : ℤ) : ℝ) < 1 := by nlinarith [hθ₀.2, Real.pi_pos]
    norm_cast at h2 h3
    omega
  have hlong : ∀ b : ℝ, T 0 (b, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet := fun b hb => by
    obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hb
    have he := hAT b θ₀
    rw [← hq, hAφ] at he
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    obtain ⟨h1, h2⟩ := abs_lt.1 (hτb (q 0))
    have h3 : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have h4 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, hθ₀.2]
    norm_cast at h3 h4
    omega
  -- the circles on the surface and the smooth ones
  choose a' ha' using fun i u => (hιr.symm ▸ hsub i (mem_range_self u) : a i u ∈ range ι)
  have hae : ∀ i, IsEmbedding (a' i) := fun i => by
    have : IsEmbedding (ι ∘ a' i) := by
      rw [show ι ∘ a' i = a i from funext (ha' i)]
      exact ha i
    exact hι.of_comp_iff.1 this
  have har : ∀ i, ι '' range (a' i) = range (a i) := fun i => by
    rw [← range_comp]
    exact congrArg range (funext (ha' i))
  have hlast : range (a' (Fin.last t)) = Z := by
    refine subset_antisymm (range_subset_iff.2 fun u => ?_) fun x hx => ?_
    · show A (ι _) = 1
      rw [ha']
      exact ((hfib.subset (mem_range_self u))).2
    · obtain ⟨u, hu⟩ := hfib.superset ⟨hιr ▸ mem_range_self x, hx⟩
      exact ⟨u, hι.injective ((ha' _ u).trans hu)⟩
  have ha'K : ∀ i : Fin t, Disjoint (range (a' i.castSucc)) Z := fun i => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hu
    exact hoff i u (by rw [← ha' i.castSucc u]; exact hu)
  obtain ⟨M, cs, hM, hM0, hMK, hcs, hcsr⟩ := Surface.exists_isotopy_smooth_circles
    (fun i : Fin t => hae i.castSucc) (fun i j hij => by
      refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact disjoint_left.1 (had fun e => hij (Fin.castSucc_inj.1 e)) (mem_range_self u)
        ⟨v, by rw [← ha' j.castSucc v, hv, ha']⟩) hZc ha'K
  -- the bands, the phases of the sides moved off the zero
  obtain ⟨B₀, hB₀, hBpos₀, hBd₀, hBl₀, hBoff₀, hBr₀⟩ :=
    h.exists_frameBands ho hφ hoS Φ hΦ hδ hδ1 hfeet
  have hside : ∀ i : Fin t, ∃ β : Circle → S,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ β ∧
      (∀ u, ι (β u) = φ i (Surgery.sidePoint 0 u)) ∧
      range (graphCircle (B₀ i.castSucc) 0) = range β := fun i => by
    obtain ⟨b, hb, hbl⟩ := exists_lift_of_range_subset_level (X := X) h.isLocalDiffeomorph
      h.injective (isSmoothEmbedding_sideCircle hφ i (z := 0) (by simp)) (by
        rw [h.range_level]
        exact range_subset_iff.2 (sideCircle_mem_frontier hφ i (by simp)))
    refine ⟨Φ.symm ∘ b, isSmoothEmbedding_diffeomorph_comp Φ.symm hb,
      fun u => by simp [hιd, hbl], image_injective.2 hι.injective ?_⟩
    rw [hιd, hBr₀, ← range_comp]
    refine congrArg range (funext fun u => ?_)
    simp [upperCircle, hbl]
  choose β hβ hβl hβr using hside
  have hZfin : ∀ i : Fin t, (Z ∩ range (graphCircle (B₀ i.castSucc) 0)).Finite := fun i => by
    refine ((finite_range fun b : Bool => β i (Circle.exp (if b then π / 2 else -(π / 2))))
      ).subset ?_
    rintro x ⟨hx, hxr⟩
    rw [hβr] at hxr
    obtain ⟨u, rfl⟩ := hxr
    obtain ⟨r, rfl⟩ := Circle.exp_surjective u
    replace hx : A (ι (β i (Circle.exp r))) = 1 := hx
    rw [hβl, im_angle_sidePoint hAφ] at hx
    have h0 := hτ0 _ (eq_zero_of_exp_eq_one (hτπ _) hx)
    have hc : Real.cos r = 0 :=
      (mul_eq_zero.1 h0).resolve_left (Real.sqrt_ne_zero'.2 (sideSq_pos (by simp)))
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · refine ⟨true, congrArg (β i) (Circle.exp_eq_exp.2 ⟨-m, ?_⟩)⟩
      simp only [if_true, hk]
      push_cast
      ring
    · refine ⟨false, congrArg (β i) (Circle.exp_eq_exp.2 ⟨-(m + 1), ?_⟩)⟩
      simp only [Bool.false_eq_true, if_false, hk]
      push_cast
      ring
  choose ph hph using fun i : Fin t => exists_shift_notMem (hB₀ i.castSucc) (hZfin i)
  set ψ : Fin (t + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) ph 0 with hψ
  have hψμ : ψ (Fin.last t) = 0 := by simp [hψ]
  have hψc : ∀ i : Fin t, ψ i.castSucc = ph i := fun i => by simp [hψ]
  set B : Fin (t + 1) → ℝ × ℝ → S := fun j p => B₀ j (p.1 + ψ j, p.2) with hBdef
  have hB : ∀ j, IsBand (B j) := fun j => (isBand_phase (hB₀ j) (ψ j)).1
  have hBg : ∀ j, range (graphCircle (B j) 0) = range (graphCircle (B₀ j) 0) := fun j =>
    (isBand_phase (hB₀ j) (ψ j)).2.2
  have hBμ : B (Fin.last t) = B₀ (Fin.last t) := funext fun p => by simp [hBdef, hψμ]
  have hgμ : ∀ s, A (ι (B (Fin.last t) (s, 0))) = Circle.exp s := fun s => by
    show A (level C (Φ (B (Fin.last t) (s, 0)))) = _
    rw [hBμ, hBl₀, bandPlane, clampParam_of_abs_le (by simp), hAT]
  have hgside : ∀ (i : Fin t) (s : ℝ), A (ι (B i.castSucc (s, 0))) ≠ -1 := fun i s he => by
    obtain ⟨u, hu⟩ : B i.castSucc (s, 0) ∈ range (β i) := by
      rw [← hβr, ← hBg]
      exact ⟨Circle.exp s, graphCircle_zero_exp (hB _) s⟩
    rw [← hu, hβl, hAφ, ← show Circle.exp π = -1 from Circle.ext (by simp)] at he
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    obtain ⟨h1, h2⟩ := abs_lt.1 (hτπ (Surgery.sidePoint 0 u 0))
    have h3 : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have h4 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    norm_cast at h3 h4
    omega
  obtain ⟨c₀, hc₀, hc₀r, -⟩ := exists_longitude h hφ Φ hδ hδ1
    (G := B (Fin.last t)) (fun p => hBμ ▸ hBl₀ p) hlong
  have hgc : ∀ u, A (ι (c₀ u)) = Circle.exp θ₀ := fun u => by
    obtain ⟨b, hb⟩ := hc₀r.subset (mem_range_self (f := fun u => level C (Φ (c₀ u))) u)
    show A (level C (Φ (c₀ u))) = _
    rw [← hb, hAT]
  -- the zero of the angle as a smooth circle crossing the cores
  have hz0 : ∀ x ∈ Z, hS x = 0 := fun x hx => by
    show ((A (ι x) : Circle) : ℂ).im = 0
    rw [show A (ι x) = 1 from hx]
    simp
  obtain ⟨z₀, hz₀, hz₀r⟩ := exists_isSmoothEmbedding_of_level (hae (Fin.last t)) hSs
    (fun u => hz0 _ (hlast.subset (mem_range_self u)))
    fun u => mfderiv_sinAngle_ne_zero hφ h.isLocalDiffeomorph h.injective h.range_level Φ
      (hSs.mdifferentiable (by simp)) hAT hτ hτ0 hτπ hAφ (hlast.subset (mem_range_self u))
  have hz₀Z : range z₀ = Z := hz₀r.trans hlast
  have hz₀0 : ∀ u, hS (z₀ u) = 0 := fun u => hz0 _ (hz₀Z.subset (mem_range_self u))
  have hBs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B j) 0) := fun j =>
    (hB j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  have hz₀core : ∀ j u v, z₀ u = graphCircle (B j) 0 v →
      ((starRingEnd ℂ) (velocity z₀ u) * velocity (graphCircle (B j) 0) v).im ≠ 0 := by
    intro j u v e
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨r, rfl⟩ := Circle.exp_surjective v
      have hfun : (fun x => hS (graphCircle (B (Fin.last t)) 0 (Circle.exp x))) = Real.sin :=
        funext fun x => by
          rw [graphCircle_zero_exp (hB _), hhS]
          simp only [hgμ, im_coe_exp]
      refine im_conj_velocity_ne_zero_of_level hz₀ (hBs _) hSs hz₀0 e ?_
      rw [hfun, Real.deriv_sin]
      have hm : A (ι (z₀ u)) = 1 := hz₀Z.subset (mem_range_self u)
      rw [e, graphCircle_zero_exp (hB _), hgμ] at hm
      obtain ⟨k, rfl⟩ := Circle.exp_eq_one.1 hm
      rw [Real.cos_int_mul_two_pi]
      exact one_ne_zero
    | cast i =>
      obtain ⟨w, hw⟩ : graphCircle (B i.castSucc) 0 v ∈ range (β i) := by
        rw [← hβr, ← hBg]
        exact mem_range_self v
      obtain ⟨r, rfl⟩ := Circle.exp_surjective w
      have e' : z₀ u = β i (Circle.exp r) := e.trans hw.symm
      have hm : A (ι (z₀ u)) = 1 := hz₀Z.subset (mem_range_self u)
      rw [e', hβl, im_angle_sidePoint hAφ] at hm
      have htr := im_conj_velocity_ne_zero_of_level hz₀ (hβ i) hSs hz₀0 e' (by
        simp only [hhS, hβl, im_angle_sidePoint hAφ, im_coe_exp]
        exact deriv_sin_sideAngle_ne_zero hτ hτ0 hτπ (Real.sqrt_pos.2 (sideSq_pos (by simp))) hm)
      obtain ⟨ch, hch, hsrc, -, hcA, hcB⟩ :=
        exists_axesChart_of_im_ne_zero Φ hz₀ (hβ i) e' htr
      have hv := im_conj_velocity_ne_zero_of_axesChart Φ (isSmoothEmbedding_symm_comp Φ hz₀)
        (isSmoothEmbedding_symm_comp Φ (hBs i.castSucc)) (congrArg Φ e) hch hsrc hcA
        (by simpa only [range_comp, comp_apply, hBg, hβr] using hcB)
      simpa only [show ∀ k : Circle → S, Φ.symm ∘ (Φ ∘ k) = k from
        fun k => funext fun _ => Φ.symm_apply_apply _] using hv
  -- general position of the others, fixing the zero of the angle
  obtain ⟨cs', e, hcs', hcd', hcK', -, htr, he, he0, heK, he1⟩ :=
    MOV.exists_transverse_translate hcs (fun i j hij => by
      simp only [hcsr]
      exact (disjoint_image_iff (M 1).injective).2 (disjoint_left.2 fun x ⟨u, hu⟩ ⟨v, hv⟩ =>
        disjoint_left.1 (had fun e => hij (Fin.castSucc_inj.1 e)) (mem_range_self u)
          ⟨v, by rw [← ha' j.castSucc v, hv, ← hu, ha']⟩)) hZc
    (fun i => by
      rw [hcsr, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hxZ
      refine disjoint_left.1 (ha'K i) hx ?_
      rw [show x = M 1 x from (M 1).injective (hMK 1 _ hxZ).symm]
      exact hxZ)
    (b := Sum.elim (fun o : Option (Fin (t + 1)) => o.elim c₀ fun j => graphCircle (B j) 0)
      fun p : Fin (t + 1) × Bool => fun _ : Circle =>
        B p.1 ((if p.1 = Fin.last t then θ₀ else 0) + (if p.2 then π else 0), 0))
    (fun x => by
      rcases x with (_ | j) | p
      exacts [hc₀.isSmoothEmbedding.contMDiff, (hBs j).contMDiff, contMDiff_const])
  set α : Fin (t + 1) → Circle → S := Fin.snoc (α := fun _ => Circle → S) cs' z₀ with hα
  have hαl : α (Fin.last t) = z₀ := by simp [hα]
  have hαc : ∀ i : Fin t, α i.castSucc = cs' i := fun i => by simp [hα]
  have hαs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i) := fun i => by
    induction i using Fin.lastCases with
    | last => rw [hαl]; exact hz₀
    | cast i => rw [hαc]; exact hcs' i
  have hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)) := fun i j hij => by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa only [hαl, hαc, hz₀Z] using (hcK' j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa only [hαl, hαc, hz₀Z] using hcK' i
      | cast j => simpa only [hαc] using hcd' fun e => hij (congrArg Fin.castSucc e)
  have hαcore : ∀ i j u v, α i u = graphCircle (B j) 0 v →
      ((starRingEnd ℂ) (velocity (α i) u) * velocity (graphCircle (B j) 0) v).im ≠ 0 := by
    intro i j u v huv
    induction i using Fin.lastCases with
    | last => rw [hαl] at huv ⊢; exact hz₀core j u v huv
    | cast i => rw [hαc] at huv ⊢; exact htr i (Sum.inl (some j)) u v huv
  have hαlong : ∀ i u v, α i u = c₀ v →
      ((starRingEnd ℂ) (velocity (α i) u) * velocity c₀ v).im ≠ 0 := by
    intro i u v huv
    induction i using Fin.lastCases with
    | last =>
      rw [hαl] at huv
      have hm : A (ι (z₀ u)) = 1 := hz₀Z.subset (mem_range_self u)
      rw [huv, hgc] at hm
      exact absurd hm (by simpa using hθne 0)
    | cast i => rw [hαc] at huv ⊢; exact htr i (Sum.inl none) u v huv
  have hP : ∀ j i (m : ℤ),
      B j ((if j = Fin.last t then θ₀ else 0) + m * π, 0) ∉ range (α i) := by
    intro j i m hm
    induction i using Fin.lastCases with
    | last =>
      rw [hαl, hz₀Z] at hm
      induction j using Fin.lastCases with
      | last =>
        rw [if_pos rfl] at hm
        exact hθne m ((hgμ _).symm.trans hm)
      | cast j =>
        rw [if_neg (Fin.castSucc_ne_last j)] at hm
        refine hph j m ?_
        simpa [hBdef, hψc, add_comm] using hm
    | cast i =>
      obtain ⟨b, hb⟩ := exists_halfTurn_eq (hB j) (if j = Fin.last t then θ₀ else 0) m
      rw [hb, hαc] at hm
      obtain ⟨u, hu⟩ := hm
      exact htr i (Sum.inr (j, b)) u 1 hu (by simp [velocity_const])
  obtain ⟨B', δ', ξ, R, hB'0⟩ := exists_radialBands Φ hδ hδ1 hfeet hlong hB
    (fun j p hp => by
      rw [hBdef, (isBand_phase (hB₀ j) (ψ j)).2.1 p]
      exact hBpos₀ j (p.1 + ψ j, p.2) hp)
    (fun i j p q hp hq e => hBd₀ i j (p.1 + ψ i, p.2) (q.1 + ψ j, q.2) hp hq e)
    (fun p => hBμ ▸ hBl₀ p) (fun i p hp => hBoff₀ i (p.1 + ψ i.castSucc, p.2) hp)
    (fun j => by rw [hBg, hBr₀]) hc₀ hc₀r hαs hαd hαcore hαlong hP
  -- the homotopy from the given circles
  have hHc : Continuous fun p : ℝ × S => e (projIcc 0 1 zero_le_one p.1)
      (M (projIcc 0 1 zero_le_one p.1) p.2) := by
    have hp : Continuous fun p : ℝ × S => projIcc 0 1 zero_le_one p.1 :=
      continuous_projIcc.comp continuous_fst
    exact he.comp (hp.prodMk (hM.comp (hp.prodMk continuous_snd)))
  have hαr : ∀ i, range (α i) = ((M 1).trans (e 1)) '' range (a' i) := fun i => by
    induction i using Fin.lastCases with
    | last =>
      rw [hαl, hz₀Z, hlast]
      refine (Set.ext fun x => ⟨fun hx => ⟨x, hx, ?_⟩, ?_⟩)
      · simp [hMK 1 x hx, heK 1 x hx]
      · rintro ⟨y, hy, rfl⟩
        simpa [hMK 1 y hy, heK 1 y hy] using hy
    | cast i =>
      rw [hαc, ← he1, hcsr, image_image]
      rfl
  have hac' : IsPreconnected (⋃ i, range (a' i))ᶜ := by
    refine hι.isInducing.isPreconnected_image.1 ?_
    rw [image_compl_eq_range_sdiff_image hι.injective, hιr, image_iUnion]
    simpa only [har] using hac
  obtain ⟨hconn, hdisc⟩ := isPreconnected_and_boundsSingularDisc_of_homotopy hι
    (E := tunnelExterior T φ) (fun x => (h.mem_exterior_iff (Φ x) 0).2 le_rfl)
    (H := fun r x => e (projIcc 0 1 zero_le_one r) (M (projIcc 0 1 zero_le_one r) x)) hHc
    (fun x => by simp only [projIcc_left]; exact (he0 _).trans (hM0 x)) ((M 1).trans (e 1))
    (funext fun x => by simp only [projIcc_right]; rfl) hae hαr hac'
    fun i => by rw [har]; exact haD i
  refine ⟨α, B', c₀, δ', ξ, g, R, hconn, hdisc, fun _ => rfl, fun u => ?_, fun i u hu => ?_,
    fun i s => ?_, fun s => ?_, hgc⟩
  · show A (ι (α (Fin.last t) u)) = 1
    rw [hαl]
    exact hz₀Z.subset (mem_range_self u)
  · rw [hαc] at hu
    exact disjoint_left.1 (hcK' i) (mem_range_self u) hu
  · rw [hB'0]
    exact hgside i s
  · rw [hB'0]
    exact hgμ s

end FarFloer.LensSpace

end
