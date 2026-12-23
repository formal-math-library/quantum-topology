import Canon.CyclicExpansion.Proofs.Existence.LoopDetour
import Canon.CyclicExpansion.Proofs.Existence.WindingLift
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Skein.BaseChange
import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.GraphKnotHomotopy
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Spanning
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Tubular.CopiesOfCopies
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.TQFT.Circle
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The coloured graph knot as a combination of lifted curve systems

Over an open set `F` of the surface a map `φ` to the circle is a section of `X × S¹`. The part
over `F` off this section is the thickened surface `F × (0, 1)`, in which the simple diagrams,
lifted flat, span the skein module over the Laurent polynomials; in `X × S¹` they are lifts with
the windings of `φ` along their curves. The coloured graph knot of a loop avoiding the section
lies there, and any graph knot differs from it by a power of the twist of the colour.

## Main results

* `Canon.exists_smooth_circle_lift`: smooth lifts of loops in the circle, with their degrees.
* `Canon.exists_lift_combination`: the combination, uniform in the parameter.
-/

noncomputable section

open Set Filter Function Module Polynomial
open scoped Manifold ContDiff Topology Real LaurentPolynomial

namespace Canon

/-- A smooth loop in the circle is `exp (2πi θ)` for a smooth `θ` which grows by an integer, the
degree, over a period. -/
theorem exists_smooth_circle_lift {h : ℝ → Circle} (hs : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ h)
    (hp : Periodic h 1) :
    ∃ (θ : ℝ → ℝ) (b : ℤ), ContDiff ℝ ∞ θ ∧ (∀ t, Circle.exp (2 * π * θ t) = h t) ∧
      ∀ t, θ (t + 1) = θ t + b := by
  obtain ⟨u, hu, hl⟩ := exists_continuous_circleExp_lift hs.continuous
  obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 ((hl 1).trans ((by simpa using hp 0 : h 1 = h 0).trans
    (hl 0).symm))
  have hus : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ u := fun t => by
    have hd := TQFT.isLocalDiffeomorph_circleExp (u t)
    refine ((hd.localInverse_contMDiffAt).comp_of_eq (hs t) (hl t).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.eventually hd.localInverse_eventuallyEq_left] with s hs'
    rw [comp_apply, ← hl s]
    exact hs'.symm
  refine ⟨fun t => u t / (2 * π), b, hus.contDiff.div_const _, fun t => ?_, fun t => ?_⟩
  · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hl t]
  · have hc : Continuous fun s => u (s + 1) - u s := by fun_prop
    have hk := eq_of_forall_mem_two_pi_multiples hc (fun s => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hl (s + 1)).trans ((hp s).trans (hl s).symm))
      exact ⟨k, by rw [hk]; ring⟩) t 0
    simp only [zero_add] at hk
    change u (t + 1) / (2 * π) = u t / (2 * π) + b
    field_simp
    linarith

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {F : TopologicalSpace.Opens X}

/-- The thickened surface over `F` as the part of `X × S¹` over `F` off the section `φ`: the
point at height `s` is a turn by `s` beyond the section. -/
def sectionMap (φ : F → Circle) (p : F × openUnitInterval) : X × Circle :=
  ((p.1 : X), φ p.1 * Circle.exp (2 * π * p.2))

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- The map off a smooth section is smooth. -/
theorem contMDiff_sectionMap {φ : F → Circle} (hφ : ContMDiff (𝓡 2) (𝓡 1) ∞ φ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ (sectionMap φ) :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk
    ((hφ.comp contMDiff_fst).mul
      (contMDiff_circleTurn.comp (contMDiff_subtype_val.comp contMDiff_snd)))

omit [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] in
/-- The map off a section is injective. -/
theorem injective_sectionMap (φ : F → Circle) : Injective (sectionMap φ) := by
  rintro ⟨x, s⟩ ⟨y, s'⟩ h
  obtain rfl : x = y := Subtype.ext (congrArg Prod.fst h)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (congrArg Prod.snd h))
  have h1 : (s : ℝ) = s' + k := by
    have : 2 * π * ((s : ℝ) - s' - k) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne']
  have hk1 : (k : ℝ) < 1 := by linarith [s.2.2, s'.2.1]
  have hk0 : -1 < (k : ℝ) := by linarith [s.2.1, s'.2.2]
  obtain rfl : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk0
    omega
  exact Prod.ext rfl (Subtype.ext (by simpa using h1))

/-- The turn beyond the value of the section, along the interval. -/
theorem hasMFDerivAt_shift (c : ℝ) (s : openUnitInterval) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : openUnitInterval => c + (s : ℝ)) s
      (ContinuousLinearMap.id ℝ ℝ) := by
  have hv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) s
      (ContinuousLinearMap.id ℝ ℝ) := by
    rw [← mfderiv_subtypeVal_opens openUnitInterval s]
    exact ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (((hasFDerivAt_id (s : ℝ)).const_add c).hasMFDerivAt).comp s hv

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- On vertical vectors the differential is that of the turn beyond the value of the section. -/
theorem mfderiv_sectionMap_vertical {φ : F → Circle} (hφ : ContMDiff (𝓡 2) (𝓡 1) ∞ φ) (x : F)
    (s : openUnitInterval) {c : ℝ} (hc : Circle.exp (2 * π * c) = φ x) (v : ℝ) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) (sectionMap φ) (x, s)
        ((0 : EuclideanSpace ℝ (Fin 2)), v) =
      mfderiv 𝓘(ℝ) ((𝓡 2).prod (𝓡 1)) (fun u : ℝ => ((x : X), Circle.exp (2 * π * u)))
        (c + (s : ℝ)) v := by
  have hι : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun u : openUnitInterval => (x, u)) s
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const x s).prodMk (hasMFDerivAt_id s)
  have h1 := ((contMDiff_sectionMap hφ).mdifferentiableAt (x := (x, s)) (by simp)).hasMFDerivAt.comp
    s hι
  have hcu : MDifferentiableAt 𝓘(ℝ) ((𝓡 2).prod (𝓡 1))
      (fun u : ℝ => ((x : X), Circle.exp (2 * π * u))) (c + (s : ℝ)) :=
    (contMDiff_const.prodMk contMDiff_circleTurn).mdifferentiableAt (n := ∞) (by simp)
  have h2 := hcu.hasMFDerivAt.comp s (hasMFDerivAt_shift c s)
  have he : sectionMap φ ∘ (fun u : openUnitInterval => (x, u)) =
      (fun u : ℝ => ((x : X), Circle.exp (2 * π * u))) ∘ fun u : openUnitInterval => c + (u : ℝ) :=
    funext fun u => Prod.ext rfl (by
      change φ x * Circle.exp (2 * π * (u : ℝ)) = Circle.exp (2 * π * (c + (u : ℝ)))
      rw [mul_add, Circle.exp_add, hc])
  rw [he] at h1
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- The map off a section has bijective differentials. -/
theorem bijective_differential_sectionMap {φ : F → Circle} (hφ : ContMDiff (𝓡 2) (𝓡 1) ∞ φ)
    (p : F × openUnitInterval) :
    Bijective (differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) (sectionMap φ) p) := by
  set D := differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) (sectionMap φ) p with hD
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    have h1 : (D v).1 = v.1 := by
      have h : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 2) (fun q : F × openUnitInterval => (q.1 : X)) p
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := by
        have hv' : HasMFDerivAt (𝓡 2) (𝓡 2) (Subtype.val : F → X) p.1
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
          rw [← mfderiv_subtypeVal_opens F p.1]
          exact ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
        exact hv'.comp p (hasMFDerivAt_fst p)
      have h' := (((contMDiff_fst (n := ∞)).mdifferentiableAt (x := sectionMap φ p)
        (by simp)).hasMFDerivAt).comp p
          ((contMDiff_sectionMap hφ).mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
      have e := DFunLike.congr_fun (hasMFDerivAt_unique h' h) v
      rw [mfderiv_fst] at e
      exact e
    rw [hv] at h1
    obtain ⟨c, hc⟩ : ∃ c, Circle.exp (2 * π * c) = φ p.1 :=
      ⟨Complex.arg (φ p.1) / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
    have h2 := mfderiv_sectionMap_vertical hφ p.1 p.2 hc v.2
    have hv' : ((0 : EuclideanSpace ℝ (Fin 2)), v.2) = v := Prod.ext h1 rfl
    rw [hv'] at h2
    rw [mfderiv_prodMk mdifferentiableAt_const
      (contMDiff_circleTurn.mdifferentiableAt (by simp))] at h2
    have h3 : mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) (c + (p.2 : ℝ)) v.2 = 0 :=
      (congrArg Prod.snd (h2.symm.trans hv))
    rcases eq_or_ne v.2 0 with h0 | h0
    · exact Prod.ext h1.symm h0
    · refine absurd ?_ (MobiusBand.mfderiv_circleExp_ne_zero (c + (p.2 : ℝ)))
      set D' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) (c + (p.2 : ℝ))
      have h3' : D' v.2 = 0 := h3
      have hv2 : v.2 • D' 1 = 0 := by rw [← map_smul, smul_eq_mul, mul_one, h3']
      exact (smul_eq_zero.1 hv2).resolve_left h0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp)).1 hinj⟩

/-- A curve of `F` in `X`. -/
def curveInSurface (γ : SimpleClosedCurve (𝓡 2) F) : SimpleClosedCurve (𝓡 2) X where
  toFun t := (γ t : X)
  contMDiff_toFun := contMDiff_subtype_val.comp γ.contMDiff_toFun
  periodic t := congrArg Subtype.val (γ.periodic t)
  injective_mod s t h := γ.injective_mod s t (Subtype.ext h)
  immersion t h := by
    have hd := mfderiv_comp (I' := 𝓡 2) (g := (Subtype.val : F → X)) t
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (by simp))
    rw [mfderiv_subtypeVal_opens] at hd
    exact γ.immersion t ((DFunLike.congr_fun hd (1 : ℝ)).symm.trans h)

/-- The curve system in `X` of a simple diagram of `F`. -/
def diagramInSurface (D : SimpleDiagram (𝓡 2) F) : CurveSystem X where
  numCurves := D.numComponents
  curve i := curveInSurface (D.component i)
  disjoint _ _ hij := Set.disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ =>
    Set.disjoint_left.1 (D.disjoint hij) ⟨s, rfl⟩
      ⟨t, Subtype.ext (ht.trans hs.symm)⟩

omit [T2Space X] in
/-- A flat diagram over `F` becomes a lift with the windings of the section. -/
theorem exists_isLift_flatLift {φ : F → Circle} (hφ : ContMDiff (𝓡 2) (𝓡 1) ∞ φ)
    (D : SimpleDiagram (𝓡 2) F) (himm) :
    ∃ b, (diagramInSurface D).IsLift b
      (D.flatLift.map (contMDiff_sectionMap hφ) (injective_sectionMap φ) himm) := by
  choose θ b hθ hexp hadd using fun i : Fin D.numComponents =>
    exists_smooth_circle_lift (h := fun t => φ (D.component i t))
      (hφ.comp (D.component i).contMDiff_toFun)
      (fun t => congrArg φ ((D.component i).periodic t))
  refine ⟨b, rfl, fun i t => θ i t + 1 / 2, fun i => (hθ i).add contDiff_const, fun i t => ?_,
    fun i t => ?_⟩
  · change θ i (t + 1) + 1 / 2 = θ i t + 1 / 2 + b i
    exact (congrArg (· + (1 / 2 : ℝ)) (hadd i t)).trans (by ring)
  · have hc : Circle.exp (2 * π * θ i t) = φ (D.component i t) := hexp i t
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · refine Prod.ext rfl ?_
      change φ (D.component i t) * Circle.exp (2 * π * (1 / 2 : ℝ)) =
        Circle.exp (2 * π * (θ i t + 1 / 2))
      rw [mul_add, Circle.exp_add, hc]
    · exact mfderiv_sectionMap_vertical hφ (D.component i t) middleHeight hc (1 : ℝ)

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- A loop avoiding the section is, at a height between `0` and `1` beyond it, the loop with the
parameter of the circle. -/
theorem exists_height_of_forall_ne {φ : F → Circle} (hφ : ContMDiff (𝓡 2) (𝓡 1) ∞ φ) {g : ℝ → F}
    (hg : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ g) (hgp : Periodic g 1)
    (hne : ∀ t, φ (g t) ≠ Circle.exp (2 * π * t)) :
    ∃ s : ℝ → openUnitInterval, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ s ∧ Periodic s 1 ∧
      ∀ t, φ (g t) * Circle.exp (2 * π * (s t : ℝ)) = Circle.exp (2 * π * t) := by
  obtain ⟨θ, b, hθ, hexp, hadd⟩ := exists_smooth_circle_lift (h := fun t => φ (g t))
    (hφ.comp hg) (fun t => congrArg φ (hgp t))
  have hfc : Continuous fun t => t - θ t := continuous_id.sub hθ.continuous
  have hnot : ∀ t (k : ℤ), t - θ t ≠ k := fun t k hk => hne t <| by
    rw [← hexp t]
    exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; linear_combination (-(2 * π)) * hk⟩
  set k := ⌊(0 : ℝ) - θ 0⌋
  have hmem : ∀ t, t - θ t - k ∈ Ioo (0 : ℝ) 1 := fun t => by
    refine ⟨?_, ?_⟩
    · by_contra hle
      obtain ⟨u, hu⟩ := intermediate_value_univ t 0 hfc
        (show (k : ℝ) ∈ Icc (t - θ t) (0 - θ 0) from ⟨by linarith, Int.floor_le _⟩)
      exact hnot u k hu
    · by_contra hle
      obtain ⟨u, hu⟩ := intermediate_value_univ 0 t hfc
        (show (k : ℝ) + 1 ∈ Icc (0 - θ 0) (t - θ t) from
          ⟨(Int.lt_floor_add_one _).le, by linarith⟩)
      exact hnot u (k + 1) (by push_cast; exact hu)
  have hb : b = 1 := by
    have h0 := hmem 0
    have h1 := hmem (0 + 1)
    rw [hadd] at h1
    have hlt : (0 : ℝ) < b := by linarith [h0.2, h1.1, h0.1, h1.2]
    have hlt' : (b : ℝ) < 2 := by linarith [h0.2, h1.1, h0.1, h1.2]
    norm_cast at hlt hlt'
    omega
  refine ⟨fun t => ⟨t - θ t - k, hmem t⟩, (ContMDiff.subtypeVal_comp_iff openUnitInterval _).1
    ((contDiff_id.sub hθ).sub contDiff_const).contMDiff, fun t => Subtype.ext ?_, fun t => ?_⟩
  · change t + 1 - θ (t + 1) - k = t - θ t - k
    rw [hadd, hb, Int.cast_one]; ring
  · rw [← hexp t, ← Circle.exp_add]
    exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩

/-- A loop avoiding the section has a graph knot inside the thickened surface. -/
theorem exists_knot_off_section {φ : F → Circle} (hφ : ContMDiff (𝓡 2) (𝓡 1) ∞ φ) {g : ℝ → F}
    (hg : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ g) (hgp : Periodic g 1)
    (hne : ∀ t, φ (g t) ≠ Circle.exp (2 * π * t)) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval), L.numComponents = 1 ∧
      ∀ i t, sectionMap φ (L.curve i t) = ((g t : X), Circle.exp (2 * π * t)) := by
  obtain ⟨s, hs, hsp, hsv⟩ := exists_height_of_forall_ne hφ hg hgp hne
  let c : ℝ → F × openUnitInterval := fun t => (g t, s t)
  have hc : ContMDiff 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ c := hg.prodMk hs
  have hΨc : ∀ t, sectionMap φ (c t) = ((g t : X), Circle.exp (2 * π * t)) := fun t =>
    Prod.ext rfl (hsv t)
  let Φ : Fin 1 → ℝ × ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun _ q => Bundle.zeroSection (EuclideanSpace ℝ (Fin 2) × ℝ) _ (c q.2)
  have hemb : ∀ i t, Skein.IsEmbeddedAt ((𝓡 2).prod 𝓘(ℝ)) Φ (i, (0 : ℝ), t) := fun i t => by
    refine ⟨fun h0 => ?_, fun j u e => ⟨Subsingleton.elim _ _, ?_⟩⟩
    · have h1 := mfderiv_comp (I' := (𝓡 2).prod 𝓘(ℝ)) t
        ((contMDiff_sectionMap hφ).mdifferentiableAt (x := c t) (by simp))
        (hc.mdifferentiableAt (x := t) (by simp))
      rw [show sectionMap φ ∘ c = fun t => ((g t : X), Circle.exp (2 * π * t)) from funext hΨc,
        mfderiv_prodMk (f := fun t => (g t : X))
          ((contMDiff_subtype_val.comp hg).mdifferentiableAt (n := ∞) (by simp))
          (contMDiff_circleTurn.mdifferentiableAt (by simp))] at h1
      have h2 := DFunLike.congr_fun h1 (1 : ℝ)
      have hv : mfderiv 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) c t (1 : ℝ) = 0 := h0
      have h3 : mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) (sectionMap φ) (c t)
          (mfderiv 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) c t (1 : ℝ)) = 0 := by
        rw [hv]
        exact map_zero _
      exact MobiusBand.mfderiv_circleExp_ne_zero t (congrArg Prod.snd (h2.trans h3))
    · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd
        ((hΨc t).symm.trans ((congrArg (sectionMap φ) e).trans (hΨc u))))
      refine ⟨-k, ?_⟩
      push_cast
      nlinarith [Real.two_pi_pos]
  obtain ⟨L, e, he⟩ := Skein.exists_isMemberAt (by simp) (s := (0 : ℝ))
    (fun _ => (Bundle.contMDiff_zeroSection ℝ _).comp (hc.comp contDiff_snd.contMDiff))
    (fun _ _ t => congrArg (Bundle.zeroSection (EuclideanSpace ℝ (Fin 2) × ℝ) _)
      (Prod.ext (hgp t) (hsp t))) hemb
  exact ⟨L, by simpa using Fintype.card_congr e, fun i t => by rw [he i t]; exact hΨc t⟩

/-- The twist of a colour under a change of parameter. -/
theorem map_colourTwist {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {A : Rˣ}
    {A' : R'ˣ} (hA : f A = A') (m n : ℤ) :
    f ↑(SkeinModule.colourTwist A m ^ n) = ↑(SkeinModule.colourTwist A' m ^ n) := by
  change ((Units.map (f : R →* R') (SkeinModule.colourTwist A m ^ n) : R'ˣ) : R') = _
  rw [map_zpow, SkeinModule.colourTwist, map_mul, map_zpow, map_zpow,
    show Units.map (f : R →* R') A = A' from Units.ext hA,
    show Units.map (f : R →* R') (-1) = -1 from Units.ext (by simp)]
  rfl

/-- **The span.** The threaded graph knot is a combination, with Laurent polynomials for
coefficients which do not depend on the parameter, of lifts of curve systems. -/
theorem exists_lift_combination [CompactSpace X] [ConnectedSpace X]
    (o : ManifoldOrientation (𝓡 2) X) {x₀ : X} {γ : FundamentalGroup X x₀}
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} (hL : IsGraphKnot x₀ γ L) (j : ℕ) :
    ∃ (m : ℕ) (a : Fin m → ℤ[T;T⁻¹]) (C : Fin m → CurveSystem X)
      (b : ∀ k, Fin (C k).numCurves → ℤ)
      (L' : Fin m → FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)),
      (∀ k, (C k).IsLift (b k) (L' k)) ∧ ∀ A : ℂˣ,
        SkeinModule.threadEach (o.prod TQFT.circleOrientation) A L
            (fun _ => Chebyshev.S ℂ (j : ℤ)) =
          ∑ k, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A (a k) •
            SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A (L' k) := by
  obtain ⟨hn, g₀, -, hg₀, -⟩ := id hL
  set i₀ : Fin L.numComponents := ⟨0, by omega⟩
  have hg₀e : g₀ = fun t => (L.curve i₀ t).1 := funext fun t => by rw [hg₀ i₀ t]
  have hg₀r : LoopRepresents g₀ γ := hg₀e ▸ hL.loopRepresents i₀
  have hg₀s : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ g₀ := hg₀e ▸ contMDiff_fst.comp (L.contMDiff_curve i₀)
  have hg₀p : Periodic g₀ 1 := hg₀e ▸ fun t => congrArg Prod.fst (L.periodic_curve i₀ t)
  -- a knot of the same class off a section
  obtain ⟨F, φ, g, hφ, hg, hgp, hgγ, hne⟩ := exists_loop_avoiding_section hg₀s hg₀p hg₀r
  obtain ⟨K, hK1, hKc⟩ := exists_knot_off_section hφ hg hgp hne
  set oX := o.prod TQFT.circleOrientation
  have hΨs := contMDiff_sectionMap (φ := φ) hφ
  set oF := oX.comap (sectionMap φ) (hΨs.of_le (by simp)) (bijective_differential_sectionMap hφ)
  have hΨo : IsOrientationPreserving oF oX (sectionMap φ) :=
    oX.isOrientationPreserving_comap _ _ _
  have hdeg : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by simp
  obtain ⟨n, hn'⟩ := GraphKnot.exists_threadEach_colour_eq (E := EuclideanSpace ℝ (Fin 2))
    (γ := γ) oX hdeg (f := id) (Diffeomorph.refl _ _ _).isLocalDiffeomorph injective_id
    hg₀r hgγ hg₀p (fun t => congrArg Subtype.val (hgp t)) hg₀s (contMDiff_subtype_val.comp hg)
    (L := L) (L' := K.map hΨs (injective_sectionMap φ) hΨo.injective_mfderiv) hn hK1 hg₀ hKc
  -- the expansion in the thickened surface over the Laurent polynomials
  choose D hD using fun q : Multicurve (𝓡 2) F => Quot.exists_rep q
  let c : Multicurve (𝓡 2) F → FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun q => (D q).flatLift
  set T₀ : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit with hT₀
  have hspan := SkeinModule.span_framedLifts_eq_top (o := oF) (R := ℤ[T;T⁻¹]) (A := T₀) (c := c)
    finrank_euclideanSpace_fin (isIntervalBundleWithZeroSection_prod (𝓡 2) F) fun q =>
      ⟨_, hD q, ⟨_, isIntervalBundleWithZeroSection_prod (𝓡 2) F⟩,
        Equiv.refl _, fun _ _ => rfl⟩
  set P : Fin K.numComponents → (ℤ[T;T⁻¹])[X] := fun _ => Chebyshev.S ℤ[T;T⁻¹] (j : ℤ)
  obtain ⟨m, a, q, hq⟩ := Submodule.mem_span_set'.1
    (hspan ▸ Submodule.mem_top (x := SkeinModule.threadEach oF T₀ K P))
  choose d hd using fun k => (q k).2
  choose b hb using fun k => exists_isLift_flatLift hφ (D (d k))
    hΨo.injective_mfderiv
  refine ⟨m, fun k => a k * ↑(SkeinModule.colourTwist T₀ (j : ℤ) ^ n), _, b, _, hb, fun A => ?_⟩
  -- change of coefficients
  set ev := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A
  let _ : Algebra ℤ[T;T⁻¹] ℂ := ev.toAlgebra
  have hA : algebraMap ℤ[T;T⁻¹] ℂ (T₀ : ℤ[T;T⁻¹]) = (A : ℂ) := by
    change ev (T₀ : ℤ[T;T⁻¹]) = (A : ℂ)
    simp [ev, hT₀]
  obtain ⟨e, he⟩ := SkeinModule.exists_baseChange_equiv oF (A := T₀) (A' := A) hA
  have hsmul : ∀ (r : ℤ[T;T⁻¹]) (y : SkeinModule oF ℤ[T;T⁻¹] T₀),
      e (1 ⊗ₜ (r • y)) = ev r • e (1 ⊗ₜ y) := fun r y => by
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ r, map_smul]
    rfl
  have hS : ∀ (R : Type) [CommRing R] (i : ℕ),
      (Chebyshev.S R (j : ℤ)).coeff i = ((Chebyshev.S ℤ (j : ℤ)).coeff i : R) := fun R _ i => by
    rw [← Chebyshev.map_S (Int.castRingHom R), coeff_map, eq_intCast]
  have hsub : ∀ (R : Type) [CommRing R],
      (Chebyshev.S R (j : ℤ)).support ⊆ (Chebyshev.S ℤ (j : ℤ)).support := fun R _ i hi => by
    rw [mem_support_iff, hS R i] at hi
    exact mem_support_iff.2 fun h => hi (by rw [h, Int.cast_zero])
  have hthread : e (1 ⊗ₜ SkeinModule.threadEach oF T₀ K P) =
      SkeinModule.threadEach oF A K fun _ => Chebyshev.S ℂ (j : ℤ) := by
    rw [SkeinModule.threadEach_eq_sum_of_subset K P (fun _ => hsub _),
      SkeinModule.threadEach_eq_sum_of_subset K (fun _ => Chebyshev.S ℂ (j : ℤ))
        (fun _ => hsub _), TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsmul, he, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    change ev ((Chebyshev.S ℤ[T;T⁻¹] (j : ℤ)).coeff (i c)) = (Chebyshev.S ℂ (j : ℤ)).coeff (i c)
    rw [hS, hS ℂ, map_intCast]
  rw [hn' ℂ A (j : ℤ), ← map_colourTwist ev (A := T₀) hA]
  refine (congrArg (ev _ • ·) (SkeinModule.threadEach_map (A := A) K
    (fun _ => Chebyshev.S ℂ (j : ℤ)) hΨs (injective_sectionMap φ) hΨo)).trans ?_
  show ev _ • SkeinModule.map ℂ A hΨs (injective_sectionMap φ) hΨo _ = _
  rw [← hthread, ← hq, TensorProduct.tmul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsmul, ← hd k, he, map_smul, SkeinModule.map_mk, smul_smul, ← map_mul, mul_comm]

end Canon

end
