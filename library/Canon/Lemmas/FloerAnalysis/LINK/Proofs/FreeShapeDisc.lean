/-
The discs of the shape of a disc of index one are discs of index one of a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeConfined
import Canon.Lemmas.FloerAnalysis.LINK.FreeLift
import Canon.Lemmas.FloerAnalysis.LINK.FreePositivity
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeProjectionDisc
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The disc of the pair over a disc of the diagram

A disc of the pair that is smooth inside and has the shape of a holomorphic disc `v` is
holomorphic: the projection intertwines the paths, and so do the inner coordinate and, with two
points in the disc, the sum and the product, which are the sum times a rational function of the
time; the removable singularity settles the poles.  The centre is never one of its points, so the
class has no multiplicity in the lens, away from the coordinate it has those of the class of `v`,
and its index is one when that of `v` is.

## Main results

* `FloerAnalysis.Link.IsFreeShape.isHolomorphicDisk`: the equation.
* `FloerAnalysis.Link.IsFreeShape.point_notMem`: the centre is no point of it.
* `FloerAnalysis.Link.IsFreeShape.exists_class`: its class.
-/

open Set Metric Filter Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

open GLUA (mapDeriv valueDeriv)
open GLUB (flatPath)

/-- The point of the quadrant of a point of the unit disc is a holomorphic function of it. -/
theorem differentiableAt_quadrantTime_stripInv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun y => quadrantTime ((stripInv y).re, (stripInv y).im)) z := by
  have hs : DifferentiableAt ℂ stripInv z :=
    differentiableOn_stripInv.differentiableAt (isOpen_ball.mem_nhds hz)
  have he : (fun y => quadrantTime ((stripInv y).re, (stripInv y).im)) =
      fun y => Complex.I * Complex.exp (-(π / 2 : ℝ) * Complex.I * stripInv y) := funext fun y => by
    conv_rhs => rw [← Complex.re_add_im (stripInv y), mul_comm ((stripInv y).im : ℂ) Complex.I]
    rfl
  rw [he]
  exact ((hs.const_mul _).cexp).const_mul _

/-- The derivative of a function of a map of the plane into a manifold. -/
theorem fderiv_comp_valueDeriv {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] {f : ℂ → M} {F : M → ℂ} {z : ℂ}
    (hF : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) F (f z))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f z) (w : ℂ) :
    fderiv ℝ (F ∘ f) z w = valueDeriv F (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f z w) := by
  rw [← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun (mfderiv_comp z hF hf) w

section Coordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ} {β : ℝ → ℝ} {ρ : ℝ}

omit [RiemannSurface X] in
/-- Where both regions meet the sum is not near zero. -/
theorem two_mul_le_norm_pairSum (hρ' : 4 * ρ ≤ 1) (hρ : 0 < ρ) (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0)
    {y : SymmetricProductSpace X (d + 1)} (hy : y ∈ pairRegion c β ρ ∩ innerRegion c ρ) :
    2 * ρ ≤ ‖pairSum β (discValues c 1 y)‖ := by
  obtain ⟨-, w, hw, hw1, hwZ⟩ := pairRegion_sum hρ' hI h0 hy.1
  rw [freeProjection_of_inner (by linarith) h1 h0 hy.2] at hw
  rw [← hwZ]
  exact le_norm_of_mem_coordOuter
    (((Stab.mem_splitChart_source _ _ _).1 (OpenPartialHomeomorph.map_target _ hy.2.1)).1 w hw)
    hw1.1

end Coordinates

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t C : ℝ} {a : Bool} {F : Finset ℂ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {x : Fin (2 * F.card) → ℝ}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  (hM : IsFreeNeckModel S τ η O O' t h χ β A' J') (htC : 12 * C * t ≤ 1)
  (hB : IsDiscBound S O a τ η F x v C) (hF : ↑F ⊆ quadrant)
  (hN : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x z = 0 ↔ z ∈ F)
  (hu : IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ x v u)

include hM htC hB hF hN hu

/-- **The equation.**  A disc of the shape of a holomorphic disc is holomorphic. -/
theorem IsFreeShape.isHolomorphicDisk (hOo : IsOpen O) (hOnd : ∀ x ∈ O, (points x).Nodup)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin P.D.d → ℂ) J v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) ∞ (diskExtension u) (ball 0 1)) :
    IsHolomorphicDisk 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J' u := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨-, -, -, -, hρ4, -⟩ := small_facts hM.pos hM.lt_half hB.one_lt htC
  set c := S.coord
  set ρ := t ^ 10
  set U := diskExtension u
  set V := diskExtension v
  set π' := freeProjection (d := P.D.d) c β ρ
  set Pf : SymmetricProductSpace P.D.Surface (P.D.d + 1) → ℂ := fun y => (discValues c 1 y).prod
  set Zf : SymmetricProductSpace P.D.Surface (P.D.d + 1) → ℂ := fun y =>
    pairSum β (discValues c 1 y)
  set G : ℂ → ℂ := fun y => quadrantTime ((stripInv y).re, (stripInv y).im) with hG
  have hPo : IsOpen (pairRegion (d := P.D.d) c β ρ) :=
    isOpen_pairRegion hM.contDiff_beta hρ hM.beta_one
  have hπ := contMDiffOn_freeProjection (c := c) (d := P.D.d) hρ hρ' hM.contDiff_beta hM.beta_one
    hM.beta_zero
  -- the time of an inner point
  have htime : ∀ y ∈ ball (0 : ℂ) 1, ((stripInv y).re, (stripInv y).im) ∈ interior strip ∧
      stripForm u ((stripInv y).re, (stripInv y).im) = U y ∧
      stripForm v ((stripInv y).re, (stripInv y).im) = V y ∧
      stripCoordinate y = (stripInv y).re := fun y hy => by
    have hy1 := mem_ball_zero_iff.1 hy
    have hI : (stripInv y).re ∈ Ioo (0 : ℝ) 1 :=
      ⟨re_stripInv_pos hy1, re_stripInv_lt_one hy1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [strip, interior_prod_eq, interior_Icc, interior_univ]
      exact ⟨hI, mem_univ _⟩
    · show diskExtension u (stripMap (((stripInv y).re : ℂ) + (stripInv y).im * Complex.I)) = _
      rw [Complex.re_add_im, HeegaardFloer.stripMap_stripInv hy1]
    · show diskExtension v (stripMap (((stripInv y).re : ℂ) + (stripInv y).im * Complex.I)) = _
      rw [Complex.re_add_im, HeegaardFloer.stripMap_stripInv hy1]
    · conv_lhs => rw [← HeegaardFloer.stripMap_stripInv hy1]
      exact StripDisc.stripCoordinate_stripMap hI
  have hUc : ∀ {y}, y ∈ ball (0 : ℂ) 1 → ContinuousAt U y := fun hy =>
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hy)).continuousAt
  have hUd : ∀ {y}, y ∈ ball (0 : ℂ) 1 →
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) U y := fun hy =>
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have hmem : ∀ {y}, y ∈ ball (0 : ℂ) 1 → U y ∈ pairRegion c β ρ ∪ innerRegion c ρ :=
    fun {y} hy => by
      rw [← (htime y hy).2.1]
      exact hu.mem _ (interior_subset (htime y hy).1)
  have hproj : ∀ {y}, y ∈ ball (0 : ℂ) 1 → π' (U y) = V y := fun {y} hy => by
    obtain ⟨hq, hqu, hqv, -⟩ := htime y hy
    rw [← hqu, ← hqv]
    exact hu.projection _ (interior_subset hq)
  have hGq : ∀ {y}, y ∈ ball (0 : ℂ) 1 → G y ∈ closedQuadrant := fun {y} hy =>
    (quadrantTime_mem (interior_subset (htime y hy).1)).1
  have hNc : ∀ {y}, y ∈ ball (0 : ℂ) 1 →
      DifferentiableAt ℂ (fun y => freePoly (innerWeight a τ) x (G y)) y ∧
        DifferentiableAt ℂ (fun y => freePoly (innerWeight a τ) x (-G y)) y := fun {y} hy => by
    have hd : Differentiable ℂ (freePoly (innerWeight a τ) x) := by
      unfold freePoly
      fun_prop
    exact ⟨hd.differentiableAt.comp y (differentiableAt_quadrantTime_stripInv hy),
      hd.differentiableAt.comp y (differentiableAt_quadrantTime_stripInv hy).neg⟩
  have hQd : ∀ {y}, y ∈ ball (0 : ℂ) 1 → freePoly (innerWeight a τ) x (G y) ≠ 0 →
      DifferentiableAt ℂ (fun y => freeQuotient (innerWeight a τ) x (G y)) y := fun hy hne =>
    (hNc hy).2.div (hNc hy).1 hne
  -- the failure of the equation
  set D : ℂ → ℂ →L[ℝ] (Fin (P.D.d + 1) → ℂ) := fun y =>
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) U y
  set W : ℂ → Fin (P.D.d + 1) → ℂ := fun y =>
    D y Complex.I - flatPath J' (stripInv y).re (U y) (D y 1) with hWdef
  have hW0 : ∀ y ∈ ball (0 : ℂ) 1, mapDeriv (e := P.D.d) π' (U y) (W y) = 0 := by
    intro y hy
    obtain ⟨hq, hqu, -, hs⟩ := htime y hy
    have hint : ∀ w, mapDeriv (e := P.D.d) π' (U y) (flatPath J' (stripInv y).re (U y) w) =
        flatPath J (stripInv y).re (π' (U y)) (mapDeriv (e := P.D.d) π' (U y) w) := by
      intro w
      rw [← hqu]
      by_cases hin : stripForm u ((stripInv y).re, (stripInv y).im) ∈ innerRegion c ρ
      · exact ((hM.eventually_intertwines_inner htC hB hN hu hq hin).self_of_nhds w).1
      · exact ((hM.eventually_intertwines_pair htC hB hF hN hu hOo hOnd hq
          ((hu.mem _ (interior_subset hq)).resolve_right hin) hin).2.self_of_nhds w).1
    have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin P.D.d → ℂ) V y =
        (mapDeriv (e := P.D.d) π' (U y)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) U y) := by
      rw [(show V =ᶠ[𝓝 y] π' ∘ U from (isOpen_ball.eventually_mem hy).mono fun z hz =>
        (hproj hz).symm).mfderiv_eq]
      exact mfderiv_comp y ((hπ.contMDiffAt ((hPo.union isOpen_innerRegion).mem_nhds
        (hmem hy))).mdifferentiableAt (by simp)) (hUd hy)
    have heq := hv.2 y hy
    rw [hd, hs] at heq
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    exact (heq.trans (congrArg (fun p => flatPath J (stripInv y).re p
      (mapDeriv (e := P.D.d) π' (U y) (D y 1))) (hproj hy).symm)).trans (hint _).symm
  -- a function that intertwines is holomorphic where it kills the failure
  have hkill : ∀ {Φ : SymmetricProductSpace P.D.Surface (P.D.d + 1) → ℂ} {y}, y ∈ ball (0 : ℂ) 1 →
      MDifferentiableAt 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) 𝓘(ℝ, ℂ) Φ (U y) →
      (∀ w, valueDeriv Φ (U y) (flatPath J' (stripInv y).re (U y) w) =
        Complex.I * valueDeriv Φ (U y) w) →
      (DifferentiableAt ℂ (Φ ∘ U) y ↔ valueDeriv Φ (U y) (W y) = 0) := by
    intro Φ y hy hΦ hint
    have e1 : ∀ w, fderiv ℝ (Φ ∘ U) y w = valueDeriv Φ (U y) (D y w) :=
      fderiv_comp_valueDeriv hΦ (hUd hy)
    have e : fderiv ℝ (Φ ∘ U) y Complex.I =
        Complex.I • fderiv ℝ (Φ ∘ U) y 1 + valueDeriv Φ (U y) (W y) := by
      rw [e1, e1, smul_eq_mul, ← hint, ← map_add, hWdef, add_sub_cancel]
    rw [differentiableAt_complex_iff_differentiableAt_real, e]
    simp [(hΦ.comp y (hUd hy)).differentiableAt]
  -- the product off the poles
  have hprod : ∀ {y}, y ∈ ball (0 : ℂ) 1 → U y ∈ pairRegion c β ρ → U y ∉ innerRegion c ρ →
      freePoly (innerWeight a τ) x (G y) ≠ 0 → DifferentiableAt ℂ (Pf ∘ U) y := by
    intro y hy hp hin hne
    obtain ⟨hq, hqu, -, -⟩ := htime y hy
    have hint := (hM.eventually_intertwines_pair htC hB hF hN hu hOo hOnd hq (hqu ▸ hp)
      (hqu ▸ hin)).2
    rw [hqu] at hint
    have hZd : MDifferentiableAt 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) 𝓘(ℝ, ℂ) Zf (U y) :=
      ((contMDiffOn_discSum hρ hM.contDiff_beta hM.beta_one).contMDiffAt
        (hPo.mem_nhds hp)).mdifferentiableAt (by simp)
    have hZ : DifferentiableAt ℂ (Zf ∘ U) y :=
      (hkill hy hZd fun w => (hint.self_of_nhds w).2.2).2
        (valueDeriv_pairSum_eq_zero hρ hρ' hM.contDiff_beta hM.beta_one hM.beta_zero hp
          (pairRegion_sum hρ4 hM.beta_mem hM.beta_zero hp).1 (hW0 y hy))
    refine ((hZ.mul (hQd hy hne)).const_mul
      (((t ^ 40 : ℝ) : ℂ) * innerSign a)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy, (hUc hy).eventually_mem (hPo.mem_nhds hp),
      (hNc hy).1.continuousAt.eventually_ne hne] with z hz hzp hzN
    obtain ⟨hzq, hzu, -, -⟩ := htime z hz
    have := hu.prod_eq (interior_subset hzq) (hzu.symm ▸ hzp) hzN
    rwa [hzu] at this
  refine ⟨hsm, fun z hz => ?_⟩
  obtain ⟨hq, hqu, -, hs⟩ := htime z hz
  suffices hWz : W z = 0 by
    rw [hs]
    exact sub_eq_zero.1 hWz
  by_cases hin : U z ∈ innerRegion c ρ
  · have hnF : G z ∉ F := fun hGF => by
      have := point_notMem_freeProjection hρ hρ' hM.beta_one hM.beta_zero hin
      rw [← hqu, hu.projection _ (interior_subset hq)] at this
      exact this ((hB.cross _ (interior_subset hq)).2 hGF)
    have hne : freePoly (innerWeight a τ) x (G z) ≠ 0 := fun e => hnF ((hN _ (hGq hz)).1 e)
    have hId : MDifferentiableAt 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) 𝓘(ℝ, ℂ) (innerValue c ρ) (U z) :=
      (contMDiffOn_innerValue.contMDiffAt
        (isOpen_innerRegion.mem_nhds hin)).mdifferentiableAt (by simp)
    have hint := hM.eventually_intertwines_inner htC hB hN hu hq (hqu ▸ hin)
    rw [hqu] at hint
    refine eq_zero_of_inner_deriv hρ' hM.beta_one hM.beta_zero hin (hW0 z hz)
      ((hkill hz hId fun w => (hint.self_of_nhds w).2).1 ?_)
    refine ((hQd hz hne).const_mul (((t ^ 40 : ℝ) : ℂ) * innerSign a)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz,
      (hUc hz).eventually_mem (isOpen_innerRegion.mem_nhds hin)] with y hy hyi
    obtain ⟨hyq, hyu, -, -⟩ := htime y hy
    obtain ⟨hmemb, -, -⟩ := Stab.snd_splitChart_symm_spec _ _ _ hyi.1
    show innerValue c ρ (U y) = _
    rw [innerValue, hu.inner _ (interior_subset hyq) (hyu ▸ hyi) _ (hyu ▸ hmemb) hyi.2.2,
      innerQuotient_eq, mul_assoc]
  have hp := (hmem hz).resolve_right hin
  obtain ⟨hsmall, hint⟩ := hM.eventually_intertwines_pair htC hB hF hN hu hOo hOnd hq (hqu ▸ hp)
    (hqu ▸ hin)
  rw [hqu] at hsmall hint
  have hPd : MDifferentiableAt 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) 𝓘(ℝ, ℂ) Pf (U z) :=
    (contMDiffOn_discProd.contMDiffAt (hPo.mem_nhds hp)).mdifferentiableAt (by simp)
  refine eq_zero_of_pair_deriv hρ hρ' hM.contDiff_beta hM.beta_one hM.beta_zero hM.beta_mem
    hM.deriv_beta hp (pairRegion_sum hρ4 hM.beta_mem hM.beta_zero hp).1 hsmall (hW0 z hz)
    ((hkill hz hPd fun w => (hint.self_of_nhds w).2.1).1 ?_)
  by_cases hne : freePoly (innerWeight a τ) x (G z) ≠ 0
  · exact hprod hz hp hin hne
  -- a pole: the sum is zero there and the times nearby are no poles
  push Not at hne
  have hGF : G z ∈ F := (hN _ (hGq hz)).1 hne
  have hZ0 : Zf (U z) = 0 := by
    obtain ⟨p, q, r, -, -, -, hr, hZt, -, hpts, hval⟩ :=
      exists_cons_of_mem_pairRegion hρ4 hM.beta_mem hM.beta_zero hp
    have hc0 := (hB.cross _ (interior_subset hq)).2 hGF
    rw [← hu.projection _ (interior_subset hq), hqu, hpts, Multiset.mem_cons] at hc0
    rcases hc0 with hc0 | hc0
    · show pairSum β (discValues c 1 (U z)) = 0
      rw [hval, ← (c.coord 0).right_inv hZt, ← hc0, c.coord_point 0]
    · have hd2 : c.point 0 ∈ coordDisc c 2 := ⟨c.point_mem 0, by
        rw [mem_preimage, c.coord_point 0]; exact mem_ball_self two_pos⟩
      exact absurd (subset_closure hd2) (hr _ hc0)
  have hZlt : ∀ᶠ y in 𝓝 z, ‖Zf (U y)‖ < 2 * ρ := by
    refine ((((contMDiffOn_discSum hρ hM.contDiff_beta hM.beta_one).continuousOn.continuousAt
      (hPo.mem_nhds hp)).comp (hUc hz)).norm).eventually (eventually_lt_nhds ?_)
    show ‖Zf (U z)‖ < 2 * ρ
    rw [hZ0, norm_zero]
    linarith
  have hfin : {y | y ∈ ball (0 : ℂ) 1 ∧ G y ∈ F}.Finite := by
    refine Set.Finite.of_finite_image (F.finite_toSet.subset (image_subset_iff.2 fun y hy => hy.2))
      fun y hy y' hy' he => ?_
    have e := congrArg stripTime he
    rw [hG, stripTime_quadrantTime (interior_subset (htime y hy.1).1),
      stripTime_quadrantTime (interior_subset (htime y' hy'.1).1)] at e
    rw [← HeegaardFloer.stripMap_stripInv (mem_ball_zero_iff.1 hy.1),
      ← HeegaardFloer.stripMap_stripInv (mem_ball_zero_iff.1 hy'.1)]
    exact congrArg stripMap (Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e))
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    ((hPd.comp z (hUd hz)).differentiableAt.continuousAt)).differentiableAt
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz),
    nhdsWithin_le_nhds ((hUc hz).eventually_mem (hPo.mem_nhds hp)), nhdsWithin_le_nhds hZlt,
    nhdsWithin_le_nhds ((hfin.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds (by simp)),
    self_mem_nhdsWithin] with y hy hyp hyZ hyF hyz
  refine hprod hy hyp (fun hyi => ?_) fun e => hyF ⟨⟨hy, (hN _ (hGq hy)).1 e⟩, hyz⟩
  exact not_le.2 hyZ (two_mul_le_norm_pairSum hρ4 hρ hM.beta_mem hM.beta_one hM.beta_zero
    ⟨hyp, hyi⟩)

/-- **The centre is no point of the disc.** -/
theorem IsFreeShape.point_notMem
    (hneg : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x (-z) ≠ 0) {q : ℝ × ℝ}
    (hq : q ∈ strip) : S.coord.point 0 ∉ points (stripForm u q) := by
  classical
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  set c := S.coord
  intro hmem
  have h0 : c.point 0 ∈ coordDisc c (2 * t ^ 10) := ⟨c.point_mem 0, by
    rw [mem_preimage, c.coord_point 0]; exact mem_ball_self (by positivity)⟩
  by_cases hin : stripForm u q ∈ innerRegion c (t ^ 10)
  · obtain ⟨-, -, huniq⟩ := Stab.snd_splitChart_symm_spec _ _ _ hin.1
    have hd : c.point 0 ∈ coordDisc c (t ^ 10) := ⟨c.point_mem 0, by
      rw [mem_preimage, c.coord_point 0]; exact mem_ball_self hρ⟩
    have hval := hu.inner q hq hin _ hmem hd
    have hF' : quadrantTime q ∉ F := fun hqF => by
      have := point_notMem_freeProjection hρ hρ' hM.beta_one hM.beta_zero hin
      rw [hu.projection q hq] at this
      exact this ((hB.cross q hq).2 hqF)
    have hcl := (quadrantTime_mem hq).1
    rw [c.coord_point 0, innerQuotient_eq, freeQuotient, eq_comm, mul_eq_zero, mul_eq_zero,
      div_eq_zero_iff] at hval
    rcases hval with hl | hσ | hn | hd
    · exact (pow_pos hM.pos 40).ne' (Complex.ofReal_eq_zero.1 hl)
    · cases a <;> simp [innerSign] at hσ
    · exact hneg _ hcl hn
    · exact hF' ((hN _ hcl).1 hd)
  · obtain ⟨-, -, hlo⟩ := hu.pair_facts hM htC hB hF hN hq ((hu.mem q hq).resolve_right hin) hin
    have hd : c.point 0 ∈ coordDisc c 1 := coordDisc_mono c hρ' h0
    have h0' : (0 : ℂ) ∈ discValues c 1 (stripForm u q) :=
      Multiset.mem_map.2 ⟨_, Multiset.mem_filter.2 ⟨hmem, hd⟩, c.coord_point 0⟩
    rw [Multiset.prod_eq_zero h0', norm_zero] at hlo
    have := pow_pos hM.pos 40
    have : 0 < 1 / C := one_div_pos.2 (by linarith [hB.one_lt])
    nlinarith

open Classical in
/-- **The class.**  Over a disc of index one with the domain `g` a disc of the shape is a disc of
index one, without multiplicity in the lens, with the domain `g` changed in the three regions. -/
theorem IsFreeShape.exists_class (hτ : 0 < τ) (hOo : IsOpen O)
    (hOnd : ∀ x ∈ O, (points x).Nodup)
    (hneg : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x (-z) ≠ 0) {x₀ y₀ : P.D.Generator}
    {ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x₀.1 y₀.1}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x₀.1 y₀.1 ψ)
    (hψ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ 1) {g : P.D.Surface → ℤ}
    (hg : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) ψ g)
    (hW : IsWhitneyDisk (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x₀, a)).1
      (freeGenerators S.target S.disjoint h (y₀, a)).1 u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) ∞ (diskExtension u) (ball 0 1)) :
    ∃ (φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
        (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
        (freeGenerators S.target S.disjoint h (x₀, a)).1
        (freeGenerators S.target S.disjoint h (y₀, a)).1) (V : Fin 3 → ℤ),
      V 0 = 0 ∧ V 1 + V 2 = g (S.coord.point 0) ∧
      IsMaslovIndex (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper) φ 1 ∧
      IsDomain (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint h).addPair.upper) φ
        (freeDomain S.coord τ (t ^ 40) g V) ∧
      u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
        (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
        (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
        (freeGenerators S.target S.disjoint h (x₀, a)).1
        (freeGenerators S.target S.disjoint h (y₀, a)).1 φ := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨-, hvW, hvc, hvh⟩ := hv
  set c := S.coord
  set D' := freePairData S.target S.disjoint h
  set φ : WhitneyClass (torus (range ∘ D'.addPair.lower)) (torus (range ∘ D'.addPair.upper))
    (freeGenerators S.target S.disjoint h (x₀, a)).1
    (freeGenerators S.target S.disjoint h (y₀, a)).1 := Quot.mk _ ⟨u, hW⟩
  have hmod : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J' (torus (range ∘ D'.addPair.lower))
      (torus (range ∘ D'.addPair.upper)) (freeGenerators S.target S.disjoint h (x₀, a)).1
      (freeGenerators S.target S.disjoint h (y₀, a)).1 φ :=
    ⟨hM.isPath.1, hW, rfl, hu.isHolomorphicDisk hM htC hB hF hN hOo hOnd hvh hsm⟩
  -- the disc on the closed disc
  have hstrip : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ Complex.I → z ≠ -Complex.I →
      ((stripInv z).re, (stripInv z).im) ∈ strip ∧
        stripForm u ((stripInv z).re, (stripInv z).im) = diskExtension u z ∧
        stripForm v ((stripInv z).re, (stripInv z).im) = diskExtension v z := fun z hz h1 h2 => by
    have e : stripMap (((stripInv z).re : ℂ) + (stripInv z).im * Complex.I) = z := by
      rw [Complex.re_add_im, StripDisc.stripMap_stripInv h1 h2]
    exact ⟨⟨StripDisc.re_stripInv_mem hz, mem_univ _⟩, congrArg (diskExtension u) e,
      congrArg (diskExtension v) e⟩
  have hend : ∀ z, (hz : z ∈ closedBall (0 : ℂ) 1) → z = Complex.I ∨ z = -Complex.I →
      ∃ g₀ : P.D.Generator, diskExtension u z = (freeGenerators S.target S.disjoint h (g₀, a)).1 ∧
        diskExtension v z = g₀.1 := fun z hz hzI => by
    rw [StripDisc.diskExtension_apply hz, StripDisc.diskExtension_apply hz]
    rcases hzI with h1 | h1
    · exact ⟨y₀, hW.2.1 _ h1, hvW.2.1 _ h1⟩
    · exact ⟨x₀, hW.1 _ h1, hvW.1 _ h1⟩
  have hdv : ∀ z ∈ closedBall (0 : ℂ) 1,
      diskExtension v z = freeProjection c β (t ^ 10) (diskExtension u z) := fun z hz => by
    by_cases hzI : z = Complex.I ∨ z = -Complex.I
    · obtain ⟨g₀, e1, e2⟩ := hend z hz hzI
      rw [e1, e2, (hM.freeGenerators_projection g₀ a).2]
    · obtain ⟨hq, e1, e2⟩ := hstrip z hz (fun e => hzI (Or.inl e)) fun e => hzI (Or.inr e)
      rw [← e1, ← e2, hu.projection _ hq]
  have hnone : ∀ z ∈ closedBall (0 : ℂ) 1, c.point 0 ∉ points (diskExtension u z) := fun z hz => by
    by_cases hzI : z = Complex.I ∨ z = -Complex.I
    · obtain ⟨g₀, e1, -⟩ := hend z hz hzI
      rw [e1, coe_freeGenerators, points_appendPoint, Multiset.mem_cons, not_or]
      constructor
      · intro e
        have ht : ((t ^ 40 : ℝ) : ℂ) * (if a then -1 else 1) ∈ (c.coord 0).target := by
          rw [S.target, mem_ball_zero_iff]
          have := h.small
          have := h.le_one
          cases a <;> simp [abs_of_pos hM.pos] <;> linarith
        have e' := congrArg (c.coord 0) e
        rw [c.coord_point 0, freePoint, (c.coord 0).right_inv ht] at e'
        have e'' := e'.symm
        cases a <;> simp [hM.pos.ne'] at e''
      · intro hm
        obtain ⟨p, hp, hpg⟩ := g₀.2.1
        rw [← hpg] at hm
        obtain ⟨i, hi⟩ := mem_points_mk.1 hm
        exact notMem_of_mem_source S.disjoint (c.point_mem 0)
          (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi ▸ hp i⟩)))
    · obtain ⟨hq, e1, -⟩ := hstrip z hz (fun e => hzI (Or.inl e)) fun e => hzI (Or.inr e)
      rw [← e1]
      exact hu.point_notMem hM htC hB hF hN hneg hq
  have hiff := fun {p} hp hp' hp2 n => hM.isClassMultiplicity_iff_of_projection hmod hvW hvc
    (fun z hz => hM.diskExtension_mem_regions hW hu.mem hz) hdv (q := p) hp hp' hp2 n
  -- the domain
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨φ₀, g₀, e, V, hg₀, -, hV, hdom⟩ :=
    exists_class_of_free S.target S.disjoint h hτ hf
  obtain ⟨-, -, hin⟩ := freeDomain_values S.target S.disjoint h hτ hg₀ e V
  have hold : EqOn (fun p => g₀ p + e) g (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) :=
    eqOn_of_multiplicity_iff S.target S.disjoint h hτ hg₀ hdom hg fun p hp hp' hp2 n =>
      hiff hp hp' hp2 n
  have hdom' : IsDomain (range ∘ D'.addPair.lower) (range ∘ D'.addPair.upper) φ
      (freeDomain c τ (t ^ 40) g V) :=
    hdom.congr (freeDomain_congr S.target S.disjoint h hold V)
  have hV0 : V 0 = 0 := by
    obtain ⟨h0, -, -⟩ := centres_mem_freeRegion hτ (c := c) (l := t ^ 40)
    have hm : IsClassMultiplicity (range ∘ D'.addPair.lower) (range ∘ D'.addPair.upper) (c.point 0)
        φ 0 := by
      refine ⟨u, hW, rfl, ∅, fun _ => 0, fun z hz => ⟨?_, by simp⟩, by simp, by simp⟩
      rintro ⟨p, hp, i, hi⟩
      exact absurd (hp ▸ mem_points_mk.2 ⟨i, hi⟩) (hnone z hz)
    rw [← hin 0 _ h0]
    exact ((hdom _ (freeRegion_subset_offCurves S.target S.disjoint h hτ 0 h0) _).1 hm).symm
  have hbase : g₀ (c.point 0) + e = g (c.point 0) :=
    hold (source_subset_offCurves S.disjoint (c.point_mem 0))
  have hV' : V 1 + V 2 = g (c.point 0) + 0 + V 0 + a.toNat - a.toNat := by linarith
  obtain ⟨ν, hν⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex
    D'.addPair.isCurveFamily_lower D'.addPair.isCurveFamily_upper D'.addPair.crosses φ).exists
  have hν1 := isMaslovIndex_free S.target S.disjoint h hτ hg hV'
    (show IsDomain (range ∘ D'.addPair.lower) (range ∘ D'.addPair.upper) φ
      (freeDomain c τ (t ^ 40) (fun p => g p + 0) V) by simpa using hdom') hψ hν
  refine ⟨φ, V, hV0, by linarith, ?_, hdom', hmod⟩
  obtain rfl : ν = 1 := by rw [hν1, hV0]; ring
  exact hν

end FloerAnalysis.Link

end
