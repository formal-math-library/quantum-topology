/-
Lifts of local diffeomorphisms of surfaces with boundary to their doubles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Filling.Manifold
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Partial lifts to doubles

A surface `S` in `X × ℝ` onto a level set `t² = h x` doubles the surface `X`.  A map between two
such surfaces which, near a point, lies over a local diffeomorphism `φ` of the surfaces doubled and
keeps the sign of `t` is there the restriction of `(x, t) ↦ (φ x, r x * t)` for a positive smooth
`r`: so it is smooth with bijective differential and it preserves orientation.

## Main results

* `DefectTQFT.FRS.IsDoubling.exists_over`: the point over a point with a given sign.
* `DefectTQFT.FRS.IsDoubling.lift_spec`: maps over local diffeomorphisms.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- Near a boundary point where both are regular, two equations of the boundary differ by a
positive smooth factor. -/
theorem exists_eventually_eq_mul {x : M} (hx : (𝓡∂ n).IsBoundaryPoint x) {h h' : M → ℝ}
    (hs : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ y, 0 ≤ h y)
    (hzero : ∀ y, (𝓡∂ n).IsBoundaryPoint y → h y = 0)
    (hreg : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hs' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h') (hnn' : ∀ y, 0 ≤ h' y)
    (hzero' : ∀ y, (𝓡∂ n).IsBoundaryPoint y → h' y = 0)
    (hreg' : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h' x ≠ 0) :
    ∃ q : M → ℝ, ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ q x ∧ 0 < q x ∧
      ∀ᶠ y in 𝓝 x, h' y = q y * h y := by
  obtain ⟨ε, hε, G, hG, hGy⟩ := exists_halfBall_eq_coord_mul hx hs hnn hzero hreg
  obtain ⟨ε', hε', G', hG', hGy'⟩ := exists_halfBall_eq_coord_mul hx hs' hnn' hzero' hreg'
  set φ := extChartAt (𝓡∂ n) x with hφ
  set K : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y 0} ∩ ball (φ x) (min ε ε') with hKdef
  have hK : K ⊆ {y | 0 ≤ y 0} ∩ ball (φ x) ε :=
    inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  have hK' : K ⊆ {y | 0 ≤ y 0} ∩ ball (φ x) ε' :=
    inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
  set O : Set M := φ.source ∩ φ ⁻¹' ball (φ x) (min ε ε') with hO
  have hOK : ∀ y ∈ O, φ y ∈ K := fun y hy => by
    refine ⟨?_, hy.2⟩
    have := extChartAt_target_subset_range (I := 𝓡∂ n) x (φ.map_source hy.1)
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hOn : O ∈ 𝓝 x :=
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball).mem_nhds ⟨mem_extChartAt_source x, mem_ball_self (lt_min hε hε')⟩
  have hxK : φ x ∈ K := hOK x (mem_of_mem_nhds hOn)
  refine ⟨fun y => G' (φ y) / G (φ y), ?_,
    div_pos (hGy' _ (hK' hxK)).2.1 (hGy _ (hK hxK)).2.1, ?_⟩
  · have hq : ContDiffOn ℝ ∞ (fun z => G' z / G z) K :=
      (hG'.mono hK').div (hG.mono hK) fun z hz => (hGy z (hK hz)).2.1.ne'
    exact ((hq.contMDiffOn.comp ((contMDiffOn_extChartAt (x := x)).mono fun y hy => by
      simpa [hφ] using hy.1) hOK) x (mem_of_mem_nhds hOn)).contMDiffAt hOn
  · filter_upwards [hOn] with y hy
    obtain ⟨-, hpos, heq⟩ := hGy _ (hK (hOK y hy))
    obtain ⟨-, -, heq'⟩ := hGy' _ (hK' (hOK y hy))
    rw [φ.left_inv hy.1] at heq heq'
    rw [heq, heq']
    field_simp

end Manifold.HalfSpace

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {oX : Manifold.Orientation (𝓡∂ 2) X}
  {S : BordismB.ClosedOrientedManifold 2}

namespace IsDoubling

variable {h : X → ℝ} {i : C(S.carrier, X × ℝ)} (hd : IsDoubling oX h S i)
include hd

theorem snd_eq_zero_iff (s : S.carrier) : (i s).2 = 0 ↔ (i s).1 ∈ (𝓡∂ 2).boundary X := by
  rw [← hd.isBoundaryDefining.eq_zero_iff, ← hd.incl_level, sq_eq_zero_iff]

theorem dense_snd_ne_zero : Dense {s | (i s).2 ≠ 0} :=
  Manifold.HalfSpace.dense_setOf_snd_ne_zero hd.isBoundaryDefining.contMDiff
    (fun y hy => (hd.isBoundaryDefining.eq_zero_iff y).1 hy)
    hd.isBoundaryDefining.mfderiv_ne_zero hd.contMDiff_incl hd.injective_mfderiv_incl hd.incl_level

/-- There is one point over a point with a sign that fits it. -/
theorem exists_over {y : X} {σ : SignType} (hσ : σ = 0 ↔ y ∈ (𝓡∂ 2).boundary X) :
    ∃ s, (i s).1 = y ∧ SignType.sign (i s).2 = σ := by
  have hy := hd.isBoundaryDefining.nonneg y
  obtain ⟨s, hs⟩ : (y, (σ : ℝ) * Real.sqrt (h y)) ∈ range i := by
    rw [hd.range_incl]
    show ((σ : ℝ) * Real.sqrt (h y)) ^ 2 = h y
    rcases eq_or_ne σ 0 with h0 | h0
    · simp [h0, (hd.isBoundaryDefining.eq_zero_iff y).2 (hσ.1 h0)]
    · cases σ <;> simp_all [Real.sq_sqrt]
  refine ⟨s, by rw [hs], ?_⟩
  rw [hs]
  rcases eq_or_ne σ 0 with h0 | h0
  · simp [h0]
  · have hpos : 0 < Real.sqrt (h y) := Real.sqrt_pos.2
      (hy.lt_of_ne fun e => h0 (hσ.2 ((hd.isBoundaryDefining.eq_zero_iff y).1 e.symm)))
    cases σ <;> simp_all

/-- A point is determined by what it lies over and by its sign. -/
theorem eq_of {s s' : S.carrier} (h1 : (i s).1 = (i s').1)
    (h2 : SignType.sign (i s).2 = SignType.sign (i s').2) : s = s' := by
  refine hd.injective_incl (Prod.ext h1 ?_)
  have he : |(i s).2| = |(i s').2| := by
    rw [← sq_eq_sq_iff_abs_eq_abs, hd.incl_level, hd.incl_level, h1]
  rw [← sign_mul_abs (i s).2, ← sign_mul_abs (i s').2, h2, he]

end IsDoubling

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  [IsManifold (𝓡∂ 2) ∞ X'] {oX' : Manifold.Orientation (𝓡∂ 2) X'}
  {S' : BordismB.ClosedOrientedManifold 2}
  {h : X → ℝ} {i : C(S.carrier, X × ℝ)} {h' : X' → ℝ} {i' : C(S'.carrier, X' × ℝ)}

omit [IsManifold (𝓡∂ 2) ∞ X'] in
/-- Near a point the equations correspond under a local diffeomorphism by a positive square. -/
theorem exists_sq_ratio [T2Space X] (hh : IsBoundaryDefining h) (hh' : IsBoundaryDefining h')
    {φ : X → X'} {x : X} (hφ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x) :
    ∃ r : X → ℝ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ r x ∧ 0 < r x ∧
      ∀ᶠ y in 𝓝 x, h' (φ y) = r y ^ 2 * h y := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := id hφ
  have hl : ∀ y ∈ Φ.source, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ y := fun y hy => ⟨Φ, hy, hΦ⟩
  have hb : ∀ y ∈ Φ.source, h' (φ y) = 0 ↔ h y = 0 := fun y hy => by
    rw [hh.eq_zero_iff, hh'.eq_zero_iff]
    exact ((hl y hy).isBoundaryPoint_iff (by simp)).symm
  suffices H : ∃ q : X → ℝ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ q x ∧ 0 < q x ∧
      ∀ᶠ y in 𝓝 x, h' (φ y) = q y * h y by
    obtain ⟨q, hq, hq0, hqe⟩ := H
    refine ⟨fun y => Real.sqrt (q y), (Real.contDiffAt_sqrt hq0.ne').comp_contMDiffAt hq,
      Real.sqrt_pos.2 hq0, ?_⟩
    filter_upwards [hqe, hq.continuousAt.eventually (lt_mem_nhds hq0)] with y h1 h2
    rw [Real.sq_sqrt h2.le, h1]
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · have h0 : h x ≠ 0 := fun e =>
      Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hx ((hh.eq_zero_iff x).1 e)
    have h0' : h' (φ x) ≠ 0 := fun e => h0 ((hb x hxΦ).1 e)
    refine ⟨fun y => h' (φ y) / h y, ((hh'.contMDiff _).comp x hφ.contMDiffAt).div₀
      (hh.contMDiff x) h0, div_pos ((hh'.nonneg _).lt_of_ne h0'.symm)
        ((hh.nonneg _).lt_of_ne h0.symm), ?_⟩
    filter_upwards [hh.contMDiff.continuous.continuousAt.eventually (isOpen_ne.mem_nhds h0)]
      with y hy
    exact (div_mul_cancel₀ _ hy).symm
  obtain ⟨b, -, hbs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) x).mem_iff.1
    (Φ.open_source.mem_nhds hxΦ)
  set H : X → ℝ := fun y => b y * h' (φ y) + (1 - b y) * h y with hH
  have hHs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ H := by
    refine ContMDiff.add (contMDiff_of_tsupport fun y hy => ?_)
      ((contMDiff_const.sub b.contMDiff).mul hh.contMDiff)
    exact b.contMDiffAt.mul ((hh'.contMDiff _).comp y
      (hl y (hbs (tsupport_mul_subset_left hy))).contMDiffAt)
  have hHnn : ∀ y, 0 ≤ H y := fun y =>
    add_nonneg (mul_nonneg b.nonneg (hh'.nonneg _))
      (mul_nonneg (sub_nonneg.2 b.le_one) (hh.nonneg y))
  have hHz : ∀ y, (𝓡∂ 2).IsBoundaryPoint y → H y = 0 := fun y hy => by
    have h0 : h y = 0 := (hh.eq_zero_iff y).2 hy
    rcases eq_or_ne (b y) 0 with hb0 | hb0
    · simp [hH, hb0, h0]
    · simp [hH, h0, (hb y (hbs (subset_tsupport _ hb0))).2 h0]
  have hev : H =ᶠ[𝓝 x] h' ∘ φ := b.eventuallyEq_one.mono fun y hy => by simp [hH, hy]
  obtain ⟨q, hq, hq0, hqe⟩ := Manifold.HalfSpace.exists_eventually_eq_mul hx hh.contMDiff
    hh.nonneg (fun y hy => (hh.eq_zero_iff y).2 hy) (hh.mfderiv_ne_zero x hx) hHs hHnn hHz (by
      rw [hev.mfderiv_eq, mfderiv_comp x (hh'.contMDiff.mdifferentiableAt (by simp))
        (hφ.mdifferentiableAt (by simp))]
      intro h0
      refine hh'.mfderiv_ne_zero _ ((hφ.isBoundaryPoint_iff (by simp)).1 hx) ?_
      ext v
      obtain ⟨w, rfl⟩ := (IsLocalDiffeomorphAt.bijective_mfderiv hφ (by simp)).2 v
      exact congrArg (fun L => L w) h0)
  refine ⟨q, hq, hq0, ?_⟩
  filter_upwards [hev, hqe] with y h1 h2
  exact h1.symm.trans h2

/-- A continuous map into an immersed surface is smooth when its composite with the immersion
is. -/
theorem contMDiffAt_of_comp_doubling (hd' : IsDoubling oX' h' S' i')
    {g : S.carrier → S'.carrier} {s : S.carrier}
    (hg : ContinuousAt g s) {Ψ : S.carrier → X' × ℝ}
    (hΨ : ContMDiffAt (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ s) (he : i' ∘ g =ᶠ[𝓝 s] Ψ) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ g s := by
  set ψ := extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (i' (g s)) with hψ
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ψ (i' (g s))).comp
      (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i' (g s))
  have hT : Injective T :=
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective.comp
      (hd'.injective_mfderiv_incl (g s))
  obtain ⟨ρ, hρ⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hT)
  let ρc : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap ρ
  set G : S'.carrier → EuclideanSpace ℝ (Fin 2) := ρc ∘ (ψ ∘ i') with hG
  have hsrc : ∀ᶠ y in 𝓝 (g s),
      i' y ∈ (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) (i' (g s))).source :=
    hd'.contMDiff_incl.continuous.continuousAt.eventually
      (chart_source_mem_nhds (ModelProd (EuclideanHalfSpace 2) ℝ) (i' (g s)))
  have hGs : ∀ᶠ y in 𝓝 (g s), ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ G y :=
    hsrc.mono fun y hy => ρc.contMDiff.contMDiffAt.comp y
      ((contMDiffAt_extChartAt' hy).comp y (hd'.contMDiff_incl y))
  have hG' : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) G (g s) = ρc.comp T := by
    have h1 : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ψ
        (i' (g s)) := contMDiffAt_extChartAt.mdifferentiableAt (n := ∞) (by simp)
    have h2 := hd'.contMDiff_incl.mdifferentiableAt (by simp) (x := g s)
    rw [hG, mfderiv_comp (g s) ρc.mdifferentiableAt (h1.comp _ h2), mfderiv_comp (g s) h1 h2,
      ContinuousLinearMap.mfderiv_eq]
    rfl
  have hbij : Bijective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) G (g s)) := by
    rw [hG']
    have h0 : ∀ v, ρc (T v) = v := fun v => LinearMap.congr_fun hρ v
    exact ⟨fun a b hab => (h0 a).symm.trans (hab.trans (h0 b)), fun v => ⟨v, h0 v⟩⟩
  have hl := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint hGs hbij
  have hGg : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (G ∘ g) s := by
    have hm : Ψ s ∈ (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) (i' (g s))).source :=
      he.self_of_nhds ▸ mem_chart_source _ _
    refine ((ρc.contMDiff.contMDiffAt.comp (Ψ s) (contMDiffAt_extChartAt' hm)).comp s
      hΨ).congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    exact congrArg (fun z => ρc (ψ z)) hy
  refine ((hl.localInverse_contMDiffAt).comp_of_eq hGg rfl).congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually hl.localInverse_eventuallyEq_left] with y hy
  exact hy.symm

namespace IsDoubling

variable (hd : IsDoubling oX h S i) (hd' : IsDoubling oX' h' S' i') {φ : X → X'}
  {g : S.carrier → S'.carrier} {s : S.carrier} [T2Space X] [T2Space X']
include hd hd'

/-- A map which near a point lies over a local diffeomorphism and keeps the signs is there smooth
with bijective differential, and where `t = 0` it multiplies the rate of `t` by a positive
number. -/
theorem lift_smooth (hg : ∀ᶠ y in 𝓝 s, (i' (g y)).1 = φ (i y).1 ∧
      SignType.sign (i' (g y)).2 = SignType.sign (i y).2)
    (hφ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ (i s).1) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ g s ∧ Bijective (mfderiv (𝓡 2) (𝓡 2) g s) ∧
      ((i s).2 = 0 → ∃ c > (0 : ℝ), ∀ v,
        rateAlong (fun y => (i' y).2) (g s) (mfderiv (𝓡 2) (𝓡 2) g s v) =
          c * rateAlong (fun y => (i y).2) s v) := by
  obtain ⟨r, hr, hr0, hre⟩ := exists_sq_ratio hd.isBoundaryDefining hd'.isBoundaryDefining hφ
  have hfc : Continuous fun y => (i y).1 := continuous_fst.comp hd.contMDiff_incl.continuous
  have hev : i' ∘ g =ᶠ[𝓝 s] fun y => (φ (i y).1, r (i y).1 * (i y).2) := by
    filter_upwards [hg, hfc.continuousAt.eventually hre,
      hfc.continuousAt.eventually (hr.continuousAt.eventually (lt_mem_nhds hr0))]
      with y hy hy' hy0
    refine Prod.ext hy.1 ?_
    have h1 : |(i' (g y)).2| = |r (i y).1 * (i y).2| := by
      rw [← sq_eq_sq_iff_abs_eq_abs, hd'.incl_level, hy.1, hy', mul_pow, hd.incl_level]
    show (i' (g y)).2 = r (i y).1 * (i y).2
    rw [← sign_mul_abs (i' (g y)).2, hy.2, h1]
    refine Eq.trans ?_ (sign_mul_abs _)
    rw [sign_mul, sign_pos hy0, one_mul]
  have hf : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (fun y => (i y).1) s :=
    contMDiff_fst.contMDiffAt.comp s (hd.contMDiff_incl s)
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => (i y).2) s :=
    contMDiff_snd.contMDiffAt.comp s (hd.contMDiff_incl s)
  have hΨ₁ := hφ.contMDiffAt.comp s hf
  have hΨ₂ : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => r (i y).1 * (i y).2) s := (hr.comp s hf).mul hs
  have hgc : ContinuousAt g s := by
    have hemb := (hd'.contMDiff_incl.continuous.isClosedEmbedding hd'.injective_incl).isEmbedding
    rw [hemb.isInducing.continuousAt_iff]
    exact (hΨ₁.prodMk hΨ₂).continuousAt.congr hev.symm
  have hgs := contMDiffAt_of_comp_doubling hd' hgc (hΨ₁.prodMk hΨ₂) hev
  have hgd := hgs.mdifferentiableAt (by simp)
  have e1 : mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (i' (g y)).1) s =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (i s).1).comp (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (i y).1) s) :=
    ((hev.fun_comp Prod.fst).mfderiv_eq).trans
      (mfderiv_comp s (hφ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)))
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (i y).1) s
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (i y).2) s
  let L₃ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) r (i s).1
  have hm : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun y => r (i y).1 * (i y).2) s
      (r (i s).1 • L₂ + (i s).2 • L₃.comp L₁) :=
    ((hr.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mul
        (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  have e2 : ∀ v : EuclideanSpace ℝ (Fin 2),
      rateAlong (fun y => (i' y).2) (g s) (mfderiv (𝓡 2) (𝓡 2) g s v) =
        r (i s).1 * L₂ v + (i s).2 * L₃ (L₁ v) := fun v => by
    refine (mfderiv_comp_apply (g := fun y => (i' y).2) s
      ((contMDiff_snd.comp hd'.contMDiff_incl).mdifferentiableAt (by simp)) hgd v).symm.trans ?_
    rw [show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ((fun y => (i' y).2) ∘ g) s = _ from
      ((hev.fun_comp Prod.snd).mfderiv_eq).trans hm.mfderiv]
    rfl
  refine ⟨hgs, ?_, fun h0 => ⟨_, hr0, fun v => ?_⟩⟩
  swap
  · refine (e2 v).trans ?_
    rw [h0, zero_mul, add_zero]
    rfl
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) g s
  suffices hi : Injective L from
    ⟨hi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hi⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hF : L₁ v = 0 := by
    refine (IsLocalDiffeomorphAt.bijective_mfderiv hφ (by simp)).1 (Eq.trans ?_ (map_zero _).symm)
    refine (congrArg (fun L => L v) e1).symm.trans ?_
    refine (mfderiv_comp_apply (g := fun y => (i' y).1) s
      ((contMDiff_fst.comp hd'.contMDiff_incl).mdifferentiableAt (by simp)) hgd v).trans ?_
    exact (congrArg _ hv).trans (map_zero _)
  have h2 : r (i s).1 * L₂ v + (i s).2 * L₃ (L₁ v) = 0 :=
    (e2 v).symm.trans ((congrArg _ hv).trans (map_zero _))
  rw [hF, map_zero, mul_zero, add_zero] at h2
  have hS : L₂ v = 0 := (mul_eq_zero.1 h2).resolve_left hr0.ne'
  refine hd.injective_mfderiv_incl s (Eq.trans ?_ (map_zero _).symm)
  have hi := (hd.contMDiff_incl.mdifferentiableAt (by simp) (x := s)).hasMFDerivAt
  exact Prod.ext
    ((congrArg (fun L => L v) ((hasMFDerivAt_fst (i s)).comp s hi).mfderiv).symm.trans hF)
    ((congrArg (fun L => L v) ((hasMFDerivAt_snd (i s)).comp s hi).mfderiv).symm.trans hS)

/-- **Lifts of local diffeomorphisms.**  Over an orientation preserving local diffeomorphism a
map which keeps the signs preserves orientation. -/
theorem lift_spec (hg : ∀ᶠ y in 𝓝 s, (i' (g y)).1 = φ (i y).1 ∧
      SignType.sign (i' (g y)).2 = SignType.sign (i y).2)
    (hφ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ (i s).1)
    (ho : oX.PreservesAt oX' φ (i s).1) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ g s ∧ S.orientation.PreservesAt S'.orientation g s := by
  obtain ⟨hgs, hbij, -⟩ := hd.lift_smooth hd' hg hφ
  have hfc : Continuous fun y => (i y).1 := continuous_fst.comp hd.contMDiff_incl.continuous
  obtain ⟨Φ, hxΦ, hΦ⟩ := id hφ
  have hall : ∀ᶠ y in 𝓝 s, oX.PreservesAt oX' φ (i y).1 ∧
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ (i y).1 ∧
      ∀ᶠ z in 𝓝 y, (i' (g z)).1 = φ (i z).1 ∧
        SignType.sign (i' (g z)).2 = SignType.sign (i z).2 := by
    filter_upwards [hfc.continuousAt.eventually (ho.eventually (hφ.contMDiffAt.of_le (by simp))),
      hfc.continuousAt.eventually (Φ.open_source.mem_nhds hxΦ), eventually_eventually_nhds.2 hg]
      with y h1 h2 h3
    exact ⟨h1, ⟨Φ, h2, hΦ⟩, h3⟩
  refine ⟨hgs, Manifold.Orientation.preservesAt_of_mem_closure (hgs.of_le (by simp)) hbij ?_⟩
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1 hall
  refine closure_mono ?_ (hd.dense_snd_ne_zero.open_subset_closure_inter hVo hsV)
  rintro y ⟨hy, hyt⟩
  obtain ⟨hoy, hφy, hgy⟩ := hV y hy
  have hgd := (hd.lift_smooth hd' hgy hφy).1.mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun z => (i z).1) y :=
    (contMDiff_fst.comp hd.contMDiff_incl).mdifferentiableAt (by simp)
  have hpd' : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun z => (i' z).1) (g y) :=
    (contMDiff_fst.comp hd'.contMDiff_incl).mdifferentiableAt (by simp)
  have heq : φ ∘ (fun z => (i z).1) =ᶠ[𝓝 y] (fun z => (i' z).1) ∘ g :=
    hgy.mono fun z hz => hz.1.symm
  have hsgn := hgy.self_of_nhds.2
  rcases lt_or_gt_of_ne (show (i y).2 ≠ 0 from hyt) with hneg | hpos
  · have h1 : S.orientation.PreservesAt (-oX') (φ ∘ fun z => (i z).1) y :=
      Manifold.Orientation.PreservesAt.comp (f := fun z => (i z).1) hoy.neg
        (hd.lower_orientation y hneg) (hφy.mdifferentiableAt (by simp)) hpd
    exact Manifold.Orientation.PreservesAt.of_comp_left
      (hd'.lower_orientation (g y) (sign_eq_neg_one_iff.1 (hsgn.trans (sign_neg hneg))))
      (h1.congr_of_eventuallyEq heq) hpd' hgd
  · have h1 : S.orientation.PreservesAt oX' (φ ∘ fun z => (i z).1) y :=
      Manifold.Orientation.PreservesAt.comp (f := fun z => (i z).1) hoy
        (hd.upper_orientation y hpos) (hφy.mdifferentiableAt (by simp)) hpd
    exact Manifold.Orientation.PreservesAt.of_comp_left
      (hd'.upper_orientation (g y) (sign_eq_one_iff.1 (hsgn.trans (sign_pos hpos))))
      (h1.congr_of_eventuallyEq heq) hpd' hgd

end IsDoubling

end DefectTQFT.FRS

end
