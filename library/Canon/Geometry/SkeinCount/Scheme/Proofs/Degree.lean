/-
The areas of the curves of a class, and a degree over the zero section.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Geometry.SkeinCount.Scheme.Proofs.ZeroSection
import Canon.Lemmas.SkeinCount.CurveUnion
import Canon.Lemmas.SkeinCount.FormFamily

/-!
# Areas and degrees of classes

The area of a curve is determined by its class and its time, and the zero section has positive area.
Let the classes of curves of positive area be the same at all times.  Then the areas of the curves
of one class are at most a multiple of the area of the zero section: copies of the reversed zero
section can be added to a curve of too large an area, which gives a class of positive area at one
time only.  So an energy bound bounds the numbers of components.  The whole part of the quotient of
the areas at one time is a degree that is not negative on the classes of positive area.

## Main results

* `StatementNotions.CurveArea.exists_area_le`: the areas of the curves of a class are bounded.
* `StatementNotions.CurveArea.exists_card_le`: so are the numbers of components of the maps of a
  scheme.
* `StatementNotions.CurveArea.exists_degree`: the degree.
-/

open AlgebraicTopology Filter Set SkeinsOnBranes Topology
open ContactCurves.SkeinScheme
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.CurveArea

attribute [local instance] SphereSurface.charts SphereSurface.surface

/-- A class of `X` gives the same relative class at all times. -/
theorem absoluteClass_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily σ IM M) (s s' : ℝ) :
    B.absoluteClass s = B.absoluteClass s' := by
  refine AddMonoidHom.ext fun z => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ?_) z
  exact relativeHomology.map_eq_of_homotopy ℤ (mapsTo_empty _ _) (mapsTo_empty _ _)
    (⟨fun q => (q.1, s + q.2 * (s' - s)), by fun_prop⟩ : C(X × unitInterval, X × ℝ))
    (fun x => by simp) (fun x => by simp) (fun x hx => hx.elim) 2

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) X]
  [IsManifold (𝓡 6) ∞ X] {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : ℝ → SymplecticForm (𝓡 6) X}

/-- **The areas of classes**: at each time they are the values of a homomorphism. -/
theorem exists_area_homs (he : SkeinCount.IsResolvedConifold η e (σ 0)) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0))
    (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) :
    ∃ a : ℝ → B.RelativeClass →+ ℝ,
      (∀ s, a s (B.absoluteClass 0 (JHolomorphic.sphereClass P)) =
        (sphereCurve (contMDiff_zeroSection he hP hP')).area (σ s)) ∧
      ∀ s (u : NodalMap (EuclideanSpace ℝ (Fin 6)) X) A, u.HasClass B s A →
        u.area (σ s) = a s A := by
  have hs := he.isSmoothEmbedding
  choose a ha using fun s => exists_area_hom hs.isEmbedding hs.contMDiff
    (fun x => hs.isImmersion.injective_mfderiv (by simp) x) he.range_eq B s
  refine ⟨a, fun s => ?_, ha⟩
  rw [absoluteClass_eq B 0 s]
  exact (ha s _ _ (hasClass_sphereCurve (contMDiff_zeroSection he hP hP') B s)).symm

/-- **The areas of the curves of a class are at most a multiple of the area of the zero section**,
if the classes of curves of positive area are the same at all times. -/
theorem exists_area_le (he : SkeinCount.IsResolvedConifold η e (σ 0)) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0))
    {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {T : Set B.RelativeClass}
    (hT : ∀ s, T = {A | ∃ u : Curve (σ s) (range (B.map s)),
      u.HasClass B s A ∧ 0 < u.area (σ s)})
    (A : B.RelativeClass) :
    ∃ m : ℕ, ∀ s (u : Curve (σ s) (range (B.map s))), (∀ p, u.componentArea (σ s) p ≠ 0) →
      u.HasClass B s A →
        u.area (σ s) ≤ m * (sphereCurve (contMDiff_zeroSection he hP hP')).area (σ s) := by
  obtain ⟨a, hac, ha⟩ := exists_area_homs he hP hP' B
  obtain ⟨f, hf, hfP⟩ := exists_reverse_zeroSection he hP hP'
  set c := fun s => (sphereCurve (contMDiff_zeroSection he hP hP')).area (σ s)
  have hc₀ : 0 < c 0 := area_zeroSection_pos he hP hP'
  have hb {g : OnePoint ℂ → X} (hg : ContMDiff (𝓡∂ 2) (𝓡 6) ∞ g) (s) :
      MapsTo (sphereCurve hg).toFun ((𝓡∂ 2).boundary (OnePoint ℂ)) (range (B.map s)) := by
    rw [SphereSurface.boundary_eq_empty]
    exact mapsTo_empty _ _
  have hv {g : OnePoint ℂ → X} (hg : ContMDiff (𝓡∂ 2) (𝓡 6) ∞ g) (s p) :
      (sphereCurve hg).componentArea (σ s) p = (sphereCurve hg).area (σ s) := by
    classical
    refine congrArg (Manifold.integral (𝓡∂ 2) _) (funext fun q => if_pos ?_)
    exact (PreconnectedSpace.connectedComponent_eq_univ (X := OnePoint ℂ) p).symm ▸ mem_univ q
  -- the zero section has positive area at all times
  have hc (s) : 0 < c s := by
    have hmem : B.absoluteClass 0 (JHolomorphic.sphereClass P) ∈ T := by
      rw [hT 0]
      exact ⟨{ sphereCurve (contMDiff_zeroSection he hP hP') with
        mapsTo_boundary := hb _ 0
        mapsTo_elliptic := fun p hp => absurd hp (Finset.notMem_empty _)
        isStable := fun p hp => absurd ((hv _ 0 p).symm.trans hp) hc₀.ne' },
        hasClass_sphereCurve (contMDiff_zeroSection he hP hP') B 0, hc₀⟩
    rw [hT s] at hmem
    obtain ⟨u, hu, hpos⟩ := hmem
    rwa [ha s _ _ hu, hac] at hpos
  obtain ⟨m, hm⟩ := exists_nat_ge (a 0 A / c 0)
  refine ⟨m, fun s u hu hA => not_lt.1 fun hlt => ?_⟩
  have hclass : (sphereCurve hf).HasClass B s
      (-B.absoluteClass 0 (JHolomorphic.sphereClass P)) := by
    rw [← map_neg, ← hfP, absoluteClass_eq B 0 s]
    exact hasClass_sphereCurve hf B s
  obtain ⟨w, -, hw⟩ := NodalMap.exists_curve_add_nsmul u.mapsTo_boundary (hb hf s) hu (fun p => by
    rw [hv, ha s _ _ hclass, map_neg, hac]
    exact (neg_neg_of_pos (hc s)).ne) hA hclass m
  have key (t : ℝ) : a t (A + m • -B.absoluteClass 0 (JHolomorphic.sphereClass P)) =
      a t A - m * c t := by
    rw [map_add, map_nsmul, map_neg, hac, nsmul_eq_mul, mul_neg, sub_eq_add_neg]
  have hmem : A + m • -B.absoluteClass 0 (JHolomorphic.sphereClass P) ∈ T := by
    rw [hT s]
    refine ⟨w, hw, ?_⟩
    rw [ha s _ _ hw, key, ← ha s _ _ hA]
    exact sub_pos.2 hlt
  rw [hT 0] at hmem
  obtain ⟨v, hv, hpos⟩ := hmem
  rw [ha 0 _ _ hv, key, sub_pos, ← lt_div_iff₀ hc₀] at hpos
  exact hpos.not_ge hm

/-- **The numbers of components are locally bounded**, if there is an energy bound and the classes
of curves of positive area are the same at all times. -/
theorem exists_card_le (he : SkeinCount.IsResolvedConifold η e (σ 0)) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0))
    {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {T : Set B.RelativeClass}
    (hT : ∀ s, T = {A | ∃ u : Curve (σ s) (range (B.map s)),
      u.HasClass B s A ∧ 0 < u.area (σ s)})
    {A : B.RelativeClass} {S : PerturbationScheme B A}
    (hE : ∀ l₀, ∃ ħ > 0, ∀ᶠ l in 𝓝 l₀, ∀ u ∈ S.moduli l, ∀ p,
      ħ ≤ (S.curve u).componentArea (σ (S.time l)) p) (l₀ : S.Param) :
    ∃ N : ℕ, ∀ᶠ l in 𝓝 l₀, ∀ u ∈ S.moduli l,
      Nat.card (ConnectedComponents (S.curve u).carrier) ≤ N := by
  obtain ⟨m, hm⟩ := exists_area_le he hP hP' hT A
  obtain ⟨ħ, hħ, h⟩ := hE l₀
  obtain ⟨C, hC⟩ := (sphereCurve (contMDiff_zeroSection he hP hP')).exists_area_le
    B.contDiffAt_form (S.time l₀)
  refine ⟨⌊m * C / ħ⌋₊, ?_⟩
  filter_upwards [h, S.continuous_time.continuousAt.eventually hC] with l h hC u hu
  refine Nat.le_floor ((le_div_iff₀ hħ).2 ((NodalMap.card_mul_le_area (h u hu)).trans ?_))
  obtain ⟨⟨v, hv⟩, hA⟩ := S.isCurveAt_time l u hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hC m.cast_nonneg)
  have h := h u hu
  rw [← hv] at hA h ⊢
  exact hm _ v (fun p => (hħ.trans_le (h p)).ne') hA

/-- **A degree over the zero section** that is not negative on the classes of positive area. -/
theorem exists_degree (he : SkeinCount.IsResolvedConifold η e (σ 0)) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0))
    {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {T : Set B.RelativeClass}
    (hT : ∀ s, T = {A | ∃ u : Curve (σ s) (range (B.map s)),
      u.HasClass B s A ∧ 0 < u.area (σ s)}) :
    ∃ d : B.RelativeClass → ℤ, (d 0 = 0 ∧
      ∀ A, d (A + B.absoluteClass 0 (JHolomorphic.sphereClass P)) = d A + 1) ∧
      ∀ A ∈ T, 0 ≤ d A := by
  obtain ⟨a, hac, ha⟩ := exists_area_homs he hP hP' B
  let c := a 0 (B.absoluteClass 0 (JHolomorphic.sphereClass P))
  have hc : 0 < c := (area_zeroSection_pos he hP hP').trans_eq (hac 0).symm
  refine ⟨fun A => ⌊a 0 A / c⌋, ⟨by simp, fun A => ?_⟩, fun A hA => ?_⟩
  · show ⌊_⌋ = ⌊_⌋ + 1
    rw [map_add, add_div, div_self hc.ne', Int.floor_add_one]
  · rw [hT 0] at hA
    obtain ⟨u, hu, hpos⟩ := hA
    rw [ha 0 _ _ hu] at hpos
    exact Int.floor_nonneg.2 (div_pos hpos hc).le

end StatementNotions.CurveArea
