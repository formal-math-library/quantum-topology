/-
Discs of a symmetric product made of constant points and of moving points given by their
coefficients in a coordinate on a closed polygon.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelLocalisation
import Canon.Lemmas.SymmetricProduct.Transition
import Canon.Lemmas.SymmetricProduct.Vieta
import Mathlib.Data.List.OfFn

/-!
# Discs with constant points and points in a closed disc of the surface

A disc chart of a surface is an embedding of the closed unit disc, holomorphic inside, with its
inverse.  A function `e` of the disc with values in the coefficients of the monic polynomials
with all roots in the closed disc, and a fixed multiset of points, give a disc in the symmetric
product; it is holomorphic for the complex structure when `e` is holomorphic and the roots over
interior points lie in the open disc.  Conversely the points of the disc in the chart are
recovered from their power sums.

## Main results

* `FloerAnalysis.NICE.exists_disk_of_coefficients`: the disc of a coefficient function.
* `FloerAnalysis.NICE.DiscChart.continuousOn_sum`,
  `FloerAnalysis.NICE.DiscChart.differentiableAt_sum`: the power sums of a disc in the chart.
-/

noncomputable section

namespace FloerAnalysis

namespace NICE

open Set Metric Complex Filter Polynomial SymmetricProductSpace
open HeegaardFloer
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S]

/-- A map of the plane that is an embedding on the closed unit disc, holomorphic on the open disc
with open image, together with a holomorphic inverse. -/
structure DiscChart (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] where
  /-- The map of the plane. -/
  param : ℂ → S
  /-- The coordinate, inverse to it on the image of the closed disc. -/
  coord : S → ℂ
  continuous_param : Continuous param
  mdifferentiableOn_param : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) param (ball 0 1)
  coord_param : ∀ z ∈ closedBall (0 : ℂ) 1, coord (param z) = z
  isOpen_image : IsOpen (param '' ball 0 1)
  mdifferentiableOn_coord : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) coord (param '' ball 0 1)

/-- Adding fixed points to the images of the points of an unordered tuple of numbers is a
continuous map of symmetric products. -/
theorem exists_continuous_addPoints {d n : ℕ} {param : ℂ → S} (hp : Continuous param)
    (R : Multiset S) (hn : n + Multiset.card R = d) :
    ∃ F : C(SymmetricProductSpace ℂ n, SymmetricProductSpace S d),
      ∀ y, points (F y) = (points y).map param + R := by
  have hl : d = n + R.toList.length := by rw [Multiset.length_toList, hn]
  subst hl
  refine ⟨⟨fun y => ⟨(points y).map param + R, by
      rw [Multiset.card_add, Multiset.card_map, card_points, Multiset.length_toList]⟩, ?_⟩,
    fun y => rfl⟩
  refine isQuotientMap_mk.continuous_iff.2 ?_
  have h : (fun y : SymmetricProductSpace ℂ n =>
      (⟨(points y).map param + R, by
        rw [Multiset.card_add, Multiset.card_map, card_points, Multiset.length_toList]⟩ :
          SymmetricProductSpace S (n + R.toList.length))) ∘ mk =
      fun p => (mk (Fin.append (param ∘ p) R.toList.get) :
        SymmetricProductSpace S (n + R.toList.length)) := by
    funext p
    apply SymmetricProductSpace.ext
    change (points (mk p)).map param + R = points (mk (Fin.append (param ∘ p) R.toList.get))
    rw [points_mk, points_mk, List.ofFn_fin_append, List.ofFn_get, ← Multiset.coe_add,
      Multiset.coe_toList, Multiset.map_coe, List.map_ofFn]
  refine h ▸ ?_
  refine (map_continuous (mk (S := S) (d := n + R.toList.length))).comp
    (continuous_pi fun k => ?_)
  induction k using Fin.addCases with
  | left i => simpa [Function.comp_def] using hp.comp (continuous_apply i)
  | right i => simpa using continuous_const

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d n : ℕ}

/-- **The disc of a coefficient function.** A function of the disc into the coefficients, with
roots in the closed disc, and inside holomorphic with roots in the open disc, gives with the
constant points `R` a disc in the symmetric product that is holomorphic for the complex
structure. -/
theorem exists_disk_of_coefficients (C : DiscChart S) (R : Multiset S)
    (hn : n + Multiset.card R = d) {e : ℂ → Fin n → ℂ}
    (hec : ContinuousOn e (closedBall 0 1)) (hed : DifferentiableOn ℂ e (ball 0 1))
    (hin : ∀ z ∈ ball (0 : ℂ) 1, ∀ r ∈ (monicPolynomial (e z)).roots, r ∈ ball (0 : ℂ) 1) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u ∧
      ∀ z : closedBall (0 : ℂ) 1,
        points (u z) = (monicPolynomial (e z)).roots.map C.param + R := by
  obtain ⟨F, hF⟩ := exists_continuous_addPoints C.continuous_param R hn
  set u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun z => F (ofCoefficients (fun w => w) (e z)), F.continuous.comp
      (continuous_ofCoefficients_id.comp
        (continuousOn_iff_continuous_domRestrict.1 hec))⟩ with hu
  have hpts : ∀ z : closedBall (0 : ℂ) 1,
      points (u z) = (monicPolynomial (e z)).roots.map C.param + R := fun z => by
    simp only [hu, ContinuousMap.coe_mk, hF, points_ofCoefficients, Multiset.map_map]
    rfl
  refine ⟨u, StandardDisk.isHolomorphicDisk_of_differentiableAt fun z₀ hz₀ => ?_, hpts⟩
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec
    (exists_mem_maximalAtlas_forall_mem_source (diskExtension u z₀))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (diskExtension u z₀))
  have hc : ContinuousAt (diskExtension u) z₀ :=
    (MultiplicityUnique.continuousOn_diskExtension u).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz₀) ball_subset_closedBall)
  have hev : ∀ᶠ w in 𝓝 z₀, w ∈ ball (0 : ℂ) 1 ∧
      ∀ q ∈ points (diskExtension u w), q ∈ φ.source :=
    (isOpen_ball.eventually_mem hz₀).and (hc.preimage_mem_nhds
      ((isOpen_setOf_forall_mem φ.open_source).mem_nhds hsrc))
  filter_upwards [hev] with w hw
  change DifferentiableAt ℂ (fun w => coefficients φ (diskExtension u w)) w
  set h : ℂ → ℂ := φ ∘ C.param
  set Ω := ball (0 : ℂ) 1 ∩ C.param ⁻¹' φ.source
  have hΩ : IsOpen Ω := isOpen_ball.inter (φ.open_source.preimage C.continuous_param)
  have hhd : DifferentiableOn ℂ h Ω := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact ((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).comp
      (C.mdifferentiableOn_param.mono inter_subset_left) fun _ hx => hx.2
  have hpz : ∀ v (hv : v ∈ ball (0 : ℂ) 1), points (diskExtension u v) =
      (monicPolynomial (e v)).roots.map C.param + R := fun v hv => by
    rw [diskExtension, dif_pos (ball_subset_closedBall hv)]
    exact hpts ⟨v, ball_subset_closedBall hv⟩
  have hroots : ∀ r ∈ (monicPolynomial (e w)).roots, r ∈ Ω := fun r hr =>
    ⟨hin w hw.1 r hr, hw.2 _ (by
      rw [hpz w hw.1]
      exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hr)))⟩
  have hA : AnalyticAt ℂ (fun c : Fin n → ℂ => coefficients h (ofCoefficients (fun z => z) c))
      (e w) :=
    analyticAt_coefficients_ofCoefficients_of_sum fun j =>
      analyticAt_sum_roots hΩ (hhd.pow j) hroots
  set Q := (R.map fun q => Polynomial.X - Polynomial.C (φ q)).prod
  have hdc : DifferentiableAt ℂ
      (fun v => coefficients h (ofCoefficients (fun z => z) (e v))) w :=
    hA.differentiableAt.comp w (hed.differentiableAt (isOpen_ball.mem_nhds hw.1))
  have key : (fun v => coefficients φ (diskExtension u v)) =ᶠ[𝓝 w]
      fun v (i : Fin d) => (monicPolynomial
        (coefficients h (ofCoefficients (fun z => z) (e v))) * Q).coeff i := by
    filter_upwards [isOpen_ball.eventually_mem hw.1] with v hv
    funext i
    simp only [coefficients, hpz v hv, Multiset.map_add, Multiset.prod_add, Multiset.map_map]
    rw [monicPolynomial_coefficients, points_ofCoefficients, Multiset.map_map]
    rfl
  refine DifferentiableAt.congr_of_eventuallyEq ?_ key
  refine differentiableAt_pi.2 fun i => ?_
  simp only [monicPolynomial, add_mul, Finset.sum_mul, coeff_add, finsetSum_coeff, mul_assoc,
    coeff_C_mul]
  refine (differentiableAt_const _).add (DifferentiableAt.fun_sum fun j _ => ?_)
  exact ((differentiableAt_pi.1 hdc j)).mul_const _

namespace DiscChart

omit [RiemannSurface S] [Nonempty S] in
/-- The chart is injective on the closed disc. -/
theorem injOn (C : DiscChart S) : InjOn C.param (closedBall 0 1) := fun z hz z' hz' h => by
  rw [← C.coord_param z hz, h, C.coord_param z' hz']

omit [Nonempty S] in
/-- The image of the closed disc is closed. -/
theorem isClosed_image (C : DiscChart S) : IsClosed (C.param '' closedBall 0 1) :=
  ((isCompact_closedBall (0 : ℂ) 1).image C.continuous_param).isClosed

omit [Nonempty S] in
/-- The coordinate is continuous on the image of the closed disc. -/
theorem continuousOn_coord (C : DiscChart S) :
    ContinuousOn C.coord (C.param '' closedBall 0 1) := by
  rw [continuousOn_iff_isClosed]
  intro T hT
  refine ⟨C.param '' (closedBall 0 1 ∩ T),
    (((isCompact_closedBall (0 : ℂ) 1).inter_right hT).image C.continuous_param).isClosed, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, ⟨z, hz, rfl⟩⟩
    rw [mem_preimage, C.coord_param z hz] at hq
    exact ⟨⟨z, ⟨hz, hq⟩, rfl⟩, ⟨z, hz, rfl⟩⟩
  · rintro ⟨⟨z, ⟨hz, hzT⟩, rfl⟩, hK⟩
    exact ⟨by rwa [mem_preimage, C.coord_param z hz], hK⟩

open Classical in
/-- The coordinate on the closed chart, zero elsewhere, to the power `j`. -/
def coordPow (C : DiscChart S) (j : ℕ) (q : S) : ℂ :=
  if q ∈ C.param '' closedBall 0 1 then C.coord q ^ j else 0

omit [RiemannSurface S] [Nonempty S] in
/-- The extended powers of the coordinate at the points of the chart. -/
theorem coordPow_param (C : DiscChart S) (j : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.coordPow j (C.param z) = z ^ j := by
  rw [coordPow, if_pos ⟨z, hz, rfl⟩, C.coord_param z hz]

omit [RiemannSurface S] [Nonempty S] in
/-- The sum of the extended powers over the images of numbers of the closed disc and points
outside the chart is the power sum. -/
theorem sum_coordPow (C : DiscChart S) (j : ℕ) {M : Multiset ℂ} {R : Multiset S}
    (hM : ∀ z ∈ M, z ∈ closedBall (0 : ℂ) 1) (hR : ∀ q ∈ R, q ∉ C.param '' closedBall 0 1) :
    ((M.map C.param + R).map (C.coordPow j)).sum = (M.map fun z => z ^ j).sum := by
  have h0 : (R.map (C.coordPow j)).sum = 0 := Multiset.sum_eq_zero fun c hc => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hc
    rw [coordPow, if_neg (hR q hq)]
  rw [Multiset.map_add, Multiset.sum_add, h0, add_zero, Multiset.map_map,
    Multiset.map_congr rfl fun z hz => (show (C.coordPow j ∘ C.param) z = z ^ j from
      C.coordPow_param j (hM z hz))]

omit [Nonempty S] in
/-- The power sums in the chart of a disc whose points lie in the chart or in a finite set
outside it are continuous. -/
theorem continuousOn_sum (C : DiscChart S)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {T : Set S} (hT : T.Finite)
    (hTK : ∀ q ∈ T, q ∉ C.param '' closedBall 0 1)
    (hmem : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ q ∈ points (diskExtension u z),
      q ∈ C.param '' closedBall 0 1 ∪ T) (j : ℕ) :
    ContinuousOn (fun z => ((points (diskExtension u z)).map (C.coordPow j)).sum)
      (closedBall 0 1) := by
  refine (continuousOn_sum_points ?_).comp (MultiplicityUnique.continuousOn_diskExtension u) hmem
  refine ContinuousOn.union_of_isClosed ?_ ?_ C.isClosed_image hT.isClosed
  · exact (C.continuousOn_coord.pow j).congr fun q hq => by rw [coordPow, if_pos hq, Pi.pow_apply]
  · exact continuousOn_const.congr fun q hq => by rw [coordPow, if_neg (hTK q hq)]

/-- The power sums in the chart of a holomorphic disc are holomorphic where the points lie in the
open chart or outside the closed one. -/
theorem differentiableAt_sum (C : DiscChart S)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1)
    (hmem : ∀ q ∈ points (diskExtension u z),
      q ∈ C.param '' ball 0 1 ∪ (C.param '' closedBall 0 1)ᶜ) (j : ℕ) :
    DifferentiableAt ℂ
      (fun v => ((points (diskExtension u v)).map (C.coordPow j)).sum) z := by
  refine differentiableAt_sum_points hu hz
    (C.isOpen_image.union C.isClosed_image.isOpen_compl) ?_ hmem
  rintro q (hq | hq)
  · refine MDifferentiableAt.mdifferentiableWithinAt ?_
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun r => C.coord r ^ j) q :=
      ((differentiable_pow j).differentiableAt.mdifferentiableAt).comp q
        (C.mdifferentiableOn_coord.mdifferentiableAt (C.isOpen_image.mem_nhds hq))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [C.isOpen_image.mem_nhds hq] with r hr
    rw [coordPow, if_pos (image_mono ball_subset_closedBall hr)]
  · refine MDifferentiableAt.mdifferentiableWithinAt ?_
    refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [C.isClosed_image.isOpen_compl.mem_nhds hq] with r hr
    rw [coordPow, if_neg hr]

end DiscChart

end NICE

end FloerAnalysis
