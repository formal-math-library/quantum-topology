/-
The divisors of points along discs of pulled back complex structures.
-/
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedDomain
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Deficit

/-!
# Divisors along discs of a trivialised family

Let a disc `u` solve the equation of a path that is, on `V`, the complex structure of `T t` pulled
back by `Φ t`.  Its image by `Φ t` is holomorphic near the image of `V`, and its comparison map
contains `q` where that image contains `h t q`.  So the comparison of the disc meets the divisor
of a point finitely often, at most as often as the multiplicity, and meets the divisors of a
connected set of points all or none in a compact part of the strip.

## Main results

* `FloerAnalysis.IsTrivialisedFamily.finite_and_ncard_comparison_le`: the number of points.
* `FloerAnalysis.IsTrivialisedFamily.forall_exists_mem_comparison`: all or none.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric SymmetricProductSpace

namespace FloerAnalysis

/-- In the coordinate of the strip a disc that satisfies the Cauchy-Riemann equations in `V`
satisfies them there. -/
theorem Bubble.IsHolomorphicIn.planeDeriv_comp_stripForm {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
    {V : Set (SymmetricProductSpace S d)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : Bubble.IsHolomorphicIn V u)
    {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (stripForm u ∘ Complex.equivRealProdCLM) w ∧
      ((stripForm u ∘ Complex.equivRealProdCLM) w ∈ V →
        planeDeriv (stripForm u ∘ Complex.equivRealProdCLM) w Complex.I =
          Complex.I • planeDeriv (stripForm u ∘ Complex.equivRealProdCLM) w 1) := by
  have he : stripForm u ∘ Complex.equivRealProdCLM = diskExtension u ∘ stripMap := funext fun y =>
    (StripDisc.stripForm_eq u _).trans (by rw [ContinuousLinearEquiv.symm_apply_apply]; rfl)
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hw.1.le hw.2.le
  have hmem := StripDisc.stripMap_mem_ball hw
  have hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) (stripMap w) :=
    ((hu.contMDiffOn _ hmem).contMDiffAt (isOpen_ball.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hS : DifferentiableAt ℂ stripMap w := (hasDerivAt_stripMap hE).differentiableAt
  have hSr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) stripMap w :=
    (hS.restrictScalars ℝ).mdifferentiableAt
  rw [he]
  refine ⟨hU.comp w hSr, fun hV => ?_⟩
  set L : ℂ →L[ℝ] (Fin d → ℂ) := planeDeriv (diskExtension u) (stripMap w) with hL
  have hCR : L Complex.I = Complex.I • L 1 := hu.equation _ hmem hV
  have hlin : ∀ c : ℂ, L c = c • L 1 := fun c => by
    have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by simp [Complex.re_add_im]
    conv_lhs => rw [hc]
    rw [map_add, map_smul, map_smul, hCR]
    ext k
    simp [Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im c]
    ring
  have hcomp : ∀ ξ : ℂ, planeDeriv (diskExtension u ∘ stripMap) w ξ =
      L (deriv stripMap w * ξ) := fun ξ => by
    rw [planeDeriv, mfderiv_comp w hU hSr, mfderiv_eq_fderiv, hS.fderiv_restrictScalars ℝ,
      ← toSpanSingleton_deriv]
    rw [mul_comm]
    rfl
  rw [hcomp, hcomp, hlin, hlin (deriv stripMap w * 1), smul_smul, mul_one, mul_comm]

namespace IsTrivialisedFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ t : E} {r : ℝ} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
  {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
  {φ : WhitneyClass (torus a) (torus b) x y}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompactSpace S] in
/-- The comparison of a tuple contains `q` exactly when its image contains the image of `q`. -/
theorem mem_points_comparisonMap (t : E) (x : SymmetricProductSpace S d) (q : S) :
    q ∈ points (comparisonMap h Φ t x) ↔ h t q ∈ points (Φ t x) := by
  rw [← map_comparisonMap (h := h) t x, points_map, Multiset.mem_map]
  exact ⟨fun hq => ⟨q, hq, rfl⟩, fun ⟨p, hp, he⟩ => (h t).injective he ▸ hp⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompactSpace S] in
/-- The image of the disc by `Φ t` is holomorphic in the image of `V`. -/
theorem isHolomorphicIn_comp
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J s x =
      pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (T t) d)) s x)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) :
    Bubble.IsHolomorphicIn (Φ t '' V)
      ((⟨Φ t, (Φ t).continuous⟩ : C(_, SymmetricProductSpace (T t) d)).comp u) := by
  obtain ⟨-, -, -, hsm, hhol⟩ := hu
  have he : ∀ z ∈ ball (0 : ℂ) 1, diskExtension
      ((⟨Φ t, (Φ t).continuous⟩ : C(_, SymmetricProductSpace (T t) d)).comp u) z =
      Φ t (diskExtension u z) := fun z hz => by
    simp [diskExtension, ball_subset_closedBall hz]
  refine ⟨((Φ t).contMDiff.comp_contMDiffOn hsm).congr he, fun z hz hzV => ?_⟩
  have hev : diskExtension ((⟨Φ t, (Φ t).continuous⟩ :
      C(_, SymmetricProductSpace (T t) d)).comp u) =ᶠ[𝓝 z] fun y => Φ t (diskExtension u y) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) he
  have hzV' : diskExtension u z ∈ V := by
    obtain ⟨y', hy', hyz⟩ := hzV
    exact (Φ t).injective (hyz.trans (he z hz)) ▸ hy'
  simp only [planeDeriv, hev.mfderiv_eq]
  refine planeDeriv_apply_of_pullbackPath t
    (((hsm z hz).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    (s := stripCoordinate z) ((hhol z hz).trans ?_)
  rw [hJV _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hzV']
  rfl

include hF

omit [CompactSpace S] in
/-- The divisor of `h t q` lies in the image of `V` if that of `q` lies in `V`. -/
theorem mk_mem_image_of_divisor (ht : t ∈ U) (hWV : W ⊆ V) {q : S}
    (hqV : ∀ p : Fin d → S, (∃ k, p k = q) → SymmetricProductSpace.mk p ∈ V) (p' : Fin d → T t)
    (hp' : ∃ k, p' k = h t q) : SymmetricProductSpace.mk p' ∈ Φ t '' V := by
  obtain ⟨k, hk⟩ := hp'
  have h' := hF.mk_comp_mem_image ht hWV (p := fun j => (h t).symm (p' j))
    (hqV _ ⟨k, by rw [hk, (h t).symm_apply_apply]⟩)
  simpa only [(h t).apply_symm_apply] using h'

variable (hr : ball a₀ r ⊆ U) (ht : t ∈ ball a₀ r) (hg : IsInvariantI g) (hVo : IsOpen V)
  (hT : Disjoint V (torus a ∪ torus b)) (hWV : W ⊆ V)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J s x =
    pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (T t) d)) s x)
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ)

include hr ht hg hVo hT hWV hJV hu

/-- **The number of points on a divisor.**  The comparison of the disc meets the divisor of a
point off the curves in the open strip at most as often as the multiplicity of its class. -/
theorem finite_and_ncard_comparison_le {q : S} (hqa : ∀ k, q ∉ a k) (hqb : ∀ k, q ∉ b k)
    (hqV : ∀ p : Fin d → S, (∃ k, p k = q) → SymmetricProductSpace.mk p ∈ V) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b q φ n) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        q ∈ points (comparisonMap h Φ t (stripForm u z))}.Finite ∧
      ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        q ∈ points (comparisonMap h Φ t (stripForm u z))}.ncard : ℤ) ≤ n := by
  have hu₀ := hu
  obtain ⟨-, hW, hφ, -, -⟩ := hu
  obtain ⟨v, hv, hvφ, hvn⟩ := hn
  obtain ⟨u', hu', -, huu'⟩ := hF.exists_homotopicWith_comparisonMap hr ht
    (Disjoint.mono_left hWV (hT.mono_right subset_union_left)).symm
    (Disjoint.mono_left hWV (hT.mono_right subset_union_right)).symm hW
  set C := SymFamily.symmetricMap (d := d) (h t)
  set G : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (T t) d) :=
    (⟨Φ t, (Φ t).continuous⟩ : C(_, SymmetricProductSpace (T t) d)).comp u with hG
  have hCu : C.comp u' = G := ContinuousMap.ext fun z => by
    show SymmetricProductSpace.map (h t) (u' z) = Φ t (u z)
    rw [hu']
    exact map_comparisonMap t _
  have hWD : ∀ m, IsWhitneyDisk (torus a) (torus b) x y m →
      IsWhitneyDisk (torus fun k => h t '' a k) (torus fun k => h t '' b k) (C x) (C y)
        (C.comp m) := fun m ⟨h1, h2, h3, h4⟩ =>
    ⟨fun z hz => congrArg C (h1 z hz), fun z hz => congrArg C (h2 z hz),
      fun z hz hre => SymFamily.mapsTo_symmetricMap (h t) (fun _ => Subset.rfl) (h3 z hz hre),
      fun z hz hre => SymFamily.mapsTo_symmetricMap (h t) (fun _ => Subset.rfl) (h4 z hz hre)⟩
  obtain ⟨H⟩ := ((WhitneyClass.mk_eq_mk_iff ⟨v, hv⟩ ⟨u, hW⟩).1 (hvφ.trans hφ.symm)).trans huu'
  have hH : ContinuousMap.HomotopicWith (C.comp v) (C.comp u')
      (IsWhitneyDisk (torus fun k => h t '' a k) (torus fun k => h t '' b k) (C x) (C y)) := ⟨{
    toContinuousMap := C.comp H.toHomotopy.toContinuousMap
    map_zero_left := fun z => congrArg C (H.apply_zero z)
    map_one_left := fun z => congrArg C (H.apply_one z)
    prop' := fun s => hWD _ (H.prop s) }⟩
  rw [hCu] at hH
  obtain ⟨H'⟩ := hH
  have hGW : IsWhitneyDisk (torus fun k => h t '' a k) (torus fun k => h t '' b k) (C x) (C y)
      G := by
    simpa using H'.prop 1
  have hnot : ∀ c : Fin d → Set S, (∀ k, q ∉ c k) → ∀ k, h t q ∉ h t '' c k :=
    fun c hc k ⟨p, hp, he⟩ => hc k ((h t).injective he ▸ hp)
  have hnG : HasClassMultiplicity SymmetricProductSpace.mk (fun k => h t '' a k)
      (fun k => h t '' b k) (h t q) (Quot.mk _ ⟨G, hGW⟩ :
        WhitneyClass (torus fun k => h t '' a k) (torus fun k => h t '' b k) (C x) (C y)) n :=
    ⟨C.comp v, hWD v hv, (WhitneyClass.mk_eq_mk_iff ⟨_, hWD v hv⟩ ⟨G, hGW⟩).2 ⟨H'⟩,
      SymFamily.hasMultiplicity_symmetricMap (h t) (hF.isOrientationPreservingOn (hr ht) hg) hvn⟩
  have hset : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      q ∈ points (comparisonMap h Φ t (stripForm u z))} = {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        h t q ∈ points (stripForm G z)} := by
    ext z
    refine and_congr_right fun hz => ?_
    have hball := StripDisc.stripMap_mem_closedBall
      (w := (z.1 : ℂ) + z.2 * Complex.I) (by simpa using Ioo_subset_Icc_self hz.1)
    rw [show stripForm G z = Φ t (stripForm u z) by
      simp only [stripForm]
      rw [diskExtension, dif_pos hball, diskExtension, dif_pos hball]
      rfl]
    exact mem_points_comparisonMap t _ q
  rw [hset]
  exact Bubble.finite_and_ncard_preimage_le ((Φ t).toHomeomorph.isOpenMap V hVo) (hnot a hqa)
    (hnot b hqb) (hF.mk_mem_image_of_divisor (hr ht) hWV hqV) hnG hGW rfl
    (isHolomorphicIn_comp hJV hu₀)

/-- **All divisors or none.**  The comparison of the disc meets the divisors of a connected set of
points off the curves with divisors in `V` all or none in a compact part of the strip on whose
boundary it meets none. -/
theorem forall_exists_mem_comparison {P : Set S} (hP : IsPreconnected P)
    (hPab : ∀ q ∈ P, ∀ k, q ∉ a k ∧ q ∉ b k)
    (hPV : ∀ q ∈ P, ∀ p : Fin d → S, (∃ k, p k = q) → SymmetricProductSpace.mk p ∈ V)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hQT : Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    (hin : ∀ q ∈ P, ∀ y ∈ Q, q ∈ points (comparisonMap h Φ t (stripForm u y)) → y ∈ interior Q)
    {q₁ : S} (hq₁ : q₁ ∈ P) {y₁ : ℝ × ℝ} (hy₁ : y₁ ∈ Q)
    (hqy : q₁ ∈ points (comparisonMap h Φ t (stripForm u y₁))) {p : S} (hp : p ∈ P) :
    ∃ y' ∈ interior Q, p ∈ points (comparisonMap h Φ t (stripForm u y')) := by
  have : CompactSpace (T t) := (h t).toHomeomorph.compactSpace
  set G : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (T t) d) :=
    (⟨Φ t, (Φ t).continuous⟩ : C(_, SymmetricProductSpace (T t) d)).comp u with hG
  have hval : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm G z = Φ t (stripForm u z) :=
    fun z hz => by
      have hball := StripDisc.stripMap_mem_closedBall
        (w := (z.1 : ℂ) + z.2 * Complex.I) (by simpa using hz.1)
      simp only [stripForm]
      rw [diskExtension, dif_pos hball, diskExtension, dif_pos hball]
      rfl
  have hiff : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ q,
      q ∈ points (comparisonMap h Φ t (stripForm u z)) ↔ h t q ∈ points (stripForm G z) :=
    fun z hz q => by rw [hval z hz]; exact mem_points_comparisonMap t _ q
  obtain ⟨y', hy', hpy'⟩ := Bubble.forall_exists_mem_strip
    (V := Φ t '' V) ((Φ t).toHomeomorph.isOpenMap V hVo) (f := stripForm G)
    (StripDisc.continuousOn_stripForm G)
    (fun w hw => (isHolomorphicIn_comp hJV hu).planeDeriv_comp_stripForm hw)
    (P := h t '' P) (hP.image _ (h t).continuous.continuousOn)
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact hF.mk_mem_image_of_divisor (hr ht) hWV (hPV q hq))
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun k => (hPab q hq k).1)
        (fun k => (hPab q hq k).2) φ
      refine (hF.finite_and_ncard_comparison_le hr ht hg hVo hT hWV hJV hu
        (fun k => (hPab q hq k).1) (fun k => (hPab q hq k).2) (hPV q hq) hn).1.subset
        fun z hz => ⟨hz.1, (hiff z ⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩ q).2 hz.2⟩)
    hQ hQT
    (by
      rintro _ ⟨q, hq, rfl⟩ z hz hqz
      exact hin q hq z hz ((hiff z (hQT hz) q).2 hqz))
    (mem_image_of_mem _ hq₁) hy₁ ((hiff y₁ (hQT hy₁) q₁).1 hqy) (mem_image_of_mem _ hp)
  exact ⟨y', hy', (hiff y' (hQT (interior_subset hy')) p).2 hpy'⟩

end IsTrivialisedFamily

end FloerAnalysis

end
