/-
One energy bound for the discs of the nearby structures of a trivialised family.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationDomain
import Canon.Lemmas.FloerAnalysis.CONT.FamilyLift
import Canon.Lemmas.FloerAnalysis.CONT.UniformTaming

/-!
# The energy bound near a parameter

Let `K i` be paths of almost complex structures that tend to a nearly symmetric path and are, on
`V`, the complex structures of the surfaces `T (τ i)` pulled back by `Φ (τ i)`, with `τ i` tending
to the base parameter.  A disc `u` of `K i`, followed by the comparison map, has non-negative area
density for the fixed area form and is homotopic to `u`.  So its integral is bounded by the
multiplicities of the class, and one constant bounds the energy of all these discs (Ozsváth and
Szabó, Holomorphic disks, Lemma 3.5 and p.50).

## Main results

* `FloerAnalysis.IsTrivialisedFamily.countable_diagonalPreimage_comparisonMap`: the exceptional
  points of a disc are countable.
* `FloerAnalysis.IsTrivialisedFamily.exists_eventually_energy_le_mul`: the bound.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal NNReal
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric MeasureTheory SymmetricProductSpace

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A lift of the two derivative vectors of the comparison map along `u` is carried to those of
`u` by the derivative of `tupleMap h Φ t`. -/
theorem mfderiv_tupleMap_of_isVectorLift (t : E) {u : ℂ → SymmetricProductSpace S d} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u Ω) {z : ℂ} (hz : z ∈ Ω)
    {p : Fin d → S} {v w : Fin d → ℂ}
    (hl : IsVectorLift (fun y => comparisonMap h Φ t (u y)) z p v w) :
    mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ t) p v = planeDeriv u z 1 ∧
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ t) p w = planeDeriv u z Complex.I := by
  obtain ⟨hp, hinj, hv, hw⟩ := hl
  obtain ⟨W, P, hzW, hP, rfl, hd⟩ := exists_isLocalLift_comparisonMap t hΩ hu hz hp hinj
  obtain ⟨-, -, hv', hw'⟩ := hP.isVectorLift hzW
  obtain rfl := (bijective_mkDeriv hinj).1 (hv.trans hv'.symm)
  obtain rfl := (bijective_mkDeriv hinj).1 (hw.trans hw'.symm)
  exact ⟨hd z hzW 1, hd z hzW Complex.I⟩

namespace IsTrivialisedFamily

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ t : E} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {u : ℂ → SymmetricProductSpace S d}

include hF

/-- For a disc that solves the equation of the complex structure of `T t` where it enters `V`, the
comparison map along it meets the diagonal in a countable set of the open disc. -/
theorem countable_diagonalPreimage_comparisonMap (ht : t ∈ U) (hWV : W ⊆ V) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, u z ∈ V → planeDeriv u z Complex.I =
      pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (T t) d))
        (stripCoordinate z) (u z) (planeDeriv u z 1))
    (hne : ∃ z ∈ ball (0 : ℂ) 1, (points (comparisonMap h Φ t (u z))).Nodup) :
    {z ∈ ball (0 : ℂ) 1 | ¬ (points (comparisonMap h Φ t (u z))).Nodup}.Countable := by
  have hnd : ∀ z, (points (comparisonMap h Φ t (u z))).Nodup ↔ (points (Φ t (u z))).Nodup :=
    fun z => by
      rw [comparisonMap, points_map]
      exact Multiset.nodup_map_iff_of_injective (h t).symm.injective
  simp only [hnd] at hne ⊢
  refine countable_diagonalPreimage ((Φ t).toHomeomorph.isOpenMap V hV) ?_ isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected ((Φ t).contMDiff.comp_contMDiffOn hu)
    (fun z hz hzV => ?_) hne
  · rintro _ ⟨q, hq, rfl⟩
    have hp : ¬ Injective fun k => (h t).symm (q k) := fun hi => hq fun i j hij => hi (by
      simp only [hij])
    have := hF.mk_comp_mem_image ht hWV (hdiag ⟨_, hp, rfl⟩)
    simp only [(h t).apply_symm_apply] at this
    exact this
  · have hzV' : u z ∈ V := by
      obtain ⟨y, hy, hyz⟩ := hzV
      exact (Φ t).injective hyz ▸ hy
    exact planeDeriv_apply_of_pullbackPath t
      (((hu z hz).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
      (heq z hz hzV')

/-- At a point of a disc of a path equal to the pulled back complex structure on `V`, the lifted
vectors have non-negative area where the disc is in `V`, and their squares are bounded by the
area everywhere. -/
theorem sum_sq_le_of_isVectorLift (ht : t ∈ U) (hWV : W ⊆ V) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂)
    (hsq : ∀ (p : Fin d → S) (v w : Fin d → ℂ),
      (∀ k, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) (p k) (w k)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) (p k) (v k))) →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C₁ * ∑ k, g.inner (p k) (Complex.I * v k) (w k))
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
      ∀ v w : Fin d → ℂ, mkDeriv p w = J s (SymmetricProductSpace.mk p) (mkDeriv p v) →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C₂ * ∑ k, g.inner (p k) (Complex.I * v k) (w k))
    (hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J s x =
      pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (T t) d)) s x)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u (ball 0 1))
    (heq : planeDeriv u z Complex.I = J (stripCoordinate z) (u z) (planeDeriv u z 1))
    {p : Fin d → S} {v w : Fin d → ℂ}
    (hl : IsVectorLift (fun y => comparisonMap h Φ t (u y)) z p v w) :
    0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        (C₁ + C₂) * ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
      (u z ∈ V → ∀ k, 0 ≤ g.inner (p k) (Complex.I * v k) (w k)) := by
  have hs := MultiplicityPositive.stripCoordinate_mem_Icc hz
  obtain ⟨hv, hw⟩ := mfderiv_tupleMap_of_isVectorLift t isOpen_ball hu hz hl
  have hpu : tupleMap h Φ t p = u z := tupleMap_eq_of_comparisonMap hl.1.symm
  have hsum : 0 ≤ ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) :=
    Finset.sum_nonneg fun k _ =>
      add_nonneg (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)
  by_cases hzV : u z ∈ V
  · have hk : ∀ k, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) (p k) (w k)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) (p k) (v k)) := by
      refine eq_I_mul_of_mfderiv_tupleMap (Φ := Φ) hl.2.1 (s := stripCoordinate z) ?_
      rw [hw, hv, hpu, heq, hJV _ hs _ hzV]
    have hle := hsq p v w hk
    have h0 : 0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) :=
      nonneg_of_mul_nonneg_right (hsum.trans hle) hC₁
    refine ⟨h0, hle.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) h0),
      fun _ k => ?_⟩
    rw [hF.inner_I_mul_eq_of_mfderiv ht (hk k)]
    exact inner_surface_self_nonneg _ _ _
  · have hp : SymmetricProductSpace.mk p = u z :=
      hl.1.trans (hF.comparisonMap_of_notMem ht fun hW => hzV (hWV hW))
    have hpW : SymmetricProductSpace.mk p ∉ W := fun hW => hzV (hp ▸ hWV hW)
    rw [hF.mfderiv_tupleMap_of_notMem ht hpW] at hv hw
    have hle := htame _ hs p (hp ▸ hzV) v w (by rw [hw, hv, hp, heq])
    have h0 : 0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) :=
      nonneg_of_mul_nonneg_right (hsum.trans hle) hC₂
    exact ⟨h0, hle.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) h0),
      fun h' => absurd h' hzV⟩

variable [CompactSpace S]
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  {a b : Fin d → Set S} {B : Set S}

/-- **The energy bound near a parameter.**  One constant `C` bounds, eventually, the energy of the
discs of finite energy of the paths `K i` by `C` times any bound on the multiplicities of their
classes at the marked points. -/
theorem exists_eventually_energy_le_mul (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hN : IsChartNull (⋃ k, a k ∪ b k)) (hB : MeetsEveryRegion a b B)
    (hV : IsNearlySymmetricData SymmetricProductSpace.mk B (torus a ∪ torus b) V g) (hWV : W ⊆ V)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀)
    {ι : Type*} {l : Filter ι} {τ : ι → E} (hτ : Tendsto τ l (𝓝 a₀))
    {K : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : Tendsto K l (𝓝 J₀))
    (hKac : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (K i))
    (hKV : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, K i s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (T (τ i)) d)) s x) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ (x y : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus a) (torus b) x y)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (K i) (torus a) (torus b) x y φ →
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ →
      ∀ M : ℕ, (∀ z ∈ B, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b z φ n →
        n ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨hVo, hdiag, -, hT, hg⟩ := hV
  obtain ⟨CG, hCG0, hCG⟩ := exists_eventually_inner_mfderiv_le (g := g) G hF.isOpen_params
    hF.base_mem hF.contMDiffOn_tupleMap
  obtain ⟨C₁, hC₁0, hC₁⟩ := hF.exists_eventually_sum_sq_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_eventually_path_sum_sq_le (g := g) hVo hdiag hJ₀
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_sum_sq_le_inner_mkDeriv (g := g) G hVo hdiag
  obtain ⟨A, hA⟩ := exists_lintegral_areaDensity_le g hg
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  set D : ℝ := CG * (C₁ + C₂) with hDdef
  refine ⟨D.toNNReal * A, ?_⟩
  filter_upwards [hτ.eventually hCG, hτ.eventually hC₁,
    (tendsto_nhdsWithin_iff.2 ⟨hK, hKac⟩).eventually hC₂, hτ.eventually (ball_mem_nhds a₀ hr),
    hKV] with i hG hsq htame hir hJV x y φ u hu hfin M hM
  have ht : τ i ∈ U := hrU hir
  obtain ⟨-, hW, hφ, hsm, hhol⟩ := hu
  obtain ⟨w, hw, hwd, hwu⟩ := hF.exists_homotopicWith_comparisonMap hrU hir
    (Disjoint.mono_left hWV (hT.mono_right subset_union_left)).symm
    (Disjoint.mono_left hWV (hT.mono_right subset_union_right)).symm hW
  have hwφ : Quot.mk _ ⟨w, hwd⟩ = φ := (Quot.sound hwu.symm).trans hφ
  have hwf : diskExtension w = fun z => comparisonMap h Φ (τ i) (diskExtension u z) := by
    funext z
    simp only [diskExtension]
    split_ifs <;> exact hw _
  set f := diskExtension u with hfdef
  set e : ℂ → ℝ := fun z => G.inner (f z) (planeDeriv f z 1) (planeDeriv f z 1) +
    G.inner (f z) (planeDeriv f z Complex.I) (planeDeriv f z Complex.I) with hedef
  have henergy : energy G (ball 0 1) f = 2⁻¹ * ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (e z) :=
    rfl
  have hZ : {z ∈ ball (0 : ℂ) 1 | ¬ (points (diskExtension w z)).Nodup}.Countable := by
    rw [hwf]
    refine hF.countable_diagonalPreimage_comparisonMap ht hWV hVo hdiag hsm
      (fun z hz hzV => (hhol z hz).trans ?_) ?_
    · rw [hJV _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hzV]
      rfl
    · simpa only [hwf] using exists_nodup_of_disjoint hdiag hT hwd
  have hlift : ∀ z ∈ ball (0 : ℂ) 1, (points (diskExtension w z)).Nodup →
      ∃ W P, z ∈ W ∧ IsLocalLift (diskExtension w) W P := by
    intro z hz hn
    rw [hwf] at hn ⊢
    obtain ⟨p, hp⟩ := mk_surjective (comparisonMap h Φ (τ i) (f z))
    obtain ⟨W', P, hzW, hP, -, -⟩ := exists_isLocalLift_comparisonMap (τ i) isOpen_ball hsm hz hp
      (nodup_points_mk.1 (hp ▸ hn))
    exact ⟨W', P, hzW, hP⟩
  have hkey : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : Fin d → S) (v v' : Fin d → ℂ),
      IsVectorLift (diskExtension w) z p v v' →
      0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (v' k) ∧
      e z ≤ D * ∑ k, g.inner (p k) (Complex.I * v k) (v' k) ∧
      ∑ k, ENNReal.ofReal (-g.inner (p k) (Complex.I * v k : ℂ) (v' k)) ≤
        ENNReal.ofReal C₃ * ENNReal.ofReal (e z) := by
    intro z hz p v v' hl
    rw [hwf] at hl
    obtain ⟨h0, hle, hnn⟩ := hF.sum_sq_le_of_isVectorLift ht hWV hC₁0 hC₂0 hsq htame hJV hz hsm
      (hhol z hz) hl
    obtain ⟨hv, hv'⟩ := mfderiv_tupleMap_of_isVectorLift (τ i) isOpen_ball hsm hz hl
    have hpu : tupleMap h Φ (τ i) p = f z := tupleMap_eq_of_comparisonMap hl.1.symm
    refine ⟨h0, ?_, ?_⟩
    · have h1 : G.inner (f z) (planeDeriv f z 1) (planeDeriv f z 1) ≤
          CG * ∑ k, g.inner (p k) (v k) (v k) := by
        rw [← hv, ← hpu]
        exact hG p v
      have h2 : G.inner (f z) (planeDeriv f z Complex.I) (planeDeriv f z Complex.I) ≤
          CG * ∑ k, g.inner (p k) (v' k) (v' k) := by
        rw [← hv', ← hpu]
        exact hG p v'
      rw [hDdef, mul_assoc]
      refine (add_le_add h1 h2).trans ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left hle hCG0
    by_cases hzV : f z ∈ V
    · exact (Finset.sum_eq_zero fun k _ =>
        ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 (hnn hzV k))).trans_le zero_le
    · have hp : SymmetricProductSpace.mk p = f z :=
        hl.1.trans (hF.comparisonMap_of_notMem ht fun hW' => hzV (hWV hW'))
      have hpW : SymmetricProductSpace.mk p ∉ W := fun hW' => hzV (hp ▸ hWV hW')
      rw [hF.mfderiv_tupleMap_of_notMem ht hpW] at hv hv'
      have h1 := hC₃ p (hp ▸ hzV) v
      have h2 := hC₃ p (hp ▸ hzV) v'
      rw [hv, hp] at h1
      rw [hv', hp] at h2
      set s : Fin d → ℝ := fun k => g.inner (p k) (v k) (v k) + g.inner (p k) (v' k) (v' k)
        with hs
      have hs0 : ∀ k, 0 ≤ s k := fun k =>
        add_nonneg (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)
      calc ∑ k, ENNReal.ofReal (-g.inner (p k) (Complex.I * v k : ℂ) (v' k))
          ≤ ∑ k, ENNReal.ofReal (s k) := Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal
            ((neg_inner_I_mul_le hg (p k) (v k) (v' k)).trans (half_le_self (hs0 k)))
        _ = ENNReal.ofReal (∑ k, s k) := (ENNReal.ofReal_sum_of_nonneg fun k _ => hs0 k).symm
        _ ≤ ENNReal.ofReal (C₃ * e z) := ENNReal.ofReal_le_ofReal (by
            simp only [hs, Finset.sum_add_distrib, hedef, mul_add]
            exact add_le_add h1 h2)
        _ = ENNReal.ofReal C₃ * ENNReal.ofReal (e z) := ENNReal.ofReal_mul hC₃0
  have hD : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ areaDensity g (diskExtension w) z := fun z hz => by
    by_cases hn : (points (diskExtension w z)).Nodup
    · obtain ⟨p, hp⟩ := mk_surjective (diskExtension w z)
      obtain ⟨v, v', hl⟩ := exists_isVectorLift hp (nodup_points_mk.1 (hp ▸ hn))
      rw [areaDensity_eq_of_lift hl]
      exact (hkey z hz p v v' hl).1
    · exact (areaDensity_eq_zero_of_not_nodup hn).ge
  have hint : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal C₃ * ENNReal.ofReal (e z) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top fun h' => hfin ?_
    rw [henergy, h', ENNReal.mul_top (by simp)]
  have hcount := hA d (ball 0 1) (diskExtension w) isOpen_ball hZ hlift hD _ hint
    (fun z hz p v v' hl => (hkey z hz p v v' hl).2.2) _ hN
    (fun q hq => isCompact_setOf_mem_points hwd hq) M fun q hq F ε hF' hε =>
      hasClassMultiplicity_le ha hb hB hM hq
        ⟨w, hwd, hwφ, hasMultiplicity_sum_sign hwd hq hF' hε⟩
  have hae : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (e z) ≤ ∫⁻ z in ball (0 : ℂ) 1,
      (D.toNNReal : ℝ≥0∞) * ENNReal.ofReal (areaDensity g (diskExtension w) z) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hZ.measure_zero volume))] with z hz hzZ
    obtain ⟨p, hp⟩ := mk_surjective (diskExtension w z)
    have hn : (points (diskExtension w z)).Nodup := not_not.1 fun hn => hzZ ⟨hz, hn⟩
    obtain ⟨v, v', hl⟩ := exists_isVectorLift hp (nodup_points_mk.1 (hp ▸ hn))
    rw [areaDensity_eq_of_lift hl, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      Real.coe_toNNReal _ (mul_nonneg hCG0 (add_nonneg hC₁0.le hC₂0.le))]
    exact ENNReal.ofReal_le_ofReal (hkey z hz p v v' hl).2.1
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hae
  rw [henergy, ENNReal.coe_mul, mul_assoc]
  calc 2⁻¹ * ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (e z)
      ≤ 1 * ((D.toNNReal : ℝ≥0∞) *
          ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (areaDensity g (diskExtension w) z)) :=
        mul_le_mul' (ENNReal.inv_le_one.2 (by norm_num)) hae
    _ ≤ D.toNNReal * (A * M) := by rw [one_mul]; exact mul_le_mul' le_rfl hcount

end IsTrivialisedFamily

end FloerAnalysis
