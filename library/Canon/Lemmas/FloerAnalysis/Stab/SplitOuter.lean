/-
The tuple of the other points of a map into the product piece of a split path.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.EN.CoveredArea
import Canon.Lemmas.FloerAnalysis.Stab.GlueDisk
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath

/-!
# The outer part of a map into the product piece

A map `v` into the product piece of a holomorphic identification `f` and an open set `W` is the
gluing of its outer part, a tuple of the first surface, and of the point in `W`.  Where `v` solves
the equation of a split path, the outer part solves that of the path scaled towards `i` by the
cut-off at the inner point, which is holomorphic; where the cut-off is one this is the equation of
the path itself.  When `f` keeps the metrics, the area density of the outer part is at most that
of `v`, and it bounds the Dirichlet density with one constant for all the scaled structures.

## Main results

* `FloerAnalysis.Stab.mfderiv_eq_splitDeriv`: the derivative splits.
* `FloerAnalysis.Stab.split_equation`: the two components of the equation.
* `FloerAnalysis.Stab.isLocalLift_cons_split`: a lift.
* `FloerAnalysis.Stab.isStripSolution_split`: the outer part of a strip solution.
* `FloerAnalysis.Stab.nodup_split_iff`: distinct points.
* `FloerAnalysis.Stab.areaDensity_split_le`: the two densities.
* `FloerAnalysis.Stab.exists_isTamedField_scaleToI`: the scaled structures are uniformly tamed.
* `FloerAnalysis.Stab.exists_forall_sq_norm_fderiv_le`: the Dirichlet density.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- A linear map of the plane with the supremum norm is bounded by the squares of its values at
the unit vectors. -/
theorem sq_norm_le_two_mul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : ℝ × ℝ →L[ℝ] W) : ‖L‖ ^ 2 ≤ 2 * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (L.opNorm_le_bound (add_nonneg (norm_nonneg (L (1, 0)))
    (norm_nonneg (L (0, 1)))) fun p => ?_) 2).trans (by
      nlinarith [sq_nonneg (‖L (1, 0)‖ - ‖L (0, 1)‖)])
  have hp : L p = p.1 • L (1, 0) + p.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [hp, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, mul_comm]
  · exact mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _)

/-- The derivative of a map of the plane read in the complex coordinate. -/
theorem mfderiv_comp_equivRealProd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {F : ℝ × ℝ → X} {w : ℂ}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) F (Complex.equivRealProdCLM w)) (a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (F ∘ Complex.equivRealProdCLM) w a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) F (Complex.equivRealProdCLM w)
        (Complex.equivRealProdCLM a) := by
  rw [mfderiv_comp w h Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  rfl

namespace Stab

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W) (hd : Disjoint f.target W)
  (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)

include hf hf'

/-- **The derivative** of a map into the product piece splits into those of the outer part and of
the inner point. -/
theorem mfderiv_eq_splitDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → SymmetricProductSpace S' (d + 1)} {z : E}
    (hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z)
    (hz : v z ∈ (splitChart f hW hd).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) (fun w => ((splitChart f hW hd).symm (v w)).1) z ∧
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun w => ((splitChart f hW hd).symm (v w)).2) z ∧
      ∀ a : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z a =
        splitDeriv f hW hd ((splitChart f hW hd).symm (v z))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) (fun w => ((splitChart f hW hd).symm (v w)).1) z a,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun w => ((splitChart f hW hd).symm (v w)).2) z a) := by
  set Φ := splitChart (d := d) f hW hd
  have hq : MDifferentiableAt 𝓘(ℝ, E) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      (fun w => Φ.symm (v w)) z :=
    (((contMDiffOn_splitChart_symm f hW hd hf hf').mdifferentiableOn
      (by simp)).mdifferentiableAt (Φ.open_target.mem_nhds hz)).comp z hv
  refine ⟨hq.fst, hq.snd, fun a => ?_⟩
  have hev : v =ᶠ[𝓝 z] fun w => Φ (Φ.symm (v w)) := by
    filter_upwards [hv.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hz)] with w hw
    exact (Φ.right_inv hw).symm
  have hh := HasMFDerivAt.comp z
    ((((contMDiffOn_splitChart f hW hd hf hf').mdifferentiableOn (by simp)).mdifferentiableAt
      (Φ.open_source.mem_nhds (Φ.map_target hz))).hasMFDerivAt)
    (hq.fst.hasMFDerivAt.prodMk hq.snd.hasMFDerivAt)
  rw [hev.mfderiv_eq]
  exact DFunLike.congr_fun (hh.mfderiv :) a

/-- **The equation.**  Where a map solves `a + J' b = 0` for a structure that is the split path,
the outer part solves it for the path scaled by the cut-off at the inner point and the inner
point for `i`. -/
theorem split_equation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → SymmetricProductSpace S' (d + 1)} {z : E}
    (hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z)
    (hz : v z ∈ (splitChart f hW hd).target) {χ : S' → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {s : ℝ}
    {A : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)}
    (hA : ∀ ξ, A ξ = splitPath f hW hd χ J s (v z) ξ) {a b : E}
    (heq : (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z a) +
      A (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (d + 1) → ℂ) v z b) = 0) :
    (show Fin d → ℂ from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ) (fun w => ((splitChart f hW hd).symm (v w)).1) z a) +
        Scaling.scaleToI (χ ((splitChart f hW hd).symm (v z)).2)
          (Scaling.modelMap (J s ((splitChart f hW hd).symm (v z)).1))
          (show Fin d → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℂ)
            (fun w => ((splitChart f hW hd).symm (v w)).1) z b) = 0 ∧
      (show ℂ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun w => ((splitChart f hW hd).symm (v w)).2) z a) +
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
          (fun w => ((splitChart f hW hd).symm (v w)).2) z b) = 0 := by
  set Φ := splitChart (d := d) f hW hd
  have hdv := (mfderiv_eq_splitDeriv f hW hd hf hf' hv hz).2.2
  set L := splitDeriv f hW hd (Φ.symm (v z))
  have hinj : ∀ u, L u = 0 → u = 0 := fun u hu => by
    have h := (splitDeriv_inverse f hW hd hf hf' (Φ.map_target hz)).1 u
    rw [show L u = 0 from hu, map_zero] at h
    exact h.symm
  obtain ⟨⟨x, e⟩, hp, hxe⟩ : ∃ p ∈ Φ.source, Φ p = v z :=
    ⟨_, Φ.map_target hz, Φ.right_inv hz⟩
  have hsymm : Φ.symm (v z) = (x, e) := by rw [← hxe, Φ.left_inv hp]
  have h2 : ∀ (p : Fin d → ℂ) (τ : ℂ), A (L (p, τ)) =
      L (Scaling.scaleToI (χ (Φ.symm (v z)).2) (Scaling.modelMap (J s (Φ.symm (v z)).1)) p,
        Complex.I * τ) := fun p τ => by
    rw [hA]
    simp only [L]
    rw [hsymm, ← hxe]
    exact splitPath_apply f hW hd hf hf' s hp p τ
  exact Prod.mk.inj (hinj _ ((map_add L _ _).trans ((congrArg₂
    (fun a b : Fin (d + 1) → ℂ => a + b) (hdv a).symm
    ((h2 _ _).symm.trans (congrArg A (hdv b).symm))).trans heq)))

/-- **The outer part of a strip solution.**  Where a strip solution lies in the product piece,
the path there is the split path and the cut-off is one, the outer part is a strip solution. -/
theorem isStripSolution_split {χ : S' → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℝ → ∀ y : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    {T₀ T₁ : Set (SymmetricProductSpace S' (d + 1))} {R₀ R₁ : Set (SymmetricProductSpace S d)}
    {v : ℝ × ℝ → SymmetricProductSpace S' (d + 1)} {U : Set (ℝ × ℝ)}
    (hv : IsStripSolution T₀ T₁ (fun z => J' z.1) U v)
    (hmem : ∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, v z ∈ (splitChart f hW hd).target)
    (hJ' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ (splitChart (d := d) f hW hd).target,
      ∀ ξ : Fin (d + 1) → ℂ, J' s y ξ = splitPath f hW hd χ J s y ξ)
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.modelMap (J s x) * Scaling.modelMap (J s x) = -1 ∧
      IsUnit (Scaling.modelMap (J s x) + Scaling.mulI (Fin d → ℂ)))
    (hone : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, χ ((splitChart f hW hd).symm (v z)).2 = 1)
    (h₀ : ∀ y ∈ T₀, y ∈ (splitChart f hW hd).target → ((splitChart f hW hd).symm y).1 ∈ R₀)
    (h₁ : ∀ y ∈ T₁, y ∈ (splitChart f hW hd).target → ((splitChart f hW hd).symm y).1 ∈ R₁) :
    IsStripSolution R₀ R₁ (fun z => J z.1) U
      (fun z => ((splitChart f hW hd).symm (v z)).1) := by
  refine ⟨hv.isOpen, contMDiff_fst.comp_contMDiffOn
    ((contMDiffOn_splitChart_symm f hW hd hf hf').comp hv.contMDiffOn hmem),
    fun z hz => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have hzS : z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ := ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
    have hdz : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ) v z :=
      ((hv.contMDiffOn z hzS).contMDiffAt (mem_of_superset
        ((hv.isOpen.inter (isOpen_Ioo.prod isOpen_univ)).mem_nhds hz)
        (inter_subset_inter_right _ (prod_mono Ioo_subset_Icc_self subset_rfl)))).mdifferentiableAt
          (by simp)
    have h := (split_equation f hW hd hf hf' hdz (hmem z hzS) (χ := χ) (J := J)
      (A := J' z.1 (v z)) (hJ' z.1 hzS.2.1 _ (hmem z hzS)) (hv.equation z hz)).1
    rw [hone z hz, Scaling.scaleToI_one (hsq z.1 hzS.2.1 _).1 (hsq z.1 hzS.2.1 _).2] at h
    exact h
  · exact h₀ _ (hv.edge_zero r hr) (hmem _ ⟨hr, ⟨le_rfl, zero_le_one⟩, mem_univ _⟩)
  · exact h₁ _ (hv.edge_one r hr) (hmem _ ⟨hr, ⟨zero_le_one, le_rfl⟩, mem_univ _⟩)

/-- **The inner point is holomorphic** where the map is in the product piece and solves the
equation of the split path. -/
theorem mdifferentiableAt_split_inner {χ : S' → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {s : ℝ}
    {v : ℝ × ℝ → SymmetricProductSpace S' (d + 1)} {w : ℂ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ) v (Complex.equivRealProdCLM w))
    (hz : v (Complex.equivRealProdCLM w) ∈ (splitChart f hW hd).target)
    {A : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)}
    (hA : ∀ ξ, A ξ = splitPath f hW hd χ J s (v (Complex.equivRealProdCLM w)) ξ)
    (heq : (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ) v
        (Complex.equivRealProdCLM w) (1, 0)) +
      A (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ) v (Complex.equivRealProdCLM w) (0, 1)) = 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      ((fun z => ((splitChart f hW hd).symm (v z)).2) ∘ Complex.equivRealProdCLM) w := by
  obtain ⟨-, hi, -⟩ := mfderiv_eq_splitDeriv f hW hd hf hf' hv hz
  refine mdifferentiableAt_complex_of_real
    (hi.comp w Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt) ?_
  have key : ∀ a b : ℂ, a + Complex.I * b = 0 → b = Complex.I * a := fun a b h => by
    linear_combination (-Complex.I) * h + b * Complex.I_mul_I
  rw [mfderiv_comp_equivRealProd_apply hi, mfderiv_comp_equivRealProd_apply hi,
    show Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) by simp,
    show Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) by simp]
  exact key _ _ (split_equation f hW hd hf hf' hv hz hA heq).2

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S']
  [RiemannSurface S'] hf hf' in
/-- A tuple of the product piece has distinct points exactly when its outer part has. -/
theorem nodup_split_iff {y : SymmetricProductSpace S' (d + 1)}
    (hy : y ∈ (splitChart f hW hd).target) :
    (points y).Nodup ↔ (points ((splitChart f hW hd).symm y).1).Nodup := by
  set q := (splitChart f hW hd).symm y
  have hq := (mem_splitChart_source f hW hd).1 ((splitChart f hW hd).map_target hy)
  conv_lhs => rw [← (splitChart f hW hd).right_inv hy, coe_splitChart, points_gluePoint,
    Multiset.nodup_cons]
  refine ⟨fun h => h.2.of_map _, fun h => ⟨fun hmem => ?_,
    h.map_on fun a ha b hb => f.injOn (hq.1 a ha) (hq.1 b hb)⟩⟩
  obtain ⟨a, ha, hae⟩ := Multiset.mem_map.1 hmem
  exact disjoint_left.1 hd (f.map_source (hq.1 a ha)) (hae.symm ▸ hq.2)

/-- **The density.**  Where the inner point is holomorphic and, `f` keeping the metrics, the
density of the outer part is at most that of the map. -/
theorem areaDensity_split_le
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    (hgf : ∀ x ∈ f.source, ∀ a b : ℂ, g'.inner (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x a)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x b) = g.inner x a b)
    {v : ℂ → SymmetricProductSpace S' (d + 1)} {w : ℂ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) v w)
    (hz : v w ∈ (splitChart f hW hd).target)
    (hinner : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun z => ((splitChart f hW hd).symm (v z)).2) w (1 : ℂ)) +
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun z => ((splitChart f hW hd).symm (v z)).2) w Complex.I) = 0) :
    areaDensity g (fun z => ((splitChart f hW hd).symm (v z)).1) w ≤ areaDensity g' v w := by
  set Φ := splitChart (d := d) f hW hd
  by_cases hn : (points (v w)).Nodup
  swap
  · rw [areaDensity_eq_zero_of_not_nodup hn, areaDensity_eq_zero_of_not_nodup
      (u := fun z => (Φ.symm (v z)).1) fun h => hn ((nodup_split_iff f hW hd hz).2 h)]
  obtain ⟨-, -, hD⟩ := mfderiv_eq_splitDeriv f hW hd hf hf' hv hz
  set q := Φ.symm (v w) with hq
  obtain ⟨r, hr⟩ := mk_surjective q.1
  have hsrc : ((SymmetricProductSpace.mk r, q.2) : SymmetricProductSpace S d × S') ∈ Φ.source := by
    rw [hr]
    exact Φ.map_target hz
  have hrs : ∀ k, r k ∈ f.source := fun k =>
    ((mem_splitChart_source f hW hd).1 hsrc).1 _ (mem_points_mk.2 ⟨k, rfl⟩)
  have hmk : SymmetricProductSpace.mk (Fin.cons q.2 fun k => f (r k)) = v w := by
    refine Eq.trans ?_ (Φ.right_inv hz)
    rw [show Φ.symm (v w) = (SymmetricProductSpace.mk r, q.2) from Prod.ext hr.symm rfl,
      splitChart_apply, map_mk, appendPoint_mk]
    rfl
  have hinj' : Function.Injective (Fin.cons q.2 fun k => f (r k) : Fin (d + 1) → S') :=
    nodup_points_mk.1 (hmk.symm ▸ hn)
  have hinj : Function.Injective r := fun i j h => Fin.succ_injective _ (hinj' (by simp [h]))
  obtain ⟨a, b, hl⟩ := exists_isVectorLift (u := fun z => (Φ.symm (v z)).1) (z := w) hr hinj
  set τ : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (Φ.symm (v z)).2) w (1 : ℂ) with hτ
  have hτ' : (show ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (Φ.symm (v z)).2) w Complex.I) = Complex.I * τ := by
    have key : ∀ a b : ℂ, a + Complex.I * b = 0 → b = Complex.I * a := fun a b h => by
      linear_combination (-Complex.I) * h + b * Complex.I_mul_I
    exact key _ _ hinner
  set df : Fin d → (ℂ →L[ℝ] ℂ) := fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (r k) with hdf
  have hlift : IsVectorLift v w
      (Fin.cons q.2 fun k => f (r k)) (Fin.cons τ fun k => df k (a k))
      (Fin.cons (Complex.I * τ) fun k => df k (b k)) := by
    have key : ∀ (a : Fin d → ℂ) (τ ξ : ℂ),
        mkDeriv r a = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun z => (Φ.symm (v z)).1) w ξ →
        τ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (Φ.symm (v z)).2) w ξ →
        mkDeriv (Fin.cons q.2 fun k => f (r k)) (Fin.cons τ fun k => df k (a k)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) v w ξ := by
      intro a τ ξ ha hτ
      refine (mkDeriv_cons f hW hd hf hf' hsrc a τ).trans ?_
      rw [hD ξ, ha, hτ]
      have hp : ((SymmetricProductSpace.mk r, q.2) : SymmetricProductSpace S d × S') = q :=
        Prod.ext hr rfl
      rw [hp]
    exact ⟨hmk, hinj', key a τ 1 hl.2.2.1 hτ, key b _ Complex.I hl.2.2.2 hτ'.symm⟩
  rw [areaDensity_eq_of_lift hl]
  refine le_trans ?_ (le_of_eq (areaDensity_eq_of_lift (g := g') hlift).symm)
  refine le_of_le_of_eq ?_ (Fin.sum_univ_succ (fun k => g'.inner _ _ _)).symm
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine le_add_of_nonneg_of_le (inner_surface_self_nonneg g' q.2 (Complex.I * τ))
    (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [← hgf (r k) (hrs k)]
  exact congrArg (fun ζ : ℂ => g'.inner (f (r k)) ζ (df k (b k)))
    (mfderiv_mul_I f hf (hrs k) (a k))

/-- **A lift.**  A local lift of the outer part with the inner point in front is a local lift of
the map. -/
theorem isLocalLift_cons_split {v : ℂ → SymmetricProductSpace S' (d + 1)} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hv : ∀ y ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) v y)
    (hvt : ∀ y ∈ Ω, v y ∈ (splitChart f hW hd).target) {U : Set ℂ} {P : ℂ → Fin d → S}
    (hP : IsLocalLift (fun y => ((splitChart f hW hd).symm (v y)).1) U P) :
    IsLocalLift v (U ∩ Ω)
      (fun y => Fin.cons ((splitChart f hW hd).symm (v y)).2 fun k => f (P y k)) := by
  set Φ := splitChart (d := d) f hW hd
  refine ⟨hP.1.inter hΩ, fun y hy => ?_⟩
  obtain ⟨hmk, hinj, hdiff, hder⟩ := hP.2 y hy.1
  obtain ⟨-, hi, hD⟩ := mfderiv_eq_splitDeriv f hW hd hf hf' (hv y hy.2) (hvt y hy.2)
  have hq : (SymmetricProductSpace.mk (P y), (Φ.symm (v y)).2) = Φ.symm (v y) := Prod.ext hmk rfl
  have hsrc : ((SymmetricProductSpace.mk (P y), (Φ.symm (v y)).2) :
      SymmetricProductSpace S d × S') ∈ Φ.source := by
    rw [hq]
    exact Φ.map_target (hvt y hy.2)
  obtain ⟨hr, hin⟩ := (mem_splitChart_source f hW hd).1 hsrc
  have hrs : ∀ k, P y k ∈ f.source := fun k => hr _ (mem_points_mk.2 ⟨k, rfl⟩)
  have hmdf : ∀ k, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (P y k) := fun k =>
    mdifferentiableAt_real_of_complex
      ((hf.mdifferentiableOn (by simp)).mdifferentiableAt (f.open_source.mem_nhds (hrs k)))
  refine ⟨?_, Fin.cons_injective_iff.2 ⟨fun ⟨k, hk⟩ => ?_,
    fun i j h => hinj (f.injOn (hrs i) (hrs j) h)⟩, fun k => ?_, fun ξ => ?_⟩
  · refine Eq.trans ?_ (Φ.right_inv (hvt y hy.2))
    rw [← hq, splitChart_apply, map_mk, appendPoint_mk]
    rfl
  · exact disjoint_left.1 hd (f.map_source (hrs k)) ((show f (P y k) = _ from hk) ▸ hin)
  · induction k using Fin.cases with
    | zero => simpa using hi
    | succ k =>
      simp only [Fin.cons_succ]
      exact (hmdf k).comp y (hdiff k)
  · have hm := mkDeriv_cons f hW hd hf hf' hsrc (fun k => derivAt (fun y => P y k) y ξ)
      (derivAt (fun y => (Φ.symm (v y)).2) y ξ)
    refine Eq.trans ?_ (hm.trans ?_)
    · congr 1
      funext k
      induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        simp only [Fin.cons_succ]
        exact DFunLike.congr_fun (mfderiv_comp (I' := 𝓘(ℝ, ℂ)) y (hmdf k) (hdiff k)) ξ
    · rw [hq, hder]
      exact (hD ξ).symm

end Stab

section Tamed

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
  (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)

include G hV hdiag hg hJ

/-- **The scaled structures are uniformly tamed**: one constant serves every time and every
amount of scaling. -/
theorem Stab.exists_isTamedField_scaleToI :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1,
      IsTamedField g G V C (Scaling.scaledPath (fun _ _ => a) J s) := by
  obtain ⟨C, hC0, hC⟩ := exists_isTamedField_of_isCompact g G hV hdiag hg
    (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (isCompact_Icc.prod isCompact_Icc)
    (J := fun l : ℝ × ℝ => Scaling.scaledPath (fun _ _ => l.2) J l.1)
    (Stab.contMDiffOn_scaleToI hJ.1 fun s hs t ht x =>
      Stab.isUnit_scaling hdiag hg hJ hs ht x).continuousOn
    (fun l hl x hx v => Scaling.scaledPath_apply_of_eq (hJ.2.1 l.1 hl.1 x hx) v)
    fun l hl p hp v w hv hvw => by
      obtain ⟨B, hs, hI, hpos, ⟨hsq, hB⟩, htame⟩ := Scaling.exists_form hdiag hg hJ hl.1 hp
      exact htame _ (fun c hc => Scaling.scaleToI_pos B hs hI hpos hsq hB hl.2 hc) v w hv hvw
  exact ⟨C, hC0, fun s hs a ha => hC (s, a) ⟨hs, ha⟩⟩

/-- **The Dirichlet density.**  A constant bounds the squared derivative, in a normed space, of
every map of the strip that solves the equation of some scaled structure of the path where its
points are distinct, by the area density, which is not negative. -/
theorem Stab.exists_forall_sq_norm_fderiv_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace S d → W} (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ × ℝ → SymmetricProductSpace S d) (w : ℂ) (a : ℝ),
      a ∈ Icc (0 : ℝ) 1 → w.re ∈ Icc (0 : ℝ) 1 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) u (Complex.equivRealProdCLM w) →
      (points (u (Complex.equivRealProdCLM w))).Nodup →
      planeDeriv (u ∘ Complex.equivRealProdCLM) w 1 +
        Scaling.scaleToI a (Scaling.modelMap (J w.re (u (Complex.equivRealProdCLM w))))
          (planeDeriv (u ∘ Complex.equivRealProdCLM) w Complex.I) = 0 →
      0 ≤ areaDensity g (u ∘ Complex.equivRealProdCLM) w ∧
        ‖fderiv ℝ (e ∘ u) (Complex.equivRealProdCLM w)‖ ^ 2 ≤
          C * areaDensity g (u ∘ Complex.equivRealProdCLM) w := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_sq_norm_mfderiv_le G he isCompact_univ
  obtain ⟨C₂, hC₂0, hC₂⟩ := Stab.exists_isTamedField_scaleToI G hV hdiag hg hJ
  refine ⟨2 * C₁ * C₂, by positivity, fun u w a ha hw hu hn heq => ?_⟩
  set z := Complex.equivRealProdCLM w
  have h1 : Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp
  have hI : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp
  have hsq := Scaling.scaleToI_mul_self (E := Fin d → ℂ) (t := a)
    (J := Scaling.modelMap (J w.re (u z))) (Stab.isUnit_scaling hdiag hg hJ hw ha (u z)).2
  have heqI : planeDeriv (u ∘ Complex.equivRealProdCLM) w Complex.I =
      (show Fin d → ℂ from Scaling.scaledPath (fun _ _ => a) J w.re (u z)
        (planeDeriv (u ∘ Complex.equivRealProdCLM) w 1)) := by
    exact eq_apply_of_add_apply_eq_zero _ (fun c => ContinuousLinearMap.ext_iff.1 hsq c) heq
  obtain ⟨h0, hG⟩ := (hC₂ w.re hw a ha).inner_planeDeriv_le g hn heqI
  refine ⟨h0, ?_⟩
  have hder : ∀ ζ : ℂ, ‖fderiv ℝ (e ∘ u) z (Complex.equivRealProdCLM ζ)‖ ^ 2 ≤
      C₁ * G.inner (u z) (planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ)
        (planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ) := by
    intro ζ
    refine le_of_eq_of_le ?_ (hC₁ (u z) (mem_univ _)
      (planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ))
    congr 2
    rw [← mfderiv_eq_fderiv, mfderiv_comp z ((he _).mdifferentiableAt (by simp)) hu]
    exact congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e (u z))
      (mfderiv_comp_equivRealProd_apply hu ζ).symm
  have h1' := hder 1
  have hI' := hder Complex.I
  rw [h1] at h1'
  rw [hI] at hI'
  have key : ∀ n₁ n₂ a b m : ℝ, n₁ ≤ C₁ * a → n₂ ≤ C₁ * b → a + b ≤ C₂ * m →
      2 * (n₁ + n₂) ≤ 2 * C₁ * C₂ * m := fun n₁ n₂ a b m h₁ h₂ h₃ => by
    nlinarith [mul_le_mul_of_nonneg_left h₃ hC₁0]
  exact (sq_norm_le_two_mul _).trans (key _ _ _ _ _ h1' hI' hG)

end Tamed

end FloerAnalysis

end
