/-
One constant of taming for a compact family of families of structures over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.EnergyBound
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily

/-!
# Taming of compact families of families over the triangle

On each end a family takes only the values of the path of its vertex, all of which it takes on one
compact arc.  So one compact part of the triangle shows all the values of all families of one
corner size, and a compact continuous family of families over the triangle, whatever their paths
at the vertices, tames the form of the metric with one constant.

## Main results

* `FloerAnalysis.exists_core_representative`: the compact part of the triangle.
* `FloerAnalysis.exists_taming_triangleFamily`: the constant.
-/

open Complex Metric Set Function HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {T : ℝ}

/-- The values of the families of one corner size are all taken on one compact part of the
triangle, at points that depend only on the point. -/
theorem exists_core_representative (T : ℝ) :
    ∃ n, ∀ z ∈ puncturedTriangle, ∃ z' ∈ FamilySpace.triangleCore n,
      ∀ {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
        {J : ℂ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x},
        IsTriangleFamily a b c B V g Jab Jbc Jac T J → J z' = J z := by
  set τ : ℝ := |T| + 2 with hτ
  have hτT : T < τ ∧ -τ < -T ∧ τ ≠ 0 :=
    ⟨by linarith [le_abs_self T], by linarith [le_abs_self T], by positivity⟩
  -- the three arcs
  let arc : ℂ → ℝ → ℝ → ℂ := fun r t s => discChart r ((s : ℂ) + t * I)
  have hre : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ, ((s : ℂ) + t * I).re ∈ Icc (0 : ℝ) 1 :=
    fun hs t => re_coord_mem (p := (_, t)) ⟨hs, mem_univ _⟩
  have hcont : ∀ r t, ContinuousOn (arc r t) (Icc 0 1) := fun r t s hs =>
    (continuousAt_const.mul ((StripDisc.contDiffAt_stripMap (n := 1)
      (exp_pi_I_mul_add_I_ne_zero (hre hs t).1 (hre hs t).2)).continuousAt.comp'
        (f := fun s : ℝ => (s : ℂ) + t * I) (by fun_prop))).continuousWithinAt
  have hI : ‖(-I : ℂ)‖ = 1 := by simp
  have hsub : arc 1 (-τ) '' Icc 0 1 ∪ arc (-I) (-τ) '' Icc 0 1 ∪ arc 1 τ '' Icc 0 1 ∪
      closedBall (0 : ℂ) 1 \ (incomingEnd T ∪ (I * ·) ⁻¹' incomingEnd T ∪ outgoingEnd T) ⊆
      puncturedTriangle := by
    have h1 : ∀ {t : ℝ}, t ≠ 0 → arc 1 t '' Icc 0 1 ⊆ puncturedTriangle := by
      rintro t ht _ ⟨s, hs, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (hre hs t)), ?_⟩
      simp only [arc, discChart, one_mul]
      exact stripMap_notMem_vertices (hre hs t) fun h =>
        ht (by simpa using congrArg Complex.im h)
    refine union_subset (union_subset (union_subset (h1 (neg_ne_zero.2 hτT.2.2)) ?_) (h1 hτT.2.2))
      (sdiff_ends_subset T)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨mem_closedBall_zero_iff.2 (norm_discChart_le hI (hre hs _)),
      cornerChart_notMem_vertices (p := (s, -τ)) ⟨hs, mem_univ _⟩
        (fun h => hτT.2.2 (neg_eq_zero.1 (congrArg Prod.snd h)))
        fun h => hτT.2.2 (neg_eq_zero.1 (congrArg Prod.snd h))⟩
  obtain ⟨n, hn⟩ := exists_subset_triangleCore
    ((((isCompact_Icc.image_of_continuousOn (hcont _ _)).union
      (isCompact_Icc.image_of_continuousOn (hcont _ _))).union
      (isCompact_Icc.image_of_continuousOn (hcont _ _))).union (isCompact_sdiff_ends T)) hsub
  refine ⟨n, fun z hz => ?_⟩
  have hzn := mem_closedBall_zero_iff.1 hz.1
  have hzv := hz.2
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzv
  have hrot : ∀ s t : ℝ, I * arc (-I) t s = stripMap ((s : ℂ) + t * I) := fun s t => by
    simp only [arc, discChart]
    linear_combination -stripMap ((s : ℂ) + t * I) * I_mul_I
  have hsc : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ, stripCoordinate (arc 1 t s) = s :=
    fun hs t => by simpa using stripCoordinate_inv_mul_discChart (r := 1) norm_one (hre hs t)
  by_cases e1 : z ∈ incomingEnd T
  · have hs := stripCoordinate_mem_Icc_of_norm_le hzn hzv.1 hzv.2.2
    have hmem := hn (Or.inl (Or.inl (Or.inl ⟨_, hs, rfl⟩)))
    refine ⟨_, hmem, fun hJ => ?_⟩
    rw [hJ.2.2.1 z hz e1, hJ.2.2.1 _ (FamilySpace.triangleCore_subset n hmem) ?_, hsc hs]
    rw [show arc 1 (-τ) (stripCoordinate z) =
      stripMap ((stripCoordinate z : ℂ) + ((-τ : ℝ) : ℂ) * I) from one_mul _]
    exact stripMap_mem_incomingEnd (hre hs _) (by simp; linarith)
  by_cases e2 : I * z ∈ incomingEnd T
  · have hs : stripCoordinate (I * z) ∈ Icc (0 : ℝ) 1 := by
      refine stripCoordinate_mem_Icc_of_norm_le (by simpa using hzn)
        (fun e => hzv.2.1 (mul_left_cancel₀ I_ne_zero (by simpa using e))) fun e => ?_
      rw [e] at e2
      simp [incomingEnd] at e2
      exact absurd e2 (not_lt.2 (by positivity))
    have hmem := hn (Or.inl (Or.inl (Or.inr ⟨_, hs, rfl⟩)))
    refine ⟨_, hmem, fun hJ => ?_⟩
    rw [hJ.2.2.2.1 z hz e2, hJ.2.2.2.1 _ (FamilySpace.triangleCore_subset n hmem) ?_]
    · congr 1
      rw [hrot]
      simpa [discChart] using stripCoordinate_inv_mul_discChart (r := 1) norm_one (hre hs (-τ))
    · rw [hrot]
      exact stripMap_mem_incomingEnd (hre hs _) (by simp; linarith)
  by_cases e3 : z ∈ outgoingEnd T
  · have hs := stripCoordinate_mem_Icc_of_norm_le hzn hzv.1 hzv.2.2
    have hmem := hn (Or.inl (Or.inr ⟨_, hs, rfl⟩))
    refine ⟨_, hmem, fun hJ => ?_⟩
    rw [hJ.2.2.2.2 z hz e3, hJ.2.2.2.2 _ (FamilySpace.triangleCore_subset n hmem) ?_, hsc hs]
    rw [show arc 1 τ (stripCoordinate z) =
      stripMap ((stripCoordinate z : ℂ) + (τ : ℂ) * I) from one_mul _]
    exact stripMap_mem_outgoingEnd (hre hs _) (by simp; linarith)
  exact ⟨z, hn (Or.inr ⟨hz.1, by rintro ((h | h) | h) <;> [exact e1 h; exact e2 h; exact e3 h]⟩),
    fun _ => rfl⟩

/-- **A compact family of families over the triangle is tamed with one constant**, whatever
their paths at the vertices. -/
theorem exists_taming_triangleFamily [CompactSpace S] (hg : IsInvariantI g) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {Jab Jbc Jac : ι → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {K : ι → FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)} (hK : Continuous K)
    (hfam : ∀ o, IsTriangleFamily a b c B V g (Jab o) (Jbc o) (Jac o) T (K o)) :
    ∃ C : ℝ, 0 < C ∧ ∀ o, ∀ z ∈ puncturedTriangle, ∀ p : Fin d → S, Injective p →
      ∀ v w : Fin d → ℂ,
        mkDeriv p w = K o z (SymmetricProductSpace.mk p) (mkDeriv p v) →
          0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
          ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
            C * ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  set Q : Set (FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)) := range K
  have hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (FamilySpace.familyCoefficients J x)
      (FamilySpace.familyDomain (Fin d → ℂ) x) := by
    rintro _ ⟨o, rfl⟩ x
    exact contDiffOn_coefficients_family (hfam o).1 x
  obtain ⟨n, hn⟩ := exists_core_representative (S := S) (d := d) (a := a) (b := b) (c := c)
    (B := B) (V := V) (g := g) T
  set L : Set (Q × puncturedTriangle) := univ ×ˢ (Subtype.val ⁻¹' FamilySpace.triangleCore n)
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_range hK)
  have hL : IsCompact L := isCompact_univ.prod
    (Topology.IsEmbedding.subtypeVal.isCompact_preimage' (FamilySpace.isCompact_triangleCore n)
      (by rw [Subtype.range_coe]; exact FamilySpace.triangleCore_subset n))
  have hpath : ∀ l : Q × puncturedTriangle,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => l.1.1 l.2 := by
    rintro ⟨⟨_, o, rfl⟩, z⟩
    exact ((hfam o).2.1 z z.2).1.2
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_forall_sum_sq_le_taming_of_isCompact g hV hdiag hg hL
    (J := fun l : Q × puncturedTriangle => l.1.1 l.2)
    (FamilySpace.continuous_action hQ).continuousOn
    (fun l _ => (hpath l).2.1 0 (left_mem_Icc.2 zero_le_one))
    fun l _ => (hpath l).2.2 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨C₀, hC₀, fun o z hz p hp v w hvw => ?_⟩
  obtain ⟨z', hz', hval⟩ := hn z hz
  rw [← hval (hfam o)] at hvw
  exact hC₀b (⟨K o, o, rfl⟩, ⟨z', FamilySpace.triangleCore_subset n hz'⟩) ⟨mem_univ _, hz'⟩
    p hp v w hvw

end FloerAnalysis
