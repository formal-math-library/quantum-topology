/-
The relation between the boundary tori of a link with a peripheral system.
-/
import Canon.Bridge.Proofs.Knot.TubeTransition
import Canon.Knot.MilnorMu
import Canon.Lemmas.FundamentalGroup.CentralExtensionTori
import Canon.Lemmas.GroupTheory.MilnorCongruence.CyclicSymmetry
import Canon.Lemmas.Knot.MilnorLinkGroup
import Canon.Lemmas.Knot.PositiveTubeIsotopic
import Canon.Lemmas.SingularHomology.TorusRelation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The tori of a link bound

The boundary tori of the tubes of a peripheral system sum to zero in the second homology of the
complement of the link. After a rotation the point at infinity of the stereographic chart is off
the link; in the chart the tubes have local degree one, and the large spheres die in the
complement. So in central extensions the commutators of the meridians and longitudes multiply to
`1`.

## Main results

* `Knot.sum_map_linkTorus_eq_zero`: the tori bound.
* `Knot.IsPeripheralSystem.hasTorusRelation`: the relation.
-/

open CategoryTheory AlgebraicTopology Metric Set Topology Filter
open scoped unitInterval commutatorElement

noncomputable section

namespace Knot

variable {m : ℕ}

/-- The tori of positive tubes bound when the pole of the stereographic chart is off the link. -/
theorem sum_map_linkTorus_eq_zero_of_northPole
    {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {ν : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : ∀ i, IsPositiveTube (range (L i)) (ν i))
    (hd : ∀ i j, j ≠ i → Disjoint (range (ν i)) (range (L j)))
    (hN : Canon.SphereThree.northPole ∉ ⋃ i, range (L i))
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))) :
    ∑ i, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom ((hν i).isTube.linkTorus (hd i)))).hom e = 0 := by
  let C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⋃ i, range (L i)
  have hK : ∀ i, IsCompact (range (L i)) := fun i => by
    rw [← (hν i).isTube.2.1]
    exact ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact
      (s := {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0})).image (hν i).isTube.1.continuous
  have hsubC : ∀ i, range (ν i) ∩ C ⊆ range (L i) := by
    rintro i y ⟨hy, hy'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd hj (Set.disjoint_left.1 (hd i j hji) hy)
  choose f hf hfν hfo using fun i => (hν i).exists_openTube
  have hcore : ∀ i, (fun z => f i (z, 0)) '' univ = range (L i) := fun i => by
    rw [← (hν i).isTube.2.1]
    ext y
    constructor
    · rintro ⟨z, -, rfl⟩
      refine ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, ?_⟩
      simp only
      rw [(hfν i z 0).2, smul_zero]
      exact (Canon.solidTorusExtend_apply (ν i) (z, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      refine ⟨z, trivial, ?_⟩
      have : w = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hw
      subst this
      simp only
      rw [(hfν i z 0).2, smul_zero]
      exact Canon.solidTorusExtend_apply (ν i) (z, ⟨0, mem_closedBall_self zero_le_one⟩)
  -- disjoint neighbourhoods away from the pole
  have hdisj : Pairwise (Function.onFun Disjoint fun i => range (L i)) := fun i j hij => by
    refine (hd i j hij.symm).mono_left ?_
    show range (L i) ⊆ range (ν i)
    rw [← (hν i).isTube.2.1]
    exact image_subset_range _ _
  obtain ⟨O, hO, hLO, hdO⟩ := exists_pairwise_disjoint_open_nhds (fun i => (hK i).isClosed)
    (fun _ => range_nonempty _) hdisj
  have hsmall : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ z w, ‖w‖ < δ →
      f i (z, w) ∈ O i ∧ f i (z, w) ≠ Canon.SphereThree.northPole := by
    intro i
    let U := (f i) ⁻¹' (O i ∩ {Canon.SphereThree.northPole}ᶜ)
    have hUo : IsOpen U := ((hO i).inter isOpen_compl_singleton).preimage (hf i).continuous
    have hU : (univ : Set Circle) ×ˢ ({0} : Set ℂ) ⊆ U := by
      rintro ⟨z, w⟩ ⟨-, rfl⟩
      have hz : f i (z, 0) ∈ range (L i) := hcore i ▸ ⟨z, trivial, rfl⟩
      exact ⟨hLO i hz, fun h => hN (mem_iUnion.2 ⟨i, (mem_singleton_iff.1 h) ▸ hz⟩)⟩
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
      hUo hU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    exact ⟨δ, hδ, fun z w hw => huv ⟨hu (mem_univ z), hball (mem_ball_zero_iff.2 hw)⟩⟩
  choose δ hδ hfδ using hsmall
  -- the tubes in the chart
  let sq : ℝ → ℂ → ℝ := fun d w => d / √(1 + ‖w‖ ^ 2)
  have hsqueeze : ∀ d : ℝ, 0 < d → ∀ p : Circle × ℂ,
      Canon.squeezeTube d p = (p.1, sq d p.2 • p.2) := fun d hd p => by
    refine Prod.ext rfl ?_
    simp [Canon.squeezeTube, OpenPartialHomeomorph.univBall, hd,
      OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply, sq,
      div_eq_mul_inv, mul_assoc]
  have hsq0 : ∀ d : ℝ, 0 < d → ∀ w, 0 < sq d w ∧ sq d w ≤ d := fun d hd w => by
    refine ⟨div_pos hd (Real.sqrt_pos.2 (by positivity)), div_le_self hd.le ?_⟩
    exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w‖])
  have hlt : ∀ i p, f i (Canon.squeezeTube (δ i) p) ∈ O i ∧
      f i (Canon.squeezeTube (δ i) p) ≠ Canon.SphereThree.northPole := fun i p =>
    hfδ i _ _ (Canon.norm_squeezeTube_lt (hδ i) p)
  let g : Fin m → C(Circle × ℂ, EuclideanSpace ℝ (Fin 3)) := fun i =>
    ⟨fun p => Canon.ofSphereThree (f i (Canon.squeezeTube (δ i) p)),
      Canon.continuousOn_ofSphereThree.comp_continuous
        ((hf i).continuous.comp (Canon.isOpenEmbedding_squeezeTube _).continuous)
        fun p => (hlt i p).2⟩
  have hgf : ∀ i p, Canon.toSphereThree (g i p) = f i (Canon.squeezeTube (δ i) p) :=
    fun i p => Canon.toSphereThree_ofSphereThree (hlt i p).2
  have hg : ∀ i, IsOpenEmbedding (g i) := fun i => by
    have hcomp : IsOpenEmbedding (Canon.toSphereThree ∘ g i) := by
      rw [show Canon.toSphereThree ∘ g i = f i ∘ Canon.squeezeTube (δ i) from funext (hgf i)]
      exact (hf i).comp (Canon.isOpenEmbedding_squeezeTube _)
    exact IsOpenEmbedding.of_comp _ Canon.isOpenEmbedding_toSphereThree hcomp
  have hgd : Pairwise (Function.onFun Disjoint fun i => range (g i)) := fun i j hij => by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨p, rfl⟩ ⟨q, hq⟩
    have h := congrArg Canon.toSphereThree hq
    rw [hgf, hgf] at h
    exact Set.disjoint_left.1 (hdO hij) (hlt i p).1 (h ▸ (hlt j q).1)
  let C' : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, g i '' {p | p.2 = 0}
  have hC' : ∀ y, Canon.toSphereThree y ∈ C ↔ y ∈ C' := by
    intro y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      rw [← hcore i] at hi
      obtain ⟨z, -, hz⟩ := hi
      refine mem_iUnion.2 ⟨i, (z, 0), rfl, Canon.toSphereThree_injective ?_⟩
      rw [hgf, Canon.squeezeTube_zero]
      exact hz
    · intro hy
      obtain ⟨i, ⟨z, w⟩, hw, rfl⟩ := mem_iUnion.1 hy
      have : w = 0 := hw
      subst this
      rw [hgf, Canon.squeezeTube_zero]
      exact mem_iUnion.2 ⟨i, hcore i ▸ ⟨z, trivial, rfl⟩⟩
  let j : C(↥C'ᶜ, ↥Cᶜ) := ⟨fun y => ⟨Canon.toSphereThree y.1, fun h => y.2 ((hC' _).1 h)⟩,
    (Canon.continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _⟩
  let T : Fin m → C(Circle × Circle, ↥C'ᶜ) := fun i =>
    ⟨fun p => ⟨g i (p.1, (p.2 : ℂ)), fun h => by
      obtain ⟨k, q, hq, hqp⟩ := mem_iUnion.1 h
      by_cases hki : k = i
      · subst hki
        rw [(hg k).injective hqp] at hq
        exact Circle.coe_ne_zero p.2 hq
      · exact Set.disjoint_left.1 (hgd hki) ⟨q, rfl⟩ (hqp ▸ mem_range_self _)⟩,
      ((g i).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hT : ∀ i, ((hν i).isTube.linkTorus (hd i)).Homotopic (j.comp (T i)) := by
    intro i
    obtain ⟨R, hR, hTR⟩ := (hν i).homotopic_torus_openTube (hsubC i)
      (T := (hν i).isTube.linkTorus (hd i)) (fun _ => rfl) (hfν i)
      (hsq0 (δ i) (hδ i) 1).1
    have e : R = j.comp (T i) := ContinuousMap.ext fun p => Subtype.ext (by
      change (R p).1 = Canon.toSphereThree (g i (p.1, (p.2 : ℂ)))
      rw [hR, hgf, hsqueeze _ (hδ i)]
      simp [sq, Circle.norm_coe])
    exact e ▸ hTR
  -- degree one
  have hdeg : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}),
        (∀ u, (F u : EuclideanSpace ℝ (Fin 3)) =
          g i (Circle.exp (r * u.1 0), r • Complex.equivRealProdCLM.symm (u.1 1, u.1 2)) -
            g i (1, 0)) ∧
        F.Homotopic ⟨fun u => ⟨u.1, ne_zero_of_mem_unit_sphere u⟩,
          continuous_subtype_val.subtype_mk _⟩ := by
    intro i
    have hne : f i (Circle.exp ((0 : EuclideanSpace ℝ (Fin 3)) 0),
        ⟨(0 : EuclideanSpace ℝ (Fin 3)) 1, (0 : EuclideanSpace ℝ (Fin 3)) 2⟩) ≠
          Canon.SphereThree.northPole :=
      (hfδ i _ _ (by simpa [show (⟨0, 0⟩ : ℂ) = 0 from rfl] using hδ i)).2
    have h1 := hfo i 0 hne
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ i ∧ r < 1 ∧ r < Real.pi :=
      nhdsWithin_le_nhds (Filter.Eventually.and
        (show ∀ᶠ r in 𝓝 (0 : ℝ), r < δ i from Iio_mem_nhds (hδ i))
        (Filter.Eventually.and (show ∀ᶠ r in 𝓝 (0 : ℝ), r < 1 from Iio_mem_nhds one_pos)
          (Iio_mem_nhds Real.pi_pos)))
    filter_upwards [h1, h2, eventually_mem_nhdsWithin] with r ⟨F, hF, hFh⟩ ⟨hrδ, hr1, hrπ⟩ hr
    have hr0 : (0 : ℝ) < r := hr
    let W : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := fun u =>
      r • Complex.equivRealProdCLM.symm (u.1 1, u.1 2)
    have hW : Continuous W := by fun_prop
    have hWr : ∀ u, ‖W u‖ ≤ r := fun u => by
      have hu := EuclideanSpace.norm_sq_eq u.1
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at hu
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at hu
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      refine mul_le_of_le_one_right hr0.le ?_
      rw [show Complex.equivRealProdCLM.symm (u.1 1, u.1 2) = (⟨u.1 1, u.1 2⟩ : ℂ) from
        Complex.ext (by simp) (by simp), Complex.norm_def, Real.sqrt_le_one, Complex.normSq_mk]
      nlinarith [sq_nonneg (u.1 0)]
    let s : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun q =>
      (1 - (q.1 : ℝ)) * sq (δ i) (W q.2) + q.1
    have hsc : Continuous s := by
      refine ((continuous_const.sub (by fun_prop)).mul (Continuous.div continuous_const
        (by fun_prop) fun q => (Real.sqrt_pos.2 (by positivity)).ne')).add (by fun_prop)
    have hs : ∀ q, 0 < s q ∧ s q * ‖W q.2‖ < δ i := fun q => by
      obtain ⟨hp, hle⟩ := hsq0 (δ i) (hδ i) (W q.2)
      constructor
      · rcases q.1.2.2.lt_or_eq with ht | ht
        · nlinarith [q.1.2.1]
        · simp [s, ht]
      · rcases le_total (δ i) 1 with h | h
        · have : s q ≤ 1 := by
            simp only [s]
            nlinarith [q.1.2.1, q.1.2.2]
          nlinarith [hWr q.2, norm_nonneg (W q.2)]
        · have : s q ≤ δ i := by
            simp only [s]
            nlinarith [q.1.2.1, q.1.2.2]
          nlinarith [hWr q.2, norm_nonneg (W q.2), hδ i]
    let P : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Circle × ℂ := fun q =>
      (Circle.exp (r * q.2.1 0), s q • W q.2)
    have hPc : Continuous P := by fun_prop
    have hPδ : ∀ q, ‖(P q).2‖ < δ i := fun q => by
      rw [norm_smul, Real.norm_of_nonneg (hs q).1.le]
      exact (hs q).2
    have hP0 : ∀ q, P q ≠ (1, 0) := fun q h => by
      obtain ⟨h0, h12⟩ := Prod.mk.inj h
      rw [smul_eq_zero, or_iff_right (hs q).1.ne'] at h12
      exact (SingularHomology.smallSphere hr0 hrπ q.2).2 (Prod.ext h0 h12)
    let D : Set (Circle × ℂ) := {p | ‖p.2‖ < δ i}
    let c₀ : EuclideanSpace ℝ (Fin 3) := Canon.ofSphereThree (f i (1, 0))
    have hHc : Continuous fun q => Canon.ofSphereThree (f i (P q)) - c₀ :=
      (Canon.continuousOn_ofSphereThree.comp_continuous ((hf i).continuous.comp hPc)
        fun q => (hfδ i _ _ (hPδ q)).2).sub continuous_const
    have hH0 : ∀ q, Canon.ofSphereThree (f i (P q)) - c₀ ≠ 0 := fun q h => by
      have h' := congrArg Canon.toSphereThree (sub_eq_zero.1 h)
      rw [Canon.toSphereThree_ofSphereThree (hfδ i _ _ (hPδ q)).2,
        Canon.toSphereThree_ofSphereThree (hfδ i 1 0 (by simpa using hδ i)).2] at h'
      exact hP0 q ((hf i).injective h')
    let H : C(I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) :=
      ⟨fun q => ⟨_, hH0 q⟩, hHc.subtype_mk _⟩
    have hg0 : g i (1, 0) = c₀ := by
      change Canon.ofSphereThree (f i (Canon.squeezeTube (δ i) (1, 0))) = _
      rw [Canon.squeezeTube_zero]
    refine ⟨H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)), fun u => ?_,
      ContinuousMap.Homotopic.trans (g := F) ⟨⟨H, fun u => rfl, fun u => Subtype.ext ?_⟩⟩ hFh⟩
    · rw [hg0]
      change Canon.ofSphereThree (f i (P (0, u))) - c₀ =
        Canon.ofSphereThree (f i (Canon.squeezeTube (δ i) _)) - c₀
      rw [hsqueeze _ (hδ i)]
      simp [P, s, W]
    · rw [hF]
      change Canon.ofSphereThree (f i (P (1, u))) - c₀ = _
      simp only [P, s, W, c₀, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_smul,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      congr 5 <;> first | exact Complex.ext (by simp) (by simp) | simp
  -- large spheres die
  have hout : ∀ᶠ R : ℝ in atTop, ∀ F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ↥C'ᶜ),
      (∀ u, (F u).1 = R • u.1) → (j.comp F).Nullhomotopic := by
    have hcpt : IsCompact C' := isCompact_iUnion fun i => by
      rw [show g i '' {p | p.2 = 0} = range fun z : Circle => g i (z, 0) from Set.ext fun y =>
        ⟨fun ⟨p, hp, hy⟩ => ⟨p.1,
          (congrArg (g i) (show (p.1, (0 : ℂ)) = p from Prod.ext rfl (Eq.symm hp))).trans hy⟩,
          fun ⟨z, hy⟩ => ⟨(z, 0), rfl, hy⟩⟩]
      exact isCompact_range ((g i).continuous.comp (by fun_prop))
    obtain ⟨B, hB⟩ := hcpt.isBounded.subset_closedBall 0
    filter_upwards [eventually_gt_atTop B, eventually_gt_atTop 0] with R hRB hR0 F hF
    -- the point `u / s`, continued to the pole at `s = 0`
    have hunit : ∀ (s : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (2 * s * u.1 0 / (1 + s ^ 2)) ^ 2 + (2 * s * u.1 1 / (1 + s ^ 2)) ^ 2 +
          (2 * s * u.1 2 / (1 + s ^ 2)) ^ 2 + ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 = 1 := by
      intro s u
      have hu := EuclideanSpace.norm_sq_eq u.1
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at hu
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at hu
      have : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
      field_simp
      linear_combination -(4 * s ^ 2) * hu
    let pt : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun s u =>
      Canon.SphereThree.mk' !₂[2 * s * u.1 0 / (1 + s ^ 2), 2 * s * u.1 1 / (1 + s ^ 2),
        2 * s * u.1 2 / (1 + s ^ 2), (1 - s ^ 2) / (1 + s ^ 2)] (by simpa using hunit s u)
    have hptc : Continuous fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => pt q.1 q.2 := by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
      fin_cases k <;> simp <;>
        exact Continuous.div (by fun_prop) (by fun_prop) fun q => by positivity
    have hpt : ∀ s u, 0 < s → pt s u = Canon.toSphereThree (s⁻¹ • u.1) := fun s u hs => by
      have hu := EuclideanSpace.norm_sq_eq u.1
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at hu
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at hu
      have hlen : Canon.sqLength (s⁻¹ • u.1) = (s ^ 2)⁻¹ := by
        simp only [Canon.sqLength, PiLp.smul_apply, smul_eq_mul]
        field_simp
        linarith
      refine Subtype.ext (PiLp.ext fun k => ?_)
      fin_cases k <;>
        simp [pt, Canon.toSphereThree, Canon.SphereThree.mk', hlen] <;> field_simp
    have hpt0 : ∀ u, pt 0 u = Canon.SphereThree.northPole := fun u =>
      (Canon.SphereThree.eq_northPole_iff _).2 (by simp [pt, Canon.SphereThree.mk'])
    have hnotin : ∀ (t : I) u, pt ((1 - (t : ℝ)) / R) u ∈ Cᶜ := fun t u h => by
      rcases t.2.2.lt_or_eq with ht | ht
      · have hs : 0 < (1 - (t : ℝ)) / R := div_pos (by linarith) hR0
        rw [hpt _ u hs, hC'] at h
        have h' := mem_closedBall_zero_iff.1 (hB h)
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
          inv_div] at h'
        have : R ≤ R / (1 - (t : ℝ)) := le_div_self hR0.le (by linarith) (by linarith [t.2.1])
        linarith
      · rw [ht, sub_self, zero_div, hpt0] at h
        exact hN h
    refine ⟨⟨Canon.SphereThree.northPole, hN⟩,
      ⟨⟨⟨fun q => ⟨_, hnotin q.1 q.2⟩, ((hptc.comp (((continuous_const.sub (by fun_prop :
          Continuous fun q : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (q.1 : ℝ))).div_const
            R).prodMk continuous_snd))).subtype_mk _⟩, fun u => Subtype.ext ?_,
        fun u => Subtype.ext ?_⟩⟩⟩
    · change pt ((1 - ((0 : I) : ℝ)) / R) u = Canon.toSphereThree (F u).1
      rw [hpt _ u (by simp [hR0]), hF]
      simp
    · change pt ((1 - ((1 : I) : ℝ)) / R) u = _
      rw [show (1 - ((1 : I) : ℝ)) / R = 0 by simp, hpt0]
      rfl
  have key := SingularHomology.sum_map_torus_eq_zero g hg hgd hdeg j T (fun i p => rfl) hout e
  rw [← key]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun k => k.hom e)
    (singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (f := TopCat.ofHom ((hν i).isTube.linkTorus (hd i))) (g := TopCat.ofHom (j.comp (T i)))
      (hT i))

/-- A point of the 3-sphere is carried to the pole by a homeomorphism isotopic to the identity. -/
theorem exists_isotopicB_apply_eq_northPole (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Homeomorph.refl _).IsotopicB g ∧ g p = Canon.SphereThree.northPole := by
  by_cases hp : p = Canon.SphereThree.northPole
  · exact ⟨Homeomorph.refl _, ⟨ContinuousMap.HomotopicWith.refl _
      (Homeomorph.refl _).isHomeomorph |>.some⟩, hp⟩
  let u : EuclideanSpace ℝ (Fin 4) := p.1 - Canon.SphereThree.northPole.1
  have hu : u ≠ 0 := sub_ne_zero.2 fun h => hp (Subtype.ext h)
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ (ℝ ∙ p.1)ᗮ, v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p.1)
    rw [h, finrank_bot, finrank_span_singleton (ne_zero_of_mem_unit_sphere p),
      finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨Γ, hΓ, hΓ0, hΓ1⟩ := LinearIsometryEquiv.joinedToOne_reflection_mul_reflection hu hv0
  let G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun t => (Γ t).toHomeomorph.subtype fun x => by simp
  refine ⟨G 0, ⟨⟨⟨⟨fun q => G (1 - (q.1 : ℝ)) q.2, ?_⟩, fun x => ?_, fun x => ?_⟩,
    fun t => (G (1 - (t : ℝ))).isHomeomorph⟩⟩, ?_⟩
  · exact (hΓ.comp ((continuous_const.sub (by fun_prop : Continuous fun q :
      I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1 : ℝ))).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · refine Subtype.ext ?_
    change Γ (1 - ((0 : I) : ℝ)) x.1 = x.1
    rw [Set.Icc.coe_zero, sub_zero, hΓ1]
    rfl
  · refine Subtype.ext ?_
    change Γ (1 - ((1 : I) : ℝ)) x.1 = Γ 0 x.1
    rw [Set.Icc.coe_one, sub_self]
  · refine Subtype.ext ?_
    change Γ 0 p.1 = _
    rw [hΓ0]
    change (ℝ ∙ u)ᗮ.reflection ((ℝ ∙ v)ᗮ.reflection p.1) = _
    have hfix : (ℝ ∙ v)ᗮ.reflection p.1 = p.1 :=
      Submodule.reflection_eq_self_iff _ |>.2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (by rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv))
    rw [hfix]
    exact Submodule.reflection_sub (by simp [norm_eq_of_mem_sphere])

/-- **The tori bound.** The boundary tori of positive tubes of the components of a link sum to
zero in the second homology of the complement. -/
theorem sum_map_linkTorus_eq_zero {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {ν : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : ∀ i, IsPositiveTube (range (L i)) (ν i))
    (hd : ∀ i j, j ≠ i → Disjoint (range (ν i)) (range (L j)))
    (x : ↥(⋃ i, range (L i))ᶜ)
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))) :
    ∑ i, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom ((hν i).isTube.linkTorus (hd i)))).hom e = 0 := by
  obtain ⟨g, hg, hgx⟩ := exists_isotopicB_apply_eq_northPole x.1
  let L' : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun i t => g (L i t)
  have hr : ∀ i, range (L' i) = g '' range (L i) := fun i => range_comp g (L i)
  have hν' : ∀ i, IsPositiveTube (range (L' i)) (g ∘ ν i) := fun i =>
    hr i ▸ (hν i).comp_isotopic hg
  have hd' : ∀ i j, j ≠ i → Disjoint (range (g ∘ ν i)) (range (L' j)) := fun i j hij => by
    rw [range_comp, hr j]
    exact (disjoint_image_iff g.injective).2 (hd i j hij)
  have hU : ⋃ i, range (L' i) = g '' ⋃ i, range (L i) := by
    rw [image_iUnion]
    exact iUnion_congr hr
  have hN : Canon.SphereThree.northPole ∉ ⋃ i, range (L' i) := by
    rw [hU, ← hgx, g.injective.mem_set_image]
    exact x.2
  let Φ : C(↥(⋃ i, range (L' i))ᶜ, ↥(⋃ i, range (L i))ᶜ) :=
    ⟨fun y => ⟨g.symm y.1, fun hy => y.2 ((Set.ext_iff.1 hU _).2
      ⟨_, hy, g.apply_symm_apply _⟩)⟩,
      (g.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h := congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom Φ)).hom
    (sum_map_linkTorus_eq_zero_of_northPole hν' hd' hN e)
  rw [map_sum, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]
  congr 3
  congr 1
  exact ContinuousMap.ext fun p => Subtype.ext (g.symm_apply_apply _).symm

/-- In central extensions the commutators of the meridians and longitudes multiply to `1`. -/
theorem IsPeripheralSystem.hasTorusRelation
    {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {x : ↥(⋃ j, range (L j))ᶜ}
    {mer lon : Fin m → FundamentalGroup ↥(⋃ j, range (L j))ᶜ x}
    (h : IsPeripheralSystem L mer lon) :
    FreeGroup.HasTorusRelation (FreeGroup.lift fun i => (mer i)⁻¹) fun i => (lon i)⁻¹ := by
  intro E Q _ _ p hp hc ψ u v hu hv A _ χ hmem
  have := isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_compl
  choose ν hν hd θ γ hθ hcore hpar hmer hlon using h
  have hswap : ∀ i, ⁅(v i)⁻¹, (u i)⁻¹⁆ = (⁅u i, v i⁆)⁻¹ := by
    intro i
    rw [show ⁅(v i)⁻¹, (u i)⁻¹⁆ = (u i * v i)⁻¹ * (⁅u i, v i⁆)⁻¹ * (u i * v i) by
      simp only [commutatorElement_def]; group,
      mul_assoc, ← Subgroup.mem_center_iff.1 (inv_mem (hc (hmem i))) (u i * v i),
      inv_mul_cancel_left]
  have hmem' : ∀ i, ⁅(v i)⁻¹, (u i)⁻¹⁆ ∈ p.ker := fun i => by
    rw [hswap]
    exact inv_mem (hmem i)
  have key := FundamentalGroup.prod_commutator_eq_one_of_sum_map_torus_eq_zero x p hp hc
    (fun i => (hν i).isTube.linkTorus (hd i)) γ (fun e => sum_map_linkTorus_eq_zero hν hd x e) ψ
    (fun i => (v i)⁻¹) (fun i => (u i)⁻¹) (fun i => ?_) (fun i => ?_) χ hmem'
  · rw [← inv_inv (∏ i, χ _), inv_eq_one, ← Finset.prod_inv_distrib, ← key]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_inv]
    exact congrArg χ (Subtype.ext (hswap i).symm)
  · rw [torusEquiv_symm_eq_loops.1, hlon, map_inv, hv, map_inv, inv_inv]
  · rw [torusEquiv_symm_eq_loops.2, hmer, map_inv, hu, FreeGroup.lift_apply_of, map_inv, inv_inv]

end Knot
