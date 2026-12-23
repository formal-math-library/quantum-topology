import Canon.Bridge.Proofs.Waldhausen.Sweep.Chart
import Canon.Bridge.Proofs.Waldhausen.Sweep.Isolated
import Canon.Bridge.Proofs.Waldhausen.Sweep.Polynomials
import Canon.Other.Proofs.Lemmas.Analysis.CoincidentJets

/-!
# Heights of a moving family that are generic on a surface

After a small polynomial change of a family of functions of space, moving linearly in time, the
restrictions to a bounded regular zero set have at every time finitely many critical points, each
isolated with second derivative not zero, and no three with one value.

## Main results

* `WaldhausenSphere.Sweep.dense_setOf_generic`
-/

open Set Filter Topology Function Module Canon Canon.BirthJet Manifold3.Sweep
open scoped ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

/-- The critical points of a function on a zero set are finite, each with two pieces above, and no
three of them have one value. -/
structure IsGenericOn (G : RegularFunction) (g : (EuclideanSpace ℝ (Fin 3)) → ℝ) : Prop where
  finite : {x : G.ZeroSet | ¬Surjective ((fderiv ℝ G.toFun x.1).prod (fderiv ℝ g x.1))}.Finite
  hasTwoPieces : ∀ x : G.ZeroSet, ¬Surjective ((fderiv ℝ G.toFun x.1).prod (fderiv ℝ g x.1)) →
    HasTwoPieces (g ∘ RegularFunction.incl) x
  no_triple : ∀ x y z : G.ZeroSet, x ≠ y → x ≠ z → y ≠ z →
    ¬Surjective ((fderiv ℝ G.toFun x.1).prod (fderiv ℝ g x.1)) →
    ¬Surjective ((fderiv ℝ G.toFun y.1).prod (fderiv ℝ g y.1)) →
    ¬Surjective ((fderiv ℝ G.toFun z.1).prod (fderiv ℝ g z.1)) → g x.1 = g y.1 → g y.1 ≠ g z.1

/-- The change of the family with given coefficients, cut off. -/
def perturb (χ : (EuclideanSpace ℝ (Fin 3)) → ℝ) (p : Coeff × Coeff) (z : ℝ ×
    (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  χ z.2 * (polyMap p.1 z.2 + z.1 * polyMap p.2 z.2)

/-- The change is smooth in the coefficients and the point. -/
theorem contDiff_perturb {χ : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ fun q : (Coeff × Coeff) × (ℝ × (EuclideanSpace ℝ (Fin 3))) => perturb χ q.1
      q.2 := by
  refine (hχ.comp (contDiff_snd.comp contDiff_snd)).mul (ContDiff.add ?_
    ((contDiff_fst.comp contDiff_snd).mul ?_))
  · exact contDiff_polyMap.comp
      ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))
  · exact contDiff_polyMap.comp
      ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))

variable {G : RegularFunction}

/-- The change read in a chart, linear in the coefficients. -/
def chartPerturb (x : G.ZeroSet) : Coeff × Coeff →ₗ[ℝ] ℝ × (ℝ × ℝ) → ℝ where
  toFun p z := polyMap p.1 (surf x z.2) + z.1 * polyMap p.2 (surf x z.2)
  map_add' p q := funext fun z => by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]; ring
  map_smul' a p := funext fun z => by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- The change read in a chart is smooth. -/
theorem contDiffOn_chartPerturb (x : G.ZeroSet) (p : Coeff × Coeff) :
    ContDiffOn ℝ ∞ (chartPerturb x p) (univ ×ˢ (planeCoord x).target) := by
  have h : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => surf x z.2) (univ ×ˢ (planeCoord x).target) :=
    (contDiffOn_surf x).comp contDiffOn_snd fun z hz => hz.2
  exact (contDiff_polyMap.comp_contDiffOn (contDiffOn_const.prodMk h)).add
    (contDiffOn_fst.mul (contDiff_polyMap.comp_contDiffOn (contDiffOn_const.prodMk h)))

/-- Cubic polynomials moving linearly in time occur among the changes. -/
theorem exists_chartPerturb_eq (x : G.ZeroSet) {z : ℝ × (ℝ × ℝ)}
    (hz : z ∈ (univ : Set ℝ) ×ˢ (planeCoord x).target) (q q' : Cubic (ℝ × ℝ)) :
    ∃ p, chartPerturb x p =ᶠ[𝓝 z] fun y => (1 : ℝ) * (q.eval y.2 + y.1 * q'.eval y.2) := by
  obtain ⟨p, hp⟩ := exists_polyMap_eq_cubic (planeProj x) q
  obtain ⟨p', hp'⟩ := exists_polyMap_eq_cubic (planeProj x) q'
  refine ⟨(p, p'), eventually_of_mem ((isOpen_univ.prod (planeCoord x).open_target).mem_nhds hz)
    fun y hy => ?_⟩
  show polyMap p (surf x y.2) + y.1 * polyMap p' (surf x y.2) = _
  simp only [hp, hp', planeProj_surf x hy.2, one_mul]

/-- At three distinct points of the surface the changes have all one-jets in the charts. -/
theorem exists_chartPerturb_jets (x : Fin 3 → G.ZeroSet) (t : ℝ) {w : Fin 3 → ℝ × ℝ}
    (hw : ∀ i, w i ∈ (planeCoord (x i)).target) (hne : Injective fun i => surf (x i) (w i))
    (k : Fin 3 → ℝ) (ξ : Fin 3 → ℝ × ℝ →L[ℝ] ℝ) :
    ∃ p, ∀ i, chartPerturb (x i) p (t, w i) = k i ∧
      spaceD (chartPerturb (x i) p) (t, w i) = ξ i := by
  obtain ⟨p, hp⟩ := exists_polyMap_jets hne k fun i => (ξ i).comp (planeProj (x i))
  refine ⟨(p, 0), fun i => ⟨by simp [chartPerturb, (hp i).1], ?_⟩⟩
  rw [spaceD_eq_fderiv_slice (differentiableAt_of_mem (isOpen_univ.prod
    (planeCoord (x i)).open_target) (contDiffOn_chartPerturb (x i) (p, 0))
    ⟨mem_univ _, hw i⟩)]
  have h : (fun v => chartPerturb (x i) (p, 0) (t, v)) = polyMap p ∘ surf (x i) :=
    funext fun v => by simp [chartPerturb]
  rw [h, ((hp i).2.comp (w i) (hasFDerivAt_surf (x i) (hw i))).fderiv]
  exact ContinuousLinearMap.ext fun u => by simp [planeProj_fderiv_surf (x i) (hw i)]

variable {Φ : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ} {χ : (EuclideanSpace ℝ (Fin 3)) → ℝ}

/-- A family read in a chart. -/
def chartFamily (Φ : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ) (x : G.ZeroSet) (z : ℝ × (ℝ × ℝ)) : ℝ :=
    Φ (z.1, surf x z.2)

/-- A family read in a chart is smooth. -/
theorem contDiffOn_chartFamily (hΦ : ContDiff ℝ ∞ Φ) (x : G.ZeroSet) :
    ContDiffOn ℝ ∞ (chartFamily Φ x) (univ ×ˢ (planeCoord x).target) :=
  hΦ.comp_contDiffOn (contDiffOn_fst.prodMk
    ((contDiffOn_surf x).comp contDiffOn_snd fun _ hz => hz.2))

/-- The changed family read in a chart. -/
theorem perturb_surf (hχ1 : ∀ p, G.toFun p = 0 → χ p = 1) (x : G.ZeroSet) (p : Coeff × Coeff)
    (t : ℝ) (w : ℝ × ℝ) :
    Φ (t, surf x w) + perturb χ p (t, surf x w) = (chartFamily Φ x + chartPerturb x p) (t, w) := by
  simp [perturb, hχ1 _ (toFun_surf x w), chartFamily, chartPerturb]

/-- Critical points of the changed family in a chart. -/
theorem spaceD_eq_zero_iff (hΦ : ContDiff ℝ ∞ Φ) (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ p, G.toFun p = 0 → χ p = 1) (x : G.ZeroSet) (p : Coeff × Coeff) (t : ℝ) {w : ℝ × ℝ}
    (hw : w ∈ (planeCoord x).target) :
    spaceD (chartFamily Φ x + chartPerturb x p) (t, w) = 0 ↔
      ¬Surjective ((fderiv ℝ G.toFun (surf x w)).prod
        (fderiv ℝ (fun q => Φ (t, q) + perturb χ p (t, q)) (surf x w))) := by
  have hg : ContDiff ℝ ∞ fun q => Φ (t, q) + perturb χ p (t, q) :=
    (hΦ.comp (contDiff_const.prodMk contDiff_id)).add
      ((contDiff_perturb hχ).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
  rw [surjective_prod_iff x hw ((hg.differentiable (by simp)) _), not_not,
    spaceD_eq_fderiv_slice (differentiableAt_of_mem (isOpen_univ.prod
      (planeCoord x).open_target) (G := chartFamily Φ x + chartPerturb x p)
      ((contDiffOn_chartFamily hΦ x).add (contDiffOn_chartPerturb x p)) ⟨mem_univ _, hw⟩),
    show ((fun q => Φ (t, q) + perturb χ p (t, q)) ∘ surf x) =
      fun v => (chartFamily Φ x + chartPerturb x p) (t, v) from
        funext fun v => perturb_surf hχ1 x p t v]

/-- The coefficients that make the restrictions generic at every time are dense. -/
theorem dense_setOf_generic [CompactSpace G.ZeroSet] (hΦ : ContDiff ℝ ∞ Φ) (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ p, G.toFun p = 0 → χ p = 1) :
    Dense {p : Coeff × Coeff | ∀ t, IsGenericOn G fun q => Φ (t, q) + perturb χ p (t, q)} := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : G.ZeroSet => (planeCoord x).source)
    (fun x => (planeCoord x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_planeCoord_source x⟩
  set U : G.ZeroSet → Set (ℝ × (ℝ × ℝ)) := fun x => univ ×ˢ (planeCoord x).target
  have hU : ∀ x, IsOpen (U x) := fun x => isOpen_univ.prod (planeCoord x).open_target
  have hfam := fun x => contDiffOn_chartFamily (G := G) hΦ x
  have hP : 0 < finrank ℝ (Coeff × Coeff) := by
    simp [finrank_prod]
  let bad₁ : G.ZeroSet → Set (Coeff × Coeff) := fun x =>
    {p | ∃ z ∈ U x, IsBadJet (chartFamily Φ x + chartPerturb x p) z}
  have hbad₁ : ∀ x, dimH (bad₁ x) < finrank ℝ (Coeff × Coeff) := fun x =>
    dimH_setOf_exists_isBadJet_lt (hU x) (hfam x) (contDiffOn_chartPerturb x)
      (b := fun _ => 1) contDiff_const (fun _ _ => one_ne_zero)
      (fun z hz q q' => exists_chartPerturb_eq x hz q q') hP
  let O : (Fin 3 → G.ZeroSet) → Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun x =>
    (univ ×ˢ ((planeCoord (x 0)).target ×ˢ
      (planeCoord (x 1)).target ×ˢ (planeCoord (x 2)).target)) ∩
      (fun z => ((surf (x 0) z.2.1, surf (x 1) z.2.2.1), (surf (x 0) z.2.1, surf (x 2) z.2.2.2),
        (surf (x 1) z.2.2.1, surf (x 2) z.2.2.2))) ⁻¹'
        ({q | q.1.1 ≠ q.1.2} ∩ ({q | q.2.1.1 ≠ q.2.1.2} ∩ {q | q.2.2.1 ≠ q.2.2.2}))
  have hO : ∀ x, IsOpen (O x) := fun x => by
    have h0 := (contDiffOn_surf (x 0)).continuousOn
    have h1 := (contDiffOn_surf (x 1)).continuousOn
    have h2 := (contDiffOn_surf (x 2)).continuousOn
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_univ.prod
      ((planeCoord (x 0)).open_target.prod ((planeCoord (x 1)).open_target.prod
        (planeCoord (x 2)).open_target))) ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
          ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
            (isOpen_ne_fun (by fun_prop) (by fun_prop))))
    have c0 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => surf (x 0) z.2.1)
        (univ ×ˢ ((planeCoord (x 0)).target ×ˢ (planeCoord (x 1)).target ×ˢ
          (planeCoord (x 2)).target)) :=
      h0.comp (by fun_prop) fun z hz => hz.2.1
    have c1 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => surf (x 1) z.2.2.1)
        (univ ×ˢ ((planeCoord (x 0)).target ×ˢ (planeCoord (x 1)).target ×ˢ
          (planeCoord (x 2)).target)) :=
      h1.comp (by fun_prop) fun z hz => hz.2.2.1
    have c2 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => surf (x 2) z.2.2.2)
        (univ ×ˢ ((planeCoord (x 0)).target ×ˢ (planeCoord (x 1)).target ×ˢ
          (planeCoord (x 2)).target)) :=
      h2.comp (by fun_prop) fun z hz => hz.2.2.2
    exact (c0.prodMk c1).prodMk ((c0.prodMk c2).prodMk (c1.prodMk c2))
  let bad₃ : (Fin 3 → G.ZeroSet) → Set (Coeff × Coeff) := fun x =>
    {p | ∃ z ∈ O x, spaceD (chartFamily Φ (x 0) + chartPerturb (x 0) p) (z.1, z.2.1) = 0 ∧
      spaceD (chartFamily Φ (x 1) + chartPerturb (x 1) p) (z.1, z.2.2.1) = 0 ∧
      spaceD (chartFamily Φ (x 2) + chartPerturb (x 2) p) (z.1, z.2.2.2) = 0 ∧
      (chartFamily Φ (x 0) + chartPerturb (x 0) p) (z.1, z.2.1) =
        (chartFamily Φ (x 1) + chartPerturb (x 1) p) (z.1, z.2.2.1) ∧
      (chartFamily Φ (x 1) + chartPerturb (x 1) p) (z.1, z.2.2.1) =
        (chartFamily Φ (x 2) + chartPerturb (x 2) p) (z.1, z.2.2.2)}
  have hbad₃ : ∀ x, dimH (bad₃ x) < finrank ℝ (Coeff × Coeff) := fun x =>
    dimH_setOf_exists_triple_lt (hU (x 0)) (hU (x 1)) (hfam _) (hfam _)
      (contDiffOn_chartPerturb _) (contDiffOn_chartPerturb _) (hU (x 2)) (hfam _)
      (contDiffOn_chartPerturb _) (hO x) (fun z hz => ⟨mem_univ _, hz.1.2.1⟩)
      (fun z hz => ⟨mem_univ _, hz.1.2.2.1⟩) (fun z hz => ⟨mem_univ _, hz.1.2.2.2⟩)
      (fun z hz ξ η ζ a c => by
        have hw : ∀ i, ![z.2.1, z.2.2.1, z.2.2.2] i ∈ (planeCoord (x i)).target := fun i => by
          fin_cases i
          exacts [hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2]
        have hinj : Injective fun i => surf (x i) (![z.2.1, z.2.2.1, z.2.2.2] i) := by
          obtain ⟨h01, h02, h12⟩ := hz.2
          intro i j h
          fin_cases i <;> fin_cases j <;> first
            | rfl
            | exact absurd h h01
            | exact absurd h h02
            | exact absurd h h12
            | exact absurd h.symm h01
            | exact absurd h.symm h02
            | exact absurd h.symm h12
        obtain ⟨p, hp⟩ := exists_chartPerturb_jets x z.1 hw hinj ![0, a, a + c] ![ξ, η, ζ]
        have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p0 p1 p2
        exact ⟨p, p0.2, p1.2, p2.2, by rw [p1.1, p0.1, sub_zero],
          by rw [p2.1, p1.1, add_sub_cancel_left]⟩) hP
  refine (dense_compl_of_dimH_lt_finrank (s := (⋃ x ∈ s, bad₁ x) ∪
    ⋃ x ∈ Fintype.piFinset fun _ : Fin 3 => s, bad₃ x) ?_).mono ?_
  · rw [dimH_union, max_lt_iff]
    have hbot : ⊥ < ((finrank ℝ (Coeff × Coeff) : ℕ) : ENNReal) := by
      rw [ENNReal.bot_eq_zero]; exact_mod_cast hP
    constructor
    · simp only [← Finset.mem_coe]
      rw [dimH_bUnion s.countable_toSet]
      simp only [Finset.mem_coe, ← Finset.sup_eq_iSup]
      exact (Finset.sup_lt_iff hbot).2 fun x _ => hbad₁ x
    · simp only [← Finset.mem_coe]
      rw [dimH_bUnion (Finset.countable_toSet _)]
      simp only [Finset.mem_coe, ← Finset.sup_eq_iSup]
      exact (Finset.sup_lt_iff hbot).2 fun x _ => hbad₃ x
  rintro p hp t
  simp only [mem_compl_iff, mem_union, mem_iUnion₂, not_or, not_exists] at hp
  set g : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun q => Φ (t, q) + perturb χ p (t, q)
  have hcrit : ∀ y : G.ZeroSet, ¬Surjective ((fderiv ℝ G.toFun y.1).prod (fderiv ℝ g y.1)) →
      ∃ x ∈ s, y ∈ (planeCoord x).source ∧ surf x (planeCoord x y) = y.1 ∧
        planeCoord x y ∈ (planeCoord x).target ∧
        spaceD (chartFamily Φ x + chartPerturb x p) (t, planeCoord x y) = 0 := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hs (mem_univ y))
    have hsurf : surf x (planeCoord x y) = y.1 :=
      congrArg RegularFunction.incl ((planeCoord x).left_inv hyx)
    exact ⟨x, hx, hyx, hsurf, (planeCoord x).map_source hyx, (spaceD_eq_zero_iff hΦ hχ hχ1 x p t
      ((planeCoord x).map_source hyx)).2 (by rwa [hsurf])⟩
  have hiso : ∀ y : G.ZeroSet, ¬Surjective ((fderiv ℝ G.toFun y.1).prod (fderiv ℝ g y.1)) →
      HasTwoPieces (g ∘ RegularFunction.incl) y ∧ ∀ᶠ z in 𝓝 y, z ≠ y →
        Surjective ((fderiv ℝ G.toFun z.1).prod (fderiv ℝ g z.1)) := by
    intro y hy
    obtain ⟨x, hx, hyx, hsurf, hw, h0⟩ := hcrit y hy
    have hG : ContDiffOn ℝ ∞ (chartFamily Φ x + chartPerturb x p) (U x) :=
      (hfam x).add (contDiffOn_chartPerturb x p)
    have hmem : (t, planeCoord x y) ∈ U x := ⟨mem_univ _, hw⟩
    have hbad : ¬IsBadJet (chartFamily Φ x + chartPerturb x p) (t, planeCoord x y) :=
      fun h => hp.1 x hx ⟨_, hmem, h⟩
    have hslice : (g ∘ RegularFunction.incl) ∘ (planeCoord x).symm =
        fun v => (chartFamily Φ x + chartPerturb x p) (t, v) :=
      funext fun v => perturb_surf hχ1 x p t v
    have hev := eventually_fderiv_slice_ne_zero (hU x) hG hmem h0 hbad
    refine ⟨HasTwoPieces.of_chart (planeCoord x) hyx ?_, ?_⟩
    · rw [hslice]
      refine hasTwoPieces_of_isolated_critical ?_ ?_
        (fderiv_fderiv_slice_ne_zero (hU x) hG hmem h0 hbad (by simp [finrank_prod])) hev
      · exact ((hG.contDiffAt ((hU x).mem_nhds hmem)).of_le (WithTop.coe_le_coe.2 le_top)).comp
          (planeCoord x y) (contDiffAt_const.prodMk contDiffAt_id)
      · rwa [← spaceD_eq_fderiv_slice (differentiableAt_of_mem (hU x) hG hmem)]
    · filter_upwards [((planeCoord x).continuousAt hyx).eventually hev,
        (planeCoord x).open_source.mem_nhds hyx] with z hz hzs hne
      have hzne : planeCoord x z ≠ planeCoord x y := fun e =>
        hne ((planeCoord x).injOn hzs hyx e)
      have hzw := (planeCoord x).map_source hzs
      have hz' : surf x (planeCoord x z) = z.1 :=
        congrArg RegularFunction.incl ((planeCoord x).left_inv hzs)
      by_contra hsur
      refine hz hzne ?_
      rw [← spaceD_eq_fderiv_slice (t := t) (y := planeCoord x z)
        (differentiableAt_of_mem (hU x) hG ⟨mem_univ _, hzw⟩)]
      exact (spaceD_eq_zero_iff hΦ hχ hχ1 x p t hzw).2 (by rwa [hz'])
  refine ⟨?_, fun y hy => (hiso y hy).1, ?_⟩
  · by_contra hinf
    obtain ⟨y, -, hy⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_univ
      (subset_univ _)
    have hfreq := accPt_iff_frequently_nhdsNE.1 hy
    by_cases hyc : Surjective ((fderiv ℝ G.toFun y.1).prod (fderiv ℝ g y.1))
    · have hwy := (planeCoord y).map_source (mem_planeCoord_source y)
      have hsy : surf y (planeCoord y y) = y.1 :=
        congrArg RegularFunction.incl ((planeCoord y).left_inv (mem_planeCoord_source y))
      have hne : spaceD (chartFamily Φ y + chartPerturb y p) (t, planeCoord y y) ≠ 0 := fun h =>
        (spaceD_eq_zero_iff hΦ hχ hχ1 y p t hwy).1 h (by rwa [hsy])
      have hG : ContDiffOn ℝ ∞ (chartFamily Φ y + chartPerturb y p) (U y) :=
        (hfam y).add (contDiffOn_chartPerturb y p)
      have hc := ((contDiffOn_spaceD (hU y) hG).continuousOn.continuousAt
        ((hU y).mem_nhds ⟨mem_univ t, hwy⟩)).comp
          (f := fun z => (t, planeCoord y z))
          (continuousAt_const.prodMk ((planeCoord y).continuousAt (mem_planeCoord_source y)))
      refine hfreq (nhdsWithin_le_nhds ?_)
      filter_upwards [hc.eventually_ne hne,
        (planeCoord y).open_source.mem_nhds (mem_planeCoord_source y)] with z hz hzs hsur
      refine hz ((spaceD_eq_zero_iff hΦ hχ hχ1 y p t ((planeCoord y).map_source hzs)).2 ?_)
      rwa [show surf y (planeCoord y z) = z.1 from
        congrArg RegularFunction.incl ((planeCoord y).left_inv hzs)]
    · refine hfreq ?_
      filter_upwards [nhdsWithin_le_nhds (hiso y hyc).2, self_mem_nhdsWithin] with z hz hzne
      exact fun h => h (hz hzne)
  · intro a b c hab hac hbc ha hb hc hv₁ hv₂
    obtain ⟨i, hi, hai, hsa, hwa, h0a⟩ := hcrit a ha
    obtain ⟨j, hj, hbj, hsb, hwb, h0b⟩ := hcrit b hb
    obtain ⟨k, hk, hck, hsc, hwc, h0c⟩ := hcrit c hc
    refine hp.2 ![i, j, k] (Fintype.mem_piFinset.2 fun l => by fin_cases l <;> simpa)
      ⟨(t, planeCoord i a, planeCoord j b, planeCoord k c), ⟨⟨mem_univ _, hwa, hwb, hwc⟩, ?_⟩,
        h0a, h0b, h0c, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;> show surf _ _ ≠ surf _ _ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsa, hsb, hsc]
      exacts [fun e => hab (Subtype.ext e), fun e => hac (Subtype.ext e),
        fun e => hbc (Subtype.ext e)]
    · show (chartFamily Φ i + chartPerturb i p) (t, planeCoord i a) =
        (chartFamily Φ j + chartPerturb j p) (t, planeCoord j b)
      rw [← perturb_surf hχ1 i p t, ← perturb_surf hχ1 j p t, hsa, hsb]
      exact hv₁
    · show (chartFamily Φ j + chartPerturb j p) (t, planeCoord j b) =
        (chartFamily Φ k + chartPerturb k p) (t, planeCoord k c)
      rw [← perturb_surf hχ1 j p t, ← perturb_surf hχ1 k p t, hsb, hsc]
      exact hv₂

end WaldhausenSphere.Sweep
