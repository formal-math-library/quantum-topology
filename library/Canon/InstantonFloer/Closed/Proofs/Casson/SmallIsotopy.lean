/-
Small generic deformations of a handlebody's representations count the intersection number.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.IntersectionNumber
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Small deformations and the intersection number

Let a family of equivariant injections of tuples in `SU(2)`, keeping the relator of the surface and
the trivial tuple, start at the identity and move the irreducible meetings of the two handlebodies
of a splitting pair in all directions of the kernel of the relator.  For all small parameters the
deformed meetings are pairs of irreducible tuples or the trivial pair, and for almost all they are
transverse, with signs adding up to the intersection number.  No isotopy agreeing with the
deformation is needed, as the count of classes is invariant along equivariant families.

## Main results

* `FarTopology.InstantonClosed.Casson.eventually_eq_one_of_deformed_meeting`: the trivial pair
  stays isolated.
* `FarTopology.InstantonClosed.Casson.exists_smallTransverse`: transversality and the count.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Matrix
open Canon.CassonHeegaard Canon.CassonHeegaard.Transverse
open scoped ContDiff

namespace FarTopology.InstantonClosed.Casson

variable {g : ℕ}

/-- Along a curve through the trivial tuple a word moves by the exponent sums of its letters. -/
theorem hasTangent_lift_of_eq_one {c : ℝ → SUTwoTuple (Fin g)} (h0 : c 0 = 1)
    {D : Fin g → Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ k, HasTangent (fun t => c t k) (D k))
    (w : FreeGroup (Fin g)) :
    HasTangent (fun t => FreeGroup.lift (c t) w) (∑ k, exponentSum k w • D k) := by
  have hval : ∀ v : FreeGroup (Fin g), FreeGroup.lift (c 0) v = 1 := fun v => by
    have : FreeGroup.lift (c 0) = 1 := FreeGroup.ext_hom _ _ fun i => by simp [h0]
    simp [this]
  induction w using FreeGroup.induction_on with
  | C1 => simpa [exponentSum] using hasTangent_const (1 : SUTwoGroup)
  | of i => simpa [exponentSum_of] using hD i
  | inv_of i _ =>
    have hskew : star (D i) = -D i := by
      have h := (hD i).ofCoords_toCoords
      simp only [h0, Pi.one_apply, Submonoid.coe_one, star_one, one_mul] at h
      rw [← h, (Canon.CharacterVariety.isSUTwoMatrix_ofCoords _).1]
    simpa [exponentSum_inv, exponentSum_of, hskew] using (hD i).inv
  | mul v w hv hw =>
    simpa [hval, exponentSum_mul, add_smul, Finset.sum_add_distrib, map_mul] using hv.mul hw

variable {π : Type*} [Fintype π] {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
  {L : (π → ℝ) → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
  {F : (π → ℝ) × Entries g → Entries g}

/-- If the homology matrix is unimodular, the trivial pair is isolated among the meetings of the
handlebodies deformed by small parameters, uniformly in the parameter. -/
theorem eventually_eq_one_of_deformed_meeting (hdet : IsUnit (homologyMatrix wU wV).det)
    (hF : ContDiff ℝ ∞ F) (hFL : ∀ p x, F (p, entries x) = entries (L p x))
    (hzero : ∀ x, L 0 x = x) (hone : ∀ p, L p 1 = 1) :
    ∀ᶠ z : (π → ℝ) × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) in 𝓝 (0, 1),
      L z.1 (restriction wU z.2.1) = restriction wV z.2.2 → z.2 = 1 := by
  obtain ⟨HU, hHU, hHUr⟩ := isSmoothFamily_iff.1 (isSmoothFamily_wordMap wU)
  obtain ⟨HV, hHV, hHVr⟩ := isSmoothFamily_iff.1 (isSmoothFamily_wordMap wV)
  let e : ((Fin g ⊕ Fin g) × Fin 3 → ℝ) → Fin g ⊕ Fin g → Fin 2 → Fin 2 → ℂ :=
    fun a => entries (chart (1 : SUTwoTuple (Fin g ⊕ Fin g)) a)
  let G : (π → ℝ) × ((Fin g ⊕ Fin g) × Fin 3 → ℝ) → Entries g :=
    fun q => F (q.1, HU 0 (e q.2 ∘ Sum.inl)) - HV 0 (e q.2 ∘ Sum.inr)
  have hG : ∀ (q : π → ℝ) (a : (Fin g ⊕ Fin g) × Fin 3 → ℝ), G (q, a) =
      entries (L q (restriction wU (chart 1 a ∘ Sum.inl))) -
        entries (restriction wV (chart 1 a ∘ Sum.inr)) := fun q a => by
    simp only [G, e, show ∀ σ : Fin g → Fin g ⊕ Fin g, entries (chart 1 a) ∘ σ =
      entries (chart (1 : SUTwoTuple (Fin g ⊕ Fin g)) a ∘ σ) from fun _ => rfl, hHUr, hHVr, hFL,
      restriction_eq_wordMap]
  have he : ∀ σ : Fin g → Fin g ⊕ Fin g, ContDiffAt ℝ ∞
      (fun q : (π → ℝ) × ((Fin g ⊕ Fin g) × Fin 3 → ℝ) => e q.2 ∘ σ) (0, 0) := fun σ =>
    contDiffAt_pi.2 fun i => contDiffAt_pi.1 ((contDiffAt_entries_chart _ zero_mem_chartBall).comp
      ((0 : π → ℝ), (0 : (Fin g ⊕ Fin g) × Fin 3 → ℝ)) contDiffAt_snd) (σ i)
  have hGs : ContDiffAt ℝ ∞ G (0, 0) :=
    (hF.contDiffAt.comp _ (contDiffAt_fst.prodMk
      ((hHU.contDiffAt.comp _ (contDiffAt_const.prodMk (he Sum.inl)))))).sub
      (hHV.contDiffAt.comp _ (contDiffAt_const.prodMk (he Sum.inr)))
  set D := fderiv ℝ G (0, 0) with hD
  have hstrict : HasStrictFDerivAt G D (0, 0) := hGs.hasStrictFDerivAt (by simp)
  have hinj : ∀ w, D (0, w) = 0 → w = 0 := fun w hw => by
    obtain ⟨hct, hcv⟩ := hasTangents_chart (1 : SUTwoTuple (Fin g ⊕ Fin g)) w
    set c := fun t : ℝ => chart (1 : SUTwoTuple (Fin g ⊕ Fin g)) (t • w) with hc
    have hc0 : c 0 = 1 := by simp only [hc, zero_smul, chart_zero]
    set X := tangentEntries (entries (1 : SUTwoTuple (Fin g ⊕ Fin g))) w with hX
    have hXc : ∀ i, HasTangent (fun t => c t i) (Matrix.of (X i)) := fun i r s => by
      have h := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_entries hct) i) r) s
      rw [hc0, hcv] at h
      exact h
    have hd1 : HasDerivAt (fun t : ℝ => G (0, t • w)) (D (0, w)) 0 := by
      have h := hstrict.hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) (0 : π → ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w))
        (by simp)
      simpa [Function.comp_def] using h
    let Y : Entries g := fun j r s =>
      (∑ k, exponentSum k (wU j) • Matrix.of (X (Sum.inl k))) r s -
        (∑ k, exponentSum k (wV j) • Matrix.of (X (Sum.inr k))) r s
    have hd2 : HasDerivAt (fun t : ℝ => G (0, t • w)) Y 0 := by
      simp only [hG, hzero]
      refine hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun s => ?_
      exact (hasTangent_lift_of_eq_one (c := fun t => c t ∘ Sum.inl)
          (funext fun k => congrFun hc0 (Sum.inl k)) (fun k => hXc (Sum.inl k)) (wU j) r s).sub
        (hasTangent_lift_of_eq_one (c := fun t => c t ∘ Sum.inr)
          (funext fun k => congrFun hc0 (Sum.inr k)) (fun k => hXc (Sum.inr k)) (wV j) r s)
    have hY : Y = 0 := hd2.unique hd1 ▸ hw
    obtain ⟨h1, h2⟩ := eq_zero_of_homologyMatrix hdet
      (a := fun k => Matrix.of (X (Sum.inl k))) (b := fun k => Matrix.of (X (Sum.inr k)))
      fun j => Matrix.ext fun r s => sub_eq_zero.1 (congrFun (congrFun (congrFun hY j) r) s)
    have hX0 : X = 0 := funext fun i => funext fun r => funext fun s => by
      rcases i with k | k
      · exact congrFun (congrFun (congrFun h1 k) r) s
      · exact congrFun (congrFun (congrFun h2 k) r) s
    rw [← leftCoords_tangentEntries (1 : SUTwoTuple (Fin g ⊕ Fin g)) w, ← hX, hX0, map_zero]
  let j := ContinuousLinearMap.inr ℝ (π → ℝ) ((Fin g ⊕ Fin g) × Fin 3 → ℝ)
  obtain ⟨K, hK0, hK⟩ := (D.comp j).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 hinj)
  have hsmall := hstrict.isLittleO.def (show (0 : ℝ) < 1 / (2 * K) by positivity)
  have hG0 : ∀ q, G (q, 0) = 0 := fun q => by
    have hr : ∀ w : Fin g × Fin 2 → FreeGroup (Fin g), restriction w 1 = 1 := fun w =>
      funext fun i => by
        have : FreeGroup.lift (1 : SUTwoTuple (Fin g)) = 1 := FreeGroup.ext_hom _ _ fun k => by simp
        simp [restriction, this]
    rw [hG, chart_zero, show (1 : SUTwoTuple (Fin g ⊕ Fin g)) ∘ Sum.inl = 1 from rfl,
      show (1 : SUTwoTuple (Fin g ⊕ Fin g)) ∘ Sum.inr = 1 from rfl, hr, hr, hone, sub_self]
  let a : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → (Fin g ⊕ Fin g) × Fin 3 → ℝ :=
    fun x => leftCoords 1 (entries (Sum.elim x.1 x.2))
  have hel : Continuous fun x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) => Sum.elim x.1 x.2 :=
    continuous_pi fun i => by
      cases i with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr i => exact (continuous_apply i).comp continuous_snd
  have hel1 : Sum.elim (1 : SUTwoTuple (Fin g)) (1 : SUTwoTuple (Fin g)) = 1 :=
    funext fun i => by cases i <;> rfl
  have hee : Continuous fun x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
      entries (Sum.elim x.1 x.2) :=
    continuous_pi fun i => continuous_pi fun r => continuous_pi fun s =>
      (continuous_subtype_val.comp ((continuous_apply i :
        Continuous fun y : SUTwoTuple (Fin g ⊕ Fin g) => y i).comp hel)).matrix_elem r s
  have ha : Continuous a := (leftCoords _).continuous.comp hee
  have ha0 : a 1 = 0 := by
    simp only [a, Prod.fst_one, Prod.snd_one, hel1]
    simpa [chart_zero] using leftCoords_chart (1 : SUTwoTuple (Fin g ⊕ Fin g)) zero_mem_chartBall
  have hnear : ∀ᶠ x in 𝓝 (1 : SUTwoTuple (Fin g) × SUTwoTuple (Fin g)),
      chart 1 (a x) = Sum.elim x.1 x.2 := by
    have hre : ∀ i : Fin g ⊕ Fin g, ∀ᶠ x in 𝓝 (1 : SUTwoTuple (Fin g) × SUTwoTuple (Fin g)),
        0 < (entries (Sum.elim x.1 x.2) i 0 0).re := fun i => by
      refine (Complex.continuous_re.comp ((continuous_apply (0 : Fin 2)).comp
        ((continuous_apply (0 : Fin 2)).comp
          ((continuous_apply i).comp hee)))).continuousAt.eventually
          (lt_mem_nhds ?_)
      simp [hel1, entries]
    filter_upwards [eventually_all.2 hre] with x hx
    exact chart_leftCoords fun i => by simpa [entries] using hx i
  have htend : Tendsto (fun z : (π → ℝ) × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) =>
      ((z.1, a z.2), (z.1, (0 : (Fin g ⊕ Fin g) × Fin 3 → ℝ)))) (𝓝 (0, 1))
      (𝓝 ((0, 0), (0, 0))) :=
    ((continuous_fst.prodMk (ha.comp continuous_snd)).prodMk
      (continuous_fst.prodMk continuous_const)).tendsto' _ _ (by simp [ha0])
  filter_upwards [htend.eventually hsmall, (continuous_snd.tendsto _).eventually hnear] with z hz hc
    hm
  have hGz : G (z.1, a z.2) = 0 := by
    rw [hG, hc, Sum.elim_comp_inl, Sum.elim_comp_inr, hm, sub_self]
  have hlow : ‖a z.2‖ ≤ K * ‖D (0, a z.2)‖ := by
    simpa [j] using hK.le_mul_norm (map_zero (D.comp j)) (a z.2)
  simp only [hGz, hG0, Prod.mk_sub_mk, sub_self, sub_zero, zero_sub, norm_neg, Prod.norm_mk,
    norm_zero, max_eq_right (norm_nonneg (a z.2))] at hz
  have hzero' : a z.2 = 0 := norm_le_zero_iff.1 (by
    have h := mul_le_mul_of_nonneg_left hz K.coe_nonneg
    have e : (K : ℝ) * (1 / (2 * K) * ‖a z.2‖) = ‖a z.2‖ / 2 := by field_simp
    rw [e] at h
    linarith)
  rw [hzero', chart_zero] at hc
  exact Prod.ext (funext fun k => (congrFun hc (Sum.inl k)).symm)
    (funext fun k => (congrFun hc (Sum.inr k)).symm)

/-- **Small deformations are transverse and count the intersection number.**  If the family `L`
moves every irreducible meeting of a splitting pair in all directions of the kernel of the
relator, then for all small parameters the deformed meetings are irreducible or trivial, and for
almost all they are transverse and their signs give the intersection number. -/
theorem exists_smallTransverse (hp : IsSplittingPair wU wV)
    (hF : ContDiff ℝ ∞ F) (hFL : ∀ p x, F (p, entries x) = entries (L p x))
    (hinj : ∀ p, Injective (L p))
    (hrel : ∀ p x, relatorValue (L p x) = relatorValue x)
    (hconj : ∀ p x k, L p (conjugate k x) = conjugate k (L p x))
    (hzero : ∀ x, L 0 x = x) (hone : ∀ p, L p 1 = 1)
    (hspan : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      restriction wU u = restriction wV v → ∀ w,
        relatorDifferential (restriction wU u) *ᵥ w = 0 →
        ∃ p, fderiv ℝ F (0, entries (restriction wU u)) (p, 0) =
          tangentEntries (entries (restriction wU u)) w) :
    ∃ δ > (0 : ℝ),
      (∀ p, ‖p‖ < δ → ∀ u v, L p (restriction wU u) = restriction wV v →
        (IsIrreducibleTuple u ∧ IsIrreducibleTuple v) ∨ (u = 1 ∧ v = 1)) ∧
      ∃ B : Set (π → ℝ), volume B = 0 ∧ ∀ p, ‖p‖ < δ → p ∉ B →
        ∃ (R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)))
          (s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ),
          (∀ y ∈ R, IsIrreducibleTuple y.1 ∧ IsIrreducibleTuple y.2 ∧
            HasLocalSign (L p ∘ restriction wU) (restriction wV) y.1 y.2 (s y)) ∧
          (∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
            L p (restriction wU u) = restriction wV v →
              ∃! y, y ∈ R ∧ ∃ k, conjugate k y.1 = u ∧ conjugate k y.2 = v) ∧
          ∀ Φ n, HasIntersectionNumber wU wV Φ n →
            n = (homologyMatrix wU wV).det.sign * ∑ y ∈ R, s y := by
  classical
  have hone_red : ¬ IsIrreducibleTuple (1 : SUTwoTuple (Fin g)) := fun h => by
    obtain ⟨i, j, hij⟩ := (Canon.CassonHeegaard.isIrreducibleTuple_iff _).1 h
    exact hij (Commute.one_left _)
  have hLirr : ∀ p x, IsIrreducibleTuple x → IsIrreducibleTuple (L p x) := fun p x hx => by
    by_contra hn
    obtain ⟨k, hk, hkx⟩ := exists_fixing_of_not_isIrreducibleTuple hn
    obtain ⟨i, j, hij⟩ := (Canon.CassonHeegaard.isIrreducibleTuple_iff _).1 hx
    exact hij (commute_of_conjugate_eq hk (hinj p ((hconj p x k).trans hkx)) i j)
  have hwU : IsSurfaceMap (restriction wU) :=
    isSurfaceMap_restriction hp.closure_range_left hp.relator_left
  have hwV : IsSurfaceMap (restriction wV) :=
    isSurfaceMap_restriction hp.closure_range_right hp.relator_right
  obtain ⟨HU, hHU, hHUr⟩ := isSmoothFamily_iff.1 hwU.smooth
  have hHU0 : ContDiff ℝ ∞ (HU 0) := hHU.comp (contDiff_const.prodMk contDiff_id)
  let F' : (π → ℝ) × (Fin g → Fin 2 → Fin 2 → ℂ) → Entries g := fun q => F (q.1, HU 0 q.2)
  have hF' : ContDiff ℝ ∞ F' := hF.comp (contDiff_fst.prodMk (hHU0.comp contDiff_snd))
  have hF'L : ∀ p u, F' (p, entries u) = entries ((L p ∘ restriction wU) u) := fun p u => by
    simp only [F', hHUr, hFL, Function.comp_apply]
  have hmap : ∀ p, IsSurfaceMap (L p ∘ restriction wU) := fun p =>
    ⟨isSmoothFamily_iff.2 ⟨fun _ e => F' (p, e),
        hF'.comp (contDiff_const.prodMk contDiff_snd), fun _ u => hF'L p u⟩,
      fun k u => by simp only [Function.comp_apply, hwU.map_conjugate, hconj],
      fun u hu => ⟨(hrel p _).trans (hwU.mem u hu).1, hLirr p _ (hwU.mem u hu).2⟩⟩
  -- the trivial pair, and each irreducible meeting
  have hiso := eventually_eq_one_of_deformed_meeting hp.isUnit_det hF hFL hzero hone
  obtain ⟨P₀, O, hP₀o, hP₀, hO, hO1, hPO⟩ := mem_nhds_prod_iff'.1 hiso
  set K := {x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) |
    IsIrreducibleTuple x.1 ∧ IsIrreducibleTuple x.2 ∧ restriction wU x.1 = restriction wV x.2}
  have hloc : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∃ δ > (0 : ℝ), ∃ B : Set (π → ℝ), volume B = 0 ∧
      ∀ p, ‖p‖ < δ → p ∉ B → ∃ T : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)),
        (∀ y ∈ T, IsIrreducibleTuple y.1 ∧ IsIrreducibleTuple y.2 ∧
          (L p ∘ restriction wU) y.1 = restriction wV y.2 ∧
          IsTransverseAt (L p ∘ restriction wU) (restriction wV) y.1 y.2) ∧
        ∀ y ∈ W, IsIrreducibleTuple y.1 → IsIrreducibleTuple y.2 →
          (L p ∘ restriction wU) y.1 = restriction wV y.2 →
          ∃ z ∈ T, ∃ k, conjugate k z.1 = y.1 ∧ conjugate k z.2 = y.2 := by
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    refine exists_regular_neighbourhood hF' hmap hF'L hwV hu hv ((hzero _).trans huv)
      fun w hw => ?_
    rw [Function.comp_apply, hzero] at hw ⊢
    obtain ⟨p, hp'⟩ := hspan u v hu hv huv w hw
    refine ⟨p, ?_⟩
    have hj : HasFDerivAt (fun q : (π → ℝ) × (Fin g → Fin 2 → Fin 2 → ℂ) => (q.1, HU 0 q.2))
        ((ContinuousLinearMap.fst ℝ _ _).prod ((fderiv ℝ (HU 0) (entries u)).comp
          (ContinuousLinearMap.snd ℝ _ _))) (0, entries u) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := HU 0) (f := Prod.snd) (0, entries u)
        ((hHU0.differentiable (by simp)) _).hasFDerivAt hasFDerivAt_snd)
    have hd := HasFDerivAt.comp (g := F) (0, entries u)
      ((hF.differentiable (by simp)) _).hasFDerivAt hj
    rw [show F' = F ∘ fun q => (q.1, HU 0 q.2) from rfl, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, hHUr]
    exact hp'
  choose! W hW δ hδ B hB hT using hloc
  obtain ⟨t, htK, hcover⟩ := (hp.isCompact_meetings).elim_nhds_subcover
    (fun x => interior (W x) ∩ irreduciblePairs g)
    fun x hx => inter_mem (interior_mem_nhds.2 (hW x hx))
      (isOpen_irreduciblePairs.mem_nhds ⟨hx.1, hx.2.1⟩)
  set U := O ∪ ⋃ x ∈ t, interior (W x) ∩ irreduciblePairs g with hU
  have hUo : IsOpen U :=
    hO.union (isOpen_biUnion fun x _ => isOpen_interior.inter isOpen_irreduciblePairs)
  have := Canon.CharacterVariety.compactSpace_suTwo
  have hLc : Continuous fun z : (π → ℝ) × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) =>
      entries (L z.1 (restriction wU z.2.1)) := by
    simp only [← hFL]
    exact hF.continuous.comp (continuous_fst.prodMk
      (continuous_entries.comp ((continuous_restriction wU).comp
        (continuous_fst.comp continuous_snd))))
  have hVc : Continuous fun x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
      entries (restriction wV x.2) :=
    continuous_entries.comp ((continuous_restriction wV).comp continuous_snd)
  have hsep : ∀ᶠ p in 𝓝 (0 : π → ℝ), ∀ x ∈ Uᶜ,
      entries (L p (restriction wU x.1)) ≠ entries (restriction wV x.2) := by
    refine hUo.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (isOpen_ne_fun hLc (hVc.comp continuous_snd)).mem_nhds fun e => hx ?_
    have e' : restriction wU x.1 = restriction wV x.2 := by
      simpa [hzero] using entries_injective e
    by_cases hu : IsIrreducibleTuple x.1
    · refine Or.inr (hcover ⟨hu, (hwV.isIrreducibleTuple_iff _).1 ?_, e'⟩)
      exact e' ▸ (hwU.mem _ hu).2
    · obtain ⟨e1, e2⟩ := eq_one_of_not_isIrreducibleTuple hp.closure_range_left
        hp.closure_range_right hp.isUnit_det e' hu
      exact Or.inl (by rw [show x = 1 from Prod.ext e1 e2]; exact hO1)
  have hsmall : ∀ᶠ p in 𝓝 (0 : π → ℝ), ∀ x ∈ t, ‖p‖ < δ x :=
    t.eventually_all.2 fun x hx =>
      (continuous_norm.tendsto' 0 0 norm_zero).eventually (gt_mem_nhds (hδ x (htK x hx)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hsep.and hsmall).and (hP₀o.mem_nhds hP₀))
  have hball' : ∀ p : π → ℝ, ‖p‖ < r → ((∀ x ∈ Uᶜ, entries (L p (restriction wU x.1)) ≠
      entries (restriction wV x.2)) ∧ ∀ x ∈ t, ‖p‖ < δ x) ∧ p ∈ P₀ :=
    fun p hp => hball p (mem_ball_zero_iff.2 hp)
  have hmeet : ∀ p : π → ℝ, ‖p‖ < r → ∀ x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g),
      L p (restriction wU x.1) = restriction wV x.2 →
        (x ∈ ⋃ y ∈ t, interior (W y) ∩ irreduciblePairs g) ∨ x = 1 := fun p hpr x hx => by
    have hxU : x ∈ U := by_contra fun h => (hball' p hpr).1.1 x h (congrArg entries hx)
    rcases hxU with h | h
    · exact Or.inr (hPO (mk_mem_prod (hball' p hpr).2 h) hx)
    · exact Or.inl h
  refine ⟨r, hr, fun p hpr u v he => ?_, ⋃ x ∈ t, B x,
    (measure_biUnion_null_iff t.countable_toSet).2 fun x hx => hB x (htK x hx),
    fun p hpr hpB => ?_⟩
  · rcases hmeet p hpr (u, v) he with h | h
    · obtain ⟨y, -, -, hy⟩ := mem_iUnion₂.1 h
      exact Or.inl hy
    · exact Or.inr (Prod.mk_eq_one.1 h)
  have hB' : ∀ x ∈ t, p ∉ B x := fun x hx h => hpB (mem_iUnion₂.2 ⟨x, hx, h⟩)
  choose! T hTm hTc using fun x (hx : x ∈ t) =>
    hT x (htK x hx) p ((hball' p hpr).1.2 x hx) (hB' x hx)
  obtain ⟨R, hRT, hR⟩ := exists_representatives (t.biUnion T)
  have hsign : ∀ y ∈ t.biUnion T, IsIrreducibleTuple y.1 ∧ IsIrreducibleTuple y.2 ∧
      ∃ s, HasLocalSign (L p ∘ restriction wU) (restriction wV) y.1 y.2 s := fun y hy => by
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨h1, h2, he, htr⟩ := hTm x hx y hy
    exact ⟨h1, h2, htr.exists_hasLocalSign (hmap p) hwV h1 h2 he⟩
  choose! h1 h2 s hs using hsign
  have huniq : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      L p (restriction wU u) = restriction wV v →
        ∃! y, y ∈ R ∧ ∃ k, conjugate k y.1 = u ∧ conjugate k y.2 = v := fun u v hu hv he => by
    rcases hmeet p hpr (u, v) he with h | h
    · obtain ⟨x, hx, hxW, -⟩ := mem_iUnion₂.1 h
      obtain ⟨y, hy, hk⟩ := hTc x hx (u, v) (interior_subset hxW) hu hv he
      exact hR (u, v) y (Finset.mem_biUnion.2 ⟨x, hx, hy⟩) hk
    · exact absurd hu (by rw [(Prod.mk_eq_one.1 h).1]; exact hone_red)
  refine ⟨R, s, fun y hy => ⟨h1 y (hRT hy), h2 y (hRT hy), hs y (hRT hy)⟩, huniq,
    fun Φ n hn => ?_⟩
  -- the count, along a family from an isotopy to the deformation
  obtain ⟨Ψ, m, hΨ, hm⟩ := hp.exists_isAmbientIsotopy_hasIntersectionNumber
  rw [hp.eq_of_hasIntersectionNumber hn hm]
  obtain ⟨a, ha, rfl⟩ := hm.exists_hasClassSum
    (f := fun x => L ((0 : ℝ) • p) (Ψ (1 - 0) (restriction wU x))) fun x _ => by
      rw [zero_smul, hzero, sub_zero]
  congr 1
  obtain ⟨G, G', hG, -, hGΨ⟩ := hΨ.smooth
  have hfam : IsEquivariantFamily fun τ x => L (τ • p) (Ψ (1 - τ) (restriction wU x)) :=
    { smooth := ⟨fun τ e => F (τ • p, G (1 - τ) (HU 0 e)),
        hF.comp ((contDiff_fst.smul contDiff_const).prodMk
          (hG.comp (f := fun q : ℝ × _ => (1 - q.1, HU 0 q.2))
            ((contDiff_const.sub contDiff_fst).prodMk (hHU0.comp contDiff_snd)))),
        fun τ u _ => by beta_reduce; rw [hHUr, (hGΨ _ _).1, hFL]⟩
      mem := fun τ u hu => ⟨(hrel _ _).trans ((hΨ.relatorValue_map _ _).trans (hwU.mem u hu).1),
        hLirr _ _ ((hΨ.isIrreducibleTuple_iff _ _).2 (hwU.mem u hu).2)⟩
      map_conjugate := fun τ u _ k => by rw [hwU.map_conjugate, hΨ.map_conjugate, hconj] }
  refine hfam.classSum_eq (isEquivariantFamily_restriction hp.handlebodyImage_right_subset)
    isOpen_irreduciblePairs (fun q hq k => conjugate_mem_irreduciblePairs hq k) (fun q hq => hq)
    ?_ ha ⟨R, s, fun y hy => ⟨⟨h1 y (hRT hy), h2 y (hRT hy)⟩,
      (hs y (hRT hy)).congr_left (h1 y (hRT hy)) fun x _ => by
        rw [one_smul, sub_self, hΨ.zero, Function.comp_apply]⟩,
      fun u v hq he => huniq u v hq.1 hq.2
        (by simpa only [one_smul, sub_self, hΨ.zero] using he), rfl⟩
  obtain ⟨C, hC, hCirr, hfix⟩ := hΨ.compactSupport
  set O' := O ∩ {x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) | restriction wU x.1 ∈ Cᶜ}
  have hO' : IsOpen O' := hO.inter
    (hC.isClosed.isOpen_compl.preimage ((continuous_restriction wU).comp continuous_fst))
  have hfixed : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g),
      restriction wU x.1 ∉ C →
      L (τ • p) (Ψ (1 - τ) (restriction wU x.1)) = restriction wV x.2 →
        (IsIrreducibleTuple x.1 ∧ IsIrreducibleTuple x.2 ∧ x ∉ O') ∨ x = 1 :=
    fun τ hτ x hxC he => by
    rw [hfix _ _ hxC] at he
    have hτr : ‖τ • p‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hτ.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg p) hτ.2) hpr
    rcases hmeet _ hτr x he with h | h
    · obtain ⟨y, -, -, hy⟩ := mem_iUnion₂.1 h
      refine Or.inl ⟨hy.1, hy.2, fun hxO => ?_⟩
      have e : x = 1 := hPO (mk_mem_prod (hball' _ hτr).2 hxO.1) he
      exact hone_red (by simpa [e] using hy.1)
    · exact Or.inr h
  have hred : restriction wU (1 : SUTwoTuple (Fin g)) ∉ C := fun h =>
    hone_red ((hwU.isIrreducibleTuple_iff 1).1 (hCirr _ h))
  have hEc : Continuous fun q : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) =>
      F (q.1 • p, G (1 - q.1) (entries (restriction wU q.2.1))) :=
    hF.continuous.comp ((continuous_fst.smul continuous_const).prodMk
      (hG.continuous.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_entries.comp ((continuous_restriction wU).comp
          (continuous_fst.comp continuous_snd))))))
  suffices e : {q : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) | q.1 ∈ Icc 0 1 ∧
      q.2 ∈ irreduciblePairs g ∧
        L (q.1 • p) (Ψ (1 - q.1) (restriction wU q.2.1)) = restriction wV q.2.2} =
      Icc (0 : ℝ) 1 ×ˢ O'ᶜ ∩ {q | F (q.1 • p, G (1 - q.1) (entries (restriction wU q.2.1))) =
        entries (restriction wV q.2.2)} by
    rw [e]
    exact (isCompact_Icc.prod hO'.isClosed_compl.isCompact).inter_right
      (isClosed_eq hEc (hVc.comp continuous_snd))
  ext ⟨τ, x⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_compl_iff, (hGΨ _ _).1, hFL]
  constructor
  · rintro ⟨hτ, hxi, he⟩
    refine ⟨⟨hτ, fun hxO => ?_⟩, congrArg entries he⟩
    rcases hfixed τ hτ x hxO.2 he with ⟨-, -, h⟩ | h
    · exact h hxO
    · exact hone_red (h ▸ hxi.1 :)
  · rintro ⟨⟨hτ, hxO⟩, he⟩
    replace he := entries_injective he
    refine ⟨hτ, ?_, he⟩
    by_cases hxC : restriction wU x.1 ∈ C
    · have hu : IsIrreducibleTuple x.1 := (hwU.isIrreducibleTuple_iff _).1 (hCirr _ hxC)
      exact ⟨hu, (hwV.isIrreducibleTuple_iff _).1 (he ▸ hLirr _ _
        ((hΨ.isIrreducibleTuple_iff _ _).2 (hwU.mem _ hu).2))⟩
    · rcases hfixed τ hτ x hxC he with ⟨hu, hv, -⟩ | h
      · exact ⟨hu, hv⟩
      · exact absurd ⟨h ▸ hO1, h ▸ hred⟩ hxO

end FarTopology.InstantonClosed.Casson

end
