/-
Tests for concordances and ribbon concordances of links.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismReverse
import Canon.Knot.CobordismStack
import Canon.Knot.RibbonConcordance
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.Cobordism.HeightHessian
import Canon.Lemmas.Knot.Cobordism.SaddleConnected
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Knot.PlaneDisc
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for concordances and ribbon concordances of links

* The product cobordism of any link is a ribbon concordance.
* A birth, a death and a death followed by a birth are not concordances, and neither is a
  saddle, whose one component meets both ends but is no annulus.
* A saddle has a ribbon height: its only critical point has index `1`.
* A ribbon concordance has no local maximum of the time.  The cylinder over the unknot with a dip
  in the time is a ribbon concordance with a birth; its reverse is a concordance with a local
  maximum, so it is not ribbon.  At the depth where its birth and saddle cancel, its critical
  point is degenerate and it has no ribbon height.
* A birth has a ribbon height: its only critical point is a minimum.  A death has none: its only
  critical point is a maximum, so reversing the time does not preserve the notion.
-/


namespace Knot.RibbonConcordanceTest

open scoped Manifold ContDiff Topology
open Set MeasureTheory

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A component of a link is homeomorphic to the circle. -/
theorem nonempty_homeomorph_range {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    Nonempty (Circle ≃ₜ range (L i)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let f : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 3) := (L.periodic i).lift
  have hf : Continuous f := (L.contMDiff i).continuous.quotient_lift _
  have hinj : Function.Injective f := by
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | _ s =>
      induction b using QuotientAddGroup.induction_on with
      | _ t =>
        intro h
        obtain ⟨-, k, hk⟩ := L.injective (show L i s = L i t from h)
        refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-k, ?_⟩)
        rw [zsmul_eq_mul]
        push_cast
        linarith
  have hr : range f = range (L i) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      induction a using QuotientAddGroup.induction_on with
      | _ s => exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(s : AddCircle (2 * Real.pi)), rfl⟩
  exact ⟨((AddCircle.homeomorphCircle (Real.two_pi_pos.ne')).symm.trans
    (hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)⟩

/-- The piece of the product cobordism over one component of the link is its connected
component. -/
theorem connectedComponentIn_cylinder {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ range (L i) ×ˢ Icc (0 : ℝ) 1) :
    connectedComponentIn (LinkCobordism.cylinder L).surface p = range (L i) ×ˢ Icc (0 : ℝ) 1 := by
  have hS : (LinkCobordism.cylinder L).surface = L.carrier ×ˢ Icc (0 : ℝ) 1 := rfl
  have hsub : range (L i) ×ˢ Icc (0 : ℝ) 1 ⊆ (LinkCobordism.cylinder L).surface := by
    rw [hS]
    exact prod_mono (subset_iUnion (fun j => range (L j)) i) Subset.rfl
  refine Subset.antisymm ?_ (((isPreconnected_range (L.contMDiff i).continuous).prod
    isPreconnected_Icc).subset_connectedComponentIn hp hsub)
  have hclosed : ∀ j : Fin n, IsClosed (range (L j)) := fun j =>
    (Function.Periodic.compact_of_continuous (L.periodic j) Real.two_pi_pos.ne' (L.contMDiff j).continuous).isClosed
  have ho : IsClosed (⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (L j) ×ˢ Icc (0 : ℝ) 1) :=
    (toFinite _).isClosed_biUnion fun j _ => (hclosed j).prod isClosed_Icc
  intro q hq
  by_contra hqi
  have hpre := isPreconnected_connectedComponentIn
    (F := (LinkCobordism.cylinder L).surface) (x := p)
  have hcov : connectedComponentIn (LinkCobordism.cylinder L).surface p ⊆
      range (L i) ×ˢ Icc (0 : ℝ) 1 ∪
        ⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (L j) ×ˢ Icc (0 : ℝ) 1 := by
    intro x hx
    have hx' := connectedComponentIn_subset _ _ hx
    rw [hS] at hx'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'.1
    by_cases hji : j = i
    · exact Or.inl ⟨hji ▸ hj, hx'.2⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj, hx'.2⟩)
  have hp' : p ∈ connectedComponentIn (LinkCobordism.cylinder L).surface p :=
    mem_connectedComponentIn (hsub hp)
  obtain ⟨x, -, hxi, hxo⟩ := isPreconnected_closed_iff.1 hpre _ _ ((hclosed i).prod isClosed_Icc)
    ho hcov ⟨p, hp', hp⟩ ⟨q, hq, (hcov hq).resolve_left hqi⟩
  obtain ⟨j, hji, ⟨t, ht⟩, -⟩ := mem_iUnion₂.1 hxo
  obtain ⟨s, hs⟩ := hxi.1
  exact hji (L.injective (hs.trans ht.symm)).1.symm

/-- Example. The product cobordism of any link is a concordance from the link to itself. -/
theorem cylinder_isConcordance {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (LinkCobordism.cylinder L).IsConcordance := by
  intro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
  rw [connectedComponentIn_cylinder L i ⟨hi, hp.2⟩]
  refine ⟨?_, ⟨(p.1, 0), ⟨hi, by simp⟩, rfl⟩, ⟨(p.1, 1), ⟨hi, by simp⟩, rfl⟩⟩
  obtain ⟨e⟩ := nonempty_homeomorph_range L i
  exact ⟨(Homeomorph.Set.prod _ _).trans (e.symm.prodCongr (Homeomorph.refl _))⟩

/-- The differential of the time along a parametrization is the time component of its
differential. -/
theorem snd_fderiv {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {q : ℝ × ℝ}
    (h : DifferentiableAt ℝ φ q) (v : ℝ × ℝ) :
    fderiv ℝ (fun r => (φ r).2) q v = (fderiv ℝ φ q v).2 := by
  have h1 : HasFDerivAt (fun r => (φ r).2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ φ q)) q :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q h.hasFDerivAt
  rw [h1.fderiv]
  rfl

/-- Value. Near every point of the product cobordism the time is a coordinate, so it has no
critical point and the height is a ribbon height. -/
theorem cylinder_hasRibbonHeight {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (LinkCobordism.cylinder L).HasRibbonHeight := by
  intro V φ hφ q hq hcrit
  exfalso
  obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 (show (φ q).1 ∈ L.carrier from hφ.mapsTo hq)
  have hξ : IsPositiveChart (LinkCobordism.cylinder L).carrier (LinkCobordism.cylinder L).coframe
      (Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ Set.univ) (fun r => (L i r.1, r.2)) := by
    refine isPositiveChart_cylinderMap L _ i isOpen_univ s₀ le_rfl fun τ _ s => ?_
    show 0 < wedge (collarCoframe (L.velocityAt (L i s))) (deriv (L i) s, 0) (0, 1)
    rw [L.velocityAt_apply]
    exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
  obtain ⟨v, hv⟩ := hξ.fderiv_mem_range hφ
    (q := (s₀, (φ q).2)) ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩ hq
    (Prod.ext hs₀ rfl) (0, 1)
  have h1 : (fderiv ℝ φ q v).2 = 1 := by
    rw [show fderiv ℝ φ q v = _ from hv, L.fderiv_cylinderMap_snd]
  have h2 : fderiv ℝ (fun r => (φ r).2) q v = (fderiv ℝ φ q v).2 := by
    rw [snd_fderiv (hφ.differentiableAt hq)]
  rw [hcrit, h1] at h2
  simp at h2

/-- Example. The product cobordism of any link is a ribbon concordance; in particular so is that
of the round unknot. -/
theorem cylinder_isRibbonConcordance {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (LinkCobordism.cylinder L).IsRibbonConcordance :=
  ⟨cylinder_isConcordance L, cylinder_hasRibbonHeight L⟩

/-- Example. There is a ribbon concordance from the round unknot to itself. -/
theorem exists_isRibbonConcordance :
    ∃ C : LinkCobordism unknot unknot, C.IsRibbonConcordance :=
  ⟨_, cylinder_isRibbonConcordance unknot⟩

/-- At a local maximum of a function of two real variables its second derivative is nowhere
positive. -/
theorem fderiv_fderiv_nonpos_of_isLocalMax {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f q) (hmax : IsLocalMax f q) (v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ f) q v v ≤ 0 := by
  by_contra hlt
  have hpos : 0 < fderiv ℝ (fderiv ℝ f) q v v := not_le.1 hlt
  have hline : Continuous fun t : ℝ => q + t • v := by fun_prop
  have h0 : q + (0 : ℝ) • v = q := by simp
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => q + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add q
  have hdf : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun t => f (q + t • v)) (fderiv ℝ f (q + t • v) v) t := by
    have hev : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ f y :=
      ((hf.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun y hy =>
        hy.differentiableAt one_ne_zero
    have := hline.tendsto 0
    rw [h0] at this
    filter_upwards [this.eventually hev] with t ht
    exact HasFDerivAt.comp_hasDerivAt (l := f) (f := fun t : ℝ => q + t • v) t ht.hasFDerivAt (hd t)
  have hmax' : IsLocalMax (fun t : ℝ => f (q + t • v)) 0 := by
    have := hline.tendsto 0
    rw [h0] at this
    simpa only [IsLocalMax, IsMaxFilter, h0] using this.eventually hmax
  have hderiv : deriv (fun t : ℝ => f (q + t • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ f (q + t • v) v := hdf.mono fun t ht => ht.deriv
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (q + t • v) v)
      (fderiv ℝ (fderiv ℝ f) q v v) 0 := by
    have hf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) (q + (0 : ℝ) • v) := by
      rw [h0]
      exact ((hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
        one_ne_zero).hasFDerivAt
    have h := (HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) (f := fun t : ℝ => q + t • v)
      (0 : ℝ) hf' (hd 0)).clm_apply (hasDerivAt_const (0 : ℝ) v)
    rw [map_zero, add_zero] at h
    exact h
  have hdd : deriv (deriv fun t : ℝ => f (q + t • v)) 0 = fderiv ℝ (fderiv ℝ f) q v v := by
    rw [hderiv.deriv_eq, h2.deriv]
  have hmin := isLocalMin_of_deriv_deriv_pos (hdd.symm ▸ hpos) hmax'.deriv_eq_zero
    hdf.self_of_nhds.continuousAt
  have hconst : (fun t : ℝ => f (q + t • v)) =ᶠ[𝓝 0] fun _ => f q := by
    filter_upwards [hmin, hmax'] with t h₁ h₂
    simp only [h0] at h₁ h₂
    exact le_antisymm h₂ h₁
  have : deriv (deriv fun t : ℝ => f (q + t • v)) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith [hdd ▸ this]

/-- Property. A ribbon concordance has no local maximum of the time in the open slab. -/
theorem not_isLocalMaxOn_of_isRibbonConcordance {S : LinkCobordism L₀ L₁}
    (hS : S.IsRibbonConcordance) {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ S.carrier) :
    ¬ IsLocalMaxOn Prod.snd S.carrier p := by
  intro hmax
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp
  have hVn := hφ.isOpen.mem_nhds hq
  have hloc : IsLocalMax (fun r => (φ r).2) q := by
    have ht : Filter.Tendsto φ (𝓝 q) (𝓝[S.carrier] (φ q)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hφ.differentiableAt hq).continuousAt,
        Filter.eventually_of_mem hVn fun r hr => hφ.mapsTo hr⟩
    exact ht.eventually hmax
  obtain ⟨-, v, hv⟩ := hS.2 V φ hφ q hq hloc.fderiv_eq_zero
  have hc : ContDiffAt ℝ ∞ (fun r => (φ r).2) q :=
    contDiff_snd.contDiffAt.comp q (hφ.contDiffOn.contDiffAt hVn)
  exact absurd (fderiv_fderiv_nonpos_of_isLocalMax hc hloc v) (not_le.2 hv)

/-- A smooth bump that vanishes outside `(3 / 8, 5 / 8)` and takes the value `1` at `1 / 2`. -/
noncomputable def dipBump (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * t - 3) * Real.smoothTransition (5 - 8 * t)

theorem contDiff_dipBump : ContDiff ℝ ∞ dipBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem dipBump_eq_zero {t : ℝ} (ht : t ≤ 3 / 8 ∨ 5 / 8 ≤ t) : dipBump t = 0 := by
  rcases ht with ht | ht
  · rw [dipBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [dipBump, Real.smoothTransition.zero_of_nonpos (x := 5 - 8 * t) (by linarith), mul_zero]

theorem dipBump_half : dipBump (1 / 2) = 1 := by
  rw [dipBump, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

theorem dipBump_mem (t : ℝ) : dipBump t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The displacement of a point in the third direction. -/
noncomputable def lift (x₀ t : ℝ) : ℝ := dipBump t * (1 + x₀) / 2

/-- The diffeomorphism that lifts a point by `lift` and then lowers the time by `l` times the
square of the third coordinate. -/
noncomputable def dipMap (l : ℝ) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun p := (!₂[p.1 0, p.1 1, p.1 2 + lift (p.1 0) p.2],
    p.2 - l * (p.1 2 + lift (p.1 0) p.2) ^ 2)
  invFun p := (!₂[p.1 0, p.1 1, p.1 2 - lift (p.1 0) (p.2 + l * p.1 2 ^ 2)],
    p.2 + l * p.1 2 ^ 2)
  left_inv p := by
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i <;> simp
  right_inv p := by
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := by
    refine contMDiff_iff_contDiff.2 (ContDiff.prodMk ?_ ?_)
    · refine (contDiff_piLp 2).2 fun i => ?_
      fin_cases i <;> simp [lift]
      · fun_prop
      · fun_prop
      · have := contDiff_dipBump
        fun_prop
    · have := contDiff_dipBump
      simp only [lift]
      fun_prop
  contMDiff_invFun := by
    refine contMDiff_iff_contDiff.2 (ContDiff.prodMk ?_ ?_)
    · refine (contDiff_piLp 2).2 fun i => ?_
      fin_cases i <;> simp [lift]
      · fun_prop
      · fun_prop
      · have := contDiff_dipBump
        fun_prop
    · fun_prop

theorem dipMap_apply (l : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    dipMap l p = (!₂[p.1 0, p.1 1, p.1 2 + lift (p.1 0) p.2],
      p.2 - l * (p.1 2 + lift (p.1 0) p.2) ^ 2) := rfl

theorem dipMap_symm_apply (l : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (dipMap l).symm p = (!₂[p.1 0, p.1 1, p.1 2 - lift (p.1 0) (p.2 + l * p.1 2 ^ 2)],
      p.2 + l * p.1 2 ^ 2) := rfl

/-- On the cylinder over the unit circle the time drops by at most `l`, and only at middle
heights. -/
theorem dipMap_cylinder {l : ℝ} (hl : 0 ≤ l) {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p.1 ∈ unknot.carrier) :
    ((p.2 ≤ 3 / 8 ∨ 5 / 8 ≤ p.2) → dipMap l p = p) ∧
      (dipMap l p).2 ≤ p.2 ∧ p.2 - l * dipBump p.2 ^ 2 ≤ (dipMap l p).2 := by
  obtain ⟨h01, h2⟩ := mem_carrier_unknot_iff.1 hp
  have hy : ((dipMap l p).1 2) = lift (p.1 0) p.2 := by simp [dipMap_apply, h2]
  refine ⟨fun ht => ?_, ?_, ?_⟩
  · rw [dipMap_apply, lift, dipBump_eq_zero ht]
    refine Prod.ext ?_ (by simp [h2])
    ext i
    fin_cases i <;> simp
  · rw [dipMap_apply]
    simp only [h2, zero_add]
    nlinarith [mul_nonneg hl (sq_nonneg (lift (p.1 0) p.2))]
  · rw [dipMap_apply]
    simp only [h2, zero_add, lift]
    have hb := (dipBump_mem p.2).1
    have h0 : -1 ≤ p.1 0 ∧ p.1 0 ≤ 1 := abs_le.1 (by
      rw [← sq_le_one_iff_abs_le_one]
      nlinarith [sq_nonneg (p.1 1)])
    have hk : dipBump p.2 * (1 + p.1 0) / 2 ≤ dipBump p.2 := by nlinarith
    have hk0 : 0 ≤ dipBump p.2 * (1 + p.1 0) / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hk 2) hl]

/-- Near the ends the image of the cylinder is the cylinder. -/
theorem mem_image_dipMap_iff {l : ℝ} (hl : l ∈ Icc (0 : ℝ) (1 / 4)) {t : ℝ}
    (ht : t < 1 / 20 ∨ 19 / 20 < t) (x : EuclideanSpace ℝ (Fin 3)) :
    (x, t) ∈ dipMap l '' (LinkCobordism.cylinder unknot).carrier ↔ x ∈ unknot.carrier := by
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨h₁, h₂, h₃⟩ := dipMap_cylinder hl.1 hp
    have ht2 : (dipMap l p).2 = t := congrArg Prod.snd he
    have hb : dipBump p.2 ^ 2 ≤ 1 := pow_le_one₀ (dipBump_mem _).1 (dipBump_mem _).2
    have hmul : l * dipBump p.2 ^ 2 ≤ 1 / 4 := by nlinarith [hl.1, hl.2, sq_nonneg (dipBump p.2)]
    have hout : p.2 ≤ 3 / 8 ∨ 5 / 8 ≤ p.2 := by
      rcases ht with ht | ht
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [h₁ hout] at he
    have hx : p.1 = x := congrArg Prod.fst he
    exact hx ▸ hp
  · intro hx
    refine ⟨(x, t), hx, (dipMap_cylinder hl.1 (p := (x, t)) hx).1 ?_⟩
    rcases ht with ht | ht
    · exact Or.inl (show t ≤ 3 / 8 by linarith)
    · exact Or.inr (show 5 / 8 ≤ t by linarith)

/-- The pair of forms of the cylinder, carried along by `dipMap`. -/
noncomputable def dipCoframe (l : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  (((LinkCobordism.cylinder unknot).coframe ((dipMap l).symm p)).1.comp
      (fderiv ℝ (dipMap l).symm p),
    ((LinkCobordism.cylinder unknot).coframe ((dipMap l).symm p)).2.comp
      (fderiv ℝ (dipMap l).symm p))

theorem dipCoframe_end {l : ℝ} (hl : l ∈ Icc (0 : ℝ) (1 / 4)) {t : ℝ}
    (ht : t < 1 / 20 ∨ 19 / 20 < t) (i : Fin 1) (s : ℝ) :
    dipCoframe l (unknot i s, t) = collarCoframe (deriv (unknot i) s) := by
  have hx : unknot i s ∈ unknot.carrier := mem_iUnion.2 ⟨i, s, rfl⟩
  have h2 : (unknot i s) 2 = 0 := (mem_carrier_unknot_iff.1 hx).2
  have hfix : dipMap l (unknot i s, t) = (unknot i s, t) :=
    (dipMap_cylinder hl.1 (p := (unknot i s, t)) hx).1 (by
      rcases ht with ht | ht
      · exact Or.inl (show t ≤ 3 / 8 by linarith)
      · exact Or.inr (show 5 / 8 ≤ t by linarith))
  have hsymm : (dipMap l).symm (unknot i s, t) = (unknot i s, t) := by
    conv_lhs => rw [← hfix, Diffeomorph.symm_apply_apply]
  have hev : ((dipMap l).symm : EuclideanSpace ℝ (Fin 3) × ℝ → _) =ᶠ[𝓝 (unknot i s, t)]
      fun p => (p.1, p.2 + l * p.1 2 ^ 2) := by
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.2 + l * p.1 2 ^ 2 := by
      fun_prop
    have hmem : (unknot i s, t).2 + l * (unknot i s, t).1 2 ^ 2 ∈
        Iio (3 / 8 : ℝ) ∪ Ioi (5 / 8) := by
      simp only [h2]
      rcases ht with ht | ht
      · exact Or.inl (show t + l * (0 : ℝ) ^ 2 < 3 / 8 by linarith)
      · exact Or.inr (show 5 / 8 < t + l * (0 : ℝ) ^ 2 by linarith)
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      ((isOpen_Iio.union isOpen_Ioi).mem_nhds hmem)] with p hp
    rw [dipMap_symm_apply, lift, dipBump_eq_zero (hp.imp le_of_lt le_of_lt)]
    refine Prod.ext ?_ rfl
    ext j
    fin_cases j <;> simp
  have hd : fderiv ℝ (dipMap l).symm (unknot i s, t) = ContinuousLinearMap.id ℝ _ := by
    rw [hev.fderiv_eq]
    have h3 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 2)
        ((EuclideanSpace.proj (2 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) (unknot i s, t) :=
      ((EuclideanSpace.proj (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt
    have h : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, p.2 + l * p.1 2 ^ 2))
        _ (unknot i s, t) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add ((h3.pow 2).const_mul l))
    rw [h.fderiv]
    ext v <;> simp [h2]
  rw [dipCoframe, hsymm, hd, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id]
  show collarCoframe (unknot.velocityAt (unknot i s)) = _
  rw [Link.velocityAt_apply]

theorem wedge_dipCoframe (l : ℝ) (p u w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    wedge (dipCoframe l (dipMap l p)) (fderiv ℝ (dipMap l) p u) (fderiv ℝ (dipMap l) p w) =
      wedge ((LinkCobordism.cylinder unknot).coframe p) u w := by
  have hs : Differentiable ℝ (dipMap l).symm :=
    ((dipMap l).symm.contMDiff_toFun.contDiff).differentiable (by simp)
  have hd : Differentiable ℝ (dipMap l) :=
    ((dipMap l).contMDiff_toFun.contDiff).differentiable (by simp)
  have hc : (fderiv ℝ (dipMap l).symm (dipMap l p)).comp (fderiv ℝ (dipMap l) p) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp p (hs _) (hd p),
      show ((dipMap l).symm ∘ dipMap l : _ → _) = id from
        funext (dipMap l).symm_apply_apply, fderiv_id]
  have hv : ∀ v, fderiv ℝ (dipMap l).symm (dipMap l p) (fderiv ℝ (dipMap l) p v) = v :=
    fun v => DFunLike.congr_fun hc v
  simp only [wedge, dipCoframe, ContinuousLinearMap.comp_apply, Diffeomorph.symm_apply_apply, hv]

theorem preimage_slab_dipMap {l : ℝ} (hl : l ∈ Icc (0 : ℝ) (1 / 4))
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.1 ∈ unknot.carrier) :
    (0 ≤ p.2 ∧ p.2 ≤ 1) ↔ 0 ≤ (dipMap l p).2 ∧ (dipMap l p).2 ≤ 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := dipMap_cylinder hl.1 hp
  have hb : dipBump p.2 ^ 2 ≤ 1 := pow_le_one₀ (dipBump_mem _).1 (dipBump_mem _).2
  have hmul : l * dipBump p.2 ^ 2 ≤ 1 / 4 := by nlinarith [hl.1, hl.2, sq_nonneg (dipBump p.2)]
  by_cases h : p.2 ≤ 3 / 8 ∨ 5 / 8 ≤ p.2
  · rw [h₁ h]
  · push Not at h
    exact iff_of_true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- The cylinder over the unit circle, pushed down in the time near one point of the circle. -/
noncomputable def dippedCylinder (l : Icc (0 : ℝ) (1 / 4)) : LinkCobordism unknot unknot where
  carrier := dipMap l '' (LinkCobordism.cylinder unknot).carrier
  coframe := dipCoframe l
  exists_chart' := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hch, q, hq, hφq⟩ := (LinkCobordism.cylinder unknot).exists_chart' p hp
    refine ⟨V, dipMap l ∘ φ, ?_, q, hq, congrArg (dipMap l) hφq⟩
    refine hch.comp_homeomorph (dipMap l).toHomeomorph
      (dipMap l).contMDiff_toFun.contDiff fun r hr => ?_
    show 0 < wedge (dipCoframe l (dipMap l (φ r))) (fderiv ℝ (dipMap l) _ _)
      (fderiv ℝ (dipMap l) _ _)
    rw [wedge_dipCoframe]
    exact hch.wedge_pos hr
  isCompact' := by
    have h : dipMap l '' (LinkCobordism.cylinder unknot).carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        dipMap l '' ((LinkCobordism.cylinder unknot).carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
      ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        exact ⟨p, ⟨hp, (preimage_slab_dipMap l.2 hp).2 hq⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, (preimage_slab_dipMap l.2 hp).1 hp2⟩
    rw [h]
    exact (LinkCobordism.cylinder unknot).isCompact'.image (dipMap l).continuous
  bottom' := ⟨1 / 20, by norm_num, fun t ht =>
    ⟨mem_image_dipMap_iff l.2 (Or.inl ht), dipCoframe_end l.2 (Or.inl ht)⟩⟩
  top' := ⟨1 / 20, by norm_num, fun t ht =>
    have ht' : t < 1 / 20 ∨ 19 / 20 < t := Or.inr (by linarith)
    ⟨mem_image_dipMap_iff l.2 ht', dipCoframe_end l.2 ht'⟩⟩

theorem surface_dippedCylinder (l : Icc (0 : ℝ) (1 / 4)) :
    (dippedCylinder l).surface = dipMap l '' (LinkCobordism.cylinder unknot).surface := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    exact ⟨p, ⟨hp, (preimage_slab_dipMap l.2 hp).2 hq⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, (preimage_slab_dipMap l.2 hp).1 hp2⟩

/-- The derivative of `dipBump` squared. -/
noncomputable def slope (t : ℝ) : ℝ := deriv (fun s => dipBump s ^ 2) t

theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  (contDiff_dipBump.pow 2).deriv'

/-- A regular value of `slope` between `4` and `6`. -/
theorem exists_regular_slope :
    ∃ c ∈ Ioo (4 : ℝ) 6, ∀ t, slope t = c → deriv slope t ≠ 0 := by
  have hnull : volume (slope '' {t | deriv slope t = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun t => fderiv ℝ slope t) (fun t _ => ((contDiff_slope.differentiable
        (by simp)) t).hasFDerivAt.hasFDerivWithinAt) fun t ht => ?_
    have : fderiv ℝ slope t = 0 := by
      ext
      simpa using ht
    simp [this, ContinuousLinearMap.det]
  by_contra! h
  have hsub : Ioo (4 : ℝ) 6 ⊆ slope '' {t | deriv slope t = 0} := fun c hc =>
    let ⟨t, h₁, h₂⟩ := h c hc
    ⟨t, h₂, h₁⟩
  have := measure_mono_null hsub hnull
  rw [Real.volume_Ioo] at this
  norm_num at this

/-- The time along a parametrization of the dipped cylinder, by the two coordinates of the circle
and the height before the dip. -/
theorem dipped_coords {l : ℝ} {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ dipMap l '' (LinkCobordism.cylinder unknot).carrier) :
    p.1 0 ^ 2 + p.1 1 ^ 2 = 1 ∧
      p.2 = (p.2 + l * p.1 2 ^ 2) -
        l * (dipBump (p.2 + l * p.1 2 ^ 2) * (1 + p.1 0) / 2) ^ 2 ∧
      p.1 2 = lift (p.1 0) (p.2 + l * p.1 2 ^ 2) := by
  obtain ⟨y, hy, rfl⟩ := hp
  obtain ⟨h01, h2⟩ := mem_carrier_unknot_iff.1 (show y.1 ∈ unknot.carrier from hy)
  simp [dipMap_apply, h2, lift, h01]

/-- At a point where `F ∘ a` is critical and `b` vanishes, the second derivative of
`F ∘ a + w b²` is `F'' da² + 2 w db²`. -/
theorem fderiv_fderiv_of_eventuallyEq_comp_add_sq {a b w g : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    {q : ℝ × ℝ} (hF : ContDiff ℝ ∞ F) (ha : ContDiffAt ℝ 2 a q) (hb : ContDiffAt ℝ 2 b q)
    (hw : ContDiffAt ℝ 2 w q) (hF0 : deriv F (a q) = 0) (hb0 : b q = 0)
    (hg : g =ᶠ[𝓝 q] fun r => F (a r) + w r * b r ^ 2) (v v' : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ g) q v v' =
      deriv (deriv F) (a q) * (fderiv ℝ a q v * fderiv ℝ a q v') +
        2 * w q * (fderiv ℝ b q v * fderiv ℝ b q v') := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hF' : ContDiff ℝ ∞ (deriv F) := hF.deriv'
  have h1 : fderiv ℝ g =ᶠ[𝓝 q] fun r =>
      deriv F (a r) • fderiv ℝ a r + fderiv ℝ (fun s => w s * b s ^ 2) r := by
    filter_upwards [hg.eventuallyEq_nhds, ha.eventually (by simp), hb.eventually (by simp),
      hw.eventually (by simp)] with r hr hra hrb hrw
    rw [hr.fderiv_eq]
    exact (((hFd _).hasDerivAt.comp_hasFDerivAt r
      (hra.differentiableAt (by simp)).hasFDerivAt).add
      ((hrw.differentiableAt (by simp)).mul
        ((hrb.differentiableAt (by simp)).pow 2)).hasFDerivAt).fderiv
  have h2 : HasFDerivAt (fun r => deriv F (a r) • fderiv ℝ a r)
      (deriv F (a q) • fderiv ℝ (fderiv ℝ a) q +
        (deriv (deriv F) (a q) • fderiv ℝ a q).smulRight (fderiv ℝ a q)) q :=
    (((hF'.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt q
      (ha.differentiableAt (by simp)).hasFDerivAt).smul
      ((ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt
      (fun r => deriv F (a r) • fderiv ℝ a r + fderiv ℝ (fun s => w s * b s ^ 2) r) _ q :=
    h2.add (hasFDerivAt_fderiv_mul_sq hb hw hb0)
  rw [h1.fderiv_eq, h3.fderiv, hF0]
  simp [mul_assoc]

/-- The time on the dipped cylinder where it is highest on the circle, as a function of the
height before the dip. -/
noncomputable def dipProfile (l t : ℝ) : ℝ := t - l * dipBump t ^ 2

theorem contDiff_dipProfile (l : ℝ) : ContDiff ℝ ∞ (dipProfile l) :=
  contDiff_id.sub (contDiff_const.mul (contDiff_dipBump.pow 2))

theorem deriv_dipProfile (l : ℝ) : deriv (dipProfile l) = fun t => 1 - l * slope t :=
  funext fun t => ((hasDerivAt_id t).sub
    ((((contDiff_dipBump.pow 2).differentiable (by simp)) t).hasDerivAt.const_mul l)).deriv

theorem deriv_deriv_dipProfile (l t : ℝ) :
    deriv (deriv (dipProfile l)) t = -(l * deriv slope t) := by
  rw [deriv_dipProfile]
  exact ((((contDiff_slope.differentiable (by simp)) t).hasDerivAt.const_mul l).const_sub 1).deriv

theorem slope_eq_zero_of_dipBump_eq_zero {t : ℝ} (ht : dipBump t = 0) : slope t = 0 := by
  have h : HasDerivAt (fun s => dipBump s ^ 2) ((2 : ℕ) * dipBump t ^ (2 - 1) * deriv dipBump t) t :=
    ((contDiff_dipBump.differentiable (by simp)) t).hasDerivAt.pow 2
  rw [slope, h.deriv, ht]
  simp

/-- Where the slope of the dip takes only regular values `1 / l`, the dipped cylinder has a
ribbon height. -/
theorem dippedCylinder_hasRibbonHeight {l : Icc (0 : ℝ) (1 / 4)}
    (hreg : ∀ t, (l : ℝ) * slope t = 1 → deriv slope t ≠ 0) :
    (dippedCylinder l).HasRibbonHeight := by
  intro V φ hφ q hq hcrit
  obtain ⟨hc, ht⟩ := hφ.contDiffAt_coords hq
  let S : ℝ × ℝ → ℝ := fun r => (φ r).2 + (l : ℝ) * (φ r).1 2 ^ 2
  have hS : ContDiffAt ℝ 2 S q := ht.add (contDiffAt_const.mul ((hc 2).pow 2))
  have hmem : ∀ᶠ r in 𝓝 q, φ r ∈ dipMap l '' (LinkCobordism.cylinder unknot).carrier :=
    Filter.eventually_of_mem (hφ.isOpen.mem_nhds hq) fun r hr => hφ.mapsTo hr
  have dS := (hS.differentiableAt (by simp)).hasFDerivAt
  have d0 := ((hc 0).differentiableAt (by simp)).hasFDerivAt
  have d1 := ((hc 1).differentiableAt (by simp)).hasFDerivAt
  have d2 := ((hc 2).differentiableAt (by simp)).hasFDerivAt
  have dT := (ht.differentiableAt (by simp)).hasFDerivAt
  have dφ := (hφ.differentiableAt hq).hasFDerivAt
  have hi : ∀ (i : Fin 3) v, fderiv ℝ (fun r => (φ r).1 i) q v = (fderiv ℝ φ q v).1 i := by
    intro i v
    have h1 : HasFDerivAt (fun r => (φ r).1 i) (((EuclideanSpace.proj i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).comp (fderiv ℝ φ q)) q :=
      ((EuclideanSpace.proj i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp q dφ
    rw [h1.fderiv]
    rfl
  -- the three relations between the differentials
  have hcircle : ∀ v, (φ q).1 0 * fderiv ℝ (fun r => (φ r).1 0) q v +
      (φ q).1 1 * fderiv ℝ (fun r => (φ r).1 1) q v = 0 := by
    intro v
    have h := ((d0.pow 2).add (d1.pow 2)).unique
      ((hasFDerivAt_const (1 : ℝ) q).congr_of_eventuallyEq
        (hmem.mono fun r hr => (dipped_coords hr).1))
    have := DFunLike.congr_fun h v
    simp at this
    linarith
  have hrank : ∀ v, fderiv ℝ S q v = 0 → fderiv ℝ (fun r => (φ r).1 0) q v = 0 →
      fderiv ℝ (fun r => (φ r).1 1) q v = 0 → v = 0 := by
    intro v vS v0 v1
    have hk : ContDiff ℝ ∞ fun z : ℝ × ℝ => lift z.1 z.2 := by
      have := contDiff_dipBump
      simp only [lift]
      fun_prop
    have h := d2.unique ((((hk.differentiable (by simp)) _).hasFDerivAt.comp
      (f := fun r => ((φ r).1 0, S r)) q (d0.prodMk dS)).congr_of_eventuallyEq
        (hmem.mono fun r hr => (dipped_coords hr).2.2))
    have v2 : fderiv ℝ (fun r => (φ r).1 2) q v = 0 := by
      rw [h]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, v0, vS]
      exact map_zero _
    refine hφ.injective_fderiv hq ?_
    rw [map_zero]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · exact (hi 0 v).symm.trans v0
      · exact (hi 1 v).symm.trans v1
      · exact (hi 2 v).symm.trans v2
    · have h' : HasFDerivAt (fun r => (φ r).2)
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ φ q)) q :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q dφ
      rw [h'.fderiv] at hcrit
      exact DFunLike.congr_fun hcrit v
  set X := (φ q).1 0 with hXdef
  set Y := (φ q).1 1 with hYdef
  obtain ⟨hcirc, -, -⟩ := dipped_coords hmem.self_of_nhds
  rw [← hXdef, ← hYdef] at hcirc
  have hsurj : ∀ y : ℝ × ℝ, ∃ v, fderiv ℝ S q v = y.1 ∧
      X * fderiv ℝ (fun r => (φ r).1 1) q v - Y * fderiv ℝ (fun r => (φ r).1 0) q v = y.2 := by
    let A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (fderiv ℝ S q).prod
      (X • fderiv ℝ (fun r => (φ r).1 1) q - Y • fderiv ℝ (fun r => (φ r).1 0) q)
    have hinj : Function.Injective (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv1 : fderiv ℝ S q v = 0 := congrArg Prod.fst hv
      have hv2 : X * fderiv ℝ (fun r => (φ r).1 1) q v -
          Y * fderiv ℝ (fun r => (φ r).1 0) q v = 0 := congrArg Prod.snd hv
      have hc' := hcircle v
      refine hrank v hv1 ?_ ?_
      · linear_combination (-(fderiv ℝ (fun r => (φ r).1 0) q v)) * hcirc + X * hc' - Y * hv2
      · linear_combination (-(fderiv ℝ (fun r => (φ r).1 1) q v)) * hcirc + Y * hc' + X * hv2
    intro y
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hinj y
    exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
  have hW : HasDerivAt (fun s => dipBump s ^ 2) (slope (S q)) (S q) :=
    (((contDiff_dipBump.pow 2).differentiable (by simp)) _).hasDerivAt
  have hT : (fun r => (φ r).2) =ᶠ[𝓝 q]
      fun r => S r - (l : ℝ) * (dipBump (S r) ^ 2 * ((1 + (φ r).1 0) * (1 / 2)) ^ 2) :=
    hmem.mono fun r hr => by
      have := (dipped_coords hr).2.1
      simp only [S]
      linear_combination this
  have hD := dT.unique ((dS.sub (((HasDerivAt.comp_hasFDerivAt q hW dS).mul
    (((d0.const_add 1).mul_const (1 / 2 : ℝ)).pow 2)).const_mul (l : ℝ))).congr_of_eventuallyEq hT)
  rw [hcrit] at hD
  have key : ∀ y : ℝ × ℝ, y.1 * (1 - l * slope (S q) * ((1 + X) / 2) ^ 2) +
      y.2 * (Y * (l * dipBump (S q) ^ 2 * ((1 + X) / 2))) = 0 := by
    intro y
    obtain ⟨v, hv1, hv2⟩ := hsurj y
    have h := DFunLike.congr_fun hD v
    have hc' := hcircle v
    have hv0 : fderiv ℝ (fun r => (φ r).1 0) q v = -(Y * y.2) := by
      linear_combination (-(fderiv ℝ (fun r => (φ r).1 0) q v)) * hcirc + X * hc' - Y * hv2
    simp [hv1, hv0] at h
    linear_combination -h
  have k1 : 1 - l * slope (S q) * ((1 + X) / 2) ^ 2 = 0 := by simpa using key (1, 0)
  have k2 : Y * (l * dipBump (S q) ^ 2 * ((1 + X) / 2)) = 0 := by simpa using key (0, 1)
  have hl0 : (l : ℝ) ≠ 0 := fun h => by simp [h] at k1
  have hX1 : 1 + X ≠ 0 := fun h => by simp [h] at k1
  have hβ : dipBump (S q) ≠ 0 := fun h => by
    simp [slope_eq_zero_of_dipBump_eq_zero h] at k1
  have hY : Y = 0 := (mul_eq_zero.1 k2).resolve_right
    (mul_ne_zero (mul_ne_zero hl0 (pow_ne_zero 2 hβ)) (div_ne_zero hX1 two_ne_zero))
  have hX : X = 1 := by
    have : (X - 1) * (1 + X) = 0 := by rw [hY] at hcirc; linear_combination hcirc
    linarith [(mul_eq_zero.1 this).resolve_right hX1]
  have hls : (l : ℝ) * slope (S q) = 1 := by rw [hX] at k1; linarith
  -- the second derivative
  have hev : (fun r => (φ r).2) =ᶠ[𝓝 q] fun r => dipProfile l (S r) +
      ((l : ℝ) * dipBump (S r) ^ 2 * (3 + (φ r).1 0) / (4 * (1 + (φ r).1 0))) * (φ r).1 1 ^ 2 := by
    have hne : ∀ᶠ r in 𝓝 q, 1 + (φ r).1 0 ≠ 0 :=
      (continuousAt_const.add (hc 0).continuousAt).eventually_ne hX1
    filter_upwards [hmem, hne, hT] with r hr hr' hTr
    rw [hTr, dipProfile]
    field_simp
    linear_combination (-4 * (l : ℝ) * dipBump (S r) ^ 2 * (3 + (φ r).1 0)) * (dipped_coords hr).1
  have hwc : ContDiffAt ℝ 2
      (fun r => (l : ℝ) * dipBump (S r) ^ 2 * (3 + (φ r).1 0) / (4 * (1 + (φ r).1 0))) q :=
    ((contDiffAt_const.mul
      (((contDiff_dipBump.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp q hS).pow 2)).mul
        (contDiffAt_const.add (hc 0))).div (contDiffAt_const.mul (contDiffAt_const.add (hc 0)))
      (mul_ne_zero four_ne_zero hX1)
  have hhess := fderiv_fderiv_of_eventuallyEq_comp_add_sq (contDiff_dipProfile l) hS (hc 1) hwc
    (by rw [deriv_dipProfile]; linarith) hY hev
  have hval : ∀ v v', fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v' =
      -(l * deriv slope (S q)) * (fderiv ℝ S q v * fderiv ℝ S q v') +
        l * dipBump (S q) ^ 2 *
          (fderiv ℝ (fun r => (φ r).1 1) q v * fderiv ℝ (fun r => (φ r).1 1) q v') := by
    intro v v'
    rw [hhess v v', deriv_deriv_dipProfile, ← hXdef, hX]
    ring
  have hpos : 0 < (l : ℝ) * dipBump (S q) ^ 2 :=
    mul_pos (lt_of_le_of_ne l.2.1 hl0.symm) (sq_pos_of_ne_zero hβ)
  obtain ⟨e, he1, he2⟩ := hsurj (0, 1)
  obtain ⟨e', he1', he2'⟩ := hsurj (1, 0)
  simp only [hX, hY, one_mul, zero_mul, sub_zero] at he2 he2'
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, e, ?_⟩
  · have h := DFunLike.congr_fun hv e
    have h' := DFunLike.congr_fun hv e'
    rw [hval, he1, he2] at h
    rw [hval, he1', he2'] at h'
    simp [hβ, hl0, hreg _ hls] at h h'
    refine hrank v h' ?_ h
    have := hcircle v
    simpa [← hXdef, hX, ← hYdef, hY] using this
  · rw [hval, he1, he2]
    simpa using hpos

/-- A cobordism whose surface is the image of that of a concordance, the two ends going to the
two ends, is a concordance. -/
theorem isConcordance_of_image {m₀ m₁ : ℕ}
    {K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
    {K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
    {C : LinkCobordism L₀ L₁} {C' : LinkCobordism K₀ K₁}
    (h : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hC : C.IsConcordance) (hs : C'.surface = h '' C.surface)
    (hend : (∀ p ∈ C.surface, p.2 = 0 ∨ p.2 = 1 → (h p).2 = p.2) ∨
      ∀ p ∈ C.surface, p.2 = 0 ∨ p.2 = 1 → (h p).2 = 1 - p.2) :
    C'.IsConcordance := by
  intro q hq
  rw [hs] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨⟨e⟩, ⟨a, ha, ha0⟩, b, hb, hb1⟩ := hC p hp
  have hc : connectedComponentIn C'.surface (h p) = h '' connectedComponentIn C.surface p := by
    rw [hs]
    exact (Homeomorph.image_connectedComponentIn _ hp).symm
  rw [hc]
  refine ⟨⟨((h.image _).symm).trans e⟩, ?_⟩
  have ha' := connectedComponentIn_subset _ _ ha
  have hb' := connectedComponentIn_subset _ _ hb
  rcases hend with hend | hend
  · exact ⟨⟨h a, ⟨a, ha, rfl⟩, (hend a ha' (Or.inl ha0)).trans ha0⟩,
      h b, ⟨b, hb, rfl⟩, (hend b hb' (Or.inr hb1)).trans hb1⟩
  · exact ⟨⟨h b, ⟨b, hb, rfl⟩, by rw [hend b hb' (Or.inr hb1), hb1, sub_self]⟩,
      h a, ⟨a, ha, rfl⟩, by rw [hend a ha' (Or.inl ha0), ha0, sub_zero]⟩

theorem dippedCylinder_isConcordance (l : Icc (0 : ℝ) (1 / 4)) :
    (dippedCylinder l).IsConcordance := by
  refine isConcordance_of_image (dipMap l).toHomeomorph (cylinder_isConcordance unknot)
    (surface_dippedCylinder l) (Or.inl fun p hp h => ?_)
  show (dipMap l p).2 = p.2
  rw [(dipMap_cylinder l.2.1 (p := p) hp.1).1 ?_]
  rcases h with h | h <;> rw [h] <;> norm_num

/-- If the dip is deeper than `1 / 8` the dipped cylinder has a local minimum of the time. -/
theorem exists_isLocalMinOn_dippedCylinder {l : Icc (0 : ℝ) (1 / 4)} (hl : 1 / 8 < (l : ℝ)) :
    ∃ p ∈ (dippedCylinder l).surface, 0 < p.2 ∧ p.2 < 1 ∧
      IsLocalMinOn Prod.snd (dippedCylinder l).carrier p := by
  obtain ⟨s, hs, hsmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (show (3 / 8 : ℝ) ≤ 5 / 8 by norm_num))
    (contDiff_dipProfile l).continuous.continuousOn
  have hhalf : dipProfile l s ≤ 1 / 2 - l := by
    have h : dipProfile l s ≤ dipProfile l (1 / 2) :=
      hsmin (show (1 / 2 : ℝ) ∈ Icc (3 / 8) (5 / 8) by constructor <;> norm_num)
    have e : dipProfile l (1 / 2) = 1 / 2 - l := by rw [dipProfile, dipBump_half]; ring
    linarith
  have hs0 : 3 / 8 < s := by
    refine lt_of_le_of_ne hs.1 fun h => ?_
    rw [← h, dipProfile, dipBump_eq_zero (Or.inl le_rfl)] at hhalf
    linarith
  have hs1 : s < 5 / 8 := by
    refine lt_of_le_of_ne hs.2 fun h => ?_
    rw [h, dipProfile, dipBump_eq_zero (Or.inr le_rfl)] at hhalf
    linarith
  have hx : unknot 0 0 ∈ unknot.carrier := mem_iUnion.2 ⟨0, 0, rfl⟩
  have hx0 : (unknot 0 0) 0 = 1 := by simp [unknot, Link.ofContDiff, unknotCurve]
  have htime : (dipMap l (unknot 0 0, s)).2 = dipProfile l s := by
    simp only [dipMap_apply, lift, dipProfile, hx0, (mem_carrier_unknot_iff.1 hx).2]
    ring
  have hmem : dipMap l (unknot 0 0, s) ∈ (dippedCylinder l).surface := by
    rw [surface_dippedCylinder]
    exact ⟨_, ⟨hx, by show 0 ≤ s; linarith, by show s ≤ 1; linarith⟩, rfl⟩
  have hb : (l : ℝ) * dipBump s ^ 2 ≤ 1 / 4 :=
    (mul_le_of_le_one_right l.2.1 (pow_le_one₀ (dipBump_mem s).1 (dipBump_mem s).2)).trans l.2.2
  refine ⟨dipMap l (unknot 0 0, s), hmem, ?_, ?_, ?_⟩
  · rw [htime, dipProfile]; linarith
  · rw [htime]; linarith
  · have hU : IsOpen {q | ((dipMap l).symm q).2 ∈ Ioo (3 / 8 : ℝ) (5 / 8)} :=
      isOpen_Ioo.preimage (continuous_snd.comp (dipMap l).symm.continuous)
    have hin : dipMap l (unknot 0 0, s) ∈
        {q | ((dipMap l).symm q).2 ∈ Ioo (3 / 8 : ℝ) (5 / 8)} := by
      rw [mem_ofPred_eq, Diffeomorph.symm_apply_apply]
      exact ⟨hs0, hs1⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hU.mem_nhds hin)] with q hq hqU
    obtain ⟨p, hp, rfl⟩ := hq
    rw [Diffeomorph.symm_apply_apply] at hqU
    rw [htime]
    exact (show dipProfile l s ≤ dipProfile l p.2 from hsmin (Ioo_subset_Icc_self hqU)).trans
      (dipMap_cylinder l.2.1 hp).2.2

/-- Example. There is a ribbon concordance of the round unknot to itself with a birth: its time
has a local minimum in the open slab.  The reverse is again a concordance and is not ribbon. -/
theorem exists_isRibbonConcordance_isLocalMinOn :
    ∃ C : LinkCobordism unknot unknot, C.IsRibbonConcordance ∧
      (∃ p ∈ C.surface, 0 < p.2 ∧ p.2 < 1 ∧ IsLocalMinOn Prod.snd C.carrier p) ∧
      C.reverse.IsConcordance ∧
      (∃ p ∈ C.reverse.surface, 0 < p.2 ∧ p.2 < 1 ∧
        IsLocalMaxOn Prod.snd C.reverse.carrier p) ∧
      ¬ C.reverse.IsRibbonConcordance := by
  obtain ⟨c, hc, hreg⟩ := exists_regular_slope
  have hc0 : 0 < c := by linarith [hc.1]
  let l : Icc (0 : ℝ) (1 / 4) :=
    ⟨c⁻¹, inv_nonneg.2 hc0.le, by rw [one_div]; exact inv_anti₀ four_pos hc.1.le⟩
  have hl : 1 / 8 < (l : ℝ) := by
    rw [one_div]
    exact inv_strictAnti₀ hc0 (by linarith [hc.2])
  have hreg' : ∀ t, (l : ℝ) * slope t = 1 → deriv slope t ≠ 0 := fun t ht =>
    hreg t (by
      rw [show (l : ℝ) = c⁻¹ from rfl, inv_mul_eq_iff_eq_mul₀ hc0.ne', mul_one] at ht
      exact ht)
  obtain ⟨p, hp, h0, h1, hmin⟩ := exists_isLocalMinOn_dippedCylinder hl
  have hrev : (dippedCylinder l).reverse.IsConcordance :=
    isConcordance_of_image timeFlip (dippedCylinder_isConcordance l)
      (LinkCobordism.reverse_surface _) (Or.inr fun q _ _ => by rw [timeFlip_apply])
  have hmem : timeFlip p ∈ (dippedCylinder l).reverse.surface := by
    rw [LinkCobordism.reverse_surface]
    exact ⟨p, hp, rfl⟩
  have hmax : IsLocalMaxOn Prod.snd (dippedCylinder l).reverse.carrier (timeFlip p) := by
    have ht : Filter.Tendsto timeFlip (𝓝[(dippedCylinder l).reverse.carrier] (timeFlip p))
        (𝓝[(dippedCylinder l).carrier] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := timeFlip.continuous.tendsto (timeFlip p)
        rw [timeFlip_timeFlip] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        rw [timeFlip_apply]
        exact hq
    filter_upwards [ht.eventually hmin] with q hq
    simp only [timeFlip_apply] at hq ⊢
    linarith
  exact ⟨dippedCylinder l,
    ⟨dippedCylinder_isConcordance l, dippedCylinder_hasRibbonHeight hreg'⟩,
    ⟨p, hp, h0, h1, hmin⟩, hrev,
    ⟨timeFlip p, hmem, by rw [timeFlip_apply]; linarith, by rw [timeFlip_apply]; linarith, hmax⟩,
    fun h => not_isLocalMaxOn_of_isRibbonConcordance h hmem.1 hmax⟩

/-- Non-example. There is a concordance with a local maximum of the time, and it is not ribbon. -/
theorem exists_isConcordance_not_isRibbonConcordance :
    ∃ C : LinkCobordism unknot unknot, C.IsConcordance ∧
      (∃ p ∈ C.surface, 0 < p.2 ∧ p.2 < 1 ∧ IsLocalMaxOn Prod.snd C.carrier p) ∧
      ¬ C.IsRibbonConcordance :=
  let ⟨C, _, _, h⟩ := exists_isRibbonConcordance_isLocalMinOn
  ⟨C.reverse, h⟩

/-- The slope of the dip takes a greatest value, at least `4`, at a point where it is stationary. -/
theorem exists_max_slope : ∃ t₀, 4 ≤ slope t₀ ∧ deriv slope t₀ = 0 := by
  have hd : Differentiable ℝ fun s => dipBump s ^ 2 :=
    (contDiff_dipBump.pow 2).differentiable (by simp)
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (fun s => dipBump s ^ 2)
    (show (3 / 8 : ℝ) < 1 / 2 by norm_num) hd.continuous.continuousOn hd.differentiableOn
  have hc8 : slope c = 8 := by
    rw [slope, hce, dipBump_half, dipBump_eq_zero (Or.inl le_rfl)]
    norm_num
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (show (0 : ℝ) ≤ 1 by norm_num)) contDiff_slope.continuous.continuousOn
  have h8 : 8 ≤ slope t₀ := hc8 ▸ hmax (by constructor <;> linarith [hc.1, hc.2] : c ∈ Icc (0 : ℝ) 1)
  have hin : t₀ ∈ Ioo (0 : ℝ) 1 := by
    by_contra h
    have : dipBump t₀ = 0 := dipBump_eq_zero (by
      rcases not_and_or.1 h with h | h
      · exact Or.inl (by linarith [not_lt.1 h])
      · exact Or.inr (by linarith [not_lt.1 h]))
    linarith [slope_eq_zero_of_dipBump_eq_zero this]
  exact ⟨t₀, by linarith, (hmax.isLocalMax (Icc_mem_nhds hin.1 hin.2)).deriv_eq_zero⟩

/-- Non-example. At a depth of dip where a birth and a saddle cancel, the cylinder over the
unknot has a critical point of the time with degenerate second derivative, positive on some
vector: its height is not ribbon, though no point is a local maximum. -/
theorem exists_dippedCylinder_not_hasRibbonHeight :
    ∃ t₀, ∃ h : (slope t₀)⁻¹ ∈ Icc (0 : ℝ) (1 / 4), deriv slope t₀ = 0 ∧
      ¬ (dippedCylinder ⟨_, h⟩).HasRibbonHeight := by
  obtain ⟨t₀, h4, hd⟩ := exists_max_slope
  have hl : (slope t₀)⁻¹ ∈ Icc (0 : ℝ) (1 / 4) :=
    ⟨inv_nonneg.2 (by linarith), by rw [one_div]; exact inv_anti₀ four_pos h4⟩
  refine ⟨t₀, hl, hd, fun hR => ?_⟩
  set l : ℝ := (slope t₀)⁻¹ with hldef
  have hls : l * slope t₀ = 1 := inv_mul_cancel₀ (by linarith)
  have hx : unknot 0 0 ∈ unknot.carrier := mem_iUnion.2 ⟨0, 0, rfl⟩
  have hx0 : (unknot 0 0) 0 = 1 := by simp [unknot, Link.ofContDiff, unknotCurve]
  have hx1 : (unknot 0 0) 1 = 0 := by simp [unknot, Link.ofContDiff, unknotCurve]
  obtain ⟨V, φ, hφ, q, hq, hpq⟩ := (dippedCylinder ⟨l, hl⟩).exists_chart'
    (dipMap l (unknot 0 0, t₀)) ⟨(unknot 0 0, t₀), hx, rfl⟩
  obtain ⟨hc, ht⟩ := hφ.contDiffAt_coords hq
  let S : ℝ × ℝ → ℝ := fun r => (φ r).2 + l * (φ r).1 2 ^ 2
  have hS : ContDiffAt ℝ 2 S q := ht.add (contDiffAt_const.mul ((hc 2).pow 2))
  have hX : (φ q).1 0 = 1 := by simp [hpq, dipMap_apply, hx0]
  have hY : (φ q).1 1 = 0 := by simp [hpq, dipMap_apply, hx1]
  have hSq : S q = t₀ := by
    simp only [S, hpq, dipMap_apply]
    simp
  have hX1 : 1 + (φ q).1 0 ≠ 0 := by rw [hX]; norm_num
  have hmem : ∀ᶠ r in 𝓝 q, φ r ∈ dipMap l '' (LinkCobordism.cylinder unknot).carrier :=
    Filter.eventually_of_mem (hφ.isOpen.mem_nhds hq) fun r hr => hφ.mapsTo hr
  let w : ℝ × ℝ → ℝ := fun r => l * dipBump (S r) ^ 2 * (3 + (φ r).1 0) / (4 * (1 + (φ r).1 0))
  have hev : (fun r => (φ r).2) =ᶠ[𝓝 q]
      fun r => dipProfile l (S r) + w r * (φ r).1 1 ^ 2 := by
    have hne : ∀ᶠ r in 𝓝 q, 1 + (φ r).1 0 ≠ 0 :=
      (continuousAt_const.add (hc 0).continuousAt).eventually_ne hX1
    filter_upwards [hmem, hne] with r hr hr'
    have hT : (φ r).2 = S r - l * (dipBump (S r) * (1 + (φ r).1 0) / 2) ^ 2 :=
      (dipped_coords hr).2.1
    rw [hT, dipProfile]
    simp only [w]
    field_simp
    linear_combination (-4 * l * dipBump (S r) ^ 2 * (3 + (φ r).1 0)) * (dipped_coords hr).1
  have hwc : ContDiffAt ℝ 2 w q :=
    ((contDiffAt_const.mul
      (((contDiff_dipBump.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp q hS).pow 2)).mul
        (contDiffAt_const.add (hc 0))).div (contDiffAt_const.mul (contDiffAt_const.add (hc 0)))
      (mul_ne_zero four_ne_zero hX1)
  have hF0 : deriv (dipProfile l) (S q) = 0 := by
    simp only [deriv_dipProfile, hSq]
    linarith
  have hcrit : fderiv ℝ (fun r => (φ r).2) q = 0 := by
    have h := ((((contDiff_dipProfile l).differentiable (by simp) (S q)).hasDerivAt.comp_hasFDerivAt
      q (hS.differentiableAt (by simp)).hasFDerivAt).add
      ((hwc.differentiableAt (by simp)).hasFDerivAt.mul
        (((hc 1).differentiableAt (by simp)).hasFDerivAt.pow 2)))
    refine (h.congr_of_eventuallyEq hev).fderiv.trans ?_
    simp [hF0, hY]
  obtain ⟨hinj, -⟩ := hR V φ hφ q hq hcrit
  obtain ⟨v, hv0, hv⟩ : ∃ v : ℝ × ℝ, v ≠ 0 ∧ fderiv ℝ (fun r => (φ r).1 1) q v = 0 := by
    set f := fderiv ℝ (fun r => (φ r).1 1) q
    by_cases h0 : f (1, 0) = 0
    · exact ⟨(1, 0), by simp, h0⟩
    · refine ⟨f (0, 1) • ((1 : ℝ), (0 : ℝ)) - f (1, 0) • ((0 : ℝ), (1 : ℝ)), ?_, ?_⟩
      · intro h
        exact h0 (by simpa using congrArg Prod.snd h)
      · simp only [map_sub, map_smul, smul_eq_mul]
        ring
  refine hv0 (hinj (ContinuousLinearMap.ext fun v' => ?_))
  rw [fderiv_fderiv_of_eventuallyEq_comp_add_sq (contDiff_dipProfile l) hS (hc 1) hwc hF0 hY hev,
    deriv_deriv_dipProfile, hSq, hd, hv]
  simp

/-- Property. In a concordance every component of the first link is joined to the second one, so
a concordance from a nonempty link ends at a nonempty link, and conversely. -/
theorem isConcordance_empty_iff {C : LinkCobordism L₀ L₁} (hC : C.IsConcordance) :
    n₀ = 0 ↔ n₁ = 0 := by
  constructor
  · intro h0
    by_contra h1
    obtain ⟨ε, hε, h⟩ := C.top'
    let i : Fin n₁ := ⟨0, Nat.pos_of_ne_zero h1⟩
    obtain ⟨q, hq, hq0⟩ := (hC (L₁ i 0, 1)
      ⟨((h 1 (by linarith)).1 _).2 (mem_iUnion.2 ⟨i, 0, rfl⟩), by simp⟩).2.1
    obtain ⟨δ, hδ, hb⟩ := C.bottom'
    have hmem : (q.1, q.2) ∈ C.carrier := (connectedComponentIn_subset _ _ hq).1
    rw [hq0] at hmem
    obtain ⟨j, -⟩ := mem_iUnion.1 (((hb 0 hδ).1 _).1 hmem)
    exact (h0 ▸ j).elim0
  · intro h1
    by_contra h0
    obtain ⟨ε, hε, h⟩ := C.bottom'
    let i : Fin n₀ := ⟨0, Nat.pos_of_ne_zero h0⟩
    obtain ⟨q, hq, hq0⟩ := (hC (L₀ i 0, 0)
      ⟨((h 0 hε).1 _).2 (mem_iUnion.2 ⟨i, 0, rfl⟩), by simp⟩).2.2
    obtain ⟨δ, hδ, ht⟩ := C.top'
    have hmem : (q.1, q.2) ∈ C.carrier := (connectedComponentIn_subset _ _ hq).1
    rw [hq0] at hmem
    obtain ⟨j, -⟩ := mem_iUnion.1 (((ht 1 (by linarith)).1 _).1 hmem)
    exact (h1 ▸ j).elim0

/-- Non-example. A birth is not a concordance: its disc has no point at height `0`. -/
theorem not_isConcordance_cap : ¬ capCobordism.IsConcordance :=
  fun h => one_ne_zero ((isConcordance_empty_iff h).1 rfl)

/-- Non-example. A death is not a concordance: its disc has no point at height `1`. -/
theorem not_isConcordance_cup : ¬ cupCobordism.IsConcordance :=
  fun h => one_ne_zero ((isConcordance_empty_iff h).2 rfl)

/-- Non-example. A death followed by a birth is not a concordance from the round unknot to itself,
although both ends are the unknot: no component runs from one end to the other. -/
theorem not_isConcordance_cup_stack_cap : ¬ (cupCobordism.stack capCobordism).IsConcordance := by
  intro h
  set S := cupCobordism.stack capCobordism with hS
  have hb : (unknot 0 0, (0 : ℝ)) ∈ S.surface := by
    obtain ⟨ε, hε, hb⟩ := S.bottom'
    exact ⟨((hb 0 hε).1 _).2 (mem_iUnion.2 ⟨0, 0, rfl⟩), by simp⟩
  obtain ⟨-, -, q, hq, hq1⟩ := h _ hb
  obtain ⟨x, hx, hxt⟩ := (isPreconnected_connectedComponentIn.image _ continuous_snd.continuousOn
    ).Icc_subset ⟨_, mem_connectedComponentIn hb, rfl⟩ ⟨q, hq, hq1⟩
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
  rcases (connectedComponentIn_subset _ _ hx).1 with ⟨-, hc⟩ | ⟨-, hc⟩
  · rw [hxt] at hc
    norm_num at hc
    obtain ⟨ε, hε, ht⟩ := cupCobordism.top'
    exact notMem_carrier_of_fin_zero _ _ (((ht 1 (by linarith)).1 _).1 hc)
  · rw [hxt] at hc
    norm_num at hc
    obtain ⟨ε, hε, hb'⟩ := capCobordism.bottom'
    exact notMem_carrier_of_fin_zero _ _ (((hb' 0 hε).1 _).1 hc)

/-- A tangent vector at a critical point of the time on a surface of the hyperplane `x₂ = 0` is
zero when `dx₀` and `dx₁` vanish on it. -/
theorem eq_zero_of_coords {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (h : IsPositiveChart S c V φ)
    {q : ℝ × ℝ} (hq : q ∈ V) (hS : ∀ x ∈ S, x.1 2 = 0)
    (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) {v : ℝ × ℝ}
    (h0 : fderiv ℝ (fun r => (φ r).1 0) q v = 0) (h1 : fderiv ℝ (fun r => (φ r).1 1) q v = 0) :
    v = 0 := by
  have hsurj : Function.Surjective ((fderiv ℝ (fun r => (φ r).1 0) q).prod
      (fderiv ℝ (fun r => (φ r).1 1) q) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
    fun y => h.exists_apply_coords hq hS hcrit y
  exact (LinearMap.injective_iff_surjective.2 hsurj) ((Prod.ext h0 h1).trans (map_zero _).symm)

/-- Example. The birth of a circle has a ribbon height: at its only critical point the second
derivative of the time is positive definite, index `0`. -/
theorem cap_hasRibbonHeight : capCobordism.HasRibbonHeight := by
  intro V φ hφ q hq hcrit
  have hS : ∀ x ∈ capCobordism.carrier, x.1 2 = 0 := fun x hx => hx.1
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, ?_⟩
  · have h := DFunLike.congr_fun hv v
    rw [cap_critical_hessian hφ hq hcrit] at h
    have h0 : fderiv ℝ (fun r => (φ r).1 0) q v = 0 ∧ fderiv ℝ (fun r => (φ r).1 1) q v = 0 := by
      change _ = (0 : ℝ) at h
      constructor <;>
        nlinarith [mul_self_nonneg (fderiv ℝ (fun r => (φ r).1 0) q v),
          mul_self_nonneg (fderiv ℝ (fun r => (φ r).1 1) q v)]
    exact eq_zero_of_coords hφ hq hS hcrit h0.1 h0.2
  · obtain ⟨v, hv⟩ := hφ.exists_apply_coords hq hS hcrit (1, 0)
    simp only [Prod.mk.injEq] at hv
    refine ⟨v, ?_⟩
    rw [cap_critical_hessian hφ hq hcrit, hv.1, hv.2]
    norm_num

/-- Non-example. A cobordism with the points of the death of a circle has no ribbon height: at
its critical point the second derivative of the time is negative definite, index `2`. -/
theorem not_hasRibbonHeight_of_carrier_eq_cup (C : LinkCobordism L₀ L₁)
    (hC : C.carrier = cupCobordism.carrier) : ¬ C.HasRibbonHeight := by
  intro h
  have hp : ((0, 1 / 2) : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ cupCobordism.carrier := by
    refine (mem_image_capFlip_iff 0 (1 / 2)).2 ⟨by simp, ?_⟩
    rw [capProfile_of_le (by norm_num)]
    norm_num
  rw [← hC] at hp
  obtain ⟨V, φ, hφ, q, hq, hqp⟩ := C.exists_chart' _ hp
  have hφ' : IsPositiveChart cupCobordism.carrier C.coframe V φ := hC ▸ hφ
  have hcrit : fderiv ℝ (fun r => (φ r).2) q = 0 := by
    refine IsLocalMax.fderiv_eq_zero ?_
    filter_upwards [hφ.isOpen.mem_nhds hq] with r hr
    show (φ r).2 ≤ (φ q).2
    rw [hqp]
    by_contra hlt
    have hlt' : 1 / 2 < (φ r).2 := not_le.1 hlt
    have h1 := ((mem_image_capFlip_iff (φ r).1 (φ r).2).1 (hφ'.mapsTo hr)).2
    have h2 := capProfile_neg (show 1 - (φ r).2 < 1 / 2 by linarith)
    nlinarith [sq_nonneg ((φ r).1 0), sq_nonneg ((φ r).1 1)]
  obtain ⟨-, v, hv⟩ := h V φ hφ q hq hcrit
  rw [cup_critical_hessian hφ' hq hcrit] at hv
  nlinarith [mul_self_nonneg (fderiv ℝ (fun r => (φ r).1 0) q v),
    mul_self_nonneg (fderiv ℝ (fun r => (φ r).1 1) q v)]

/-- Non-example. The death of a circle has no ribbon height. -/
theorem not_hasRibbonHeight_cup : ¬ cupCobordism.HasRibbonHeight :=
  not_hasRibbonHeight_of_carrier_eq_cup _ rfl

/-- Non-example. The condition is not symmetric: the birth of a circle has a ribbon height and
its reverse has none. -/
theorem not_hasRibbonHeight_reverse_cap : ¬ capCobordism.reverse.HasRibbonHeight :=
  not_hasRibbonHeight_of_carrier_eq_cup _ (Set.ext fun p => (mem_image_capFlip_iff p.1 p.2).symm)

/-- Example. A saddle has a ribbon height: at its only critical point the second derivative of
the time is non-degenerate and takes both signs, index `1`. -/
theorem saddle_hasRibbonHeight : saddleCobordism.HasRibbonHeight := by
  intro V φ hφ q hq hcrit
  have hS : ∀ x ∈ saddleCobordism.carrier, x.1 2 = 0 := fun x hx => hx.1
  obtain ⟨e₀, he₀⟩ := hφ.exists_apply_coords hq hS hcrit (1, 0)
  obtain ⟨e₁, he₁⟩ := hφ.exists_apply_coords hq hS hcrit (0, 1)
  simp only [Prod.mk.injEq] at he₀ he₁
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, e₁, ?_⟩
  · have h₀ := DFunLike.congr_fun hv e₀
    have h₁ := DFunLike.congr_fun hv e₁
    rw [saddle_critical_hessian hφ hq hcrit, he₀.1, he₀.2] at h₀
    rw [saddle_critical_hessian hφ hq hcrit, he₁.1, he₁.2] at h₁
    simp at h₀ h₁
    exact eq_zero_of_coords hφ hq hS hcrit h₀ h₁
  · rw [saddle_critical_hessian hφ hq hcrit, he₁.1, he₁.2]
    norm_num

/-- A continuous map of the plane into the circle has a continuous angle. -/
theorem exists_angle {f : ℝ × ℝ → Circle} (hf : Continuous f) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ ∀ z, Circle.exp (F z) = f z := by
  obtain ⟨a, ha⟩ := Circle.isAddQuotientCoveringMap_exp.surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ 0 a ha
  exact ⟨F, F.continuous, fun z => congrFun hF z⟩

/-- Of two continuous maps of the annulus into the circle and their product, one is a square. -/
theorem exists_sq_of_annulus {f g : Circle × unitInterval → Circle} (hf : Continuous f)
    (hg : Continuous g) :
    ∃ h : Circle × unitInterval → Circle, Continuous h ∧
      ((∀ z, h z ^ 2 = f z) ∨ (∀ z, h z ^ 2 = g z) ∨ ∀ z, h z ^ 2 = f z * g z) := by
  let π₀ : ℝ × ℝ → Circle × unitInterval := fun z =>
    (Circle.exp z.1, projIcc (0 : ℝ) 1 zero_le_one z.2)
  have hπ : Continuous π₀ := (map_continuous Circle.exp).fst'.prodMk
    (continuous_projIcc.comp continuous_snd)
  -- the angle of a map moves by a constant multiple of the full turn around the annulus
  have key : ∀ u : Circle × unitInterval → Circle, Continuous u →
      ∃ (F : ℝ × ℝ → ℝ) (k : ℤ), Continuous F ∧ (∀ z, Circle.exp (F z) = u (π₀ z)) ∧
        ∀ s t, F (s + 2 * Real.pi, t) = F (s, t) + k * (2 * Real.pi) := by
    intro u hu
    obtain ⟨F, hF, hFu⟩ := exists_angle (hu.comp hπ)
    have hk : ∀ z : ℝ × ℝ, ∃ k : ℤ, F (z.1 + 2 * Real.pi, z.2) - F z = k * (2 * Real.pi) := by
      intro z
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
        (show Circle.exp (F (z.1 + 2 * Real.pi, z.2)) = Circle.exp (F z) by
          rw [hFu, hFu]
          show u (π₀ _) = u (π₀ z)
          simp only [π₀, Circle.exp_add_two_pi])
      exact ⟨m, by linarith⟩
    choose k hk using hk
    have hkc : Continuous fun z : ℝ × ℝ => (k z : ℝ) := by
      have : (fun z : ℝ × ℝ => (k z : ℝ)) =
          fun z => (F (z.1 + 2 * Real.pi, z.2) - F z) / (2 * Real.pi) :=
        funext fun z => by
          rw [hk z, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one]
      rw [this]
      fun_prop
    have hk' : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hkc
    refine ⟨F, k 0, hF, hFu, fun s t => ?_⟩
    have := hk (s, t)
    rw [PreconnectedSpace.constant inferInstance hk' (x := (s, t)) (y := 0)] at this
    linarith
  -- an angle that moves by an even multiple of the full turn gives a square root
  have half : ∀ (u : Circle × unitInterval → Circle) (F : ℝ × ℝ → ℝ) (k : ℤ), Continuous F →
      (∀ z, Circle.exp (F z) = u (π₀ z)) →
      (∀ s t, F (s + 2 * Real.pi, t) = F (s, t) + k * (2 * Real.pi)) → Even k →
      ∃ h : Circle × unitInterval → Circle, Continuous h ∧ ∀ z, h z ^ 2 = u z := by
    intro u F k hF hFu hper ⟨m, hm⟩
    let q : ℝ × unitInterval → Circle × unitInterval := fun z => (Circle.exp z.1, z.2)
    have hq : IsOpenMap q := IsOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap IsOpenMap.id
    have hqs : Function.Surjective q :=
      Circle.isAddQuotientCoveringMap_exp.surjective.prodMap Function.surjective_id
    have hqc : Continuous q := (map_continuous Circle.exp).prodMap continuous_id
    have hquot := hq.isQuotientMap hqc hqs
    let φ : ℝ × unitInterval → Circle := fun z => Circle.exp (F (z.1, (z.2 : ℝ)) / 2)
    have hinv : ∀ z z', q z = q z' → φ z = φ z' := by
      rintro ⟨s, t⟩ ⟨s', t'⟩ h
      obtain rfl : t = t' := congrArg Prod.snd h
      obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h : Circle.exp s = Circle.exp s')
      have hp : Function.Periodic (fun x => Circle.exp (F (x, (t : ℝ)) / 2)) (2 * Real.pi) := by
        intro x
        show Circle.exp (F (x + 2 * Real.pi, (t : ℝ)) / 2) = Circle.exp (F (x, (t : ℝ)) / 2)
        refine Circle.exp_eq_exp.2 ⟨m, ?_⟩
        rw [hper, hm]
        push_cast
        ring
      show Circle.exp (F (s, (t : ℝ)) / 2) = Circle.exp (F (s', (t : ℝ)) / 2)
      have e : s = s' + j • (2 * Real.pi) := by rw [zsmul_eq_mul]; linarith
      rw [e]
      exact hp.zsmul j s'
    let h : Circle × unitInterval → Circle := fun z => φ (Function.surjInv hqs z)
    have hh : ∀ z, h (q z) = φ z := fun z => hinv _ _ (Function.surjInv_eq hqs (q z))
    refine ⟨h, hquot.continuous_iff.2 ?_, fun z => ?_⟩
    · rw [show h ∘ q = φ from funext hh]
      exact (map_continuous Circle.exp).comp (by fun_prop)
    · obtain ⟨⟨s, t⟩, rfl⟩ := hqs z
      rw [hh, sq, ← Circle.exp_add, add_halves, hFu]
      simp only [π₀, q, projIcc_val]
  obtain ⟨F, k, hF, hFu, hFk⟩ := key f hf
  obtain ⟨G, l, hG, hGu, hGl⟩ := key g hg
  rcases Int.even_or_odd k with hk | hk
  · obtain ⟨h, hc, hh⟩ := half f F k hF hFu hFk hk
    exact ⟨h, hc, Or.inl hh⟩
  rcases Int.even_or_odd l with hl | hl
  · obtain ⟨h, hc, hh⟩ := half g G l hG hGu hGl hl
    exact ⟨h, hc, Or.inr (Or.inl hh)⟩
  obtain ⟨h, hc, hh⟩ := half (fun z => f z * g z) (fun z => F z + G z) (k + l) (hF.add hG)
    (fun z => by rw [Circle.exp_add, hFu, hGu])
    (fun s t => by rw [hFk, hGl]; push_cast; ring) (hk.add_odd hl)
  exact ⟨h, hc, Or.inr (Or.inr hh)⟩

/-- A loop in the circle whose angle drops by one full turn is not a square. -/
theorem not_sq_of_angle {Θ : ℝ → ℝ} (hΘ : Continuous Θ)
    (hper : ∀ θ, Θ (θ + 2 * Real.pi) = Θ θ - 2 * Real.pi) {u : ℝ → Circle} (hu : Continuous u)
    (hup : Function.Periodic u (2 * Real.pi)) : ¬ ∀ θ, u θ ^ 2 = Circle.exp (Θ θ) := by
  intro h
  obtain ⟨F, hF, hFu⟩ := exists_angle (f := fun z => u z.1) (hu.comp continuous_fst)
  let d : ℝ → ℝ := fun θ => (2 * F (θ, 0) - Θ θ) / (2 * Real.pi)
  have hd : ∀ θ, ∃ m : ℤ, d θ = m := by
    intro θ
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (F (θ, 0) + F (θ, 0)) =
      Circle.exp (Θ θ) by rw [Circle.exp_add, hFu, ← sq, h θ])
    refine ⟨m, ?_⟩
    rw [div_eq_iff Real.two_pi_pos.ne']
    linarith
  choose m hm using hd
  have hmc : Continuous m := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
    (show Continuous fun θ => (m θ : ℝ) by simp only [← hm]; fun_prop)
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (show Circle.exp (F (0 + 2 * Real.pi, 0)) =
    Circle.exp (F (0, 0)) by rw [hFu, hFu]; exact hup 0)
  have hd0 : d (0 + 2 * Real.pi) = d 0 := by
    rw [hm, hm, PreconnectedSpace.constant inferInstance hmc (x := 0 + 2 * Real.pi) (y := 0)]
  rw [div_left_inj' Real.two_pi_pos.ne', hper] at hd0
  have : (2 * j + 1 : ℝ) * (2 * Real.pi) = 0 := by linarith
  rcases mul_eq_zero.1 this with h2 | h2
  · have h3 : (2 * j + 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  · exact absurd h2 Real.two_pi_pos.ne'

/-- The point of the circle in the direction of a nonzero complex number. -/
noncomputable def direction (z : ℂ) : Circle := Circle.exp (Complex.arg z)

/-- The direction of a nonzero complex number depends continuously on it. -/
theorem continuous_direction_comp {X : Type*} [TopologicalSpace X] {w : X → ℂ}
    (hw : Continuous w) (h0 : ∀ x, w x ≠ 0) : Continuous fun x => direction (w x) := by
  refine continuous_induced_rng.2 ?_
  have h : ((↑) ∘ fun x => direction (w x) : X → ℂ) = fun x => w x / ‖w x‖ := funext fun x => by
    show Complex.exp (Complex.arg (w x) * Complex.I) = w x / ‖w x‖
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))), mul_comm,
      Complex.norm_mul_exp_arg_mul_I]
  rw [h]
  exact hw.div (by fun_prop) fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))

/-- The direction of a product is the product of the directions. -/
theorem direction_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction (z * w) = direction z * direction w := by
  rw [direction, direction, direction, ← Circle.exp_add, Circle.exp_eq_exp]
  have h : ((z * w).arg : Real.Angle) = ((z.arg + w.arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add]
    exact Complex.arg_mul_coe_angle hz hw
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨k, by linarith⟩

/-- The point `(x₁ - c) + x₀ i` of a point of `ℝ³`. -/
noncomputable def planePoint (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 1 - c, x 0⟩

/-- Seen from the middle of the first oval, that oval turns once; seen from the middle of the
other one, it does not turn. -/
theorem exists_angle_oval :
    ∃ Θ Γ : ℝ → ℝ, Continuous Θ ∧ Continuous Γ ∧
      (∀ θ, Θ (θ + 2 * Real.pi) = Θ θ - 2 * Real.pi) ∧ Function.Periodic Γ (2 * Real.pi) ∧
      (∀ θ, direction (planePoint (9 / 8) (saddleTopCurve 0 θ)) = Circle.exp (Θ θ)) ∧
      (∀ θ, direction (planePoint (-(9 / 8)) (saddleTopCurve 1 θ)) =
        Circle.exp (Θ θ + Real.pi)) ∧
      ∀ θ, direction (planePoint (-(9 / 8)) (saddleTopCurve 0 θ)) = Circle.exp (Γ θ) := by
  set N : ℝ → ℝ := ovalN (1 / 4) 2 saddleNu
  have hN : ∀ θ, 0 < N θ :=
    ovalN_pos (by norm_num) fun _ h => saddleNu_pos_of_mem h
  have hNc : Continuous N :=
    (contDiff_ovalN (by norm_num) contDiff_saddleNu fun _ h => saddleNu_pos_of_mem h).continuous
  have hNp : Function.Periodic N (2 * Real.pi) := fun θ => by simp [N, ovalN, ovalQ]
  let w : ℝ → ℂ := fun θ => ⟨7 / 8 * (Real.cos θ ^ 2 + Real.sin θ ^ 2 * N θ),
    7 / 8 * (Real.cos θ * Real.sin θ * (1 - N θ))⟩
  have hw : ∀ θ, 0 < (w θ).re := fun θ => by
    show 0 < 7 / 8 * (Real.cos θ ^ 2 + Real.sin θ ^ 2 * N θ)
    have h := hN θ
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · nlinarith [Real.sin_sq_add_cos_sq θ, hs]
    · have : 0 < Real.sin θ ^ 2 * N θ := mul_pos (sq_pos_iff.2 hs) h
      nlinarith [sq_nonneg (Real.cos θ)]
  have hc : ∀ v : ℝ → ℂ, Continuous v → (∀ θ, 0 < (v θ).re) →
      Continuous fun θ => Complex.arg (v θ) := fun v hv h =>
    continuous_iff_continuousAt.2 fun θ =>
      (Complex.continuousAt_arg (Or.inl (h θ))).comp hv.continuousAt
  have hwc : Continuous w := by
    have : w = fun θ => ((7 / 8 * (Real.cos θ ^ 2 + Real.sin θ ^ 2 * N θ) : ℝ) : ℂ) +
        ((7 / 8 * (Real.cos θ * Real.sin θ * (1 - N θ)) : ℝ) : ℂ) * Complex.I :=
      funext fun θ => Complex.ext
        (by simp only [w, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
          Complex.I_re, mul_zero, add_zero])
        (by simp only [w, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
          Complex.I_im, mul_one, zero_add])
    rw [this]
    fun_prop
  let v : ℝ → ℂ := fun θ => planePoint (-(9 / 8)) (saddleTopCurve 0 θ)
  have hv : ∀ θ, 0 < (v θ).re := fun θ => by
    show 0 < saddleTopCurve 0 θ 1 - -(9 / 8)
    have := (ovalQ_mem (show (1 / 4 : ℝ) < 2 by norm_num) θ).1
    simp [saddleTopCurve, ovalCurve, saddleSign]
    linarith
  have hvc : Continuous v := by
    have h0 := (contDiff_ovalCurve (ε := saddleSign 0) (show (1 / 4 : ℝ) < 2 by norm_num)
      contDiff_saddleNu fun _ h => saddleNu_pos_of_mem h).continuous
    have : v = fun θ => ((saddleTopCurve 0 θ 1 + 9 / 8 : ℝ) : ℂ) +
        ((saddleTopCurve 0 θ 0 : ℝ) : ℂ) * Complex.I :=
      funext fun θ => Complex.ext (by simp [v, planePoint]) (by simp [v, planePoint])
    rw [this]
    have h0' : Continuous (saddleTopCurve 0) := h0
    have g0 : Continuous fun θ => saddleTopCurve 0 θ 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp h0'
    have g1 : Continuous fun θ => saddleTopCurve 0 θ 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp h0'
    exact (Complex.continuous_ofReal.comp (g1.add continuous_const)).add
      ((Complex.continuous_ofReal.comp g0).mul continuous_const)
  have hexp : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ≠ 0 := fun θ => Complex.exp_ne_zero _
  have hexpI : ∀ θ : ℝ, Complex.exp (θ * Complex.I) = ⟨Real.cos θ, Real.sin θ⟩ := fun θ =>
    Complex.ext (Complex.exp_ofReal_mul_I_re θ) (Complex.exp_ofReal_mul_I_im θ)
  have hdir : ∀ θ : ℝ, direction (Complex.exp (θ * Complex.I)) = Circle.exp θ := fun θ => by
    refine Subtype.ext ?_
    show Complex.exp (Complex.arg (Complex.exp (θ * Complex.I)) * Complex.I) =
      Complex.exp (θ * Complex.I)
    simpa using Complex.norm_mul_exp_arg_mul_I (Complex.exp (θ * Complex.I))
  refine ⟨fun θ => Real.pi - θ + Complex.arg (w θ), fun θ => Complex.arg (v θ),
    (continuous_const.sub continuous_id).add (hc w hwc hw), hc v hvc hv, fun θ => ?_,
    fun θ => ?_, fun θ => ?_, fun θ => ?_, fun θ => rfl⟩
  · have : w (θ + 2 * Real.pi) = w θ := by simp [w, hNp θ]
    simp only [this]
    ring
  · have : v (θ + 2 * Real.pi) = v θ := by
      simp only [v, saddleTopCurve, periodic_ovalCurve _ _ _ _ θ]
    show Complex.arg (v _) = _
    rw [this]
  · have e : planePoint (9 / 8) (saddleTopCurve 0 θ) =
        Complex.exp ((Real.pi - θ : ℝ) * Complex.I) * w θ := by
      rw [hexpI]
      refine Complex.ext ?_ ?_
      · simp [planePoint, saddleTopCurve, ovalCurve, saddleSign, ovalQ, w,
          Real.sin_pi_sub,
          Real.cos_pi_sub, Complex.mul_re]
        linear_combination (7 / 8 * Real.cos θ) * Real.sin_sq_add_cos_sq θ
      · simp [planePoint, saddleTopCurve, ovalCurve, saddleSign, ovalP, w, N,
          Real.sin_pi_sub,
          Real.cos_pi_sub, Complex.mul_im]
        linear_combination (-(7 / 8 * Real.sin θ * ovalN 4⁻¹ 2 saddleNu θ)) *
          Real.sin_sq_add_cos_sq θ
    rw [e, direction_mul (hexp _) (fun h => (hw θ).ne' (by simp [h])), hdir, direction,
      ← Circle.exp_add]
  · have e : planePoint (-(9 / 8)) (saddleTopCurve 1 θ) =
        Complex.exp ((Real.pi : ℝ) * Complex.I) *
          (Complex.exp ((Real.pi - θ : ℝ) * Complex.I) * w θ) := by
      rw [hexpI, hexpI]
      refine Complex.ext ?_ ?_
      · simp [planePoint, saddleTopCurve, ovalCurve, saddleSign, ovalQ, w,
          Real.sin_pi_sub,
          Real.cos_pi_sub, Complex.mul_re, Complex.mul_im]
        linear_combination (-(7 / 8 * Real.cos θ)) * Real.sin_sq_add_cos_sq θ
      · simp [planePoint, saddleTopCurve, ovalCurve, saddleSign, ovalP, w, N,
          Real.sin_pi_sub,
          Real.cos_pi_sub, Complex.mul_re, Complex.mul_im]
        linear_combination (7 / 8 * Real.sin θ * ovalN 4⁻¹ 2 saddleNu θ) *
          Real.sin_sq_add_cos_sq θ
    rw [e, direction_mul (hexp _) (mul_ne_zero (hexp _) (fun h => (hw θ).ne' (by simp [h]))),
      direction_mul (hexp _) (fun h => (hw θ).ne' (by simp [h])), hdir, hdir, direction,
      ← Circle.exp_add, ← Circle.exp_add]
    congr 1
    ring

/-- Non-example. A saddle is not a concordance, although its one component meets both ends: that
component has three boundary circles, and the two functions that measure the turning around the
two upper ones show that it is no annulus. -/
theorem not_isConcordance_saddle : ¬ saddleCobordism.IsConcordance := by
  intro hC
  set S := saddleCobordism.surface with hS
  obtain ⟨p, hp⟩ := isConnected_surface_saddleCobordism.1
  obtain ⟨⟨e⟩, -, -⟩ := hC p hp
  have hcomp : connectedComponentIn S p = S :=
    isConnected_surface_saddleCobordism.isPreconnected.connectedComponentIn hp
  let E : S ≃ₜ Circle × unitInterval := (Homeomorph.setCongr hcomp.symm).trans e
  have hne : ∀ c : ℝ, c ^ 2 = (9 / 8 : ℝ) ^ 2 → ∀ z : S,
      planePoint c (z : EuclideanSpace ℝ (Fin 3) × ℝ).1 ≠ 0 := by
    rintro c hc ⟨⟨x, t⟩, hx⟩ h0
    have h1 : x 1 = c := sub_eq_zero.1 (congrArg Complex.re h0)
    have h2 : x 0 = 0 := congrArg Complex.im h0
    have h3 := ((mem_carrier_saddleCobordism_iff x t).1 hx.1).2
    rw [h2, h1, saddleProfile_of_le_sq (by rw [hc]; norm_num), hc] at h3
    norm_num at h3
  have hcont : ∀ c : ℝ, Continuous fun z : S =>
      planePoint c (z : EuclideanSpace ℝ (Fin 3) × ℝ).1 := by
    intro c
    have : (fun z : S => planePoint c (z : EuclideanSpace ℝ (Fin 3) × ℝ).1) = fun z : S =>
        (((z : EuclideanSpace ℝ (Fin 3) × ℝ).1 1 - c : ℝ) : ℂ) +
          (((z : EuclideanSpace ℝ (Fin 3) × ℝ).1 0 : ℝ) : ℂ) * Complex.I :=
      funext fun z => Complex.ext (by simp [planePoint]) (by simp [planePoint])
    rw [this]
    fun_prop
  let f : S → Circle := fun z => direction (planePoint (9 / 8) z.1.1)
  let g : S → Circle := fun z => direction (planePoint (-(9 / 8)) z.1.1)
  have hf : Continuous f := continuous_direction_comp (hcont _) (hne _ rfl)
  have hg : Continuous g := continuous_direction_comp (hcont _) (hne _ (neg_sq _))
  obtain ⟨h, hhc, hh⟩ :=
    exists_sq_of_annulus (hf.comp E.symm.continuous) (hg.comp E.symm.continuous)
  obtain ⟨ε, hε, htop⟩ := saddleCobordism.top'
  have hmem : ∀ i θ, (saddleTopCurve i θ, (1 : ℝ)) ∈ S := fun i θ =>
    ⟨((htop 1 (by linarith)).1 _).2 (mem_iUnion.2 ⟨i, θ, rfl⟩), by simp⟩
  let loop : Fin 2 → ℝ → Circle := fun i θ => h (E ⟨_, hmem i θ⟩)
  have hlc : ∀ i, Continuous (loop i) := fun i => hhc.comp (E.continuous.comp
    (((contDiff_ovalCurve (ε := saddleSign i) (show (1 / 4 : ℝ) < 2 by norm_num) contDiff_saddleNu
      fun _ h => saddleNu_pos_of_mem h).continuous.prodMk continuous_const).subtype_mk (hmem i)))
  have hlp : ∀ i, Function.Periodic (loop i) (2 * Real.pi) := fun i θ => by
    simp only [loop, saddleTopCurve, periodic_ovalCurve _ _ _ _ θ]
  obtain ⟨Θ, Γ, hΘ, hΓ, hΘp, hΓp, hf0, hg1, hg0⟩ := exists_angle_oval
  rcases hh with hh | hh | hh
  · refine not_sq_of_angle hΘ hΘp (hlc 0) (hlp 0) fun θ => ?_
    rw [hh, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact hf0 θ
  · refine not_sq_of_angle (Θ := fun θ => Θ θ + Real.pi) (by fun_prop)
      (fun θ => by rw [hΘp]; ring) (hlc 1) (hlp 1) fun θ => ?_
    rw [hh, Function.comp_apply, Homeomorph.symm_apply_apply]
    exact hg1 θ
  · refine not_sq_of_angle (Θ := fun θ => Θ θ + Γ θ) (by fun_prop)
      (fun θ => by rw [hΘp, hΓp θ]; ring) (hlc 0) (hlp 0) fun θ => ?_
    rw [hh, Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply, Circle.exp_add]
    exact congrArg₂ (· * ·) (hf0 θ) (hg0 θ)

/-- Non-example. A saddle is no ribbon concordance, although it has a ribbon height: a ribbon
height alone does not make a concordance. -/
theorem not_isRibbonConcordance_saddle : ¬ saddleCobordism.IsRibbonConcordance :=
  fun h => not_isConcordance_saddle h.1

/-- Non-example. A birth is no ribbon concordance, although it has a ribbon height. -/
theorem not_isRibbonConcordance_cap : ¬ capCobordism.IsRibbonConcordance :=
  fun h => not_isConcordance_cap h.1

end Knot.RibbonConcordanceTest
