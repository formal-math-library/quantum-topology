/-
Meromorphic functions on the surface of a complex curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.AbelJacobi
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Surface
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder

/-!
# Meromorphic functions are rational

For a finite set `R` of places the functions on the surface with at most simple poles in `R` are
at most one more than `R` in dimension.  Among them are the sections `a` of the divisor `R` and
the products with a given meromorphic function `f` of the sections `b` of `R` less a bound for its
poles.  For large `R` these are too many to be independent, so `f` is the element `-a / b`.  The
two dimension formulas then make the analytic and the algebraic genus equal.

## Main definitions

* `pointsDivisor R`, `polarMap`.

## Main results

* `exists_eventuallyEq_value`: meromorphic functions are elements.
* `finrank_holomorphicOneForms_surface`: the two genera agree.
* `isWeakSolution_iff_exists_principal`: analytic and algebraic principal divisors agree.
-/

open Filter Set AlgebraicSet Module StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

noncomputable section

namespace CurveField.Complex

variable {K : Type*} [Field K] [Algebra ℂ K]

open scoped Classical in
/-- The divisor of a finite set of places, each once. -/
def pointsDivisor (R : Finset (Surface K)) : Place ℂ K →₀ ℤ :=
  Finsupp.onFinset R (fun x => if x ∈ R then 1 else 0) fun x hx => by
    by_contra h
    exact hx (if_neg h)

/-- The coefficient at a place of the set. -/
theorem pointsDivisor_of_mem {R : Finset (Surface K)} {x : Surface K} (hx : x ∈ R) :
    pointsDivisor R x.place = 1 :=
  if_pos hx

/-- The coefficient at another place. -/
theorem pointsDivisor_of_notMem {R : Finset (Surface K)} {x : Surface K} (hx : x ∉ R) :
    pointsDivisor R x.place = 0 :=
  if_neg hx

/-- The degree of a set of places is its size. -/
theorem degree_pointsDivisor (R : Finset (Surface K)) :
    degree (pointsDivisor R) = R.card := by
  classical
  refine (Finsupp.onFinset_sum _ fun _ => rfl).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x hx => (if_pos hx).trans Nat.cast_one.symm

variable [IsCurveField ℂ K]

/-- The places next to a given one avoid a given finite set. -/
theorem eventually_notMem (R : Finset (Surface K)) (x : Surface K) : ∀ᶠ y in 𝓝[≠] x, y ∉ R := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((R.finite_toSet.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)]
    with y hy hy' hyR
  exact hy' ⟨hyR, hy⟩

omit [IsCurveField ℂ K] in
/-- The sections of a divisor are regular where it is not positive. -/
theorem mem_ring_of_mem_H0 {D : Place ℂ K →₀ ℤ} {b : K} (hb : b ∈ H0 (divisorLattice D))
    {x : Surface K} (hx : D x.place ≤ 0) : b ∈ x.place.ring := by
  rcases mem_H0.1 hb x.place with rfl | h
  · exact zero_mem _
  · exact mem_ring_of_ord_nonneg _ (by omega)

/-- At a pole of order at most one the coordinate times an element has a limit. -/
theorem tendsto_mul_value {x : Surface K} {b : K} (hb : b ∈ ordGE x.place (-1)) :
    Tendsto (fun w => (w - chartAt ℂ x x) * value ((chartAt ℂ x).symm w) b)
      (𝓝[≠] (chartAt ℂ x x)) (𝓝 (value x (uniformiser x * b))) := by
  have hmem : uniformiser x * b ∈ x.place.ring := by
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [mul_zero]; exact zero_mem _
    refine mem_ring_of_ord_nonneg _ ?_
    rw [ord_mul _ (fun h => by simpa [h] using ord_uniformiser x) hb0, ord_uniformiser]
    have := hb.resolve_left hb0
    omega
  have h := ((analyticAt_value (mem_chart_source ℂ x) hmem).continuousAt).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {chartAt ℂ x x}ᶜ))
  rw [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_chartAt_symm_punctured x).eventually (eventually_mem_ring b x),
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
    with w hwb hwt
  obtain ⟨hπ, hval⟩ := (surfaceChart_spec x).2.2.1 _ ((chartAt ℂ x).map_target hwt)
  have hw : value ((chartAt ℂ x).symm w) (uniformiser x) = w :=
    hval.symm.trans ((chartAt ℂ x).right_inv hwt)
  rw [Function.comp_apply, value_mul hπ hwb, hw, chartAt_self, sub_zero]

/-- An element whose values have a limit at a place is regular there. -/
theorem ord_nonneg_of_tendsto {x : Surface K} {h : K} (h0 : h ≠ 0) {c : ℂ}
    (hc : Tendsto (fun w => value ((chartAt ℂ x).symm w) h) (𝓝[≠] (chartAt ℂ x x)) (𝓝 c)) :
    0 ≤ ord x.place h := by
  have h' := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (meromorphicAt_value h x)).1 ⟨c, hc⟩
  have ho := order_value h0 x
  rw [RiemannSurface.order] at ho
  rw [ho] at h'
  exact_mod_cast h'

variable {R : Finset (Surface K)} {φ : Surface K → ℂ}

/-- A product of a function and a section lies in the space of simple poles at `R`, the function
being holomorphic at the places of `R` and the product off them. -/
theorem indicator_mem {b : K} (hR : ∀ x ∈ R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ x)
    (hb : ∀ x ∈ R, b ∈ ordGE x.place (-1))
    (h : ∀ x ∉ R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => φ y * value y b) x) :
    (↑R : Set (Surface K))ᶜ.indicator (fun y => φ y * value y b) ∈
      polarFunctions (κ := Empty) Empty.elim (Subtype.val : R → Surface K) := by
  have hrange : range (Subtype.val : R → Surface K) = ↑R := Subtype.range_coe
  obtain ⟨hmem, -⟩ := indicator_mem_polarFunctions (p := (Subtype.val : R → Surface K))
    (f := fun y => φ y * value y b) (a := fun j => φ j * value j (uniformiser j.1 * b))
    (fun x hx => h x (by rwa [hrange] at hx)) fun j => by
      have hcont : Tendsto (fun w => φ ((chartAt ℂ (j : Surface K)).symm w))
          (𝓝[≠] (chartAt ℂ (j : Surface K) j)) (𝓝 (φ j)) :=
        (hR j j.2).continuousAt.tendsto.comp
          ((tendsto_chartAt_symm_punctured (j : Surface K)).mono_right nhdsWithin_le_nhds)
      exact (hcont.mul (tendsto_mul_value (hb j j.2))).congr fun w => by ring
  rwa [hrange] at hmem

/-- Multiplication of the sections of a divisor by a function, into the simple poles at `R`. -/
def polarMap (φ : Surface K → ℂ) (E : Place ℂ K →₀ ℤ) (hE : ∀ x : Surface K, x ∉ R → E x.place ≤ 0)
    (h : ∀ b ∈ H0 (divisorLattice E), (↑R : Set (Surface K))ᶜ.indicator (fun y => φ y * value y b) ∈
      polarFunctions (κ := Empty) Empty.elim (Subtype.val : R → Surface K)) :
    H0 (divisorLattice E) →ₗ[ℂ]
      polarFunctions (κ := Empty) Empty.elim (Subtype.val : R → Surface K) where
  toFun b := ⟨_, h b b.2⟩
  map_add' a b := Subtype.ext <| funext fun y => by
    by_cases hy : y ∈ R
    · simp [hy]
    simp [hy, value_add (mem_ring_of_mem_H0 a.2 (hE y hy)) (mem_ring_of_mem_H0 b.2 (hE y hy)),
      mul_add]
  map_smul' c b := Subtype.ext <| funext fun y => by
    by_cases hy : y ∈ R
    · simp [hy]
    simp [hy, Algebra.smul_def, value_mul (y.place.algebraMap_mem c)
      (mem_ring_of_mem_H0 b.2 (hE y hy)), mul_left_comm]

/-- The sections of a set of places are functions with simple poles there. -/
theorem sections_mem {a : K} (ha : a ∈ H0 (divisorLattice (pointsDivisor R))) :
    (↑R : Set (Surface K))ᶜ.indicator (fun y => (1 : ℂ) * value y a) ∈
      polarFunctions (κ := Empty) Empty.elim (Subtype.val : R → Surface K) := by
  refine indicator_mem (fun x _ => mdifferentiableAt_const) (fun x hx => ?_) fun x hx => ?_
  · have := mem_H0.1 ha x.place
    rwa [divisorLattice, pointsDivisor_of_mem hx] at this
  · simp only [one_mul]
    exact mdifferentiableAt_value (mem_ring_of_mem_H0 ha (pointsDivisor_of_notMem hx).le)

variable (R) in
/-- There are at most one more functions with simple poles in `R` than places in `R`. -/
theorem finrank_polarFunctions_le_card :
    finrank ℂ (polarFunctions (κ := Empty) Empty.elim (Subtype.val : R → Surface K)) ≤
      R.card + 1 := by
  have := finrank_polarFunctions_add_finrank_formValues
    (Subtype.val_injective : Function.Injective (Subtype.val : R → Surface K))
  rw [Nat.card_unique, Fintype.card_coe] at this
  omega

/-- The sections of a divisor are at least as many as its Euler characteristic. -/
theorem le_finrank_H0 (D : Place ℂ K →₀ ℤ) :
    degree D + 1 - genus ℂ K ≤ (finrank ℂ (H0 (divisorLattice D)) : ℤ) := by
  rw [← chi_divisorLattice, chi]
  omega

/-- **Meromorphic functions are rational.** -/
theorem exists_eventuallyEq_value {f : Surface K → ℂ} (hf : RiemannSurface.MeromorphicOn f univ)
    (P : Finset (Surface K)) (hP : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    ∃ h : K, ∀ x : Surface K, f =ᶠ[𝓝[≠] x] fun y => value y h := by
  classical
  by_contra hno
  set f₀ : Surface K → ℂ := (↑P : Set (Surface K))ᶜ.indicator f
  have hf₀ : ∀ x, f₀ =ᶠ[𝓝[≠] x] f := fun x => by
    filter_upwards [eventually_notMem P x] with y hy
    exact indicator_of_mem hy f
  have hd₀ : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₀ x := fun x hx =>
    (hP x hx).congr_of_eventuallyEq (eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) fun y hy => indicator_of_mem hy f)
  let N : Place ℂ K →₀ ℤ := Finsupp.onFinset P
    (fun x => if x ∈ P then max 0 (-(RiemannSurface.order (X := Surface K) f x).untop₀) + 1 else 0)
    fun x hx => by
      by_contra h
      exact hx (if_neg h)
  have hN : ∀ x : Surface K, x ∉ P → N x.place = 0 := fun x hx => if_neg hx
  have hN' : ∀ x : Surface K, x ∈ P →
      0 < N x.place ∧ -(RiemannSurface.order f x).untop₀ < N x.place := fun x hx => by
    rw [show N x.place = max 0 (-(RiemannSurface.order f x).untop₀) + 1 from if_pos hx]
    omega
  obtain ⟨R, hRP, hRcard⟩ := P.finite_toSet.infinite_compl.exists_subset_card_eq
    ((degree N).natAbs + 2 * genus ℂ K + 1)
  set E := pointsDivisor R - N
  have hEN : ∀ x : Surface K, x ∉ R → E x.place = -N x.place := fun x hx => by
    simp [E, pointsDivisor_of_notMem hx]
  have hE : ∀ x : Surface K, x ∉ R → E x.place ≤ 0 := fun x hx => by
    rw [hEN x hx]
    by_cases hxP : x ∈ P
    · have := (hN' x hxP).1; omega
    · rw [hN x hxP, neg_zero]
  have hmem : ∀ b ∈ H0 (divisorLattice E),
      (↑R : Set (Surface K))ᶜ.indicator (fun y => f₀ y * value y b) ∈
        polarFunctions (κ := Empty) Empty.elim (Subtype.val : R → Surface K) := fun b hb => by
    refine indicator_mem (fun x hx => hd₀ x (hRP hx)) (fun x hx => ?_) fun x hx => ?_
    · have := mem_H0.1 hb x.place
      rwa [divisorLattice, show E x.place = 1 by
        simp [E, pointsDivisor_of_mem hx, hN x (hRP hx)]] at this
    have hbR : b ∈ x.place.ring := mem_ring_of_mem_H0 hb (hE x hx)
    by_cases hxP : x ∈ P
    · rcases eq_or_ne b 0 with rfl | hb0
      · simp only [← map_zero (algebraMap ℂ K), value_algebraMap, mul_zero]
        exact mdifferentiableAt_const
      have hord : N x.place ≤ ord x.place b := by
        have := (mem_H0.1 hb x.place).resolve_left hb0
        rwa [hEN x hx, neg_neg] at this
      set φ := chartAt ℂ x
      have hm0 : MeromorphicAt (f₀ ∘ φ.symm) (φ x) := (hf x trivial).congr
        ((tendsto_chartAt_symm_punctured x).eventually ((hf₀ x).symm))
      have hm1 : MeromorphicAt ((fun y => value y b) ∘ φ.symm) (φ x) := meromorphicAt_value b x
      have hpos : 0 < meromorphicOrderAt ((fun y => f₀ y * value y b) ∘ φ.symm) (φ x) := by
        rw [show ((fun y => f₀ y * value y b) ∘ φ.symm) =
          (f₀ ∘ φ.symm) * ((fun y => value y b) ∘ φ.symm) from rfl,
          meromorphicOrderAt_mul hm0 hm1, show meromorphicOrderAt (f₀ ∘ φ.symm) (φ x) =
            RiemannSurface.order f x from meromorphicOrderAt_congr
              ((tendsto_chartAt_symm_punctured x).eventually (hf₀ x)),
          show meromorphicOrderAt ((fun y => value y b) ∘ φ.symm) (φ x) =
            (ord x.place b : ℤ) from order_value hb0 x]
        have hlt := (hN' x hxP).2
        cases hof : RiemannSurface.order f x with
        | top => simp
        | coe m =>
          rw [hof, WithTop.untop₀_coe] at hlt
          rw [← WithTop.coe_add]
          exact_mod_cast (by omega : (0 : ℤ) < m + ord x.place b)
      refine mdifferentiableAt_of_comp_symm (((hm0.mul hm1).analyticAt ?_).differentiableAt)
      refine continuousAt_iff_punctured_nhds.2 ?_
      simpa [Function.comp_def, Pi.mul_def, φ, f₀, hxP] using
        tendsto_zero_of_meromorphicOrderAt_pos hpos
    · exact (hd₀ x hxP).mul (mdifferentiableAt_value hbR)
  let Φ := (polarMap (fun _ => 1) (pointsDivisor R) (fun x hx => (pointsDivisor_of_notMem hx).le)
    fun a ha => sections_mem ha).coprod (polarMap f₀ E hE hmem)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
    have key : ∀ y : Surface K, y ∉ R → value y a + f₀ y * value y b = 0 := fun y hy => by
      have := congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hab)) y
      simpa [Φ, polarMap, hy] using this
    have hreg : ∀ y : Surface K, y ∉ R → a ∈ y.place.ring := fun y hy =>
      mem_ring_of_mem_H0 ha (pointsDivisor_of_notMem hy).le
    rcases eq_or_ne b 0 with rfl | hb0
    · rcases eq_or_ne a 0 with rfl | ha0
      · rfl
      obtain ⟨x⟩ : Nonempty (Surface K) := inferInstance
      obtain ⟨y, hyR, hyo⟩ := ((eventually_notMem R x).and (eventually_ord_eq_zero a x)).exists
      have := key y hyR
      rw [← map_zero (algebraMap ℂ K), value_algebraMap, mul_zero, add_zero] at this
      exact absurd this (value_ne_zero ha0 hyo)
    refine absurd ⟨-(a * b⁻¹), fun x => ?_⟩ hno
    filter_upwards [eventually_notMem R x, eventually_notMem P x, eventually_ord_eq_zero b x]
      with y hyR hyP hyo
    have hbi : b⁻¹ ∈ y.place.ring := mem_ring_of_ord_nonneg _ (by rw [ord_inv, hyo, neg_zero])
    have hk := key y hyR
    simp only [f₀, indicator_of_mem (show y ∈ (↑P : Set (Surface K))ᶜ from hyP)] at hk
    have hab' : value y (a * b⁻¹) * value y b = value y a := by
      rw [← value_mul (mul_mem (hreg y hyR) hbi) (mem_ring_of_ord_nonneg _ hyo.ge),
        inv_mul_cancel_right₀ hb0]
    rw [value_neg (mul_mem (hreg y hyR) hbi)]
    refine mul_right_cancel₀ (value_ne_zero hb0 hyo) ?_
    linear_combination hk + hab'
  have := (isLatticeFamily_divisorLattice (pointsDivisor R)).isFiniteFamily.1
  have := (isLatticeFamily_divisorLattice E).isFiniteFamily.1
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod] at h1
  have h2 := le_finrank_H0 (pointsDivisor R)
  have h3 := le_finrank_H0 E
  have h4 := finrank_polarFunctions_le_card R
  rw [degree_sub, degree_pointsDivisor] at h3
  rw [degree_pointsDivisor] at h2
  omega

/-- **The two genera agree.** -/
theorem finrank_holomorphicOneForms_surface :
    finrank ℂ (RiemannSurface.holomorphicOneForms (Surface K)) = genus ℂ K := by
  classical
  obtain ⟨m, p, hp⟩ := exists_points_span (X := Surface K)
  obtain ⟨R, hsub, hcard⟩ := Infinite.exists_superset_card_eq (Finset.univ.image p)
    ((Finset.univ.image p).card + 2 * genus ℂ K) le_self_add
  have hforms : Function.Injective (formValues (Subtype.val : R → Surface K)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    refine fun θ hθ => (Module.forall_dual_apply_eq_zero_iff ℂ θ).1 fun ψ => ?_
    obtain ⟨c, hc⟩ := hp ψ
    rw [hc]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : θ.1 (chartMem (p i)) (chartAt ℂ (p i) (p i)) = 0 :=
      congrFun (LinearMap.mem_ker.1 hθ) ⟨p i, hsub (by simp)⟩
    rw [this, mul_zero]
  have han := finrank_polarFunctions_eq (node := (Empty.elim : Empty → Surface K × Surface K))
    (Subtype.val_injective : Function.Injective (Subtype.val : R → Surface K)) hforms
    fun z => ⟨0, Subsingleton.elim _ _⟩
  rw [Fintype.card_coe, Nat.card_unique, Fintype.card_empty, add_zero] at han
  let Ψ := polarMap (fun _ => 1) (pointsDivisor R) (fun x hx => (pointsDivisor_of_notMem hx).le)
    fun a ha => sections_mem ha
  have hbij : Function.Bijective Ψ := by
    refine ⟨?_, fun F => ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨a, ha⟩ hab
      refine Subtype.ext (by_contra fun ha0 => ?_)
      obtain ⟨x⟩ : Nonempty (Surface K) := inferInstance
      obtain ⟨y, hyR, hyo⟩ := ((eventually_notMem R x).and (eventually_ord_eq_zero a x)).exists
      have := congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hab)) y
      simp [Ψ, polarMap, hyR] at this
      exact value_ne_zero ha0 hyo this
    have hrange : range (Subtype.val : R → Surface K) = ↑R := Subtype.range_coe
    have hd : ∀ x ∉ R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F : Surface K → ℂ) x := fun x hx =>
      F.2.1.mdifferentiableAt ((finite_range _).isClosed.isOpen_compl.mem_nhds
        (by rw [mem_compl_iff, hrange]; exact hx))
    have hm : RiemannSurface.MeromorphicOn (F : Surface K → ℂ) univ := fun x _ => by
      by_cases hx : x ∈ R
      · obtain ⟨a, g, hg, hFg⟩ := polarFunctions.exists_principalPart F.2 (⟨x, hx⟩ : R)
        exact MeromorphicAt.congr (MeromorphicAt.add (by fun_prop) hg.meromorphicAt) hFg.symm
      · exact (polarFunctions.analyticAt_comp_symm F.2 (IsManifold.chart_mem_maximalAtlas x)
          (mem_chart_target ℂ x) (by
            rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x), hrange])).meromorphicAt
    obtain ⟨h, hh⟩ := exists_eventuallyEq_value hm R hd
    have hlim : ∀ x ∉ R, Tendsto (fun y => value y h) (𝓝[≠] x) (𝓝 ((F : Surface K → ℂ) x)) :=
      fun x hx => ((hd x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hh x)
    have hH : h ∈ H0 (divisorLattice (pointsDivisor R)) := by
      suffices hx : ∀ x : Surface K, h ∈ divisorLattice (pointsDivisor R) x.place from
        mem_H0.2 hx
      intro x
      rcases eq_or_ne h 0 with rfl | h0
      · exact zero_mem _
      refine Or.inr ?_
      by_cases hx : x ∈ R
      · rw [pointsDivisor_of_mem hx]
        set π := uniformiser x
        have hπ0 : π ≠ 0 := fun e => by simpa [π, e] using ord_uniformiser x
        obtain ⟨a, g, hg, hFg⟩ := polarFunctions.exists_principalPart F.2 (⟨x, hx⟩ : R)
        have ht := tendsto_mul_of_principalPart hg.continuousAt hFg
        have := ord_nonneg_of_tendsto (x := x) (h := π * h) (mul_ne_zero hπ0 h0) (c := a) <| by
          refine ht.congr' ?_
          filter_upwards [(tendsto_chartAt_symm_punctured x).eventually (hh x),
            (tendsto_chartAt_symm_punctured x).eventually (eventually_mem_ring h x),
            mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds
              (mem_chart_target ℂ x))] with w hw hwh hwt
          obtain ⟨hπ, hval⟩ := (surfaceChart_spec x).2.2.1 _ ((chartAt ℂ x).map_target hwt)
          have hwπ : value ((chartAt ℂ x).symm w) π = w :=
            hval.symm.trans ((chartAt ℂ x).right_inv hwt)
          rw [Function.comp_apply, hw, value_mul hπ hwh, hwπ, chartAt_self, sub_zero]
        rw [ord_mul _ hπ0 h0, ord_uniformiser] at this
        omega
      · rw [pointsDivisor_of_notMem hx, neg_zero]
        exact ord_nonneg_of_tendsto h0
          ((hlim x hx).comp (tendsto_chartAt_symm_punctured x))
    refine ⟨⟨h, hH⟩, Subtype.ext (funext fun x => ?_)⟩
    by_cases hx : x ∈ R
    · simp [Ψ, polarMap, hx, F.2.2.1 ⟨x, hx⟩]
    simp only [Ψ, polarMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [indicator_of_mem (show x ∈ (↑R : Set (Surface K))ᶜ from hx), one_mul]
    exact tendsto_nhds_unique ((mdifferentiableAt_value (mem_ring_of_mem_H0 hH
      (pointsDivisor_of_notMem hx).le)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hlim x hx)
  have halg := (LinearEquiv.ofBijective Ψ hbij).finrank_eq
  obtain ⟨x⟩ : Nonempty (Surface K) := inferInstance
  have hη := D_ne_zero_of_ord_eq_one x.place (ord_uniformiser x)
  have h1 := finrank_H1_divisorLattice hη (pointsDivisor R)
  rw [H0_divisorLattice_eq_bot, finrank_bot] at h1
  · have h2 := chi_divisorLattice (pointsDivisor R)
    rw [chi, h1, halg, degree_pointsDivisor] at h2
    omega
  · rw [degree_sub, degree_formDivisor hη, degree_pointsDivisor]
    omega

/-- **Analytic and algebraic principal divisors agree.** -/
theorem isWeakSolution_iff_exists_principal (D : Place ℂ K →₀ ℤ) :
    (∃ f, IsWeakSolution (X := Surface K) D f 0) ↔ ∃ h : K, h ≠ 0 ∧ principal h = D := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hm, ho⟩ := hf.meromorphicOn
    obtain ⟨g, hgo, hgm, hgd, -⟩ := exists_holomorphic_representative hm
    obtain ⟨h, hh⟩ := exists_eventuallyEq_value (f := g) (fun x _ => hgm x) D.support
      fun x hx => hgd x (by rw [ho, Finsupp.notMem_support_iff.1 hx]; rfl)
    have hord : ∀ x : Surface K,
        RiemannSurface.order (fun y => value y h) x = (D x.place : ℤ) := fun x => by
      have hc : g ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] (chartAt ℂ x x)]
          (fun y => value y h) ∘ (chartAt ℂ x).symm :=
        (tendsto_chartAt_symm_punctured x).eventually (hh x)
      exact (meromorphicOrderAt_congr hc).symm.trans ((hgo x).trans (ho x))
    obtain ⟨x₀⟩ : Nonempty (Surface K) := inferInstance
    have h0 : h ≠ 0 := fun e => by
      have := hord x₀
      rw [e, RiemannSurface.order, meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun c => by
        rw [Function.comp_apply, ← map_zero (algebraMap ℂ K), value_algebraMap])] at this
      exact WithTop.top_ne_coe this
    exact ⟨h, h0, Finsupp.ext fun x =>
      WithTop.coe_inj.1 ((order_value h0 x).symm.trans (hord x))⟩
  · rintro ⟨h, h0, rfl⟩
    exact ⟨_, isWeakSolution_of_meromorphicOn (fun x _ => meromorphicAt_value h x)
      fun x => order_value h0 x⟩

end CurveField.Complex
