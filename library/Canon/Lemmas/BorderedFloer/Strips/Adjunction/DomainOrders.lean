/-
The domain of a curve as a sum of local orders.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.DomainWinding
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalCount
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalIndices

/-!
# The domain as a sum over the preimages

Off the curves of the diagram the coefficient of the domain of a simple curve is the sum, over the
finitely many preimages, of the orders with which the surface projection takes the value.  The
orders do not depend on the coordinate at the preimage.

## Main results

* `BorderedFloer.Strips.Adjunction.IsCycleSystem.exists_resultant_order`: the orders over one point.
* `BorderedFloer.Strips.Adjunction.exists_preimage_orders`: the coefficient of the domain.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.IND
  CauchyTransform BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {N : Set H.Surface} {c : ℂ} {r : ℝ} {K : ℕ} {q : Fin K → X} {n : Fin K → ℕ}
  {Φ : Fin K → OpenPartialHomeomorph X ℂ}

/-- A coordinate at a centre, along which the projection takes its value with positive order, has
order one in the coordinate of the cycle. -/
theorem IsCycleSystem.hasOrder_coordinate (hs : IsCycleSystem H J Pm Pp E u v c r q n Φ)
    {j : Fin K} {G : ℂ → X} {P : X → ℂ} {z₀ : ℂ}
    (hG : ∀ᶠ z in 𝓝 z₀, ContinuousAt G z ∧ P (G z) = z)
    (hP : ∀ᶠ p in 𝓝 (q j), ContinuousAt P p ∧ G (P p) = p) (hq : G z₀ = q j) {m : ℤ}
    (hm : 0 < m) (hv : HasOrder (fun z => v (G z) - c) z₀ m) :
    HasOrder (fun z => Φ j (G z)) z₀ 1 := by
  obtain ⟨hjs, hj0⟩ := hs.centre j
  obtain ⟨hGc, hPG⟩ := hG.self_of_nhds
  have hPq : P (q j) = z₀ := by rw [← hq, hPG]
  have hGs : ∀ᶠ z in 𝓝 z₀, G z ∈ (Φ j).source :=
    hGc.eventually_mem ((Φ j).open_source.mem_nhds (by rwa [hq]))
  set g : ℂ → ℂ := fun z => Φ j (G z)
  have hg0 : g z₀ = 0 := by simp only [g, hq, hj0]
  have hgc : ∀ᶠ z in 𝓝 z₀, ContinuousAt g z := by
    filter_upwards [hG, hGs] with z hz hzs
    exact ((Φ j).continuousAt hzs).comp hz.1
  obtain ⟨a, ha⟩ : ∃ a, HasOrder g z₀ a := by
    refine exists_hasOrder ?_
    filter_upwards [nhdsWithin_le_nhds hgc, nhdsWithin_le_nhds hG, nhdsWithin_le_nhds hGs,
      self_mem_nhdsWithin] with z hz hzG hzs hne
    exact ⟨hz, fun h0 => hne (by
      rw [mem_singleton_iff, ← hzG.2, (Φ j).injOn hzs hjs (h0.trans hj0.symm), hPq])⟩
  -- the inverse
  set h : ℂ → ℂ := fun η => P ((Φ j).symm η)
  have h0t : (0 : ℂ) ∈ (Φ j).target := hj0 ▸ (Φ j).map_source hjs
  have hs0 : (Φ j).symm 0 = q j := by rw [← hj0, (Φ j).left_inv hjs]
  have hh0 : h 0 = z₀ := by simp only [h, hs0, hPq]
  have hev : ∀ᶠ η in 𝓝 (0 : ℂ), η ∈ (Φ j).target ∧ ContinuousAt h η ∧ g (h η) = η := by
    filter_upwards [(Φ j).open_target.mem_nhds h0t,
      ((Φ j).continuousAt_symm h0t).eventually
        (show ∀ᶠ p in 𝓝 ((Φ j).symm 0), ContinuousAt P p ∧ G (P p) = p by rwa [hs0])]
      with η hη hηP
    exact ⟨hη, hηP.1.comp ((Φ j).continuousAt_symm hη), by
      simp only [g, h, hηP.2, (Φ j).right_inv hη]⟩
  obtain ⟨b, hb⟩ : ∃ b, HasOrder (fun η => h η - z₀) 0 b := by
    refine exists_hasOrder ?_
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with η hη hne
    exact ⟨hη.2.1.sub continuousAt_const, fun e => hne (by
      rw [mem_singleton_iff, ← hη.2.2, sub_eq_zero.1 e, hg0])⟩
  have hht : Tendsto h (𝓝[≠] 0) (𝓝 z₀) :=
    (hev.self_of_nhds.2.1.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hh0])
  have hone : HasOrder (fun η : ℂ => η) 0 1 := by
    simpa using hasOrder_sub_pow (0 : ℂ) 1
  have hab : (1 : ℤ) = a * b := hone.unique ((ha.comp hb hht).congr (by
    filter_upwards [nhdsWithin_le_nhds hev] with η hη
    exact hη.2.2.symm))
  have hgt : Tendsto g (𝓝[≠] z₀) (𝓝 0) :=
    (hgc.self_of_nhds.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hg0])
  have hp : HasOrder (fun η : ℂ => η ^ n j) 0 (n j) := by
    simpa using hasOrder_sub_pow (0 : ℂ) (n j)
  have hna : m = n j * a := hv.unique
    ((hp.comp (ha.congr (Eventually.of_forall fun z => sub_zero _)) hgt).congr (by
      filter_upwards [nhdsWithin_le_nhds hGs] with z hz
      rw [(hs.value j _ hz).2]
      simp only [g, add_sub_cancel_left]))
  have hapos : 0 < a := by
    by_contra! hle
    exact hm.not_ge (hna ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
  rwa [Int.eq_one_of_mul_eq_one_right hapos.le hab.symm] at ha

/-- **The orders over one point.**  The resultant with a point off the curves has for order the sum
of the orders with which the cycles take it. -/
theorem IsCycleSystem.exists_resultant_order (hs : IsCycleSystem H J Pm Pp E u v c r q n Φ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hw : IsTautological H Pm Pp u v w)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hc : c.re ∈ Ioo (0 : ℝ) 1) {b : H.Surface} (hb : b ∉ H.alphaSet ∪ H.betaSet) {Fb : ℂ → ℂ}
    (hFbc : ContinuousOn Fb (closedBall 0 1))
    (hFb : IsGlued (closedBall 0 1) (diskExtension w)
      (fun _ => SymmetricProductSpace.mk fun _ : Fin 1 => b)
      (fun φ z => resultant φ.1 (diskExtension w z) (SymmetricProductSpace.mk fun _ : Fin 1 => b))
      Fb) :
    ∃ l : Fin K → ℤ, HasOrder Fb (stripMap c) (∑ j, l j) ∧
      ∀ j, (u (q j) ≠ b → l j = 0) ∧ (u (q j) = b →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface, b ∈ φ.source →
          HasOrder (fun η => φ (u ((Φ j).symm η)) - φ b) 0 (l j)) := by
  classical
  have := h.source.1
  have := h.source.2
  set M := commonPower n
  have hM : 0 < M := Finset.prod_pos fun i _ => hs.pos i
  obtain ⟨e⟩ : Nonempty (Fin H.genus ≃ Σ j, Fin (n j)) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [hs.sum_eq])).symm⟩
  obtain ⟨φ, hφ, hφs⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
    (n := ω) (M := H.Surface) (F := insert b (range fun j => u (q j)))
    ((finite_range _).insert b)
  have hbs : b ∈ φ.source := hφs (mem_insert _ _)
  have hsrc : ∀ j, u (q j) ∈ φ.source := fun j => hφs (mem_insert_of_mem _ ⟨j, rfl⟩)
  have hU0 : ∀ j, u ((Φ j).symm 0) = u (q j) := fun j => by
    rw [← (hs.centre j).2, (Φ j).left_inv (hs.centre j).1]
  have hUc : ∀ j, ∀ᶠ η in 𝓝 (0 : ℂ), ContinuousAt (fun η => u ((Φ j).symm η)) η ∧
      u ((Φ j).symm η) ∈ φ.source := fun j => by
    have hc' : ∀ η ∈ ball (0 : ℂ) r, ContinuousAt (fun η => u ((Φ j).symm η)) η := fun η hη =>
      (hs.curve j).smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hη)
    exact ((eventually_mem_set.2 (ball_mem_nhds _ hs.r_pos)).mono hc').and
      ((hc' 0 (mem_ball_self hs.r_pos)).eventually_mem
        (φ.open_source.mem_nhds (by rw [hU0]; exact hsrc j)))
  -- one cycle
  have hl : ∀ j, ∃ l : ℤ, (u (q j) ≠ b → l = 0) ∧
      HasOrder (fun η => φ (u ((Φ j).symm η)) - φ b) 0 l ∧ (u (q j) = b →
        ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface, b ∈ ψ.source →
          HasOrder (fun η => ψ (u ((Φ j).symm η)) - ψ b) 0 l) := by
    intro j
    by_cases he : u (q j) = b
    · have hne : ¬ (fun η => u ((Φ j).symm η)) =ᶠ[𝓝 0] fun _ => b := fun heq =>
        ((infinite_of_mem_nhds (0 : ℂ) (inter_mem heq (ball_mem_nhds _ hs.r_pos))).image
          ((Φ j).symm.injOn.mono fun η hη => hs.ball_subset j hη.2))
          ((h.finite_fibre hJ hb).subset (by
            rintro _ ⟨η, ⟨hη, -⟩, rfl⟩
            exact hη))
      obtain ⟨m, -, hord, -⟩ := exists_hasOrder_difference (hs.curve j)
        (isSurfaceCurveOn_const (hs.curve j) b) (mem_ball_self hs.r_pos)
        ((hU0 j).trans he) hne
      have hall : ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface, b ∈ ψ.source →
          HasOrder (fun η => ψ (u ((Φ j).symm η)) - ψ b) 0 m := fun ψ hψ hψb =>
        ((hord ψ hψ (by simpa [hU0, he] using hψb)).const_mul
          (neg_ne_zero.2 one_ne_zero)).congr
            (Eventually.of_forall fun η => by simp)
      exact ⟨m, fun hne' => absurd he hne', hall φ hφ hbs, fun _ => hall⟩
    · refine ⟨0, fun _ => rfl, hasOrder_zero_of_ne ?_ ?_, fun e' => absurd e' he⟩
      · filter_upwards [hUc j] with η hη
        exact ((φ.continuousAt hη.2).comp (f := fun η => u ((Φ j).symm η)) hη.1).sub
          continuousAt_const
      · exact fun e' => he (φ.injOn (hsrc j) hbs (by rw [← hU0]; exact sub_eq_zero.1 e'))
  choose l hl0 hlφ hlall using hl
  refine ⟨l, ?_, fun j => ⟨hl0 j, hlall j⟩⟩
  -- one sheet
  set T : (Σ j, Fin (n j)) → ℂ → H.Surface := fun a η => u (sheet n Φ a η)
  have hsheet : ∀ a : Σ j, Fin (n j),
      HasOrder (fun η => φ b - φ (T a η)) 0 (l a.1 * (M / n a.1 : ℕ)) := by
    intro a
    have hd : 0 < M / n a.1 := (hs.mul_cofactor a.1).2.1
    set ξ := Complex.exp (2 * Real.pi * Complex.I / n a.1) ^ (a.2 : ℕ)
    have hξ : ξ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have ht : Tendsto (fun η : ℂ => ξ * η ^ (M / n a.1)) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun η : ℂ => ξ * η ^ (M / n a.1) := by fun_prop
      simpa [zero_pow hd.ne'] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (((hlφ a.1).comp (((hasOrder_sub_pow (0 : ℂ) (M / n a.1)).const_mul hξ).congr
      (Eventually.of_forall fun η => by simp)) ht).const_mul
        (neg_ne_zero.2 one_ne_zero)).congr (Eventually.of_forall fun η => by simp [T, sheet, ξ, M])
  -- near the point
  set z : ℂ → ℂ := fun η => stripMap (c + η ^ M)
  have ht : Tendsto (fun η : ℂ => c + η ^ M) (𝓝 0) (𝓝 c) := by
    have : Continuous fun η : ℂ => c + η ^ M := by fun_prop
    simpa [zero_pow hM.ne'] using this.tendsto 0
  have hzc : ∀ᶠ η in 𝓝 (0 : ℂ), ContinuousAt z η ∧ z η ∈ ball (0 : ℂ) 1 := by
    filter_upwards [ht.eventually (eventually_mem_set.2
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hc))] with η hη
    exact ⟨(hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hη.1.le hη.2.le)).continuousAt.comp
      (f := fun η : ℂ => c + η ^ M) (by fun_prop), mem_ball_zero_iff.2 (norm_stripMap_lt hη.1 hη.2)⟩
  obtain ⟨sb, hsb, -, hFbs⟩ := hFb
  have hev : ∀ᶠ η in 𝓝 (0 : ℂ), diskExtension w (z η) =
      SymmetricProductSpace.mk (fun i => T (e i) η) ∧ (ContinuousAt z η ∧ z η ∈ ball (0 : ℂ) 1) ∧
        ∀ a, T a η ∈ φ.source :=
    (hs.eventually_points hw hc e).and (hzc.and
      (eventually_all.2 fun a => (hs.eventually_chart hsrc a).mono fun η hη => hη.2))
  have hdom : ∀ η, diskExtension w (z η) = SymmetricProductSpace.mk (fun i => T (e i) η) →
      (∀ a, T a η ∈ φ.source) → z η ∈ chartDomain (diskExtension w)
        (fun _ => SymmetricProductSpace.mk fun _ : Fin 1 => b) ⟨φ, hφ⟩ := fun η h1 h2 =>
    ⟨fun p hp => by rw [h1] at hp; obtain ⟨i, rfl⟩ := mem_points_mk.1 hp; exact h2 _,
      fun p hp => by obtain ⟨i, rfl⟩ := mem_points_mk.1 hp; exact hbs⟩
  have hunit : HasOrder (fun η => sb ⟨φ, hφ⟩ (z η)) 0 0 := by
    refine hasOrder_zero_of_ne ?_ ?_
    · filter_upwards [hev] with η ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ((hsb _ _ (ball_subset_closedBall h3) (hdom η h1 h4)).1.continuousAt
        (closedBall_mem_nhds_of_mem h3)).comp h2
    · obtain ⟨h1, ⟨-, h3⟩, h4⟩ := hev.self_of_nhds
      exact (hsb _ _ (ball_subset_closedBall h3) (hdom 0 h1 h4)).2
  have hprod := hunit.mul (hasOrder_prod Finset.univ (a := (0 : ℂ))
    (G := fun i η => φ b - φ (T (e i) η)) (m := fun i => l (e i).1 * (M / n (e i).1 : ℕ))
    fun i _ => hsheet (e i))
  rw [zero_add, Equiv.sum_comp e (fun a => l a.1 * ((M / n a.1 : ℕ) : ℤ))] at hprod
  have hsum : ∑ a : Σ j, Fin (n j), l a.1 * ((M / n a.1 : ℕ) : ℤ) = M * ∑ j, l j := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_left_comm, ← Nat.cast_mul, (hs.mul_cofactor j).2.2, mul_comm]
  rw [hsum] at hprod
  obtain ⟨P, hP, hPm⟩ := exists_order_of_pullback hc hFbc hM (hprod.congr (by
    filter_upwards [nhdsWithin_le_nhds hev] with η ⟨h1, ⟨_, h3⟩, h4⟩
    show Fb (z η) = _
    rw [hFbs _ _ (ball_subset_closedBall h3) (hdom η h1 h4)]
    simp only [h1, resultant, pairProd_mk, Fin.prod_univ_one]))
  rwa [mul_left_cancel₀ (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0) hPm]

/-- **The coefficient of the domain** off the curves is the sum of the orders at the preimages. -/
theorem exists_preimage_orders (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    {dom : H.Surface → ℤ} (hdom : H.IsDomain u dom) {b : H.Surface}
    (hb : b ∉ H.alphaSet ∪ H.betaSet) :
    ∃ ord : X → ℤ, dom b = ∑ᶠ q ∈ u ⁻¹' {b}, ord q ∧
      ∀ q, u q = b → ∀ (G : ℂ → X) (P : X → ℂ) (z₀ : ℂ), G z₀ = q →
        (∀ᶠ z in 𝓝 z₀, ContinuousAt G z ∧ P (G z) = z) →
        (∀ᶠ p in 𝓝 q, ContinuousAt P p ∧ G (P p) = p) → ∀ m : ℤ, 0 < m →
        HasOrder (fun z => v (G z) - v q) z₀ m →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface, b ∈ φ.source →
          HasOrder (fun z => φ (u (G z)) - φ b) z₀ (ord q) := by
  classical
  have := h.source.1
  have := h.source.2
  have hfin := h.finite_fibre hJ hb
  have hin : ∀ q, u q = b → q ∉ Pm ∪ Pp ∧ (v q).re ∈ Ioo (0 : ℝ) 1 := fun q hq => by
    have hnb := h.notMem_boundary (q := q) (by rwa [hq])
    exact ⟨fun hP => hnb (h.punctures.2.1 (Or.inl hP)), h.isStripMap.re_mem_Ioo hnb⟩
  obtain ⟨Fb, hFbc, hFb⟩ := exists_isGlued_resultant
    (isCompact_closedBall (0 : ℂ) 1) (fun z hz t ht =>
      (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one) hz ht)
    (MultiplicityUnique.continuousOn_diskExtension w)
    (continuousOn_const (c := SymmetricProductSpace.mk fun _ : Fin 1 => b))
  -- over one point
  have hloc : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → ∃ ord : X → ℤ,
      HasOrder Fb (stripMap c) (∑ q ∈ hfin.toFinset with v q = c, ord q) ∧
      ∀ q, u q = b → v q = c → ∀ (G : ℂ → X) (P : X → ℂ) (z₀ : ℂ), G z₀ = q →
        (∀ᶠ z in 𝓝 z₀, ContinuousAt G z ∧ P (G z) = z) →
        (∀ᶠ p in 𝓝 q, ContinuousAt P p ∧ G (P p) = p) → ∀ m : ℤ, 0 < m →
        HasOrder (fun z => v (G z) - v q) z₀ m →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface, b ∈ φ.source →
          HasOrder (fun z => φ (u (G z)) - φ b) z₀ (ord q) := by
    intro c hc
    obtain ⟨r, K, q', n, Φ, hs⟩ := exists_cycles h hJ hc
    obtain ⟨l, hl, hlj⟩ := hs.exists_resultant_order h hw hJ hc hb hFbc hFb
    obtain ⟨hinj, hrange⟩ := hs.fibre_eq
    refine ⟨Function.extend q' l 0, ?_, fun q hq hvq G P z₀ hG0 hG hP m hm hv φ hφ hbφ => ?_⟩
    · have hset : hfin.toFinset.filter (fun q => v q = c) =
          (Finset.univ.filter fun j => u (q' j) = b).image q' := by
        ext p
        simp only [Finset.mem_filter, Finite.mem_toFinset, mem_preimage, mem_singleton_iff,
          Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hp, hvp⟩ => ?_, ?_⟩
        · obtain ⟨j, rfl⟩ := hrange.subset ⟨(hin p hp).1, hvp⟩
          exact ⟨j, hp, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨hj, (hrange.superset (mem_range_self j)).2⟩
      rwa [hset, Finset.sum_image hinj.injOn, Finset.sum_congr rfl fun j _ =>
        hinj.extend_apply l 0 j,
        Finset.sum_filter_of_ne fun j _ hne => not_not.1 fun e => hne ((hlj j).1 e)]
    · obtain ⟨j, rfl⟩ := hrange.subset ⟨(hin q hq).1, hvq⟩
      rw [hinj.extend_apply]
      rw [hvq] at hv
      obtain ⟨hGc, -⟩ := hG.self_of_nhds
      have hone := hs.hasOrder_coordinate hG hP hG0 hm hv
      have hGs : ∀ᶠ z in 𝓝 z₀, G z ∈ (Φ j).source :=
        hGc.eventually_mem ((Φ j).open_source.mem_nhds (hG0 ▸ (hs.centre j).1))
      have hgt : Tendsto (fun z => Φ j (G z)) (𝓝[≠] z₀) (𝓝 0) :=
        ((((Φ j).continuousAt hGs.self_of_nhds).comp (f := G) hGc).tendsto.mono_left
          nhdsWithin_le_nhds).trans (by rw [Function.comp_apply, hG0, (hs.centre j).2])
      have := ((hlj j).2 hq φ hφ hbφ).comp
        (hone.congr (Eventually.of_forall fun z => sub_zero _)) hgt
      rw [mul_one] at this
      refine this.congr ?_
      filter_upwards [nhdsWithin_le_nhds hGs] with z hz
      rw [(Φ j).left_inv hz]
  choose! ord hord hordc using hloc
  refine ⟨fun q => ord (v q) q, ?_, fun q hq => hordc _ (hin q hq).2 q hq rfl⟩
  set C := hfin.toFinset.image v
  have hC : ∀ c ∈ C, c.re ∈ Ioo (0 : ℝ) 1 := fun c hc => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    exact (hin q (hfin.mem_toFinset.1 hq)).2
  have hinjC : InjOn stripMap ↑C := fun a ha a' ha' e => by
    rw [← stripInv_stripMap (Ioo_subset_Icc_self (hC a ha)), e,
      stripInv_stripMap (Ioo_subset_Icc_self (hC a' ha'))]
  have h1 := (hasWindingAt_iff_of_isGlued hFb).1 (hasWindingAt_domain h hw hJ hdom hb)
  have h2 := hasWinding_sum_order (C.image stripMap) (fun z hz => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
      exact norm_stripMap_lt (hC c hc).1 (hC c hc).2)
    (fun z => ∑ q ∈ hfin.toFinset with v q = stripInv z, ord (stripInv z) q) (g := Fb)
    (fun z hz hzD => by
      refine ⟨hFbc z hz, fun h0 => ?_⟩
      obtain ⟨ψ, hψ, hs₁, hs₂⟩ := exists_chart_two (diskExtension w z)
        (SymmetricProductSpace.mk fun _ : Fin 1 => b)
      obtain ⟨a, ha, ha'⟩ := (resultant_eq_zero_iff (φ := ψ) hs₁ hs₂).1
        ((hFb.eq_zero_iff (φ := ⟨ψ, hψ⟩) hz ⟨hs₁, hs₂⟩).1 h0)
      obtain ⟨i, rfl⟩ := mem_points_mk.1 ha'
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
      · obtain ⟨q, -, hvq, huq⟩ := (mem_points_iff h hw hlt _).1 ha
        exact hzD (Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨q, hfin.mem_toFinset.2 huq, hvq⟩,
          FloerAnalysis.StripDisc.stripMap_stripInv (fun e => by simp [e] at hlt)
            fun e => by simp [e] at hlt⟩)
      · exact notMem_points_sphere h hw hb heq ha)
    fun z hz => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
      rw [stripInv_stripMap (Ioo_subset_Icc_self (hC c hc))]
      exact hord c (hC c hc)
  rw [h1.unique h2, Finset.sum_image hinjC, finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← Finset.sum_fiberwise_of_maps_to (t := C) (g := v) fun q hq => Finset.mem_image_of_mem _ hq]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [stripInv_stripMap (Ioo_subset_Icc_self (hC c hc))]
  exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]

end BorderedFloer.Strips.Adjunction
