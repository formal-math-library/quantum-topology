/-
Cut-off functions for labels that depend on a further parameter.
-/
import Canon.Lemmas.BareCurves.CriticalPoints
import Canon.Lemmas.BareCurves.Exact.HeldCurves
import Canon.Lemmas.BareCurves.Freezing.Shell
import Canon.Lemmas.BareCurves.MeanSolutions

/-!
# Cut-off functions for homotopies of labels

The labels of a path of perturbations depend on a further parameter.  A function that is continuous
along nearly holomorphic maps is one near given curves; where it is not zero, the curves for all
these labels have the properties that hold near the given ones.

## Main result

* `BareCurves.IsTamedFamily.exists_cutoff`: **the cut-off function**.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {ε : ℝ}

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Finite sets of nearly holomorphic maps are compact. -/
theorem exists_le_nearbyAt_of_finite {S : Set (ℝ × BareMap (range i))} (hS : S.Finite)
    (h : ∀ z ∈ S, IsNearlyHolomorphic (σ z.1) (J z.1) z.2) (g : Ultrafilter (ℝ × BareMap (range i)))
    (hg : S ∈ g) : ∃ z ∈ S, ↑g ≤ nearbyAt σ J z.1 z.2 := by
  obtain ⟨z, hz, rfl⟩ := g.eq_pure_of_finite_mem hS hg
  refine ⟨z, hz, le_iSup_of_le ∅ ?_⟩
  have h1 := map_mono (m := fun q : ℝ × Σ v : BareMap (range i), z.2.carrier → v.carrier =>
    (q.1, q.2.1)) (prod_mono (pure_le_nhds z.1) (pure_le_nearly (h z hz) ∅))
  rwa [prod_pure_pure, map_pure] at h1

/-- **Cut-off functions.**  The labels `D` depend on a further parameter `x` in the unit interval.
Let the curves for these labels near the maps `u j` have the property `p`.  Then a function that is
continuous along nearly holomorphic maps is one near the maps `u j`, and all curves for the labels
where it is not zero have the property `p`. -/
theorem IsTamedFamily.exists_cutoff (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m (Icc 0 1) ε) {N n : ℕ} {R : Fin N → EndoField E X}
    (hR : IsTemplate (range i) R)
    (D : Labels (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i) n (Fin N → ℝ))
    (hD : ∀ x u k p y, IsUnit (1 + ∑ j, D.label x u k p j • structureAt (R j) y : E →L[ℝ] E))
    (hDε : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p y,
      IsWithin (σ t) (J t) ε y (movedField R (J₀ t) (D.label (x, t) u k p) y) (J t y))
    {r : ℕ} {t : Fin r → ℝ} {u : Fin r → BareMap (range i)}
    (hu : ∀ j, IsNearlyHolomorphic (σ (t j)) (J (t j)) (u j))
    (hu' : ∀ j p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (u j).toFun p))
    {p : ℝ × BareMap (range i) → Prop}
    (hp : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, ∀ P,
      ∀ᶠ q in 𝓝 x ×ˢ (𝓝 (t j) ×ˢ nearly (σ (t j)) (J (t j)) (u j) P), q.1 ∈ Icc (0 : ℝ) 1 →
        q.2.1 ∈ Icc (0 : ℝ) 1 → m ≤ eulerCharacteristic q.2.2.1.carrier →
        (∃ a ∈ 𝒜, HasClass (range i) q.2.2.1.toFun a) →
        (∃ k, q.2.2.1.IsHolomorphic fun p =>
          movedField R (J₀ q.2.1) (D.label (q.1, q.2.1) q.2.2.1 k p)) → p (q.2.1, q.2.2.1)) :
    ∃ g : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) g ∧
      (∀ t v, g t v ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, ∀ᶠ q in @nhds _ (mapTopology σ J (range i)) (t j, u j), g q.1 q.2 = 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : BareMap (range i),
        m ≤ eulerCharacteristic v.carrier → (∃ a ∈ 𝒜, HasClass (range i) v.toFun a) → ∀ k,
          v.IsHolomorphic (fun p => movedField R (J₀ t) (D.label (x, t) v k p)) → g t v ≠ 0 →
            p (t, v) := by
  have hJ₀ (t) := (h.isSmoothFamily' t).isAlmostComplexStructure
  have hself (x : ℝ × ℝ) (u k p y) : (movedField R (J₀ x.2) (D.label x u k p) y).comp
      (movedField R (J₀ x.2) (D.label x u k p) y) = -ContinuousLinearMap.id ℝ _ :=
    conjugateStructure_mul_self (E := E) (hD x u k p y) ((hJ₀ x.2).comp_self y)
  -- the curves without the property
  let B : Set (ℝ × BareMap (range i)) := {z | ¬p z ∧ ∃ x ∈ Icc (0 : ℝ) 1, ∃ k,
    IsCurveWithin σ J 𝒜 m (Icc 0 1) ε z.1 z.2
      fun p => movedField R (J₀ z.1) (D.label (x, z.1) z.2 k p)}
  let Q : Type 1 := {q : ℝ → BareMap (range i) → ℝ // IsMapContinuous σ J (range i) q ∧
    (∀ t v, q t v ∈ Icc (0 : ℝ) 1) ∧
    ∀ j, ∀ᶠ z in @nhds _ (mapTopology σ J (range i)) (t j, u j), q z.1 z.2 = 1}
  let ℱ (q : Q) : Filter (ℝ × BareMap (range i)) := 𝓟 {z ∈ B | q.1 z.1 z.2 ≠ 0}
  by_contra hno
  have hne (q : Q) : (ℱ q).NeBot := by
    refine principal_neBot_iff.2 (nonempty_iff_ne_empty.2 fun hq => hno ⟨q.1, q.2.1, q.2.2.1,
      q.2.2.2, fun x hx t ht v hm hcl k hv hqv => by_contra fun hpv => ?_⟩)
    exact eq_empty_iff_forall_notMem.1 hq (t, v) ⟨⟨hpv, x, hx, k, ht, hself (x, t) v k,
      fun p => hDε x hx t ht v k p _, hv, hm, hcl⟩, hqv⟩
  have : Nonempty Q := ⟨fun _ _ => 1, fun _ _ _ => tendsto_const_nhds, fun _ _ => by simp,
    fun _ => .of_forall fun _ => rfl⟩
  have hdir : Directed (· ≥ ·) ℱ := fun q q' => by
    refine ⟨⟨fun t v => q.1 t v * q'.1 t v, fun t u P => (q.2.1 t u P).mul (q'.2.1 t u P),
      fun t v => unitInterval.mul_mem (q.2.2.1 t v) (q'.2.2.1 t v), fun j => ?_⟩,
      principal_mono.2 fun z hz => ⟨hz.1, left_ne_zero_of_mul hz.2⟩,
      principal_mono.2 fun z hz => ⟨hz.1, right_ne_zero_of_mul hz.2⟩⟩
    filter_upwards [q.2.2.2 j, q'.2.2.2 j] with z hz hz'
    rw [hz, hz', one_mul]
  have := iInf_neBot_of_directed' hdir hne
  let g := Ultrafilter.of (⨅ q, ℱ q)
  have hg (q : Q) : {z ∈ B | q.1 z.1 z.2 ≠ 0} ∈ g :=
    Ultrafilter.of_le _ (mem_iInf_of_mem q (mem_principal_self _))
  have hgB : B ∈ g := mem_of_superset (hg (Classical.arbitrary Q)) fun z hz => hz.1
  obtain ⟨_, -, _, -, k₁, -⟩ := g.nonempty_of_mem hgB
  have : Nonempty (Fin n) := ⟨k₁⟩
  choose! x hx k hk using fun z (hz : z ∈ B) => hz.2
  -- their limit
  obtain ⟨t₀, ht₀, v, P, l, hl, hlv, hm, hcl⟩ := hlim.exists_tendsto g Prod.fst Prod.snd
    (fun z p => movedField R (J₀ z.1) (D.label (x z, z.1) z.2 (k z) p)) (mem_of_superset hgB hk)
  obtain ⟨x₀, hx₀, hgx⟩ := isCompact_Icc.ultrafilter_le_nhds (g.map x)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (mem_of_superset hgB hx)))
  have hlg : Tendsto (fun q : Σ z : ℝ × BareMap (range i), v.carrier → z.2.carrier => q.1) l g := by
    rw [← hl]
    exact tendsto_map
  have hlx : Tendsto (fun q : Σ z : ℝ × BareMap (range i), v.carrier → z.2.carrier => x q.1) l
      (𝓝 x₀) := Tendsto.comp (g := x) hgx hlg
  have hq : Tendsto (fun q : Σ z : ℝ × BareMap (range i), v.carrier → z.2.carrier =>
      ((x q.1, q.1.1), (⟨q.1.2, q.2⟩ : Σ v' : BareMap (range i), v.carrier → v'.carrier))) l
      (𝓝 (x₀, t₀) ×ˢ nearly (σ t₀) (J t₀) v P) :=
    (hlx.prodMk_nhds (tendsto_fst.comp hlv)).prodMk (tendsto_snd.comp hlv)
  obtain ⟨k₀, hk₀⟩ := D.exists_tendsto_near l hq fun q => k q.1
  have hv : v.IsHolomorphic fun p => movedField R (J₀ t₀) (D.label (x₀, t₀) v k₀ p) := by
    refine hlim.isHolomorphic l (fun q => q.1.1) (fun q => q.1.2)
      (fun q p => movedField R (J₀ q.1.1) (D.label (x q.1, q.1.1) q.1.2 (k q.1) p))
      (hlg.eventually (mem_of_superset hgB hk)) t₀ ht₀ v P (fun q => q.2) hlv _
      (hself (x₀, t₀) v k₀)
      (hR.contMDiff_movedField (hJ₀ t₀) (D.contMDiff (x₀, t₀) v k₀) fun p y => hD (x₀, t₀) v k₀ p y)
      fun O hO hPO K hK δ hδ => ?_
    have h1 := h.eventually_forall_isWithin_movedField hR
      (isCompact_range (D.contMDiff (x₀, t₀) v k₀).continuous) (by
        rintro _ ⟨p, rfl⟩ y
        exact hD (x₀, t₀) v k₀ p y) t₀ hK hδ
    rw [nhds_prod_eq] at h1
    obtain ⟨S, hS, S', hS', h1⟩ := eventually_prod_iff.1 h1
    obtain ⟨η, hη, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hS'
    have h3 : {y : ((ℝ × ℝ) × Σ v' : BareMap (range i), v.carrier → v'.carrier) × Fin n | ∀ p ∉ O,
        ‖D.label y.1.1 y.1.2.1 y.2 (y.1.2.2 p) - D.label (x₀, t₀) v k₀ p‖ ≤ η} ∈
          D.near (x₀, t₀) v k₀ P :=
      Labels.mem_near.2 ⟨O, hO, hPO, η, hη, .of_forall fun q l h => h⟩
    filter_upwards [(tendsto_fst.comp hlv).eventually hS, hk₀ h3] with q h4 h5 p hp y hy
    have h6 := h1 h4 (h2 (mem_closedBall_zero_iff.2 (h5 p hp))) _ (mem_range_self p) y hy
    rwa [add_sub_cancel] at h6
  have hvC : IsCurveWithin σ J 𝒜 m (Icc 0 1) ε t₀ v
      fun p => movedField R (J₀ t₀) (D.label (x₀, t₀) v k₀ p) :=
    ⟨ht₀, hself (x₀, t₀) v k₀, fun p => hDε x₀ hx₀ t₀ ht₀ v k₀ p _, hv, hm, hcl⟩
  by_cases hj : ∃ j, t j = t₀ ∧ v.IsIsomorphic (u j)
  · obtain ⟨j, rfl, e, he, hev⟩ := hj
    have h1 : Tendsto (fun q : Σ z : ℝ × BareMap (range i), v.carrier → z.2.carrier =>
        (x q.1, q.1.1, (⟨q.1.2, fun p => q.2 (e.symm p)⟩ :
          Σ v' : BareMap (range i), (u j).carrier → v'.carrier))) l
        (𝓝 x₀ ×ˢ (𝓝 (t j) ×ˢ nearly (σ (t j)) (J (t j)) (u j) (P.map e.toEquiv.toEmbedding))) :=
      hlx.prodMk ((tendsto_fst.comp hlv).prodMk (tendsto_inf.2
        ⟨(BareMap.tendsto_exactApproach he hev P).comp
          ((tendsto_snd.comp hlv).mono_right inf_le_left), tendsto_principal.2
            ((tendsto_snd.comp hlv).eventually (mem_inf_of_right fun q hq => hq))⟩))
    obtain ⟨q, hq, hqB⟩ := ((h1.eventually (hp j x₀ hx₀ _)).and (hlg.eventually hgB)).exists
    have h2 := hk q.1 hqB
    exact hqB.1 (hq (hx _ hqB) h2.mem h2.le_eulerCharacteristic h2.exists_hasClass
      ⟨_, h2.isHolomorphic⟩)
  · let A : Set (ℝ × BareMap (range i)) := range fun j => (t j, u j)
    have hA : ∀ z ∈ A, IsNearlyHolomorphic (σ z.1) (J z.1) z.2 := by
      rintro _ ⟨j, rfl⟩
      exact hu j
    have hA' : ∀ z ∈ ({(t₀, v)} : Set (ℝ × BareMap (range i))),
        IsNearlyHolomorphic (σ z.1) (J z.1) z.2 := by
      rintro _ rfl
      exact hlim.isNearlyHolomorphic _ _ _ hvC
    obtain ⟨q, hq, hq01, hq1, hq0⟩ := BareCurves.exists_isMapContinuous_zero_one
      h.isSmoothEmbedding h.isSmoothFamily h.isTamed h.isContinuousFamily h.isLagrangianEmbedding
      h.isClosed_range (exists_le_nearbyAt_of_finite (finite_range _) hA)
      (exists_le_nearbyAt_of_finite (finite_singleton _) hA')
      (fun z hz => hz.elim (hA z) (hA' z)) (by
        rintro _ (⟨j, rfl⟩ | rfl) a ha
        · exact .of_forall fun q => hu' j q
        · exact eventually_injective_curveDeriv_of_isHolomorphic
            (fun p a => DFunLike.congr_fun (hself (x₀, t₀) v k₀ p _) a)
            ((hR.contMDiff_movedField (hJ₀ t₀) (D.contMDiff (x₀, t₀) v k₀)
              fun p y => hD (x₀, t₀) v k₀ p y).comp (contMDiff_id.prodMk hv.1)) hv ha) (by
        rintro _ _ _ ⟨j, hj'⟩ hv' huv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj'
        obtain ⟨h1, rfl⟩ := Prod.mk.inj hv'
        exact hj ⟨j, h1, huv.symm⟩)
    let := mapTopology σ J (range i)
    obtain ⟨U, hUq, hU, hvU⟩ := _root_.mem_nhds_iff.1 (hq0 (t₀, v) rfl)
    obtain ⟨z, hz, hzq⟩ := ((hlv.eventually (hU _ hvU P)).and (hlg.eventually
      (hg ⟨q, hq, hq01, fun j => hq1 _ (mem_range_self j)⟩))).exists
    exact hzq.2 (hUq hz)

end BareCurves
