/-
The count of the curves in the standard tube exists.
-/
import Canon.Lemmas.BareCurves.Tube.Product
import Canon.Lemmas.BareCurves.Tube.Separation
import Canon.Lemmas.BareCurves.Tube.TubeSeries

/-!
# The count of the tube exists

The coefficients of the count are the values of products of functions of links that tell the closed
idempotents apart.

## Main results

* `BareCurves.exists_separating_powerSeries`
* `BareCurves.exists_isTubeCount`
-/

open AlgebraicTopology Filter HahnSeries Manifold Set SkeinCount Topology
open Homfly hiding thickening
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

variable {closes : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}

/-- A Laurent series has a first coefficient. -/
private theorem exists_forall_coeff_eq_zero (x : ℚ⸨X⸩) : ∃ p : ℤ, ∀ j < p, x.coeff j = 0 := by
  by_cases hx : x = 0
  · exact ⟨0, fun j _ => by rw [hx, HahnSeries.coeff_zero]⟩
  · exact ⟨x.order, fun j hj => HahnSeries.coeff_eq_zero_of_lt_order hj⟩

private theorem smul_single_one (r : ℚ) (a : ℤ) : r • (single a 1 : ℚ⸨X⸩) = single a r :=
  (map_smul (single.linearMap (R := ℚ) (V := ℚ) a) r 1).symm.trans
    (congrArg (single a) (mul_one r))

/-- A sum over a combination, term by term. -/
private theorem sum_sum_single {α V : Type*} [AddCommGroup V] (h : α → ℚ →+ V) {m : ℕ}
    (x : Fin m → α) (r : Fin m → ℚ) :
    (∑ j, Finsupp.single (x j) (r j)).sum (fun p s => h p s) = ∑ j, h (x j) (r j) := by
  rw [← Finsupp.liftAddHom_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => Finsupp.liftAddHom_apply_single h _ _

/-- **A separating family** of functions of links in the annulus with power series as values. -/
theorem exists_separating_powerSeries (k : ℕ) : ∃ (m : ℕ) (a : ℚ⟦X⟧ˣ)
    (b : Fin m → ClosedLink Annulus.region → ℚ⟦X⟧) (A : YoungDiagram → Fin m → ℚ⸨X⸩),
      (∀ j, IsSkeinValue (fun _ => ()) (fun _ => a) (PowerSeries.X : ℚ⟦X⟧) (b j)) ∧
      ∀ χ, IsBraidCharacter k χ → ∀ μ : YoungDiagram, μ.card = k → ∀ (β : Braid.BraidGroup k) D,
        Quot.mk _ D = Annulus.closureClass β →
          ∑ j, A μ j * (b j D : ℚ⸨X⸩) = (χ β μ : ℚ⟦X⟧) := by
  obtain ⟨m, a', g, A, ⟨a, ha⟩, h1, h2, h3⟩ := exists_separating k
  choose b hb using h2
  refine ⟨m, a, b, A, fun j => (isSkeinValue_comp_iff (ψ := HahnSeries.ofPowerSeries ℤ ℚ)
    HahnSeries.ofPowerSeries_injective).1 ?_, by simpa only [hb] using h3⟩
  have h : Units.map (HahnSeries.ofPowerSeries ℤ ℚ : ℚ⟦X⟧ →* ℚ⸨X⸩) a = a' := Units.ext ha
  simpa only [HahnSeries.ofPowerSeries_X, h, hb] using h1 j

/-- Functions of links that tell the closed idempotents apart have a value for the curves in the
tube. -/
private theorem exists_series (hcl : IsSpinTest closes) (k : ℕ) : ∃ (m : ℕ)
    (Φ : Fin m → Fin m → ClosedLink tubeRegion → ℚ⟦X⟧) (A : YoungDiagram → Fin m → ℚ⸨X⸩)
    (Y : Fin m → Fin m → ℚ⸨X⸩),
    (∀ i j {l c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}, 0 < l → IsProductForm c c' σ →
      ∃ f, IsBoundaryFunction (Φ i j) l f ∧ ∀ n,
        IsValue closes (areaClass σ (k * (2 * Real.pi * Real.log 2 * c))) n σ (productStructure l 1)
          (fun u => truncLT (1 - n) (f u)) (truncLT (1 - n) (Y i j))) ∧
    ∀ χ, IsBraidCharacter k χ → ∀ μ ν : YoungDiagram, μ.card = k → ν.card = k →
      ∀ (u : BareMap (range tubeBrane)) (β β' : Braid.BraidGroup k), HasBraids u β β' →
        ∃ L, IsBoundaryLink tubeBrane (fun _ => vertical) u.toFun L ∧
          ∑ i, ∑ j, A μ i * A ν j * (Φ i j L : ℚ⸨X⸩) = (χ β μ * χ β' ν : ℚ⟦X⟧) := by
  obtain ⟨m, a, b, A, h4, h3⟩ := exists_separating_powerSeries k
  choose Φ h5 h6 using fun i j => exists_isSkeinValue_tube (a := fun _ => a) (h4 i) (h4 j)
  choose Y hY using fun i j => exists_tubeSeries hcl (h5 i j) k
  refine ⟨m, Φ, A, Y, fun i j => hY i j, fun χ hχ μ ν hμ hν u β β' ⟨_, _, D, L, h7, h8, h9, h10⟩ =>
    ⟨L, h10, ?_⟩⟩
  have h11 := congrArg₂ (· * ·) (h3 χ hχ μ hμ β (D 0) h7) (h3 χ hχ ν hν β' (D 1) h8)
  simp only [Finset.sum_mul_sum] at h11
  rw [map_mul, ← h11]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h6 i j D L h9, smul_eq_mul, map_mul]
  ring

/-- **The count of the tube exists.** -/
theorem exists_isTubeCount (hcl : IsSpinTest closes) : ∃ Ψ, IsTubeCount closes Ψ := by
  classical
  choose m Φ A Y h1 h2 using exists_series hcl
  refine ⟨fun μ ν => ∑ i, ∑ j, A μ.card μ i * A μ.card ν j * Y μ.card i j, fun k N => ?_⟩
  let D := (YoungDiagram.finite_setOf_card k).toFinset
  choose p hp using fun q : (YoungDiagram × YoungDiagram) × Fin (m k) × Fin (m k) =>
    exists_forall_coeff_eq_zero (A k q.1.1 q.2.1 * A k q.1.2 q.2.2)
  obtain ⟨P, hP⟩ := (((D ×ˢ D) ×ˢ Finset.univ).image p).bddBelow
  refine ⟨P + 1 - N, fun n hn l c c' σ hl hσ V _ _ f y hy G hG => ?_⟩
  choose F hF hF' using fun i j => h1 k i j hl hσ
  obtain ⟨ε, ⟨⟨-, h3⟩, h4⟩, hε⟩ := ((hy.and (eventually_all.2 fun i => eventually_all.2 fun j =>
    hF' i j n)).and self_mem_nhdsWithin).exists
  obtain ⟨Λ, h5, h6, h7⟩ := exists_family_hasBraids hcl hl hσ k n hε
  obtain ⟨⟨q, u, hu⟩, h8⟩ := h3 Λ h5 h6
  choose r hr using fun j => (h6 (u j) (hu.1 j)).2
  choose h9 h10 h11 β β' h12 using fun j => h7 (u j) (hu.1 j)
  refine ⟨∑ j, Finsupp.single (eulerCharacteristic (u j).carrier, β j, β' j) (r j), ?_, ?_,
    fun χ hχ μ ν hμ hν s hs => ?_⟩
  · refine (h8 q u r hu hr).symm.trans (.trans ?_ (sum_sum_single (fun p : ℤ × _ × _ =>
      (LinearMap.toSpanSingleton ℚ V (G p.1 p.2.1 p.2.2)).toAddMonoidHom) _ r).symm)
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (r j • ·) (hG _ _ _ (h9 j) (h10 j) (h11 j) (h12 j))
  · intro x hx
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact h11 j
  · choose L hL hL' using fun j => h2 k χ hχ μ ν hμ hν (u j) (β j) (β' j) (h12 j)
    have h13 (i i' : Fin (m k)) (s : ℤ) (hs : s < 1 - n) :
        (∑ j, r j • F i i' (u j) - Y k i i').coeff s = 0 := by
      have h14 : truncLTLinearMap ℚ (1 - n) (∑ j, r j • F i i' (u j)) =
          truncLT (1 - n) (Y k i i') := by
        rw [map_sum, ← ((h4 i i').2 Λ h5 h6).2 q u r hu hr]
        exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      rw [HahnSeries.coeff_sub, ← coeff_truncLT_of_lt hs (∑ j, r j • F i i' (u j)),
        ← coeff_truncLT_of_lt hs (Y k i i'), ← h14, coe_truncLTLinearMap, sub_self]
    have h14 : pairCoeff χ (∑ j, Finsupp.single (eulerCharacteristic (u j).carrier, β j, β' j)
        (r j)) μ ν = ∑ i, ∑ i', A k μ i * A k ν i' * ∑ j, r j • F i i' (u j) := by
      refine (sum_sum_single (fun p : ℤ × _ × _ => (AddMonoidHom.mulRight
        ((χ p.2.1 μ * χ p.2.2 ν : ℚ⟦X⟧) : ℚ⸨X⸩)).comp (HahnSeries.single.addMonoidHom (-p.1))) _
          r).trans ?_
      refine .trans (b := ∑ j, ∑ i, ∑ i', A k μ i * A k ν i' * (r j • F i i' (u j)))
        (Finset.sum_congr rfl fun j _ => ?_) ?_
      · change single (-eulerCharacteristic (u j).carrier) (r j) * _ = _
        rw [← hL' j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [(hF i i').1 _ _ (h9 j) (h10 j) (h12 j).1 (h12 j).2.1 (hL j), ← smul_mul_assoc,
          smul_single_one]
        ring
      · simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    change (_ - (fun k => ∑ i, ∑ j, A k μ i * A k ν j * Y k i j) μ.card).coeff s = 0
    rw [hμ, h14, ← Finset.sum_sub_distrib, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_sub_distrib, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [← mul_sub]
    have h15 : P ≤ p ((μ, ν), i, i') := hP (Finset.mem_coe.2 (Finset.mem_image_of_mem p (by
      simp [D, hμ, hν])))
    exact coeff_mul_eq_zero_of_lt (hp ((μ, ν), i, i')) (h13 i i') (by omega)

end BareCurves
