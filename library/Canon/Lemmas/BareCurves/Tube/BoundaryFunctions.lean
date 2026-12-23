/-
Lemmas only: functions of the curves in the standard tube that come from functions of links.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.BareCurves.SkeinValue
import Canon.Lemmas.BareCurves.Tube.Area
import Canon.Lemmas.BareCurves.Tube.Covers
import Canon.Lemmas.BareCurves.Value.Classes

/-!
# Functions of the curves in the standard tube

A function of links with power series as values gives a function of the curves in the standard tube,
with Laurent series as values: the value at the boundary of the curve, shifted by its Euler
characteristic.  So each coefficient vanishes at the curves of small Euler characteristic.

## Main definition

* `BareCurves.IsBoundaryFunction Φ l f`: the function `f` of curves is given by `Φ`.

## Main results

* `BareCurves.isSkeinValue_comp_iff`: the relations of the skein in a larger ring.
* `BareCurves.IsValue.eventually_sum_eq`: the value as a sum over more solutions.
* `BareCurves.areaClass_eq`: the classes of the curves of one winding number.
* `BareCurves.exists_norm_apply_zero_eq`: the components of the curves cross the annulus.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open Homfly hiding thickening
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

section Algebra

open HahnSeries

/-- Laurent series that agree up to higher and higher powers have a limit. -/
theorem exists_truncLT_eq {y : ℤ → ℚ⸨X⸩} (h : ∀ n, ∀ n' ≤ n, truncLT (1 - n) (y n') = y n) :
    ∃ Y : ℚ⸨X⸩, ∀ n, truncLT (1 - n) Y = y n := by
  have h1 (n m : ℤ) (hn : n ≤ -m) : (y n).coeff m = (y (-m)).coeff m := by
    rw [← h (-m) n hn, coeff_truncLT_of_lt (by omega)]
  have h2 : BddBelow (Function.support fun m => (y (-m)).coeff m) :=
    ⟨min 0 (y 0).order, fun m hm => by
      by_contra hm'
      rw [not_le, lt_min_iff] at hm'
      exact Function.mem_support.1 hm
        ((h1 0 m (by omega)).symm.trans (coeff_eq_zero_of_lt_order hm'.2))⟩
  refine ⟨ofSuppBddBelow _ h2, fun n => HahnSeries.ext (funext fun m => ?_)⟩
  rw [HahnSeries.coeff_truncLT, coeff_ofSuppBddBelow]
  split_ifs with hm
  · exact (h1 n m (by omega)).symm
  · rw [← h n n le_rfl, coeff_truncLT_of_le (not_lt.1 hm)]

/-- The low coefficients of a product. -/
theorem coeff_mul_eq_zero_of_lt {x y : ℚ⸨X⸩} {p q m : ℤ} (hx : ∀ a < p, x.coeff a = 0)
    (hy : ∀ b < q, y.coeff b = 0) (hm : m < p + q) : (x * y).coeff m = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun c hc => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hc
  rcases lt_or_ge c.1 p with h | h
  · exact absurd (hx _ h) h1
  · exact absurd (hy _ (by omega)) h2

/-- The relations of the skein hold in a ring if they hold in a larger ring. -/
theorem isSkeinValue_comp_iff {F : Set ℂ} {ι R R' : Type*} [CommRing R] [CommRing R'] {ψ : R →+* R'}
    (hψ : Function.Injective ψ) {part : EuclideanSpace ℝ (Fin 3) → ι} {a : ι → Rˣ} {z : R}
    {Φ : ClosedLink F → R} :
    IsSkeinValue part (fun j => Units.map (ψ : R →* R') (a j)) (ψ z) (fun D => ψ (Φ D)) ↔
      IsSkeinValue part a z Φ := by
  constructor
  · intro h
    exact ⟨⟨fun D D' hD => hψ (h.isotopic D D' hD),
      fun φ T T' h1 h2 h3 h4 => hψ (by simpa [Units.smul_def] using h.curl φ T T' h1 h2 h3 h4)⟩,
      fun φ T T' T'' h1 h2 h3 h4 h5 h6 => hψ (by
        simpa using h.crossing φ T T' T'' h1 h2 h3 h4 h5 h6),
      fun φ T T' h1 h2 h3 h4 => hψ (by simpa using h.circle φ T T' h1 h2 h3 h4)⟩
  · intro h
    exact ⟨⟨fun D D' hD => congrArg ψ (h.isotopic D D' hD), fun φ T T' h1 h2 h3 h4 => by
        simpa [Units.smul_def] using congrArg ψ (h.curl φ T T' h1 h2 h3 h4)⟩,
      fun φ T T' T'' h1 h2 h3 h4 h5 h6 => by
        simpa using congrArg ψ (h.crossing φ T T' T'' h1 h2 h3 h4 h5 h6),
      fun φ T T' h1 h2 h3 h4 => by simpa using congrArg ψ (h.circle φ T T' h1 h2 h3 h4)⟩

end Algebra

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {V : Type*} [AddCommGroup V] [Module ℚ V]
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n n' : ℤ}

/-- The value of a function that vanishes at the curves of small Euler characteristic is also the
sum over a larger set of solutions. -/
theorem IsValue.eventually_sum_eq {f : BareMap (range i) → V} {x : V}
    (hx : IsValue closes 𝒜 n σ J f x) (hn : n' ≤ n)
    (hf : ∀ u, eulerCharacteristic u.carrier < n → f u = 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε → IsRegularFor closes 𝒜 n' Λ →
        ∀ (m : ℕ) (u : Fin m → BareMap (range i)) (w : Fin m → ℚ),
          IsListFor (Λ.solutions 𝒜 n' ()) u → (∀ k, HasWeight closes Λ () (u k) (w k)) →
            ∑ k, w k • f (u k) = x := by
  classical
  refine hx.mono fun ε hε Λ hΛ hΛr m u w hu hw => ?_
  have hsub : Λ.solutions 𝒜 n () ⊆ Λ.solutions 𝒜 n' () := fun v hv =>
    ⟨hv.1, hn.trans hv.2.1, hv.2.2⟩
  obtain ⟨m', e, he⟩ := hu.exists_part hsub fun j v hv hvj => ⟨(hu.1 j).1, by
    obtain ⟨e, -, -⟩ := hvj
    exact hv.2.1.trans_eq (eulerCharacteristic_eq_of_homeomorph e.toHomeomorph), (hu.1 j).2.2⟩
  rw [← (hε.2 Λ hΛ fun v hv => hΛr v (hsub hv)).2 m' _ _ he fun j => hw _,
    Equiv.sum_comp e fun j => w j.1 • f (u j.1),
    ← Finset.sum_subtype (Finset.univ.filter fun k => u k ∈ Λ.solutions 𝒜 n ()) (by simp)
      fun k => w k • f (u k)]
  refine (Finset.sum_filter_of_ne fun k _ hk => ⟨(hu.1 k).1, ?_, (hu.1 k).2.2⟩).symm
  by_contra h
  exact hk (by rw [hf _ (not_le.1 h), smul_zero])

end General

section Tube

variable {σ σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} {l c c' d d' : ℝ}

/-- The classes of the curves of one winding number do not depend on the form. -/
theorem areaClass_eq (hσ : IsProductForm c c' σ) (hσ' : IsProductForm d d' σ') (r s : ℝ) :
    areaClass (L := range tubeBrane) σ (r * (s * c)) = areaClass σ' (r * (s * d)) := by
  refine Set.ext fun A => forall₃_congr fun u hu hA => ?_
  rw [← mul_right_inj' hσ'.1.ne', mul_area_eq hσ hσ' hu,
    ← mul_right_inj' hσ.1.ne' (b := area u σ')]
  ring_nf

/-- Each component of a holomorphic curve in the tube crosses the annulus. -/
theorem exists_norm_apply_zero_eq (hl : 0 < l) {u : BareMap (range tubeBrane)}
    (hu : u.IsHolomorphic fun _ => productStructure l 1) (p : u.carrier) {r : ℝ}
    (hr : r ∈ Icc 1 2) : ∃ q ∈ connectedComponent p, ‖(u.toFun q).1 0‖ = r := by
  have h0 (p) : (u.toFun p).1 0 ≠ 0 := tube_apply_zero_ne_zero _
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => (u.toFun p).1 0 :=
    (contDiff_apply ℝ ℂ 0).contMDiff.comp (contMDiff_subtype_val.comp hu.1)
  have hf : IsHolomorphicFunction fun p => radialPower l ((u.toFun p).1 0) :=
    ⟨fun p => (contDiffAt_radialPower l (h0 p)).contMDiffAt.comp p (hs p),
      fun p => partialDeriv_radialPower (hu.1.mdifferentiableAt (by simp)) (hu.2 p) hl.ne' (h0 p)⟩
  have key {b : ℝ} (hb : 0 < b) : ∃ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).boundary u.carrier ∧
      ‖(u.toFun q).1 0‖ ≠ b := by
    by_contra! h
    obtain ⟨q, hq, h2⟩ := u.isBare p
    have h3 := eq_of_radialPower_eq hl.ne' (h0 q) (h0 p) (eq_of_norm_eq_of_mem hf
      (fun q _ => radialPower_ne_zero l (h0 q)) (Real.rpow_pos_of_pos hb l)
      (fun q hq hqb => by rw [norm_radialPower l (h0 q), h q hq hqb]) q hq)
    have h4 := eq_zero_of_isHolomorphic hl hu
    refine h2 (Subtype.ext (funext fun k => ?_))
    fin_cases k
    · exact h3
    · exact (h4 q).1.trans (h4 p).1.symm
    · exact (h4 q).2.1.trans (h4 p).2.1.symm
  obtain ⟨q, hq, hqb, h1⟩ := key two_pos
  obtain ⟨q', hq', hqb', h2⟩ := key one_pos
  have h3 := ((mem_range_tubeBrane.1 (u.mapsTo_boundary hqb)).resolve_right fun h => h1 h.1).1
  have h4 := ((mem_range_tubeBrane.1 (u.mapsTo_boundary hqb')).resolve_left fun h => h2 h.1).1
  exact isPreconnected_connectedComponent.intermediate_value hq hq' hs.continuous.norm.continuousOn
    ⟨h3.trans_le hr.1, hr.2.trans_eq h4.symm⟩

end Tube

section Count

open HahnSeries

/-- The function `f` of the curves in the tube is given by the function `Φ` of their boundaries. -/
def IsBoundaryFunction (Φ : ClosedLink tubeRegion → ℚ⟦X⟧) (l : ℝ)
    (f : BareMap (range tubeBrane) → ℚ⸨X⸩) : Prop :=
  (∀ (u : BareMap (range tubeBrane)) (L : ClosedLink tubeRegion), IsClean (Fin 3 → ℂ) u →
    IsEdgeHolomorphic (productStructure l 1) u.toFun →
    (∀ p ∈ (𝓡∂ 2).interior u.carrier, ‖(u.toFun p).1 0‖ ∈ Ioo 1 2) →
    (∀ p, (connectedComponent p ∩ (𝓡∂ 2).boundary u.carrier).Nonempty) →
    IsBoundaryLink tubeBrane (fun _ => vertical) u.toFun L →
      f u = single (-eulerCharacteristic u.carrier) 1 * (Φ L : ℚ⸨X⸩)) ∧
  ∀ u, ∃ v : ℚ⟦X⟧, f u = single (-eulerCharacteristic u.carrier) 1 * (v : ℚ⸨X⸩)

theorem IsBoundaryFunction.truncLT_eq_zero {Φ : ClosedLink tubeRegion → ℚ⟦X⟧} {l : ℝ}
    {f : BareMap (range tubeBrane) → ℚ⸨X⸩} (hf : IsBoundaryFunction Φ l f) {n : ℤ}
    {u : BareMap (range tubeBrane)} (hu : eulerCharacteristic u.carrier < n) :
    truncLT (1 - n) (f u) = 0 := by
  obtain ⟨v, hv⟩ := hf.2 u
  refine HahnSeries.ext (funext fun m => ?_)
  rw [HahnSeries.coeff_truncLT, hv, coeff_zero]
  split_ifs with hm
  · refine coeff_mul_eq_zero_of_lt (p := -eulerCharacteristic u.carrier) (q := 0)
      (fun a ha => coeff_single_of_ne ha.ne) (fun b hb => ?_) (by omega)
    rw [PowerSeries.coeff_coe, if_pos hb]
  · rfl

end Count

end BareCurves
