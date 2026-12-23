/-
The Euler characteristic of a connected acyclic pattern.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Key

/-!
# Euler characteristic of an acyclic pattern

A connected acyclic pattern spans a disc or a sphere, so its Euler characteristic is one or two:
the cycles are spanned by the curves on the tetrahedra, and a sum of curves is zero only when it
takes all of them or none.  If such a pattern is reduced and has oddly many points on some set of
edges, its coordinates have no common divisor but one.

## Main results

* `LowDimensionalTopology.Tower.eulerChar_bounds`
* `LowDimensionalTopology.Tower.isPrimitive_coord_of_odd`
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern Module

namespace LowDimensionalTopology.Tower

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

open Classical in
/-- A choice of curves as a region. -/
noncomputable def curveRegion (P : K.Pattern) :
    (P.allCurves → ZMod 2) →ₗ[ZMod 2] (Finset V → Finset V × ℤ → ZMod 2) where
  toFun ε s x := ∑ q : P.allCurves, if q.1.1 = s ∧ x ∈ q.1.2 then ε q else 0
  map_add' a b := funext fun s => funext fun x => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  map_smul' r a := funext fun s => funext fun x => by
    simp [Finset.mul_sum]

/-- On a point of a curve a choice of curves takes the value chosen for that curve. -/
theorem curveRegion_apply (ε : P.allCurves → ZMod 2) (q : P.allCurves) {x : Finset V × ℤ}
    (hx : x ∈ q.1.2) : curveRegion P ε q.1.1 x = ε q := by
  classical
  refine (Finset.sum_eq_single q (fun r _ hne => if_neg ?_) (by simp)).trans (if_pos ⟨rfl, hx⟩)
  rintro ⟨hrs, hxr⟩
  obtain ⟨hs, hC⟩ := Finset.mem_sigma.1 q.2
  obtain ⟨-, hD⟩ := Finset.mem_sigma.1 r.2
  rw [hrs] at hD
  obtain ⟨y, hy⟩ := (mem_curvesIn hs).1 hC
  obtain ⟨z, hz⟩ := (mem_curvesIn hs).1 hD
  obtain ⟨_, h₁⟩ := curve_eq_of_mem hs (hy ▸ hx)
  obtain ⟨_, h₂⟩ := curve_eq_of_mem hs (hz ▸ hxr)
  exact hne (Subtype.ext (Sigma.ext hrs (heq_of_eq (hz ▸ hy ▸ h₂.symm.trans h₁))))

/-- A choice of curves is a region. -/
theorem curveRegion_mem (ε : P.allCurves → ZMod 2) : curveRegion P ε ∈ P.regions := by
  classical
  refine ⟨fun s x h => Finset.sum_eq_zero fun q _ => if_neg ?_, fun s F x hs hi hFs =>
    Finset.sum_congr rfl fun q _ => if_congr (and_congr_right fun hq => ?_) rfl rfl⟩
  · rintro ⟨rfl, hx⟩
    obtain ⟨ht, hC⟩ := Finset.mem_sigma.1 q.2
    obtain ⟨z, hz⟩ := (mem_curvesIn ht).1 hC
    exact h.elim (fun h => h ht) fun h => h (mem_curve.1 (hz ▸ hx)).choose
  · obtain ⟨ht, hC⟩ := Finset.mem_sigma.1 q.2
    obtain ⟨z, hz⟩ := (mem_curvesIn ht).1 hC
    rw [← hz]
    have hcl := isClosedIn_curve ht z
    refine ⟨fun h => ?_, fun h => hcl.partner_mem x h F
      (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) (hq ▸ hFs)⟩
    have := hcl.partner_mem _ h F (Finset.mem_filter.2 ⟨hi.1, hi.partner.2.2⟩) (hq ▸ hFs)
    rwa [hi.partner_partner] at this

/-- **A connected acyclic pattern is a disc or a sphere.** -/
theorem eulerChar_bounds (hK : K.IsPseudoManifold) (hc : P.IsConnected) (ha : P.IsAcyclic) :
    1 ≤ P.eulerChar ∧ P.eulerChar ≤ 2 := by
  classical
  have : FiniteDimensional (ZMod 2) P.cycles :=
    Submodule.finiteDimensional_of_le (inf_le_left : P.cycles ≤ P.chains)
  have hZ := hc.finrank_cycles
  have hn : Fintype.card P.allCurves = ∑ s ∈ K.tets, (P.curvesIn s).card :=
    (Fintype.card_coe _).trans (Finset.card_sigma _ _)
  have hlow : finrank (ZMod 2) P.cycles ≤ Fintype.card P.allCurves := by
    rw [le_antisymm (ha : P.cycles ≤ P.boundaries) (iSup₂_le fun s _ c h => h.1),
      boundaries_eq_span, ← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans
      ((Finset.card_image_le).trans (Fintype.card_coe _).ge)
  -- the frontier of a choice of curves vanishes only for all curves or none
  let L : (P.allCurves → ZMod 2) →ₗ[ZMod 2] (Finset V → Finset V × ℤ → ZMod 2) :=
    P.frontier.comp (curveRegion P)
  have hker : LinearMap.ker L ≤ Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)} := by
    intro ε hε
    obtain ⟨t, ht⟩ := eq_zero_or_one_of_frontier_eq_zero hK hc (curveRegion_mem ε)
      fun F x _ _ => congrFun (congrFun (LinearMap.mem_ker.1 hε) F) x
    refine Submodule.mem_span_singleton.2 ⟨t, funext fun q => ?_⟩
    obtain ⟨hs, hC⟩ := Finset.mem_sigma.1 q.2
    obtain ⟨z, hz⟩ := (mem_curvesIn hs).1 hC
    rw [Pi.smul_apply, smul_eq_mul, mul_one,
      ← curveRegion_apply ε q (x := z.1) (hz ▸ self_mem_curve hs z)]
    exact (ht _ hs _ z.2).symm
  have hsum := L.finrank_range_add_finrank_ker
  have hrange : finrank (ZMod 2) (LinearMap.range L) ≤ finrank (ZMod 2) P.cycles :=
    Submodule.finrank_mono <| by
      rintro _ ⟨ε, rfl⟩
      exact frontier_mem_cycles (curveRegion_mem ε)
  have hone : finrank (ZMod 2) (LinearMap.ker L) ≤ 1 :=
    (Submodule.finrank_mono hker).trans ((finrank_span_le_card _).trans (by simp))
  rw [Module.finrank_fintype_fun_eq_card] at hsum
  rw [eulerChar, ← Nat.cast_sum, ← hn]
  omega

/-- The coordinates of a connected acyclic reduced pattern with oddly many points on some edges are
primitive. -/
theorem isPrimitive_coord_of_odd (hK : K.IsPseudoManifold) (hR : P.IsReduced) (hc : P.IsConnected)
    (ha : P.IsAcyclic) {μ : Finset (Finset V)} (hμ : ∀ e ∈ μ, e ∈ K.edges)
    (hodd : Odd (P.countOn μ)) : K.IsPrimitive P.coord := by
  intro d hd
  have hcount : ∀ e ∈ K.edges, d ∣ P.count e := fun e he => by
    obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
    rw [hR.count_eq_crossing hs hes he2]
    exact Finset.dvd_sum fun U hU => hd s hs U (Finset.mem_filter.1 hU).1
  have hdodd : Odd d := by
    refine hodd.of_dvd_nat ?_
    rw [countOn_eq_sum_count]
    exact Finset.dvd_sum fun e he => hcount e (hμ e he)
  have harcs : d ∣ P.arcs.card := (Nat.coprime_two_right.2 hdodd).dvd_of_dvd_mul_left <| by
    rw [two_mul_card_arcs]
    exact Finset.dvd_sum fun e he => dvd_mul_of_dvd_left (hcount e he) _
  have hdvd : (d : ℤ) ∣ P.eulerChar := by
    rw [eulerChar, ← Nat.cast_sum, card_pts_eq_sum_count]
    refine dvd_add (dvd_sub (Int.natCast_dvd_natCast.2 (Finset.dvd_sum hcount))
      (Int.natCast_dvd_natCast.2 harcs)) (Int.natCast_dvd_natCast.2 (Finset.dvd_sum fun s hs => ?_))
    rw [hR.card_curvesIn hs]
    exact Finset.dvd_sum fun U hU => hd s hs U hU
  obtain ⟨h₁, h₂⟩ := eulerChar_bounds hK hc ha
  have hle : (d : ℤ) ≤ 2 := (Int.le_of_dvd (by omega) hdvd).trans h₂
  obtain ⟨k, rfl⟩ := hdodd
  omega

end LowDimensionalTopology.Tower
