/-
The lift of a boundary torus of a piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.HoroballPeriods
import Canon.Diagram.MoveBound.Proofs.Tower.EndLattice
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusLift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Boundary tori

A torus in the cusps whose two loops have the generators of a cusp as elements lifts through its
chart into the horoball, and the periods of the lift are a bijection onto the elements that fix the
label of the cusp.  A torus that is a union of simplices of space has one with three vertices.

## Main results

* `LowDimensionalTopology.Tower.exists_torus_lift`: the lift.
* `LowDimensionalTopology.Tower.exists_three_le_card`: the triangle.
-/

open Set Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Complex
open scoped MatrixGroups Pointwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- **The lift of a torus.** -/
theorem exists_torus_lift (C : CuspSystem S k) (i : Fin k)
    {U : Set (EuclideanSpace ℝ (Fin 3))} {N : ℕ} {cc : ℂ → EuclideanSpace ℝ (Fin 3)}
    {dd : EuclideanSpace ℝ (Fin 3) → ℂ} (hU : IsTorusChart N U cc dd) (f : C(↥U, X))
    (hmem : ∀ y, f y ∈ cuspRegion S C.g 1) {v : U} {p : UpperHalfSpace} (hp : S.proj p = f v)
    {γ₀ γ₁ : Path v v} (hm : LiftsTo S (γ₀.map f.continuous) p (C.m i).1)
    (hl : LiftsTo S (γ₁.map f.continuous) p (C.l i).1) :
    ∃ Lt : C(ℂ, UpperHalfSpace),
      (∀ w, S.proj (Lt w) = f ⟨cc w, hU.range_eq ▸ mem_range_self w⟩) ∧
      (∀ w, Lt w ∈ highPart (C.g i) 1) ∧ p ∈ highPart (C.g i) 1 ∧
      ∃ π : ℤ × ℤ → S.Γ, (∀ w (n : ℤ × ℤ), Lt (w + (n.1 + n.2 * I)) = (π n).1 (Lt w)) ∧
        ∀ (o : UpperHalfSpace) (γ : S.Γ),
          γ • labels (distanceForm S.Γ o) (cuspVector (C.g i)) =
            labels (distanceForm S.Γ o) (cuspVector (C.g i)) → ∃! n, π n = γ := by
  have hcc : ∀ w, cc w ∈ U := fun w => hU.range_eq ▸ mem_range_self w
  obtain ⟨w₀, hw₀⟩ : v.1 ∈ range cc := hU.range_eq.symm ▸ v.2
  obtain rfl : v = ⟨cc w₀, hcc w₀⟩ := Subtype.ext hw₀.symm
  obtain ⟨Lt, ⟨hL0, hLp⟩, -⟩ := S.proj_isCoveringMap.existsUnique_continuousMap_lifts
    (f.comp ⟨fun w => (⟨cc w, hcc w⟩ : U), hU.continuous.subtype_mk _⟩) w₀ p hp
  have hLt : ∀ w, S.proj (Lt w) = f ⟨cc w, hcc w⟩ := fun w => congrFun hLp w
  have hper : ∀ w (n : ℤ × ℤ), S.proj (Lt (w + (n.1 + n.2 * I))) = S.proj (Lt w) := fun w n => by
    rw [hLt, hLt]
    exact congrArg f (Subtype.ext ((hU.eq_iff _ _).2 ⟨n.1, n.2, by ring⟩))
  have hgen : ∀ {γ : Path (⟨cc w₀, hcc w₀⟩ : U) ⟨cc w₀, hcc w₀⟩} {g : S.Γ},
      LiftsTo S (γ.map f.continuous) p g.1 →
      ∃ n : ℤ × ℤ, Lt (w₀ + (n.1 + n.2 * I)) =
        ((1 : S.Γ) * g * (1 : S.Γ)⁻¹).1 (Lt w₀) := by
    intro γ g ⟨G, hG⟩
    rw [inv_one, mul_one, one_mul]
    exact exists_period_of_loop hU.continuous hU.range_eq hU.eq_iff f Lt hLt w₀ γ g
      (G.cast hL0 (congrArg g.1 hL0)) fun s => hG s
  obtain ⟨hin, π, hπ, huniq⟩ := exists_horoball_periods C i 1 Lt hper
    (fun w => (hLt w).symm ▸ hmem _) w₀ (hgen hm) (hgen hl)
  have hin' : ∀ w, Lt w ∈ highPart (C.g i) 1 := fun w => by
    simpa using hin w
  refine ⟨Lt, hLt, hin', hL0 ▸ hin' w₀, π, hπ, fun o γ hγ => ?_⟩
  have h1 : lorentzRep (1 : S.Γ).1 (cuspVector (C.g i)) = cuspVector (C.g i) := by
    rw [OneMemClass.coe_one, map_one]
    rfl
  exact huniq o γ (by rw [h1]; exact hγ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A torus is connected off any finite set. -/
theorem IsTorusChart.isPreconnected_diff {N : ℕ} {U : Set E} {cc : ℂ → E} {dd : E → ℂ}
    (hU : IsTorusChart N U cc dd) {V : Set E} (hV : V.Finite) : IsPreconnected (U \ V) := by
  have hfib : ∀ x, (cc ⁻¹' {x}).Countable := fun x => by
    by_cases h : ∃ z, cc z = x
    · obtain ⟨z, rfl⟩ := h
      refine (countable_range fun n : ℤ × ℤ => z + ((n.1 : ℂ) + n.2 * I)).mono fun w hw => ?_
      obtain ⟨a, b, hab⟩ := (hU.eq_iff w z).1 hw
      exact ⟨(a, b), by simp only; linear_combination -hab⟩
    · rw [show cc ⁻¹' {x} = ∅ from eq_empty_of_forall_notMem fun z hz => h ⟨z, hz⟩]
      exact countable_empty
  have hc : (cc ⁻¹' V).Countable := by
    rw [← biUnion_of_singleton V, preimage_iUnion₂]
    exact hV.countable.biUnion fun x _ => hfib x
  have hconn := (hc.isPathConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hu : U \ V = cc '' (cc ⁻¹' V)ᶜ := by
    ext x
    simp only [mem_sdiff, mem_image, mem_compl_iff, mem_preimage, ← hU.range_eq, mem_range]
    exact ⟨fun ⟨⟨z, hz⟩, hx⟩ => ⟨z, hz.symm ▸ hx, hz⟩, fun ⟨z, hx, hz⟩ => ⟨⟨z, hz⟩, hz ▸ hx⟩⟩
  rw [hu]
  exact hconn.image cc hU.continuous.continuousOn

/-- Points of a segment off its ends and middle are not connected across the middle. -/
theorem subsingleton_of_segment {N : ℕ} {U : Set E} {cc : ℂ → E} {dd : E → ℂ}
    (hU : IsTorusChart N U cc dd) {p q : E} (h : U ⊆ segment ℝ p q) : U.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨A, hA⟩ : ∃ A : ℝ →ᵃ[ℝ] E, segment ℝ p q = A '' Icc 0 1 :=
    ⟨AffineMap.lineMap p q, segment_eq_image_lineMap ℝ p q⟩
  obtain ⟨a, -, hax⟩ := hA.subset (h hx)
  obtain ⟨b, -, hby⟩ := hA.subset (h hy)
  wlog hab : a ≤ b generalizing x y a b
  · exact this hy hx (Ne.symm hxy) b hby a hax (le_of_not_ge hab)
  have hinj : Function.Injective A := fun r r' hr => by
    by_contra hne
    refine hxy ?_
    have h0 : A.linear 1 = 0 := by
      have h1 : A.linear (r - r') = 0 := by
        rw [← vsub_eq_sub, A.linearMap_vsub, hr, vsub_self]
      rw [← mul_one (r - r'), ← smul_eq_mul, map_smul, smul_eq_zero] at h1
      exact h1.resolve_left (sub_ne_zero.2 hne)
    have hz : ∀ r : ℝ, A.linear r = 0 := fun r => by
      rw [← mul_one r, ← smul_eq_mul, map_smul, h0, smul_zero]
    rw [← hax, ← hby, A.decomp, Pi.add_apply, Pi.add_apply, hz, hz]
  have hlt : a < b := hab.lt_of_ne fun e => hxy (by rw [← hax, ← hby, e])
  set m := (a + b) / 2 with hm
  have hA' : IsClosed (A '' Icc 0 m) ∧ IsClosed (A '' Icc m 1) :=
    ⟨(isCompact_Icc.image A.continuous_of_finiteDimensional).isClosed,
      (isCompact_Icc.image A.continuous_of_finiteDimensional).isClosed⟩
  have hmem : ∀ w ∈ U, ∃ r ∈ Icc (0 : ℝ) 1, A r = w := fun w hw => hA.subset (h hw)
  obtain ⟨ra, hra, hra'⟩ := hmem x hx
  obtain ⟨rb, hrb, hrb'⟩ := hmem y hy
  obtain rfl : ra = a := hinj (hra'.trans hax.symm)
  obtain rfl : rb = b := hinj (hrb'.trans hby.symm)
  obtain ⟨w, ⟨-, hwz⟩, ⟨r, hr, hrw⟩, r', hr', hrw'⟩ := isPreconnected_closed_iff.1
    (hU.isPreconnected_diff (finite_singleton (A m))) _ _ hA'.1 hA'.2
    (fun w hw => by
      obtain ⟨r, hr, rfl⟩ := hmem w hw.1
      exact (le_total r m).imp (fun e => mem_image_of_mem A ⟨hr.1, e⟩)
        fun e => mem_image_of_mem A ⟨e, hr.2⟩)
    ⟨x, ⟨hx, fun e => by have := hinj (hax.trans e); linarith⟩, ra,
      ⟨hra.1, by linarith⟩, hax⟩
    ⟨y, ⟨hy, fun e => by have := hinj (hby.trans e); linarith⟩, rb,
      ⟨by linarith, hrb.2⟩, hby⟩
  obtain rfl := hinj (hrw.trans hrw'.symm)
  exact hwz (by rw [← hrw, le_antisymm hr.2 hr'.1]; rfl)

/-- **A torus of simplices has a triangle.** -/
theorem exists_three_le_card {N : ℕ} {U : Set E} {cc : ℂ → E} {dd : E → ℂ}
    (hU : IsTorusChart N U cc dd) {T : Finset (Finset E)}
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ u))
    (hT : U = ⋃ s ∈ T, convexHull ℝ (s : Set E)) : ∃ s ∈ T, 3 ≤ s.card := by
  classical
  by_contra! hcard
  have hU0 : IsPreconnected U :=
    hU.range_eq ▸ isPreconnected_range hU.continuous
  have htwo : ¬U.Subsingleton := fun h => by
    obtain ⟨a, b, hab⟩ := (hU.eq_iff 0 (1 / 2)).1
      (h (hU.range_eq ▸ mem_range_self _) (hU.range_eq ▸ mem_range_self _))
    have h2 := congrArg Complex.re hab
    simp at h2
    have h3 : (2 * a : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (a : ℝ)) = -1)
    omega
  set V : Set E := ↑(T.biUnion id)
  have hV : V.Finite := (T.biUnion id).finite_toSet
  obtain ⟨x, hx, hxV⟩ : ∃ x ∈ U, x ∉ V := by
    by_contra! hsub
    refine htwo fun a ha b hb => by_contra fun hab => ?_
    obtain ⟨w, -, hwa, hwr⟩ := isPreconnected_closed_iff.1 hU0 {a} (U \ {a}) isClosed_singleton
      ((hV.subset hsub).sdiff).isClosed (fun w hw => (em (w = a)).imp id fun h => ⟨hw, h⟩)
      ⟨a, ha, rfl⟩ ⟨b, hb, hb, fun h => hab h.symm⟩
    exact hwr.2 hwa
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (hT ▸ hx)
  have hsmall : ∀ {s : Finset E}, s ∈ T → s.card ≤ 1 → convexHull ℝ (s : Set E) ⊆ V :=
    fun {s} hs h1 y hy => by
      have hss : (s : Set E).Subsingleton := fun a ha b hb =>
        Finset.card_le_one.1 h1 a ha b hb
      rw [hss.convex.convexHull_eq] at hy
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨s, hs, hy⟩)
  have he2 : e.card = 2 := le_antisymm (Nat.lt_succ_iff.1 (hcard e he))
    (by by_contra h1; exact hxV (hsmall he (by omega) hxe))
  have hcl : ∀ s : Finset E, IsClosed (convexHull ℝ (s : Set E)) := fun s =>
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hsub : U \ V ⊆ convexHull ℝ (e : Set E) := by
    intro y hy
    by_contra hye
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (hT ▸ hy.1)
    obtain ⟨w, hw, hwe, hwo⟩ := isPreconnected_closed_iff.1 (hU.isPreconnected_diff hV)
      (convexHull ℝ (e : Set E)) (⋃ u ∈ T.erase e, convexHull ℝ (u : Set E)) (hcl e)
      ((T.erase e).finite_toSet.isClosed_biUnion fun u _ => hcl u)
      (fun w hw => by
        obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 (hT ▸ hw.1)
        rcases eq_or_ne u e with rfl | hne
        exacts [Or.inl hwu, Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨hne, hu⟩) hwu)])
      ⟨x, ⟨hx, hxV⟩, hxe⟩
      ⟨y, hy, mem_biUnion (x := s) (Finset.mem_erase.2 ⟨fun h => hye (h ▸ hys), hs⟩) hys⟩
    obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.1 hwo
    obtain ⟨hne, huT⟩ := Finset.mem_erase.1 hu
    have hw' := hint e he u huT ⟨hwe, hwu⟩
    rw [← Finset.coe_inter] at hw'
    have h1 : (e ∩ u).card ≤ 1 := by
      by_contra h1
      have h2 : e ∩ u = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact hne (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h2)
        (by have := hcard u huT; omega)).symm
    refine hw.2 ?_
    have hss : ((e ∩ u : Finset E) : Set E).Subsingleton := fun a ha b hb =>
      Finset.card_le_one.1 h1 a ha b hb
    rw [hss.convex.convexHull_eq] at hw'
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨e, he, (Finset.mem_inter.1 hw').1⟩)
  obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.1 he2
  rw [Finset.coe_pair, convexHull_pair] at hsub hxe
  refine htwo (subsingleton_of_segment hU (p := p) (q := q) fun y hy => ?_)
  by_contra hye
  obtain ⟨w, hw, hwe, hwV⟩ := isPreconnected_closed_iff.1 hU0 (segment ℝ p q)
    (V \ segment ℝ p q) (by rw [← convexHull_pair]; exact
      ((toFinite {p, q}).isCompact_convexHull ℝ).isClosed) (hV.sdiff).isClosed
    (fun w hw => or_iff_not_imp_left.2 fun hwe => ⟨by_contra fun hwV => hwe (hsub ⟨hw, hwV⟩), hwe⟩)
    ⟨x, hx, hxe⟩ ⟨y, hy, by_contra fun h => hye (hsub ⟨hy, h⟩), hye⟩
  exact hwV.2 hwe

end LowDimensionalTopology.Tower

end
