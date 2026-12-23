/-
The circles of a non-separating surface of one slope bound the value of its class on the torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.CoherentDegree
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSplit

/-!
# Counting the circles of a surface that does not separate

A collared surface that does not separate has a map to the circle which is one exactly on it and
winds once across the collar, so gives a class onto the integers.  In coordinates in which the
`n` circles of the surface on the torus are the marks of the second coordinate, a lift of the map
along a crossing circle is a multiple of `2π` exactly at the marks, so it changes by at most one
turn from each to the next.  Hence the class takes on a curve of the torus at most `n` times the
distance from the slope of the circles.

## Main results

* `CyclicSurgery.card_connectedComponents_parallel`: the number of parallel circles.
* `CyclicSurgery.natAbs_degree_le_of_marks`: the degree of a map that is one only at the marks.
* `CyclicSurgery.natAbs_map_slopeClass_le_mul_card`: the count, with a form for smooth surfaces
  in `natAbs_map_slopeClass_le_mul_card_of_hasSlope`.
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff unitInterval
open Manifold3 (circlesCurve slopeDistance)
open Manifold3.CyclicSurgery (slopeClass)

namespace CyclicSurgery

/-- **The number of parallel circles** on the torus. -/
theorem card_connectedComponents_parallel {n : ℕ} (hn : 0 < n)
    (h : Circle × Circle ≃ₜ Circle × Circle) {Z : Set (Circle × Circle)}
    (hZ : h '' (univ ×ˢ marks n) = Z) : Nat.card (ConnectedComponents Z) = n := by
  have hmem : ∀ q, q ∈ Z ↔ (h.symm q).2 ∈ marks n := fun q => by
    rw [← hZ, h.image_eq_preimage_symm]
    simp
  have : Finite (marks n) := ((finite_Iio n).image _).to_subtype
  let f : Z → marks n := fun q => ⟨(h.symm q).2, (hmem q).1 q.2⟩
  have hf : Continuous f := by fun_prop
  have hbij : Bijective hf.connectedComponentsLift := by
    refine ⟨fun i j hij => ?_, fun z => ?_⟩
    · obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe i
      obtain ⟨q', rfl⟩ := ConnectedComponents.surjective_coe j
      simp only [Continuous.connectedComponentsLift_apply_coe] at hij
      have hz : (h.symm q).2 = (h.symm q').2 := congrArg Subtype.val hij
      let c : Circle → Z := fun u => ⟨h (u, (h.symm q).2), (hmem _).2 (by
        rw [h.symm_apply_apply]; exact (hmem q).1 q.2)⟩
      have hc : Continuous c := by fun_prop
      refine ConnectedComponents.coe_eq_coe'.2
        ((isPreconnected_range hc).subset_connectedComponent ⟨(h.symm q').1, Subtype.ext ?_⟩
          ⟨(h.symm q).1, Subtype.ext ?_⟩)
      · show h ((h.symm q').1, (h.symm q).2) = q'
        rw [hz, Prod.mk.eta, h.apply_symm_apply]
      · show h ((h.symm q).1, (h.symm q).2) = q
        rw [Prod.mk.eta, h.apply_symm_apply]
    · refine ⟨ConnectedComponents.mk ⟨h (1, z), (hmem _).2 (by simp)⟩, Subtype.ext ?_⟩
      simp [f]
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_coe_set_eq, ncard_marks hn]

/-- A map of the circle to itself that is one exactly at `n` marks has degree at most `n`. -/
theorem natAbs_degree_le_of_marks {n : ℕ} (hn : 0 < n) {g : C(Circle, Circle)}
    (hg : ∀ z, g z = 1 ↔ z ∈ marks n) : (Circle.degree g).natAbs ≤ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨F, hF⟩ := Circle.exists_lift g
  have hmark : ∀ x, Circle.exp (F (2 * π * x / n)) = g (markAt n x) := fun x => hF _
  have hlev : ∀ j : ℤ, ∃ m : ℤ, F (2 * π * j / n) = m * (2 * π) := fun j =>
    Circle.exp_eq_one.1 (by rw [hmark, hg]; exact (mem_marks_iff hn).2 ⟨j, rfl⟩)
  choose c hc using hlev
  have hstep : ∀ j : ℤ, |c (j + 1) - c j| ≤ 1 := fun j => by
    by_contra! hlt
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (c j < m ∧ m < c (j + 1)) ∨ (c (j + 1) < m ∧ m < c j) := by
      rcases lt_abs.1 hlt with h | h
      · exact ⟨c j + 1, .inl ⟨by omega, by omega⟩⟩
      · exact ⟨c j - 1, .inr ⟨by omega, by omega⟩⟩
    have hj1 : F (2 * π * ((j : ℝ) + 1) / n) = c (j + 1) * (2 * π) := by exact_mod_cast hc (j + 1)
    have hcont : ContinuousOn (fun x => F (2 * π * x / n)) (Icc (j : ℝ) (j + 1)) := by fun_prop
    have hmem : (m : ℝ) * (2 * π) ∈ (fun x => F (2 * π * x / n)) '' Ioo (j : ℝ) (j + 1) := by
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine intermediate_value_Ioo (by simp) hcont ⟨?_, ?_⟩
        · rw [hc]; exact mul_lt_mul_of_pos_right (by exact_mod_cast h1) two_pi_pos
        · rw [hj1]; exact mul_lt_mul_of_pos_right (by exact_mod_cast h2) two_pi_pos
      · refine intermediate_value_Ioo' (by simp) hcont ⟨?_, ?_⟩
        · rw [hj1]; exact mul_lt_mul_of_pos_right (by exact_mod_cast h1) two_pi_pos
        · rw [hc]; exact mul_lt_mul_of_pos_right (by exact_mod_cast h2) two_pi_pos
    obtain ⟨x, ⟨hjx, hxj⟩, he⟩ := hmem
    -- the lift meets a multiple of `2π` between two marks
    obtain ⟨k, hk⟩ := (mem_marks_iff hn).1 ((hg (markAt n x)).1 (by
      rw [← hmark]
      exact (congrArg Circle.exp he).trans (Circle.exp_int_mul_two_pi m)))
    obtain ⟨i, hi⟩ := (markAt_eq_iff hn).1 hk.symm
    rw [hi] at hjx hxj
    have : j < k + i * n := by exact_mod_cast hjx
    have : k + i * n < j + 1 := by exact_mod_cast hxj
    omega
  have hsum : ∀ m : ℕ, |c m - c 0| ≤ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hstep m
      rw [abs_le] at ih h ⊢
      push_cast
      constructor <;> linarith
  have hN : c n - c 0 = Circle.degree g := by
    have h := Circle.lift_add_two_pi F.continuous hF (2 * π * ((0 : ℤ) : ℝ) / n)
    rw [show 2 * π * ((0 : ℤ) : ℝ) / n + 2 * π = 2 * π * ((n : ℤ) : ℝ) / n by
      push_cast; field_simp; ring, hc, hc, ← add_mul] at h
    have : c n = c 0 + Circle.degree g := by
      exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' h
    linarith
  have := hsum n
  rw [hN, abs_le] at this
  omega

/-- The class of a map on the standard loop of the circle is its degree. -/
private theorem windingHom_circlePath (g : C(Circle, Circle)) :
    Canon.windingHom g 1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Canon.circlePath)) =
      Multiplicative.ofAdd (Circle.degree g) := by
  obtain ⟨F, hF⟩ := Circle.exists_lift g
  refine Canon.windingHom_of_lift g Canon.circlePath ⟨fun s => F (2 * π * (s : ℝ)), by fun_prop⟩
    (fun s => hF _) ?_
  show F (2 * π * 1) - F (2 * π * 0) = _
  rw [mul_one, mul_zero]
  linarith [zero_add (2 * π) ▸ Circle.lift_add_two_pi F.continuous hF 0]

variable {M : Type} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]

/-- **Counting the circles.**  If any two elements of the group are dependent modulo commutators,
a class onto the integers takes on a curve of the torus at most the number of circles of a surface
that does not separate times the distance from their slope. -/
theorem natAbs_map_slopeClass_le_mul_card (τ : C(Circle × Circle, M)) (hτ : IsEmbedding τ)
    (hbd : range τ = TopManifold.boundary 3 M) {a b : ℤ} (hab : IsCoprime a b)
    (E : Canon.TwoSidedCut M) (hE : TopManifold.IsProperSubmanifold 3 2 E.surface)
    (hne : (E.surface ∩ range τ).Nonempty) (hslope : HasSlope τ a b E.surface)
    (hcompl : IsPreconnected E.surfaceᶜ)
    (hrank : ∀ x y : FundamentalGroup M (τ (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      x ^ m * y ^ n ∈ commutator (FundamentalGroup M (τ (1, 1))))
    {φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ) (t : ℤ × ℤ) :
    (φ (FundamentalGroup.map τ (1, 1) (slopeClass t))).toAdd.natAbs ≤
      slopeDistance (a, b) t * Nat.card (ConnectedComponents (τ ⁻¹' E.surface)) := by
  obtain ⟨ι, _, γ, hinj, hdis, hU⟩ := exists_circleFamily_of_isProperSubmanifold hτ hbd hE
  have hsub : ∀ i z, τ (γ i z) ∈ E.surface := fun i z => hU.subset (mem_iUnion.2 ⟨i, z, rfl⟩)
  have hess : ∀ i, ¬ (γ i).Nullhomotopic := fun i => by
    rcases hslope (γ i) (hinj i) (hsub i) with h | h
    · exact not_nullhomotopic_of_homotopic_zpow hab h
    · exact not_nullhomotopic_of_homotopic_zpow hab.neg_neg h
  have : Nonempty ι := by
    obtain ⟨_, hx, q, rfl⟩ := hne
    obtain ⟨i, -⟩ := mem_iUnion.1 (hU.symm.subset (show q ∈ τ ⁻¹' E.surface from hx))
    exact ⟨i⟩
  obtain ⟨n, h, hn, hh⟩ := exists_homeomorph_parallelCircles γ hinj hdis hess
  rw [hU] at hh
  obtain ⟨f, hf, hf1, -⟩ :=
    Manifold3.exists_collapse_fibre E.isCompact E.isOpenEmbedding E.collar_zero
  have hfS : ∀ q, f (τ (h q)) = 1 ↔ q.2 ∈ marks n := fun q => by
    have : f (τ (h q)) = 1 ↔ τ (h q) ∈ E.surface :=
      ⟨fun hy => not_not.1 fun hyS => hf1 _ hyS hy, fun hy => by
        rw [show τ (h q) = E.collar (⟨τ (h q), hy⟩, 0) from (E.collar_zero ⟨_, hy⟩).symm,
          hf _ _ (by norm_num), mul_zero, Circle.exp_zero]⟩
    rw [this, ← mem_preimage, ← hh, h.injective.mem_set_image]
    simp [marks]
  have h1 : (1 : Circle) ∈ marks n := (mem_marks_iff hn).2 ⟨0, by simp [markAt]⟩
  -- the coordinates with the circles vertical
  let ψ : Circle × Circle ≃ₜ Circle × Circle := (Homeomorph.prodComm Circle Circle).trans h
  obtain ⟨r, hr, hψ, hdist⟩ : ∃ r : ℤ × ℤ, IsCoprime r.1 r.2 ∧
      (⟨fun u => ψ (1, u), by fun_prop⟩ : C(Circle, Circle × Circle)).Homotopic
        ⟨fun u => (u ^ r.1, u ^ r.2), by fun_prop⟩ ∧
      slopeDistance r t = slopeDistance (a, b) t := by
    rcases hslope ⟨fun u => ψ (1, u), by fun_prop⟩
        (fun u v huv => congrArg Prod.snd (ψ.injective huv))
        (fun u => (mem_preimage.1 (hh.subset (mem_image_of_mem h ⟨mem_univ _, h1⟩)))) with h' | h'
    · exact ⟨(a, b), hab, h', rfl⟩
    · refine ⟨(-a, -b), hab.neg_neg, h', ?_⟩
      rw [slopeDistance, slopeDistance, ← Int.natAbs_neg]
      congr 1
      ring
  let g : C(Circle, Circle) := f.comp ⟨fun z => τ (ψ (z, 1)), by fun_prop⟩
  have hd := windingHom_circlePath g
  -- the circles are killed
  have hkill : Canon.windingHom f (τ (1, 1))
      (FundamentalGroup.map τ (1, 1) (slopeClass r)) = 1 := by
    rw [← Canon.windingHom_map, Manifold3.CyclicSurgery.windingHom_slopeClass,
      windingHom_circlePath, show circlesCurve r.1 r.2 = ⟨fun u => (u ^ r.1, u ^ r.2), by fun_prop⟩
        from rfl, ← Circle.degree_eq_of_homotopic
        ((ContinuousMap.Homotopic.refl (f.comp τ)).comp hψ),
      show (f.comp τ).comp ⟨fun u => ψ (1, u), by fun_prop⟩ = ContinuousMap.const Circle 1 from
        ContinuousMap.ext fun u => (hfS (u, 1)).2 h1, Circle.degree_const, ofAdd_zero]
  have hsurj : Surjective (Canon.windingHom f (τ (1, 1))) :=
    Manifold3.CyclicSurgery.surjective_windingHom_of_collar E (hne.mono inter_subset_left) hcompl
      f hf hf1 _
  have hsign : ∀ x, (φ x).toAdd.natAbs = (Canon.windingHom f (τ (1, 1)) x).toAdd.natAbs :=
      fun x => by
    rcases Alexander.eq_or_eq_inv_of_ker_eq hφ hsurj
        (Manifold3.CyclicSurgery.ker_eq_ker_of_rank_le_one hrank hφ hsurj) with h' | h' <;>
      simp [h']
  rw [hsign, Manifold3.CyclicSurgery.natAbs_map_slopeClass_eq hr τ f rfl hkill hψ hd t, hdist,
    card_connectedComponents_parallel hn h hh]
  exact Nat.mul_le_mul_left _ (natAbs_degree_le_of_marks hn fun z => hfS (1, z))

omit [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- **Counting the circles of a smooth surface.** -/
theorem natAbs_map_slopeClass_le_mul_card_of_hasSlope [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (τ : C(Circle × Circle, M)) (hτ : IsEmbedding τ) (hbd : range τ = TopManifold.boundary 3 M)
    {a b : ℤ} (hab : IsCoprime a b) {G : Set M} (hG : Canon.IsSmoothTwoSidedSurface G)
    (hne : (G ∩ range τ).Nonempty) (hslope : HasSlope τ a b G) (hcompl : IsPreconnected Gᶜ)
    (hrank : ∀ x y : FundamentalGroup M (τ (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      x ^ m * y ^ n ∈ commutator (FundamentalGroup M (τ (1, 1))))
    {φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ) (t : ℤ × ℤ) :
    (φ (FundamentalGroup.map τ (1, 1) (slopeClass t))).toAdd.natAbs ≤
      slopeDistance (a, b) t * Nat.card (ConnectedComponents (τ ⁻¹' G)) := by
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hprop := hG.isProperlyEmbeddedSurface.isProperSubmanifold
  obtain ⟨E, rfl⟩ := hG.isTwoSided.exists_twoSidedCut hG.1.isCompact
  exact natAbs_map_slopeClass_le_mul_card τ hτ hbd hab E hprop hne hslope hcompl hrank hφ t

end CyclicSurgery

end
