/-
Tests for `Canon.FurtherNotions.QuadraticLinking`.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.FillingNumber
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Lifts
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.ProjectiveSpace
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Proofs.WellDefined
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.SphereCircle
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.SphereFrame
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.DualClass
import Canon.Manifold.Models.ClosedBallFundamentalCycle
import Canon.Manifold.Models.SphereInclusion
import Canon.FurtherNotions.QuadraticLinking

/-!
# Tests for the quadratic linking function by 4-manifolds

* Failing example: a manifold with a value is compact, so Euclidean space has none.
* Uniqueness: all 4-manifolds, structures and lifts give one value, for both functions.
* Properties: the function is quadratic on the multiples of a class, its values at `x` and `-x` add
  up to the self-linking number of `x`, conjugation changes the sign of `x`, reversing the
  orientation changes the sign of the value, and the correction function is given by formula (27).
  The double of the function is given by the 3-manifold and is quadratic over the linking pairing.
* Examples: the only value on the 3-sphere, on `S² × S¹` and on real projective three-space.
-/

namespace ComparisonTheorems.QuadraticLinking

open AlgebraicTopology CGP.IsQuadraticLinkingValue FurtherNotions FurtherNotions.QuadraticCorrection
open scoped Manifold ContDiff

section LinkingValue

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {τ : SmoothEulerStructure (𝓡 3) M}
  {x : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))}
  {q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)}

/-- Property. A manifold with a value is compact, as the boundary of a compact manifold. -/
theorem IsLinkingValue.compactSpace (h : IsLinkingValue o τ x q) : CompactSpace M := by
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, u, y, -, -, hτ, -⟩ := h
  exact hτ.1.2.1.compactSpace

/-- Failing example. Euclidean space bounds no compact manifold, so that there is no value. -/
theorem not_isLinkingValue_euclideanSpace
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (τ : SmoothEulerStructure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (x : SecondHomology (EuclideanSpace ℝ (Fin 3)) (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)))
    (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : ¬ IsLinkingValue o τ x q := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 h.compactSpace)

/-- The intersection numbers of multiples. -/
private theorem intersection_smul {W : Type} [TopologicalSpace W] (z : singularChain W (2 + 2))
    (k l : ℂ) (a b : singularCochain W ℂ 2) :
    intersection z (k • a) (l • b) = k * l * intersection z a b := by
  simp only [intersection]
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, linearCombination_smul_cochain,
    smul_eq_mul, mul_comm l]

/-- The intersection number of a multiple with the opposite of an integral class. -/
private theorem intersection_smul_neg {W : Type} [TopologicalSpace W]
    (z : singularChain W (2 + 2)) (k : ℂ) (a : singularCochain W ℂ 2)
    (c : relativeCocycles ℤ W ℤ (∅ : Set W) 2) :
    intersection z (k • a) (fun s => ((-c).1 s : ℂ)) =
      -(k * intersection z a fun s => (c.1 s : ℂ)) := by
  rw [show (fun s => (((-c).1 s : ℤ) : ℂ)) = (-1 : ℂ) • fun s => ((c.1 s : ℤ) : ℂ) from
    funext fun s => (Int.cast_neg _).trans (neg_one_mul _).symm, intersection_smul]
  ring

/-- The conjugate of an extension extends the conjugate. -/
private theorem restrictsTo_conjugate [TopologicalSpace.MetrizableSpace M] {W : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {j : M → W} {S : FloerAnalysis.AlmostComplexPair oW}
    (h : FloerAnalysis.RestrictsTo (-o) j S.spinC τ) :
    FloerAnalysis.RestrictsTo (-o) j S.conjugate.spinC τ.conj := by
  have := h.conjugate.neg
  rwa [Manifold.Orientation.neg_neg] at this

/-- The products behind a value: they give the values at all multiples of `x`, and the 3-manifold
determines them up to integers. -/
private theorem IsLinkingValue.exists_products (h : IsLinkingValue o τ x q) :
    ∃ p r : ℂ, q = ((-(1 / 2) * (p - r) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ∧
      (∀ k : ℤ, IsLinkingValue o τ (k • x)
        ((-(1 / 2) * (k ^ 2 * p - k * r) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ∧
      ∃ c : singularCochain M ℤ 2,
        ∀ {w : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
          {v : singularCochain M ℂ 1} {μ : singularChain M 3},
          IsPoincareDual o (Submodule.Quotient.mk w) x →
          (∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w.1 s) →
          Manifold.IsFundamentalCycle o μ → ∃ m n : ℤ,
            p = m - Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v) v) μ ∧
            r = n + Finsupp.linearCombination ℤ
              (cochainCup (LinearMap.mul ℂ ℂ) 1 2 v fun s => (c s : ℂ)) μ := by
  have := h.compactSpace
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, u, y, hz, hj, hτ, hc, hu, hy, rfl⟩ := h
  have := hj.2.1.t2Space
  refine ⟨_, _, rfl, fun k => ?_, singularCochainMap ℤ ℤ 2 j c.1, fun {w v μ} hw hv hμ => ?_⟩
  · refine ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, k • u, (k : ℂ) • y, hz, hj, hτ, hc, hu.zsmul k,
      hy.map (f := k • AddMonoidHom.id _) (fun t => by simp) fun x γ => by simp, ?_⟩
    have e := intersection_smul z k 1 y.1 fun s => (c.1 s : ℂ)
    rw [one_smul, mul_one] at e
    show _ = ((-(1 / 2) * (intersection z ((k : ℂ) • y.1) ((k : ℂ) • y.1) - _) : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
    rw [intersection_smul, sq]
    exact congrArg (fun r : ℂ => ((-(1 / 2) * (k * k * intersection z y.1 y.1 - r) : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) e.symm
  · obtain rfl := eq_of_isPoincareDual hu hw
    simpa [intersection] using
      exists_products_eq hj hτ.1.1 hz hy hv hμ (mem_relativeCocycles_iff.1 c.2).2

/-- Property. The function is quadratic on the multiples of a class: its values `q` and `q'` at `x`
and `-x` for one 4-manifold give the value `k(k+1)/2 q + k(k-1)/2 q'` at `kx`. -/
theorem IsLinkingValue.exists_forall_zsmul (h : IsLinkingValue o τ x q) :
    ∃ q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ), IsLinkingValue o τ (-x) q' ∧
      ∀ k : ℤ, IsLinkingValue o τ (k • x)
        ((k * (k + 1) / 2) • q + (k * (k - 1) / 2) • q') := by
  obtain ⟨p, r, rfl, key, -⟩ := h.exists_products
  refine ⟨_, (neg_one_zsmul x) ▸ key (-1), fun k => ?_⟩
  convert key k using 1
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  obtain ⟨n, hn⟩ := Int.even_mul_pred_self k
  rw [show k * (k + 1) / 2 = m by omega, show k * (k - 1) / 2 = n by omega,
    ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
  refine congrArg _ ?_
  have hm' : (k : ℂ) * (k + 1) = m + m := by exact_mod_cast hm
  have hn' : (k : ℂ) * (k - 1) = n + n := by exact_mod_cast hn
  have h1 : (m : ℂ) + n = k ^ 2 := by linear_combination -(hm' + hn') / 2
  have h2 : (m : ℂ) - n = k := by linear_combination -(hm' - hn') / 2
  rw [zsmul_eq_mul, zsmul_eq_mul, ← h1, ← h2]
  push_cast
  ring

/-- Property. The values `q` and `q'` at `x` and `-x` for one 4-manifold add up to the self-linking
number of `x`: if the complex cochain `v` lifts a cocycle with the Poincaré dual `x` and `μ` is a
fundamental cycle of `M`, it is `(δv ⌣ v)[μ]` modulo the integers. -/
theorem IsLinkingValue.exists_add_eq (h : IsLinkingValue o τ x q)
    {w : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
    (hw : IsPoincareDual o (Submodule.Quotient.mk w) x) {v : singularCochain M ℂ 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w.1 s) {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    ∃ q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ), IsLinkingValue o τ (-x) q' ∧
      q + q' = ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 1
        (singularCoboundary ℂ M ℂ 1 v) v) μ : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨p, r, rfl, key, c, hc⟩ := h.exists_products
  obtain ⟨m, n, hp, -⟩ := hc hw hv hμ
  refine ⟨_, (neg_one_zsmul x) ▸ key (-1), ?_⟩
  rw [← QuotientAddGroup.mk_add, eq_comm, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩
  rw [hp]
  simp
  ring

/-- Property. The conjugate complex spin structure has the opposite Chern class, so that its value
at `x` is the value of the structure itself at `-x`. -/
theorem isLinkingValue_conj_iff [TopologicalSpace.MetrizableSpace M] :
    IsLinkingValue o τ.conj x q ↔ IsLinkingValue o τ (-x) q := by
  have key : ∀ {τ : SmoothEulerStructure (𝓡 3) M}
      {x : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))},
      IsLinkingValue o τ x q → IsLinkingValue o τ.conj (-x) q := fun {τ x} h => by
    obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, u, y, hz, hj, hτ, hc, hu, hy, rfl⟩ := h
    refine ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S.conjugate, -c, (-1 : ℤ) • u, (-1 : ℂ) • y, hz, hj,
      restrictsTo_conjugate hτ, hc.conjugate, neg_one_zsmul x ▸ hu.zsmul (-1),
      hy.map (f := (-1 : ℤ) • AddMonoidHom.id _) (fun t => by simp) fun x γ => by simp, ?_⟩
    show _ = ((-(1 / 2) * (intersection z ((-1 : ℂ) • y.1) ((-1 : ℂ) • y.1) -
      intersection z ((-1 : ℂ) • y.1) _) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
    rw [intersection_smul, intersection_smul_neg]
    exact congrArg _ (by ring)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := key h
    rwa [SmoothEulerStructure.conj_conj_of_boundaryless] at h1
  · have h1 := key h
    rwa [neg_neg] at h1

/-- Property. Reversing the orientation of the 3-manifold changes the sign of the value. -/
theorem IsLinkingValue.neg_orientation [T2Space M] (h : IsLinkingValue o τ x q) :
    IsLinkingValue (-o) τ x (-q) := by
  have := h.compactSpace
  have := Manifold.metrizableSpace (𝓡 3) M
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, u, y, hz, hj, hτ, hc, hu, hy, rfl⟩ := h
  obtain ⟨T, hT, hTc⟩ := exists_reversed_pair hj S hτ
  refine ⟨W, _, ‹_›, ‹_›, _, ‹_›, -oW, -z, j, T.conjugate, -c, -u, (-1 : ℂ) • y,
    hz.neg_orientation, hj.reverse, hT.conjugate, (hTc _ hc).conjugate, hu.neg_orientation,
    neg_one_zsmul u ▸ hy.map (f := (-1 : ℤ) • AddMonoidHom.id _) (fun t => by simp)
      fun x γ => by simp, ?_⟩
  have hz' : ∀ a b : singularCochain W ℂ 2, intersection (-z) a b = -intersection z a b :=
    fun a b => map_neg _ z
  show _ = ((-(1 / 2) * (intersection (-z) ((-1 : ℂ) • y.1) ((-1 : ℂ) • y.1) -
    intersection (-z) ((-1 : ℂ) • y.1) _) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
  rw [hz', hz', intersection_smul, intersection_smul_neg, ← QuotientAddGroup.mk_neg]
  exact congrArg _ (by ring)

/-- Property. All 4-manifolds, structures and lifts give one value.  The frame, which every closed
connected oriented 3-manifold has, is given. -/
theorem IsLinkingValue.eq [T2Space M] [ConnectedSpace M]
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) {q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)}
    (h : IsLinkingValue o τ x q) (h' : IsLinkingValue o τ x q') : q = q' := by
  have := h.compactSpace
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, u, y, hz, hj, hτ, hc, hu, hy, rfl⟩ := h
  obtain ⟨W', _, _, _, _, _, oW', z', j', S', c', u', y', hz', hj', hτ', hc', hu', hy', rfl⟩ := h'
  obtain rfl := eq_of_isPoincareDual hu hu'
  obtain ⟨m, hm⟩ := exists_products_sub_eq_two_mul he hj hz hτ hc hy hj' hz' hτ' hc' hy'
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩)
  rw [zsmul_one, Int.cast_neg]
  simp only [intersection]
  linear_combination (1 / 2 : ℂ) * hm

/-- Value. The value at the class `0` is zero. -/
theorem IsLinkingValue.eq_zero [T2Space M] [ConnectedSpace M]
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) (h : IsLinkingValue o τ 0 q) : q = 0 := by
  obtain ⟨q', -, h0⟩ := h.exists_forall_zsmul
  exact h.eq he (by simpa using h0 0)

/-- Value. The double of the value is given by the 3-manifold: if the complex cochain `v` lifts a
cocycle with the Poincaré dual `x`, the cocycle `c` is the first Chern class of an extension of `τ`
to any one 4-manifold, and `μ` is a fundamental cycle, it is `(δv ⌣ v + v ⌣ c)[μ]` modulo the
integers.  The frame, which every closed connected oriented 3-manifold has, is given. -/
theorem IsLinkingValue.two_nsmul_eq_of_isChernClass [T2Space M] [ConnectedSpace M]
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) (h : IsLinkingValue o τ x q)
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {j : C(M, W)} (hj : o.IsBoundary j oW)
    {S : FloerAnalysis.AlmostComplexPair oW} (hτ : FloerAnalysis.RestrictsTo (-o) j S.spinC τ)
    {c : relativeCocycles ℤ W ℤ (∅ : Set W) 2} (hc : S.IsChernClass (Submodule.Quotient.mk c))
    {w : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
    (hw : IsPoincareDual o (Submodule.Quotient.mk w) x) {v : singularCochain M ℂ 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w.1 s) {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    2 • q = ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 1
        (singularCoboundary ℂ M ℂ 1 v) v) μ +
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 1 2 v
        fun s => (singularCochainMap ℤ ℤ 2 j c.1 s : ℂ)) μ : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  have := h.compactSpace
  obtain ⟨W', _, _, _, _, _, oW', z', j', S', c', u, y', hz', hj', hτ', hc', hu, hy', rfl⟩ := h
  obtain rfl := eq_of_isPoincareDual hu hw
  obtain ⟨m, n, hm, hn⟩ :=
    exists_products_eq hj' hτ'.1.1 hz' hy' hv hμ (mem_relativeCocycles_iff.1 c'.2).2
  obtain ⟨k, hk⟩ := exists_cochainCup_chernClass_eq he hj' hτ' hc' hj hτ hc hv hμ.boundary_eq_zero
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨m - n - k, ?_⟩
  simp only [intersection]
  rw [hm, hn, hk]
  simp
  ring

/-- Value. So one integral cochain `c` gives the doubles `(δv ⌣ v + v ⌣ c)[μ]` of the values at all
classes. -/
theorem exists_forall_two_nsmul_eq [T2Space M] [ConnectedSpace M]
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) (τ : SmoothEulerStructure (𝓡 3) M) :
    ∃ c : singularCochain M ℤ 2,
      ∀ (w : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1)
        (x : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)))
        (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) (v : singularCochain M ℂ 1)
        (μ : singularChain M 3),
        IsPoincareDual o (Submodule.Quotient.mk w) x → IsLinkingValue o τ x q →
          (∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w.1 s) →
          Manifold.IsFundamentalCycle o μ →
          2 • q = ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 1
              (singularCoboundary ℂ M ℂ 1 v) v) μ +
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 1 2 v
              fun s => (c s : ℂ)) μ : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  by_cases h : ∃ x q, IsLinkingValue o τ x q
  · obtain ⟨-, -, W, _, _, _, _, _, oW, -, j, S, c, -, -, -, hj, hτ, hc, -⟩ := h
    exact ⟨singularCochainMap ℤ ℤ 2 j c.1, fun w x q v μ hw h hv hμ =>
      h.two_nsmul_eq_of_isChernClass he hj hτ hc hw hv hμ⟩
  · exact ⟨0, fun _ x q _ _ _ hq => (h ⟨x, q, hq⟩).elim⟩

/-- Property. The double of the function is quadratic over the linking pairing: if the complex
cochains `v` and `v'` lift cocycles with the duals `x` and `x'`, then its value at the dual of their
sum differs from the sum of its values at `x` and `x'` by the linking numbers
`(δv ⌣ v' + δv' ⌣ v)[μ]`. -/
theorem IsLinkingValue.two_nsmul_eq_add [T2Space M] [ConnectedSpace M]
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e)
    {x' x'' : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))}
    {q' q'' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (h : IsLinkingValue o τ x q)
    (h' : IsLinkingValue o τ x' q') (h'' : IsLinkingValue o τ x'' q'')
    {w w' : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
    (hw : IsPoincareDual o (Submodule.Quotient.mk w) x)
    (hw' : IsPoincareDual o (Submodule.Quotient.mk w') x')
    (hw'' : IsPoincareDual o (Submodule.Quotient.mk (w + w')) x'') {v v' : singularCochain M ℂ 1}
    (hv : ∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w.1 s)
    (hv' : ∀ s, ((v' s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w'.1 s)
    {μ : singularChain M 3} (hμ : Manifold.IsFundamentalCycle o μ) :
    2 • q'' = 2 • q + 2 • q' + ((Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v) v' +
          cochainCup (LinearMap.mul ℂ ℂ) 2 1 (singularCoboundary ℂ M ℂ 1 v') v) μ : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨c, hc⟩ := exists_forall_two_nsmul_eq he τ
  have hadd : ∀ f g : singularCochain M ℂ 3, Finsupp.linearCombination ℤ (f + g) μ =
      Finsupp.linearCombination ℤ f μ + Finsupp.linearCombination ℤ g μ := fun f g => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  rw [hc w x q v μ hw h hv hμ, hc w' x' q' v' μ hw' h' hv' hμ,
    hc (w + w') x'' q'' (v + v') μ hw'' h'' (fun s => ?_) hμ, ← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_add]
  · refine congrArg _ ?_
    simp only [map_add, LinearMap.add_apply, hadd]
    ring
  · exact congrArg₂ (· + ·) (hv s) (hv' s)

end LinkingValue

section CorrectionValue

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {σ : SmoothEulerStructure (𝓡 3) M}
  {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)}

/-- Property. Formula (27), for any 4-manifold: the values are
`-(1/8) ω̃ · ω̃ - (1/4) ω̃ · c(σ̃)`. -/
theorem isQuadraticLinkingValue_iff : CGP.IsQuadraticLinkingValue o σ w ψ ↔
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W (2 + 2)) (j : C(M, W))
      (S : FloerAnalysis.AlmostComplexPair oW) (c : relativeCocycles ℤ W ℤ (∅ : Set W) 2)
      (y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2),
      Manifold.IsFundamentalCycle oW z ∧ o.IsBoundary j oW ∧
        FloerAnalysis.RestrictsTo (-o) j S.spinC σ ∧ S.IsChernClass (Submodule.Quotient.mk c) ∧
        IsConnectingLift j w y ∧ ψ = ((-(1 / 8) * intersection z y.1 y.1 -
          1 / 4 * intersection z y.1 fun s => (c.1 s : ℂ) : ℂ) :
          ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  have := Manifold.metrizableSpace (𝓡 3) M
  constructor
  · rintro ⟨x, hx, W, _, _, _, _, _, oW, z, j, S, c, u, y, hz, hj, hσ, hc, hu, hy, rfl⟩
    have := hσ.1.2.1.compactSpace
    obtain ⟨u₀, hu₀, hd⟩ := exists_isPoincareDual_halfHomology hx
    obtain rfl := eq_of_isPoincareDual hu hd
    let f : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ) →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
      QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft 2) (AddSubgroup.zmultiples_le_of_mem (by simp))
    have hf : ∀ t, f (half t) = t := fun t => by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
      exact congrArg QuotientAddGroup.mk (show (2 : ℂ) * (t * (1 / 2)) = t by ring)
    refine ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S.conjugate, -c, (2 : ℂ) • y, hz, hj,
      SmoothEulerStructure.conj_conj_of_boundaryless σ ▸ restrictsTo_conjugate hσ, hc.conjugate,
      hy.map (f := f) (fun _ => rfl) fun x γ => by rw [hu₀, hf], ?_⟩
    show _ = ((-(1 / 8) * intersection z ((2 : ℂ) • y.1) ((2 : ℂ) • y.1) -
      1 / 4 * intersection z ((2 : ℂ) • y.1) _ : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
    rw [intersection_smul, intersection_smul_neg]
    exact congrArg _ (by ring)
  · rintro ⟨W, _, _, _, _, _, oW, z, j, S, c, y, hz, hj, hσ, hc, hy, rfl⟩
    have := hσ.1.2.1.compactSpace
    obtain ⟨x, hx⟩ := exists_isPoincareDual (I := 𝓡 3) (by simp) o w
    obtain ⟨u, hu, hd⟩ := exists_isPoincareDual_halfHomology hx
    refine ⟨x, hx, W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S.conjugate, -c, u, (1 / 2 : ℂ) • y, hz, hj,
      restrictsTo_conjugate hσ, hc.conjugate, hd,
      hy.map (f := half) (fun t => congrArg _ (mul_comm t (1 / 2))) hu, ?_⟩
    show _ = ((-(1 / 2) * (intersection z ((1 / 2 : ℂ) • y.1) ((1 / 2 : ℂ) • y.1) -
      intersection z ((1 / 2 : ℂ) • y.1) _) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
    rw [intersection_smul, intersection_smul_neg]
    exact congrArg _ (by ring)

/-- Property. All choices give one value of the correction function. -/
theorem eq_of_isQuadraticLinkingValue [ConnectedSpace M]
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : FloerAnalysis.IsPositiveFrame o e) {ψ' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)}
    (h : CGP.IsQuadraticLinkingValue o σ w ψ) (h' : CGP.IsQuadraticLinkingValue o σ w ψ') :
    ψ = ψ' := by
  have := Manifold.metrizableSpace (𝓡 3) M
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨x', hx', h'⟩ := h'
  have := h.compactSpace
  obtain ⟨u, hu, hd⟩ := exists_isPoincareDual_halfHomology hx
  obtain ⟨u', hu', hd'⟩ := exists_isPoincareDual_halfHomology hx'
  obtain rfl : u = u' := sub_eq_zero.1
    (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ _ _ fun y γ => by
      rw [map_sub, hu, hu', sub_self])
  refine h.eq he ?_
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, v, y, hz, hj, hσ, hc, hv, hy, rfl⟩ := h'
  obtain rfl := eq_of_isPoincareDual hv hd'
  exact ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, v, y, hz, hj, hσ, hc, hd, hy, rfl⟩

end CorrectionValue

section Examples

open SphereDisc

/-- Example. On the 3-sphere, which bounds the closed ball, the only value of the correction
function is `0`. -/
theorem isQuadraticLinkingValue_sphere_iff
    (σ : SmoothEulerStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (w : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    CGP.IsQuadraticLinkingValue (Manifold.sphereOrientation 3) σ w ψ ↔ ψ = 0 := by
  have := Manifold.connectedSpace_sphere 3
  have hw := subsingleton_singularCohomology_one_sphere (R := ℤ)
    (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (n := 3) (by norm_num)
  obtain ⟨e, he⟩ := exists_isPositiveFrame_sphere
  have h : CGP.IsQuadraticLinkingValue (Manifold.sphereOrientation 3) σ w 0 := by
    obtain ⟨_, h'⟩ : ∃ ψ', CGP.IsQuadraticLinkingValue (Manifold.sphereOrientation 3) σ w ψ' :=
      ExistsUnique.exists (CGP.existsUnique_isQuadraticLinkingValue ..)
    obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, -, hz, hj, hσ, hc, -, -⟩ :=
      isQuadraticLinkingValue_iff.1 h'
    refine isQuadraticLinkingValue_iff.2 ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, 0, hz, hj, hσ, hc,
      ⟨0, 0, ?_, ?_, fun s => ?_⟩, ?_⟩
    · exact map_zero _
    · exact hw.elim _ _
    · rw [map_zero]
      rfl
    · simp [intersection]
  exact ⟨fun h' => eq_of_isQuadraticLinkingValue he h' h, fun h' => h' ▸ h⟩

/-- Example. On `S² × S¹`, with the structure of minus the velocity `∂θ` of the circles, the only
value of the linking function at the dual of the class with the value `t` on the circles is `t`. -/
theorem isLinkingValue_sphereCircle_iff {t : ℂ}
    {x : SecondHomology BordismB.SphereCircle.Carrier (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))}
    (hx : IsPoincareDual BordismB.SphereCircle.manifold.orientation (circleClass 1 t) x)
    {q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} :
    IsLinkingValue BordismB.SphereCircle.manifold.orientation
      (SmoothEulerStructure.mk _ isRelativeVectorField_neg_circleField) x q ↔ q = t := by
  have := connectedSpace_sphereCircle
  obtain ⟨e, he⟩ := exists_isPositiveFrame_sphereCircle
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, -, y, hz, hj, hS, hc, -, hy, hp, hr⟩ :=
    exists_filling_sphereCircle t
  have h : IsLinkingValue BordismB.SphereCircle.manifold.orientation
      (SmoothEulerStructure.mk _ isRelativeVectorField_neg_circleField) x t :=
    ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, _, y, hz, hj, hS, hc, hx, hy, congrArg _ (by
      rw [intersection, intersection, hp, hr]
      ring)⟩
  exact ⟨fun h' => h'.eq he h, fun h' => h' ▸ h⟩

/-- Example. On `S² × S¹`, with the structure of the velocity `∂θ` of the circles, the only value of
the correction function at the class with the value `t` on the circles is `t/2`. -/
theorem isQuadraticLinkingValue_sphereCircle_iff {t : ℂ}
    {ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} :
    CGP.IsQuadraticLinkingValue BordismB.SphereCircle.manifold.orientation
      (SmoothEulerStructure.mk _ isRelativeVectorField_circleField) (circleClass 2 t) ψ ↔
        ψ = ((t / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  have := Manifold.metrizableSpace (𝓡 3) BordismB.SphereCircle.Carrier
  have := connectedSpace_sphereCircle
  obtain ⟨e, he⟩ := exists_isPositiveFrame_sphereCircle
  obtain ⟨x, hx⟩ := exists_isPoincareDual (I := 𝓡 3) (by simp)
    BordismB.SphereCircle.manifold.orientation (circleClass 2 t)
  have h : CGP.IsQuadraticLinkingValue BordismB.SphereCircle.manifold.orientation
      (SmoothEulerStructure.mk _ isRelativeVectorField_circleField) (circleClass 2 t) (t / 2 : ℂ) :=
    ⟨x, hx, by
      rw [SmoothEulerStructure.conj_mk_eq_mk_neg,
        isLinkingValue_sphereCircle_iff (isPoincareDual_halfHomology_circleClass hx)]
      exact congrArg _ (by ring)⟩
  exact ⟨fun h' => eq_of_isQuadraticLinkingValue he h' h, fun h' => h' ▸ h⟩

/-- Example. Real projective three-space bounds the disc bundle of the tangent bundle of the
2-sphere.  With the restriction of a complex structure of that bundle with the Chern class zero the
only value of the linking function at a certain class is `1/4`. -/
theorem exists_isLinkingValue_projectiveSpace_iff :
    ∃ (τ : SmoothEulerStructure (𝓡 3) projectiveSpace.carrier)
      (x : SecondHomology projectiveSpace.carrier (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))),
      ∀ q, IsLinkingValue projectiveSpace.orientation τ x q ↔
        q = ((1 / 4 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨W, z, S, τ, u, y, hz, hj, hτ, hc, hy, h2⟩ := exists_filling_projectiveSpace
  obtain ⟨x, hx⟩ := exists_isPoincareDual (I := 𝓡 3) (by simp) projectiveSpace.orientation u
  let c : relativeCocycles ℤ W.carrier ℤ (∅ : Set W.carrier) 2 := 0
  have h : IsLinkingValue projectiveSpace.orientation τ x (1 / 4 : ℂ) := by
    refine ⟨W.carrier, _, inferInstance, inferInstance, _, inferInstance, _, z, W.outEnd, S, c, u,
      y, hz, hj, hτ, hc, hx, hy, congrArg _ ?_⟩
    rw [intersection, intersection, h2, show (fun s => ((c.1 s : ℤ) : ℂ)) = 0 from
      funext fun _ => Int.cast_zero, map_zero, Finsupp.linearCombination_zero]
    norm_num
  have := connectedSpace_projectiveSpace
  obtain ⟨e, he⟩ := exists_isPositiveFrame_projectiveSpace
  exact ⟨τ, x, fun q => ⟨fun h' => h'.eq he h, fun h' => h' ▸ h⟩⟩

end Examples

end ComparisonTheorems.QuadraticLinking
