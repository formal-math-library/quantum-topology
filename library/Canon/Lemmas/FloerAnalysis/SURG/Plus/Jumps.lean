/-
Domains of discs and triangles read along segments of local coordinates.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Jumps of domains in coordinates

Every class of discs or of triangles has a function on the points off its curves that gives its
multiplicities, is constant on the regions and jumps by the passages of the edges.  A segment of
positive coordinates that meets the curves only at its middle, crossing there from the right to
the left, finds this jump at its two ends.  So sums of the exponents of a class at given points
with any weights are sums of values of such a function.

## Main results

* `FloerAnalysis.Surgery.Plus.sub_eq_of_hasJump_coords`, `sub_eq_of_hasJump_coords_near`: the two
  ends of a segment.
* `FloerAnalysis.Surgery.Plus.exists_triangleDomain`, `exists_discDomain`: the functions.
* `FloerAnalysis.Surgery.Plus.sum_exponentOf_smul`: the sums of the exponents.
-/

open Set Filter Topology Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Surgery.Plus

variable {S : Type*} [TopologicalSpace S]

/-- A function constant on the components off `C` is constant on connected sets off `C`. -/
theorem eq_of_isPreconnected {C : Set S} {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {T : Set S}
    (hT : IsPreconnected T) (hTC : T ⊆ Cᶜ) {p q : S} (hp : p ∈ T) (hq : q ∈ T) : f p = f q :=
  (hf p (hTC hp) q (hT.subset_connectedComponentIn hp hTC hq)).symm

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A segment across a curve.**  In coordinates `P` that are positive at `γ θ` a segment of
direction `e` through `γ θ`, otherwise off `C`, crosses a curve that is `P ∘ γ` near `θ` from the
right to the left when `e` is to the left of the velocity, and finds the jump there. -/
theorem sub_eq_of_hasJump_coords_near {P : ℝ × ℝ → S} {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {c : Circle → S}
    (hinj : Injective c) (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {θ : ℝ} {n : ℤ} (hn : HasJump f c θ n)
    (hloc : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ C → y ∈ range c) {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hγ : HasDerivAt γ v θ) (hcγ : ∀ᶠ φ in 𝓝 θ, c (Circle.exp φ) = P (γ φ))
    (hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P (γ θ))
    (hpos : 0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P (γ θ) ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P (γ θ) ((0 : ℝ), (1 : ℝ))))
    {e : ℝ × ℝ} (hve : 0 < v.1 * e.2 - v.2 * e.1) {τ : ℝ} (hτ : 0 < τ)
    (hσc : ContinuousOn (fun t : ℝ => P (γ θ + t • e)) (Icc (-τ) τ))
    (hoff : ∀ t ∈ Icc (-τ) τ, t ≠ 0 → P (γ θ + t • e) ∉ C) :
    f (P (γ θ + τ • e)) - f (P (γ θ + (-τ) • e)) = n := by
  set x₀ := P (γ θ)
  set D : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P (γ θ)
  have hD : HasFDerivAt (fun r => chartAt ℂ x₀ (P r)) D (γ θ) := by
    have h := hP.hasMFDerivAt.2
    simp only [mfld_simps, Function.comp_def] at h
    exact hasFDerivWithinAt_univ.1 h
  have hθ : c (Circle.exp θ) ∈ (chartAt ℂ x₀).source := by
    rw [hcγ.self_of_nhds]
    exact mem_chart_source ℂ _
  have hvel : coordVelocity c x₀ (Circle.exp θ) = D v := by
    refine (hasDerivAt_coordVelocity hc hθ).unique ?_
    refine (hD.comp_hasDerivAt θ hγ).congr_of_eventuallyEq ?_
    filter_upwards [hcγ] with r hr using congrArg _ hr
  have hσ : HasDerivAt (fun t : ℝ => chartAt ℂ x₀ (P (γ θ + t • e))) (D e) 0 := by
    refine hD.comp_hasDerivAt_of_eq (f := fun t : ℝ => γ θ + t • e) 0 ?_ (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (γ θ)
  refine (HS.sub_eq_of_crossing_path hC hf hinj hc hv hn hloc hθ hτ
    (σ := fun t => P (γ θ + t • e)) hσc (by simp [hcγ.self_of_nhds]) hoff hσ).1 ?_
  have him : ∀ u w : ℂ, (conj u * w).im = signedArea u w := fun u w => by
    simp [signedArea]
    ring
  rw [hvel, him, Isotopy.signedArea_map]
  exact mul_pos hve hpos

/-- The same for a curve that is `P ∘ γ` throughout. -/
theorem sub_eq_of_hasJump_coords {P : ℝ × ℝ → S} {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {c : Circle → S}
    (hinj : Injective c) (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {θ : ℝ} {n : ℤ} (hn : HasJump f c θ n)
    (hloc : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ C → y ∈ range c) {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hγ : HasDerivAt γ v θ) (hcγ : ∀ φ, c (Circle.exp φ) = P (γ φ))
    (hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P (γ θ))
    (hpos : 0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P (γ θ) ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) P (γ θ) ((0 : ℝ), (1 : ℝ))))
    {e : ℝ × ℝ} (hve : 0 < v.1 * e.2 - v.2 * e.1) {τ : ℝ} (hτ : 0 < τ)
    (hσc : ContinuousOn (fun t : ℝ => P (γ θ + t • e)) (Icc (-τ) τ))
    (hoff : ∀ t ∈ Icc (-τ) τ, t ≠ 0 → P (γ θ + t • e) ∉ C) :
    f (P (γ θ + τ • e)) - f (P (γ θ + (-τ) • e)) = n :=
  sub_eq_of_hasJump_coords_near hC hf hinj hc hv hn hloc hγ (Eventually.of_forall hcγ) hP hpos hve
    hτ hσc hoff

/-- The sum of exponents with weights is that of the multiplicities where these are unique and
non-negative. -/
theorem sum_exponentOf_smul {l : ℕ} {P : Fin l → ℤ → Prop} {n : Fin l → ℤ}
    (h : ∀ i m, P i m ↔ m = n i) (h0 : ∀ i m, P i m → 0 ≤ m) {M : Type*} [AddCommGroup M]
    (w : Fin l → M) : ∑ i, Degeneration.exponentOf P i • w i = ∑ i, n i • w i :=
  Finset.sum_congr rfl fun i _ => by
    rw [Degeneration.exponentOf_eq h, ← natCast_zsmul,
      Int.toNat_of_nonneg (h0 i _ ((h i _).2 rfl))]

variable [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}

/-- Every class of triangles has a domain that gives its multiplicities off the curves. -/
theorem exists_triangleDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ f : S → ℤ, HS.IsTriangleDomain a b c x y v f ∧
      ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c →
        ∀ n, IsTriangleMultiplicity p ψ n ↔ n = f p := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨f, hf, hdom⟩ := HS.exists_isTriangleDomain ha hb hc hu
  refine ⟨f, hdom, fun p h₁ h₂ h₃ n => ?_⟩
  refine (isTriangleMultiplicity_mk_iff (fun k hk => h₁ (mem_iUnion.2 ⟨k, hk⟩))
    (fun k hk => h₂ (mem_iUnion.2 ⟨k, hk⟩)) (fun k hk => h₃ (mem_iUnion.2 ⟨k, hk⟩)) hu).trans ?_
  exact ⟨fun h => h.unique SymmetricProductSpace.isQuotientMap_mk.surjective (hf p h₁ h₂ h₃),
    fun h => h ▸ hf p h₁ h₂ h₃⟩

omit [RiemannSurface S] [Nonempty S] in
/-- The domain of a triangle is constant on the components off the three families. -/
theorem constant_of_isTriangleDomain {f : S → ℤ} (h : HS.IsTriangleDomain a b c x y v f) :
    ∀ u ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ,
      ∀ u' ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ u, f u' = f u := by
  have e : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c =
      (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ := by
    rw [Set.sdiff_sdiff, ← compl_eq_univ_sdiff]
  simpa only [e] using h.const

/-- Every class of discs has a domain, constant on the regions and with the jumps of the two
edges, that gives its multiplicities off the curves. -/
theorem exists_discDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) :
    ∃ f : S → ℤ,
      (∀ u ∈ (circleSet a ∪ circleSet b)ᶜ,
        ∀ u' ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ u, f u' = f u) ∧
      HS.HasEdgeJumps f a (circleSet b) x y ∧ HS.HasEdgeJumps f b (circleSet a) y x ∧
      ∀ p, p ∉ circleSet a → p ∉ circleSet b →
        ∀ n, IsClassMultiplicity (range ∘ a) (range ∘ b) p φ n ↔ n = f p := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hoff : offCurves (range ∘ a) (range ∘ b) = (circleSet a ∪ circleSet b)ᶜ := rfl
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ := exists_boundary_jumps ha hb hf
  refine ⟨f, fun u hu u' hu' => ?_,
    ⟨s, t, hs, ht, fun k θ h => hja k θ fun j hj => h (mem_iUnion.2 ⟨j, hj⟩)⟩,
    ⟨s', t', hs', ht', fun k θ h => hjb k θ fun j hj => h (mem_iUnion.2 ⟨j, hj⟩)⟩,
    fun p h₁ h₂ n => hf p (by rw [hoff]; exact fun h => h.elim h₁ h₂) n⟩
  exact hf.eq_of_mem_connectedComponentIn
    (fun k => (isCompact_range (ha.continuous k)).isClosed)
    (fun k => (isCompact_range (hb.continuous k)).isClosed) (hoff ▸ hu) (hoff ▸ hu')

end FloerAnalysis.Surgery.Plus

end
