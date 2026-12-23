import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Mathlib.Topology.Homotopy.Lifting

/-!
# The developing map as a product of changes of charts along a path

Let `P` be a hyperbolic structure on `X` with its developing map `dev : E → H³`. A path `α` in
`X` is cut at times `0 = t 0 ≤ t 1 ≤ … ≤ t (n + 1) = 1` so that its `i`-th piece lies in the domain
of a chart `φ i`, and near the point `α (t (i + 1))` the chart `φ i` is the chart `φ (i + 1)`
followed by the isometry `g i`. Then the value of the developing map at the class of `α`, the end
point of the lift of `α` to `E`, is `g 0 * g 1 * ⋯ * g (n - 1)` applied to `φ n (α 1)`. Every
path can be cut in this way, so this product determines the developing map, and it depends only
on the homotopy class of the path.
-/

open Set Filter Topology unitInterval Hyperbolic

namespace Checks.DevelopingPath

variable {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- While a path stays in the domain of one chart, the developing map continues this chart by one
and the same isometry. -/
theorem eventually_dev_eq_of_mem_Icc (P : DevelopingPair e) {a : C(I, E)} {u v : I}
    {φ : OpenPartialHomeomorph X UpperHalfSpace} (hφ : φ ∈ P.atlas)
    (hsub : ∀ s ∈ Icc u v, e.symm (Quotient.mk _ (a s)) ∈ φ.source)
    {h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hu : ∀ᶠ q in 𝓝 (a u), P.dev q = h (φ (e.symm (Quotient.mk _ q)))) {s : I}
    (hs : s ∈ Icc u v) :
    ∀ᶠ q in 𝓝 (a s), P.dev q = h (φ (e.symm (Quotient.mk _ q))) := by
  have hπ : IsLocalHomeomorph fun p : E => e.symm (Quotient.mk _ p) :=
    P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph
  -- two isometries that both continue the chart near one point agree
  have huniq : ∀ (p : E) (k k' : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (∀ᶠ q in 𝓝 p, P.dev q = k (φ (e.symm (Quotient.mk _ q)))) →
      (∀ᶠ q in 𝓝 p, P.dev q = k' (φ (e.symm (Quotient.mk _ q)))) → k = k' := by
    intro p k k' hk hk'
    refine inv_injective (eq_of_eventually_apply_dev_eq hπ P.exists_mem_atlas
      P.dev_eventuallyEq (p := p) ?_)
    filter_upwards [hk, hk'] with q h1 h2
    conv_lhs => rw [h1]
    rw [h2, IsometryEquiv.inv_apply_self, IsometryEquiv.inv_apply_self]
  choose k hk using fun r : Icc u v => P.dev_eventuallyEq φ hφ (a r) (hsub r r.2)
  have hconst : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq k).2 fun r => ?_
    have hcont : ContinuousAt (fun r' : Icc u v => a r') r :=
      (a.continuous.comp continuous_subtype_val).continuousAt
    filter_upwards [hcont.eventually (eventually_eventually_nhds.2 (hk r))] with r' hr'
    exact huniq _ _ _ (hk r') hr'
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := u) (b := v))
  have hu' : u ∈ Icc u v := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [huniq _ _ _ hu (hk ⟨u, hu'⟩), hconst.apply_eq_of_preconnectedSpace ⟨u, hu'⟩ ⟨s, hs⟩]
  exact hk ⟨s, hs⟩

/-- **The developing map along a path.** Let the developing map be the chart `φ 0` near `p₀`, and
let `α` be a path in `X` that starts at the projection of `p₀`, cut at the times `t i` so that the
piece from `t i` to `t (i + 1)` lies in the domain of the chart `φ i`, where `φ i` is
`φ (i + 1)` followed by the isometry `g i` near `α (t (i + 1))`. Then the developing map sends the
end point of the lift of `α` to `g 0 * g 1 * ⋯ * g (n - 1)` applied to `φ n (α 1)`. -/
theorem dev_liftPath_one_eq_prod (P : DevelopingPair e) {α : C(I, X)} {p₀ : E}
    (hα : α 0 = e.symm (Quotient.mk _ p₀)) {n : ℕ} {t : ℕ → I} (ht : Monotone t) (h0 : t 0 = 0)
    (h1 : t (n + 1) = 1) {φ : ℕ → OpenPartialHomeomorph X UpperHalfSpace}
    (hφ : ∀ i ≤ n, φ i ∈ P.atlas) (hsub : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t (i + 1)), α s ∈ (φ i).source)
    {g : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∀ i < n, ∀ᶠ y in 𝓝 (α (t (i + 1))), φ i y = g i (φ (i + 1) y))
    (hstart : ∀ᶠ q in 𝓝 p₀, P.dev q = φ 0 (e.symm (Quotient.mk _ q))) :
    P.dev (P.isQuotientCoveringMap_proj.isCoveringMap.liftPath α p₀ hα 1) =
      ((List.range n).map g).prod (φ n (α 1)) := by
  have hcov := P.isQuotientCoveringMap_proj.isCoveringMap
  set a : C(I, E) := hcov.liftPath α p₀ hα with ha
  have hlift : ∀ s, e.symm (Quotient.mk _ (a s)) = α s := congr_fun (hcov.liftPath_lifts α p₀ hα)
  have key : ∀ i ≤ n, ∀ᶠ q in 𝓝 (a (t i)),
      P.dev q = ((List.range i).map g).prod (φ i (e.symm (Quotient.mk _ q))) := by
    intro i hi
    induction i with
    | zero =>
      rw [h0, ha, hcov.liftPath_zero α p₀ hα]
      exact hstart
    | succ i ih =>
      have h2 := eventually_dev_eq_of_mem_Icc P (hφ i (by lia))
        (fun s hs => (hlift s).symm ▸ hsub i (by lia) s hs) (ih (by lia))
        (right_mem_Icc.2 (ht i.le_succ))
      have h3 := hcov.continuous.continuousAt.eventually
        ((hlift (t (i + 1))).symm ▸ hg i (by lia))
      filter_upwards [h2, h3] with q h4 h5
      rw [h4, h5, List.range_succ, List.map_append, List.prod_append]
      simp
  have h2 := eventually_dev_eq_of_mem_Icc P (hφ n le_rfl)
    (fun s hs => (hlift s).symm ▸ hsub n le_rfl s hs) (key n le_rfl)
    (right_mem_Icc.2 (ht n.le_succ))
  rw [h1] at h2
  rw [h2.self_of_nhds, hlift]

/-- Every path in `X` can be cut into finitely many pieces, each in the domain of a chart, the
first of them a given chart at the start of the path, such that each chart is the next one
followed by an isometry near the point where the path passes from the one to the other. -/
theorem exists_charts_along (H : HyperbolicStructure X) (α : C(I, X))
    {φ₀ : OpenPartialHomeomorph X UpperHalfSpace} (hφ₀ : φ₀ ∈ H.atlas) (hα : α 0 ∈ φ₀.source) :
    ∃ (n : ℕ) (t : ℕ → I) (φ : ℕ → OpenPartialHomeomorph X UpperHalfSpace)
      (g : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace), Monotone t ∧ t 0 = 0 ∧ t (n + 1) = 1 ∧ φ 0 = φ₀ ∧
      (∀ i, φ i ∈ H.atlas) ∧ (∀ i, ∀ s ∈ Icc (t i) (t (i + 1)), α s ∈ (φ i).source) ∧
      ∀ i, ∀ᶠ y in 𝓝 (α (t (i + 1))), φ i y = g i (φ (i + 1) y) := by
  obtain ⟨u, hu0, hu, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun ψ : H.atlas => α ⁻¹' ψ.1.source)
    (fun ψ => ψ.1.open_source.preimage α.continuous) fun s _ => by
      obtain ⟨ψ, hψ, hs⟩ := H.exists_mem_atlas (α s)
      exact mem_iUnion.2 ⟨⟨ψ, hψ⟩, hs⟩
  choose ψ hψ using hsub
  -- the first piece is the starting point alone, in the given chart
  let t : ℕ → I := fun i => u (i - 1)
  let φ : ℕ → OpenPartialHomeomorph X UpperHalfSpace := fun i => i.casesOn φ₀ fun i => (ψ i).1
  have hφ : ∀ i, φ i ∈ H.atlas := fun i => by
    cases i with
    | zero => exact hφ₀
    | succ i => exact (ψ i).2
  have hsub : ∀ i, ∀ s ∈ Icc (t i) (t (i + 1)), α s ∈ (φ i).source := fun i s hs => by
    cases i with
    | zero =>
      have h : s = 0 := le_antisymm (hs.2.trans hu0.le) unitInterval.nonneg'
      rwa [h]
    | succ i => exact hψ i hs
  have ht : Monotone t := fun i j hij => hu (by lia)
  choose g hg using fun i => H.compatible _ (hφ (i + 1)) _ (hφ i) (α (t (i + 1)))
    ⟨hsub (i + 1) _ (left_mem_Icc.2 (ht (by lia))), hsub i _ (right_mem_Icc.2 (ht (by lia)))⟩
  exact ⟨m, t, φ, g, ht, hu0, hm m le_rfl, rfl, hφ, hsub, hg⟩

end Checks.DevelopingPath
