/-
Oriented manifold structures pushed forward along surjective local homeomorphisms.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Transition maps which preserve an orientation

A surjective local homeomorphism `q` from an oriented manifold `M` whose identifications are made
by orientation-preserving smooth maps makes its target an oriented manifold, with `q` an
orientation-preserving local diffeomorphism.

## Main definitions

* `BordismPresentation.Signature.HasOrientedTransitions o q`: whenever `q x = q y`, an
  orientation-preserving smooth map near `x` sends `x` to `y` and commutes with `q`.

## Main results

* `HasOrientedTransitions.of_coord`: transitions read in a common coordinate.
* `HasOrientedTransitions.sumElim`: one more piece, openly embedded, is added to a map.
* `HasOrientedTransitions.exists_manifold`: the oriented manifold structure of the target.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold J ∞ Z]
  {Y : Type}

/-- The map `q` has orientation-preserving smooth transitions: whenever `q x = q y`, some map
`φ` which is smooth at `x` and preserves orientation there sends `x` to `y` and satisfies
`q (φ z) = q z` for all `z` near `x`. -/
def HasOrientedTransitions (o : Manifold.Orientation I M) (q : M → Y) : Prop :=
  ∀ x y : M, q x = q y → ∃ φ : M → M, ContMDiffAt I I ∞ φ x ∧ o.PreservesAt o φ x ∧ φ x = y ∧
    ∀ᶠ z in 𝓝 x, q (φ z) = q z

omit [FiniteDimensional ℝ E] in
/-- The local inverse of a local diffeomorphism which preserves orientation preserves
orientation. -/
theorem preservesAt_localInverse {o : Manifold.Orientation I M} {oZ : Manifold.Orientation J Z}
    {f : M → Z} {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x) (ho : o.PreservesAt oZ f x) :
    oZ.PreservesAt o hf.localInverse (f x) := by
  refine Orientation.PreservesAt.of_comp_right ho ?_
    (hf.localInverse_contMDiffAt.mdifferentiableAt (by simp))
    (hf.contMDiffAt.mdifferentiableAt (by simp))
  exact (Orientation.preservesAt_id o x).congr_of_eventuallyEq
    hf.localInverse_eventuallyEq_left.symm

omit [FiniteDimensional ℝ E] in
/-- Transitions read in a common coordinate: if near `x` and near `y` the map `q` is `ι ∘ G` for
a map `G` which is an orientation-preserving local diffeomorphism at both points and takes the
same value at both, then a smooth orientation-preserving map near `x` sends `x` to `y` and
commutes with `q`. -/
theorem exists_transition_of_coord {o : Manifold.Orientation I M}
    {oZ : Manifold.Orientation J Z} {q : M → Y} {ι : Z → Y} {G : M → Z} {x y : M}
    (hx : IsLocalDiffeomorphAt I J ∞ G x) (hxo : o.PreservesAt oZ G x)
    (hy : IsLocalDiffeomorphAt I J ∞ G y) (hyo : o.PreservesAt oZ G y) (hxy : G x = G y)
    (hqx : ∀ᶠ z in 𝓝 x, q z = ι (G z)) (hqy : ∀ᶠ z in 𝓝 y, q z = ι (G z)) :
    ∃ φ : M → M, ContMDiffAt I I ∞ φ x ∧ o.PreservesAt o φ x ∧ φ x = y ∧
      ∀ᶠ z in 𝓝 x, q (φ z) = q z := by
  have h1 : hy.localInverse (G x) = y := by
    rw [hxy]
    exact hy.localInverse_left_inv hy.localInverse_mem_target
  have hinv : ContMDiffAt J I ∞ hy.localInverse (G x) := by
    rw [hxy]
    exact hy.localInverse_contMDiffAt
  have hφ : ContMDiffAt I I ∞ (hy.localInverse ∘ G) x := ContMDiffAt.comp x hinv hx.contMDiffAt
  have hio : oZ.PreservesAt o hy.localInverse (G x) := by
    rw [hxy]
    exact preservesAt_localInverse hy hyo
  refine ⟨hy.localInverse ∘ G, hφ, hio.comp hxo (hinv.mdifferentiableAt (by simp))
    (hx.contMDiffAt.mdifferentiableAt (by simp)), h1, ?_⟩
  have hc : Tendsto (hy.localInverse ∘ G) (𝓝 x) (𝓝 y) := by
    have := hφ.continuousAt
    rwa [ContinuousAt, comp_apply, h1] at this
  have h2 : ∀ᶠ z in 𝓝 x, G (hy.localInverse (G z)) = G z := by
    have h3 : ∀ᶠ w in 𝓝 (G x), G (hy.localInverse w) = w := by
      rw [hxy]
      exact hy.localInverse_eventuallyEq_right
    exact hx.contMDiffAt.continuousAt.eventually h3
  filter_upwards [hqx, hc.eventually hqy, h2] with z hz1 hz2 hz3
  rw [hz2, comp_apply, hz3, hz1]

omit [FiniteDimensional ℝ E] in
/-- A map out of a disjoint union has oriented transitions when the map on the first summand
has, the map on the second is injective, and near each of its points with a value of the first it
is the first map after an orientation-preserving local diffeomorphism. -/
theorem HasOrientedTransitions.sumElim {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I M'} {q : M → Y} {G : M' → Y}
    (hq : HasOrientedTransitions o q) (hG : Injective G)
    (hlink : ∀ p, G p ∈ range q → ∃ φ : M' → M, IsLocalDiffeomorphAt I I ∞ φ p ∧
      o'.PreservesAt o φ p ∧ ∀ᶠ z in 𝓝 p, G z = q (φ z)) :
    HasOrientedTransitions (o.sum o') (Sum.elim q G) := by
  rintro (a | b) (a' | b') hab
  · obtain ⟨φ, hφ, hφo, hφa, hφq⟩ := hq a a' hab
    refine ⟨Sum.elim (Sum.inl ∘ φ) Sum.inr, contMDiffAt_sum_inl_iff.2
      ((ContMDiff.inl.contMDiffAt (x := φ a)).comp a hφ),
      (Orientation.preservesAt_comp_inl_iff o o' (o.sum o') _ a).1
        ((Orientation.preservesAt_inl_comp_iff o o' o φ a).2 hφo), by simp [hφa], ?_⟩
    rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map]
    filter_upwards [hφq] with z hz using by simpa using hz
  · -- from the first summand to the second
    obtain ⟨φ, hφ, hφo, hφq⟩ := hlink b' ⟨a, hab⟩
    obtain ⟨ψ, hψ, hψo, hψa, hψq⟩ := hq a (φ b') (hab.trans hφq.self_of_nhds)
    have hinv : ContMDiffAt I I ∞ hφ.localInverse (ψ a) := by
      rw [hψa]
      exact hφ.localInverse_contMDiffAt
    have hinvo : o.PreservesAt o' hφ.localInverse (ψ a) := by
      rw [hψa]
      exact preservesAt_localInverse hφ hφo
    have hval : hφ.localInverse (ψ a) = b' := by
      rw [hψa]
      exact hφ.localInverse_left_inv hφ.localInverse_mem_target
    have hcd : ContMDiffAt I I ∞ (hφ.localInverse ∘ ψ) a := hinv.comp a hψ
    have hco : o.PreservesAt o' (hφ.localInverse ∘ ψ) a :=
      hinvo.comp hψo (hinv.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
    refine ⟨Sum.elim (Sum.inr ∘ (hφ.localInverse ∘ ψ)) Sum.inr,
      contMDiffAt_sum_inl_iff.2 ((ContMDiff.inr.contMDiffAt (x := _)).comp a hcd),
      (Orientation.preservesAt_comp_inl_iff o o' (o.sum o') _ a).1
        ((Orientation.preservesAt_inr_comp_iff o o' o (hφ.localInverse ∘ ψ) a).2 hco),
      by simp [hval], ?_⟩
    rw [← IsOpenEmbedding.inl.map_nhds_eq, eventually_map]
    have hc : Tendsto (hφ.localInverse ∘ ψ) (𝓝 a) (𝓝 b') := by
      have := hcd.continuousAt
      rwa [ContinuousAt, comp_apply, hval] at this
    have h2 : ∀ᶠ z in 𝓝 a, φ (hφ.localInverse (ψ z)) = ψ z := by
      have h3 : ∀ᶠ w in 𝓝 (ψ a), φ (hφ.localInverse w) = w := by
        rw [hψa]
        exact hφ.localInverse_eventuallyEq_right
      exact hψ.continuousAt.eventually h3
    filter_upwards [hψq, hc.eventually hφq, h2] with z hz1 hz2 hz3
    simp only [Sum.elim_inl, comp_apply, Sum.elim_inr] at hz2 ⊢
    rw [hz2, hz3, hz1]
  · -- from the second summand to the first
    obtain ⟨φ, hφ, hφo, hφq⟩ := hlink b ⟨a', hab.symm⟩
    obtain ⟨ψ, hψ, hψo, hψa, hψq⟩ := hq (φ b) a' (hφq.self_of_nhds.symm.trans hab)
    refine ⟨Sum.elim Sum.inl (Sum.inl ∘ (ψ ∘ φ)),
      contMDiffAt_sum_inr_iff.2
        ((ContMDiff.inl.contMDiffAt (x := _)).comp b (hψ.comp b hφ.contMDiffAt)),
      (Orientation.preservesAt_comp_inr_iff o o' (o.sum o') _ b).1
        ((Orientation.preservesAt_inl_comp_iff o o' o' (ψ ∘ φ) b).2
          (hψo.comp hφo (hψ.mdifferentiableAt (by simp))
            (hφ.contMDiffAt.mdifferentiableAt (by simp)))),
      by simp [hψa], ?_⟩
    rw [← IsOpenEmbedding.inr.map_nhds_eq, eventually_map]
    filter_upwards [hφq, hφ.contMDiffAt.continuousAt.eventually hψq] with z hz1 hz2
    simp only [Sum.elim_inr, comp_apply, Sum.elim_inl]
    rw [hz2, hz1]
  · refine ⟨id, contMDiffAt_id, Orientation.preservesAt_id _ _,
      congrArg Sum.inr (hG hab), Eventually.of_forall fun _ => rfl⟩

/-- The target of a surjective local homeomorphism with oriented transitions is an oriented
manifold, and the map is an orientation-preserving local diffeomorphism onto it. -/
theorem HasOrientedTransitions.exists_manifold [TopologicalSpace Y]
    {o : Manifold.Orientation I M} {q : M → Y} (h : HasOrientedTransitions o q)
    (hq : IsLocalHomeomorph q) (hsurj : Surjective q) :
    ∃ (_ : ChartedSpace H Y) (_ : IsManifold I ∞ Y) (oY : Manifold.Orientation I Y),
      IsLocalDiffeomorph I I ∞ q ∧ o.Preserves oY q := by
  have htr : HasContMDiffTransitions I ∞ q := fun x y hxy => by
    obtain ⟨φ, hφ, -, hφx, hφq⟩ := h x y hxy
    exact ⟨φ, hφ, hφx, hφq⟩
  let cs : ChartedSpace H Y := hq.chartedSpace hsurj
  have hY : IsManifold I ∞ Y := isManifold_chartedSpace hq hsurj htr
  have hd : IsLocalDiffeomorph I I ∞ q := isLocalDiffeomorph_chartedSpace hq hsurj htr
  obtain ⟨oY, hoY, -⟩ := Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞)
    (by simp) o hd hsurj fun x y hxy => by
      obtain ⟨φ, hφ, hφo, hφx, hφq⟩ := h x y hxy
      exact ⟨φ, hφx, hφq, hφ.mdifferentiableAt (by simp), hφo⟩
  exact ⟨cs, hY, oY, hd, hoY⟩

end BordismPresentation.Signature

end
