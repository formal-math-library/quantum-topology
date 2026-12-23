/-
The value of a relative class on the fundamental class of a bounding manifold.
-/
import Canon.Lemmas.Bordism.P1.FundamentalChain
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# The value of a relative class on the fundamental class

Any two fundamental cycles of a bounding manifold are homologous relative to its boundary.  So a
relative class has one value on the fundamental class, and for a form that vanishes near the
boundary and represents the class this value is the integral of the form.

## Main results

* `ComparisonTheorems.FramingNumber.homologousRel_boundary`: the uniqueness of fundamental cycles.
* `ComparisonTheorems.FramingNumber.integral_eq_evalChain`: the value as an integral.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold AlgebraicTopology

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The value of a relative class on a relative cycle depends on the class of the cycle only. -/
theorem evalChain_eq_of_homologousRel {R A X : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [TopologicalSpace X] {S : Set X} {n : ℕ} {z z' : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (hz' : singularChainBoundary X n z' ∈ singularChainsIn X S (n - 1))
    (h : HomologousRel S z z') (c : relativeCohomology R X A S n) :
    relativeCohomology.evalChain R A z hz c = relativeCohomology.evalChain R A z' hz' c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨w, u, hu, hw⟩ := h
  rw [relativeCohomology.evalChain_mk, relativeCohomology.evalChain_mk, eq_comm, ← sub_eq_zero,
    ← map_sub, show z' - z = (z' - z - u) + u by abel, map_add,
    linearCombination_eq_zero_of_mem_relativeCochains φ.2.1 hu, add_zero, ← hw,
    ← linearCombination_singularCoboundary_eq (R := R) n φ.1 w,
    show singularCoboundary R X A n φ.1 = 0 from φ.2.2]
  exact linearCombination_zero_cochain w

/-- Pushing a chain forward along a map and back along a left inverse gives the chain. -/
theorem singularChainPush_leftInverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (h : ∀ x, g (f x) = x) {n : ℕ} (z : singularChain X n) :
    singularChainPush n g (singularChainPush n f z) = z := by
  rw [singularChainPush, singularChainPush, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_comp, show singularSimplexMap n g ∘ singularSimplexMap n f = id from
      funext fun s => SingularSimplex.ext_toMap fun t => h _, Finsupp.mapDomain_id]

/-- A diffeomorphism that preserves the orientations carries fundamental cycles to fundamental
cycles, also between different models. -/
theorem isFundamentalCycle_push {E E' : Type} {H H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o : Orientation I M}
    {o' : Orientation I' M'} {n : ℕ} {z : singularChain M n} (hz : IsFundamentalCycle o z)
    (hn : Module.finrank ℝ E' = n) (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    IsFundamentalCycle o' (singularChainPush n ⟨ψ, ψ.continuous⟩ z) := by
  obtain ⟨hn', hb, hloc⟩ := isFundamentalCycle_iff.1 hz
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine isFundamentalCycle_iff.2 ⟨hn, ?_, fun x' hx' => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ _ (fun x hx => ?_) hb
    exact ((ψ.isLocalDiffeomorph x).isBoundaryPoint_iff h0).1 hx
  · obtain ⟨x, rfl⟩ := ψ.surjective x'
    have hx : I.IsInteriorPoint x := ((ψ.isLocalDiffeomorph x).isInteriorPoint_iff h0).2 hx'
    exact IsLocalCycleAt.push hn' (⟨ψ, ψ.continuous⟩ : C(M, M')) hx hx'
      (ψ.mdifferentiable h0 x) (hψ x) (fun y hy => ψ.injective hy) (hloc x hx)

variable {m : ℕ} {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P]
  [IsManifold (𝓡 m) ∞ P] {o : Manifold.Orientation (𝓡 m) P} (W : BordismB.Bounding (𝓡 m) P o)

/-- **A smooth chain in the fundamental class.**  A fundamental cycle of a bounding manifold is
homologous, relative to the boundary, to a smooth chain that computes the integrals of the forms
that vanish near the boundary. -/
theorem exists_smooth_homologousRel_boundary
    [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))]
    [BorelSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))]
    {z : singularChain W.carrier (m + 1)} (hz : IsFundamentalCycle W.orientation z) :
    ∃ c : SmoothSimplex ((𝓡∂ 1).prod (𝓡 m)) W.carrier (m + 1) →₀ ℤ,
      HomologousRel (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) z (toSingularChain (m + 1) c) ∧
      ∀ η : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 m)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ,
        IsSmoothForm ((𝓡∂ 1).prod (𝓡 m)) η →
        (∀ x ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier, ∀ᶠ y in 𝓝 x, η y = 0) →
        integral ((𝓡∂ 1).prod (𝓡 m)) W.orientation η =
          chainIntegral ((𝓡∂ 1).prod (𝓡 m)) η c := by
  let φ := ProdOverHalfSpace.diffeomorph m W.carrier ∞
  have hT : T2Space (ProdOverHalfSpace m W.carrier) := φ.toHomeomorph.t2Space
  have hC : CompactSpace (ProdOverHalfSpace m W.carrier) := φ.toHomeomorph.compactSpace
  obtain ⟨o', ho', -⟩ := Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    W.orientation φ
  obtain ⟨c', hc', hint⟩ := StatementNotions.exists_smooth_homologousRel_boundary
    (isFundamentalCycle_push hz (by simp) φ ho')
  refine ⟨pushChain φ.symm.contMDiff (m + 1) c', ?_, fun η hη hη0 => ?_⟩
  · have h := hc'.push (⟨φ.symm, φ.symm.continuous⟩ : C(ProdOverHalfSpace m W.carrier, W.carrier))
      (T := ((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) fun y hy =>
        ((φ.symm.isLocalDiffeomorph y).isBoundaryPoint_iff (by simp)).1 hy
    rwa [singularChainPush_leftInverse (⟨φ, φ.continuous⟩ : C(W.carrier, _)) _ φ.symm_apply_apply,
      ← toSingularChain_pushChain φ.symm.contMDiff] at h
  · rw [chainIntegral_pushChain, ← hint _ (hη.pullback φ.symm.contMDiff)]
    have hK : closure {x | η x ≠ 0} ⊆ (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier)ᶜ := fun x hx hxb =>
      mem_closure_iff_frequently.1 hx ((hη0 x hxb).mono fun y hy h => h hy)
    have hK0 : ∀ x ∉ closure {x | η x ≠ 0}, η x = 0 := fun x hx =>
      not_not.1 fun h => hx (subset_closure h)
    refine integral_eq_integral_of_injOn W.orientation o'
      (ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl
      isClosed_closure.isCompact hK
      (fun x hx => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right hx)
      φ.contMDiff.contMDiffOn φ.injective.injOn (fun x _ => ho' x)
      (hη.pullback φ.symm.contMDiff) (fun x _ => ?_) hK0 fun y hy => ?_
    · rw [← pullback_comp (φ.symm.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
        show ⇑φ.symm ∘ φ = id from funext φ.symm_apply_apply, pullback_id]
    · ext v
      rw [pullback_apply, hK0 _ fun h => hy ⟨_, h, φ.apply_symm_apply y⟩]
      rfl

/-- **Two fundamental cycles of a bounding manifold are homologous relative to its boundary.** -/
theorem homologousRel_boundary {z z' : singularChain W.carrier (m + 1)}
    (hz : IsFundamentalCycle W.orientation z) (hz' : IsFundamentalCycle W.orientation z') :
    HomologousRel (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) z z' := by
  let φ := ProdOverHalfSpace.diffeomorph m W.carrier ∞
  have hT : T2Space (ProdOverHalfSpace m W.carrier) := φ.toHomeomorph.t2Space
  have hC : CompactSpace (ProdOverHalfSpace m W.carrier) := φ.toHomeomorph.compactSpace
  obtain ⟨o', ho', -⟩ := Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    W.orientation φ
  have h := ((isFundamentalCycle_push hz (by simp) φ ho').homologousRel_boundary
    (isFundamentalCycle_push hz' (by simp) φ ho')).push
      (⟨φ.symm, φ.symm.continuous⟩ : C(ProdOverHalfSpace m W.carrier, W.carrier))
      (T := ((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) fun y hy =>
        ((φ.symm.isLocalDiffeomorph y).isBoundaryPoint_iff (by simp)).1 hy
  rwa [singularChainPush_leftInverse (⟨φ, φ.continuous⟩ : C(W.carrier, _)) _ φ.symm_apply_apply,
    singularChainPush_leftInverse (⟨φ, φ.continuous⟩ : C(W.carrier, _)) _ φ.symm_apply_apply] at h

/-- A relative class takes the same value on all fundamental cycles. -/
theorem evalChain_eq_of_isFundamentalCycle {z z' : singularChain W.carrier (m + 1)}
    (hz : IsFundamentalCycle W.orientation z) (hz' : IsFundamentalCycle W.orientation z')
    {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (c : relativeCohomology R W.carrier A (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) (m + 1)) :
    relativeCohomology.evalChain R A z hz.2.1 c = relativeCohomology.evalChain R A z' hz'.2.1 c :=
  evalChain_eq_of_homologousRel _ _ (homologousRel_boundary W hz hz') c

/-- **The value on the fundamental class as an integral.**  If the integrals of a smooth form over
the smooth chains with boundary in the boundary of `W` are the values of a relative class `c`, and
the form vanishes near the boundary, its integral over `W` is the value of `c` on the fundamental
class. -/
theorem integral_eq_evalChain
    [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))]
    [BorelSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))]
    {η : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 m)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm ((𝓡∂ 1).prod (𝓡 m)) η)
    (hη0 : ∀ x ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier, ∀ᶠ y in 𝓝 x, η y = 0)
    {c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) (m + 1)}
    (hc : ∀ (z : SmoothSimplex ((𝓡∂ 1).prod (𝓡 m)) W.carrier (m + 1) →₀ ℤ)
      (hz : singularChainBoundary W.carrier (m + 1) (toSingularChain (m + 1) z) ∈
        singularChainsIn W.carrier (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) m),
      chainIntegral ((𝓡∂ 1).prod (𝓡 m)) η z =
        relativeCohomology.evalChain ℤ ℤ (toSingularChain (m + 1) z) hz c)
    {z : singularChain W.carrier (m + 1)} (hz : IsFundamentalCycle W.orientation z) :
    integral ((𝓡∂ 1).prod (𝓡 m)) W.orientation η =
      relativeCohomology.evalChain ℤ ℤ z hz.2.1 c := by
  obtain ⟨c', hrel, hint⟩ := exists_smooth_homologousRel_boundary W hz
  have hb := boundary_mem_of_homologousRel hrel hz.2.1
  rw [hint η hη hη0, hc c' hb, evalChain_eq_of_homologousRel hz.2.1 hb hrel]

end ComparisonTheorems.FramingNumber
