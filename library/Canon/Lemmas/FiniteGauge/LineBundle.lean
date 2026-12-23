/-
The line bundle of a group 3-cocycle over the bundles on a surface: its values are lines, and on
the cycle of the triangulation it is the lattice line bundle.
-/
import Canon.FiniteGauge.LineBundle
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.PullbackPoints
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport
import Canon.Lemmas.FiniteGauge.TransgressionIndependence
import Canon.Lemmas.FiniteGauge.TransgressionPhase
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Triangulation.ChainBetween
import Canon.Lemmas.Triangulation.HomologyVanishing

/-!
# The line bundle of a cocycle and its lattice form

The line `L_P` of a principal bundle `P` over a space with a base cycle `y₀` consists of the
functions of a choice `S` of points in the fibres and of a cycle `y` homologous to `y₀` that
change by the cochain of `P` with the cycle and by the prism cochain with the choice
(`FiniteGauge.PrincipalBundleB.line`).  Such a function is determined by its value at one choice
of points and the base cycle.  When `y₀` is a cycle and every singular `3`-cycle of the space is
a boundary, as on a surface, the cochain of `P` vanishes on `3`-cycles, the prism cochains of
three choices of points add up on `y₀`, every value is taken, and `L_P` is a line.

For the cycle of an oriented triangulation the prism cochain gives the transgression phase of
the triangulation, so restriction to that cycle maps `L_P` into the lattice line
(`FiniteGauge.PrincipalBundleB.transgressionLine`); when every singular `3`-cycle of the space is
a boundary the restriction is a unitary isomorphism, natural in `P`.

## Main results

* `AlgebraicTopology.exists_singularChainBoundary_eq_of_subsingleton`: cycles are boundaries
  when the homology vanishes.
* `TriangulationB.exists_singularChainBoundary_eq_of_card_le`: on a space with a triangulation
  without simplices of dimension above `d`, every `(d + 1)`-cycle is a boundary.
* `FiniteGauge.PrincipalBundleB.linearCombination_prismCochain_boundary`: Stokes' theorem for the
  prism between two choices of points.
* `FiniteGauge.PrincipalBundleB.linearCombination_prismCochain_add`: on a cycle the prism
  cochains of three choices of points add up.
* `FiniteGauge.PrincipalBundleB.lineEquiv`, `finrank_line`: evaluation at a choice of points and
  the base cycle identifies `L_P` with `ℂ`.
* `FiniteGauge.lineBundleRebaseIso`: the natural unitary isomorphism between the line bundles
  for two homologous base cycles.
* `FiniteGauge.lineBundleIso`: for the cycle of an oriented triangulation, the natural unitary
  isomorphism with the lattice line bundle.
-/

universe u v w

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- If the integral singular homology of a space vanishes in degree `n + 1`, every singular cycle
of that degree, a finite integer combination of singular simplices with zero boundary, is the
boundary of such a combination. -/
theorem exists_singularChainBoundary_eq_of_subsingleton {n : ℕ}
    (h : Subsingleton (singularHomology ℤ (n + 1) X)) (z : singularChain X (n + 1))
    (hz : singularChainBoundary X (n + 1) z = 0) :
    ∃ c : singularChain X (n + 2), singularChainBoundary X (n + 2) c = z := by
  set K := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) with hK
  let c := (singularChainLinearEquivFinsupp ℤ X (n + 1)).symm z
  have hc : (K.d (n + 1) n).hom c = 0 := by
    apply (singularChainLinearEquivFinsupp ℤ X n).injective
    have h1 := congrArg (fun f => f c)
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [map_zero]
    exact h1.symm.trans (by rw [LinearEquiv.apply_symm_apply, hz])
  obtain ⟨c', hc'⟩ := exists_iCycles_eq_of_d_eq_zero ℤ c hc
  have h0 : (K.homologyπ (n + 1)).hom c' = 0 := @Subsingleton.elim _ h _ _
  obtain ⟨b, hb⟩ := HomologicalComplex.exists_toCycles_eq_of_homologyπ_eq_zero K (n + 2) (n + 1)
    (by simp) c' h0
  have hb' : (K.d (n + 2) (n + 1)).hom b = c := by
    have h2 := congrArg (K.iCycles (n + 1)).hom hb
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i] at h2
    exact h2.trans hc'
  refine ⟨singularChainLinearEquivFinsupp ℤ X (n + 2) b, ?_⟩
  have h3 := congrArg (fun f => f b)
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) (n + 1))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h3
  exact h3.trans (by rw [hb', LinearEquiv.apply_symm_apply])

/-- A chain homologous to the chain `y₀` has the same homologous chains as `y₀`. -/
theorem homologousChains_eq_of_mem {d : ℕ} {y₀ y₁ : singularChain X d}
    (h : y₁ ∈ homologousChains y₀) : homologousChains y₁ = homologousChains y₀ := by
  obtain ⟨b, hb⟩ := h
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    exact ⟨a + b, by rw [map_add, ha, hb, sub_add_sub_cancel]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a - b, by rw [map_sub, ha, hb, sub_sub_sub_cancel_right]⟩

end AlgebraicTopology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X]

/-- On a space with a triangulation all of whose simplices have at most `d + 1` vertices, every
integral singular `(d + 1)`-cycle is a boundary. -/
theorem exists_singularChainBoundary_eq_of_card_le (T : TriangulationB X) {d : ℕ}
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (z : singularChain X (d + 1))
    (hz : singularChainBoundary X (d + 1) z = 0) :
    ∃ c : singularChain X (d + 2), singularChainBoundary X (d + 2) c = z :=
  exists_singularChainBoundary_eq_of_subsingleton
    (T.subsingleton_singularHomology_of_card_le hT (Nat.lt_succ_self d)) z hz

variable {T T' : TriangulationB X} {d : ℕ}

/-- The chain of an oriented triangulation in Mathlib's singular chain complex corresponds to
the finite combination `∑ sign Δ • Δ` of singular simplices. -/
theorem Orientation.singularChainLinearEquivFinsupp_chain (o : T.Orientation d) :
    singularChainLinearEquivFinsupp ℤ X d (o.chain.hom (ULift.up 1)) = o.singularChain := by
  rw [o.chain_hom_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- **The cycles that represent the fundamental class depend only on the class.**  The chains
of two oriented triangulations of a space with the same fundamental class have the same set of
homologous chains. -/
theorem Orientation.homologousChains_eq_of_fundamentalClass_eq (o : T.Orientation d)
    (o' : T'.Orientation d) (h : T.fundamentalClass o = T'.fundamentalClass o') :
    homologousChains o.singularChain = homologousChains o'.singularChain := by
  obtain ⟨b, hb⟩ := o.exists_d_eq_chain_sub_chain o' h
  have hb' : singularChainBoundary X (d + 1) (singularChainLinearEquivFinsupp ℤ X (d + 1) b) =
      o'.singularChain - o.singularChain := by
    have h1 := congrArg (fun f => f b)
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) d)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [hb] at h1
    exact h1.trans (((singularChainLinearEquivFinsupp ℤ X d).toLinearMap.map_sub _ _).trans
      (congrArg₂ (· - ·) o'.singularChainLinearEquivFinsupp_chain
        o.singularChainLinearEquivFinsupp_chain))
  ext y
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a - singularChainLinearEquivFinsupp ℤ X (d + 1) b, ?_⟩
    rw [map_sub, ha, hb']
    exact sub_sub_sub_cancel_right _ _ _
  · rintro ⟨a, ha⟩
    refine ⟨a + singularChainLinearEquivFinsupp ℤ X (d + 1) b, ?_⟩
    rw [map_add, ha, hb']
    exact sub_add_sub_cancel _ _ _

end TriangulationB

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The prism cochain between two choices of points is the prism cochain of the path transport
of the first choice and the difference of the two choices. -/
theorem prismCochain_eq (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.prismCochain ω S S' = (P.toPathTransport S).prism₃ ω (P.gaugeDiff S S') := by
  funext σ
  rw [prismCochain, prismWeight_eq]
  rfl

/-- On the cycle of an oriented triangulation the prism cochain gives the transgression
phase. -/
theorem toMul_linearCombination_prismCochain_cycle_id (P : PrincipalBundleB Γ X)
    (ω : Γ → Γ → Γ → Circle) {T : TriangulationB X} (o : T.Orientation 2)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    Additive.toMul (Finsupp.linearCombination ℤ (P.prismCochain ω S S')
      (o.cycle (ContinuousMap.id X))) = P.transgressionPhase ω o S S' := by
  rw [transgressionPhase_eq, prismCochain_eq, o.cycle_id]
  congr 1
  change Finsupp.linearCombination ℤ _
    (∑ s : T.Simplex 2, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => Finsupp.linearCombination_single ℤ _ _

/-- **The prism cochains add up on cycles.**  For a `3`-cocycle, the value on a singular
`2`-cycle of the prism cochain between the choices `S` and `S''` is the sum of the values of
the prism cochains between `S` and `S'` and between `S'` and `S''`. -/
theorem linearCombination_prismCochain_add (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (S S' S'' : ∀ x, P.proj ⁻¹' {x}) {y : singularChain X 2}
    (hy : singularChainBoundary X 2 y = 0) :
    Finsupp.linearCombination ℤ (P.prismCochain ω S S'') y =
      Finsupp.linearCombination ℤ (P.prismCochain ω S S') y +
        Finsupp.linearCombination ℤ (P.prismCochain ω S' S'') y := by
  rw [prismCochain_eq, prismCochain_eq, prismCochain_eq, P.toPathTransport_eq_gauge S S',
    ← (P.toPathTransport S).linearCombination_prism₃_mul hω _ _ hy]
  exact congrArg (fun h => Finsupp.linearCombination ℤ ((P.toPathTransport S).prism₃ ω h) y)
    (funext fun x => (P.gaugeDiff_mul S S' S'' x).symm)

/-- For a `3`-cocycle the prism cochain between a choice of points and itself vanishes on
singular `2`-cycles. -/
theorem linearCombination_prismCochain_self (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (S : ∀ x, P.proj ⁻¹' {x}) {y : singularChain X 2}
    (hy : singularChainBoundary X 2 y = 0) :
    Finsupp.linearCombination ℤ (P.prismCochain ω S S) y = 0 := by
  have h := P.linearCombination_prismCochain_add hω S S S hy
  exact (add_eq_left.1 h.symm)

/-- The prism cochain of a pull-back between two induced choices of points, on a chain, is the
prism cochain of the bundle on the image of the chain. -/
theorem linearCombination_prismCochain_pullback {Y : Type u} [TopologicalSpace Y]
    (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle) (f : C(Y, X))
    (S S' : ∀ x, P.proj ⁻¹' {x}) (y : singularChain Y 2) :
    Finsupp.linearCombination ℤ
        ((P.pullback f).prismCochain ω (P.pullbackPoints f S) (P.pullbackPoints f S')) y =
      Finsupp.linearCombination ℤ (P.prismCochain ω S S')
        (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋2⦌)) y) := by
  rw [Finsupp.linearCombination_mapDomain]
  refine congrArg (fun φ => Finsupp.linearCombination ℤ φ y) (funext fun σ => ?_)
  rw [Function.comp_apply, prismCochain_eq, prismCochain_eq, toPathTransport_pullbackPoints]
  exact PathTransport.prism₃_comap (P.toPathTransport S) f ω _ (P.gaugeDiff S S') σ
    fun k => P.gaugeDiff_pullbackPoints f S S' _

/-- **Stokes' theorem for the prism between two choices of points.**  For a `3`-cocycle, the
value of the prism cochain on the boundary of a singular `3`-chain is the difference of the
values on the chain of the cochains of the bundle relative to the two choices. -/
theorem linearCombination_prismCochain_boundary (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (a : singularChain X 3) :
    Finsupp.linearCombination ℤ (P.prismCochain ω S S') (singularChainBoundary X 3 a) =
      Finsupp.linearCombination ℤ (P.charCochain S' ω) a -
        Finsupp.linearCombination ℤ (P.charCochain S ω) a := by
  have hadd : ∀ φ ψ : singularCochain X (Additive Circle) 3,
      Finsupp.linearCombination ℤ (φ + ψ) a =
        Finsupp.linearCombination ℤ φ a + Finsupp.linearCombination ℤ ψ a := by
    intro φ ψ
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 2
    ((P.toPathTransport S).prism₃ ω (P.gaugeDiff S S')) a
  rw [prismCochain_eq, ← h, charCochain_eq_cochain₃, charCochain_eq_cochain₃,
    P.toPathTransport_eq_gauge S S', PathTransport.cochain₃_gauge _ hω, hadd]
  abel

/-- For a `3`-cocycle the cochain of a bundle vanishes on the boundaries of singular
`4`-chains. -/
theorem linearCombination_charCochain_boundary (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (S : ∀ x, P.proj ⁻¹' {x}) (c : singularChain X 4) :
    Finsupp.linearCombination ℤ (P.charCochain S ω) (singularChainBoundary X 4 c) = 0 := by
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 3 (P.charCochain S ω) c
  rw [← h, charCochain_eq_cochain₃,
    mem_singularCocycles_iff.1 ((P.toPathTransport S).cochain₃_mem_singularCocycles hω)]
  simp

section Line

variable (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
  (hω : groupCohomology.IsMulCocycle₃B ω) (y₀ : singularChain X 2)
  (hy₀ : singularChainBoundary X 2 y₀ = 0)
  (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
    ∃ c : singularChain X 4, singularChainBoundary X 4 c = z)

include hω h3 in
/-- When every singular `3`-cycle is a boundary, the cochain of a bundle for a `3`-cocycle takes
the same value on two singular `3`-chains with the same boundary. -/
theorem linearCombination_charCochain_congr (S : ∀ x, P.proj ⁻¹' {x}) {b b' : singularChain X 3}
    (h : singularChainBoundary X 3 b = singularChainBoundary X 3 b') :
    Finsupp.linearCombination ℤ (P.charCochain S ω) b =
      Finsupp.linearCombination ℤ (P.charCochain S ω) b' := by
  obtain ⟨c, hc⟩ := h3 (b - b') (by rw [map_sub, h, sub_self])
  have h0 := P.linearCombination_charCochain_boundary hω S c
  rw [hc, map_sub, sub_eq_zero] at h0
  exact h0

include hω hy₀ h3 in
/-- **The line of a bundle has an element with a given value.**  For a `3`-cocycle and a base
cycle, when every singular `3`-cycle of the space is a boundary, every complex number is the
value, at a given choice of points and the base cycle, of an element of the line. -/
theorem exists_line_apply (S₀ : ∀ x, P.proj ⁻¹' {x}) (z : ℂ) :
    ∃ l : P.line ω y₀, l.1 S₀ (homologousChains.base y₀) = z := by
  classical
  let w : (∀ x, P.proj ⁻¹' {x}) → homologousChains y₀ → Circle := fun S y =>
    Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω) (Classical.choose y.2))
  let θ : (∀ x, P.proj ⁻¹' {x}) → (∀ x, P.proj ⁻¹' {x}) → Circle := fun S S' =>
    Additive.toMul (Finsupp.linearCombination ℤ (P.prismCochain ω S S') y₀)
  have hθ : ∀ S S' S'' : ∀ x, P.proj ⁻¹' {x}, θ S S' * θ S' S'' = θ S S'' := fun S S' S'' =>
    (congrArg Additive.toMul (P.linearCombination_prismCochain_add hω S S' S'' hy₀)).symm
  have hw : ∀ (S : ∀ x, P.proj ⁻¹' {x}) (y : homologousChains y₀) (b : singularChain X 3),
      singularChainBoundary X 3 b = (y : singularChain X 2) - y₀ →
      w S y = Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω) b) := by
    intro S y b hb
    exact congrArg Additive.toMul (P.linearCombination_charCochain_congr hω h3 S
      ((Classical.choose_spec y.2).trans hb.symm))
  refine ⟨⟨fun S y => (w S y : ℂ) * ((θ S₀ S : ℂ) * z), ?_, ?_⟩, ?_⟩
  · intro S y y' a h
    obtain ⟨b, hb⟩ := y.2
    have hb' : singularChainBoundary X 3 (b + a) = (y' : singularChain X 2) - y₀ := by
      rw [map_add, hb, h]
      exact (add_sub_right_comm _ _ _).symm
    change (w S y' : ℂ) * _ = _ * ((w S y : ℂ) * _)
    rw [hw S y b hb, hw S y' (b + a) hb', map_add, toMul_add, Circle.coe_mul]
    ring
  · intro S S' y
    obtain ⟨b, hb⟩ := y.2
    have hy : (y : singularChain X 2) = y₀ + singularChainBoundary X 3 b := by
      rw [hb]
      exact (add_sub_cancel _ _).symm
    change (w S' y : ℂ) * ((θ S₀ S' : ℂ) * z) = _ * ((w S y : ℂ) * ((θ S₀ S : ℂ) * z))
    rw [hw S y b hb, hw S' y b hb, hy, map_add, toMul_add,
      P.linearCombination_prismCochain_boundary hω S S' b, toMul_sub, ← hθ S₀ S S',
      Circle.coe_mul, Circle.coe_mul, Circle.coe_div]
    have hne : ((Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω) b) : Circle) :
        ℂ) ≠ 0 := Circle.coe_ne_zero _
    change _ = ((θ S S' : Circle) : ℂ) * _ * _
    field_simp
  · have h1 : θ S₀ S₀ = 1 :=
      congrArg Additive.toMul (P.linearCombination_prismCochain_self hω S₀ hy₀)
    change (w S₀ (homologousChains.base y₀) : ℂ) * ((θ S₀ S₀ : ℂ) * z) = z
    rw [hw S₀ (homologousChains.base y₀) 0 (by rw [map_zero]; exact (sub_self _).symm), map_zero,
      toMul_zero, h1, Circle.coe_one, one_mul, one_mul]

/-- An element of the line of a bundle that vanishes at one choice of points and the base cycle
is zero. -/
theorem line_eq_zero_of_apply_eq_zero (ω : Γ → Γ → Γ → Circle) (S₀ : ∀ x, P.proj ⁻¹' {x})
    (l : P.line ω y₀) (h : l.1 S₀ (homologousChains.base y₀) = 0) : l = 0 := by
  refine Subtype.ext (funext fun S => funext fun y => ?_)
  obtain ⟨c, hc⟩ := P.exists_line_apply_eq ω y₀ S₀ S y
  rw [hc l, h, mul_zero]
  rfl

/-- For a `3`-cocycle and a base cycle, when every singular `3`-cycle of the space is a
boundary, evaluation at a choice `S₀` of a point in every fibre and at the base cycle
identifies the line `L_P` with the complex numbers. -/
noncomputable def lineEquiv (S₀ : ∀ x, P.proj ⁻¹' {x}) : P.line ω y₀ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective
    { toFun := fun l => l.1 S₀ (homologousChains.base y₀)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨(injective_iff_map_eq_zero _).2 fun l hl => P.line_eq_zero_of_apply_eq_zero y₀ ω S₀ l hl,
      fun z => P.exists_line_apply hω y₀ hy₀ h3 S₀ z⟩

/-- The identification of `L_P` with the complex numbers is the evaluation at `S₀` and the base
cycle. -/
@[simp]
theorem lineEquiv_apply (S₀ : ∀ x, P.proj ⁻¹' {x}) (l : P.line ω y₀) :
    P.lineEquiv hω y₀ hy₀ h3 S₀ l = l.1 S₀ (homologousChains.base y₀) :=
  rfl

include hω hy₀ h3 in
/-- For a `3`-cocycle and a base cycle, when every singular `3`-cycle of the space is a
boundary, the space `L_P` is a line: it has dimension one. -/
theorem finrank_line : Module.finrank ℂ (P.line ω y₀) = 1 := by
  obtain ⟨S₀⟩ := P.nonempty_points
  rw [(P.lineEquiv hω y₀ hy₀ h3 S₀).finrank_eq, Module.finrank_self]

end Line

section Rebase

variable (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle) {y₀ y₁ : singularChain X 2}
  (h : y₁ ∈ homologousChains y₀)

/-- **Change of the base cycle.**  The chains homologous to a chain `y₁` homologous to `y₀` are
the chains homologous to `y₀`, and an element of the line of a bundle for the base cycle `y₀`
is, as the same function, an element of its line for the base cycle `y₁`. -/
noncomputable def lineRebase : P.line ω y₀ ≃ₗ[ℂ] P.line ω y₁ where
  toFun l := ⟨fun S y => l.1 S ⟨y.1, (homologousChains_eq_of_mem h).subset y.2⟩,
    fun S y y' a e => l.2.1 S ⟨y.1, _⟩ ⟨y'.1, _⟩ a e, fun S S' y => l.2.2 S S' ⟨y.1, _⟩⟩
  invFun m := ⟨fun S y => m.1 S ⟨y.1, (homologousChains_eq_of_mem h).superset y.2⟩,
    fun S y y' a e => m.2.1 S ⟨y.1, _⟩ ⟨y'.1, _⟩ a e, fun S S' y => m.2.2 S S' ⟨y.1, _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The change of the base cycle is a unitary isomorphism of the lines of a bundle. -/
noncomputable def lineRebaseIsometry : P.lineSpace ω y₀ ≃ₗᵢ[ℂ] P.lineSpace ω y₁ :=
  ⟨P.lineRebase ω h, fun l => by
    obtain ⟨S⟩ := P.nonempty_points
    exact (P.norm_lineSpace ω y₁ _ S (homologousChains.base y₁)).trans
      (P.norm_lineSpace ω y₀ l S _).symm⟩

end Rebase

section Lattice

variable (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
  (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
  (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
    ∃ c : singularChain X 4, singularChainBoundary X 4 c = z)

/-- Restriction to the cycle of an oriented triangulation: an element `l` of the line of a
bundle, for that cycle as base cycle, gives the element `S ↦ l S y` of its lattice line, `y`
being the cycle of the triangulation. -/
noncomputable def lineRestrict (ω : Γ → Γ → Γ → Circle) :
    P.line ω (o.cycle (ContinuousMap.id X)) →ₗ[ℂ] P.transgressionLine ω o where
  toFun l := ⟨fun S => l.1 S (homologousChains.base _), fun S S' =>
    (l.2.2 S S' (homologousChains.base _)).trans (by
      rw [show ((homologousChains.base (o.cycle (ContinuousMap.id X)) : homologousChains _) :
        singularChain X 2) = o.cycle (ContinuousMap.id X) from rfl,
        P.toMul_linearCombination_prismCochain_cycle_id ω o S S'])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restriction to the cycle of the triangulation, on a choice of points. -/
@[simp]
theorem lineRestrict_apply (ω : Γ → Γ → Γ → Circle)
    (l : P.line ω (o.cycle (ContinuousMap.id X))) (S : ∀ x, P.proj ⁻¹' {x}) :
    (P.lineRestrict o ω l).1 S = l.1 S (homologousChains.base _) :=
  rfl

/-- An element of the line of a bundle is determined by its restriction to the cycle of the
triangulation. -/
theorem lineRestrict_injective (ω : Γ → Γ → Γ → Circle) :
    Function.Injective (P.lineRestrict o ω) :=
  (injective_iff_map_eq_zero _).2 fun l hl => by
    obtain ⟨S₀⟩ := P.nonempty_points
    exact P.line_eq_zero_of_apply_eq_zero _ ω S₀ l (congrArg (fun m => m.1 S₀) hl)

include hω h3 in
/-- For a `3`-cocycle, when every singular `3`-cycle of the space is a boundary, every element
of the lattice line of a bundle is the restriction of an element of its line. -/
theorem lineRestrict_surjective : Function.Surjective (P.lineRestrict o ω) := by
  intro m
  obtain ⟨S₀⟩ := P.nonempty_points
  obtain ⟨l, hl⟩ := P.exists_line_apply hω _ (o.singularChainBoundary_cycle _) h3 S₀ (m.1 S₀)
  refine ⟨l, Subtype.ext (funext fun S => ?_)⟩
  rw [lineRestrict_apply, l.2.2 S₀ S (homologousChains.base _),
    show ((homologousChains.base (o.cycle (ContinuousMap.id X)) : homologousChains _) :
      singularChain X 2) = o.cycle (ContinuousMap.id X) from rfl,
    P.toMul_linearCombination_prismCochain_cycle_id ω o S₀ S, hl, ← m.2 S₀ S]

/-- For a `3`-cocycle, when every singular `3`-cycle of the space is a boundary, restriction to
the cycle of an oriented triangulation is a unitary isomorphism from the line of a bundle, for
that cycle as base cycle, to its lattice line. -/
noncomputable def lineIsometry :
    P.lineSpace ω (o.cycle (ContinuousMap.id X)) ≃ₗᵢ[ℂ] P.transgressionSpace ω o :=
  ⟨LinearEquiv.ofBijective (P.lineRestrict o ω)
    ⟨P.lineRestrict_injective o ω, P.lineRestrict_surjective hω o h3⟩, fun l => by
    obtain ⟨S⟩ := P.nonempty_points
    exact (P.norm_transgressionSpace ω o _ S).trans
      (P.norm_lineSpace ω _ l S (homologousChains.base _)).symm⟩

/-- The unitary isomorphism from the line of a bundle to its lattice line is the restriction to
the cycle of the triangulation. -/
theorem lineIsometry_apply (l : P.lineSpace ω (o.cycle (ContinuousMap.id X)))
    (S : ∀ x, P.proj ⁻¹' {x}) :
    (P.lineIsometry hω o h3 l : P.transgressionLine ω o).1 S =
      (l : P.line ω (o.cycle (ContinuousMap.id X))).1 S (homologousChains.base _) :=
  rfl

end Lattice

end PrincipalBundleB

open PrincipalBundleB in
/-- **The line bundle of a cocycle does not depend on the base cycle.**  For a chain `y₁`
homologous to `y₀`, the change of the base cycle is a natural unitary isomorphism from the line
bundle of `ω` for the base cycle `y₀` to its line bundle for the base cycle `y₁`. -/
noncomputable def lineBundleRebaseIso {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {y₀ y₁ : singularChain X 2}
    [Fact (singularChainBoundary X 2 y₀ = 0)] [Fact (singularChainBoundary X 2 y₁ = 0)]
    (h : y₁ ∈ homologousChains y₀) : cycleLineBundle ω hω y₀ ≅ cycleLineBundle ω hω y₁ :=
  NatIso.ofComponents
    (fun P => ⟨P.lineRebaseIsometry ω h, (P.lineRebaseIsometry ω h).symm,
      LinearIsometryEquiv.ext fun l => (P.lineRebaseIsometry ω h).symm_apply_apply l,
      LinearIsometryEquiv.ext fun l => (P.lineRebaseIsometry ω h).apply_symm_apply l⟩)
    (fun _ => LinearIsometryEquiv.ext fun _ => Subtype.ext (funext fun _ => rfl))

open PrincipalBundleB in
/-- The change of the base cycle of the line bundle does not change the values. -/
theorem lineBundleRebaseIso_hom_app_apply {Γ : Type v} [Group Γ] {X : Type u}
    [TopologicalSpace X] {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    {y₀ y₁ : singularChain X 2} [Fact (singularChainBoundary X 2 y₀ = 0)]
    [Fact (singularChainBoundary X 2 y₁ = 0)] (h : y₁ ∈ homologousChains y₀)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P) (S : ∀ x, P.proj ⁻¹' {x})
    (y : homologousChains y₁) :
    ((lineBundleRebaseIso hω h).hom.app P l : P.line ω y₁).1 S y =
      (l : P.line ω y₀).1 S ⟨y.1, (homologousChains_eq_of_mem h).subset y.2⟩ :=
  rfl

open PrincipalBundleB in
/-- **The line bundle of a cocycle is the lattice line bundle.**  For a `3`-cocycle `ω` and a
space with an oriented triangulation all of whose singular `3`-cycles are boundaries, restriction
to the cycle of the triangulation is a natural unitary isomorphism from the line bundle of `ω`,
for that cycle as base cycle, to the line bundle given by the transgression phases of the
triangulation. -/
noncomputable def lineBundleIso {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X}
    (o : T.Orientation 2)
    (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
      ∃ c : singularChain X 4, singularChainBoundary X 4 c = z) :
    cycleLineBundle ω hω (o.cycle (ContinuousMap.id X)) ≅ transgressionLineBundle ω hω o :=
  NatIso.ofComponents
    (fun P => ⟨P.lineIsometry hω o h3, (P.lineIsometry hω o h3).symm,
      LinearIsometryEquiv.ext fun l => (P.lineIsometry hω o h3).symm_apply_apply l,
      LinearIsometryEquiv.ext fun l => (P.lineIsometry hω o h3).apply_symm_apply l⟩)
    (fun _ => LinearIsometryEquiv.ext fun _ => Subtype.ext (funext fun _ => rfl))

open PrincipalBundleB in
/-- The natural isomorphism with the lattice line bundle is the restriction to the cycle of the
triangulation. -/
theorem lineBundleIso_hom_app_apply {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X}
    (o : T.Orientation 2)
    (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
      ∃ c : singularChain X 4, singularChainBoundary X 4 c = z)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω (o.cycle (ContinuousMap.id X))).obj P)
    (S : ∀ x, P.proj ⁻¹' {x}) :
    ((lineBundleIso hω o h3).hom.app P l : P.transgressionLine ω o).1 S =
      (l : P.line ω (o.cycle (ContinuousMap.id X))).1 S (homologousChains.base _) :=
  rfl

end FiniteGauge
