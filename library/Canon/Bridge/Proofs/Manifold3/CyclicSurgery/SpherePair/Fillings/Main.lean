import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Assembly.Levels
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Existence.Sides
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Existence.SmoothSphere
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Fillings.Model
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Fillings.Slopes
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Position.GoodLevels
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Manifold3.Irreducible

/-!
# Two cyclic fillings bound the first Betti number

If two slopes on the torus bounding a compact oriented irreducible manifold have fillings with
cyclic fundamental groups, the first Betti number is at most one.  Otherwise both fillings have
infinite cyclic group, hence spheres that do not separate, and the cores meet each of them at
least twice; the graphs on two of these spheres then contradict one another, as in the proof of
property R.

## Main results

* `Manifold3.CyclicSurgery.exists_zpow_mul_zpow_mem_commutator_of_isCyclic`
-/

noncomputable section

open Set Metric Topology Manifold3
open scoped Manifold ContDiff unitInterval

namespace Canon.SpherePair

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {N : Type*} [TopologicalSpace N]

/-- When the dual curve dies in homology every map to the circle lifts along the core. -/
theorem IsCoreTube.exists_lift_core {T : BoundaryTori M 1} {p q k₁ k₂ : ℤ} [T2Space M]
    {incl : M → N} {tube : Circle × ℂ → N} (h : IsCoreTube T p q k₁ k₂ incl tube)
    (h0 : torusClass T (k₂, -k₁) = 0) (φ : C(N, Circle)) :
    ∃ θ : C(Circle, ℝ), ∀ z, Circle.exp (θ z) = φ (tube (z, 0)) := by
  let ψ : C(M, Circle) := φ.comp ⟨incl, h.isClosedEmbedding.continuous⟩
  let γ := torusPath T (k₂, -k₁)
  have h1 : FundamentalGroup.map ψ _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ)) = 1 := by
    let f := (Circle.fundamentalGroupEquiv (ψ (T.torus 0 (1, 1)))).toMonoidHom.comp
      (FundamentalGroup.map ψ (T.torus 0 (1, 1)))
    have hf := congrArg (fun c : Additive (Abelianization _) => Abelianization.lift f c.toMul) h0
    simp only [torusClass, toMul_ofMul, Abelianization.lift_apply_of, toMul_zero, map_one] at hf
    exact (Circle.fundamentalGroupEquiv (ψ (T.torus 0 (1, 1)))).map_eq_one_iff.1 hf
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (ψ (γ 0))
  let L : C(I, ℝ) := Circle.isCoveringMap_exp.liftPath
    (ψ.comp γ.toContinuousMap) t₀ ht₀.symm
  have hL : ∀ t, Circle.exp (L t) = ψ (γ t) :=
    congr_fun (Circle.isCoveringMap_exp.liftPath_lifts (ψ.comp γ.toContinuousMap) t₀ ht₀.symm)
  have hclosed : L 0 = L 1 := by
    by_contra hne
    exact map_ne_one_of_lift ψ γ L hL hne h1
  obtain ⟨θ₁, hθ₁⟩ := FundamentalGroup.exists_circleMap (x := L 0)
    ({ toContinuousMap := L, source' := rfl, target' := hclosed.symm } : Path (L 0) (L 0))
  let g : C(Circle, Circle) := ⟨fun z => φ (tube (z, (1 : ℂ))),
    φ.continuous.comp (h.isOpenEmbedding.continuous.comp (by fun_prop))⟩
  have hg : ∀ z, Circle.exp (θ₁ z) = g z := fun z => by
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    rw [hθ₁]
    refine (hL t).trans (congrArg φ ?_)
    show incl (γ t) = tube (Circle.exp (2 * Real.pi * t), ((1 : Circle) : ℂ))
    rw [h.tube_torus]
    simp only [one_zpow, mul_one, γ, torusPath, Path.coe_mk', ContinuousMap.coe_mk,
      ← Circle.exp_zsmul, zsmul_eq_mul]
    exact congrArg (fun a => incl (T.torus 0 a))
      (Prod.ext (congrArg Circle.exp (by ring)) (congrArg Circle.exp (by push_cast; ring)))
  have hnull : g.Nullhomotopic := by
    have : g = (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle)).comp θ₁ :=
      ContinuousMap.ext fun z => (hg z).symm
    exact this ▸ ((id_nullhomotopic ℝ).comp_left θ₁).comp_right _
  refine Circle.exists_lift_of_nullhomotopic
    ⟨fun z => φ (tube (z, 0)), φ.continuous.comp (h.isOpenEmbedding.continuous.comp (by fun_prop))⟩
    ?_
  obtain ⟨c, hc⟩ := hnull
  refine ⟨c, ContinuousMap.Homotopic.trans ⟨
    { toFun := fun x => φ (tube (x.2, ((x.1 : ℝ) : ℂ)))
      continuous_toFun := φ.continuous.comp (h.isOpenEmbedding.continuous.comp (by fun_prop))
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp [g] }⟩ hc⟩

/-- The model of a filling with infinite cyclic group has a sphere that does not separate, and
every such sphere meets the core at least twice. -/
theorem exists_sphere_and_one_lt_card [T2Space M] {T : BoundaryTori M 1} {p q k₁ k₂ : ℤ}
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier] {incl : M → N.carrier}
    {tube : Circle × ℂ → N.carrier} (h : IsCoreTube T p q k₁ k₂ incl tube)
    (hk : k₁ * p + k₂ * q = 1) (hirr : Manifold3.IsIrreducible M)
    (h0 : torusClass T (k₂, -k₁) = 0) {x : N.carrier}
    (e : FundamentalGroup N.carrier x ≃* Multiplicative ℤ) :
    (∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N.carrier, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      IsPreconnected (range fun y => c (y, 0))ᶜ) ∧
    ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N.carrier,
      IsOpenEmbedding c → IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c →
      IsPreconnected (range fun y => c (y, 0))ᶜ → ∀ (Z : Finset Circle) (ε : ℝ), 0 < ε →
        (∀ z w, ‖w‖ < ε → (tube (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z)) → 1 < Z.card :=
  ⟨exists_smooth_nonseparating_sphere N e, fun _ hc _ hn Z _ hε hZ =>
    one_lt_card_of_isPreconnected_compl h.isOpenEmbedding (h.isIrreducible_compl_core hk hirr)
      (h.exists_lift_core h0) hc hn Z hε hZ⟩

end Canon.SpherePair

namespace Manifold3.CyclicSurgery

universe u v w

open Canon Canon.SpherePair

/-- Two cyclic fillings bound the first Betti number, for spaces of the lowest universe. -/
private theorem exists_zpow_mul_zpow_mem_commutator_of_isCyclic_type {M : Type}
    [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (T : BoundaryTori M 1) {r₁ r₂ : ℤ × ℤ}
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2) (hne : slopeDistance r₁ r₂ ≠ 0)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)]
    (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    (a b : FundamentalGroup M (T.torus 0 (1, 1))) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ a ^ m * b ^ n ∈ commutator _ := by
  by_contra hcon
  obtain ⟨o⟩ := hM
  let va := Additive.ofMul (Abelianization.of a)
  let vb := Additive.ofMul (Abelianization.of b)
  have hab : ∀ m n : ℤ, m • va + n • vb = 0 → m = 0 ∧ n = 0 := by
    intro m n h
    by_contra hmn
    refine hcon ⟨m, n, not_and_or.1 hmn, ?_⟩
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_zpow, map_zpow]
    exact Additive.ofMul.injective (by rw [ofMul_mul, ofMul_zpow, ofMul_zpow]; exact h)
  obtain ⟨k₁, k₂, n, ε, hk, hn, hε, e₁, e₂, h0⟩ :=
    exists_framing o T hab h₁ h₂ hne hW₁ hW₂ x₁ x₂
  obtain ⟨N, incl, tube, hN, hl⟩ := exists_isCoreTube o hk hW₁
  obtain ⟨S, incl₁, incl₂, -, hS₁, hS₂⟩ := hN.exists_gluing hl hn
  have hk' : k₁ * (r₁.1 + n * k₂) + k₂ * (r₁.2 - n * k₁) = 1 := by linear_combination hk
  have hf₁ := hS₁.isDehnFilling hk (ε := 1) (Or.inl rfl)
  have hf₂ := hS₂.isDehnFilling hk' hε
  rw [one_mul, one_mul] at hf₁
  rw [show ε * (r₁.1 + n * k₂) = r₂.1 by linear_combination -e₁,
    show ε * (r₁.2 - n * k₁) = r₂.2 by linear_combination -e₂] at hf₂
  obtain ⟨f₁⟩ := hf₁.nonempty_homeomorph hW₁
  obtain ⟨f₂⟩ := hf₂.nonempty_homeomorph hW₂
  obtain ⟨-, hc₁, hZ₁⟩ := exists_nonempty_mulEquiv_int T hab h₁ hW₁ x₁
  obtain ⟨-, hc₂, hZ₂⟩ := exists_nonempty_mulEquiv_int T hab h₂ hW₂ x₂
  have : ConnectedSpace S.source.carrier := f₁.symm.surjective.connectedSpace f₁.symm.continuous
  have : ConnectedSpace S.target.carrier := f₂.symm.surjective.connectedSpace f₂.symm.continuous
  have hint₁ : ∀ y, Nonempty (FundamentalGroup S.source.carrier y ≃* Multiplicative ℤ) := fun y =>
    (hZ₁ (f₁ y)).map (MulEquiv.ofBijective _
      (FundamentalGroup.map_bijective_of_homotopyEquiv f₁.toHomotopyEquiv y)).trans
  have hint₂ : ∀ y, Nonempty (FundamentalGroup S.target.carrier y ≃* Multiplicative ℤ) := fun y =>
    (hZ₂ (f₂ y)).map (MulEquiv.ofBijective _
      (FundamentalGroup.map_bijective_of_homotopyEquiv f₂.toHomotopyEquiv y)).trans
  obtain ⟨y₁⟩ := hint₁ (S.tube (1, 0))
  obtain ⟨y₂⟩ := hint₂ (S.dualTube (1, 0))
  obtain ⟨hsrc, h2⟩ := exists_sphere_and_one_lt_card hS₁ hk hirr h0 y₁
  obtain ⟨htgt, h2'⟩ := exists_sphere_and_one_lt_card hS₂ hk' hirr h0 y₂
  obtain ⟨δ, hδ, L, hL⟩ := S.exists_goodLevels hsrc htgt h2 h2'
  have : ConnectedSpace (S.squeeze hδ).target.carrier :=
    inferInstanceAs (ConnectedSpace S.target.carrier)
  have : ConnectedSpace (S.squeeze hδ).source.carrier :=
    inferInstanceAs (ConnectedSpace S.source.carrier)
  refine L.not_hasSimplyConnectedSides (fun y g hg => ?_)
    (L.level.hasSimplyConnectedSides hL y₁)
  obtain ⟨e⟩ := hint₂ y
  induction g using QuotientGroup.induction_on with
  | H g =>
    have h := (Abelianization.lift e.toMonoidHom).isOfFinOrder hg
    have h' : IsOfFinOrder (e g) := h
    rw [e.map_eq_one_iff.1 ((isOfFinOrder_iff_eq_one _).1 h')]
    exact map_one Abelianization.of

/-- **Two cyclic fillings bound the first Betti number.** If two different slopes on the torus
bounding a compact oriented irreducible manifold have fillings with cyclic fundamental groups,
any two elements of the fundamental group are dependent modulo commutators. -/
theorem exists_zpow_mul_zpow_mem_commutator_of_isCyclic {M : Type u}
    [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (T : BoundaryTori M 1) {r₁ r₂ : ℤ × ℤ}
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2) (hne : slopeDistance r₁ r₂ ≠ 0)
    {W₁ : Type v} {W₂ : Type w} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)]
    (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)]
    (a b : FundamentalGroup M (T.torus 0 (1, 1))) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ a ^ m * b ^ n ∈ commutator _ := by
  have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ : ChartedSpace (EuclideanHalfSpace 3) (Shrink.{0} M) := e.chartedSpacePullback
  have : IsManifold (𝓡∂ 3) ∞ (Shrink.{0} M) := e.isManifold_pullback (𝓡∂ 3) ∞
  let d : Shrink.{0} M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M := e.diffeomorphPullback (𝓡∂ 3) ∞
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := e.secondCountableTopology
  have : ConnectedSpace (Shrink.{0} M) := e.symm.surjective.connectedSpace e.symm.continuous
  let T₀ : BoundaryTori (Shrink.{0} M) 1 :=
    { torus := fun l => e.symm ∘ T.torus l
      isEmbedding := fun l => e.symm.isEmbedding.comp (T.isEmbedding l)
      disjoint := fun l l' h => by
        simp only [Function.onFun, range_comp]
        exact disjoint_image_of_injective e.symm.injective (T.disjoint h)
      iUnion_range := by
        rw [← d.isLocalDiffeomorph.preimage_boundary (by simp), ← T.iUnion_range]
        simp only [range_comp, ← image_iUnion]
        exact e.toEquiv.image_symm_eq_preimage _ }
  have := hW₁.isTopologicalManifold_filling.t2Space
  have := hW₁.isTopologicalManifold_filling.secondCountableTopology
  have : Small.{0} W₁ := small_of_secondCountableTopology (X := W₁)
  have := hW₂.isTopologicalManifold_filling.t2Space
  have := hW₂.isTopologicalManifold_filling.secondCountableTopology
  have : Small.{0} W₂ := small_of_secondCountableTopology (X := W₂)
  have htori : (fun _ : Unit => e.symm '' range (T.torus 0)) = fun _ => range (T₀.torus 0) :=
    funext fun _ => (range_comp _ _).symm
  have hV₁ := (hW₁.of_homeomorph e.symm).of_homeomorph_right (Shrink.homeomorph W₁)
  have hV₂ := (hW₂.of_homeomorph e.symm).of_homeomorph_right (Shrink.homeomorph W₂)
  rw [htori] at hV₁ hV₂
  have : IsCyclic (FundamentalGroup (Shrink.{0} W₁) (Shrink.homeomorph W₁ x₁)) :=
    isCyclic_of_surjective _ (FundamentalGroup.map_bijective_of_homotopyEquiv
      (Shrink.homeomorph W₁).toHomotopyEquiv x₁).2
  have : IsCyclic (FundamentalGroup (Shrink.{0} W₂) (Shrink.homeomorph W₂ x₂)) :=
    isCyclic_of_surjective _ (FundamentalGroup.map_bijective_of_homotopyEquiv
      (Shrink.homeomorph W₂).toHomotopyEquiv x₂).2
  let φ : FundamentalGroup M (T.torus 0 (1, 1)) ≃*
      FundamentalGroup (Shrink.{0} M) (T₀.torus 0 (1, 1)) :=
    MulEquiv.ofBijective _
      (FundamentalGroup.map_bijective_of_homotopyEquiv e.symm.toHomotopyEquiv (T.torus 0 (1, 1)))
  obtain ⟨m, n, hmn, h⟩ := exists_zpow_mul_zpow_mem_commutator_of_isCyclic_type
    (Manifold.IsOrientableB.of_diffeomorph (by simp) d.symm hM)
    (forall_bicollar_exists_ball_of_homeomorph e.symm hirr) T₀ h₁ h₂ hne hV₁ hV₂
    (Shrink.homeomorph W₁ x₁) (Shrink.homeomorph W₂ x₂) (φ a) (φ b)
  refine ⟨m, n, hmn, ?_⟩
  rw [← Abelianization.ker_of, MonoidHom.mem_ker] at h ⊢
  refine φ.abelianizationCongr.injective ?_
  rw [map_one, abelianizationCongr_of, map_mul, map_zpow, map_zpow]
  exact h

end Manifold3.CyclicSurgery

end
