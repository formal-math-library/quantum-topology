/-
The first homology of a root cover of prime power degree of a homology circle.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.RootCover

/-!
# The kernel of the degree on a root cover

Let `W` be the root cover, of degree a power of a prime `p`, of a compact homology circle `X`.
The classes of degree zero of `W` come from the infinite cyclic cover `F` of `X`, whose deck map
`t` minus one is onto on first homology.  As `(t - 1) ^ n` is `t ^ n - 1` modulo `p` and `t ^ n`
does nothing to the image in `W`, these classes are divisible by `p`; they form a finitely
generated group, which is then finite.

## Main results

* `Knot.CassonGordon.finite_integralH1_of_convexModel`: finitely generated first homology.
* `Knot.CassonGordon.finite_ker_map_root`: the kernel of the degree is finite.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology Function
open Knot.IsZeroSurgeryOfLift (chainClass)
open SingularHomology (integralH1)

noncomputable section

namespace Knot.CassonGordon

/-- The first homology of a compact space modelled on convex sets is finitely generated. -/
theorem finite_integralH1_of_convexModel {W : Type} [TopologicalSpace W] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hW : ∀ x : W, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph W C, x ∈ Φ.source)
    [T2Space W] [CompactSpace W] : Module.Finite ℤ (integralH1 W) := by
  obtain ⟨G, hG, hGZ, hle⟩ := exists_fg_cycles_of_convexModel hW 1
  have : Module.Finite ℤ G := Module.Finite.iff_fg.2 hG
  have hc : ∀ g : G, singularChainBoundary W 1 (g : singularChain W 1) = 0 := fun g =>
    LinearMap.mem_ker.1 (hGZ g.2)
  let f : G →+ integralH1 W :=
    AddMonoidHom.mk' (fun g : G => chainClass (g : singularChain W 1)) fun g g' => by
      rw [chainClass, Submodule.coe_add, map_add]
      exact cycleClass_add ℤ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ (hc g))
        (isCycle_singularChainLinearEquivFinsupp_symm _ (hc g'))
  let cl : G →ₗ[ℤ] integralH1 W :=
    { f with map_smul' := fun j g => (f.map_zsmul j g).trans (int_smul_eq_zsmul _ j _).symm }
  refine Module.Finite.of_surjective cl fun x => ?_
  obtain ⟨z, hz, rfl⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ W) 1 x
  have hz' : singularChainBoundary W 1 (singularChainLinearEquivFinsupp ℤ W 1 z) = 0 :=
    (LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := W) 0) z).trans
      ((congrArg (singularChainLinearEquivFinsupp ℤ W 0) ((isCycle_succ_iff ℤ 0 z).1 hz)).trans
        (map_zero _))
  obtain ⟨g, hg, y, ⟨w, rfl⟩, hgy⟩ := Submodule.mem_sup.1 (hle (LinearMap.mem_ker.2 hz'))
  refine ⟨⟨g, hg⟩, ?_⟩
  show chainClass (g : singularChain W 1) = _
  conv_rhs => rw [← (singularChainLinearEquivFinsupp ℤ W 1).symm_apply_apply z]
  refine (cycleClass_symm_eq_iff g _ (hc ⟨g, hg⟩) hz').2 ⟨-w, ?_⟩
  rw [map_neg, ← hgy]
  abel

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V]
  (hX : ∀ x : X, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
  [T2Space X] [PathConnectedSpace X] [T2Space W] [CompactSpace W]
  {u : C(X, Circle)} (hu : Bijective (integralH1.map u))
  {n : ℕ} {r : C(W, X)} {v : C(W, Circle)} (hv : ∀ w, v w ^ n = u (r w))
  (hW : Bijective fun w => (⟨(r w, v w), hv w⟩ : {q : X × Circle // q.2 ^ n = u q.1}))

include hX hu hv hW

/-- **The classes of degree zero of a root cover of prime power degree are finitely many.** -/
theorem finite_ker_map_root {p e : ℕ} (hp : p.Prime) (hn : n = p ^ e) :
    Finite (LinearMap.ker (integralH1.map v)) := by
  have : NeZero n := ⟨hn ▸ pow_ne_zero _ hp.ne_zero⟩
  have hr := isCoveringMap_rootProjection hv hW
  have := pathConnectedSpace_rootCover hv hW hu.2
  have hWm := convexModel_of_isLocalHomeomorph hX hr.isLocalHomeomorph
  have := locallyPathConnectedSpace_of_convexModel hX
  have := locallyPathConnectedSpace_of_convexModel hWm
  have := finite_integralH1_of_convexModel hWm
  have := isNoetherian_of_isNoetherianRing_of_finite ℤ (integralH1 W)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨w₀⟩ : Nonempty W := inferInstance
  let ε := Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
  -- the infinite cyclic covers
  have hd := phaseCochain_mem u
  obtain ⟨F, tF, actF, qF, bF, hqF, hF, hbF⟩ :=
    exists_isCocycleCover hd (exists_primitive_near hX hd)
  have hqFc : IsCoveringMap qF := hqF.isCoveringMap
  have : PathConnectedSpace F := hF.pathConnectedSpace hqFc hd x₀ fun g =>
    exists_loop_phaseCochain_eq hu.2 x₀ g
  have he := phaseCochain_mem v
  obtain ⟨E, tE, actE, q, c, hq, hE, -⟩ := exists_isCocycleCover he (exists_primitive_near hWm he)
  have hqc : IsCoveringMap q := hq.isCoveringMap
  have : PathConnectedSpace E := hE.pathConnectedSpace hqc he w₀ fun g =>
    exists_loop_phaseCochain_root_eq hv hW hu.2 w₀ g
  have := locallyPathConnectedSpace_of_convexModel
    (convexModel_of_isLocalHomeomorph hWm hqc.isLocalHomeomorph)
  obtain ⟨h, hh⟩ := exists_homeomorph_infiniteCyclicCover hr hF hqFc hd hE hqc
    (fun x Γ => by
      rw [phaseCochain_map_eq_mul hv, mul_eq_zero,
        or_iff_right (Int.natCast_ne_zero.2 (NeZero.ne n))])
    fun x y Γ hxy h0 => eq_of_phaseCochain_eq_mul hv hW Γ hxy (h0.trans (mul_zero _).symm)
  let k : C(F, W) := q.comp (h.symm : C(F, E))
  have hrk : ∀ f, r (k f) = qF f := fun f =>
    (hh (h.symm f)).symm.trans (congrArg qF (h.apply_symm_apply f))
  have hwk : ∀ {f f' : F} (Δ : Path f f'),
      ofPath ((Δ.map k.continuous).map r.continuous) = ofPath (Δ.map qF.continuous) := fun Δ =>
    ext_toMap fun s => by
      rw [toMap_ofPath, toMap_ofPath]
      exact hrk _
  -- the shifts
  let σ : ℕ → C(F, F) := fun i => ⟨fun f => (i : ℤ) +ᵥ f, hqF.continuous_const_vadd _⟩
  have hkσ : k.comp (σ n) = k := ContinuousMap.ext fun f => by
    let Δ := PathConnectedSpace.somePath f (σ n f)
    refine (eq_of_phaseCochain_eq_mul hv hW (Δ.map k.continuous) (j := 1) ?_ ?_).symm
    · rw [hrk, hrk]
      exact (hqF.map_vadd _).symm
    · rw [hwk, mul_one]
      have h1 := hF.value_add Δ
      rw [show bF (σ n f) = n + bF f from hbF _ f, add_comm (n : ℤ)] at h1
      exact add_left_cancel h1
  let t : Module.End ℤ (integralH1 F) := integralH1.map (σ 1)
  have ht : ∀ (i : ℕ) y, (t ^ i) y = integralH1.map (σ i) y := by
    intro i
    induction i with
    | zero =>
      intro y
      rw [show σ 0 = ContinuousMap.id F from ContinuousMap.ext fun f => by simp [σ],
        SingularHomology.integralH1.map_id]
      rfl
    | succ i ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, ← SingularHomology.integralH1.map_comp_apply]
      congr 1
      exact congrArg integralH1.map (ContinuousMap.ext fun f => by
        show (1 : ℤ) +ᵥ ((i : ℤ) +ᵥ f) = ((i + 1 : ℕ) : ℤ) +ᵥ f
        rw [vadd_vadd, Nat.cast_succ, add_comm])
  have hsurj : Surjective ⇑(t - 1 : Module.End ℤ (integralH1 F)) := fun y => by
    let ι := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso)
    let L := (ι.app (TopCat.of F)).toLinearEquiv
    obtain ⟨z, hz⟩ := CyclicCovering.exists_vadd_sub_eq_of_addEquiv_int hqF
      (nonempty_homologyOne_addEquiv_int hu) (L y)
    refine ⟨L.symm z, L.injective ?_⟩
    show L (t (L.symm z) - L.symm z) = L y
    rw [map_sub, L.apply_symm_apply, ← hz]
    refine congrArg (· - z) ?_
    refine ((congrArg (fun g => g.hom (L.symm z))
      (ι.hom.naturality (TopCat.ofHom (σ 1)))).trans ?_)
    exact congrArg _ (L.apply_symm_apply z)
  -- the image in the cover
  have hK : ∀ y, integralH1.map v (integralH1.map k y) = 0 := fun y => by
    obtain ⟨f⟩ : Nonempty F := inferInstance
    obtain ⟨g, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) f y
    induction g using Additive.rec with | ofMul g =>
    induction g using Quotient.inductionOn with | h Δ =>
    refine ε.injective ?_
    rw [map_zero, ← SingularHomology.integralH1.map_comp_apply]
    refine (congrArg (fun z => ε (integralH1.map (v.comp k) z))
      (chainClass_ofPath Δ).symm).trans ?_
    rw [circleHomologyOneEquiv_map_chainClass_ofPath]
    have h1 := phaseCochain_map_eq_mul hv (Δ.map k.continuous)
    rw [hwk, add_eq_left.1 (hF.value_add Δ), eq_comm, mul_eq_zero,
      or_iff_right (Int.natCast_ne_zero.2 (NeZero.ne n))] at h1
    refine Eq.trans ?_ h1
    rw [phaseCochain, phaseCochain]
    refine congrArg _ (ext_toMap fun s => ?_)
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath]
    rfl
  have hlift : ∀ x, integralH1.map v x = 0 → ∃ y, integralH1.map k y = x := fun x hx => by
    obtain ⟨g, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) w₀ x
    induction g using Additive.rec with | ofMul g =>
    induction g using Quotient.inductionOn with | h Γ =>
    obtain ⟨e₀, he₀, -⟩ := hE.exists_point w₀ 0
    subst he₀
    have h0 : phaseCochain v (ofPath Γ) = 0 := by
      rw [← circleHomologyOneEquiv_map_chainClass_ofPath, chainClass_ofPath]
      exact (congrArg ε hx).trans (map_zero ε)
    obtain ⟨e', he', hce', Δ, hΔ⟩ := hE.exists_pathLift hqc e₀ Γ
    rw [h0, add_zero] at hce'
    obtain rfl := hE.eq_of_eq he' hce'
    refine ⟨integralH1.map (h : C(E, F)) (Hurewicz.loopClass (coeffEquiv.{0} ℤ) e'
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Δ)))), ?_⟩
    rw [← SingularHomology.integralH1.map_comp_apply,
      show k.comp (h : C(E, F)) = q from ContinuousMap.ext fun e => congrArg q (h.symm_apply_apply e),
      ← loopClass_path_map]
    exact loopClass_eq_of_apply_eq rfl _ _ fun s => hΔ s
  have hdiv : ∀ x : LinearMap.ker (integralH1.map v), ∃ y : LinearMap.ker (integralH1.map v),
      x = p • y := fun x => by
    obtain ⟨y, hy⟩ := hlift x.1 (LinearMap.mem_ker.1 x.2)
    obtain ⟨z, rfl⟩ : ∃ z, ((t - 1) ^ n) z = y := by
      rw [Module.End.coe_pow]
      exact hsurj.iterate n y
    obtain ⟨R, hR⟩ := Commute.exists_add_pow_prime_pow_eq hp
      (Commute.one_right (t - 1)) e
    rw [sub_add_cancel, one_pow, mul_one, ← hn] at hR
    refine ⟨⟨-integralH1.map k ((((t - 1) * R : Module.End ℤ (integralH1 F))) z),
      LinearMap.mem_ker.2 (by rw [map_neg, hK, neg_zero])⟩, Subtype.ext ?_⟩
    have h2 : ((t - 1) ^ n) z = (t ^ n) z - z - p • (((t - 1) * R) z) := by
      rw [hR, LinearMap.add_apply, LinearMap.add_apply, mul_assoc, Module.End.mul_apply,
        Module.End.natCast_apply, Module.End.one_apply]
      abel
    rw [← hy, h2, map_sub, map_sub, map_nsmul, ht, ← SingularHomology.integralH1.map_comp_apply,
      hkσ, sub_self, zero_sub]
    exact (smul_neg p _).symm
  have : Module.Finite ℤ (LinearMap.ker (integralH1.map v)) := by
    have h := Module.Finite.iff_fg.2 (IsNoetherian.noetherian (LinearMap.ker (integralH1.map v)))
    convert h using 2
    exact Subsingleton.elim _ _
  exact _root_.CassonGordon.finite_of_forall_exists_nsmul hp hdiv

end Knot.CassonGordon
