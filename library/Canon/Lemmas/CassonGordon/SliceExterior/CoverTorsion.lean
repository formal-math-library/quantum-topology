/-
Integral cycles of cyclic covers of prime power degree of homology circles are torsion.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.TwistedTorsion
import Canon.Lemmas.CassonGordon.RationalSphere.PrimePower

/-!
# Torsion of the cycles of prime power cyclic covers

Let `π : W → X` be a cyclic covering of degree a power of a prime `p`.  When `X` has no cycles
modulo `p` other than boundaries in a degree, neither has `W`: the filtration of the chains of `W`
by the powers of the deck map minus one has its quotients in the chains of `X`.  So the homology
of a compact `W` is finitely generated and divisible by `p`, hence torsion.

## Main results

* `CassonGordon.forall_cycles_mod_lift`: vanishing of cycles modulo a prime, lifted.
* `CassonGordon.forall_cycles_mod_of_homology`: from homology to cycles modulo a prime.
* `Knot.CassonGordon.exists_fg_cycles_of_convexModel`: finitely generated cycles.
* `Knot.CassonGordon.exists_zsmul_eq_boundary_of_primePowerCover`: torsion.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology

noncomputable section

namespace CassonGordon

variable {p a : ℕ} [Fact p.Prime]
  {A₂ A₁ A₀ B₂ B₁ B₀ : Type*} [AddCommGroup A₂] [AddCommGroup A₁] [AddCommGroup A₀]
  [AddCommGroup B₂] [AddCommGroup B₁] [AddCommGroup B₀]

/-- The value of a product of endomorphisms. -/
private theorem hmul {A : Type*} [AddCommGroup A] (f g : AddMonoid.End A) (x : A) :
    (f * g) x = f (g x) :=
  rfl

/-- **Vanishing of cycles modulo `p`, lifted** along the quotient by an automorphism of order a
power of `p`. -/
theorem forall_cycles_mod_lift (dA' : A₂ →+ A₁) (dA : A₁ →+ A₀)
    (hdd : ∀ x, dA (dA' x) = 0) (dB' : B₂ →+ B₁) (dB : B₁ →+ B₀)
    (π₂ : A₂ →+ B₂) (π₁ : A₁ →+ B₁) (π₀ : A₀ →+ B₀)
    (hπ' : ∀ x, π₁ (dA' x) = dB' (π₂ x)) (hπ : ∀ x, π₀ (dA x) = dB (π₁ x))
    (t₂ : AddMonoid.End A₂) (t₁ : AddMonoid.End A₁) (t₀ : AddMonoid.End A₀)
    (htd' : ∀ x, dA' (t₂ x) = t₁ (dA' x)) (htd : ∀ x, dA (t₁ x) = t₀ (dA x))
    (hπt : ∀ x, π₀ (t₀ x) = π₀ x) (ht₁ : t₁ ^ p ^ a = 1)
    (hsurj₂ : Function.Surjective π₂) (hsurj₁ : Function.Surjective π₁)
    (hker₁ : ∀ x, π₁ x = 0 → ∃ u, x = (t₁ - 1) u)
    (hker₀ : ∀ {i : ℕ}, i < p ^ a → ∀ {x y : A₀}, ((t₀ - 1) ^ i) x = p • y →
      ∃ u v : A₀, x = (t₀ - 1) u + p • v)
    (hB : ∀ c b, dB c = p • b → ∃ e f, c = dB' e + p • f) :
    ∀ c b, dA c = p • b → ∃ e f, c = dA' e + p • f := by
  have hS' : ∀ (i : ℕ) (x : A₂), dA' (((t₂ - 1) ^ i) x) = ((t₁ - 1) ^ i) (dA' x) := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ', hmul, hmul, ← ih]
      exact (map_sub dA' _ _).trans (congrArg (· - _) (htd' _))
  have hS : ∀ (i : ℕ) (x : A₁), dA (((t₁ - 1) ^ i) x) = ((t₀ - 1) ^ i) (dA x) := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ', hmul, hmul, ← ih]
      exact (map_sub dA _ _).trans (congrArg (· - _) (htd _))
  suffices H : ∀ j i : ℕ, i + j = p ^ a → ∀ c b, dA c = p • b →
      (∃ u f, c = ((t₁ - 1) ^ i) u + p • f) → ∃ e f, c = dA' e + p • f from
    fun c b h => H (p ^ a) 0 (Nat.zero_add _) c b h ⟨c, 0, by simp⟩
  intro j
  induction j with
  | zero =>
    rintro i rfl c b _ ⟨u, f, hc⟩
    obtain ⟨y, hy⟩ := exists_sub_one_pow_apply_eq_nsmul t₁ ht₁ u
    exact ⟨0, y + f, by rw [hc, hy, map_zero, smul_add, zero_add]⟩
  | succ j ih =>
    intro i hij c b hc hcu
    obtain ⟨u, f, hcu⟩ := hcu
    have h0 : ((t₀ - 1) ^ i) (dA u) = p • (b - dA f) := by
      rw [← hS, smul_sub, ← hc, hcu, map_add, map_nsmul, add_sub_cancel_right]
    obtain ⟨x, v, hxv⟩ := hker₀ (by omega) h0
    obtain ⟨e, g, hu⟩ := hB (π₁ u) (π₀ v) (by
      rw [← hπ, hxv, map_add, map_nsmul]
      refine add_eq_right.2 ?_
      change π₀ (t₀ x - x) = 0
      rw [map_sub, hπt, sub_self])
    obtain ⟨E, rfl⟩ := hsurj₂ e
    obtain ⟨G, rfl⟩ := hsurj₁ g
    obtain ⟨x', hx'⟩ := hker₁ (u - dA' E - p • G) (by
      rw [map_sub, map_sub, map_nsmul, hπ', hu]
      abel)
    let F : A₁ := ((t₁ - 1) ^ i) G + f
    let c' : A₁ := c - dA' (((t₂ - 1) ^ i) E) - p • F
    have hc'eq : c' = ((t₁ - 1) ^ (i + 1)) x' := by
      rw [pow_succ, hmul, ← hx', map_sub, map_sub, map_nsmul, ← hS']
      simp only [c', F]
      rw [hcu, smul_add]
      abel
    obtain ⟨e', f', he'⟩ := ih (i + 1) (by omega) c' (b - dA F) (by
      simp only [c', map_sub, map_nsmul, hdd, hc, smul_sub, sub_zero]) ⟨x', 0, by
      rw [hc'eq, smul_zero, add_zero]⟩
    refine ⟨((t₂ - 1) ^ i) E + e', F + f', ?_⟩
    rw [map_add, smul_add]
    simp only [c'] at he'
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at he'
    rw [he']
    abel

/-- If the homology of degree `k` has no `p`-torsion and that of degree `k + 1` vanishes, the
cycles modulo `p` of degree `k + 1` are boundaries. -/
theorem forall_cycles_mod_of_homology {X : Type} [TopologicalSpace X] (k : ℕ)
    (htf : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X), p • x = 0 → x = 0)
    (h0 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
    (c : (singularChainComplexB ℤ X).X (k + 1)) (b : (singularChainComplexB ℤ X).X k)
    (hc : chainD X k c = p • b) :
    ∃ e f, c = chainD X (k + 1) e + p • f := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let e₀ := singularHomologyEquivB X k ℤ
  let e₁ := singularHomologyEquivB X (k + 1) ℤ
  have hb : IsCycle ℤ (singularChainComplexB ℤ X) k b := by
    cases k with
    | zero => exact isCycle_zero ℤ b
    | succ k =>
      refine (isCycle_succ_iff ℤ k b).2 (eq_zero_of_nsmul_chain_eq_zero hp _ ?_)
      change p • chainD X k b = 0
      rw [← map_nsmul, ← hc, chainD_chainD]
  have hbp : p • cycleClass ℤ (singularChainComplexB ℤ X) k b = 0 := by
    rw [← natCast_zsmul, ← (cycleClass_zsmul _ k p b hb).2, natCast_zsmul, ← hc]
    exact cycleClass_d ℤ k c
  obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ k b hb (e₀.symm.injective (by
    rw [map_zero]
    exact htf _ (by rw [← map_nsmul, hbp, map_zero])))
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) (k + 1) (c - p • w) := by
    refine (isCycle_succ_iff ℤ k _).2 ?_
    change chainD X k _ = 0
    rw [map_sub, map_nsmul, hc, show chainD X k w = b from hw, sub_self]
  obtain ⟨d, hd⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ (k + 1) _ hcyc
    (e₁.symm.injective (h0.elim _ _))
  exact ⟨d, w, by rw [show chainD X (k + 1) d = c - p • w from hd, sub_add_cancel]⟩

end CassonGordon

namespace Knot.CassonGordon

/-- **The cycles of a compact space modelled on convex sets are finitely generated up to
boundaries.** -/
theorem exists_fg_cycles_of_convexModel {W : Type} [TopologicalSpace W] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hW : ∀ x : W, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph W C, x ∈ Φ.source)
    [T2Space W] [CompactSpace W] (k : ℕ) :
    ∃ G : Submodule ℤ (singularChain W k), G.FG ∧ G ≤ LinearMap.ker (singularChainBoundary W k) ∧
      LinearMap.ker (singularChainBoundary W k) ≤
        G ⊔ LinearMap.range (singularChainBoundary W (k + 1)) := by
  classical
  have := locallyPathConnectedSpace_of_convexModel hW
  have h0 : (0 : singularCochain W ℤ 1) ∈ singularCocyclesB ℤ W ℤ 1 := Submodule.zero_mem _
  obtain ⟨E, tE, actE, q, b, hq, hE, -⟩ := exists_isCocycleCover h0 (exists_primitive_near hW h0)
  obtain ⟨σ, hσ, -⟩ := hE.exists_lift hq.isCoveringMap.isLocalHomeomorph (ContinuousMap.id W)
    (fun _ => 0) fun e => by simp
  let τ : E ≃ₜ E :=
    { toFun := fun y => (1 : ℤ) +ᵥ y
      invFun := fun y => (-1 : ℤ) +ᵥ y
      left_inv := fun y => neg_vadd_vadd 1 y
      right_inv := fun y => vadd_neg_vadd 1 y
      continuous_toFun := hq.continuous_const_vadd 1
      continuous_invFun := hq.continuous_const_vadd (-1) }
  obtain ⟨s, hs, hgen⟩ := exists_finset_cycles_of_isShiftFG τ k
    (isShiftFG_top_of_convexModel hW hq k)
  let G : Submodule ℤ (singularChain W k) :=
    Submodule.span ℤ ((singularChainPush k q) '' (s : Set (singularChain E k)))
  have hpush : ∀ (f : C(E, E)), (∀ e, q (f e) = q e) → ∀ z : singularChain E k,
      singularChainPush k q (singularChainPush k f z) = singularChainPush k q z := by
    intro f hf z
    rw [← singularChainPush_comp,
      show q.comp f = q from ContinuousMap.ext hf]
  refine ⟨G, Submodule.fg_span (s.finite_toSet.image _), Submodule.span_le.2 ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, singularChainBoundary_singularChainPush, hs z hz,
      map_zero]
  let H := G ⊔ LinearMap.range (singularChainBoundary W (k + 1))
  have hH := hgen (H.comap (singularChainPush k q)) (fun y hy => Submodule.mem_sup_left
      (Submodule.subset_span ⟨y, hy, rfl⟩))
    (fun y hy => by
      rw [Submodule.mem_comap, hpush _ fun e => hq.map_vadd 1]
      exact hy)
    (fun y hy => by
      rw [Submodule.mem_comap, hpush _ fun e => hq.map_vadd (-1)]
      exact hy)
    (by
      rintro _ ⟨w, rfl⟩
      exact Submodule.mem_sup_right
        ⟨singularChainPush (k + 1) q w, singularChainBoundary_singularChainPush (k + 1) q w⟩)
    (x := singularChainPush k σ z) (by
      rw [LinearMap.mem_ker, singularChainBoundary_singularChainPush, LinearMap.mem_ker.1 hz,
        map_zero])
  rw [Submodule.mem_comap, ← singularChainPush_comp,
    show q.comp σ = ContinuousMap.id W from ContinuousMap.ext hσ, singularChainPush,
    Finsupp.lmapDomain_apply, show singularSimplexMap k (ContinuousMap.id W) = id from
      funext fun _ => ext_toMap fun _ => rfl, Finsupp.mapDomain_id] at hH
  exact hH

/-- **The cycles of a cyclic cover of prime power degree are torsion** in degree `k + 2`, when the
base has no torsion at the prime one degree below and no homology in that degree. -/
theorem exists_zsmul_eq_boundary_of_primePowerCover {W X : Type} [TopologicalSpace W]
    [TopologicalSpace X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hW : ∀ x : W, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph W C, x ∈ Φ.source)
    [T2Space W] [CompactSpace W] {π : C(W, X)} (hπ : IsCoveringMap π)
    (hsurj : Function.Surjective π) (G : W ≃ₜ W) (hπG : ∀ x, π (G x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (G ^ i) x) {p a : ℕ} [Fact p.Prime]
    (hG : G ^ p ^ a = 1) (hfree : ∀ x i, 0 < i → i < p ^ a → (G ^ i) x ≠ x) (k : ℕ)
    (htf : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X), p • x = 0 → x = 0)
    (h0 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
    {z : singularChain W (k + 2)} (hz : singularChainBoundary W (k + 2) z = 0) :
    ∃ (j : ℤ) (B : singularChain W (k + 3)), j ≠ 0 ∧
      singularChainBoundary W (k + 3) B = j • z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ a ≠ 0 := pow_ne_zero _ hp
  have hmod : ∀ c b, chainD W (k + 1) c = p • b →
      ∃ e f, c = chainD W (k + 2) e + p • f := by
    refine _root_.CassonGordon.forall_cycles_mod_lift (a := a) (chainD W (k + 2)) (chainD W (k + 1))
      (chainD_chainD (k + 1)) (chainD X (k + 2)) (chainD X (k + 1)) (chainPush π (k + 3))
      (chainPush π (k + 2)) (chainPush π (k + 1)) (chainPush_chainD π (k + 2))
      (chainPush_chainD π (k + 1)) (chainAct W (k + 3) G) (chainAct W (k + 2) G)
      (chainAct W (k + 1) G) (chainD_chainAct G (k + 2)) (chainD_chainAct G (k + 1))
      (fun x => ?_) (chainAct_pow_eq_one hG _) (chainPush_surjective_of_isCoveringMap hπ hsurj _)
      (chainPush_surjective_of_isCoveringMap hπ hsurj _)
      (fun x hx => exists_eq_chainAct_sub_of_chainPush_eq_zero G hπ hsurj hπG hfib (k + 2) x hx)
      ?_ (_root_.CassonGordon.forall_cycles_mod_of_homology (k + 1) htf h0)
    · change chainPush π (k + 1) (chainPush (G : C(W, W)) (k + 1) x) = chainPush π (k + 1) x
      rw [← chainPush_comp]
      congr 2
      ext y
      exact hπG y
    · exact _root_.CassonGordon.exists_eq_of_sub_one_pow_apply_eq_nsmul _
        (chainAct_pow_eq_one hG (k + 1))
        (fun y => _root_.CassonGordon.eq_zero_of_nsmul_chain_eq_zero hp y)
        (exists_eq_chainAct_sub_of_norm_eq_zero G hπ hsurj hπG hfib hq (k + 1))
        fun y hy => exists_eq_norm_of_chainAct_eq G hq hG hfree (k + 1) y (sub_eq_zero.1 hy)
  let φ : ∀ j, (singularChainComplexB ℤ W).X j ≃ₗ[ℤ] singularChain W j :=
    fun j => singularChainLinearEquivFinsupp ℤ W j
  have hφ : ∀ j x, singularChainBoundary W (j + 1) (φ (j + 1) x) = φ j (chainD W j x) := fun j x => by
    apply (φ j).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    refine (singularChainLinearEquivFinsupp_symm_singularChainBoundary j _).trans ?_
    exact congrArg (chainD W j) ((φ (j + 1)).symm_apply_apply x)
  have hdiv : ∀ c, singularChainBoundary W (k + 2) c = 0 → ∃ v,
      singularChainBoundary W (k + 2) v = 0 ∧
        c - p • v ∈ LinearMap.range (singularChainBoundary W (k + 3)) := by
    intro c hc
    obtain ⟨e, f, hf⟩ := hmod ((φ (k + 2)).symm c) 0 (by
      apply (φ (k + 1)).injective
      rw [smul_zero, map_zero, ← hφ (k + 1) ((φ (k + 2)).symm c), LinearEquiv.apply_symm_apply, hc])
    have h := congrArg (φ (k + 2)) hf
    rw [LinearEquiv.apply_symm_apply, map_add, map_nsmul, ← hφ (k + 2) e] at h
    refine ⟨φ (k + 2) f, ?_, φ (k + 3) e, by rw [h]; abel⟩
    have h' := congrArg (singularChainBoundary W (k + 2)) h
    rw [map_add, map_nsmul, singularChainBoundary_singularChainBoundary, hc, zero_add, eq_comm]
      at h'
    exact (smul_eq_zero.1 h').resolve_left hp
  let Z := LinearMap.ker (singularChainBoundary W (k + 2))
  let B := (LinearMap.range (singularChainBoundary W (k + 3))).comap Z.subtype
  obtain ⟨G₀, hG₀, hG₀Z, hle⟩ := exists_fg_cycles_of_convexModel hW (k + 2)
  have : Module.Finite ℤ G₀ := Module.Finite.iff_fg.2 hG₀
  have : Module.Finite ℤ (Z ⧸ B) :=
    Module.Finite.of_surjective (B.mkQ ∘ₗ Submodule.inclusion hG₀Z) fun x => by
      obtain ⟨⟨c, hc⟩, rfl⟩ := B.mkQ_surjective x
      obtain ⟨g, hg, y, hy, hgy⟩ := Submodule.mem_sup.1 (hle hc)
      refine ⟨⟨g, hg⟩, (Submodule.Quotient.eq B).2 ?_⟩
      have he : g - c = -y := by rw [← hgy]; abel
      show g - c ∈ LinearMap.range (singularChainBoundary W (k + 2 + 1))
      rw [he]
      exact Submodule.neg_mem _ hy
  have hfin : Finite (Z ⧸ B) := _root_.CassonGordon.finite_of_forall_exists_nsmul
    (Fact.out : p.Prime) fun x => by
      obtain ⟨⟨c, hc⟩, rfl⟩ := B.mkQ_surjective x
      obtain ⟨v, hv, hcv⟩ := hdiv c hc
      refine ⟨B.mkQ ⟨v, hv⟩, ?_⟩
      rw [← map_nsmul]
      exact (Submodule.Quotient.eq B).2 hcv
  obtain ⟨B', hB'⟩ : Nat.card (Z ⧸ B) • z ∈ LinearMap.range (singularChainBoundary W (k + 3)) :=
    (Submodule.Quotient.mk_eq_zero B).1 ((map_nsmul B.mkQ _ ⟨z, hz⟩).trans card_nsmul_eq_zero')
  exact ⟨Nat.card (Z ⧸ B), B', Int.natCast_ne_zero.2 Nat.card_pos.ne',
    by rw [hB', natCast_zsmul]⟩

end Knot.CassonGordon
