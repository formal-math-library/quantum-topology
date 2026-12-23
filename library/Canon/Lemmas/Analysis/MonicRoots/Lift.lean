/-
Smooth families of simple roots.
-/
import Canon.Lemmas.Analysis.MonicRoots.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth families of simple roots

The roots of a smooth family of monic polynomials with simple roots, parametrised by a
finite-dimensional real vector space, are given by smooth functions: the zero set is a covering
of the parameter space, which is simply connected.

## Main results

* `MonicRoots.exists_contDiff_isRoots`.
-/

open scoped ContDiff Topology
open Filter Set

namespace MonicRoots

variable {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The value of a smooth family of monic polynomials is smooth. -/
theorem contDiff_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Fin n → ℂ} (hc : ∀ l, ContDiff ℝ ∞ fun x => c x l) {u : E → ℂ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun x => eval (c x) (u x) := by
  unfold eval
  fun_prop

/-- Near a simple zero the zero set of a smooth family is the graph of a smooth function. -/
theorem exists_local_zero {c : P → Fin n → ℂ} (hc : ∀ l, ContDiff ℝ ∞ fun x => c x l) {q : P × ℂ}
    (hq : eval (c q.1) q.2 = 0) (hs : evalDeriv (c q.1) q.2 ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (P × ℂ) (P × ℂ), q ∈ φ.source ∧
      (∀ p, φ p = (p.1, eval (c p.1) p.2)) ∧ (q.1, (0 : ℂ)) ∈ φ.target ∧
      ContDiffAt ℝ ∞ φ.symm (q.1, 0) := by
  have := FiniteDimensional.complete ℝ P
  set F : P × ℂ → ℂ := fun p => eval (c p.1) p.2 with hF
  have hFc : ContDiff ℝ ∞ F :=
    contDiff_eval (fun l => (hc l).comp contDiff_fst) contDiff_snd
  set D := fderiv ℝ F q with hD
  have hDq : HasFDerivAt F D q := (hFc.differentiable (by simp) q).hasFDerivAt
  have hinr : ∀ k : ℂ, D (0, k) = evalDeriv (c q.1) q.2 * k := fun k => by
    have h1 : HasFDerivAt (fun u => F (q.1, u)) (D.comp (ContinuousLinearMap.inr ℝ P ℂ)) q.2 :=
      HasFDerivAt.comp (f := fun u : ℂ => (q.1, u)) q.2 hDq (hasFDerivAt_prodMk_right q.1 q.2)
    have h2 : HasFDerivAt (fun u => F (q.1, u))
        ((ContinuousLinearMap.toSpanSingleton ℂ (evalDeriv (c q.1) q.2)).restrictScalars ℝ) q.2 :=
      (hasDerivAt_eval (c q.1) q.2).hasFDerivAt.restrictScalars ℝ
    have h3 := congrArg (fun f : ℂ →L[ℝ] ℂ => f k) (h1.unique h2)
    simpa [mul_comm] using h3
  let L : P × ℂ →L[ℝ] P × ℂ := (ContinuousLinearMap.fst ℝ P ℂ).prod D
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun p hp => ?_
    obtain ⟨h, k⟩ := p
    simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero]
      at hp
    obtain ⟨rfl, hp⟩ := hp
    rw [hinr] at hp
    exact Prod.ext rfl ((mul_eq_zero.1 hp).resolve_left hs)
  let L' : (P × ℂ) ≃L[ℝ] P × ℂ :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hLinj).toContinuousLinearEquiv
  set G : P × ℂ → P × ℂ := fun p => (p.1, F p) with hG
  have hGd : HasFDerivAt G (L' : P × ℂ →L[ℝ] P × ℂ) q := by
    have : (L' : P × ℂ →L[ℝ] P × ℂ) = L := by ext p <;> rfl
    rw [this]
    exact hasFDerivAt_fst.prodMk hDq
  have hGc : ContDiffAt ℝ ∞ G q := (contDiff_fst.prodMk hFc).contDiffAt
  refine ⟨hGc.toOpenPartialHomeomorph G hGd (by simp), hGc.mem_toOpenPartialHomeomorph_source hGd
    (by simp), fun p => rfl, ?_, ?_⟩
  · have h := hGc.image_mem_toOpenPartialHomeomorph_target hGd (by simp)
    simpa [hG, hF, hq] using h
  · have h := hGc.to_localInverse hGd (by simp)
    simpa [hG, hF, hq, ContDiffAt.localInverse] using! h

/-- **The roots of a smooth family of monic polynomials with simple roots are smooth.** -/
theorem exists_contDiff_isRoots {c : P → Fin n → ℂ} (hc : ∀ l, ContDiff ℝ ∞ fun x => c x l)
    (hs : ∀ x u, eval (c x) u = 0 → evalDeriv (c x) u ≠ 0) :
    ∃ U : Fin n → P → ℂ, (∀ b, ContDiff ℝ ∞ (U b)) ∧ (∀ x, Function.Injective fun b => U b x) ∧
      ∀ x, IsRoots (c x) fun b => U b x := by
  have := FiniteDimensional.proper ℝ P
  have hFc : Continuous fun p : P × ℂ => eval (c p.1) p.2 :=
    (contDiff_eval (fun l => (hc l).comp contDiff_fst) contDiff_snd).continuous
  let E := {p : P × ℂ // eval (c p.1) p.2 = 0}
  let π : E → P := fun e => e.1.1
  have hπc : Continuous π := continuous_fst.comp continuous_subtype_val
  have hclosed : IsClosedMap π := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hπc, fun K hK => ?_⟩).isClosedMap
    obtain ⟨R, hR⟩ := (hK.image (f := fun x => 1 + ∑ l, ‖c x l‖) (continuous_const.add
      (continuous_finsetSum _ fun l _ => (hc l).continuous.norm))).bddAbove
    have hbig : IsCompact (K ×ˢ Metric.closedBall (0 : ℂ) R) :=
      hK.prod (isCompact_closedBall _ _)
    have hZ : IsClosed {p : P × ℂ | eval (c p.1) p.2 = 0} := isClosed_eq hFc continuous_const
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2
      ((hbig.inter_right hZ).of_isClosed_subset ?_ ?_)
    · exact hZ.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.isClosed.preimage hπc)
    · rintro _ ⟨⟨p, hp⟩, hpK, rfl⟩
      exact ⟨⟨hpK, mem_closedBall_zero_iff.2 ((norm_le_of_eval_eq_zero hp).trans
        (hR ⟨p.1, hpK, rfl⟩))⟩, hp⟩
  have hloc : IsLocalHomeomorphOn π (π ⁻¹' univ) := by
    refine IsLocalHomeomorphOn.mk π _ fun e _ => ?_
    obtain ⟨φ, hφ, hφap, htgt, -⟩ := exists_local_zero hc e.2 (hs _ _ e.2)
    have hmem : ∀ x, (x, (0 : ℂ)) ∈ φ.target →
        eval (c (φ.symm (x, 0)).1) (φ.symm (x, 0)).2 = 0 ∧ (φ.symm (x, 0)).1 = x := fun x hx => by
      have h := φ.right_inv hx
      rw [hφap, Prod.ext_iff] at h
      exact ⟨h.2, h.1⟩
    classical
    let inv : P → E := fun x =>
      if hx : (x, (0 : ℂ)) ∈ φ.target then ⟨φ.symm (x, 0), (hmem x hx).1⟩ else e
    have hinv : ∀ x (hx : (x, (0 : ℂ)) ∈ φ.target), (inv x).1 = φ.symm (x, 0) := fun x hx => by
      simp [inv, hx]
    have hval : ∀ p : E, φ p.1 = (π p, 0) := fun p => by rw [hφap, p.2]
    refine ⟨{ toFun := π
              invFun := inv
              source := {p | p.1 ∈ φ.source}
              target := {x | (x, (0 : ℂ)) ∈ φ.target}
              map_source' := fun p hp => show (π p, (0 : ℂ)) ∈ φ.target from hval p ▸ φ.map_source hp
              map_target' := fun x hx => show (inv x).1 ∈ φ.source from
                hinv x hx ▸ φ.map_target hx
              left_inv' := fun p hp => Subtype.ext <| by
                rw [hinv _ (hval p ▸ φ.map_source hp), ← hval p, φ.left_inv hp]
              right_inv' := fun x hx => show (inv x).1.1 = x from
                hinv x hx ▸ (hmem x hx).2
              open_source := φ.open_source.preimage continuous_subtype_val
              open_target := φ.open_target.preimage (continuous_id.prodMk continuous_const)
              continuousOn_toFun := hπc.continuousOn
              continuousOn_invFun := by
                rw [continuousOn_iff_continuous_domRestrict]
                refine continuous_induced_rng.2 ?_
                exact ((continuousOn_iff_continuous_domRestrict.1 (φ.continuousOn_symm.comp
                  (continuous_id.prodMk continuous_const).continuousOn fun x hx => hx))).congr
                    fun x => (hinv x.1 x.2).symm }, hφ, fun _ _ => rfl⟩
  have hcov : IsCoveringMapOn π univ := by
    refine hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => ?_) hloc
    obtain ⟨V, hV⟩ := exists_isRoots (c x)
    refine Set.Finite.of_finite_image (f := fun e : E => e.1.2) ((finite_range V).subset ?_) ?_
    · rintro _ ⟨⟨⟨y, u⟩, hu⟩, (rfl : y = x), rfl⟩
      obtain ⟨b, hb⟩ := hV.eval_eq_zero_iff.1 hu
      exact ⟨b, hb.symm⟩
    · intro e he e' he' heq
      exact Subtype.ext (Prod.ext (he.trans he'.symm) heq)
  have hlift := fun e : E => hcov.existsUnique_continuousMap_lifts (ContinuousMap.id P)
    (a₀ := π e) (e₀ := e) rfl fun _ => mem_univ _
  obtain ⟨V, hV⟩ := exists_isRoots (c 0)
  let e₀ : Fin n → E := fun b => ⟨(0, V b), hV.eval_apply b⟩
  choose F hF using fun b => (hlift (e₀ b)).exists
  have hFfst : ∀ b x, (F b x).1.1 = x := fun b x => congrFun (hF b).2 x
  have hVinj : Function.Injective V := by
    intro b b' hbb
    by_contra hne
    refine hs 0 (V b) (hV.eval_apply b) ?_
    have hfun : ∀ u, eval (c 0) u =
        (u - V b) * ((u - V b) * ∏ i ∈ (Finset.univ.erase b).erase b', (u - V i)) := fun u => by
      rw [hV u, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b), ← Finset.mul_prod_erase _ _
        (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ b'⟩), hbb]
    have h1 : HasDerivAt (fun u => u - V b) 1 (V b) := (hasDerivAt_id _).sub_const _
    have h2 : DifferentiableAt ℂ
        (fun u => (u - V b) * ∏ i ∈ (Finset.univ.erase b).erase b', (u - V i)) (V b) := by fun_prop
    have h3 : HasDerivAt (eval (c 0)) _ (V b) :=
      (h1.mul h2.hasDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)
    simpa using (hasDerivAt_eval (c 0) (V b)).unique h3
  have hFinj : ∀ x, Function.Injective fun b => (F b x).1.2 := by
    intro x b b' hbb
    have he : F b x = F b' x :=
      Subtype.ext (Prod.ext ((hFfst b x).trans (hFfst b' x).symm) hbb)
    have hFF : F b = F b' := (hlift (F b x)).unique
      ⟨by rw [show π (F b x) = x from hFfst b x], (hF b).2⟩
      ⟨by rw [show π (F b x) = x from hFfst b x, he], (hF b').2⟩
    refine hVinj ?_
    have h := congrArg (fun f : C(P, E) => (f 0).1.2) hFF
    simpa [(hF b).1, (hF b').1, e₀, π] using
      show (F b (π (e₀ b))).1.2 = (F b' (π (e₀ b'))).1.2 from h
  refine ⟨fun b x => (F b x).1.2, fun b => ?_, hFinj, fun x => isRoots_of_injective (hFinj x)
    fun b => by simpa [hFfst b x] using (F b x).2⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨φ, hφ, hφap, -, hsymm⟩ := exists_local_zero hc (F b x).2 (hs _ _ (F b x).2)
  rw [hFfst b x] at hsymm
  refine (contDiffAt_snd.comp x (hsymm.comp x (contDiffAt_id.prodMk contDiffAt_const))
    ).congr_of_eventuallyEq ?_
  have hnhds : ∀ᶠ y in 𝓝 x, (F b y).1 ∈ φ.source :=
    (continuous_subtype_val.comp (F b).continuous).continuousAt.eventually
      (φ.open_source.mem_nhds hφ)
  filter_upwards [hnhds] with y hy
  have h : φ (F b y).1 = (y, 0) := by rw [hφap, (F b y).2, hFfst]
  simp [← h, φ.left_inv hy]

end MonicRoots
