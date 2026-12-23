/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.FanRegular
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Starrings near given points make fans regular

Fans and regular fans are open in their rays, so the starrings that make a fan regular may be moved
a little.

* `DefectTQFT.Linear.IsFan.eventually`, `DefectTQFT.Linear.IsRegular.eventually`.
* `DefectTQFT.Linear.exists_regularizable`.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

variable {V N ι : Type*} [DecidableEq V] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [FiniteDimensional ℝ N] {l : Filter ι} {ρ : V → N} {σ : ι → V → N}

/-- Vectors near independent ones are carried to them by linear maps near the identity. -/
theorem exists_tendsto_one {s : Finset V} (hs : LinearIndependent ℝ fun v : s => ρ v)
    (h : ∀ v ∈ s, Tendsto (σ · v) l (𝓝 (ρ v))) :
    ∃ T : ι → N →L[ℝ] N, Tendsto T l (𝓝 1) ∧ ∀ᶠ i in l, ∀ v ∈ s, T i (σ i v) = ρ v := by
  have hf (x : V) : ∃ f : N →L[ℝ] ℝ, ∀ y ∈ s, f (ρ y) = if y = x then 1 else 0 := by
    obtain ⟨ψ, hψ⟩ := exists_dual_eq hs fun y => if y = x then 1 else 0
    exact ⟨ψ.toContinuousLinearMap, hψ⟩
  choose f hf using hf
  let S (i : ι) : N →L[ℝ] N := 1 + ∑ x ∈ s, (f x).smulRight (σ i x - ρ x)
  have hS : Tendsto S l (𝓝 1) := by
    have : Tendsto S l (𝓝 (1 + ∑ x ∈ s, (f x).smulRight (ρ x - ρ x))) := by
      refine tendsto_const_nhds.add (tendsto_finsetSum _ fun x hx => ?_)
      exact ((ContinuousLinearMap.smulRightL ℝ N N (f x)).continuous.tendsto _).comp
        ((h x hx).sub tendsto_const_nhds)
    simpa using this
  have hSρ (i : ι) (v : V) (hv : v ∈ s) : S i (ρ v) = σ i v := by
    simp only [S, add_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, hf _ v hv,
      ite_smul, one_smul, zero_smul, sum_ite_eq, hv, if_true, one_apply_eq_self, add_sub_cancel]
  have : CompleteSpace N := FiniteDimensional.complete ℝ N
  refine ⟨fun i => Ring.inverse (S i), ?_, ?_⟩
  · simpa [Function.comp_def] using
      (NormedRing.inverse_continuousAt (1 : (N →L[ℝ] N)ˣ)).tendsto.comp hS
  · filter_upwards [hS (Units.nhds (1 : (N →L[ℝ] N)ˣ))] with i hi v hv
    rw [← hSρ i v hv]
    exact congrArg (fun T : N →L[ℝ] N => T (ρ v)) (Ring.inverse_mul_cancel _ hi)

/-- A functional that moves with the vectors of an independent family keeps strict inequalities. -/
theorem eventually_exists_dual {s P : Finset V} (hs : LinearIndependent ℝ fun v : s => ρ v)
    (hsP : s ⊆ P) (h : ∀ v ∈ P, Tendsto (σ · v) l (𝓝 (ρ v))) (φ : Dual ℝ N) (a : V → ℝ) :
    ∀ᶠ i in l, ∃ ψ : Dual ℝ N, (∀ v ∈ s, ψ (σ i v) = φ (ρ v)) ∧
      ∀ u ∈ P, φ (ρ u) < a u → ψ (σ i u) < a u := by
  obtain ⟨T, hT, hTσ⟩ := exists_tendsto_one hs fun v hv => h v (hsP hv)
  have hu : ∀ᶠ i in l, ∀ u ∈ P, φ (ρ u) < a u → φ (T i (σ i u)) < a u :=
    (eventually_all_finset _).2 fun u hu => eventually_all.2 fun hφ =>
      ((φ.continuous_of_finiteDimensional.comp
        (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous).tendsto (1, ρ u)).comp
          (hT.prodMk_nhds (h u hu)) |>.eventually_lt_const hφ
  filter_upwards [hTσ, hu] with i hi hi'
  exact ⟨φ ∘ₗ (T i : N →ₗ[ℝ] N), fun v hv => congrArg φ (hi v hv), hi'⟩

/-- Fans with rays near those of a fan. -/
theorem IsFan.eventually {L : Chain V} (h : IsFan ρ L)
    (hσ : ∀ v ∈ L.support.biUnion id, Tendsto (σ · v) l (𝓝 (ρ v))) : ∀ᶠ i in l, IsFan (σ i) L := by
  have hL {s : Finset V} (hs : s ∈ L.support) : s ⊆ L.support.biUnion id :=
    subset_biUnion_of_mem id hs
  have h₁ : ∀ᶠ i in l, ∀ s ∈ L.support, LinearIndependent ℝ fun v : s => σ i v :=
    (eventually_all_finset _).2 fun s hs =>
      (tendsto_pi_nhds.2 fun v : s => hσ v (hL hs v.2)).eventually
        (isOpen_setOfPred_linearIndependent.mem_nhds (h.linearIndependent s hs))
  have h₂ : ∀ᶠ i in l, ∀ s ∈ L.support, ∀ t ∈ L.support, ∀ v ∈ s, ∀ u ∈ t, s.erase v = t.erase u →
      v ≠ u → ∃ φ : Dual ℝ N, (∀ x ∈ s.erase v, φ (σ i x) = 0) ∧ 0 < φ (σ i v) ∧
        φ (σ i u) < 0 := by
    refine (eventually_all_finset _).2 fun s hs => (eventually_all_finset _).2 fun t ht =>
      (eventually_all_finset _).2 fun v hv => (eventually_all_finset _).2 fun u hu =>
      eventually_all.2 fun hst => eventually_all.2 fun hvu => ?_
    obtain ⟨φ, hφ, hφv, hφu⟩ := h.opposite s hs t ht v hv u hu hst hvu
    filter_upwards [eventually_exists_dual (h.linearIndependent s hs) (hL hs) hσ φ 0]
      with i ⟨ψ, hψ, hψ'⟩
    exact ⟨ψ, fun x hx => (hψ x (mem_of_mem_erase hx)).trans (hφ x hx), hφv.trans_eq (hψ v hv).symm,
      hψ' u (hL ht hu) hφu⟩
  filter_upwards [h₁, h₂] with i h₁ h₂
  exact ⟨h.bd_eq_zero, h.card_eq, h₁, h₂⟩

/-- A fan with rays near those of a regular fan is regular. -/
theorem IsRegular.eventually {L : Chain V} (h : IsRegular ρ L)
    (hL : ∀ s ∈ L.support, LinearIndependent ℝ fun v : s => ρ v)
    (hσ : ∀ v ∈ L.support.biUnion id, Tendsto (σ · v) l (𝓝 (ρ v))) :
    ∀ᶠ i in l, IsRegular (σ i) L := by
  obtain ⟨H, m, hm, hm'⟩ := h
  have hL' {s : Finset V} (hs : s ∈ L.support) : s ⊆ L.support.biUnion id :=
    subset_biUnion_of_mem id hs
  filter_upwards [(eventually_all_finset _).2 fun s hs =>
    eventually_exists_dual (hL s hs) (hL' hs) hσ (m s) H] with i hi
  choose! ψ hψ hψ' using hi
  exact ⟨H, ψ, fun s hs x hx => (hψ s hs x hx).trans (hm s hs x hx),
    fun s hs t ht v hv u hu hst hvu => hψ' s hs u (hL' ht hu) (hm' s hs t ht v hv u hu hst hvu)⟩

end

section Rename

variable {V W N : Type*} [DecidableEq V] [DecidableEq W] [AddCommGroup N] [Module ℝ N] {n : V → W}
  {r : W → N} {L : Chain V} {c : V → ℝ}

theorem support_subset (L : Chain V) : ∀ s ∈ L.support, s ⊆ L.support.biUnion id :=
  fun _ hs => subset_biUnion_of_mem id hs

/-- The walls of a fan whose rays have other names. -/
theorem IsWall.exists_of_mapDomain (hn : Set.InjOn n (L.support.biUnion id)) {s s' : Finset W}
    {v v' : W} (h : IsWall (L.mapDomain (image n)) s s' v v') :
    ∃ u u' y y', IsWall L u u' y y' ∧ s = u.image n ∧ s' = u'.image n ∧ v = n y ∧ v' = n y' := by
  have hL := support_subset L
  obtain ⟨u, hu, rfl⟩ := mem_image.1 (support_mapDomain hn hL ▸ h.mem_left)
  obtain ⟨u', hu', rfl⟩ := mem_image.1 (support_mapDomain hn hL ▸ h.mem_right)
  obtain ⟨y, hy, rfl⟩ := mem_image.1 h.left
  obtain ⟨y', hy', rfl⟩ := mem_image.1 h.right
  refine ⟨u, u', y, y', ⟨hu, hu', hy, hy', ?_, fun hyy' => h.ne (hyy' ▸ rfl)⟩, rfl, rfl, rfl, rfl⟩
  have he := h.erase_eq
  rw [← image_erase_of_injOn (hn.mono (coe_subset.2 (hL u hu))) hy,
    ← image_erase_of_injOn (hn.mono (coe_subset.2 (hL u' hu'))) hy'] at he
  exact image_injOn_powerset_of_injOn hn (mem_powerset.2 ((erase_subset _ _).trans (hL u hu)))
    (mem_powerset.2 ((erase_subset _ _).trans (hL u' hu'))) he

/-- A fan whose rays have other names and lengths. -/
theorem IsFan.rename (hn : Set.InjOn n (L.support.biUnion id)) (hc : ∀ v, 0 < c v)
    (h : IsFan (fun v => c v • r (n v)) L) : IsFan r (L.mapDomain (image n)) := by
  have hL := support_subset L
  have hn' (s : Finset V) (hs : s ∈ L.support) : Set.InjOn n s := hn.mono (coe_subset.2 (hL s hs))
  refine ⟨by rw [bd_mapDomain hn', h.bd_eq_zero, Finsupp.mapDomain_zero], fun s hs => ?_,
    fun s hs => ?_, fun s hs s' hs' v hv v' hv' he hne => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 (support_mapDomain hn hL ▸ hs)
    rw [card_image_of_injOn (hn' u hu), h.card_eq u hu]
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 (support_mapDomain hn hL ▸ hs)
    refine linearIndependent_iff_weights.2 fun d hd => ?_
    rw [sum_image (hn' u hu)] at hd
    have := (linearIndependent_iff_weights (r := fun v => c v • r (n v))).1
      (h.linearIndependent u hu) (fun x => d (n x) / c x)
      (by simpa only [smul_smul, div_mul_cancel₀ _ (hc _).ne'] using hd)
    exact forall_mem_image.2 fun x hx => (div_eq_zero_iff.1 (this x hx)).resolve_right (hc x).ne'
  · obtain ⟨u, u', y, y', hw, rfl, rfl, rfl, rfl⟩ :=
      IsWall.exists_of_mapDomain hn ⟨hs, hs', hv, hv', he, hne⟩
    obtain ⟨φ, h₀, hφ, hφ'⟩ := h.opposite u hw.mem_left u' hw.mem_right y hw.left y' hw.right
      hw.erase_eq hw.ne
    simp only [map_smul, smul_eq_mul, mul_eq_zero, (hc _).ne', false_or, mul_pos_iff_of_pos_left,
      hc, mul_neg_iff, (hc _).not_gt, false_and, or_false, true_and] at h₀ hφ hφ'
    rw [← image_erase_of_injOn (hn' u hw.mem_left) hw.left]
    exact ⟨φ, forall_mem_image.2 h₀, hφ, hφ'⟩

theorem IsRegular.rename [Nonempty V] (hn : Set.InjOn n (L.support.biUnion id)) (hc : ∀ v, 0 < c v)
    (h : IsRegular (fun v => c v • r (n v)) L) : IsRegular r (L.mapDomain (image n)) := by
  have hL := support_subset L
  obtain ⟨H, m, hm, hm'⟩ := h
  set p := Function.invFunOn n (L.support.biUnion id) with hp
  have hpn : ∀ x ∈ L.support.biUnion id, p (n x) = x := hn.leftInvOn_invFunOn
  have hps {u : Finset V} (hu : u ∈ L.support) : (u.image n).image p = u := by
    rw [image_image, image_congr (g := id), image_id]
    exact fun x hx => hpn x (hL u hu hx)
  refine ⟨fun y => H (p y) / c (p y), fun s => m (s.image p), fun s hs x hx => ?_,
    fun s hs s' hs' v hv v' hv' he hne => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 (support_mapDomain hn hL ▸ hs)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have := hm u hu y hy
    rw [map_smul, smul_eq_mul] at this
    beta_reduce
    rw [hps hu, hpn y (hL u hu hy), eq_div_iff (hc y).ne', ← this, mul_comm]
  · obtain ⟨u, u', y, y', hw, rfl, rfl, rfl, rfl⟩ :=
      IsWall.exists_of_mapDomain hn ⟨hs, hs', hv, hv', he, hne⟩
    have := hm' u hw.mem_left u' hw.mem_right y hw.left y' hw.right hw.erase_eq hw.ne
    rw [map_smul, smul_eq_mul] at this
    beta_reduce
    rwa [hps hw.mem_left, hpn y' (hL u' hw.mem_right hw.right), lt_div_iff₀ (hc y'), mul_comm]

end Rename

section Regularizable

universe u

variable {E : Type u} {N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]

/-- The fan becomes regular after `k` starrings, at any points near given ones. -/
def Regularizable (r : E →ᵃ[ℝ] N) : ℕ → Chain E → Prop
  | 0, L => IsFan r L ∧ IsRegular r L
  | k + 1, L => IsFan r L ∧ ∃ (e : Finset E) (α : E → ℝ), e.Nonempty ∧ (∃ s ∈ L.support, e ⊆ s) ∧
      (∀ x ∈ e, 0 < α x) ∧ ∀ t₀, (∀ s ∈ L.support, t₀ ∉ s) →
        (∃ c : ℝ, 0 < c ∧ r t₀ = c • ∑ x ∈ e, α x • r x) →
          ∀ᶠ t in 𝓝 t₀, Regularizable r k (starAt e t L)

variable {V : Type*} [DecidableEq V]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A new vertex keeps its distance to the old ones. -/
theorem eventually_injOn_update' {L : Chain V} {n : V → E}
    (hn : Set.InjOn n (L.support.biUnion id)) {t : V} (ht : ∀ s ∈ L.support, t ∉ s) {t₀ : E}
    (ht₀ : ∀ s ∈ (L.mapDomain (image n)).support, t₀ ∉ s) :
    ∀ᶠ t' in 𝓝 t₀,
      Set.InjOn (Function.update n t t') (insert t (L.support.biUnion id) : Finset V) := by
  have ht' : t ∉ (L.support.biUnion id : Set V) := by simpa using ht
  have h₀ : t₀ ∉ ((L.support.biUnion id).image n : Set E) := by
    intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 h)
    obtain ⟨s, hs, hx⟩ := mem_biUnion.1 hx
    exact ht₀ (s.image n) (support_mapDomain hn (support_subset L) ▸ mem_image_of_mem _ hs)
      (mem_image_of_mem n hx)
  filter_upwards [((L.support.biUnion id).image n).finite_toSet.isClosed.isOpen_compl.mem_nhds h₀]
    with t' h
  have heq : Set.EqOn (Function.update n t t') n (L.support.biUnion id) := fun x hx =>
    Function.update_of_ne (ne_of_mem_of_not_mem hx ht') _ _
  rw [coe_insert, Set.injOn_insert ht']
  refine ⟨hn.congr heq.symm, ?_⟩
  rwa [Function.update_self, heq.image_eq, ← coe_image]

theorem IsRegularizable.eventually {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [Nonempty V] {r : E →ᵃ[ℝ] N} {k : ℕ} {ι : Type u} {l : Filter ι}
    {ρ : V → N} {L : Chain V} {n : ι → V → E} {c : ι → V → ℝ} (h : IsRegularizable k ρ L)
    (hc : ∀ᶠ i in l, ∀ v, 0 < c i v)
    (hρ : ∀ v ∈ L.support.biUnion id, Tendsto (fun i => c i v • r (n i v)) l (𝓝 (ρ v)))
    (hn : ∀ᶠ i in l, Set.InjOn (n i) (L.support.biUnion id)) :
    ∀ᶠ i in l, Regularizable r k (L.mapDomain (image (n i))) := by
  induction k generalizing ι ρ L with
  | zero =>
    filter_upwards [hc, hn, h.1.eventually hρ, h.2.eventually h.1.linearIndependent hρ]
      with i hc hn h₁ h₂ using ⟨h₁.rename hn hc, h₂.rename hn hc⟩
  | succ k ih =>
    obtain ⟨hL, e, α, t, he, ⟨s, hs, hes⟩, hα, ht, h⟩ := h
    let q (i : ι) : N := ∑ x ∈ e, (α x * c i x) • r (n i x)
    let l' : Filter (ι × E × ℝ) := l.bind fun i => ⨆ (t₀ : E) (d : ℝ)
      (_ : (∀ s ∈ (L.mapDomain (image (n i))).support, t₀ ∉ s) ∧ 0 < d ∧ r t₀ = d • q i),
      (𝓝 t₀).map fun t' => (i, t', d)
    have hl' {p : ι × E × ℝ → Prop} : (∀ᶠ j in l', p j) ↔ ∀ᶠ i in l, ∀ t₀ d,
        (∀ s ∈ (L.mapDomain (image (n i))).support, t₀ ∉ s) ∧ 0 < d ∧ r t₀ = d • q i →
          ∀ᶠ t' in 𝓝 t₀, p (i, t', d) := by
      simp only [l', eventually_bind, eventually_iSup, eventually_map]
    have hsub : ∀ v ∈ (starAt e t L).support.biUnion id,
        v ∈ insert t (L.support.biUnion id) := by
      intro v hv
      obtain ⟨s, hs, hv⟩ := mem_biUnion.1 hv
      rcases mem_support_starAt ht hs with ⟨hs, -⟩ | ⟨u, hu, -, x, -, rfl⟩
      · exact mem_insert_of_mem (mem_biUnion.2 ⟨s, hs, hv⟩)
      · exact insert_subset_insert t ((erase_subset x u).trans (support_subset L u hu)) hv
    have hc' : ∀ᶠ j in l', ∀ v, 0 < Function.update (c j.1) t j.2.2⁻¹ v := by
      rw [hl']
      filter_upwards [hc] with i hi t₀ d hd
      refine .of_forall fun t' v => ?_
      rcases eq_or_ne v t with rfl | hv
      · simpa using hd.2.1
      · simpa [hv] using hi v
    have hn' : ∀ᶠ j in l', Set.InjOn (Function.update (n j.1) t j.2.1)
        ((starAt e t L).support.biUnion id) := by
      rw [hl']
      filter_upwards [hn] with i hi t₀ d hd
      filter_upwards [eventually_injOn_update' hi ht hd.1] with t' ht' using ht'.mono hsub
    have hρ' : ∀ v ∈ (starAt e t L).support.biUnion id,
        Tendsto (fun j => Function.update (c j.1) t j.2.2⁻¹ v •
          r (Function.update (n j.1) t j.2.1 v)) l'
          (𝓝 (Function.update ρ t (∑ x ∈ e, α x • ρ x) v)) := by
      intro v hv
      rcases eq_or_ne v t with rfl | hvt
      · have hq : Tendsto q l (𝓝 (∑ x ∈ e, α x • ρ x)) := by
          simp only [q, mul_smul]
          exact tendsto_finsetSum _ fun x hx =>
            (hρ x (mem_biUnion.2 ⟨s, hs, hes hx⟩)).const_smul (α x)
        simp only [Function.update_self]
        refine (nhds_basis_opens _).tendsto_right_iff.2 fun U hU => hl'.2 ?_
        filter_upwards [hq (hU.2.mem_nhds hU.1)] with i hi t₀ d hd
        have hcont : Continuous fun t' => d⁻¹ • r t' :=
          r.continuous_of_finiteDimensional.const_smul _
        refine hcont.continuousAt.eventually_mem (hU.2.mem_nhds ?_)
        rwa [hd.2.2, inv_smul_smul₀ hd.2.1.ne']
      · simp only [Function.update_of_ne hvt]
        refine (hρ v ((mem_insert.1 (hsub v hv)).resolve_left hvt)).comp
          (g := fun i => c i v • r (n i v)) (f := Prod.fst) ?_
        exact fun S hS => hl'.2 (by
          filter_upwards [hS] with i hi t₀ d _ using .of_forall fun _ => hi)
    have key := hl'.1 (ih h hc' hρ' hn')
    filter_upwards [hc, hn, hL.eventually hρ, key] with i hc hn hF key
    have hsP := support_subset L s hs
    obtain ⟨β, hβ⟩ : ∃ β : E → ℝ, ∀ x ∈ e, β (n i x) = α x * c i x := by
      refine ⟨(fun x => α x * c i x) ∘ Function.invFunOn (n i) (L.support.biUnion id),
        fun x hx => ?_⟩
      rw [Function.comp_apply, hn.leftInvOn_invFunOn (hsP (hes hx))]
    refine ⟨hF.rename hn hc, e.image (n i), β, he.image _,
      ⟨s.image (n i), support_mapDomain hn (support_subset L) ▸ mem_image_of_mem _ hs,
        image_subset_image hes⟩, forall_mem_image.2 fun x hx => ?_, ?_⟩
    · exact hβ x hx ▸ mul_pos (hα x hx) (hc x)
    · rintro t₀ ht₀ ⟨d, hd, hrt⟩
      rw [sum_image (hn.mono (coe_subset.2 (hes.trans hsP))),
        sum_congr rfl fun x hx => by rw [hβ x hx]] at hrt
      filter_upwards [key t₀ d ⟨ht₀, hd, hrt⟩, eventually_injOn_update' hn ht ht₀] with t' h₁ h₂
      have hu {s : Finset V} (hs : s ∈ L.support) {x : V} (hx : x ∈ s) :
          Function.update (n i) t t' x = n i x :=
        Function.update_of_ne (ne_of_mem_of_not_mem hx (ht s hs)) _ _
      have := starAt_mapDomain h₂ (support_subset L) (hes.trans hsP) (by simpa using ht)
      rwa [← this, image_congr fun x hx => hu hs (hes hx), Function.update_self,
        Finsupp.mapDomain_congr fun s hs => image_congr fun x hx => hu hs hx] at h₁

/-- Every fan becomes regular after finitely many starrings of edges. -/
theorem exists_regularizable {r : E →ᵃ[ℝ] N} {L : Chain E} (h : IsFan r L) :
    ∃ k, Regularizable r k L := by
  let e := (Module.finBasis ℝ N).equivFun
  let _ : NormedAddCommGroup N := .induced N _ e e.injective
  let _ : NormedSpace ℝ N := .induced ℝ N _ e
  have h' : IsFan (Sum.elim r fun _ : ℕ => (0 : N)) (L.mapDomain (image Sum.inl)) :=
    IsFan.rename (c := 1) Sum.inl_injective.injOn (fun _ => one_pos) (by simpa using h)
  obtain ⟨k, hk⟩ := h'.exists_isRegularizable
  have hL : (L.mapDomain (image Sum.inl)).mapDomain
      (image (Sum.elim id fun _ : ℕ => (0 : E))) = L := by
    rw [← Finsupp.mapDomain_comp]
    exact (Finsupp.mapDomain_congr fun s _ => by simp [image_image, Function.comp_def]).trans
      Finsupp.mapDomain_id
  have hv : ∀ v ∈ (L.mapDomain (image (Sum.inl : E → E ⊕ ℕ))).support.biUnion id,
      ∃ x, v = Sum.inl x := by
    intro v hv
    obtain ⟨s, hs, hv⟩ := mem_biUnion.1 hv
    rw [support_mapDomain Sum.inl_injective.injOn (support_subset L)] at hs
    obtain ⟨u, -, rfl⟩ := mem_image.1 hs
    obtain ⟨x, -, rfl⟩ := mem_image.1 hv
    exact ⟨x, rfl⟩
  have := hk.eventually (l := pure PUnit.unit) (n := fun _ => Sum.elim id fun _ => 0) (c := 1)
    (r := r) (.of_forall fun _ _ => one_pos) (fun v h => ?_) (.of_forall fun _ v h v' h' hvv' => ?_)
  · exact ⟨k, hL ▸ eventually_pure.1 this⟩
  · obtain ⟨x, rfl⟩ := hv v h
    simp
  · obtain ⟨x, rfl⟩ := hv v h
    obtain ⟨y, rfl⟩ := hv v' h'
    exact congrArg _ hvv'

end Regularizable

end DefectTQFT.Linear
