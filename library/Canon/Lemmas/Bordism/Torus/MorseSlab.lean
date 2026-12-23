/-
Morse functions with quadratic normal forms on a compact slab of a submanifold.
-/
import Canon.Lemmas.Bordism.Torus.MorseNormalForm
import Canon.Lemmas.Bordism.Torus.MorsePerturb

/-!
# Morse slabs

Let `M` be a submanifold of a finite-dimensional real normed space, `t` a smooth function on the
space and `K` a compact subset of `M` in which `t` has no critical point on `M` outside the open
set `O`.  Then `t` can be changed inside `O`, by as little as wished, so that its critical points
on `M` in `K` are finitely many points of `O`, have distinct values avoiding a given finite set,
and near each of them `M` is a graph in whose coordinates the function is a constant plus a sum
of signed squares.

## Main results

* `HigherBord.exists_morse_slab`: this modification.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Set E}

omit [FiniteDimensional ℝ E] in
/-- The chart and the formula of a quadratic normal form persist under a change of the function
away from the point. -/
theorem GraphChart.exists_normalForm_congr {p : E} (C : GraphChart n M p) {f f' : E → ℝ}
    {w : Fin n → ℝ} (hw : ∀ u ∈ ball 0 C.radius, f (C.param u) = f p + ∑ i, w i * u i ^ 2)
    {Z : Set E} (hZ : IsClosed Z) (hp : p ∉ Z) (heq : ∀ x ∉ Z, f' x = f x) :
    ∃ C' : GraphChart n M p,
      ∀ u ∈ ball 0 C'.radius, f' (C'.param u) = f' p + ∑ i, w i * u i ^ 2 := by
  have hev : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      u ∈ ball 0 C.radius ∧ C.param u ∈ Zᶜ :=
    Eventually.and (isOpen_ball.mem_nhds (mem_ball_self C.radius_pos))
      ((C.contDiff_param.continuous.tendsto' 0 p C.param_zero).eventually_mem
        (hZ.isOpen_compl.mem_nhds hp))
  obtain ⟨r, hr, hsub⟩ := eventually_nhds_iff_ball.1 hev
  refine ⟨C.restrict (min r C.radius) (lt_min hr C.radius_pos) (min_le_right _ _) Zᶜ
    hZ.isOpen_compl (image_subset_iff.2 fun u hu =>
      (hsub u (ball_subset_ball (min_le_left _ _) hu)).2), fun u hu => ?_⟩
  obtain ⟨hur, huZ⟩ := hsub u (ball_subset_ball (min_le_left _ _) hu)
  show f' (C.param u) = _
  rw [heq _ huZ, heq p hp, hw u hur]

/-- **Morse slabs.**  A smooth function `t` with no critical point on the submanifold `M` in the
compact set `K` outside the open set `O` is changed inside `O`, by less than a given `ε`, so that
its critical points on `M` in `K` are finitely many points of `O` with distinct values outside a
given finite set, at each of which it is, in a graph chart, a constant plus a sum of signed
squares. -/
theorem exists_morse_slab (hM : IsSubmanifold n M) {t : E → ℝ} (ht : ContDiff ℝ ∞ t) {K : Set E}
    (hK : IsCompact K) (hKM : K ⊆ M) {O : Set E} (hO : IsOpen O)
    (hreg : ∀ x ∈ K, x ∉ O → ∃ v ∈ tangentSpace M x, fderiv ℝ t x v ≠ 0) {F : Set ℝ}
    (hF : F.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ t' : E → ℝ, ContDiff ℝ ∞ t' ∧ (∀ x ∉ O, t' x = t x) ∧ (∀ x, |t' x - t x| ≤ ε) ∧
      ∃ S : Finset E, (S : Set E) ⊆ K ∩ O ∧ Set.InjOn t' S ∧ (∀ p ∈ S, t' p ∉ F) ∧
        (∀ x ∈ K, x ∉ S → ∃ v ∈ tangentSpace M x, fderiv ℝ t' x v ≠ 0) ∧
        ∀ p ∈ S, ∃ (C : GraphChart n M p) (w : Fin n → ℝ), (∀ i, w i = 1 ∨ w i = -1) ∧
          ∀ u ∈ ball 0 C.radius, t' (C.param u) = t' p + ∑ i, w i * u i ^ 2 := by
  classical
  obtain ⟨f₀, hf₀, hf₀O, hf₀ε, hf₀K⟩ :=
    exists_nondegenerate_perturbation hM ht hK hKM hO hreg (half_pos hε)
  -- the critical points form a finite set
  set crit := {x ∈ K | ∀ v ∈ tangentSpace M x, fderiv ℝ f₀ x v = 0} with hcritdef
  have hmorse : ∀ p ∈ crit, p ∈ O ∧ ∃ C : GraphChart n M p, fderiv ℝ (f₀ ∘ C.param) 0 = 0 ∧
      Injective (fderiv ℝ (fderiv ℝ (f₀ ∘ C.param)) 0) := fun p hp =>
    (hf₀K p hp.1).resolve_left fun ⟨v, hv, hne⟩ => hne (hp.2 v hv)
  have hfin : crit.Finite := by
    obtain ⟨T, hT⟩ :=
      (isCompact_setOf_forall_tangent_fderiv_eq_zero hM hf₀ hK hKM).elim_nhds_subcover'
      (fun p hp => {x | x ∈ M → x ≠ p → ∃ v ∈ tangentSpace M x, fderiv ℝ f₀ x v ≠ 0})
      (fun p hp => (hmorse p hp).2.elim fun C hC =>
        C.eventually_tangent_fderiv_ne_zero hf₀ hC.1 hC.2)
    refine (T.finite_toSet.image Subtype.val).subset fun x hx => ?_
    have h := hT hx
    simp only [mem_iUnion, mem_ofPred_eq] at h
    obtain ⟨q, hqT, hq⟩ := h
    refine ⟨q, hqT, ?_⟩
    by_contra hne
    obtain ⟨v, hv, hv'⟩ := hq (hKM hx.1) (Ne.symm hne)
    exact hv' (hx.2 v hv)
  obtain ⟨S, hS⟩ : ∃ S : Finset E, (S : Set E) = crit := ⟨hfin.toFinset, hfin.coe_toFinset⟩
  have hmem : ∀ {p}, p ∈ S → p ∈ crit := fun {p} hp => hS ▸ (Finset.mem_coe.2 hp)
  set e : ℝ := ε / (2 * (S.card + 1)) with he
  have he0 : 0 < e := by positivity
  -- one point after the other
  have key : ∀ T ⊆ S, ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∉ O, f x = t x) ∧
      (∀ x, |f x - t x| ≤ ε / 2 + T.card * e) ∧
      (∀ x ∈ K, x ∉ S → ∃ v ∈ tangentSpace M x, fderiv ℝ f x v ≠ 0) ∧
      (∀ p ∈ S, p ∉ T → ∃ C : GraphChart n M p, fderiv ℝ (f ∘ C.param) 0 = 0 ∧
        Injective (fderiv ℝ (fderiv ℝ (f ∘ C.param)) 0)) ∧
      (∀ p ∈ T, f p ∉ F ∧ ∃ (C : GraphChart n M p) (w : Fin n → ℝ),
        (∀ i, w i = 1 ∨ w i = -1) ∧
          ∀ u ∈ ball 0 C.radius, f (C.param u) = f p + ∑ i, w i * u i ^ 2) ∧
      Set.InjOn f T := by
    intro T
    induction T using Finset.induction with
    | empty =>
      refine fun _ => ⟨f₀, hf₀, hf₀O, by simpa using hf₀ε, fun x hxK hxS => ?_,
        fun p hp _ => (hmorse p (hmem hp)).2, by simp, by simp⟩
      by_contra hcon
      push Not at hcon
      exact hxS (Finset.mem_coe.1 (hS.symm ▸ (⟨hxK, hcon⟩ : x ∈ crit)))
    | insert p T hpT ih =>
      intro hTS
      obtain ⟨f, hf, hfO, hfε, hfreg, hfmorse, hfnorm, hfinj⟩ :=
        ih ((Finset.subset_insert p T).trans hTS)
      have hpS : p ∈ S := hTS (Finset.mem_insert_self p T)
      obtain ⟨C, hC₁, hC₂⟩ := hfmorse p hpS hpT
      obtain ⟨f', Z, hf', hZ, hZN, heq, hf'ε, hf'p, hf'reg, C', w, hw, hC'⟩ :=
        C.exists_normalForm hf hC₁ hC₂ (N := O \ ((S.erase p : Finset E) : Set E))
          (hO.sdiff (Finset.finite_toSet _).isClosed) ⟨(hmorse p (hmem hpS)).1, by simp⟩
          (F := F ∪ f '' T) (hF.union (T.finite_toSet.image f)) he0
      have hnear : ∀ {x}, x ∉ Z → f' =ᶠ[𝓝 x] f := fun hx =>
        eventually_of_mem (hZ.isOpen_compl.mem_nhds hx) heq
      have hother : ∀ {q}, q ∈ S → q ≠ p → q ∉ Z := fun hq hqp hqZ =>
        (hZN hqZ).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hqp, hq⟩))
      have hTp : ∀ q ∈ T, f' q = f q ∧ q ∉ Z ∧ q ≠ p := fun q hq => by
        have hqp : q ≠ p := fun h => hpT (h ▸ hq)
        have hqZ := hother (hTS (Finset.mem_insert_of_mem hq)) hqp
        exact ⟨heq q hqZ, hqZ, hqp⟩
      refine ⟨f', hf', fun x hx => (heq x fun h => hx (hZN h).1).trans (hfO x hx), fun x => ?_,
        fun x hxK hxS => ?_, fun q hq hqT => ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hpT]
        push_cast
        have h₁ := hfε x
        have h₂ := hf'ε x
        have h₃ := abs_sub_le (f' x) (f x) (t x)
        linarith
      · by_cases hxZ : x ∈ Z
        · exact hf'reg x ⟨hKM hxK, hxZ⟩ fun h => hxS (h ▸ hpS)
        · obtain ⟨v, hv, hne⟩ := hfreg x hxK hxS
          exact ⟨v, hv, by rwa [(hnear hxZ).fderiv_eq]⟩
      · rw [Finset.mem_insert, not_or] at hqT
        obtain ⟨Cq, hq₁, hq₂⟩ := hfmorse q hq hqT.2
        have hev : f' ∘ Cq.param =ᶠ[𝓝 0] f ∘ Cq.param :=
          (hnear (hother hq hqT.1)).comp_tendsto
            (Cq.contDiff_param.continuous.tendsto' 0 q Cq.param_zero)
        exact ⟨Cq, hev.fderiv_eq.trans hq₁, by rw [hev.fderiv.fderiv_eq]; exact hq₂⟩
      · intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hqT
        · exact ⟨fun h => hf'p (Or.inl h), C', w, hw, hC'⟩
        · obtain ⟨heqq, hqZ, -⟩ := hTp q hqT
          obtain ⟨hqF, Cq, wq, hwq, hCq⟩ := hfnorm q hqT
          obtain ⟨Cq', hCq'⟩ := Cq.exists_normalForm_congr hCq hZ hqZ heq
          exact ⟨heqq ▸ hqF, Cq', wq, hwq, hCq'⟩
      · rw [Finset.coe_insert]
        refine (Set.injOn_insert (fun h => hpT (Finset.mem_coe.1 h))).2 ⟨?_, ?_⟩
        · intro a ha b hb hab
          rw [(hTp a ha).1, (hTp b hb).1] at hab
          exact hfinj ha hb hab
        · rintro ⟨a, ha, hab⟩
          rw [(hTp a ha).1] at hab
          exact hf'p (Or.inr ⟨a, ha, hab⟩)
  obtain ⟨f, hf, hfO, hfε, hfreg, -, hfnorm, hfinj⟩ := key S Subset.rfl
  refine ⟨f, hf, hfO, fun x => (hfε x).trans ?_, S, fun p hp => ?_, hfinj,
    fun p hp => (hfnorm p hp).1, hfreg, fun p hp => (hfnorm p hp).2⟩
  · have h : (S.card : ℝ) * e ≤ (S.card + 1) * e := by nlinarith
    have h' : ((S.card : ℝ) + 1) * e = ε / 2 := by rw [he]; field_simp
    linarith
  · exact ⟨(hmem hp).1, (hmorse p (hmem hp)).1⟩

end HigherBord
