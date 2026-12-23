/-
A pseudo-Anosov map keeps no curve and no hyperbolic loop up to homotopy.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.SmallSphere
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Thick
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Deck transformations which no power of a stretched map keeps

Lift the square of a map which stretches a pair by `c > 1` to the universal cover.  No positive
power of the lift carries a deck transformation without fixed cusp, other than the identity, to a
conjugate of it or of its inverse.  Such transformations exist on every surface other than the
spheres with at most two punctures, and those of essential curves are such.

* `Surface.exists_deck_forall_not_fixes`: a deck transformation without fixed cusp.
* `Surface.IsPuncturedSurface.exists_unkept_deck`: the cover, the lift and the deck
  transformations which are not kept.
* `IsQuotientCoveringMap.exists_forall_eq_conj_of_homotopy`: lifts of maps homotopic to the
  identity are inner on the deck group.
-/

open scoped MatrixGroups UpperHalfPlane unitInterval
open Filter Function Topology Set

/-- The powers of a lift lift the powers. -/
theorem Homeomorph.map_pow_apply {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    {p : X → S} {ψ : S ≃ₜ S} {Ψ : X ≃ₜ X} (hΨ : ∀ x, p (Ψ x) = ψ (p x))
    (k : ℕ) (x : X) : p ((Ψ ^ k) x) = (ψ ^ k) (p x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (hΨ _).trans (congrArg ψ ih)

/-- **Inner lifts.** A lift of a map homotopic to the identity conjugates the deck group by one
deck transformation. -/
theorem IsQuotientCoveringMap.exists_forall_eq_conj_of_homotopy {X S G : Type*}
    [TopologicalSpace X] [TopologicalSpace S] [Group G] [MulAction G X] [PreconnectedSpace X]
    [Nonempty X] {p : X → S} (hp : IsQuotientCoveringMap p G) (H : C(I × S, S))
    (h0 : ∀ y, H (0, y) = y) {Ψ : X → X} (hΨc : Continuous Ψ) {θ : G → G}
    (hΨ : ∀ x, p (Ψ x) = H (1, p x)) (hθ : ∀ γ x, Ψ (γ • x) = θ γ • Ψ x) :
    ∃ a : G, ∀ γ, θ γ = a * γ * a⁻¹ := by
  have hcov : IsCoveringMap p := hp.isCoveringMap
  have := hp.isCancelSMul
  let H' : C(I × X, S) := H.comp ⟨fun z => (z.1, p z.2),
    continuous_fst.prodMk (hcov.continuous.comp continuous_snd)⟩
  have H0 : ∀ x, H' (0, x) = p x := fun x => h0 (p x)
  let L := hcov.liftHomotopy H' (ContinuousMap.id X) H0
  have hL : ∀ z, p (L z) = H (z.1, p z.2) := fun z =>
    congrFun (hcov.liftHomotopy_lifts H' (ContinuousMap.id X) H0) z
  have hL0 : ∀ x, L (0, x) = x := hcov.liftHomotopy_zero H' (ContinuousMap.id X) H0
  have hequiv : ∀ (γ : G) t x, L (t, γ • x) = γ • L (t, x) := fun γ t x => congrFun
    (hcov.eq_of_comp_eq (g₁ := fun t => L (t, γ • x)) (g₂ := fun t => γ • L (t, x)) (by fun_prop)
      ((hp.toContinuousConstSMul.continuous_const_smul γ).comp (by fun_prop))
      (funext fun t => by simp only [Function.comp_apply, hL, hp.map_smul])
      0 (by simp only [hL0])) t
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.1
    ((hΨ x₀).trans (hL (1, x₀)).symm : p (Ψ x₀) = p (L (1, x₀)))
  replace ha : a • L (1, x₀) = Ψ x₀ := ha
  have hall : ∀ x, Ψ x = a • L (1, x) := congrFun (hcov.eq_of_comp_eq hΨc
    ((hp.toContinuousConstSMul.continuous_const_smul a).comp (by fun_prop))
    (funext fun x => by simp only [Function.comp_apply, hΨ, hp.map_smul, hL]) x₀ ha.symm)
  refine ⟨a, fun γ => eq_mul_inv_of_mul_eq ?_⟩
  have h := hθ γ x₀
  rw [hall, hall, hequiv, ← mul_smul, ← mul_smul] at h
  exact (IsCancelSMul.right_cancel _ _ _ h).symm

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- A hyperbolic matrix of a modular surface group. -/
theorem IsModularSurfaceGroup.exists_two_lt_trace {Γ : Subgroup SL(2, ℤ)}
    (h : IsModularSurfaceGroup Γ) : ∃ k ∈ Γ, 2 < |k 0 0 + k 1 1| := by
  let M : SL(2, ℤ) := ⟨!![2, 1; 1, 1], by simp [Matrix.det_fin_two_of]⟩
  obtain ⟨k, hk, -, hmem⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero h.finiteIndex.index_ne_zero M
  refine ⟨_, hmem, ?_⟩
  have key : ∀ k : ℕ, 2 ≤ (M ^ (k + 1)) 0 0 ∧ 1 ≤ (M ^ (k + 1)) 1 1 ∧
      1 ≤ (M ^ (k + 1)) 0 1 ∧ 1 ≤ (M ^ (k + 1)) 1 0 := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; simp [M]
    | succ k ih =>
      rw [pow_succ (n := k + 1), Matrix.SpecialLinearGroup.coe_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have e : M.1 0 0 = 2 ∧ M.1 0 1 = 1 ∧ M.1 1 0 = 1 ∧ M.1 1 1 = 1 := by simp [M]
      rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
      omega
  obtain ⟨h00, h11, -, -⟩ := key (k - 1)
  rw [Nat.sub_add_cancel hk] at h00 h11
  rw [abs_of_nonneg (by omega)]
  omega

/-- **A deck transformation without fixed cusp.** -/
theorem exists_deck_forall_not_fixes {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {p : X → S}
    (hp : IsQuotientCoveringMap p G) (hS : IsPuncturedSurface ι g n) (hn : 0 < n)
    (h3 : 3 ≤ 2 * g + n) (D : FlatCover G X)
    (hcusp : ∀ q, D.point q = none → ∀ K : Set S, IsCompact K →
      ∃ s > 0, ∀ k, ∀ z ∈ quarterDisc s, p (D.quarter q k z) ∉ K) :
    ∃ γ : G, ∀ q, D.point q = none → ¬ D.Fixes γ q := by
  obtain ⟨Γ, π, hπ, -, -⟩ := exists_isModularUniformization hS hn h3
  obtain ⟨k, hk, hktr⟩ := hπ.isSurfaceGroup.exists_two_lt_trace
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨z₀, hz₀⟩ := hπ.surjective (p x₀)
  obtain ⟨Ψ, ⟨hΨ0, hΨ⟩, -⟩ := hπ.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨p, hp.isCoveringMap.continuous⟩ : C(X, S)) x₀ z₀ hz₀
  obtain ⟨Ψ', ⟨hΨ'0, hΨ'⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨π, hπ.isCoveringMap.continuous⟩ : C(ℍ, S)) z₀ x₀ hz₀.symm
  have hΨp : ∀ x, π (Ψ x) = p x := congrFun hΨ
  have hΨ'p : ∀ z, p (Ψ' z) = π z := congrFun hΨ'
  have hid : ∀ z, Ψ (Ψ' z) = z := congrFun (hπ.isCoveringMap.eq_of_comp_eq
    (Ψ.continuous.comp Ψ'.continuous) continuous_id
    (funext fun z => (hΨp _).trans (hΨ'p z)) z₀ (by simp [hΨ'0, hΨ0]))
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1
    ((hΨ'p (k • z₀)).trans ((hπ.map_smul hk z₀).trans hz₀) : p (Ψ' (k • z₀)) = p x₀)
  have hγk : ∀ x, Ψ (γ • x) = k • Ψ x := congrFun (hπ.isCoveringMap.eq_of_comp_eq
    (Ψ.continuous.comp (hp.toContinuousConstSMul.continuous_const_smul γ))
    ((continuous_modular_smul k).comp Ψ.continuous)
    (funext fun x => by simp only [Function.comp_apply, hΨp, hp.map_smul, hπ.map_smul hk])
    x₀ (by simp only [show γ • x₀ = Ψ' (k • z₀) from hγ, hid, hΨ0]))
  refine ⟨γ, fun q hq hfix => ?_⟩
  obtain ⟨K, hK, hmeet⟩ := hπ.exists_isCompact_meets
  obtain ⟨s, hs, hout⟩ := hcusp q hq K hK
  have hr : 0 < min (s / 2) (D.radius / 2) := lt_min (half_pos hs) (half_pos D.radius_pos)
  obtain ⟨L, hL, hLγ, hval⟩ := hfix.exists_line hr
    ((min_le_right _ _).trans_lt (half_lt_self D.radius_pos))
  obtain ⟨t, ht⟩ := hmeet k hktr (Ψ ∘ L) (Ψ.continuous.comp hL)
    fun t => by simp only [Function.comp_apply, hLγ, hγk]
  obtain ⟨j, z, hz, hnorm, e⟩ := hval t
  simp only [Function.comp_apply, hΨp, e] at ht
  exact hout j z ⟨hz.1, hz.2.1, hz.2.2.1,
    hnorm.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hs))⟩ ht

/-- The fundamental group of a closed surface of positive genus is not trivial. -/
theorem IsOfType.exists_ne_one_fundamentalGroup {T : Type} [TopologicalSpace T]
    (hT : IsOfType T g 0 0) (hg : 0 < g) (x : T) : ∃ u : FundamentalGroup T x, u ≠ 1 := by
  obtain ⟨e⟩ := hT.nonempty_homeomorph_standard
  obtain ⟨E⟩ := nonempty_fundamentalGroup_standard_mulEquiv_of_pos hg (e x)
  let e' : FundamentalGroup T x ≃* PresentedGroup {surfaceRelator g} :=
    (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).trans E
  let f : Fin g ⊕ Fin g → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  have hf : ∀ r ∈ ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift f r = 1 := by
    rintro r rfl
    simp [surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def]
  refine ⟨e'.symm (PresentedGroup.of (Sum.inl ⟨0, hg⟩)), fun h => ?_⟩
  have h1 := congrArg (fun u => PresentedGroup.toGroup hf (e' u)) h
  simp only [MulEquiv.apply_symm_apply, map_one, PresentedGroup.toGroup.of] at h1
  exact (by simp [f] : f (Sum.inl ⟨0, hg⟩) ≠ 1) h1

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- **Unkept deck transformations.** For the square of a map stretching a pair by `c > 1`, some
deck transformation, and each one of an essential curve, is carried by no positive power of a lift
to a conjugate of itself or of its inverse. -/
theorem IsPuncturedSurface.exists_unkept_deck (hS : IsPuncturedSurface ι g n)
    {F : TransverseMeasuredFoliations ι} {φ : S ≃ₜ S} {c : ℝ} (hc : 1 < c)
    (hφ : F.IsStretchedBy φ c) :
    ∃ (X : Type) (_ : TopologicalSpace X) (G : Type) (_ : Group G) (_ : MulAction G X)
      (p : X → S), IsQuotientCoveringMap p G ∧ PreconnectedSpace X ∧ Nonempty X ∧
      ∃ (Φ : X ≃ₜ X) (θ : MulAut G), (∀ x, p (Φ x) = (φ * φ) (p x)) ∧
        (∀ (k : ℕ) (γ : G) x, (Φ ^ k) (γ • x) = (θ ^ k) γ • (Φ ^ k) x) ∧
        ∃ Q : Set G, Q.Nonempty ∧ (∀ v, deckSet G p v ⊆ Q) ∧
          ∀ γ ∈ Q, ∀ k : ℕ, 1 ≤ k → ∀ a,
            ¬ ((θ ^ k) γ = a * γ * a⁻¹ ∨ (θ ^ k) γ = a * γ⁻¹ * a⁻¹) := by
  by_cases hsmall : g = 0 ∧ n ≤ 2
  · obtain ⟨rfl, hn⟩ := hsmall
    exact absurd hφ (IsPuncturedSurface.not_isStretchedBy_of_sphere hn hS hc)
  have h3 : 0 < n → 3 ≤ 2 * g + n := fun hn => by omega
  obtain ⟨X, tX, G, gG, act, p, hp, hsc, hlpc, ht2, htf, D, Φ, θ, hΦ, hst, hst', hns, hns', hnl,
    hnl', hpunct, hcusp⟩ := hS.exists_flatCover_stretch_of_ne_plane (by omega) hc hφ
  have := hp.toContinuousConstSMul
  have : Nonempty X := PathConnectedSpace.nonempty
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have P : D.IsIrreducible := ⟨hns, hnl, FlatCover.isMinimal_of_noSaddle hns hnl, hns', hnl',
    FlatCover.isMinimal_of_noSaddle hns' hnl'⟩
  refine ⟨X, tX, G, gG, act, p, hp, inferInstance, inferInstance, Φ, θ, hΦ,
    fun k => (hst.pow k).1, {γ | γ ≠ 1 ∧ ∀ q, D.point q = none → ¬ D.Fixes γ q}, ?_,
    fun v γ hγ => ⟨fun e => ?_, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hS0 : IsOfType S g 0 0 := hS.isOfType
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      obtain ⟨u, hu⟩ := hS0.exists_ne_one_fundamentalGroup (by omega) (p x₀)
      let E := hp.fundamentalGroupEquiv (x := p x₀) ⟨x₀, rfl⟩
      refine ⟨(E u).unop, fun h => hu (E.injective ((MulOpposite.unop_injective h).trans
        (map_one E).symm)), fun q hq => ?_⟩
      have := hS0.compactSpace
      obtain ⟨s, hs, hout⟩ := hcusp q hq univ isCompact_univ
      exact absurd (mem_univ _) (hout 0 ((s / 2 : ℝ) : ℂ) (ofReal_mem_quarterDisc
        ⟨half_pos hs, half_lt_self hs⟩))
    · obtain ⟨γ, hγ⟩ := exists_deck_forall_not_fixes hp hS hn (h3 hn) D hcusp
      obtain ⟨y, hy⟩ := (Set.ncard_pos hS.2.2.1).1 (hS.2.2.2.symm ▸ hn)
      obtain ⟨q, hq, -⟩ := hpunct y hy
      exact ⟨γ, fun e => hγ q hq ⟨0, fun k z _ => by simp [e]⟩, hγ⟩
  · exact not_isOfFinOrder_of_mem_deckSet hp hS hγ (e ▸ IsOfFinOrder.one)
  · intro q hq
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hS0 : IsOfType S g 0 0 := hS.isOfType
      have := hS0.compactSpace
      obtain ⟨s, hs, hout⟩ := hcusp q hq univ isCompact_univ
      exact absurd (mem_univ _) (hout 0 ((s / 2 : ℝ) : ℂ) (ofReal_mem_quarterDisc
        ⟨half_pos hs, half_lt_self hs⟩))
    · exact not_fixes_of_mem_deckSet hp hS (h3 hn) (hcusp q hq) hγ
  · rintro γ ⟨hγ, hfix⟩ k hk a hkept
    have hst'' : D.IsStretch (Φ ^ k).symm (θ ^ k : MulAut G).symm ((c ^ 2) ^ k)⁻¹ := by
      have h := hst'.pow k
      rw [inv_pow] at h
      convert h using 1
      · exact (inv_pow Φ k).symm
      · exact (inv_pow (θ : MulAut G) k).symm
    exact hγ (FlatCover.eq_one_of_conj P (fun δ hδ => not_isOfFinOrder_of_isMulTorsionFree hδ)
      (hst.pow k) hst'' (one_lt_pow₀ (one_lt_pow₀ hc two_ne_zero) (by omega)) hfix a hkept)

end Surface
