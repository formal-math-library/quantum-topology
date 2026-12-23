import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Moves of the ambient space over the parameters

The first `N` coordinates and the times are moved by `x ↦ x + change (x, s)`, an injective map
with injective derivative, smooth along the fibres and at a bounded distance from the identity.
This is a homeomorphism of the ambient space over the parameters, and its derivative is
injective.  When the change vanishes outside a compact set of times and parameters inside an
open set of those, the move keeps that open set.  Changes with Lipschitz constant one half give
moves.

## Main definitions

* `CobordismLow.Generic.Move`: the moves.
* `CobordismLow.Generic.Move.ofContracting`: the small ones.
* `CobordismLow.Generic.Move.homeo`, `CobordismLow.Generic.Move.tangentMap`.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology ContDiff NNReal

noncomputable section

namespace CobordismLow.Generic

/-- A change of the first `N` coordinates and the times, depending on the parameter, which moves
them injectively with injective derivative. -/
structure Move (n N : ℕ) (P : Type) [TopologicalSpace P] where
  /-- The change. -/
  change : ((Fin N → ℝ) × (Fin n → ℝ)) × P → (Fin N → ℝ) × (Fin n → ℝ)
  isSmoothAlongFibres : IsSmoothAlongFibres change univ
  injective : ∀ s, Function.Injective fun x => x + change (x, s)
  injective_fibreDeriv : ∀ q, Function.Injective fun v => v + fibreDeriv change q v
  bounded : ∃ C, ∀ q, ‖change q‖ ≤ C

namespace Move

variable {n N : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] (F : Move n N P)

/-- The change vanishes outside a set of times and parameters. -/
def SupportedIn (K : Set ((Fin n → ℝ) × P)) : Prop :=
  ∀ q, (q.1.2, q.2) ∉ K → F.change q = 0

/-- On a set of points the times are either kept, or lie before and after the move in a set of
times and parameters. -/
def KeepsTimes (M : Set (Canon.Bordism.Ambient n × P)) (K : Set ((Fin n → ℝ) × P)) : Prop :=
  ∀ p ∈ M, (F.change (projLinear n N p.1, p.2)).2 = 0 ∨
    ((p.1.2, p.2) ∈ K ∧ (p.1.2 + (F.change (projLinear n N p.1, p.2)).2, p.2) ∈ K)

/-- The change is continuous. -/
theorem continuous_change : Continuous F.change :=
  continuousOn_univ.1 F.isSmoothAlongFibres.continuousOn

/-- The moved point. -/
def apply (p : Canon.Bordism.Ambient n × P) : Canon.Bordism.Ambient n × P :=
  (p.1 + inclLinear n N (F.change (projLinear n N p.1, p.2)), p.2)

/-- The move in the first coordinates. -/
def chartMap (q : ((Fin N → ℝ) × (Fin n → ℝ)) × P) :
    (Fin N → ℝ) × (Fin n → ℝ) :=
  q.1 + F.change q

/-- The move commutes with the inclusion of the first coordinates. -/
theorem apply_inclPoint {l : ℕ} (F : Move n N (TopologicalSimplex l))
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :
    F.apply (inclPoint N q) = inclPoint N (F.chartMap q, q.2) := by
  rw [inclPoint_eq, inclPoint_eq]
  refine Prod.ext ?_ rfl
  simp [apply, chartMap, projLinear_inclLinear, map_add]

/-- The first coordinates and times of a moved point. -/
theorem projLinear_apply (p : Canon.Bordism.Ambient n × P) :
    projLinear n N (F.apply p).1 = F.chartMap (projLinear n N p.1, p.2) := by
  simp [apply, chartMap, projLinear_inclLinear, map_add]

/-- The times of a moved point. -/
theorem time_apply (p : Canon.Bordism.Ambient n × P) :
    (F.apply p).1.2 = p.1.2 + (F.change (projLinear n N p.1, p.2)).2 :=
  rfl

/-- The derivative of the move in the first coordinates. -/
theorem hasFDerivAt_chartMap (q : ((Fin N → ℝ) × (Fin n → ℝ)) × P) :
    HasFDerivAt (fun e => F.chartMap (e, q.2))
      (ContinuousLinearMap.id ℝ _ + fibreDeriv F.change q) q.1 :=
  (hasFDerivAt_id q.1).add
    ((F.isSmoothAlongFibres.1 q trivial).differentiableAt (by simp)).hasFDerivAt

/-- The move in the first coordinates is smooth along fibres. -/
theorem isSmoothAlongFibres_chartMap : IsSmoothAlongFibres F.chartMap univ :=
  (IsSmoothAlongFibres.of_contDiff contDiff_id).add F.isSmoothAlongFibres

/-- The derivative of the move in the first coordinates is invertible. -/
theorem exists_equiv_fibreDeriv_chartMap (q : ((Fin N → ℝ) × (Fin n → ℝ)) × P) :
    ∃ A : ((Fin N → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin N → ℝ) × (Fin n → ℝ),
      (A : _ →L[ℝ] _) = fibreDeriv F.chartMap q :=
  ⟨(LinearEquiv.ofInjectiveEndo
      (ContinuousLinearMap.id ℝ _ + fibreDeriv F.change q : _ →L[ℝ] _).toLinearMap
      (F.injective_fibreDeriv q)).toContinuousLinearEquiv, by
    rw [show fibreDeriv F.chartMap q = _ from (F.hasFDerivAt_chartMap q).fderiv]
    ext v <;> rfl⟩

/-- The move in the first coordinates is a homeomorphism over the parameters, with a smooth
inverse. -/
theorem exists_chartHomeo [Nonempty P] :
    ∃ G : OpenPartialHomeomorph (((Fin N → ℝ) × (Fin n → ℝ)) × P)
        (((Fin N → ℝ) × (Fin n → ℝ)) × P),
      G.source = univ ∧ G.target = univ ∧ (∀ q, G q = (F.chartMap q, q.2)) ∧
        IsSmoothAlongFibres (fun q => (G.symm q).1) G.target := by
  obtain ⟨G, hGs, hG, hG'⟩ :=
    F.isSmoothAlongFibres_chartMap.exists_openPartialHomeomorph_of_injOn isOpen_univ
      (fun q _ => F.exists_equiv_fibreDeriv_chartMap q)
      fun q _ q' _ h => by
        obtain ⟨x, s⟩ := q
        obtain ⟨x', s'⟩ := q'
        obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
        exact Prod.ext (F.injective s h₁) rfl
  refine ⟨G, hGs, eq_univ_of_forall fun y => ?_, hG, hG'⟩
  obtain ⟨C, hC⟩ := F.bounded
  let R := range fun x => F.chartMap (x, y.2)
  have hR : R = (fun z => (z, y.2)) ⁻¹' G.target := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have h := G.map_source (x := (x, y.2)) (hGs ▸ trivial)
      rwa [hG] at h
    · intro hz
      have h := G.right_inv hz
      rw [hG] at h
      have hs : (G.symm (z, y.2)).2 = y.2 := (congrArg Prod.snd h :)
      refine ⟨(G.symm (z, y.2)).1, ?_⟩
      show F.chartMap ((G.symm (z, y.2)).1, y.2) = z
      exact (congrArg F.chartMap (Prod.ext rfl hs.symm :
        (((G.symm (z, y.2)).1, y.2) : _ × P) = G.symm (z, y.2))).trans (congrArg Prod.fst h :)
  have hopen : IsOpen R := hR ▸ G.open_target.preimage (Continuous.prodMk_left y.2)
  have hc : Continuous fun x => F.chartMap (x, y.2) :=
    continuous_id.add (F.continuous_change.comp (Continuous.prodMk_left y.2))
  have hclosed : IsClosed R := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hcpt : IsCompact ((fun x => F.chartMap (x, y.2)) '' Metric.closedBall z (C + 1)) :=
      (isCompact_closedBall z (C + 1)).image hc
    refine image_subset_range _ _ (hcpt.isClosed.closure_subset
      (closure_mono ?_ ((Metric.isOpen_ball (x := z) (ε := 1)).inter_closure
        ⟨Metric.mem_ball_self one_pos, hz⟩)))
    rintro _ ⟨hw, x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [Metric.mem_closedBall]
    calc dist x z ≤ dist x (F.chartMap (x, y.2)) + dist (F.chartMap (x, y.2)) z :=
          dist_triangle _ _ _
      _ ≤ C + 1 := add_le_add (by simpa [chartMap, dist_eq_norm] using hC (x, y.2))
          (le_of_lt (Metric.mem_ball.1 hw))
  have hy : y.1 ∈ R :=
    (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, mem_range_self (0 : _ × _)⟩).symm ▸ mem_univ _
  rw [hR] at hy
  exact hy

/-- The first coordinates and times before the move. -/
def oldChart (q : ((Fin N → ℝ) × (Fin n → ℝ)) × P) :
    (Fin N → ℝ) × (Fin n → ℝ) :=
  haveI : Nonempty P := ⟨q.2⟩
  (F.exists_chartHomeo.choose.symm q).1

/-- The point before the move moves to the point. -/
theorem chartMap_oldChart (q : ((Fin N → ℝ) × (Fin n → ℝ)) × P) :
    F.chartMap (F.oldChart q, q.2) = q.1 := by
  have : Nonempty P := ⟨q.2⟩
  obtain ⟨-, ht, hG, -⟩ := F.exists_chartHomeo.choose_spec
  generalize hg : F.exists_chartHomeo.choose = G at ht hG
  have h : G (G.symm q) = q := G.right_inv (ht.symm ▸ mem_univ q)
  rw [hG] at h
  have hs : (G.symm q).2 = q.2 := (congrArg Prod.snd h :)
  have e : F.oldChart q = (G.symm q).1 := by rw [← hg]; rfl
  have e' : ((F.oldChart q, q.2) : _ × P) = G.symm q := Prod.ext e hs.symm
  rw [e']
  exact (congrArg Prod.fst h :)

/-- The move is injective at each parameter. -/
theorem chartMap_injective (s : P) :
    Function.Injective fun x => F.chartMap (x, s) :=
  F.injective s

/-- The move with the parameters is continuous. -/
theorem continuous_chartMap_prod : Continuous fun q => (F.chartMap q, q.2) :=
  (continuous_fst.add F.continuous_change).prodMk continuous_snd

/-- The move with the parameters is injective. -/
theorem injective_chartMap_prod : Function.Injective fun q => (F.chartMap q, q.2) := by
  rintro ⟨x, s⟩ ⟨x', s'⟩ h
  obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
  exact Prod.ext (F.injective s h₁) rfl

/-- The move with the parameters takes open sets to open sets. -/
theorem isOpenMap_chartMap_prod : IsOpenMap fun q => (F.chartMap q, q.2) := by
  intro O hO
  rcases isEmpty_or_nonempty P with hP | hP
  · exact isOpen_discrete _
  · obtain ⟨G, hGs, -, hG, -⟩ := F.exists_chartHomeo
    rw [show (fun q => (F.chartMap q, q.2)) = G from funext fun q => (hG q).symm]
    exact G.isOpen_image_of_subset_source hO (hGs ▸ subset_univ O)

/-- The point before the move depends continuously on the point. -/
theorem continuous_oldChart : Continuous F.oldChart := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact continuous_of_discreteTopology
  · obtain ⟨-, ht, -, -⟩ := F.exists_chartHomeo.choose_spec
    have h := F.exists_chartHomeo.choose.continuousOn_symm
    rw [ht, continuousOn_univ] at h
    exact continuous_fst.comp h

/-- The move as a homeomorphism. -/
def homeo : Canon.Bordism.Ambient n × P ≃ₜ Canon.Bordism.Ambient n × P where
  toFun := F.apply
  invFun y := (y.1 + inclLinear n N
    (F.oldChart (projLinear n N y.1, y.2) - projLinear n N y.1), y.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    have h : F.oldChart (projLinear n N (F.apply p).1, p.2) = projLinear n N p.1 :=
      F.chartMap_injective p.2 (by
        show F.chartMap (F.oldChart _, p.2) = _
        rw [F.chartMap_oldChart (projLinear n N (F.apply p).1, p.2), F.projLinear_apply])
    show (F.apply p).1 + inclLinear n N
      (F.oldChart (projLinear n N (F.apply p).1, p.2) - projLinear n N (F.apply p).1) = p.1
    rw [h]
    simp [apply, map_add, projLinear_inclLinear]
  right_inv y := by
    refine Prod.ext ?_ rfl
    have h := F.chartMap_oldChart (projLinear n N y.1, y.2)
    simp only [apply, map_add, projLinear_inclLinear, add_sub_cancel]
    simp only [chartMap] at h
    rw [add_assoc, ← map_add, sub_add_eq_add_sub, h, sub_self, map_zero, add_zero]
  continuous_toFun := by
    have := F.continuous_change
    show Continuous fun p : Canon.Bordism.Ambient n × P =>
      ((p.1 + inclLinear n N (F.change (projLinear n N p.1, p.2)), p.2) :
          Canon.Bordism.Ambient n × P)
    fun_prop
  continuous_invFun := by
    have := F.continuous_oldChart
    fun_prop

/-- A point whose time and parameter lie outside a support is fixed. -/
theorem apply_eq_self {K : Set ((Fin n → ℝ) × P)} (hK : F.SupportedIn K)
    {p : Canon.Bordism.Ambient n × P} (h : (p.1.2, p.2) ∉ K) : F.apply p = p := by
  refine Prod.ext ?_ rfl
  simp [apply, hK (projLinear n N p.1, p.2) h]

/-- A move without change of times outside a support keeps the times of every set. -/
theorem SupportedIn.keepsTimes {K : Set ((Fin n → ℝ) × P)} (hK : F.SupportedIn K)
    (M : Set (Canon.Bordism.Ambient n × P)) : F.KeepsTimes M K := fun p _ => by
  by_cases h : (p.1.2, p.2) ∈ K
  · refine Or.inr ⟨h, show ((F.apply p).1.2, p.2) ∈ K from by_contra fun h' => ?_⟩
    have e : F.apply p = p := F.homeo.injective (show F.homeo (F.apply p) = F.homeo p from
      F.apply_eq_self hK h')
    exact h' (by rw [e]; exact h)
  · exact Or.inl (by rw [hK (projLinear n N p.1, p.2) h]; rfl)

/-- The points over a set containing the support are moved among themselves, also in a closure. -/
theorem KeepsTimes.timeParam_apply_mem_iff {M : Set (Canon.Bordism.Ambient n × P)}
    {K B : Set ((Fin n → ℝ) × P)} (hM : F.KeepsTimes M K) (hK : IsClosed K) (hKB : K ⊆ B)
    {p : Canon.Bordism.Ambient n × P} (hp : p ∈ closure M) :
    ((F.apply p).1.2, p.2) ∈ B ↔ (p.1.2, p.2) ∈ B := by
  have hc : IsClosed {q : Canon.Bordism.Ambient n × P |
      (F.change (projLinear n N q.1, q.2)).2 = 0 ∨
        ((q.1.2, q.2) ∈ K ∧ (q.1.2 + (F.change (projLinear n N q.1, q.2)).2, q.2) ∈ K)} := by
    have := F.continuous_change
    exact (isClosed_eq (by fun_prop) continuous_const).union
      ((hK.preimage (by fun_prop)).inter (hK.preimage (by fun_prop)))
  rcases hc.closure_subset_iff.2 hM hp with h | ⟨h, h'⟩
  · rw [F.time_apply, h, add_zero]
  · exact iff_of_true (hKB h') (hKB h)

/-- The derivative of the move on ambient vectors. -/
def tangentMap (p : Canon.Bordism.Ambient n × P) :
    Canon.Bordism.Ambient n →L[ℝ] Canon.Bordism.Ambient n :=
  ContinuousLinearMap.id ℝ _ + (inclLinear n N).comp
    ((fibreDeriv F.change (projLinear n N p.1, p.2)).comp (projLinear n N))

/-- The derivative is injective on all ambient vectors. -/
theorem tangentMap_injective (p : Canon.Bordism.Ambient n × P) :
    Function.Injective (F.tangentMap p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : v + inclLinear n N
      (fibreDeriv F.change (projLinear n N p.1, p.2) (projLinear n N v)) = 0 := hv
  have h := congrArg (projLinear n N) hv'
  rw [map_add, projLinear_inclLinear, map_zero] at h
  have h0 : projLinear n N v = 0 :=
    F.injective_fibreDeriv (projLinear n N p.1, p.2) (by simpa using h)
  simpa [h0] using hv'

/-- The derivative commutes with the inclusion of the first coordinates. -/
theorem tangentMap_inclLinear {l : ℕ} (F : Move n N (TopologicalSimplex l))
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l)
    (v : (Fin N → ℝ) × (Fin n → ℝ)) :
    F.tangentMap (inclPoint N q) (inclLinear n N v) =
      inclLinear n N (v + fibreDeriv F.change q v) := by
  simp [tangentMap, inclPoint_eq, projLinear_inclLinear, map_add]

/-- The derivative is continuous in the point and the vector. -/
theorem continuous_tangentMap {X : Type*} [TopologicalSpace X] {g : X → Canon.Bordism.Ambient n × P}
    {v : X → Canon.Bordism.Ambient n} (hg : Continuous g) (hv : Continuous v) :
    Continuous fun x => F.tangentMap (g x) (v x) := by
  have h : Continuous (fibreDeriv F.change) :=
    continuousOn_univ.1 ((F.isSmoothAlongFibres.fibreDeriv isOpen_univ).continuousOn)
  exact hv.add ((inclLinear n N).continuous.comp
    ((h.comp (((projLinear n N).continuous.comp (continuous_fst.comp hg)).prodMk
      (continuous_snd.comp hg))).clm_apply ((projLinear n N).continuous.comp hv)))

/-- The move pulled back along a map of parameters. -/
def pull (u : C(P', P)) : Move n N P' where
  change q := F.change (q.1, u q.2)
  isSmoothAlongFibres := F.isSmoothAlongFibres.pullback u.continuous |>.mono (by simp)
  injective s := F.injective (u s)
  injective_fibreDeriv q := F.injective_fibreDeriv (q.1, u q.2)
  bounded := F.bounded.imp fun _ h q => h (q.1, u q.2)

/-- A change with Lipschitz constant one half gives a move. -/
def ofContracting (change : ((Fin N → ℝ) × (Fin n → ℝ)) × P → (Fin N → ℝ) × (Fin n → ℝ))
    (hs : IsSmoothAlongFibres change univ)
    (hc : ∀ s x x', ‖change (x, s) - change (x', s)‖ ≤ 1 / 2 * ‖x - x'‖)
    (hb : ∃ C, ∀ q, ‖change q‖ ≤ C) : Move n N P where
  change := change
  isSmoothAlongFibres := hs
  injective s x x' h := by
    have h₁ := hc s x x'
    have e : x - x' = -(change (x, s) - change (x', s)) := by
      rw [eq_neg_iff_add_eq_zero, sub_add_sub_comm, sub_eq_zero]
      exact h
    rw [← norm_neg (change (x, s) - change (x', s)), ← e] at h₁
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (x - x')]))
  injective_fibreDeriv q v v' h := by
    have h₁ : ‖fibreDeriv change q (v - v')‖ ≤ 1 / 2 * ‖v - v'‖ :=
      (fibreDeriv change q).le_of_opNorm_le ((norm_fderiv_le_of_lipschitz ℝ
        (f := fun e => change (e, q.2)) (C := 1 / 2) (LipschitzWith.of_dist_le_mul fun x x' => by
          rw [dist_eq_norm, dist_eq_norm]
          exact (hc q.2 x x').trans_eq (by norm_num))).trans_eq (by norm_num)) _
    have e : v - v' = -fibreDeriv change q (v - v') := by
      rw [map_sub, eq_neg_iff_add_eq_zero, sub_add_sub_comm, sub_eq_zero]
      exact h
    rw [← norm_neg (fibreDeriv change q (v - v')), ← e] at h₁
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (v - v')]))
  bounded := hb

end Move

end CobordismLow.Generic
