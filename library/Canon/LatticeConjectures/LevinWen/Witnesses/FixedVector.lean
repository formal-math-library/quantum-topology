/-
The product of all plaquette operators does not kill the vacuum.
-/
import Canon.LatticeConjectures.LevinWen.Witnesses.DrawnLoops
import Canon.Lemmas.LatticeConjectures.LevinWen.RootProduct
import Canon.Lemmas.LatticeConjectures.ProdMapSMul
import Mathlib.Analysis.Complex.Order
import Mathlib.Logic.Equiv.Prod

/-!
# The product of all plaquette operators does not kill the vacuum

The vacuum amplitude of loops `σ` in all faces is zero unless the two labels at each edge agree,
and then it is a non-negative real number: the fusion vertices carry the conjugate factor of the
splitting vertices, and edge phases telescope over the roots. The vacuum loops give a positive
number, so the vacuum amplitude of a product of all plaquette operators, in any order, is
positive.

## Main results

* `LatticeConjectures.LevinWen.prod_loopOp_vacuum_nonneg`
* `LatticeConjectures.LevinWen.prod_plaquetteOp_vacuum_pos`
* `LatticeConjectures.LevinWen.prod_vertexProj_mul_prod_plaquetteOp_ne_zero`
-/

namespace LatticeConjectures.LevinWen

open FusionTheory FusionTheory.FullRegister CombinatorialMapB
open scoped ComplexOrder

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F]
  (T : FusionTheory M) {Γ : CombinatorialMapB D V E F}

/-- The vacuum configuration: the vacuum on all edges, blank vertices. -/
def vacuum (b : {dir : E → D // Γ.IsBranching dir}) : (x : E ⊕ V) → T.SiteBasis Γ x :=
  T.edgeConfig Γ b.1 b.2.1 fun _ => T.one

variable {dir : E → D}

omit [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [DecidableEq F] in
/-- The weight of the vacuum vertex is one. -/
theorem vertexWeight_vacuum : T.vertexWeight T.one T.one T.one = 1 := by
  have h := T.norm_zigzag (T.unitL T.one) (T.unitL T.one)
  rw [T.unitR_one, T.F_vacuum_right, if_pos rfl, norm_one] at h
  rw [FusionTheory.vertexWeight, inv_eq_one.1 h.symm, mul_one, div_one, Real.sqrt_one,
    Real.sqrt_one]

/-- A list of loops drawn from the vacuum: among the configurations with vacuum on the finished
edges only the drawn configuration appears, with its amplitude. -/
theorem prod_loopOp_single (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) (σ : F → M) :
    ∀ l : List F, l.Nodup → ∀ c : (x : E ⊕ V) → T.SiteBasis Γ x,
      (∀ e, Γ.face (dir e) ∈ l → Γ.face (Γ.flip (dir e)) ∈ l →
        T.dartLabel Γ c (dir e) = T.one) →
      ((l.map fun p => T.loopOp Γ dir p (σ p)).prod
          (EuclideanSpace.single (T.edgeConfig Γ dir hb.1 fun _ => T.one) 1)).ofLp c =
        if c = drawnConfig T Γ dir σ (fun q => decide (q ∈ l)) hb.1 then
          drawnAmplitude T Γ dir σ (fun q => decide (q ∈ l)) else 0
  | [], _, c, _ => by
    have h1 : drawnConfig (V := V) T Γ dir σ (fun q => decide (q ∈ ([] : List F))) hb.1 =
        T.edgeConfig Γ dir hb.1 fun _ => T.one := by
      unfold drawnConfig
      congr 1
    have h2 : drawnAmplitude T Γ dir σ (fun q => decide (q ∈ ([] : List F))) = 1 := by
      rw [drawnAmplitude, if_pos (show IsDrawable Γ dir σ (fun q => decide (q ∈ ([] : List F)))
        from fun e h => by simp at h)]
      refine Finset.prod_eq_one fun r _ => ?_
      simp [rootFactor, sidePotential, sideLabel, vertexWeight_vacuum T]
    rw [h1, h2, List.map_nil, List.prod_nil, one_apply_eq_self]
    simp
  | p :: l, hnd, c', hc' => by
    have hp : p ∉ l := (List.nodup_cons.1 hnd).1
    have ih := prod_loopOp_single hΓ hb σ l (List.nodup_cons.1 hnd).2
    have hm : addFace (fun q => decide (q ∈ l)) p = fun q => decide (q ∈ p :: l) := by
      funext q
      by_cases h : q = p <;> simp [addFace, h]
    have hm0 : (fun q => decide (q ∈ l)) p = false := by simp [hp]
    rw [← hm]
    have hstep := loopOp_single_drawnConfig T (m := fun q => decide (q ∈ l)) (σ := σ) hΓ hb hm0
      (c' := c') fun e h1 h2 => by
        rw [hm] at h1 h2
        exact hc' e (of_decide_eq_true h1) (of_decide_eq_true h2)
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    set w := (l.map fun p => T.loopOp Γ dir p (σ p)).prod
      (EuclideanSpace.single (T.edgeConfig Γ dir hb.1 fun _ => T.one) 1)
    refine Eq.trans ?_ hstep
    unfold loopOp
    rw [toEuclideanCLM_single, Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_single (drawnConfig T Γ dir σ (fun q => decide (q ∈ l)) hb.1) fun c hc => ?_,
      ih (drawnConfig T Γ dir σ (fun q => decide (q ∈ l)) hb.1) (fun e h1 h2 => ?_), if_pos rfl]
    · rw [drawnConfig, dartLabel_edgeConfig_dir]
      simp [drawnLabel, h1, h2]
    · by_contra h
      obtain ⟨hK, hw⟩ := mul_ne_zero_iff.1 h
      refine hw ?_
      rw [ih c ?_, if_neg hc]
      intro e h1 h2
      rw [Matrix.of_apply] at hK
      obtain ⟨Ψ, -, hΨ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ite_ne_right_iff.1 hK).2
      obtain ⟨k1, k2, k3⟩ := (ite_ne_right_iff.1 hΨ).1 e
      have n1 : (Ψ e).1 = none := by
        rw [← Option.not_isSome_iff_eq_none, k1]
        exact fun hf => hp (hf ▸ h1)
      have n2 : (Ψ e).2 = none := by
        rw [← Option.not_isSome_iff_eq_none, k2]
        exact fun hf => hp (hf ▸ h2)
      rw [n1, n2] at k3
      exact k3.trans (hc' e (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2))

/-- The vacuum amplitude of loops in all faces is a non-negative real number, positive for the
vacuum loops. -/
theorem prod_loopOp_vacuum_nonneg (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) (σ : F → M)
    {l : List F} (hl : l.Nodup) (hmem : ∀ q, q ∈ l) :
    0 ≤ ((l.map fun p => T.loopOp Γ dir p (σ p)).prod
        (EuclideanSpace.single (T.edgeConfig Γ dir hb.1 fun _ => T.one) 1)).ofLp
        (T.edgeConfig Γ dir hb.1 fun _ => T.one) ∧
      ((∀ q, σ q = T.one) → 0 < ((l.map fun p => T.loopOp Γ dir p (σ p)).prod
        (EuclideanSpace.single (T.edgeConfig Γ dir hb.1 fun _ => T.one) 1)).ofLp
        (T.edgeConfig Γ dir hb.1 fun _ => T.one)) := by
  have hfull : (fun q => decide (q ∈ l)) = fun _ => true := funext fun q => by simp [hmem q]
  have hc : drawnConfig (V := V) T Γ dir σ (fun _ => true) hb.1 =
      T.edgeConfig Γ dir hb.1 fun _ => T.one := by
    unfold drawnConfig
    congr 1
  rw [prod_loopOp_single T hΓ hb σ l hl _ fun e _ _ => dartLabel_edgeConfig_dir T Γ dir hb.1 _ e,
    hfull, if_pos hc.symm]
  by_cases hd : IsDrawable Γ dir σ fun _ => true
  swap
  · rw [drawnAmplitude, if_neg hd]
    exact ⟨le_rfl, fun h => absurd (fun e _ _ => by rw [h, h]) hd⟩
  rw [drawnAmplitude, if_pos hd]
  let G : M → ℂ := fun s => sidePotential T s true true true
  let u : M → ℂˣ := fun s => Units.mk0 (G s) (sidePotential_ne_zero T s true true true)
  have htel := congrArg (Units.val) (prod_root_ratio hΓ hb fun e => u (σ (Γ.face (dir e))))
  rw [Units.coe_prod, Units.val_one] at htel
  have hsplit : ∀ r ∈ Finset.univ.filter (Γ.IsRoot dir), rootFactor T Γ dir σ (fun _ => true) r =
      (if dir (Γ.edge r) = r then (Complex.normSq (G (σ (Γ.face (dir (Γ.edge r))))) : ℂ) else 1) *
        (((if dir (Γ.edge r) = r then
            u (σ (Γ.face (dir (Γ.edge r)))) /
              (u (σ (Γ.face (dir (Γ.edge (Γ.firstLeg dir r))))) *
                u (σ (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))))))
          else u (σ (Γ.face (dir (Γ.edge (Γ.firstLeg dir r))))) *
              u (σ (Γ.face (dir (Γ.edge (Γ.secondLeg dir r))))) /
            u (σ (Γ.face (dir (Γ.edge r)))) : ℂˣ) : ℂ)) := by
    intro r hr
    replace hr := (Finset.mem_filter.1 hr).2
    obtain ⟨g1, g2, -⟩ := face_legs_of_isRoot Γ dir hΓ hb r hr
    have hm : σ (Γ.face (dir (Γ.edge (Γ.secondLeg dir r)))) = σ (Γ.face (dir (Γ.edge r))) := by
      rw [← g2, ← hd (Γ.edge (Γ.firstLeg dir r)) rfl rfl, g1]
    rw [g1, hm]
    have hs : rootFactor T Γ dir σ (fun _ => true) r =
        if dir (Γ.edge r) = r then star (G (σ (Γ.face (dir (Γ.edge r)))))
        else G (σ (Γ.face (dir (Γ.edge r)))) := by
      simp [rootFactor, rootLabel, G]
    rw [hs]
    have hne : G (σ (Γ.face (dir (Γ.edge r)))) ≠ 0 := sidePotential_ne_zero T _ _ _ _
    by_cases ho : dir (Γ.edge r) = r
    · simp only [if_pos ho, Units.val_div_eq_div_val, Units.val_mul, u, Units.val_mk0,
        Complex.normSq_eq_conj_mul_self]
      field_simp
      rfl
    · simp only [if_neg ho, Units.val_div_eq_div_val, Units.val_mul, u, Units.val_mk0]
      field_simp
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, htel, mul_one]
  have hpos : 0 < ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
      if dir (Γ.edge r) = r then (Complex.normSq (G (σ (Γ.face (dir (Γ.edge r))))) : ℂ) else 1 :=
    Finset.prod_pos fun r _ => by
      split_ifs
      · exact Complex.zero_lt_real.2 (Complex.normSq_pos.2 (sidePotential_ne_zero T _ _ _ _))
      · exact zero_lt_one
  exact ⟨hpos.le, fun _ => hpos⟩

variable [Fintype F]

omit [DecidableEq M] in
/-- The sum over all labellings of the faces of a product along a list without repetition is a
multiple of the product of the sums. -/
theorem smul_sum_prod_map_eq {A : Type*} [Ring A] (f : F → M → A) :
    ∀ l : List F, l.Nodup →
      (Fintype.card M ^ l.length) • ∑ σ : F → M, (l.map fun p => f p (σ p)).prod =
        (Fintype.card M ^ Fintype.card F) • (l.map fun p => ∑ s, f p s).prod
  | [], _ => by simp
  | p :: l, hnd => by
    have hp : p ∉ l := (List.nodup_cons.1 hnd).1
    have ih := smul_sum_prod_map_eq f l (List.nodup_cons.1 hnd).2
    let R : ({q // q ≠ p} → M) → A := fun τ =>
      ((l.attach.map fun q => f q.1 (τ ⟨q.1, fun h => hp (h ▸ q.2)⟩))).prod
    have hR : ∀ σ : F → M, (l.map fun q => f q (σ q)).prod = R fun q => σ q.1 := fun σ => by
      simp only [R]
      rw [List.attach_map_val (l := l) (f := fun q => f q (σ q))]
    have hres : ∀ (s : M) (τ : {q // q ≠ p} → M),
        (fun q : {q // q ≠ p} => (Equiv.funSplitAt p M).symm (s, τ) q.1) = τ := fun s τ => by
      funext q
      simp [Equiv.funSplitAt, Equiv.piSplitAt, q.2]
    have h1 : ∑ σ : F → M, (l.map fun q => f q (σ q)).prod = Fintype.card M • ∑ τ, R τ := by
      rw [← Equiv.sum_comp (Equiv.funSplitAt p M).symm, Fintype.sum_prod_type]
      simp only [hR, hres, Finset.sum_const, Finset.card_univ]
    have h2 : ∑ σ : F → M, ((p :: l).map fun q => f q (σ q)).prod =
        (∑ s, f p s) * ∑ τ, R τ := by
      rw [← Equiv.sum_comp (Equiv.funSplitAt p M).symm, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [List.map_cons, List.prod_cons, hR, hres]
      simp [Equiv.funSplitAt, Equiv.piSplitAt]
    rw [h2, List.length_cons, pow_succ, mul_smul, ← mul_smul_comm (Fintype.card M), ← h1,
      ← mul_smul_comm, ih, mul_smul_comm, List.map_cons, List.prod_cons]

/-- A product of all plaquette operators, in any order, has a positive vacuum amplitude. -/
theorem prod_plaquetteOp_vacuum_pos (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) {l : List F} (hl : l.Nodup) (hmem : ∀ q, q ∈ l) :
    0 < ((l.map fun p => T.plaquetteOp Γ b p).prod
      (EuclideanSpace.single (vacuum T b) 1)).ofLp (vacuum T b) := by
  let D2 : ℂ := ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹
  have hD : 0 < D2 := by
    simp only [D2, ← Complex.ofReal_inv, Complex.zero_lt_real]
    exact inv_pos.2 (Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s))
      ⟨T.one, Finset.mem_univ _⟩)
  have hlen : l.length = Fintype.card F := by
    rw [← List.toFinset_card_of_nodup hl, ← Finset.card_univ,
      Finset.eq_univ_of_forall fun q => List.mem_toFinset.2 (hmem q)]
  have : Nonempty M := ⟨T.one⟩
  have hcard : ((Fintype.card M ^ Fintype.card F : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ Fintype.card_ne_zero)
  have h := smul_sum_prod_map_eq
    (fun (p : F) (s : M) => (T.qdim s : ℂ) • T.loopOp Γ b.1 p s) l hl
  rw [hlen, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at h
  have h' := smul_right_injective _ hcard h
  have hexp : (l.map fun p => T.plaquetteOp Γ b p).prod = D2 ^ l.length •
      ∑ σ : F → M, (l.map fun p => (T.qdim (σ p) : ℂ) • T.loopOp Γ b.1 p (σ p)).prod := by
    rw [h', show (fun p => T.plaquetteOp Γ b p) =
      fun p => D2 • ∑ s, (T.qdim s : ℂ) • T.loopOp Γ b.1 p s from rfl,
      prod_map_smul (fun _ => D2) fun p => ∑ s, (T.qdim s : ℂ) • T.loopOp Γ b.1 p s]
    simp
  have hterm : ∀ σ : F → M, (l.map fun p => (T.qdim (σ p) : ℂ) • T.loopOp Γ b.1 p (σ p)).prod =
      (l.map fun p => (T.qdim (σ p) : ℂ)).prod • (l.map fun p => T.loopOp Γ b.1 p (σ p)).prod :=
    fun σ => prod_map_smul _ _ l
  rw [hexp]
  simp only [hterm, smul_apply, sum_apply, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine mul_pos (pow_pos hD _) (Finset.sum_pos' (fun σ _ => ?_)
    ⟨fun _ => T.one, Finset.mem_univ _, ?_⟩)
  · refine mul_nonneg (List.prod_nonneg ?_) (prod_loopOp_vacuum_nonneg T hΓ b.2 σ hl hmem).1
    intro a ha
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    exact Complex.zero_le_real.2 (T.qdim_pos _).le
  · refine mul_pos ?_ ((prod_loopOp_vacuum_nonneg T hΓ b.2 (fun _ => T.one) hl hmem).2 fun _ => rfl)
    refine List.prod_pos fun a ha => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    exact Complex.zero_lt_real.2 (T.qdim_pos _)

/-- The product of any vertex projections with all plaquette operators, in any orders, is not
zero. -/
theorem prod_vertexProj_mul_prod_plaquetteOp_ne_zero (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (lv : List V) {l : List F} (hl : l.Nodup)
    (hmem : ∀ q, q ∈ l) :
    (lv.map fun v => T.vertexProj Γ b v).prod * (l.map fun p => T.plaquetteOp Γ b p).prod ≠ 0 := by
  have hadm : ∀ v, T.IsAdmissibleAt Γ b.1 (vacuum T b) v := by
    intro v
    have h := isAdmissibleAt_drawnConfig T (σ := fun _ : F => T.one) (m := fun _ => true) hΓ b.2
      (fun _ _ _ => rfl) v
    exact h
  have key : ∀ (lv : List V) (ψ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)),
      ((lv.map fun v => T.vertexProj Γ b v).prod ψ).ofLp (vacuum T b) =
        ψ.ofLp (vacuum T b) := by
    intro lv ψ
    induction lv with
    | nil => rfl
    | cons v lv ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, FusionTheory.vertexProj,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, if_pos (hadm v), one_mul]
      exact ih
  intro h0
  have h := prod_plaquetteOp_vacuum_pos T hΓ b hl hmem
  rw [← key lv, ← mul_apply_eq_comp, h0] at h
  simp at h

end LatticeConjectures.LevinWen
