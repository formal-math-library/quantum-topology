import Canon.CombinatorialMap.SquareTorus
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.FurtherTheorems.KitaevVacuum.GroundState
import Canon.Quantum.KitaevMap.Sanity

/-!
# Tests for the ground state of the quantum double model grown from the vacuum

* It is a ground vector that is not zero, on every surface.
* Its coefficient at a labelling `y` is the proportion of the functions `k` on the vertices whose
  gauge transformation carries the vacuum to `y`; its norm squared is `|G| ^ (1 - |V|)`.
* The vertex terms may be multiplied in any order.
* On the sphere it spans the ground space.
* On the square lattice on the torus it does not, for any group with more than one element; its
  coefficients are given there in the coordinates of the lattice.
* Values on a single edge, on the theta graph on the torus and, for a group that does not commute,
  on the tetrahedron.
-/

namespace FurtherTheorems.KitaevVacuumTest

open CombinatorialMapB KitaevVacuum Quantum Quantum.GaugeCut

section General

variable {D V E F : Type*} [Finite D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (M : CombinatorialMapB D V E F) (o : {dir : E → D // ∀ e, M.edge (dir e) = e})
  {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- It is a ground vector, and not zero. -/
theorem groundState_mem [DecidableEq D] [Fintype F] :
    groundState M o G ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G) ∧
      groundState M o G ≠ 0 :=
  ⟨groundState_mem_groundSpace M o, groundState_ne_zero M o⟩

/-- It is `|G|⁻ⁿ` times the sum, over the functions `k` on the `n` vertices, of the basis vectors of
the gauge transforms of the vacuum by `k`. -/
theorem groundState_apply (y : E → G) :
    (groundState M o G).ofLp y =
      (Nat.card {k : V → G //
          ∀ e, y e = k (M.vert (o.1 e)) * (k (M.vert (M.flip (o.1 e))))⁻¹} : ℂ) /
        (Fintype.card G : ℂ) ^ Fintype.card V := by
  classical
  rw [Nat.card_eq_fintype_card]
  set tl : E → V := fun e => M.vert (o.1 e) with htl
  set hd : E → V := fun e => M.vert (M.flip (o.1 e)) with hhd
  let N : (E → G) → ℕ := fun y => Fintype.card {k : V → G // ∀ e, y e = k (tl e) * (k (hd e))⁻¹}
  have hN : ∀ y, IsPureGauge tl hd y → N y = N 1 := by
    rintro y ⟨g, hg⟩
    refine Fintype.card_congr ((Equiv.mulLeft g⁻¹).subtypeEquiv fun k => forall_congr' fun e => ?_)
    simp only [Equiv.coe_mulLeft, Pi.mul_apply, Pi.inv_apply, hg e, Pi.one_apply, mul_inv_rev,
      inv_inv]
    constructor
    · intro h
      have h' : k (tl e) = g (tl e) * (g (hd e))⁻¹ * k (hd e) := by rw [h]; group
      rw [h']; group
    · intro h
      have h' : k (tl e) = g (tl e) * (g (hd e))⁻¹ * k (hd e) := by
        rw [show k (tl e) = g (tl e) * ((g (tl e))⁻¹ * k (tl e) * ((k (hd e))⁻¹ * g (hd e))) *
          (g (hd e))⁻¹ * k (hd e) by group, ← h]; group
      rw [h']; group
  have hN0 : ∀ y, ¬IsPureGauge tl hd y → N y = 0 := fun y hy =>
    Fintype.card_eq_zero_iff.2 ⟨fun k => hy ⟨k.1, k.2⟩⟩
  have hsum : ∑ y, N y = Fintype.card G ^ Fintype.card V := by
    rw [← Fintype.card_fun, ← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun k => ⟨fun e => k (tl e) * (k (hd e))⁻¹, k, fun e => rfl⟩
        left_inv := fun ⟨y, k, hk⟩ => by
          obtain rfl : y = fun e => k (tl e) * (k (hd e))⁻¹ := funext hk
          rfl
        right_inv := fun k => rfl }
  set c : ℂ := (groundState M o G).ofLp 1 with hc
  have hval : ∀ y, (groundState M o G).ofLp y * N 1 = c * N y := by
    intro y
    by_cases hy : IsPureGauge tl hd y
    · rw [groundState_apply_of_isPureGauge M o hy, hN y hy]
    · rw [groundState_apply_of_not_isPureGauge M o hy, hN0 y hy, Nat.cast_zero, zero_mul, mul_zero]
  have hone : (N 1 : ℂ) = c * (Fintype.card G : ℂ) ^ Fintype.card V := by
    have h := congrArg (· * (N 1 : ℂ)) (sum_groundState M o (G := G))
    simp only [Finset.sum_mul, hval, one_mul, ← Finset.mul_sum] at h
    rw [← h, ← Nat.cast_sum, hsum, Nat.cast_pow]
  have hne : Nonempty {k : V → G // ∀ e, (1 : E → G) e = k (tl e) * (k (hd e))⁻¹} :=
    ⟨⟨1, fun e => by simp⟩⟩
  have h1 : (N 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hG : (Fintype.card G : ℂ) ^ Fintype.card V ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  show _ = (N y : ℂ) / _
  rw [eq_div_iff hG]
  refine mul_right_cancel₀ h1 ?_
  rw [mul_right_comm, hval, hone]
  ring

/-- The vertex terms may be multiplied in any order. -/
theorem groundState_eq_list_prod (l : List V) (hl : l.Nodup) (h : ∀ v, v ∈ l) :
    groundState M o G =
      (l.map (M.quantumDoubleVertexTerm o G)).prod (EuclideanSpace.single 1 1) := by
  have hu : l.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (h v)
  have hp := Finset.noncommProd_toFinset l (M.quantumDoubleVertexTerm o G)
    (fun v _ w _ _ => M.commute_quantumDoubleVertexTerm o v w) hl
  rw [← hp, groundState]
  congr 1
  exact Finset.noncommProd_congr hu.symm (fun _ _ => rfl) _

/-- On a connected surface with `n` vertices all gauge transforms of the vacuum have the same
coefficient `|G| ^ (1 - n)`. -/
theorem groundState_apply_gauge {g : ℕ} (hM : M.HasGenus g) (k : V → G) :
    (groundState M o G).ofLp (fun e => k (M.vert (o.1 e)) * (k (M.vert (M.flip (o.1 e))))⁻¹) =
      ((Fintype.card G : ℂ) ^ (Fintype.card V - 1))⁻¹ := by
  have hcard : Nat.card {k : V → G // ∀ e, (1 : E → G) e =
      k (M.vert (o.1 e)) * (k (M.vert (M.flip (o.1 e))))⁻¹} = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    obtain ⟨d⟩ := hM.1
    have hc := M.isConnected_of_hasGenus o hM
    have hends : ∀ v, v ∈ ends (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) := by
      intro v
      obtain ⟨d', rfl⟩ := M.vert_surjective v
      rcases (M.edge_eq_iff d' (o.1 (M.edge d'))).1 (o.2 _).symm with h | h
      · exact ⟨M.edge d', Or.inl (congrArg M.vert h)⟩
      · exact ⟨M.edge d', Or.inr (by simp [h, M.flip_flip])⟩
    refine Nat.card_congr
      { toFun := fun k => k.1 (M.vert d)
        invFun := fun a => ⟨fun _ => a, fun e => (mul_inv_cancel a).symm⟩
        left_inv := fun ⟨k, hk⟩ => Subtype.ext (funext fun v => ?_)
        right_inv := fun a => rfl }
    exact (hc (fun w => k w = k (M.vert d)) (fun e => by
      rw [mul_inv_eq_one.1 (hk e).symm]) _ (hends _) v (hends v) rfl).symm
  have hV : Fintype.card V = Fintype.card V - 1 + 1 := by
    obtain ⟨d⟩ := hM.1
    exact (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨M.vert d⟩)).symm
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [groundState_apply_of_isPureGauge M o ⟨k, fun _ => rfl⟩, groundState_apply, hcard]
  conv_lhs => rw [hV, pow_succ]
  field_simp

/-- On a connected surface the norm squared is `|G| ^ (1 - n)` for `n` vertices. -/
theorem norm_sq_groundState {g : ℕ} (hM : M.HasGenus g) :
    ‖groundState M o G‖ ^ 2 = ((Fintype.card G : ℝ) ^ (Fintype.card V - 1))⁻¹ := by
  classical
  set c : ℝ := ((Fintype.card G : ℝ) ^ (Fintype.card V - 1))⁻¹ with hcdef
  have hsq : ∀ x,
      ((‖(groundState M o G).ofLp x‖ ^ 2 : ℝ) : ℂ) = c * (groundState M o G).ofLp x := by
    intro x
    by_cases hx : IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x
    · obtain ⟨k, hk⟩ := hx
      have hc : (groundState M o G).ofLp x = (c : ℂ) := by
        rw [funext hk, groundState_apply_gauge M o hM k, hcdef]
        push_cast
        rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast
      ring
    · simp [groundState_apply_of_not_isPureGauge M o hx]
  have h : ((‖groundState M o G‖ ^ 2 : ℝ) : ℂ) = (c : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Finset.sum_congr rfl fun x _ => hsq x,
      ← Finset.mul_sum, sum_groundState, mul_one]
  exact_mod_cast h

/-- On the sphere it spans the ground space. -/
theorem groundSpace_eq_span [DecidableEq D] [Fintype F] (hM : M.HasGenus 0) :
    Quantum.groundSpace (M.quantumDoubleHamiltonian o G) =
      Submodule.span ℂ {groundState M o G} := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (groundState_mem_groundSpace M o)
  · rw [finrank_span_singleton (groundState_ne_zero M o), M.finrank_groundSpace_quantumDouble o hM]

/-- A labelling that has trivial holonomy around all faces and is no gauge transform of the vacuum
gives a ground vector that is no multiple of this one. -/
theorem exists_groundVector_not_mem_span [DecidableEq D] [Fintype F] (y : E → G)
    (hy : ∀ d, M.faceHolonomy o y d = 1)
    (hy' : ¬IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) y) :
    ∃ ψ ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G),
      ψ ∉ Submodule.span ℂ {groundState M o G} := by
  classical
  set tl : E → V := fun e => M.vert (o.1 e) with htl
  set hd : E → V := fun e => M.vert (M.flip (o.1 e)) with hhd
  have hone : ∀ x : E → G, GaugeCut.gauge tl hd 1 x = x := fun x =>
    funext fun e => by simp [GaugeCut.gauge]
  let ψ : EuclideanSpace ℂ (E → G) :=
    WithLp.toLp 2 fun x => if ∃ k, GaugeCut.gauge tl hd k y = x then (1 : ℂ) else 0
  have hflat : ∀ k, ∀ d, M.faceHolonomy o (GaugeCut.gauge tl hd k y) d = 1 := fun k =>
    (invariant_gauge tl hd (fun x : E → G => ∀ d, M.faceHolonomy o x d = 1) (fun v h x =>
      propext (forall_congr' fun d => by
        rw [← gaugeTransform_eq_gauge, KitaevMapTest.faceHolonomy_gaugeTransform,
          conj_eq_one_iff])) k y).symm ▸ hy
  refine ⟨ψ, (M.mem_groundSpace_quantumDouble_iff_fixed o ψ).2 ⟨fun v => ?_, fun f => ?_⟩, ?_⟩
  · refine (M.quantumDoubleVertexTerm_apply_eq_self_iff o v ψ).2 fun g x =>
      if_congr ⟨fun ⟨k, hk⟩ => ⟨(Pi.mulSingle v g)⁻¹ * k, ?_⟩, fun ⟨k, hk⟩ =>
        ⟨Pi.mulSingle v g * k, ?_⟩⟩ rfl rfl
    · rw [← gauge_gauge, hk, gauge_gauge, inv_mul_cancel, hone]
    · rw [← gauge_gauge, hk]
  · refine (M.quantumDoubleFaceTerm_apply_eq_self_iff o f ψ).2 fun x ⟨d, _, hx⟩ => if_neg ?_
    rintro ⟨k, rfl⟩
    exact hx (hflat k d)
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have h1 := congrArg (fun φ : EuclideanSpace ℂ (E → G) => φ.ofLp y) hc
    simp only [PiLp.smul_apply, groundState_apply_of_not_isPureGauge M o hy', smul_zero] at h1
    exact zero_ne_one (h1.trans (if_pos ⟨1, hone y⟩))

end General

section SquareLattice

variable (L : ℕ) [NeZero L]

/-- The edges of the square lattice on the torus, run to the east and to the north. -/
def squareDir : {dir : ZMod L × ZMod L × Fin 2 → ZMod L × ZMod L × Fin 4 //
    ∀ e, (squareTorus L).edge (dir e) = e} :=
  ⟨fun e => (e.1, e.2.1, if e.2.2 = 0 then 0 else 1), by
    rintro ⟨x, y, i⟩
    fin_cases i <;> rfl⟩

variable {G : Type*} [Group G]

/-- The labelling of the square lattice by `g` on the edges that leave the vertices `(0, y)` to the
east, and by the identity elsewhere. -/
def seam (g : G) (e : ZMod L × ZMod L × Fin 2) : G :=
  if e.1 = 0 ∧ e.2.2 = 0 then g else 1

/-- The walk around a face of the square lattice has four steps. -/
theorem minimalPeriod_squareTorus (d : ZMod L × ZMod L × Fin 4) :
    Function.minimalPeriod ((squareTorus L).rot⁻¹ * (squareTorus L).flip) d = 4 := by
  have hstep : ∀ (n : ℕ) (p : ZMod L × ZMod L) (j : Fin 4),
      ((squareTorus L).rot⁻¹ * (squareTorus L).flip)^[n] (squareTorusCorner L p j) =
        squareTorusCorner L p (j + n • 1) := squareTorusFaceStep_iterate L
  have hd := squareTorusCorner_face L d
  refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_) ?_
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hd, hstep]
    congr 1
    generalize d.2.2 = j
    revert j
    decide
  · have h := Function.iterate_minimalPeriod
      (f := (squareTorus L).rot⁻¹ * (squareTorus L).flip) (x := d)
    rw [← hd, hstep] at h
    have h' := congrArg (fun e : ZMod L × ZMod L × Fin 4 => e.2.2) h
    simp only [squareTorusCorner_snd_snd] at h'
    have h0 : Function.minimalPeriod ((squareTorus L).rot⁻¹ * (squareTorus L).flip)
        (squareTorusCorner L (squareTorusFace L d) d.2.2) • (1 : Fin 4) = 0 := by
      simpa using h'
    rw [hd, ← mod_card_nsmul, Fintype.card_fin] at h0
    exact Nat.dvd_of_mod_eq_zero
      ((show ∀ r < 4, r • (1 : Fin 4) = 0 → r = 0 by decide) _ (Nat.mod_lt _ (by decide)) h0)

/-- The labelling has trivial holonomy around all faces. -/
theorem faceHolonomy_seam (g : G) (d : ZMod L × ZMod L × Fin 4) :
    (squareTorus L).faceHolonomy (squareDir L) (seam L g) d = 1 := by
  have hval : ∀ (p : ZMod L × ZMod L) (j : Fin 4),
      (squareTorus L).dartValue (squareDir L) (seam L g) (squareTorusCorner L p j) =
        (![if p.1 = 0 then g else 1, 1, (if p.1 = 0 then g else 1)⁻¹, 1] : Fin 4 → G) j := by
    rintro ⟨x, y⟩ j
    fin_cases j <;>
      simp [dartValue, squareTorus, ofTables, squareTorusEdge, squareDir, seam, squareTorusCorner,
        squareTorusFace]
  have hstep : ∀ (n : ℕ) (p : ZMod L × ZMod L) (j : Fin 4),
      (((squareTorus L).rot⁻¹ * (squareTorus L).flip) ^ n) (squareTorusCorner L p j) =
        squareTorusCorner L p (j + n • 1) := fun n p j => by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact squareTorusFaceStep_iterate L n p j
  have hprod : ∀ (a : G) (j : Fin 4),
      ((List.range 4).map fun n => (![a, 1, a⁻¹, 1] : Fin 4 → G) (j + n • 1)).prod = 1 := by
    intro a j
    fin_cases j
    · exact (by simp : [a, 1, a⁻¹, 1].prod = 1)
    · exact (by simp : [1, a⁻¹, 1, a].prod = 1)
    · exact (by simp : [a⁻¹, 1, a, 1].prod = 1)
    · exact (by simp : [1, a, 1, a⁻¹].prod = 1)
  rw [faceHolonomy, minimalPeriod_squareTorus, ← squareTorusCorner_face L d]
  simp only [hstep, hval]
  exact hprod _ _

/-- It is no gauge transform of the vacuum, unless `g` is the identity: its holonomy along the
horizontal circle is `g`. -/
theorem not_isPureGauge_seam {g : G} (hg : g ≠ 1) :
    ¬IsPureGauge (fun e => (squareTorus L).vert ((squareDir L).1 e))
      (fun e => (squareTorus L).vert ((squareTorus L).flip ((squareDir L).1 e))) (seam L g) := by
  rintro ⟨k, hk⟩
  have hk0 : ∀ x : ZMod L, (if x = 0 then g else 1) = k (x, 0) * (k (x + 1, 0))⁻¹ := fun x => by
    simpa [seam, squareDir, squareTorus, ofTables, squareTorusFlip, squareTorusFlipFun,
      Function.Involutive.toPerm] using hk (x, 0, 0)
  have hrun : ∀ n : ℕ, 1 ≤ n → n ≤ L → k ((n : ZMod L), 0) = k (1, 0) := by
    intro n h1
    induction n, h1 using Nat.le_induction with
    | base => simp
    | succ n h1 ih =>
      intro hn
      have h := hk0 n
      rw [if_neg fun h0 => ?_, eq_comm, mul_inv_eq_one] at h
      · rw [Nat.cast_succ, ← h, ih (by omega)]
      · exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n L).1 h0)) (by omega)
  have h := hk0 0
  have hL := hrun L (NeZero.one_le) le_rfl
  rw [ZMod.natCast_self] at hL
  rw [if_pos rfl, zero_add, hL, mul_inv_cancel] at h
  exact hg h

/-- On the square lattice on the torus, for a group with more than one element, the ground space is
larger than the line of this ground vector. -/
theorem exists_groundVector_squareTorus [Fintype G] [DecidableEq G] [Nontrivial G] :
    ∃ ψ ∈ Quantum.groundSpace ((squareTorus L).quantumDoubleHamiltonian (squareDir L) G),
      ψ ∉ Submodule.span ℂ {groundState (squareTorus L) (squareDir L) G} := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact exists_groundVector_not_mem_span _ _ _ (faceHolonomy_seam L g) (not_isPureGauge_seam L hg)

/-- On the square lattice on the torus with `L ^ 2` vertices the coefficient at `y` counts the
functions `k` on the vertices for which each edge, run to the east or to the north, carries the
quotient of the values of `k` at its two ends. -/
theorem groundState_squareTorus [Fintype G] [DecidableEq G] (y : ZMod L × ZMod L × Fin 2 → G) :
    (groundState (squareTorus L) (squareDir L) G).ofLp y =
      (Nat.card {k : ZMod L × ZMod L → G // ∀ a b,
        y (a, b, 0) = k (a, b) * (k (a + 1, b))⁻¹ ∧
          y (a, b, 1) = k (a, b) * (k (a, b + 1))⁻¹} : ℂ) / (Fintype.card G : ℂ) ^ L ^ 2 := by
  have hcard : Fintype.card (ZMod L × ZMod L) = L ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [groundState_apply, hcard]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
  simp [Prod.forall, Fin.forall_fin_two, forall_and, squareDir, squareTorus, ofTables,
    squareTorusFlip, squareTorusFlipFun, Function.Involutive.toPerm]

end SquareLattice

section Values

/-- On a single edge, with the units of `ℤ` as the group, both coefficients are `1 / 2`. -/
theorem groundState_segment (y : Fin 1 → ℤˣ) :
    (groundState segmentSphere ⟨fun _ => 0, by decide⟩ ℤˣ).ofLp y = 1 / 2 := by
  have h : Nat.card {k : Fin 2 → ℤˣ // ∀ e : Fin 1, y e = k (segmentSphere.vert 0) *
      (k (segmentSphere.vert (segmentSphere.flip 0)))⁻¹} = 2 := by
    rw [Nat.card_eq_fintype_card]
    revert y
    decide
  rw [groundState_apply, h]
  norm_num

/-- On the theta graph on the torus, with the same group, the two constant labellings of the three
edges have the coefficient `1 / 2` and the other six have the coefficient zero. -/
theorem groundState_thetaTorus (y : Fin 3 → ℤˣ) :
    (groundState thetaTorus ⟨![0, 1, 2], by decide⟩ ℤˣ).ofLp y =
      if y 0 = y 1 ∧ y 1 = y 2 then 1 / 2 else 0 := by
  have h : Nat.card {k : Fin 2 → ℤˣ // ∀ e : Fin 3, y e = k (thetaTorus.vert (![0, 1, 2] e)) *
      (k (thetaTorus.vert (thetaTorus.flip (![0, 1, 2] e))))⁻¹} =
      if y 0 = y 1 ∧ y 1 = y 2 then 2 else 0 := by
    rw [Nat.card_eq_fintype_card]
    revert y
    decide
  rw [groundState_apply, h]
  split_ifs <;> norm_num

/-- On the tetrahedron, with the permutations of three letters as the group and the edges run from
the lower to the higher vertex, the gauge transform of the vacuum by the permutations
`1, (0 1), (1 2), 1` has the coefficient `1 / 216`. -/
theorem groundState_tetrahedron :
    (groundState tetrahedron ⟨![0, 1, 2, 4, 5, 8], by decide⟩ (Equiv.Perm (Fin 3))).ofLp
      ![Equiv.swap 0 1, Equiv.swap 1 2, 1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2] = 1 / 216 := by
  have hM : tetrahedron.HasGenus 0 := ⟨⟨0⟩, tetrahedron_connected, by simp⟩
  have h := groundState_apply_gauge tetrahedron ⟨![0, 1, 2, 4, 5, 8], by decide⟩ hM
    ![1, Equiv.swap 0 1, Equiv.swap 1 2, (1 : Equiv.Perm (Fin 3))]
  have hy : (fun e => (![1, Equiv.swap 0 1, Equiv.swap 1 2, 1] : Fin 4 → Equiv.Perm (Fin 3))
      (tetrahedron.vert (![0, 1, 2, 4, 5, 8] e)) *
        ((![1, Equiv.swap 0 1, Equiv.swap 1 2, 1] : Fin 4 → Equiv.Perm (Fin 3))
          (tetrahedron.vert (tetrahedron.flip (![0, 1, 2, 4, 5, 8] e))))⁻¹) =
      ![Equiv.swap 0 1, Equiv.swap 1 2, 1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2] := by
    decide
  rw [hy] at h
  rw [h, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  norm_num [Nat.factorial]

end Values

end FurtherTheorems.KitaevVacuumTest
