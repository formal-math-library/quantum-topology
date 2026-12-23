/-
The band sum of split bands.
-/
import Canon.Lemmas.ColoredJones.Tail.BandArcs
import Canon.Lemmas.ColoredJones.Tail.BandSplitting
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Changing the bands of a diagram by band maps

When the band of every component splits, the change of basis on the arcs commutes with all the
crossings and with the turning factors.  `Matrix.trace` is unchanged by it, and in the new basis the
colour is constant along each component: the band sum is the sum, over the choices of one strand
for each component, of the band sums of single strands.

## Main definitions

* `Diagram.PD.arcTurn`, `Diagram.PD.arcTransfer`: the band sum as `Matrix.trace` of a matrix on the
  states of the arcs.
* `Diagram.PD.splitTransfer`: the same matrix in the basis of a splitting.
-/

open Finset Matrix PowerSeries

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation) {R : Type*} [CommRing R] (η A : Rˣ)
  (φ : PowerSeries ℤ →+* R) (τ : D.Dart → ℤ)

/-- The turning factor of the states of the arcs. -/
def arcTurn (L : D.Component → List ℕ) (s : ∀ a : D.DiagramArc o, BandState (L a.1)) : R :=
  ∏ a : D.DiagramArc o, ((η ^ (τ a.2.1 * bandCharge (L a.1) (s a)) : Rˣ) : R)

/-- The matrix whose `Matrix.trace` is the band sum. -/
noncomputable def arcTransfer (L : D.Component → List ℕ) :
    Matrix (∀ a : D.DiagramArc o, BandState (L a.1))
      (∀ a : D.DiagramArc o, BandState (L a.1)) R :=
  Matrix.of fun s t => D.arcTurn o η τ L s * ∏ c, bandKernel η A φ (D.crossingKind o c)
    (L (D.componentOf (D.outDart o false c))) (L (D.componentOf (D.outDart o true c)))
    (s (D.inArc o c false)) (s (D.inArc o c true)) (t (D.outArc o c false)) (t (D.outArc o c true))

/-- The band sum is the trace of the transfer matrix of the arcs. -/
theorem sum_bandWeight_eq_trace (L : D.Component → List ℕ) :
    ∑ s : D.BandAssignment o L, D.bandWeight o η A φ τ L s =
      Matrix.trace (D.arcTransfer o η A φ τ L) := by
  refine Fintype.sum_equiv
    (Equiv.piCurry fun i (_ : D.ComponentArc o i) => BandState (L i)).symm _ _ fun s => ?_
  simp only [bandWeight, bandTurn, arcTransfer, arcTurn, diag_apply, Matrix.of_apply,
    Fintype.prod_sigma]
  rfl

variable {ι : D.Component → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  (e : ∀ i, ι i → ℕ)

/-- The states of the arcs in the basis of a splitting. -/
abbrev SplitState : Type :=
  ∀ a : D.DiagramArc o, Σ k, BandState [e a.1 k]

/-- The turning factor in the basis of a splitting. -/
def splitTurn (σ : D.SplitState o e) : R :=
  ∏ a : D.DiagramArc o, ((η ^ (τ a.2.1 * bandCharge [e a.1 (σ a).1] (σ a).2) : Rˣ) : R)

/-- The transfer matrix in the basis of a splitting: a strand keeps its colour at a crossing. -/
noncomputable def splitTransfer : Matrix (D.SplitState o e) (D.SplitState o e) R :=
  Matrix.of fun ρ σ => D.splitTurn o η τ e ρ * ∏ c, ∑ z, ∑ w,
    (if ρ (D.inArc o c false) = ⟨(σ (D.outArc o c false)).1, z⟩ ∧
        ρ (D.inArc o c true) = ⟨(σ (D.outArc o c true)).1, w⟩ then 1 else 0) *
      bandKernel η A φ (D.crossingKind o c) [e _ (σ (D.outArc o c false)).1]
        [e _ (σ (D.outArc o c true)).1] z w (σ (D.outArc o c false)).2 (σ (D.outArc o c true)).2

variable {D o η A φ τ e}

/-- The product over the arcs of matrices between their states. -/
def arcMatrix {W W' : D.DiagramArc o → Type} (F : ∀ a, Matrix (W a) (W' a) R) :
    Matrix (∀ a, W a) (∀ a, W' a) R :=
  Matrix.of fun s t => ∏ a, F a (s a) (t a)

/-- Matrices given arc by arc multiply arc by arc. -/
theorem arcMatrix_mul {W W' W'' : D.DiagramArc o → Type} [∀ a, Fintype (W' a)]
    (F : ∀ a, Matrix (W a) (W' a) R) (G : ∀ a, Matrix (W' a) (W'' a) R) :
    arcMatrix F * arcMatrix G = arcMatrix fun a => F a * G a := by
  classical
  ext s u
  simp only [arcMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum, prod_mul_distrib]

/-- The identity on each arc gives the identity matrix. -/
theorem arcMatrix_one {W : D.DiagramArc o → Type} [∀ a, DecidableEq (W a)] :
    arcMatrix (fun a => (1 : Matrix (W a) (W a) R)) = 1 := by
  ext s t
  simp only [arcMatrix, Matrix.of_apply, Matrix.one_apply, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun a _ => if_pos (h a)
  · obtain ⟨a, ha⟩ := not_forall.1 h
    exact prod_eq_zero (mem_univ a) (if_neg ha)

/-- Two band maps at a crossing. -/
theorem IsBandMap.crossing {Lu Lo Lu' Lo' : List ℕ} {Fu : BandState Lu → BandState Lu' → R}
    {Fo : BandState Lo → BandState Lo' → R} (hu : IsBandMap η A φ Lu Lu' Fu)
    (ho : IsBandMap η A φ Lo Lo' Fo) (pos : Bool) (u : BandState Lu) (v : BandState Lo)
    (x : BandState Lu') (y : BandState Lo') :
    ∑ s, ∑ t, bandKernel η A φ pos Lu Lo u v s t * (Fu s x * Fo t y) =
      ∑ z, ∑ w, Fu u z * Fo v w * bandKernel η A φ pos Lu' Lo' z w x y := by
  calc ∑ s, ∑ t, bandKernel η A φ pos Lu Lo u v s t * (Fu s x * Fo t y)
      = ∑ s, (∑ t, bandKernel η A φ pos Lu Lo u v s t * Fo t y) * Fu s x := by
        simp only [sum_mul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ s, (∑ w, Fo v w * bandKernel η A φ pos Lu Lo' u w s y) * Fu s x := by simp only [ho.over]
    _ = ∑ w, Fo v w * ∑ s, bandKernel η A φ pos Lu Lo' u w s y * Fu s x := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ w, Fo v w * ∑ z, Fu u z * bandKernel η A φ pos Lu' Lo' z w x y := by simp only [hu.under]
    _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {L : D.Component → List ℕ} {F : ∀ i, Matrix (BandState (L i)) (Σ k, BandState [e i k]) R}

/-- **Intertwining of the transfer matrices.** -/
theorem arcTransfer_mul_prod (hF : ∀ i k, IsBandMap η A φ (L i) [e i k] fun u s => F i u ⟨k, s⟩) :
    D.arcTransfer o η A φ τ L * arcMatrix (o := o) (fun a => F a.1) =
      arcMatrix (o := o) (fun a => F a.1) * D.splitTransfer o η A φ τ e := by
  classical
  ext s σ
  let f : ∀ c : D.Crossing, R := fun c => ∑ z, ∑ w,
    F _ (s (D.inArc o c false)) ⟨(σ (D.outArc o c false)).1, z⟩ *
      F _ (s (D.inArc o c true)) ⟨(σ (D.outArc o c true)).1, w⟩ *
      bandKernel η A φ (D.crossingKind o c) [e _ (σ (D.outArc o c false)).1]
        [e _ (σ (D.outArc o c true)).1] z w (σ (D.outArc o c false)).2 (σ (D.outArc o c true)).2
  trans D.arcTurn o η τ L s * ∏ c, f c
  · simp only [Matrix.mul_apply, arcTransfer, arcMatrix, Matrix.of_apply, mul_assoc]
    rw [← mul_sum]
    congr 1
    simp only [prod_arc_pairs (D.outArc o) (D.outArc_bijective o),
      ← prod_mul_distrib]
    rw [sum_pi_prod_pairs (W := fun a : D.DiagramArc o => BandState (L a.1)) (D.outArc o)
      (D.outArc_bijective o) fun c x y => bandKernel η A φ (D.crossingKind o c) _ _
        (s (D.inArc o c false)) (s (D.inArc o c true)) x y *
          (F _ x (σ (D.outArc o c false)) * F _ y (σ (D.outArc o c true)))]
    refine prod_congr rfl fun c _ => ?_
    exact IsBandMap.crossing (hF _ _) (hF _ _) _ _ _ (σ (D.outArc o c false)).2
      (σ (D.outArc o c true)).2
  · simp only [Matrix.mul_apply, splitTransfer, arcMatrix, Matrix.of_apply]
    have hturn : ∀ ρ : D.SplitState o e, (∏ a, F a.1 (s a) (ρ a)) * D.splitTurn o η τ e ρ =
        D.arcTurn o η τ L s * ∏ a, F a.1 (s a) (ρ a) := fun ρ => by
      simp only [splitTurn, arcTurn, ← prod_mul_distrib]
      refine prod_congr rfl fun a _ => ?_
      by_cases h : bandCharge (L a.1) (s a) = bandCharge [e a.1 (ρ a).1] (ρ a).2
      · rw [h, mul_comm]
      · have := (hF a.1 (ρ a).1).charge (s a) (ρ a).2 h
        rw [show F a.1 (s a) (ρ a) = 0 from this, zero_mul, mul_zero]
    simp only [← mul_assoc, hturn]
    simp only [mul_assoc, ← mul_sum]
    congr 1
    simp only [prod_arc_pairs (D.inArc o) (D.inArc_bijective o),
      ← prod_mul_distrib]
    rw [sum_pi_prod_pairs (W := fun a : D.DiagramArc o => Σ k, BandState [e a.1 k]) (D.inArc o)
      (D.inArc_bijective o) fun c p q =>
        F _ (s (D.inArc o c false)) p * F _ (s (D.inArc o c true)) q * ∑ z, ∑ w,
          (if p = ⟨(σ (D.outArc o c false)).1, z⟩ ∧ q = ⟨(σ (D.outArc o c true)).1, w⟩
            then 1 else 0) *
          bandKernel η A φ (D.crossingKind o c) [e _ (σ (D.outArc o c false)).1]
            [e _ (σ (D.outArc o c true)).1] z w (σ (D.outArc o c false)).2
              (σ (D.outArc o c true)).2]
    refine prod_congr rfl fun c _ => ?_
    simp only [f, mul_sum]
    rw [sum_comm_four]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp [ite_and, mul_assoc]

/-- The two transfer matrices have one `Matrix.trace`. -/
theorem trace_arcTransfer_eq {G : ∀ i, Matrix (Σ k, BandState [e i k]) (BandState (L i)) R}
    (hGF : ∀ i, G i * F i = 1) (hFG : ∀ i, F i * G i = 1)
    (hF : ∀ i k, IsBandMap η A φ (L i) [e i k] fun u s => F i u ⟨k, s⟩) :
    Matrix.trace (D.arcTransfer o η A φ τ L) = Matrix.trace (D.splitTransfer o η A φ τ e) := by
  classical
  have h1 : arcMatrix (o := o) (fun a => F a.1) * arcMatrix (o := o) (fun a => G a.1) = 1 := by
    rw [arcMatrix_mul]
    simp only [hFG]
    exact arcMatrix_one
  have h2 : arcMatrix (o := o) (fun a => G a.1) * arcMatrix (o := o) (fun a => F a.1) = 1 := by
    rw [arcMatrix_mul]
    simp only [hGF]
    exact arcMatrix_one
  calc Matrix.trace (D.arcTransfer o η A φ τ L)
      = Matrix.trace (D.arcTransfer o η A φ τ L * arcMatrix (o := o) (fun a => F a.1) *
          arcMatrix (o := o) (fun a => G a.1)) := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = Matrix.trace (D.splitTransfer o η A φ τ e * (arcMatrix (o := o) (fun a => G a.1) *
          arcMatrix (o := o) (fun a => F a.1))) := by
        rw [arcTransfer_mul_prod hF, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.mul_one]

omit [∀ i, Fintype (ι i)] in
/-- A weight of a state in the basis of a splitting vanishes unless the colours pass through
every crossing. -/
theorem fst_eq_of_diag_ne_zero {σ : D.SplitState o e}
    (h : D.splitTransfer o η A φ τ e σ σ ≠ 0) (c : D.Crossing) (b : Bool) :
    (σ (D.inArc o c b)).1 = (σ (D.outArc o c b)).1 := by
  by_contra hb
  refine h ?_
  simp only [splitTransfer, Matrix.of_apply]
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ c)
    (sum_eq_zero fun z _ => sum_eq_zero fun w _ => ?_))
  rw [if_neg fun hc => hb ?_, zero_mul]
  cases b
  · have h1 := congrArg Sigma.fst hc.1
    exact h1
  · have h2 := congrArg Sigma.fst hc.2
    exact h2

omit [∀ i, Fintype (ι i)] in
/-- The colour of a state of nonzero weight is constant along each component. -/
theorem fst_eq_of_component {σ : D.SplitState o e}
    (h : D.splitTransfer o η A φ τ e σ σ ≠ 0) {i : D.Component} (x y : D.ComponentArc o i) :
    (σ ⟨i, x⟩).1 = (σ ⟨i, y⟩).1 := by
  let P : D.Dart → D.Dart → Prop := fun d d' => D.componentOf d = D.componentOf d' ∧
    ∀ (i : D.Component) (x y : D.ComponentArc o i), (x.1 = d ∨ x.1 = D.edge d) →
      (y.1 = d' ∨ y.1 = D.edge d') → (σ ⟨i, x⟩).1 = (σ ⟨i, y⟩).1
  have hsame : ∀ (i : D.Component) (x y : D.ComponentArc o i) (d : D.Dart),
      (x.1 = d ∨ x.1 = D.edge d) → (y.1 = d ∨ y.1 = D.edge d) → x = y := by
    intro i x y d hx hy
    have hxo := x.2.1
    have hyo := y.2.1
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx] at hxo <;> rw [hy] at hyo
    · exact Subtype.ext (hx.trans hy.symm)
    · rw [o.out_edge, hxo] at hyo; simp at hyo
    · rw [o.out_edge, hyo] at hxo; simp at hxo
    · exact Subtype.ext (hx.trans hy.symm)
  have hP : ∀ d d', Relation.EqvGen (fun d d' => d' = D.edge d ∨ d' = D.opp d) d d' → P d d' := by
    intro d d' hdd
    induction hdd with
    | rel d d' hd =>
      rcases hd with rfl | rfl
      · refine ⟨(D.componentOf_edge d).symm, fun i x y hx hy => ?_⟩
        rw [D.edge_edge] at hy
        rw [hsame i x y d hx hy.symm]
      · refine ⟨(D.componentOf_opp d).symm, fun i x y hx hy => ?_⟩
        obtain ⟨c, b, hcb⟩ : ∃ c b, D.outDart o b c = d ∨ D.outDart o b c = D.opp d := by
          by_cases hd : o.out d = true
          · exact ⟨_, _, Or.inl (D.eq_outDart o hd).symm⟩
          · exact ⟨_, _, Or.inr (D.eq_outDart o (by rw [o.out_opp]; simpa using hd)).symm⟩
        have hi : D.componentOf (D.outDart o b c) = i := by
          rw [← x.2.2]
          rcases hx with hx | hx <;> rcases hcb with hcb | hcb <;>
            simp [hx, hcb, componentOf_edge, componentOf_opp]
        subst hi
        rcases hcb with hcb | hcb
        · rw [hsame _ x ⟨D.outDart o b c, D.out_outDart o b c, rfl⟩ d hx (Or.inl hcb),
            hsame _ y (D.inArc o c b).2 (D.opp d) hy (Or.inr (by simp [hcb]))]
          exact (fst_eq_of_diag_ne_zero h c b).symm
        · rw [hsame _ x (D.inArc o c b).2 d hx (Or.inr (by simp [hcb, D.opp_opp])),
            hsame _ y ⟨D.outDart o b c, D.out_outDart o b c, rfl⟩ (D.opp d) hy (Or.inl hcb)]
          exact fst_eq_of_diag_ne_zero h c b
    | refl d => exact ⟨rfl, fun i x y hx hy => by rw [hsame i x y d hx hy]⟩
    | symm d d' _ ih => exact ⟨ih.1.symm, fun i x y hx hy => (ih.2 i y x hy hx).symm⟩
    | trans d d' d'' _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun i x y hx hy => ?_⟩
      have hi : D.componentOf d' = i := by
        rw [← ih.1, ← x.2.2]
        rcases hx with hx | hx <;> simp [hx, componentOf_edge]
      by_cases hd : o.out d' = true
      · exact (ih.2 i x ⟨d', hd, hi⟩ hx (Or.inl rfl)).trans
          (ih'.2 i ⟨d', hd, hi⟩ y (Or.inl rfl) hy)
      · have hz : o.out (D.edge d') = true := by rw [o.out_edge]; simpa using hd
        have hzi : D.componentOf (D.edge d') = i := by rw [componentOf_edge, hi]
        exact (ih.2 i x ⟨D.edge d', hz, hzi⟩ hx (Or.inr rfl)).trans
          (ih'.2 i ⟨D.edge d', hz, hzi⟩ y (Or.inr rfl) hy)
  have hq : D.componentOf x.1 = D.componentOf y.1 := x.2.2.trans y.2.2.symm
  exact (hP _ _ (Quotient.exact (Sum.inl_injective hq))).2 i x y (Or.inl rfl) (Or.inl rfl)

/-- The sum of `η ^ (4 * charge)` over the states of a band. -/
theorem prod_map_loopWeight : ∀ L : List ℕ, (L.map (loopWeight η)).prod =
    ∑ s : BandState L, ((η ^ (4 * bandCharge L s) : Rˣ) : R)
  | [] => by simp [bandCharge]
  | j :: L => by
    rw [List.map_cons, List.prod_cons, prod_map_loopWeight L, Fintype.sum_prod_type, loopWeight,
      sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [bandCharge, mul_add, zpow_add, Units.val_mul]

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
/-- If bands split into strands, the product of their loop weights is the sum of the loop weights
of the strands. -/
theorem sum_loopWeight_split {κ : Type} [Fintype κ] [DecidableEq κ] (g : κ → ℕ) {L : List ℕ}
    (h : SplitsInto η A φ L g) :
    (L.map (loopWeight η)).prod = ∑ k, loopWeight η (g k) := by
  obtain ⟨F, G, hGF, hFG, hF⟩ := h
  have hk : ∀ k, loopWeight η (g k) =
      ∑ t : BandState [g k], ((η ^ (4 * bandCharge [g k] t) : Rˣ) : R) := fun k => by
    rw [← prod_map_loopWeight]
    simp
  simp only [prod_map_loopWeight, hk, ← Fintype.sum_sigma']
  have hcomm : Matrix.diagonal (fun s : BandState L => ((η ^ (4 * bandCharge L s) : Rˣ) : R)) * F =
      F * Matrix.diagonal (fun t : Σ k, BandState [g k] =>
        ((η ^ (4 * bandCharge [g t.1] t.2) : Rˣ) : R)) := by
    ext s t
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hs : bandCharge L s = bandCharge [g t.1] t.2
    · rw [hs, mul_comm]
    · rw [show F s t = 0 from (hF t.1).charge s t.2 hs, mul_zero, zero_mul]
  rw [← Matrix.trace_diagonal fun s : BandState L => ((η ^ (4 * bandCharge L s) : Rˣ) : R),
    ← Matrix.mul_one (Matrix.diagonal _), ← hFG, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, hGF, Matrix.mul_one, Matrix.trace_diagonal]

/-- **The band sum of split bands** is the sum over the choices of a strand for each component of
the band sums of single strands. -/
theorem bandSum_eq_sum_splitting (hL : ∀ i, SplitsInto η A φ (L i) (e i)) :
    D.bandSum o η A φ τ L = ∑ k : ∀ i, ι i, D.bandSum o η A φ τ fun i => [e i (k i)] := by
  classical
  have hloops : ∀ l : Fin D.loops, ((L (D.loopComponent l)).map (loopWeight η)).prod =
      ∑ kl, loopWeight η (e (D.loopComponent l) kl) := fun l => sum_loopWeight_split _ (hL _)
  choose F G hGF hFG hF using hL
  rw [bandSum, sum_bandWeight_eq_trace, trace_arcTransfer_eq hGF hFG hF]
  simp only [hloops, Fintype.prod_sum, Matrix.trace, Matrix.diag, bandSum]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  simp only [sum_mul]
  rw [← Fintype.sum_sigma' (fun (k : ∀ i, ι i) (s : D.BandAssignment o fun i => [e i (k i)]) =>
    D.bandWeight o η A φ τ (fun i => [e i (k i)]) s *
      ∏ l : Fin D.loops, ([e (D.loopComponent l) (k (D.loopComponent l))].map (loopWeight η)).prod)]
  symm
  refine Fintype.sum_of_injective
    (fun p : Σ k : ∀ i, ι i, D.BandAssignment o (fun i => [e i (k i)]) =>
      (((fun a => ⟨p.1 a.1, p.2 a.1 a.2⟩) : D.SplitState o e), fun l => p.1 (D.loopComponent l))) ?_ _ _
    (fun q hq => ?_) fun p => ?_
  · rintro ⟨k, s⟩ ⟨k', s'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : k = k' := by
      funext i
      rcases i with q | l
      · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
        by_cases hd : o.out d = true
        · exact congrArg Sigma.fst (congrFun h1 ⟨_, ⟨d, hd, rfl⟩⟩)
        · exact congrArg Sigma.fst (congrFun h1 ⟨_, ⟨D.edge d,
            by rw [o.out_edge]; simpa using hd, componentOf_edge D d⟩⟩)
      · exact congrFun h2 l
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    funext i a
    simpa using congrFun h1 ⟨i, a⟩
  · obtain ⟨σ, kl⟩ := q
    by_contra hne
    refine hq ?_
    have hσ : D.splitTransfer o η A φ τ e σ σ ≠ 0 := left_ne_zero_of_mul hne
    have hex : ∀ q, Nonempty (D.ComponentArc o (Sum.inl q)) := fun q => by
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      by_cases hd : o.out d = true
      · exact ⟨⟨d, hd, rfl⟩⟩
      · exact ⟨⟨D.edge d, by rw [o.out_edge]; simpa using hd, componentOf_edge D d⟩⟩
    let k : ∀ i, ι i
      | Sum.inl q => (σ ⟨_, (hex q).some⟩).1
      | Sum.inr l => kl l
    have hk : ∀ a : D.DiagramArc o, (σ a).1 = k a.1 := by
      rintro ⟨q | l, x⟩
      · exact fst_eq_of_component hσ x _
      · exact absurd x.2.2 (by simp [componentOf])
    have hv : ∀ a : D.DiagramArc o, ∃ v, σ a = ⟨k a.1, v⟩ := fun a => by
      have h := hk a
      generalize σ a = p at h ⊢
      obtain ⟨k', v⟩ := p
      dsimp only at h
      subst h
      exact ⟨v, rfl⟩
    choose v hv using hv
    exact ⟨⟨k, fun i x => v ⟨i, x⟩⟩, Prod.ext (funext fun a => (hv a).symm) rfl⟩
  · obtain ⟨k, s⟩ := p
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    congr 1
    simp only [bandWeight, bandTurn, bandCrossing, splitTransfer, splitTurn, Matrix.of_apply,
      Fintype.prod_sigma]
    congr 1
    refine prod_congr rfl fun c _ => ?_
    simp [ite_and, outUnder, outOver, inUnder, inOver]

end PD

end Diagram
