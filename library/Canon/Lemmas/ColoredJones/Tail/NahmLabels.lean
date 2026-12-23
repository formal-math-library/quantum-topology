/-
Labellings of the Tait graph as potentials of centred states.
-/
import Canon.ColoredJones.Tail.NahmSum
import Canon.Lemmas.ColoredJones.Tail.NahmPotential

/-!
# Labellings and centred states

A labelling `λ` of the circles of the all-`A` state and the faces of the Tait graph of an
alternating code is a potential on the regions: `λ p` on a face, `-λ v` on the region of a
circle.  For a connected code this makes the labellings in `Λ` correspond to the centred states,
and turns the quadratic form into the pairing, twice the linear form into half of the linear form
of a centred turning, and the denominators into the product over the ends.

## Main results

* `Diagram.PD.isState_labelState`, `Diagram.PD.labelState_injOn`, `Diagram.PD.exists_labelState`:
  the correspondence.
* `Diagram.PD.nahmA_eq_pairing`, `Diagram.PD.centredLinear_labelState`,
  `Diagram.PD.nahmDenominatorInv_eq`: the data of a labelling.
-/

open Finset
open ColoredJones.Tail

namespace Diagram

namespace PD

variable {D : PD}

/-- The potential of a labelling. -/
def labelPotential (D : PD) (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ)
    (d : D.Dart) : ℤ :=
  if hd : D.isOver d = false then l (Sum.inr (D.incidenceFace ⟨d, hd⟩))
  else -l (Sum.inl (D.dartCircle (fun _ : Fin D.numCrossings => false) d))

/-- The value of a labelling at a numbered incidence. -/
def labelState (D : PD) (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ)
    (e : D.Crossing × Fin 2) : ℕ :=
  (l (Sum.inl (D.incidenceVertex (D.underEquiv e))) +
    l (Sum.inr (D.incidenceFace (D.underEquiv e)))).toNat

section Basic

variable (h : D.IsAlternating)
  (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ)
include h

/-- The potential of a labelling is constant on the regions. -/
theorem labelPotential_nextCorner (d : D.Dart) :
    D.labelPotential l (D.rot (D.edge d)) = D.labelPotential l d := by
  have hov : D.isOver (D.rot (D.edge d)) = D.isOver d := by
    rw [isOver_rot_eq_not, h, Bool.not_not]
  cases hd : D.isOver d
  · rw [labelPotential, labelPotential, dif_pos (by rw [hov, hd]), dif_pos hd]
    refine congrArg (fun p => l (Sum.inr p)) (Quotient.sound ?_)
    show D.nextCorner.SameCycle (D.rot (D.edge d)) d
    rw [← nextCorner_apply, Equiv.Perm.sameCycle_apply_left]
  · rw [labelPotential, labelPotential, dif_neg (by rw [hov, hd]; simp), dif_neg (by simp [hd]),
      ← smooth_isOver D (D.edge d) (b := false) (by rw [h, hd]; rfl), dartCircle_smooth_self,
      dartCircle_edge_self]

omit h in
/-- The potential at an under dart. -/
theorem labelPotential_underEnd (e : D.Crossing × Fin 2) :
    D.labelPotential l (D.underEnd e) = l (Sum.inr (D.incidenceFace (D.underEquiv e))) :=
  dif_pos (isOver_underEnd e)

/-- The potential at the far end of the arc of an under dart. -/
theorem labelPotential_edge_underEnd (e : D.Crossing × Fin 2) :
    D.labelPotential l (D.edge (D.underEnd e)) =
      -l (Sum.inl (D.incidenceVertex (D.underEquiv e))) := by
  rw [labelPotential, dif_neg (by simp [h (D.underEnd e), isOver_underEnd]), dartCircle_edge_self]
  rfl

/-- A circle of the successor is a circle of the all-`A` state. -/
theorem incidenceVertex_eq_iff {e e' : D.Crossing × Fin 2} :
    D.incidenceVertex (D.underEquiv e) = D.incidenceVertex (D.underEquiv e') ↔
      (centredSucc h).SameCycle e e' := by
  constructor
  · intro hv
    refine (CombinatorialMapB.sameCycle_map_iff edge_underEnd_injective
      (fun a => nextCorner_edge_underEnd h a)).1 (h.sameCycle_of_dartCircle_eq (k := true)
        (by simp [h (D.underEnd e), isOver_underEnd])
        (by simp [h (D.underEnd e'), isOver_underEnd]) ?_)
    simp only [dartCircle_edge_self]
    exact hv
  · refine fun hs => CombinatorialMapB.eq_of_sameCycle (θ := centredSucc h)
      (o := fun a => D.incidenceVertex (D.underEquiv a)) (fun a => ?_) hs
    show D.dartCircle _ (D.underEnd (centredSucc h a)) = D.dartCircle _ (D.underEnd a)
    rw [underEnd_centredSucc, dartCircle_edge_self,
      ← smooth_isOver D (D.underEnd a) (b := false) (isOver_underEnd a), dartCircle_smooth_self]

end Basic

/-- Every circle of the all-`A` state is that of an incidence, when every component meets a
crossing. -/
theorem incidenceVertex_surjective (h : D.IsAlternating) (hl : D.loops = 0) :
    Function.Surjective D.incidenceVertex := by
  intro v
  rcases D.exists_eq_dartCircle_or_eq_loopCircle _ v with ⟨d, rfl⟩ | ⟨i, -⟩
  · cases hd : D.isOver d
    · exact ⟨⟨d, hd⟩, rfl⟩
    · exact ⟨⟨D.edge d, by rw [h, hd]; rfl⟩, dartCircle_edge_self D _ d⟩
  · exact (Fin.cast hl i).elim0

section Lattice

variable (h : D.IsAlternating) {p₀ : D.TaitFace}
  {l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ}
  (hlat : l ∈ D.nahmLattice p₀)
include hlat

/-- The sum of the labels of an incidence is its value. -/
theorem cast_labelState (e : D.Crossing × Fin 2) :
    (D.labelState l e : ℤ) = l (Sum.inl (D.incidenceVertex (D.underEquiv e))) +
      l (Sum.inr (D.incidenceFace (D.underEquiv e))) := by
  refine Int.toNat_of_nonneg (hlat.2 _ _ ?_)
  exact card_pos.2 ⟨D.underEquiv e, by simp⟩

include h in
/-- The state of a labelling is the jump of its potential. -/
theorem labelState_eq_jump (e : D.Crossing × Fin 2) :
    (D.labelState l e : ℤ) =
      D.labelPotential l (D.underEnd e) - D.labelPotential l (D.edge (D.underEnd e)) := by
  rw [cast_labelState hlat, labelPotential_underEnd, labelPotential_edge_underEnd h]
  ring

/-- The state of a labelling in `Λ` is centred. -/
theorem isState_labelState : Centred.IsState (centredSucc h) (D.labelState l) :=
  isState_of_potential (labelPotential_nextCorner h l) h (labelState_eq_jump h hlat)

end Lattice

/-- Different labellings in `Λ` have different states. -/
theorem labelState_injOn (h : D.IsAlternating) (hP : D.numPieces = 1) (hl : D.loops = 0)
    (p₀ : D.TaitFace) : Set.InjOn D.labelState (D.nahmLattice p₀) := by
  intro l hlat l' hlat' he
  obtain ⟨e₀, rfl⟩ : ∃ e, D.incidenceFace (D.underEquiv e) = p₀ := by
    obtain ⟨i, hi⟩ := Quotient.mk_surjective p₀
    exact ⟨D.underEquiv.symm i, by rw [Equiv.apply_symm_apply]; exact hi⟩
  have hg := potential_unique (O := D.underEnd e₀) h hP (labelPotential_nextCorner h l)
    (labelPotential_nextCorner h l')
    (by rw [labelPotential_underEnd, labelPotential_underEnd, hlat.1, hlat'.1])
    fun e => by rw [← labelState_eq_jump h hlat, ← labelState_eq_jump h hlat', he]
  funext x
  rcases x with v | p
  · obtain ⟨i, rfl⟩ := incidenceVertex_surjective h hl v
    obtain ⟨e, rfl⟩ := D.underEquiv.surjective i
    have := congrFun hg (D.edge (D.underEnd e))
    rw [labelPotential_edge_underEnd h, labelPotential_edge_underEnd h] at this
    omega
  · obtain ⟨i, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨e, rfl⟩ := D.underEquiv.surjective i
    have := congrFun hg (D.underEnd e)
    rwa [labelPotential_underEnd, labelPotential_underEnd] at this

/-- **Every centred state comes from a labelling in `Λ`.** -/
theorem exists_labelState (h : D.IsAlternating) (hl : D.loops = 0)
    (p₀ : D.TaitFace) {u : D.Crossing × Fin 2 → ℕ} (hu : Centred.IsState (centredSucc h) u) :
    ∃ l ∈ D.nahmLattice p₀, D.labelState l = u := by
  obtain ⟨i₀, rfl⟩ := Quotient.mk_surjective p₀
  obtain ⟨g₀, hg₀, hgu₀⟩ := exists_potential h hu
  obtain ⟨g, hg, hgO, hgu⟩ : ∃ g : D.Dart → ℤ, (∀ d, g (D.rot (D.edge d)) = g d) ∧ g i₀.1 = 0 ∧
      ∀ e, (u e : ℤ) = g (D.underEnd e) - g (D.edge (D.underEnd e)) :=
    ⟨fun d => g₀ d - g₀ i₀.1, fun d => by simp only [hg₀], sub_self _,
      fun e => by rw [hgu₀]; ring⟩
  choose r hr using incidenceVertex_surjective h hl
  let gp : D.TaitFace → ℤ :=
    Quotient.lift (fun i => g i.1) fun _ _ hij => apply_eq_of_sameCycle hg hij
  let l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ :=
    Sum.elim (fun v => -g (D.edge (r v).1)) gp
  have hV : ∀ e, g (D.edge (r (D.incidenceVertex (D.underEquiv e))).1) =
      g (D.edge (D.underEnd e)) := fun e => by
    refine apply_eq_of_sameCycle hg (h.sameCycle_of_dartCircle_eq (k := true)
      (by simp [h _, (r _).2]) (by simp [h (D.underEnd e), isOver_underEnd]) ?_)
    simp only [dartCircle_edge_self]
    exact hr _
  have hval : ∀ e, l (Sum.inl (D.incidenceVertex (D.underEquiv e))) +
      l (Sum.inr (D.incidenceFace (D.underEquiv e))) = u e := fun e => by
    rw [hgu e]
    show -g (D.edge (r _).1) + g (D.underEnd e) = _
    rw [hV]
    ring
  refine ⟨l, ⟨hgO, fun v p hm => ?_⟩, funext fun e => ?_⟩
  · obtain ⟨i, hi⟩ := card_pos.1 hm
    obtain ⟨rfl, rfl⟩ := (mem_filter.1 hi).2
    obtain ⟨e, rfl⟩ := D.underEquiv.surjective i
    rw [hval]
    exact Int.natCast_nonneg _
  · rw [labelState, hval, Int.toNat_natCast]

/-! ### Sums over incidences -/

/-- A sum over circles weighted by their degrees is a sum over the incidences. -/
theorem sum_degree_inl (F : (D.Circle fun _ : Fin D.numCrossings => false) → ℤ) :
    ∑ v, (D.incidenceDegree (Sum.inl v) : ℤ) * F v =
      ∑ e, F (D.incidenceVertex (D.underEquiv e)) := by
  rw [Equiv.sum_comp D.underEquiv fun i => F (D.incidenceVertex i),
    ← sum_fiberwise univ D.incidenceVertex]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (g := fun _ => F v) fun i hi => by rw [(mem_filter.1 hi).2], sum_const,
    nsmul_eq_mul]
  rfl

/-- A sum over faces weighted by their degrees is a sum over the incidences. -/
theorem sum_degree_inr (F : D.TaitFace → ℤ) :
    ∑ p, (D.incidenceDegree (Sum.inr p) : ℤ) * F p =
      ∑ e, F (D.incidenceFace (D.underEquiv e)) := by
  rw [Equiv.sum_comp D.underEquiv fun i => F (D.incidenceFace i),
    ← sum_fiberwise univ D.incidenceFace]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (g := fun _ => F v) fun i hi => by rw [(mem_filter.1 hi).2], sum_const,
    nsmul_eq_mul]
  rfl

/-- A sum over circles and faces weighted by their multiplicities is a sum over the
incidences. -/
theorem sum_mult (F : (D.Circle fun _ : Fin D.numCrossings => false) → D.TaitFace → ℤ) :
    ∑ v, ∑ p, (D.incidenceMult v p : ℤ) * F v p =
      ∑ e, F (D.incidenceVertex (D.underEquiv e)) (D.incidenceFace (D.underEquiv e)) := by
  rw [Equiv.sum_comp D.underEquiv fun i => F (D.incidenceVertex i) (D.incidenceFace i),
    ← sum_fiberwise univ D.incidenceVertex]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_fiberwise _ D.incidenceFace]
  refine sum_congr rfl fun p _ => ?_
  rw [filter_filter, sum_congr rfl (g := fun _ => F v p)
    fun i hi => by rw [(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2], sum_const, nsmul_eq_mul]
  rfl

/-- The product over circles and faces of powers by multiplicities is the product over the
incidences. -/
theorem nahmDenominatorInv_eq
    (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) :
    D.nahmDenominatorInv l =
      ∏ e, PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X (D.labelState l e)) 1 := by
  unfold nahmDenominatorInv labelState
  rw [Equiv.prod_comp D.underEquiv fun i => PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X
    (l (Sum.inl (D.incidenceVertex i)) + l (Sum.inr (D.incidenceFace i))).toNat) 1,
    ← prod_fiberwise univ D.incidenceVertex]
  refine prod_congr rfl fun v _ => ?_
  rw [← prod_fiberwise _ D.incidenceFace]
  refine prod_congr rfl fun p _ => ?_
  rw [filter_filter, prod_congr rfl (g := fun _ => PowerSeries.invOfUnit
    (qPochhammerSelf PowerSeries.X (l (Sum.inl v) + l (Sum.inr p)).toNat) 1)
    fun i hi => by rw [(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2], prod_const]
  rfl

/-! ### The two forms -/

variable (h : D.IsAlternating) {p₀ : D.TaitFace}
  {l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ}
  (hlat : l ∈ D.nahmLattice p₀)
include hlat

/-- **The quadratic form is the pairing.** -/
theorem nahmA_eq_pairing :
    D.nahmA l = Centred.pairing (centredSucc h) (D.labelState l) := by
  rw [pairing_eq_potential (labelPotential_nextCorner h l) h (labelState_eq_jump h hlat)]
  simp only [labelPotential_underEnd, labelPotential_edge_underEnd h]
  set a := fun e : D.Crossing × Fin 2 => l (Sum.inl (D.incidenceVertex (D.underEquiv e))) with ha
  have hc : ∀ c, (l (Sum.inl (D.dartCircle (fun _ => false) (c, 0))) -
      l (Sum.inl (D.dartCircle (fun _ => false) (c, 2)))) ^ 2 = (a (c, 0) - a (c, 1)) ^ 2 := by
    intro c
    have hp := D.sym2_dartCircle_opp (fun _ => false) c (D.underEnd (c, 0)).2
    have e0 : D.dartCircle (fun _ => false) (c, (D.underEnd (c, 0)).2) =
        D.incidenceVertex (D.underEquiv (c, 0)) := rfl
    have e1 : D.dartCircle (fun _ => false) (c, (D.underEnd (c, 0)).2 + 2) =
        D.incidenceVertex (D.underEquiv (c, 1)) := by
      show D.dartCircle _ (D.opp (D.underEnd (c, 0))) = D.dartCircle _ (D.underEnd (c, 1))
      rw [← underEnd_other]
      rfl
    rw [e0, e1] at hp
    rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [ha, ← h1, ← h2]
    ring
  unfold nahmA
  rw [Fintype.sum_sum_type, sum_degree_inl fun v => l (Sum.inl v) ^ 2,
    sum_degree_inr fun p => l (Sum.inr p) ^ 2, sum_congr rfl fun c _ => hc c]
  simp only [mul_assoc]
  rw [sum_mult fun v p => l (Sum.inl v) * l (Sum.inr p)]
  have hsq : ∑ e, a e ^ 2 = ∑ c, (a (c, 0) ^ 2 + a (c, 1) ^ 2) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ => Fin.sum_univ_two _
  have hsub : ∑ c, (a (c, 0) - a (c, 1)) ^ 2 =
      ∑ c, (a (c, 0) ^ 2 + a (c, 1) ^ 2) - 2 * ∑ c, -a (c, 0) * -a (c, 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by ring
  have hneg : ∑ e, l (Sum.inr (D.incidenceFace (D.underEquiv e))) * -a e =
      -∑ e, a e * l (Sum.inr (D.incidenceFace (D.underEquiv e))) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun e _ => by ring
  simp only [ha] at hsq hsub hneg
  rw [hsq, hsub, hneg]
  ring

include h in
/-- **Half of the linear form of a centred turning is twice the linear form of the Nahm sum.** -/
theorem centredLinear_labelState (hl : D.loops = 0) {τ : D.Dart → ℤ} {O : D.Dart}
    (hτ : D.IsCentredTurning τ) (hout : ∀ d, ¬ D.nextCorner.SameCycle O d →
      CombinatorialMapB.cycleSum D.nextCorner (fun e => τ e - 1) d = -4)
    (hO : D.isOver O = false) (hp₀ : D.incidenceFace ⟨O, hO⟩ = p₀) :
    D.centredLinear τ (D.labelState l) = 2 * D.nahmTwiceB l := by
  classical
  set V := fun e => D.incidenceVertex (D.underEquiv e)
  set F := fun e => D.incidenceFace (D.underEquiv e)
  have hcirc : ∀ v, ∑ e with V e = v, (1 + τ (D.underEnd e)) = 4 := fun v => by
    obtain ⟨i, rfl⟩ := incidenceVertex_surjective h hl v
    obtain ⟨e₀, rfl⟩ := D.underEquiv.surjective i
    rw [← cycleSum_centred h hτ e₀, CombinatorialMapB.cycleSum]
    refine sum_congr (filter_congr fun e _ => ?_) fun _ _ => rfl
    exact (eq_comm).trans (incidenceVertex_eq_iff h)
  have hface : ∀ p, p ≠ p₀ →
      ∑ e with F e = p, (1 + τ (D.underEnd e)) = 2 * (D.incidenceDegree (Sum.inr p) : ℤ) - 4 := by
    intro p hp
    obtain ⟨e₀, rfl⟩ : ∃ e, F e = p := by
      obtain ⟨i, hi⟩ := Quotient.mk_surjective p
      exact ⟨D.underEquiv.symm i, by simp only [F, Equiv.apply_symm_apply]; exact hi⟩
    have hiff : ∀ e, F e = F e₀ ↔ D.nextCorner.SameCycle (D.underEnd e₀) (D.underEnd e) :=
      fun e => ⟨fun he => (Quotient.exact he : D.nextCorner.SameCycle _ _).symm,
        fun hs => Quotient.sound hs.symm⟩
    have hdeg : (D.incidenceDegree (Sum.inr (F e₀)) : ℤ) = ∑ e with F e = F e₀, (1 : ℤ) := by
      have hd := sum_degree_inr fun q => if q = F e₀ then (1 : ℤ) else 0
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at hd
      rw [hd, sum_filter]
    have h1 := hout (D.underEnd e₀) fun hs => hp (hp₀ ▸ Quotient.sound hs.symm)
    rw [CombinatorialMapB.cycleSum, sum_filter,
      sum_darts] at h1
    have h2 : ∀ e, ¬ D.nextCorner.SameCycle (D.underEnd e₀) (D.rot (D.underEnd e)) := fun e hs => by
      have := h.isOver_eq_of_sameCycle hs
      rw [isOver_rot_eq_not, isOver_underEnd, isOver_underEnd] at this
      simp at this
    simp only [h2, if_false, add_zero, ← hiff, ← sum_filter] at h1
    rw [hdeg, show ∑ e with F e = F e₀, (1 + τ (D.underEnd e)) =
      ∑ e with F e = F e₀, (τ (D.underEnd e) - 1) + 2 * ∑ e with F e = F e₀, (1 : ℤ) by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring, h1]
    ring
  have hsplit : D.centredLinear τ (D.labelState l) =
      ∑ v, (∑ e with V e = v, (1 + τ (D.underEnd e))) * l (Sum.inl v) +
        ∑ p, (∑ e with F e = p, (1 + τ (D.underEnd e))) * l (Sum.inr p) := by
    simp only [sum_mul]
    rw [sum_congr rfl fun v _ => sum_congr rfl (g := fun e =>
        (1 + τ (D.underEnd e)) * l (Sum.inl (V e))) fun e he => by rw [(mem_filter.1 he).2],
      sum_fiberwise univ V fun e => (1 + τ (D.underEnd e)) * l (Sum.inl (V e)),
      sum_congr rfl fun p _ => sum_congr rfl (g := fun e =>
        (1 + τ (D.underEnd e)) * l (Sum.inr (F e))) fun e he => by rw [(mem_filter.1 he).2],
      sum_fiberwise univ F fun e => (1 + τ (D.underEnd e)) * l (Sum.inr (F e)), ← sum_add_distrib]
    show ∑ e, (1 + τ (D.underEnd e)) * (D.labelState l e : ℤ) = _
    exact sum_congr rfl fun e _ => by rw [cast_labelState hlat]; ring
  rw [hsplit, nahmTwiceB, mul_add, mul_sum, mul_sum, mul_sum]
  refine congrArg₂ _ (sum_congr rfl fun v _ => ?_) (sum_congr rfl fun p _ => ?_)
  · rw [hcirc v]
    ring
  · by_cases hp : p = p₀
    · rw [hp, hlat.1]
      ring
    · rw [hface p hp]
      ring

end PD

end Diagram
