/-
One formal value of a sweep and the opposite sweep.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.TwistValues
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.FrozenTwins
import Canon.Lemmas.Lasagna.CableBraid.Slide.EventOrders
import Canon.Lemmas.Lasagna.CableBraid.Slide.PassageParity

/-!
# The events of a sweep

The mirror images of the links of a sweep and of the opposite sweep have one shadow and the same
ends.  The shadow is in general position except at the birth and the death, where the pair is in
opposite orders, and at the passages, evenly many, where the pair is in opposite orders and the
third parallel is outside it.  So the two sweeps have one formal value.

## Main results

* `Lasagna.CableBraid.Exchange.Sweep.IsFine.hasTwinValue`.
-/

noncomputable section

open scoped Manifold ContDiff ComplexConjugate
open Diagram Set Knot

namespace Lasagna.CableBraid.Exchange.Sweep

variable {m n : ℕ} {W : Winding m} {X : Exchange W n} {S : X.Sweep} {η σ γ d : ℝ}

/-- The vertical projection forgets the mirror. -/
theorem vertProj_mirrorMap (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj (mirrorMap x) = vertProj x := by
  ext k
  fin_cases k <;> simp [vertProj, mirrorMap_apply]

/-- The mirror negates the height of a winding curve. -/
theorem mirrorMap_curve_two (V : Winding n) (a : Fin n) (θ : ℝ) :
    mirrorMap (V.curve a θ) 2 = -V.height a θ := by
  simp [mirrorMap_apply, Winding.curve, Braid.ClosedBraid.cyl]

/-- The states of a sweep are embedded. -/
theorem IsFine.isEmbedded (h : S.IsFine η σ γ d) (u : ℝ) : (S.winding u).IsEmbedded :=
  Parallels.isEmbedded (h.isSmall u).toIsClose h.windows fun _ _ _ hc hne =>
    State.offset_ne (S.state u) hc hne

/-- Where the turn rests the two sweeps are equal. -/
theorem curve_opposite_of_sq_turn_eq_one {u : ℝ} (hu : ∀ τ, S.profile.turn u τ ^ 2 = 1) :
    (S.opposite.winding u).curve = (S.winding u).curve := by
  refine Parallels.curve_congr (P := (S.opposite.state u).parallels) rfl rfl
    (funext fun a => funext fun τ => (S.offset_opposite u a τ).trans (Complex.conj_eq_iff_im.2 ?_))
  show ((S.state u).offset a τ).im = 0
  have h0 : (X.turnPoint ((S.state u).turn τ)).im = 0 := by
    show (X.liftSign : ℝ) * (1 - S.profile.turn u τ ^ 2) = 0
    rw [hu, sub_self, mul_zero]
  by_cases h1 : a = X.fst
  · simp [h1, State.offset_fst, h0]
  by_cases h2 : a = X.snd
  · simp [h2, State.offset_snd, h0]
  · simp [State.offset_of_ne _ h1 h2]

/-- **A sweep and the opposite sweep have one formal value.** -/
theorem IsFine.hasTwinValue (h : S.IsFine η σ γ d) : HasTwinValue S := by
  intro n₀ n₁ L₀ L₁ e₀ e₁ hL₀ hL₁ T T' hT hT'
  have h' := S.isFine_opposite h
  let Φ := fun u => (S.state u).parallels.mirrorLink (h.isEmbedded u)
  let Φ' := fun u => (S.opposite.state u).parallels.mirrorLink (h'.isEmbedded u)
  have hsm : ∀ {Y : Exchange W n} (R : Y.Sweep)
      (hR : ∀ u, (R.state u).parallels.winding.IsEmbedded) (a : Fin n),
      ContDiff ℝ ∞ fun q : ℝ × ℝ => (R.state q.1).parallels.mirrorLink (hR q.1) a q.2 :=
    fun R _ a => Parallels.contDiff_mirror_curve (fun t => (R.state t).parallels) (fun _ => rfl)
      (fun _ => rfl) (State.contDiff_offset_family R.state contDiff_const R.profile.contDiff_turn) a
  have hvp : ∀ u i τ, vertProj (Φ u i τ) = vertProj ((S.winding u).curve i τ) := fun u i τ =>
    vertProj_mirrorMap _
  have hc : (fun u l x => vertProj (Φ u l x)) =
      fun u l x => vertProj ((S.winding u).curve l x) := funext₂ fun u l => funext (hvp u l)
  have hsh : ∀ u i τ, vertProj (Φ' u i τ) = vertProj (Φ u i τ) := fun u i τ => by
    rw [hvp]
    refine (vertProj_mirrorMap _).trans ?_
    show vertProj ((S.opposite.winding u).curve i τ) = _
    simp [vertProj, Winding.curve, Braid.ClosedBraid.cyl, S.radius_opposite u, S.turns_opposite u]
  have hz : ∀ u a θ, Φ u a θ 2 = -(S.winding u).height a θ := fun u a θ =>
    mirrorMap_curve_two _ _ _
  have hz' : ∀ u a θ, Φ' u a θ 2 = -(S.opposite.winding u).height a θ := fun u a θ =>
    mirrorMap_curve_two _ _ _
  obtain ⟨δ, hδ, hlo, hhi⟩ := S.profile.exists_still
  have heq : ∀ u v, (∀ τ, S.profile.turn u τ = S.profile.turn v τ) →
      (∀ τ, S.profile.turn v τ ^ 2 = 1) → Φ u = Φ v ∧ Φ' u = Φ v := fun u v he hv => by
    have e1 : S.state u = S.state v := by simp only [Sweep.state, funext he]
    have e2 : (S.winding u).curve = (S.winding v).curve := by simp only [Sweep.winding, e1]
    have e3 := curve_opposite_of_sq_turn_eq_one (S := S) (u := u) fun τ => by rw [he, hv]
    constructor <;> refine Knot.Link.ext fun i θ => congrArg mirrorMap ?_
    exacts [congrFun (congrFun e2 i) θ, congrFun (congrFun (e3.trans e2) i) θ]
  obtain ⟨ub, ud, hub, hbd, hud, -, -, hset, hlt⟩ := S.profile.exists_contacts
  have hfin := h.finite_passages
  have hmem : ∀ u, |S.profile.level u| = 1 ↔ u = ub ∨ u = ud := fun u => by
    simpa using Set.ext_iff.1 hset u
  refine Knot.LinkCobordism.exists_isFormalValue_of_twinEvents (Φ := Φ) (Φ' := Φ')
    (hsm S h.isEmbedded) (hsm S.opposite h'.isEmbedded) hsh hδ
    (fun t ht => heq t 0 (fun τ => by rw [hlo t ht, hlo 0 hδ])
      fun τ => by rw [hlo 0 hδ]; norm_num)
    (fun t ht => heq t 1 (fun τ => by rw [hhi t ht, hhi 1 (by linarith)])
      fun τ => by rw [hhi 1 (by linarith)]; norm_num)
    e₀ e₁ hL₀ hL₁ T T'
    (fun x t => (hT x t).trans (Parallels.mem_carrier_mirrorLink_iff _ _).symm)
    (fun x t => (hT' x t).trans (Parallels.mem_carrier_mirrorLink_iff _ _).symm)
    hub hbd hud (P := hfin.toFinset) (fun p hp => ?_) ?_ (fun u hu₁ hu₂ hu₃ => ?_)
    (fun u hu => ?_) (fun u hu => ?_)
  · obtain ⟨k, υ, hk⟩ := hfin.mem_toFinset.1 hp
    exact (hlt p).1 (h.eq_movingEnd hk.2.2 (S.profile.turn_ends_eq_zero hk.1).2).1
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h.even_ncard_passages
  · obtain ⟨D, hD⟩ := ((S.winding u).exists_isProjectionOf_link_iff (h.isEmbedded u)).2
      (isGeneric h (fun e => ((hmem u).1 e).elim hu₁ hu₂)
        fun k υ hk => hu₃ (hfin.mem_toFinset.2 ⟨k, υ, hk⟩))
    simpa only [hvp, Winding.link_apply] using Diagram.isGenericOn_of_isProjectionOf hD fun _ _ => rfl
  · obtain ⟨i, j, s, t, hT₂, ho⟩ := h.exists_tangencyTime_orders ((hmem u).2 hu)
    refine ⟨i, j, s, t, by rw [hc]; exact hT₂, ?_⟩
    simp only [hz, hz', neg_lt_neg_iff]
    exact ho
  · obtain ⟨k, υ, hk⟩ := hfin.mem_toFinset.1 hu
    obtain ⟨i, j, l, s, t, r, hT₃, o₁, o₂, o₃, o₄⟩ := h.exists_tripleTime_orders hk
    refine ⟨i, j, l, s, t, r, by rw [hc]; exact hT₃, ?_⟩
    simp only [hz, hz', neg_lt_neg_iff]
    exact ⟨o₁, o₂, o₃, o₄⟩

end Lasagna.CableBraid.Exchange.Sweep

end
