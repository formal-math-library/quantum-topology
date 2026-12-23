import Canon.Aarhus.Proofs.ForestClosureStack
import Canon.Aarhus.Proofs.GaussWick
import Canon.Bridge.Proofs.LMO.Contract
import Canon.Jacobi.GaussianIntegral

/-!
# The pairing with dual struts is a Wick sum

For a coloured diagram in which every edge at a leg ends at a trivalent vertex, gluing through
struts weighted by a matrix `A` as in the formal Gaussian integral is the Wick sum for `-A`.
Such a gluing closes no circle without vertices, so the value of a circle does not matter.

## Main results

* `Jacobi.Diagram.numJoinCircles_joinable_eq_zero`: no circles arise.
* `Jacobi.mk_strutPairing_eq_wick`: the pairing with dual struts, in the truncated algebra.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Jacobi

namespace Diagram

/-- Joining legs none of which is joined to a leg by an edge closes no circle. -/
theorem numJoinCircles_joinable_eq_zero {V L : Type} (D : Diagram V L) (h : D.LegsOnVertices)
    (σ : Equiv.Perm L) : numJoinCircles D.joinable σ = 0 := by
  have : IsEmpty (ClosedComponent D.joinable.mate (legGluing (V := V) (L := Empty) σ)) := ⟨by
    rintro ⟨c, hc⟩
    induction c using Quot.ind with
    | _ p =>
      rcases p with a | l | e
      · exact hc _ rfl rfl
      · obtain ⟨q, hq⟩ := h l
        refine hc (joinPort V L (Sum.inl q)) ?_ rfl
        have hmate := joinable_mate D (Sum.inr l)
        rw [hq] at hmate
        rw [← hmate, mk_arc]
        rfl
      · exact e.elim⟩
  exact Nat.card_of_isEmpty

end Diagram

variable {K : Type} [Field K] [CharZero K] {p : ℕ}

omit [CharZero K] in
/-- Gluing all legs of a graph without edges between legs does not depend on the value of a
circle. -/
theorem joinLegsCls_joinable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] (D : Diagram V L)
    (h : D.LegsOnVertices) (c c' : K) {σ : Equiv.Perm L} (hσ : Function.Involutive σ)
    (hne : ∀ l, σ l ≠ l) :
    joinLegsCls K c hσ hne (mapLegsCls K (Equiv.sumEmpty L Empty).symm (Space.legged K L (D.cls K))) =
      joinLegsCls K c' hσ hne
        (mapLegsCls K (Equiv.sumEmpty L Empty).symm (Space.legged K L (D.cls K))) := by
  rw [Space.legged_cls, mapLegsCls_cls, joinLegsCls_cls, joinLegsCls_cls, joinValue, joinValue,
    show numJoinCircles (D.toLegged.mapLegs (Equiv.sumEmpty L Empty).symm) σ = 0 from
      D.numJoinCircles_joinable_eq_zero h σ, pow_zero, pow_zero]

omit [CharZero K] in
/-- One term of the gluing through struts, in the other part of the library. -/
theorem legged_joinEnds {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] (D : Diagram V L)
    (h : D.LegsOnVertices) (δ : K) {m : ℕ} (e : Fin m × Bool ≃ L) (e' : L ≃ Fin m × Fin 2)
    (he : ∀ l, ((e.symm l).1, (finTwoEquiv.symm (e.symm l).2)) = e' l) :
    Space.legged K Empty (joinEnds m (Space.relabelLegs K e.symm (D.cls K))) =
      joinLegsCls K δ (LegPairing.congr e'.symm (LeggedGraph.strutPairing m)).2.1
        (LegPairing.congr e'.symm (LeggedGraph.strutPairing m)).2.2
        (mapLegsCls K (Equiv.sumEmpty L Empty).symm (Space.legged K L (D.cls K))) := by
  classical
  set σ : Equiv.Perm (Fin m × Bool) := Function.Involutive.toPerm flipEnds flipEnds_flipEnds
  have hσ : Function.Involutive σ := flipEnds_flipEnds
  have hne : ∀ l, σ l ≠ l := fun l => (isEmpty_fixed_flipEnds m).false ∘ fun hl => ⟨l, hl⟩
  have key : Space.legged K Empty (joinEnds m (Space.relabelLegs K e.symm (D.cls K))) =
      joinLegsCls K 0 hσ hne (mapLegsCls K (Equiv.sumEmpty _ Empty).symm
        (Space.legged K _ (Space.relabelLegs K e.symm (D.cls K)))) :=
    Space.legged_contract 0 σ hσ hne (Equiv.equivOfIsEmpty {l // flipEnds l = l} Empty) _
  rw [key, Space.legged_relabelLegs, ← joinLegsCls_joinable D h 0 δ, mapLegsCls_trans]
  set τ := LegPairing.congr e'.symm (LeggedGraph.strutPairing m)
  have hτ : ∀ l, e.symm (τ.1 l) = σ (e.symm l) := fun l => by
    obtain ⟨x, rfl⟩ := e'.symm.surjective l
    rw [LegPairing.congr_apply]
    have hx : ∀ y : Fin m × Fin 2, e.symm (e'.symm y) = (y.1, finTwoEquiv y.2) := fun y => by
      have h' := he (e'.symm y)
      rw [Equiv.apply_symm_apply] at h'
      conv_rhs => rw [← h']
      simp
    rw [hx, hx]
    refine Prod.ext rfl ?_
    change finTwoEquiv (Equiv.swap 0 1 x.2) = !finTwoEquiv x.2
    exact (by decide : ∀ k : Fin 2, finTwoEquiv (Equiv.swap 0 1 k) = !finTwoEquiv k) x.2
  refine Eq.trans ?_ ((joinLegsCls_mapLegsCls 0 τ.2.1 τ.2.2 hσ hne e.symm (Equiv.refl Empty) hτ
    _).trans (mapLegsCls_refl _))
  rw [mapLegsCls_trans]
  refine congrArg (joinLegsCls K 0 hσ hne)
    (LinearMap.congr_fun (congrArg (mapLegsCls K) (Equiv.ext fun l => ?_)) _)
  rfl

/-- **The pairing with dual struts is the Wick sum.** On a coloured diagram without edges between
legs, the pairing with `exp (-½ ∑ A x y • ∂_{xy})` is the Wick sum for `-A`, whatever the value of
a circle. -/
theorem mk_strutPairing_eq_wick (A : Matrix (Colour p) (Colour p) K) (δ : K) (n : ℕ)
    (D : TangleDiagram (Colour p)) (hD : D.graph.LegsOnVertices) :
    Space.Truncated.mk K n (strutPairing A (TangleSpace.of K (colourKinds p) D)) =
      wick (Space.leglessClass K n) δ (-A) (fun l => (D.legPlaces.symm l).1)
        (Space.legged K D.L (D.graph.cls K)) := by
  classical
  set c := fun l => (D.legPlaces.symm l).1
  set u := Space.legged K D.L (D.graph.cls K)
  have hsite : ∀ l, D.site l = c l := fun l => (TangleDiagram.site_eq D (D.mem_legs_site l)).symm
  rw [strutPairing, TangleSpace.lift_of, glueThroughStruts]
  set m := Fintype.card D.L / 2
  rw [wick, LinearMap.sum_apply, Finset.sum_eq_single m]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, wickTerm_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply]
    rw [map_smul, map_sum]
    let E : (Fin m × Bool ≃ D.L) ≃ (D.L ≃ Fin m × Fin 2) :=
      { toFun := fun e => e.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv.symm)
        invFun := fun e => (e.trans ((Equiv.refl _).prodCongr finTwoEquiv)).symm
        left_inv := fun e => Equiv.ext fun x => by simp [Prod.map]
        right_inv := fun e => Equiv.ext fun x => by simp [Prod.map] }
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_equiv E (fun _ => by simp) fun e _ => ?_
    have hterm : Space.leglessClass K n (joinLegsCls K δ
        (LegPairing.congr (E e).symm (LeggedGraph.strutPairing m)).2.1
        (LegPairing.congr (E e).symm (LeggedGraph.strutPairing m)).2.2
        (mapLegsCls K (Equiv.sumEmpty D.L Empty).symm u)) =
        Space.Truncated.mk K n (joinEnds m (Space.relabelLegs K e.symm (D.graph.cls K))) := by
      rw [← legged_joinEnds D.graph hD δ e (E e) fun l => rfl, Space.leglessClass_legged]
    have hprod : (∏ j, (-A) (c ((E e).symm (j, 0))) (c ((E e).symm (j, 1)))) =
        (-1) ^ m * ∏ j, A (D.site (e (j, false))) (D.site (e (j, true))) := by
      simp only [hsite, Matrix.neg_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hterm, hprod, map_smul, smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    have hc : gaussCoeff K m * (-1) ^ m = (-2 : K)⁻¹ ^ m / m.factorial := by
      rw [gaussCoeff, map_div₀, map_one, map_mul, map_natCast, map_pow, map_ofNat,
        show (-2 : K)⁻¹ = (-1) * 2⁻¹ by ring, mul_pow, inv_pow]
      field_simp
    rw [← hc]
    ring
  · intro j _ hj
    by_cases h2 : Fintype.card D.L = 2 * j
    · exact absurd (by omega) hj
    · rw [wickTerm_eq_zero _ _ _ h2, smul_zero, LinearMap.zero_apply]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_self _ _))) h

end Jacobi

end
