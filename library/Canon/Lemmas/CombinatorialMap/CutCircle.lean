import Canon.Lemmas.Perm.SeparatingSwaps
import Canon.Lemmas.Perm.CycleTransfer
import Canon.Lemmas.StateCircles.RewirePartner
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.CombinatorialMap.OrbitCount

/-!
# A connected plane map cut along a circle

A circle crosses a connected combinatorial map `(σ, α)` of genus zero in `n` arcs, no two
crossing points on one arc.  Inside and outside, the ends of the cut arcs are gathered at one new
vertex each.  If neighbouring crossing points lie on one face and no three segments of the circle
on the same one, the map so obtained again satisfies Euler's formula
(`CombinatorialMapB.CircleCut.euler`).  Consequently the strands of a smoothing of the inside
pair the points on the circle without crossing
(`CombinatorialMapB.CircleCut.not_interlaced`).
-/

namespace CombinatorialMapB

open Equiv

variable {H : Type*}

/-- A circle crossing the map `(σ, α)` in `n` points, no two on one arc, given by the inner ends of
the arcs crossed. -/
structure CircleArcs (σ α : Perm H) (n : ℕ) where
  /-- Whether a dart lies inside the circle. -/
  inside : H → Bool
  /-- The inner ends of the arcs that are crossed. -/
  innerEnd : Fin n → H
  /-- The inner ends are different. -/
  innerEnd_injective : Function.Injective innerEnd
  /-- The darts at one vertex lie on one side. -/
  inside_rot : ∀ d, inside (σ d) = inside d
  /-- The inner ends are inside. -/
  inside_innerEnd : ∀ k, inside (innerEnd k) = true
  /-- The other ends of the arcs crossed are outside. -/
  inside_edge_innerEnd : ∀ k, inside (α (innerEnd k)) = false
  /-- No other arc crosses the circle. -/
  edge_crossing : ∀ d, inside (α d) ≠ inside d → ∃ k, d = innerEnd k ∨ d = α (innerEnd k)

/-- A circle crossing the map `(σ, α)` in `n` points, given by the inner ends of the arcs
crossed, counterclockwise. -/
structure CircleCut (σ α : Perm H) (n : ℕ) extends CircleArcs σ α n where
  /-- A segment of the circle lies in one face. -/
  sameFace : ∀ k, (σ * α).SameCycle (α (innerEnd k)) (innerEnd (finRotate n k))
  /-- No three segments lie in the same face. -/
  not_three : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (σ * α).SameCycle (α (innerEnd i)) (α (innerEnd j)) →
      ¬ (σ * α).SameCycle (α (innerEnd j)) (α (innerEnd k))

namespace CircleArcs

variable {σ α : Perm H} {n : ℕ} (K : CircleArcs σ α n)

/-- The ends of the arcs crossed: the inner ones for `true`, the outer ones for `false`. -/
def ends (q : Bool × Fin n) : H := if q.1 then K.innerEnd q.2 else α (K.innerEnd q.2)

/-- An end lies on its side. -/
theorem inside_ends (q : Bool × Fin n) : K.inside (K.ends q) = q.1 := by
  obtain ⟨_ | _, k⟩ := q
  · exact K.inside_edge_innerEnd k
  · exact K.inside_innerEnd k

/-- Different ends are different darts. -/
theorem ends_injective : Function.Injective K.ends := by
  rintro ⟨b, k⟩ ⟨b', k'⟩ h
  obtain rfl : b = b' := by
    simpa only [K.inside_ends] using congrArg K.inside h
  cases b
  · exact congrArg _ (K.innerEnd_injective (α.injective h))
  · exact congrArg _ (K.innerEnd_injective h)

/-- An arc crossed joins the two ends with one number. -/
theorem edge_ends (hα : ∀ d, α (α d) = d) (q : Bool × Fin n) :
    α (K.ends q) = K.ends (!q.1, q.2) := by
  obtain ⟨_ | _, k⟩ := q
  · exact hα _
  · rfl

/-- An arc off the circle stays on one side. -/
theorem inside_edge {d : H} (h : ∀ q, K.ends q ≠ d) : K.inside (α d) = K.inside d := by
  by_contra hd
  obtain ⟨k, hk | hk⟩ := K.edge_crossing d hd
  · exact h (true, k) hk.symm
  · exact h (false, k) hk.symm

open Classical in
/-- The arcs of the cut map on the darts and the new ends. -/
noncomputable def cutMap : H ⊕ (Bool × Fin n) → H ⊕ (Bool × Fin n) :=
  Sum.elim (fun d => if h : ∃ q, K.ends q = d then Sum.inr h.choose else Sum.inl (α d))
    fun q => Sum.inl (K.ends q)

/-- An end is joined to its new vertex. -/
theorem cutMap_ends (q : Bool × Fin n) : K.cutMap (Sum.inl (K.ends q)) = Sum.inr q := by
  have h : ∃ q', K.ends q' = K.ends q := ⟨q, rfl⟩
  simp only [cutMap, Sum.elim_inl, dif_pos h]
  rw [K.ends_injective h.choose_spec]

/-- The arcs off the circle are kept. -/
theorem cutMap_of_ne {d : H} (h : ∀ q, K.ends q ≠ d) :
    K.cutMap (Sum.inl d) = Sum.inl (α d) := by
  simp only [cutMap, Sum.elim_inl]
  rw [dif_neg fun ⟨q, hq⟩ => h q hq]

/-- The new ends are joined to the old ones. -/
theorem cutMap_inr (q : Bool × Fin n) : K.cutMap (Sum.inr q) = Sum.inl (K.ends q) := rfl

/-- The other end of an arc off the circle is off the circle. -/
theorem ends_ne_edge (hα : ∀ d, α (α d) = d) {d : H} (h : ∀ q, K.ends q ≠ d) (q : Bool × Fin n) :
    K.ends q ≠ α d := fun hq =>
  h (!q.1, q.2) (by rw [← K.edge_ends hα, hq, hα])

/-- The arcs of the cut map as a permutation. -/
noncomputable def cutPerm (hα : ∀ d, α (α d) = d) : Perm (H ⊕ (Bool × Fin n)) :=
  Function.Involutive.toPerm K.cutMap <| by
    rintro (d | q)
    · by_cases h : ∃ q, K.ends q = d
      · obtain ⟨q, rfl⟩ := h
        rw [K.cutMap_ends, K.cutMap_inr]
      · have h' : ∀ q, K.ends q ≠ d := fun q hq => h ⟨q, hq⟩
        rw [K.cutMap_of_ne h', K.cutMap_of_ne (K.ends_ne_edge hα h'), hα]
    · rw [K.cutMap_inr, K.cutMap_ends]

/-- Cutting twice gives the map back. -/
theorem cutPerm_cutPerm (hα : ∀ d, α (α d) = d) (e : H ⊕ (Bool × Fin n)) :
    K.cutPerm hα (K.cutPerm hα e) = e :=
  (K.cutPerm hα).symm_apply_apply e

/-- The cut map has no fixed dart. -/
theorem cutPerm_ne (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) (e : H ⊕ (Bool × Fin n)) :
    K.cutPerm hα e ≠ e := by
  rcases e with d | q
  · intro e
    have e : K.cutMap (Sum.inl d) = Sum.inl d := e
    by_cases h : ∃ q, K.ends q = d
    · obtain ⟨q, rfl⟩ := h
      exact Sum.inr_ne_inl ((K.cutMap_ends q).symm.trans e)
    · exact hα' d (Sum.inl_injective ((K.cutMap_of_ne fun q hq => h ⟨q, hq⟩).symm.trans e))
  · exact Sum.inl_ne_inr

/-- The turns at the two new vertices: clockwise inside, counterclockwise outside. -/
def endTurn (n : ℕ) : Perm (Bool × Fin n) :=
  Equiv.prodCongrRight fun b => if b then (finRotate n).symm else finRotate n

/-- The turns of the cut map. -/
def cutRot (σ : Perm H) (n : ℕ) : Perm (H ⊕ (Bool × Fin n)) :=
  Perm.sumCongr σ (endTurn n)

/-- A turn at a new vertex stays at it. -/
theorem endTurn_fst (q : Bool × Fin n) : (endTurn n q).1 = q.1 := rfl

/-- The turn at the inner vertex goes one point back. -/
theorem endTurn_true (k : Fin n) : endTurn n (true, finRotate n k) = (true, k) :=
  congrArg (Prod.mk true) ((finRotate n).symm_apply_apply k)

/-- An invariant function of the cut map is constant at each new vertex. -/
theorem apply_inr_eq {X : Type*} (u : H ⊕ (Bool × Fin n) → X)
    (hu : ∀ e, u (cutRot σ n e) = u e) (b : Bool) (i j : Fin n) :
    u (Sum.inr (b, i)) = u (Sum.inr (b, j)) := by
  refine finRotate_invariant_const (fun k => u (Sum.inr (b, k))) (fun k => ?_) i j
  cases b
  · exact hu (Sum.inr (false, k))
  · have h := hu (Sum.inr (true, finRotate n k))
    have e : cutRot σ n (Sum.inr (true, finRotate n k)) = Sum.inr (true, k) :=
      congrArg Sum.inr (endTurn_true k)
    rw [e] at h
    exact h.symm

end CircleArcs

namespace CircleCut

open CircleArcs

variable {σ α : Perm H} {n : ℕ} (K : CircleCut σ α n) [Finite H] [DecidableEq H]

/-- **The faces of the cut map.**  There are `n` more faces than before cutting. -/
theorem numOrbits_cutFace (hα : ∀ d, α (α d) = d) :
    numOrbits ({cutRot σ n * K.cutPerm hα} : Set (Perm (H ⊕ (Bool × Fin n)))) =
      numOrbits ({σ * α} : Set (Perm H)) + n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [numOrbits_singleton, numOrbits_singleton, Nat.add_zero]
    refine Perm.card_cycles_eq_of_semiconj _ _ (Sum.elim id fun q => q.2.elim0) Sum.inl
      ?_ ?_ (fun d => Perm.SameCycle.refl _ _) ?_
    · rintro (d | q)
      · have e : (cutRot σ 0 * K.cutPerm hα) (Sum.inl d) = Sum.inl ((σ * α) d) := by
          show cutRot σ 0 (K.cutMap (Sum.inl d)) = _
          rw [K.cutMap_of_ne fun q => q.2.elim0]
          rfl
        rw [e]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      · exact q.2.elim0
    · intro d
      refine ⟨1, ?_⟩
      show cutRot σ 0 (K.cutMap (Sum.inl d)) = _
      rw [K.cutMap_of_ne fun q => q.2.elim0]
      rfl
    · rintro (d | q)
      · exact Perm.SameCycle.refl _ _
      · exact q.2.elim0
  -- the transpositions along the segments
  let at_ : ℕ → Fin n := fun i => if h : i < n then ⟨i, h⟩ else ⟨0, hn⟩
  have hat : ∀ k : Fin n, at_ k = k := fun k => dif_pos k.2
  have hat' : ∀ i < n, ∀ j < n, at_ i = at_ j → i = j := fun i hi j hj e => by
    simpa [at_, dif_pos hi, dif_pos hj] using e
  let p : ℕ → H := fun i => K.ends (false, at_ i)
  let q : ℕ → H := fun i => K.ends (true, finRotate n (at_ i))
  let ψ := Perm.mulSwaps (σ * α) p q n
  have hpp : ∀ i < n, ∀ j < i, p i ≠ p j := fun i hi j hj e =>
    (Nat.ne_of_gt hj) (hat' i hi j (hj.trans hi) (congrArg Prod.snd (K.ends_injective e)))
  have hqq : ∀ i < n, ∀ j < i, q i ≠ q j := fun i hi j hj e =>
    (Nat.ne_of_gt hj) (hat' i hi j (hj.trans hi)
      ((finRotate n).injective (congrArg Prod.snd (K.ends_injective e))))
  have hpq : ∀ i < n, ∀ j < n, p i ≠ q j := fun i _ j _ e =>
    Bool.false_ne_true (congrArg Prod.fst (K.ends_injective e))
  have hψends : ∀ r : Bool × Fin n, ψ (K.ends r) = σ (K.ends (endTurn n r)) := by
    rintro ⟨_ | _, k⟩
    · have h := Perm.mulSwaps_apply_left (σ * α) p q n hpp hqq hpq k.2
      simp only [p, q, hat] at h
      rw [h]
      show σ (α _) = _
      rw [K.edge_ends hα]
      rfl
    · obtain ⟨k, rfl⟩ := (finRotate n).surjective k
      have h := Perm.mulSwaps_apply_right (σ * α) p q n hpp hqq hpq k.2
      simp only [p, q, hat] at h
      rw [h]
      show σ (α _) = _
      rw [K.edge_ends hα, endTurn_true]
      rfl
  have hψne : ∀ d, (∀ r, K.ends r ≠ d) → ψ d = σ (α d) := fun d hd =>
    Perm.mulSwaps_apply_of_forall_ne (σ * α) p q n (fun i _ e => hd _ e.symm)
      (fun i _ e => hd _ e.symm)
  have hψin : ∀ d, K.inside (ψ d) = K.inside d := by
    intro d
    by_cases h : ∃ r, K.ends r = d
    · obtain ⟨r, rfl⟩ := h
      rw [hψends, K.inside_rot, K.inside_ends, K.inside_ends, endTurn_fst]
    · have h' : ∀ r, K.ends r ≠ d := fun r hr => h ⟨r, hr⟩
      rw [hψne d h', K.inside_rot, K.inside_edge h']
  have count : Nat.card (Quotient (Perm.SameCycle.setoid ψ)) =
      Nat.card (Quotient (Perm.SameCycle.setoid (σ * α))) + n := by
    refine Perm.card_cycles_mulSwaps_of_separated (fun i hi => hpq i hi i hi) ?_ ?_ ?_
    · exact fun i _ => K.sameFace (at_ i)
    · intro i hi j hj k hk
      exact K.not_three (at_ i) (at_ j) (at_ k)
        (fun e => (Nat.ne_of_gt hj) (hat' i hi j (hj.trans hi) e))
        (fun e => (Nat.ne_of_gt hk) (hat' j (hj.trans hi) k (hk.trans (hj.trans hi)) e))
        (fun e => (Nat.ne_of_gt (hk.trans hj)) (hat' i hi k (hk.trans (hj.trans hi)) e))
    · intro i _ h
      have := h.apply_eq_of_invariant hψin
      simp [p, q, K.inside_ends] at this
  rw [numOrbits_singleton, numOrbits_singleton, ← count]
  -- the faces of the cut map are the cycles of the product
  let φ' := cutRot σ n * K.cutPerm hα
  let next : H ⊕ (Bool × Fin n) → H := Sum.elim id fun r => σ (K.ends r)
  have hinr : ∀ r, φ' (Sum.inr r) = Sum.inl (σ (K.ends r)) := fun r => rfl
  have hends : ∀ r, φ' (Sum.inl (K.ends r)) = Sum.inr (endTurn n r) := fun r => by
    show cutRot σ n (K.cutMap (Sum.inl (K.ends r))) = _
    rw [K.cutMap_ends]
    rfl
  have hne : ∀ d, (∀ r, K.ends r ≠ d) → φ' (Sum.inl d) = Sum.inl (σ (α d)) := fun d hd => by
    show cutRot σ n (K.cutMap (Sum.inl d)) = _
    rw [K.cutMap_of_ne hd]
    rfl
  refine Perm.card_cycles_eq_of_semiconj φ' ψ next Sum.inl ?_ ?_
    (fun d => Perm.SameCycle.refl _ _) ?_
  · rintro (d | r)
    · refine ⟨1, ?_⟩
      rw [zpow_one]
      by_cases h : ∃ r, K.ends r = d
      · obtain ⟨r, rfl⟩ := h
        rw [hends]
        exact hψends r
      · have h' : ∀ r, K.ends r ≠ d := fun r hr => h ⟨r, hr⟩
        rw [hne d h']
        exact hψne d h'
    · rw [hinr]
      exact Perm.SameCycle.refl _ _
  · intro d
    by_cases h : ∃ r, K.ends r = d
    · obtain ⟨r, rfl⟩ := h
      refine ⟨((2 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_two, Perm.mul_apply, hends, hinr, hψends]
    · have h' : ∀ r, K.ends r ≠ d := fun r hr => h ⟨r, hr⟩
      refine ⟨1, ?_⟩
      rw [zpow_one, hne d h', hψne d h']
  · rintro (d | r)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by rw [zpow_one, hinr]; rfl⟩

/-- **The cut map has genus zero.**  A connected map of genus zero cut along the circle, with the
two new vertices, satisfies Euler's formula. -/
theorem euler (hn : 0 < n) (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (hconn : ∀ d d', Relation.EqvGen (fun x y => y = σ x ∨ y = α x) d d')
    (hE : numOrbits ({σ} : Set (Perm H)) + numOrbits ({σ * α} : Set (Perm H)) =
      numOrbits ({α} : Set (Perm H)) + 2) :
    numOrbits ({cutRot σ n} : Set (Perm (H ⊕ (Bool × Fin n)))) +
        numOrbits ({cutRot σ n * K.cutPerm hα} : Set (Perm (H ⊕ (Bool × Fin n)))) =
      numOrbits ({K.cutPerm hα} : Set (Perm (H ⊕ (Bool × Fin n)))) +
        2 * numOrbits ({cutRot σ n, K.cutPerm hα} : Set (Perm (H ⊕ (Bool × Fin n)))) := by
  classical
  have := Fintype.ofFinite H
  have hne := K.cutPerm_ne hα hα'
  have hEdge : numOrbits ({K.cutPerm hα} : Set (Perm (H ⊕ (Bool × Fin n)))) =
      numOrbits ({α} : Set (Perm H)) + n := by
    have h₁ := card_eq_two_mul_numOrbits (α := K.cutPerm hα) (K.cutPerm_cutPerm hα) hne
    have h₂ := card_eq_two_mul_numOrbits (α := α) hα hα'
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h₁
    omega
  have hVert : numOrbits ({cutRot σ n} : Set (Perm (H ⊕ (Bool × Fin n)))) =
      numOrbits ({σ} : Set (Perm H)) + 2 := by
    rw [numOrbits_singleton_eq_card_of_classifier (cutRot σ n)
      (Sum.map (Quotient.mk (Perm.SameCycle.setoid σ)) Prod.fst) ?_ ?_ ?_, Nat.card_sum,
      numOrbits_singleton, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    · rintro (d | q)
      · exact congrArg Sum.inl (Quotient.sound (Perm.sameCycle_apply_left.2
          (Perm.SameCycle.refl σ d)))
      · rfl
    · rintro (c | b)
      · obtain ⟨d, rfl⟩ := Quotient.mk_surjective c
        exact ⟨Sum.inl d, rfl⟩
      · exact ⟨Sum.inr (b, ⟨0, hn⟩), rfl⟩
    · rintro (d | ⟨b, i⟩) (d' | ⟨b', i'⟩) h
      · obtain ⟨m, hm⟩ := (Quotient.exact (Sum.inl_injective h) :
          Perm.SameCycle σ d d').exists_nat_pow_eq
        refine ⟨m, ?_⟩
        rw [zpow_natCast, ← hm]
        clear hm h
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · obtain rfl : b = b' := Sum.inr_injective h
        refine Quotient.exact (s := Perm.SameCycle.setoid (cutRot σ n))
          (apply_inr_eq (σ := σ) (Quotient.mk _) (fun e => Quotient.sound ?_) b i i')
        exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ e)
  have hPieces : numOrbits ({cutRot σ n, K.cutPerm hα} : Set (Perm (H ⊕ (Bool × Fin n)))) ≤ 2 := by
    rw [numOrbits_pair]
    set s := Perm.SameCycle.setoid (cutRot σ n) ⊔ Perm.SameCycle.setoid (K.cutPerm hα) with hs
    have hrot : ∀ e, s e (cutRot σ n e) := fun e =>
      Setoid.le_def.1 le_sup_left (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ e))
    have hedge : ∀ e, s e (K.cutPerm hα e) := fun e =>
      Setoid.le_def.1 le_sup_right (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ e))
    let base : Bool → H ⊕ (Bool × Fin n) := fun b => Sum.inr (b, ⟨0, hn⟩)
    have hend : ∀ q : Bool × Fin n, s (Sum.inr q) (base q.1) := fun q =>
      Quotient.exact (apply_inr_eq (σ := σ) (Quotient.mk s)
        (fun e => (Quotient.sound (hrot e)).symm) q.1 q.2 ⟨0, hn⟩)
    have hgood : ∀ q, s (Sum.inl (K.ends q)) (base (K.inside (K.ends q))) := fun q => by
      rw [K.inside_ends]
      refine Setoid.trans' _ ?_ (hend q)
      have h := hedge (Sum.inl (K.ends q))
      rwa [show K.cutPerm hα (Sum.inl (K.ends q)) = Sum.inr q from K.cutMap_ends q] at h
    have hstep : ∀ x y, Relation.EqvGen (fun x y => y = σ x ∨ y = α x) x y →
        (s (Sum.inl x) (base (K.inside x)) ↔ s (Sum.inl y) (base (K.inside y))) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · rw [K.inside_rot]
          exact ⟨fun h => Setoid.trans' _ (Setoid.symm' _ (hrot (Sum.inl x))) h,
            fun h => Setoid.trans' _ (hrot (Sum.inl x)) h⟩
        · by_cases h : ∃ q, K.ends q = x
          · obtain ⟨q, rfl⟩ := h
            rw [K.edge_ends hα]
            exact iff_of_true (hgood q) (hgood _)
          · have h' : ∀ q, K.ends q ≠ x := fun q hq => h ⟨q, hq⟩
            rw [K.inside_edge h']
            have he := hedge (Sum.inl x)
            rw [show K.cutPerm hα (Sum.inl x) = Sum.inl (α x) from K.cutMap_of_ne h'] at he
            exact ⟨fun h => Setoid.trans' _ (Setoid.symm' _ he) h,
              fun h => Setoid.trans' _ he h⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hsurj : Function.Surjective fun b => Quotient.mk s (base b) := by
      intro c
      obtain ⟨e, rfl⟩ := Quotient.mk_surjective c
      rcases e with d | q
      · exact ⟨K.inside d, (Quotient.sound ((hstep _ _ (hconn (K.ends (true, ⟨0, hn⟩)) d)).1
          (hgood _))).symm⟩
      · exact ⟨q.1, (Quotient.sound (hend q)).symm⟩
    calc Nat.card (Quotient s) ≤ Nat.card Bool := Nat.card_le_card_of_surjective _ hsurj
      _ = 2 := by simp
  have hF := K.numOrbits_cutFace hα
  have hle := euler_le (cutRot σ n) (K.cutPerm hα)
    (K.cutPerm_cutPerm hα) hne
  omega

/-- **The strands inside the circle do not cross.**  If a smoothing of a connected map of genus
zero joins two pairs of points on the circle by strands inside it, the pairs do not interlace. -/
theorem not_interlaced (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (hconn : ∀ d d', Relation.EqvGen (fun x y => y = σ x ∨ y = α x) d d')
    (hE : numOrbits ({σ} : Set (Perm H)) + numOrbits ({σ * α} : Set (Perm H)) =
      numOrbits ({α} : Set (Perm H)) + 2)
    {χ : H → Bool} (hχ : ∀ d, χ (σ (α d)) = χ d) (hχ' : ∀ d, χ (α d) = !χ d)
    {τ : H → H} (hτ : ∀ d, τ (τ d) = d) (hτ' : ∀ d, τ d ≠ d)
    (hτσ : ∀ d, τ d = σ d ∨ σ (τ d) = d) {x y x' y' : Fin n} (hxy : x < y) (hyx : y < x')
    (hxy' : x' < y')
    (hx : StateCircles.circleSetoid (StateCircles.rewire α K.ends id) τ
      (K.innerEnd x) (K.innerEnd x')) :
    ¬ StateCircles.circleSetoid (StateCircles.rewire α K.ends id) τ
      (K.innerEnd y) (K.innerEnd y') := by
  intro hy
  classical
  have := Fintype.ofFinite H
  have hn : 0 < n := x.pos
  have hcl : ∀ q, ∃ q', α (K.ends q) = K.ends q' := fun q => ⟨_, K.edge_ends hα q⟩
  obtain ⟨π, hπne, hππ, hπ, hπχ⟩ :=
    StateCircles.exists_rewirePartner hα hα' hτ hτ' K.ends_injective hcl
  set r := StateCircles.circleSetoid (StateCircles.rewire α K.ends id) τ with hr
  have hcut : ∀ d, (∀ q, K.ends q ≠ d) → r d (α d) := fun d hd => by
    have h := StateCircles.circleSetoid_apply_left (StateCircles.rewire α K.ends id) τ d
    rwa [StateCircles.rewire_of_forall_ne (⇑α) id hd] at h
  have hside : ∀ a b, r a b → K.inside a = K.inside b := fun a b hab => by
    have hle : r ≤ Setoid.ker K.inside := StateCircles.circleSetoid_le
      (fun d => by
        by_cases h : ∃ q, K.ends q = d
        · obtain ⟨q, rfl⟩ := h
          rw [StateCircles.rewire_att (⇑α) K.ends_injective]
          rfl
        · have h' : ∀ q, K.ends q ≠ d := fun q hq => h ⟨q, hq⟩
          show K.inside d = K.inside _
          rw [StateCircles.rewire_of_forall_ne (⇑α) id h', K.inside_edge h'])
      fun d => by
        show K.inside d = K.inside (τ d)
        rcases hτσ d with h | h
        · rw [h, K.inside_rot]
        · conv_lhs => rw [← h, K.inside_rot]
    exact hle hab
  have hπfst : ∀ q, (π q).1 = q.1 := fun q => by
    rw [← K.inside_ends (π q), ← K.inside_ends q]
    exact (hside _ _ ((hπ q (π q)).2 (Or.inr rfl))).symm
  have hσχ : ∀ d, χ (σ d) = !χ d := fun d => by
    conv_lhs => rw [← hα d, hχ, hχ']
  have hτχ : ∀ d, χ (τ d) = !χ d := fun d => by
    rcases hτσ d with h | h
    · rw [h, hσχ]
    · conv_rhs => rw [← h, hσχ, Bool.not_not]
  have hX : π (true, x) = (true, x') := by
    rcases (hπ (true, x) (true, x')).1 hx with h | h
    · exact absurd (congrArg Prod.snd h).symm (hxy.trans hyx).ne
    · exact h.symm
  -- the flow along the strand through `x`
  let mem : H → Prop := fun d => r (K.innerEnd x) d
  let zin : H → ℚ := fun d => if mem d then (if χ d then 1 else -1) else 0
  let z : H ⊕ (Bool × Fin n) → ℚ := Sum.elim zin fun q => -zin (K.ends q)
  have hmem : ∀ a b, r a b → (mem a ↔ mem b) := fun a b hab =>
    ⟨fun h => Setoid.trans' _ h hab, fun h => Setoid.trans' _ h (Setoid.symm' _ hab)⟩
  have hzneg : ∀ a b, r a b → χ b = !χ a → zin b = -zin a := fun a b hab hc => by
    simp only [zin, ← hmem a b hab, hc]
    split_ifs <;> simp_all
  have hz : ∀ e, z (K.cutPerm hα e) = -z e := by
    rintro (d | q)
    · show z (K.cutMap (Sum.inl d)) = _
      by_cases h : ∃ q, K.ends q = d
      · obtain ⟨q, rfl⟩ := h
        rw [K.cutMap_ends]
        rfl
      · have h' : ∀ q, K.ends q ≠ d := fun q hq => h ⟨q, hq⟩
        rw [K.cutMap_of_ne h']
        exact hzneg d (α d) (hcut d h') (hχ' d)
    · exact (neg_neg _).symm
  have hzπ : ∀ q, zin (K.ends (π q)) = -zin (K.ends q) := fun q =>
    hzneg _ _ ((hπ q (π q)).2 (Or.inr rfl)) (hπχ χ hτχ hχ' q)
  have hcycle : ∀ u : H ⊕ (Bool × Fin n) → ℚ, (∀ e, u (cutRot σ n e) = u e) →
      ∑ e, u e * z e = 0 := by
    intro u hu
    rw [Fintype.sum_sum_type]
    have hu' : ∀ d, u (Sum.inl (τ d)) = u (Sum.inl d) := fun d => by
      rcases hτσ d with h | h
      · rw [h]
        exact hu (Sum.inl d)
      · conv_rhs => rw [← h]
        exact (hu (Sum.inl (τ d))).symm
    have h₁ : ∑ d, u (Sum.inl d) * z (Sum.inl d) = 0 :=
      Finset.sum_involution (fun d _ => τ d)
        (fun d _ => by
          rw [hu' d, show z (Sum.inl (τ d)) = -z (Sum.inl d) from hzneg d (τ d)
            (StateCircles.circleSetoid_apply_right _ τ d) (hτχ d)]
          ring)
        (fun d _ _ => hτ' d) (fun d _ => Finset.mem_univ _) fun d _ => hτ d
    have h₂ : ∑ q, u (Sum.inr q) * z (Sum.inr q) = 0 :=
      Finset.sum_involution (fun q _ => π q)
        (fun q _ => by
          have hπu : u (Sum.inr (π q)) = u (Sum.inr q) := by
            rw [← Prod.eta (π q), ← Prod.eta q, hπfst]
            exact apply_inr_eq u hu _ _ _
          show u (Sum.inr q) * -zin (K.ends q) + u (Sum.inr (π q)) * -zin (K.ends (π q)) = 0
          rw [hπu, hzπ]
          ring)
        (fun q _ _ => hπne q) (fun q _ => Finset.mem_univ _) fun q _ => hππ q
    rw [h₁, h₂, add_zero]
  obtain ⟨g, hg₁, hg₂⟩ := exists_face_potential (cutRot σ n) (K.cutPerm hα)
    (K.cutPerm_cutPerm hα)
    (K.cutPerm_ne hα hα')
    (K.euler hn hα hα' hconn hE) z hz hcycle
  have hrot : ∀ e, g (cutRot σ n e) = g e - z e := fun e => by
    have h := hg₁ (K.cutPerm hα e)
    rw [K.cutPerm_cutPerm hα] at h
    rw [h, hg₂ e]
    ring
  -- the potential along a strand away from `x`
  have hconst : ∀ a b, r a b → ¬ mem a → g (Sum.inl a) = g (Sum.inl b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      intro ha
      rcases hab with rfl | rfl
      · by_cases h : ∃ q, K.ends q = a
        · obtain ⟨q, rfl⟩ := h
          rw [StateCircles.rewire_att (⇑α) K.ends_injective]
          rfl
        · have h' : ∀ q, K.ends q ≠ a := fun q hq => h ⟨q, hq⟩
          rw [StateCircles.rewire_of_forall_ne (⇑α) id h']
          have h₀ := hg₂ (Sum.inl a)
          rw [show K.cutPerm hα (Sum.inl a) = Sum.inl (α a) from K.cutMap_of_ne h',
            show z (Sum.inl a) = 0 from if_neg ha] at h₀
          linarith
      · rcases hτσ a with h | h
        · have h₀ := hrot (Sum.inl a)
          rw [show z (Sum.inl a) = 0 from if_neg ha, sub_zero] at h₀
          rw [h]
          exact h₀.symm
        · have hb : ¬ mem (τ a) := fun hm =>
            ha ((hmem _ _ (StateCircles.circleSetoid_apply_right _ τ a)).2 hm)
          have h₀ := hrot (Sum.inl (τ a))
          rw [show z (Sum.inl (τ a)) = 0 from if_neg hb, sub_zero] at h₀
          conv_lhs => rw [← h]
          exact h₀
    | refl => exact fun _ => rfl
    | symm a b hab ih =>
      exact fun ha => (ih fun h => ha ((hmem _ _ hab).1 h)).symm
    | trans a b c hab _ ih₁ ih₂ =>
      exact fun ha => (ih₁ ha).trans (ih₂ fun h => ha ((hmem _ _ hab).2 h))
  have hymem : ¬ mem (K.innerEnd y) := fun h => by
    rcases (hπ (true, x) (true, y)).1 h with h | h
    · exact hxy.ne' (congrArg Prod.snd h)
    · rw [hX] at h
      exact hyx.ne (congrArg Prod.snd h)
  have hend : ∀ k, ¬ mem (K.innerEnd k) → g (Sum.inl (K.innerEnd k)) = g (Sum.inr (true, k)) :=
    fun k hk => by
    have h₀ := hg₂ (Sum.inl (K.ends (true, k)))
    rw [show K.cutPerm hα (Sum.inl (K.ends (true, k))) = Sum.inr (true, k) from K.cutMap_ends _,
      show z (Sum.inl (K.ends (true, k))) = 0 from if_neg hk] at h₀
    exact sub_eq_zero.1 h₀.symm
  -- the potential along the circle
  let P : Fin n → ℚ := fun k => g (Sum.inr (true, k))
  let Z : Fin n → ℚ := fun k => z (Sum.inr (true, k))
  have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
      P ⟨k, by omega⟩ = P ⟨k + 1, hk⟩ - Z ⟨k + 1, hk⟩ := fun k hk => by
    have h₀ := hrot (Sum.inr (true, ⟨k + 1, hk⟩))
    have e : cutRot σ n (Sum.inr (true, ⟨k + 1, hk⟩)) = Sum.inr (true, ⟨k, by omega⟩) := by
      simp [cutRot, endTurn, finRotate_symm_apply_succ k hk]
    rw [e] at h₀
    exact h₀
  have hZ : ∀ k, k ≠ x → k ≠ x' → Z k = 0 := fun k h₁ h₂ => by
    have hk : ¬ mem (K.innerEnd k) := fun h => by
      rcases (hπ (true, x) (true, k)).1 h with h | h
      · exact h₁ (congrArg Prod.snd h)
      · rw [hX] at h
        exact h₂ (congrArg Prod.snd h)
    show -zin _ = 0
    rw [show zin (K.ends (true, k)) = 0 from if_neg hk, neg_zero]
  obtain ⟨m, hm⟩ : ∃ m, (x' : ℕ) = m + 1 := ⟨(x' : ℕ) - 1, by have := Fin.lt_def.1 hyx; omega⟩
  have hm' : m + 1 < n := hm ▸ x'.2
  have e₁ : P y = P ⟨m, by omega⟩ :=
    Fin.eq_of_forall_step P Z hstep _ _ (Fin.le_def.2 (by have := Fin.lt_def.1 hyx; simp; omega))
      fun k h₁ h₂ => hZ k (fun h => absurd (h ▸ h₁) (not_lt.2 hxy.le))
        fun h => by subst h; have := Fin.le_def.1 h₂; simp at this; omega
  have e₂ : P x' = P y' :=
    Fin.eq_of_forall_step P Z hstep _ _ hxy'.le fun k h₁ _ =>
      hZ k (fun h => absurd (h ▸ h₁) (not_lt.2 (hxy.trans hyx).le)) fun h => h₁.ne' h
  have e₃ : P ⟨m, by omega⟩ = P x' - Z x' := by
    have h₀ := hstep m hm'
    rwa [show (⟨m + 1, hm'⟩ : Fin n) = x' from Fin.ext hm.symm] at h₀
  have e₄ : P y = P y' := by
    show g _ = g _
    rw [← hend y hymem, ← hend y' fun h => hymem ((hmem _ _ hy).2 h)]
    exact hconst _ _ hy hymem
  have hZx : Z x' ≠ 0 := by
    have hxm : mem (K.ends (true, x')) := hx
    show -zin _ ≠ 0
    simp only [zin, if_pos hxm]
    split_ifs <;> norm_num
  apply hZx
  linarith

end CircleCut

end CombinatorialMapB
