/-
Khovanov's isomorphism of a positive curl in a formula.
-/
import Canon.Khovanov.BasepointAction
import Canon.Khovanov.TransverseInvariance
import Canon.Lemmas.Checks.Khovanov.MarkedPoint
import Canon.Lemmas.FurtherTheory.KhovanovCycleClass.Resolution
import Canon.Lemmas.Khovanov.KinkDecomposition
import Canon.Lemmas.Khovanov.ResolveLiesOn

/-!
# The isomorphism of a positive curl

Let a diagram have a positive curl at its last crossing, and let `p` be the arc that carries the
curl once it is undone.  Khovanov's isomorphism sends the class of a cycle `z` of the diagram
without the curl to the class of `z ⊗ x - x_p z ⊗ 1`, where the second factor labels the circle of
the curl and `x_p` multiplies the label at `p` by `x`.  So the label `x` at `p` gives `x ⊗ x`, and
the label `1` gives `1 ⊗ x - x ⊗ 1`.

## Main results

* `Checks.CurlFormula.differential_curlChain`: the formula is a map of complexes.
* `Checks.CurlFormula.eq_of_differential_eq_zero`: no other first coefficient gives a cycle.
* `Checks.CurlFormula.apply_cycleClass`: the isomorphism.
-/

namespace Checks.CurlFormula

open Diagram KhovanovB TensorProduct

variable (R : Type*) [CommRing R]

/-- Multiplication by `x` at an arc that lies on an arc `q` of a smoothed diagram is, on the chains
of that smoothing, multiplication by `x` at `q`. -/
theorem basepointMap_resolveIncl {D : PD} {c : D.Crossing} {e : Bool} {w : D.Edge}
    {q : (D.resolve c e).Edge} (hq : D.LiesOn c e w q) (y : EnhancedState (D.resolve c e) → R) :
    basepointMap R D w (resolveIncl R D c e y) =
      resolveIncl R D c e (basepointMap R (D.resolve c e) q y) := by
  funext S
  rw [basepointMap_apply, resolveIncl_apply, resolveIncl_apply]
  by_cases hS : S.state c = e
  · have hW : resolveCircle D c e S.state ((D.resolve c e).circleOf (S.restrict c e).state q) =
        D.circleOf S.state w := (resolveCircle_circleOf hS q).trans (hq S.state hS).symm
    have hr : (⟨S.state, Function.update S.label (D.circleOf S.state w) false⟩ :
        EnhancedState D).restrict c e = ⟨(S.restrict c e).state, Function.update
          (S.restrict c e).label ((D.resolve c e).circleOf (S.restrict c e).state q) false⟩ := by
      have h1 := Function.update_comp_eq_of_injective S.label (resolveCircle_injective hS)
        ((D.resolve c e).circleOf (S.restrict c e).state q) false
      rw [hW] at h1
      exact congrArg (EnhancedState.mk (D := D.resolve c e) (S.restrict c e).state) h1
    rw [if_pos hS, if_pos hS, basepointMap_apply, hr]
    refine if_congr ?_ rfl rfl
    rw [← hW]
    rfl
  · rw [if_neg hS, if_neg hS, ite_self]

/-- Multiplication by `x` at the added circle carries `y ⊗ 1` to `y ⊗ x`. -/
theorem basepointMap_circleTensor (D : PD) (y : EnhancedState D → R) :
    basepointMap R D.addLoop (Sum.inr (Fin.last D.loops)) (circleTensor R D (y ⊗ₜ[R] 1)) =
      circleTensor R D (y ⊗ₜ[R] DualNumber.eps) := by
  funext S
  have hne : ∀ C, addLoopCircle D S.state C ≠
      D.addLoop.loopCircle S.state (Fin.last D.loops) := by
    rintro (d | l)
    · exact D.addLoop.dartCircle_ne_loopCircle _ _ _
    · exact fun H => (Fin.castSucc_lt_last l).ne (Sum.inr_injective H)
  have hr : (⟨S.state, Function.update S.label (D.addLoop.loopCircle S.state (Fin.last D.loops))
      false⟩ : EnhancedState D.addLoop).removeLoop = S.removeLoop :=
    congrArg (EnhancedState.mk (D := D) S.state)
      (funext fun C => Function.update_of_ne (hne C) _ _)
  have hl : (⟨S.state, Function.update S.label (D.addLoop.loopCircle S.state (Fin.last D.loops))
      false⟩ : EnhancedState D.addLoop).loopLabel = false := Function.update_self _ _ _
  refine (if_congr Iff.rfl ?_ rfl).trans (circleTensor_tmul_eps_apply R y S).symm
  refine (circleTensor_tmul_one_apply R y _).trans ?_
  exact (if_neg (ne_of_eq_of_ne hl Bool.false_ne_true)).trans (congrArg y hr)

/-- Multiplication by `x` at a component without crossings does not see the name of the diagram. -/
theorem basepointMap_eqRec {E F : PD} (h : E = F) (f : EnhancedState F → R) (l : Fin E.loops)
    (l' : Fin F.loops) (hl : l.1 = l'.1) :
    basepointMap R E (Sum.inr l) (h ▸ f) = h ▸ basepointMap R F (Sum.inr l') f := by
  subst h
  rw [Fin.ext hl]

variable {D' : PD} {a : D'.Crossing} (h : D'.resolve a false = (D'.resolve a true).addLoop)
  {p : (D'.resolve a true).Edge}

include h in
/-- One of the arcs at the crossing of a curl lies on the circle of the curl in the `0`-smoothing
and on the arc that carries the curl in the `1`-smoothing. -/
theorem exists_arc (hp : D'.LiesOn a true (D'.edgeOf (a, 0)) p) :
    ∃ w : D'.Edge, D'.LiesOn a true w p ∧ ∃ l : Fin (D'.resolve a false).loops,
      l.1 = (D'.resolve a true).loops ∧ D'.LiesOn a false w (Sum.inr l) := by
  have hl : (D'.resolve a true).loops < (D'.resolve a false).loops := by
    rw [loops_resolve_of_kink h]
    exact Nat.lt_succ_self _
  have hp2 : D'.LiesOn a true (D'.edgeOf (a, 2)) p := by
    intro s hs
    rw [← hp s hs, PD.circleOf_edgeOf, PD.circleOf_edgeOf]
    refine ((kink_merge h D'.isPlanar (s := Function.update s a false) (t := s)
      (Function.update_self _ _ _) ?_).2.1).symm
    rw [Function.update_idem, ← hs, Function.update_eq_self]
  rcases PD.MeetsSmoothing.liesOn (D := D') (c := a) (e := false)
    (Or.inr ⟨⟨(D'.resolve a true).loops, hl⟩, Nat.le_add_right _ _, rfl⟩) with hw | hw
  · exact ⟨_, hp, _, rfl, hw⟩
  · exact ⟨_, hp2, _, rfl, hw⟩

/-- Merging the circle of the curl, labelled `x`, into the arc that carries the curl multiplies the
label of that arc by `x`. -/
theorem kinkXi_eq (ha : ∀ c, c ≤ a) (hp : D'.LiesOn a true (D'.edgeOf (a, 0)) p)
    (z : EnhancedState (D'.resolve a true) → R) :
    kinkXi R h z = basepointMap R (D'.resolve a true) p z := by
  obtain ⟨w, hw, l, hl, hwl⟩ := exists_arc h hp
  have hk := isParts_kink R h
  have hd := isKinkDifferential_kink R h D'.isPlanar ha
  have hX : ∀ y, basepointMap R D' w (kinkIncl R h 1 y) = kinkIncl R h DualNumber.eps y := by
    intro y
    show basepointMap R D' w (kinkChain R h (y ⊗ₜ[R] 1)) = kinkChain R h (y ⊗ₜ[R] DualNumber.eps)
    rw [← resolveIncl_eqRec_circleTensor, ← resolveIncl_eqRec_circleTensor,
      basepointMap_resolveIncl R hwl, basepointMap_eqRec R h _ l (Fin.last _) hl,
      basepointMap_circleTensor]
  have h1 := hd.d'_κₓ z
  rw [← hX z, differential_basepointMap, hd.d'_κ₁, map_add, hX, basepointMap_resolveIncl R hw,
    add_right_inj] at h1
  have h2 := congrArg (signMap R (D'.resolve a true)) (congrArg (resolveCoeff R D' a true) h1)
  rw [hk.πₛ_κₛ, hk.πₛ_κₛ, hd.τ_σ] at h2
  rw [← h2]
  funext b
  show (stateSign b : R) * basepointMap R _ p (signMap R _ z) b = basepointMap R _ p z b
  rw [basepointMap_apply, basepointMap_apply, mul_ite, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  show (stateSign b : R) * ((stateSign b : R) * z _) = z _
  rw [← mul_assoc, ← Int.cast_mul, stateSign_mul_self, Int.cast_one, one_mul]

/-- The chain `z ⊗ x - x_p z ⊗ 1` of the diagram with the curl, read in the `0`-smoothing of the
curl. -/
noncomputable def curlChain (p : (D'.resolve a true).Edge) :
    (EnhancedState (D'.resolve a true) → R) →ₗ[R] (EnhancedState D' → R) :=
  kinkIncl R h DualNumber.eps - kinkIncl R h 1 ∘ₗ basepointMap R (D'.resolve a true) p

/-- The chain `curlChain R h p z` is `z ⊗ x - x_p z ⊗ 1`. -/
theorem curlChain_apply (z : EnhancedState (D'.resolve a true) → R) :
    curlChain R h p z = resolveIncl R D' a false (h ▸ circleTensor R (D'.resolve a true)
      (z ⊗ₜ[R] DualNumber.eps - basepointMap R (D'.resolve a true) p z ⊗ₜ[R] 1)) := by
  rw [resolveIncl_eqRec_circleTensor, map_sub]
  rfl

/-- The labelled smoothing `S`, tensored with a label of the circle of the curl, as a chain. -/
theorem kinkIncl_single (S : EnhancedState (D'.resolve a true)) (ℓ : Bool) :
    kinkIncl R h (if ℓ = true then DualNumber.eps else 1) (Pi.single S 1) =
      Pi.single (kinkLift h S ℓ) 1 := by
  funext T
  by_cases hT : T.state a = false
  · obtain ⟨b, m, rfl⟩ := exists_eq_kinkLift h hT
    refine (kinkChain_tmul_kinkLift R h _ _ b m).trans ?_
    have hb : kinkLift h b m = kinkLift h S ℓ ↔ b = S ∧ m = ℓ := by
      refine ⟨fun H => ?_, fun H => by rw [H.1, H.2]⟩
      have h1 := congrArg (EnhancedState.kinkState h) H
      rw [kinkState_kinkLift, kinkState_kinkLift] at h1
      have h2 := congrArg EnhancedState.removeLoop h1
      have h3 := congrArg EnhancedState.loopLabel h1
      rw [EnhancedState.removeLoop_addLoop, EnhancedState.removeLoop_addLoop] at h2
      rw [EnhancedState.loopLabel_addLoop, EnhancedState.loopLabel_addLoop] at h3
      exact ⟨h2, h3⟩
    rw [Pi.single_apply, Pi.single_apply, if_congr hb rfl rfl]
    cases ℓ <;> cases m <;> simp
  · rw [Pi.single_eq_of_ne]
    · exact if_neg hT
    · rintro rfl
      exact hT (kinkLift_state_self h S ℓ)

/-- On a labelled smoothing with the label `x` at `p` the formula reads `x ↦ x ⊗ x`. -/
theorem curlChain_single_of_x {S : EnhancedState (D'.resolve a true)}
    (hS : S.label ((D'.resolve a true).circleOf S.state p) = true) :
    curlChain R h p (Pi.single S 1) = Pi.single (kinkLift h S true) 1 := by
  rw [← kinkIncl_single R h S true, if_pos rfl]
  show _ - kinkIncl R h 1 (basepointMap R (D'.resolve a true) p (Pi.single S 1)) = _
  rw [MarkedPoint.basepointMap_single, if_pos hS, map_zero, sub_zero]

/-- On a labelled smoothing with the label `1` at `p` the formula reads `1 ↦ 1 ⊗ x - x ⊗ 1`. -/
theorem curlChain_single_of_one {S : EnhancedState (D'.resolve a true)}
    (hS : S.label ((D'.resolve a true).circleOf S.state p) = false) :
    curlChain R h p (Pi.single S 1) = Pi.single (kinkLift h S true) 1 -
      Pi.single (kinkLift h ⟨S.state, Function.update S.label
        ((D'.resolve a true).circleOf S.state p) true⟩ false) 1 := by
  rw [← kinkIncl_single R h S true, if_pos rfl, ← kinkIncl_single R h _ false,
    if_neg Bool.false_ne_true]
  show _ - kinkIncl R h 1 (basepointMap R (D'.resolve a true) p (Pi.single S 1)) = _
  rw [MarkedPoint.basepointMap_single, if_neg (ne_of_eq_of_ne hS Bool.false_ne_true)]

/-- The formula is a map of complexes. -/
theorem differential_curlChain (ha : ∀ c, c ≤ a) (hp : D'.LiesOn a true (D'.edgeOf (a, 0)) p)
    (z : EnhancedState (D'.resolve a true) → R) :
    differential R D' (curlChain R h p z) =
      curlChain R h p (differential R (D'.resolve a true) z) := by
  have h1 := ReidemeisterI.d'_κₓ_sub (isParts_kink R h)
    (isKinkDifferential_kink R h D'.isPlanar ha) z
  rwa [kinkXi_eq R h ha hp, kinkXi_eq R h ha hp] at h1

/-- If `y ⊗ 1 + z ⊗ x` is a cycle, then `y` is `-x_p z`. -/
theorem eq_of_differential_eq_zero (ha : ∀ c, c ≤ a)
    (hp : D'.LiesOn a true (D'.edgeOf (a, 0)) p) {y z : EnhancedState (D'.resolve a true) → R}
    (hc : differential R D' (resolveIncl R D' a false (h ▸ circleTensor R (D'.resolve a true)
      (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps))) = 0) :
    y = -basepointMap R (D'.resolve a true) p z := by
  have hk := isParts_kink R h
  have hd := isKinkDifferential_kink R h D'.isPlanar ha
  have hx : ∀ t, resolveIncl R D' a false (h ▸ circleTensor R (D'.resolve a true) t) =
    kinkChain R h t := resolveIncl_eqRec_circleTensor R h
  rw [hx, map_add] at hc
  have hs : resolveCoeff R D' a true (kinkIncl R h 1 y + kinkIncl R h DualNumber.eps z) = 0 := by
    rw [map_add, hk.πₛ_κ₁, hk.πₛ_κₓ, add_zero]
  obtain ⟨z', hz'⟩ := ReidemeisterI.mem_X₁.1 ((ReidemeisterI.mem_X₁_iff_πₛ hk hd _).2
    ⟨hs, (congrArg _ hc).trans (map_zero _)⟩)
  have h1 := congrArg (kinkCoeff R h false) hz'
  have h2 := congrArg (kinkCoeff R h true) hz'
  rw [map_add, map_sub, hk.π₁_κ₁, hk.π₁_κₓ, hk.π₁_κₓ, hk.π₁_κ₁, add_zero, zero_sub,
    kinkXi_eq R h ha hp] at h1
  rw [map_add, map_sub, hk.πₓ_κ₁, hk.πₓ_κₓ, hk.πₓ_κₓ, hk.πₓ_κ₁, zero_add, sub_zero] at h2
  rw [h1, h2]

/-- **Khovanov's isomorphism of a positive curl.**  It sends the class of a cycle `z` of the diagram
without the curl to the class of `z ⊗ x - x_p z ⊗ 1`, where `p` is the arc that carries the curl. -/
theorem apply_cycleClass {o' : D'.Orientation} {o : (D'.resolve a true).Orientation}
    (hpos : IsCurlPosition D' o' a o) (hp : D'.LiesOn a true (D'.edgeOf (a, 0)) p)
    {μ : HomologyIso ⟨D'.resolve a true, o⟩ ⟨D', o'⟩}
    (hμ : IsInducedBy (fun _ => curlRelation a h) μ) {i j : ℤ}
    (z : shiftedCycles ℤ (D'.resolve a true) o i j) :
    ∃ hz : curlChain ℤ h p z.1 ∈ shiftedCycles ℤ D' o' i j,
      μ i j (cycleClass ℤ (D'.resolve a true) o i j z) = cycleClass ℤ D' o' i j ⟨_, hz⟩ := by
  have hc := FurtherTheory.KhovanovCycleClass.card_filter_sign_resolve a hpos.2.2.2 hpos.2.2.1
  have hp1 := hc 1
  have hn1 := hc (-1)
  rw [if_pos rfl] at hp1
  rw [if_neg (by decide), add_zero] at hn1
  have key : ∀ I J p' q : ℤ, p' = I → q = J + 1 →
      z.1 ∈ bracketPiece ℤ (D'.resolve a true) p' q →
        curlChain ℤ h p z.1 ∈ bracketPiece ℤ D' I J := by
    rintro I J p' q rfl rfl hz
    have hg := isGraded_kink ℤ h D'.isPlanar J
    refine Submodule.sub_mem _ (hg.κₓ_mem _ _ hz) (hg.κ₁_mem _ _ ?_)
    rw [← kinkXi_eq ℤ h hpos.1 hp]
    exact hg.ξ_mem _ _ hz
  refine ⟨⟨?_, key _ _ _ _ (by rw [hn1]) (by rw [hn1, hp1]; push_cast; ring) z.2.2⟩, ?_⟩
  · refine LinearMap.mem_ker.2 ((differential_curlChain ℤ h hpos.1 hp _).trans ?_)
    rw [LinearMap.mem_ker.1 z.2.1, map_zero]
  · refine (hμ i j).2 z _ ⟨-basepointMap ℤ (D'.resolve a true) p z.1, ?_⟩
    refine (curlChain_apply ℤ h z.1).trans ?_
    rw [neg_tmul, neg_add_eq_sub]

end Checks.CurlFormula
