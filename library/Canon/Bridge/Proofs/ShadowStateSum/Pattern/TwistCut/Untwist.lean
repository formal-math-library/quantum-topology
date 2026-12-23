/-
Matches of nodes undo twists rigidly on the circles of the slots.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowFigure
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.NodeMatch
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Rigid

/-!
# Untwisting

An isotopy that keeps slots and ends in half turns of their circles is changed in collars about
them into one with the same end that turns every circle rigidly all the time.  With a map of the
plane for the nodes this undoes a twist.

## Main results

* `Canon.CraneYetter.exists_rigidIsotopy`: the rigid isotopy;
* `Canon.CraneYetter.exists_isUntwist_of_isotopy`: untwisting from an isotopy and a map of nodes;
* `Canon.CraneYetter.NodeMatch.exists_isUntwist`: untwisting from a match of nodes.
-/

open Set Function Metric
open unitInterval
open scoped Real

noncomputable section

namespace Canon.CraneYetter

/-- A slot map that sends a point of the circle to another turns it accordingly. -/
theorem slotTurn_eq_of_apply {f : ℂ × ℝ → ℂ × ℝ} {m : Fin 4} {e e' : ℂ}
    (h : f (slotPoint m e, -1) = (slotPoint m e', -1)) : slotTurn f m false e = e' := by
  simp only [slotTurn, slotFlip, cond_false, h]
  apply Complex.ext <;> simp [slotPoint, tubeRadius] <;> ring

variable {H H' : ℝ → ℂ × ℝ → ℂ × ℝ} {n : Fin 4}

/-- **The shifts that undo an isotopy on the circle of one slot.** `c` is where it has carried the
point `1`; if at the end it is a rotation, nothing is left to undo. -/
theorem exists_slotShift (hkeep : ∀ t, KeepsSlot (H t) n ∧ KeepsSlot (H' t) n)
    (hleft : ∀ t, LeftInvOn (H' t) (H t) (coneBoundaryModel false))
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (h0 : ∀ x ∈ coneBoundaryModel false, H 0 x = x) {w : ℂ}
    (h1 : ∀ e : ℂ, ‖e‖ = 1 → H 1 (slotPoint n e, -1) = (slotPoint n (w * e), -1)) :
    ∃ (L : ℝ → ℝ → ℝ) (a : I → ℝ → ℝ), (Continuous fun p : ℝ × ℝ => L p.1 p.2) ∧ L 0 0 = 0 ∧
      (Continuous fun q : I × ℝ => a q.1 q.2) ∧ (∀ t, Periodic (a t) 1) ∧
      (∀ t, StrictMono fun x => x + a t x) ∧ a 0 = 0 ∧ a 1 = 0 ∧
      (∀ t x, H t (slotPoint n (Circle.exp (2 * π * x) : ℂ), -1) =
        (slotPoint n (Circle.exp (2 * π * L t x) : ℂ), -1)) ∧
      (∀ t, StrictMono (L t)) ∧ ∀ t x, a t (x + L t 0) = L t x - (x + L t 0) := by
  have hn : ∀ u : Circle, ‖(u : ℂ)‖ ≤ 1 := fun u => (Circle.norm_coe u).le
  have hturn : ∀ t (u : Circle), ‖slotTurn (H t) n false u‖ = 1 := fun t u =>
    ((hkeep t).1.apply_slotTurn false (hn u)).2.2 (Circle.norm_coe u)
  let h : ℝ → Circle → Circle := fun t u =>
    ⟨slotTurn (H t) n false u, mem_sphere_zero_iff_norm.2 (hturn t u)⟩
  have happly : ∀ t (u : Circle),
      H t (slotPoint n u, -1) = (slotPoint n (h t u : ℂ), -1) := fun t u => by
    simpa [slotFlip] using ((hkeep t).1.apply_slotTurn false (hn u)).1
  have hhc : Continuous fun p : ℝ × Circle => h p.1 p.2 := by
    refine Continuous.subtype_mk ?_ _
    simp only [slotTurn, slotFlip, cond_false]
    have hp : Continuous fun p : ℝ × Circle => (p.1, slotPoint n (p.2 : ℂ), (-1 : ℝ)) :=
      continuous_fst.prodMk ((continuous_slotPoint n).comp
        (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_fst.comp (hc.comp_continuous hp
      fun p => ⟨trivial, (slotPoint_mem n (hn p.2)).2⟩)).sub continuous_const).const_smul
        (3 / 40 / tubeRadius : ℝ)
  obtain ⟨L, hLc, hLexp, hL0, hLone, hLm⟩ := exists_circleLift h hhc
    (fun t u v e => by
      have := congrArg (fun u : Circle => slotTurn (H' t) n false u) e
      simp only [h] at this
      rw [slotTurn_slotTurn (hkeep t).1 (hkeep t).2 (hleft t) false (hn u),
        slotTurn_slotTurn (hkeep t).1 (hkeep t).2 (hleft t) false (hn v)] at this
      exact Subtype.ext this)
    (fun u => Subtype.ext (slotTurn_zero h0 n false (hn u)))
  have hend : ∀ x, L 1 x = x + L 1 0 := fun x => by
    have he : ∀ y, Circle.exp (2 * π * L 1 y) =
        Circle.exp (2 * π * (y + L 1 0)) := fun y => by
      have hu : ∀ u : Circle, (h 1 u : ℂ) = w * u := fun u =>
        slotTurn_eq_of_apply (h1 _ (Circle.norm_coe u))
      rw [mul_add, Circle.exp_add, hLexp, hLexp]
      refine Subtype.ext ?_
      rw [Circle.coe_mul, hu, hu]
      simp [mul_comm w]
    have := ShadowRow.sub_eq_sub_of_exp_turns_eq (f := fun y => L 1 y) (g := fun y => y + L 1 0)
      (by fun_prop) (by fun_prop) he x 0
    linarith
  refine ⟨L, fun t x => L t (x - L t 0) - x, hLc, hL0 0, ?_, fun t x => ?_, fun t => ?_, ?_, ?_,
    fun t x => ?_, hLm, fun t x => ?_⟩
  · exact (hLc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.sub (hLc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_const))))).sub continuous_snd
  · show L t (x + 1 - L t 0) - (x + 1) = _
    rw [add_sub_right_comm, hLone]
    ring
  · intro x y hxy
    simp only [add_sub_cancel]
    exact hLm _ (by linarith)
  · funext x
    simp [hL0]
  · funext x
    show L (1 : I) (x - L (1 : I) 0) - x = 0
    rw [show ((1 : I) : ℝ) = 1 from rfl, hend]
    ring
  · rw [happly, hLexp]
  · show L t (x + L t 0 - L t 0) - _ = _
    rw [add_sub_cancel_right]

/-- **The rigid isotopy.**  An isotopy keeping the slots of `S`, which on their circles ends in
rotations whose angles are given by paths of the point `1`, has the same end as one that rotates
these circles all along, by the opposite angles at the end. -/
theorem exists_rigidIsotopy {S : Finset (Fin 4)}
    (hm : ∀ t, MapsTo (H t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hm' : ∀ t, MapsTo (H' t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hleft : ∀ t, LeftInvOn (H' t) (H t) (coneBoundaryModel false))
    (hright : ∀ t, LeftInvOn (H t) (H' t) (coneBoundaryModel false))
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (hc' : ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (h0 : ∀ x ∈ coneBoundaryModel false, H 0 x = x)
    (hkeep : ∀ n ∈ S, ∀ t, KeepsSlot (H t) n ∧ KeepsSlot (H' t) n) {w : ℂ}
    (h1 : ∀ n ∈ S, ∀ e : ℂ, ‖e‖ = 1 → H 1 (slotPoint n e, -1) = (slotPoint n (w * e), -1))
    {angle : Fin 4 → ℝ → ℝ} (hac : ∀ n ∈ S, Continuous (angle n))
    (ha0 : ∀ n ∈ S, angle n 0 = 0)
    (hangle : ∀ n ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      H t (slotPoint n (Circle.exp (angle n t) : ℂ), -1) = (slotPoint n 1, -1)) :
    ∃ G G' : ℝ → ℂ × ℝ → ℂ × ℝ,
      (∀ t, MapsTo (G t) (coneBoundaryModel false) (coneBoundaryModel false)) ∧
      (∀ t, MapsTo (G' t) (coneBoundaryModel false) (coneBoundaryModel false)) ∧
      (∀ t, LeftInvOn (G' t) (G t) (coneBoundaryModel false)) ∧
      (∀ t, LeftInvOn (G t) (G' t) (coneBoundaryModel false)) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => G p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => G' p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, G 0 x = x) ∧
      (∀ x ∈ coneBoundaryModel false, G 1 x = H 1 x) ∧
      (∀ n ∈ S, ∀ t, KeepsSlot (G t) n ∧ KeepsSlot (G' t) n) ∧
      ∀ n ∈ S, ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = 0 ∧ φ 1 = -angle n 1 ∧
        ∀ t, ∀ e : ℂ, ‖e‖ = 1 →
          slotTurn (G t) n false e = Complex.exp ((φ t : ℂ) * Complex.I) * e := by
  choose L a hLc hL00 hac' hper hmono haz hao hL hLm haL using fun n (hn : n ∈ S) =>
    exists_slotShift (hkeep n hn) hleft hc h0 (h1 n hn)
  let amt : Fin 4 → I → ℝ → ℝ := fun n t x => if hn : n ∈ S then a n hn t x else 0
  have hamt : ∀ n (hn : n ∈ S), amt n = a n hn := fun n hn => by simp [amt, hn]
  have hamt0 : ∀ n, n ∉ S → amt n = fun _ _ => 0 := fun n hn => by simp [amt, hn]
  obtain ⟨K, hKc, hK1, hKk, hKa⟩ := exists_slotMotion (a := amt)
    (fun n => by
      by_cases hn : n ∈ S
      · rw [hamt n hn]; exact hac' n hn
      · rw [hamt0 n hn]; exact continuous_const)
    (fun n t => by
      by_cases hn : n ∈ S
      · rw [hamt n hn]; exact hper n hn t
      · rw [hamt0 n hn]; intro x; rfl)
    fun n t => by
      by_cases hn : n ∈ S
      · rw [hamt n hn]; exact hmono n hn t
      · intro x y hxy
        simpa [hamt0 n hn] using hxy
  have hKend : K 0 = 1 ∧ K 1 = 1 := by
    constructor <;> refine hK1 _ fun n => ?_ <;> by_cases hn : n ∈ S
    exacts [hamt n hn ▸ haz n hn, congrFun (hamt0 n hn) 0, hamt n hn ▸ hao n hn,
      congrFun (hamt0 n hn) 1]
  set τ : ℝ → I := projIcc 0 1 zero_le_one
  have hτ : Continuous fun p : ℝ × ℂ × ℝ => ((τ p.1 : ℝ), p.2) :=
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd
  refine ⟨fun t x => shellExtend (K (τ t)) (H (τ t) x),
    fun t x => H' (τ t) (shellExtend (K (τ t))⁻¹ x),
    fun t => (mapsTo_shellExtend _).comp (hm _), fun t => (hm' _).comp (mapsTo_shellExtend _),
    fun t x hx => ?_, fun t x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_,
    fun n hn t => ⟨fun e he => ?_, fun e he => ?_⟩, fun n hn => ?_⟩
  · dsimp only
    rw [leftInvOn_shellExtend _ (hm _ hx)]
    exact hleft _ hx
  · have h := leftInvOn_shellExtend (K (τ t))⁻¹ hx
    rw [inv_inv] at h
    dsimp only
    rw [hright _ (mapsTo_shellExtend _ hx)]
    exact h
  · refine (continuousOn_shellExtend_family hKc).comp (continuousOn_fst.prodMk
      (hc.comp hτ.continuousOn fun p hp => ⟨trivial, hp.2⟩)) fun p hp =>
      ⟨trivial, hm _ hp.2⟩
  · refine hc'.comp ((continuous_fst.comp hτ).continuousOn.prodMk
      (continuousOn_shellExtend_family
        (F := fun u => (K u)⁻¹) (continuous_family_inv (F := K) hKc)))
      fun p hp => ⟨trivial, mapsTo_shellExtend _ hp.2⟩
  · dsimp only
    rw [show τ 0 = 0 from projIcc_left _, hKend.1, show ((0 : I) : ℝ) = 0 from rfl, h0 x hx,
      shellExtend_of_mem _ hx]
    rfl
  · dsimp only
    rw [show τ 1 = 1 from projIcc_right _, hKend.2, show ((1 : I) : ℝ) = 1 from rfl,
      shellExtend_of_mem _ (hm 1 hx)]
    rfl
  · obtain ⟨e₁, p1, p2, p3⟩ := (hkeep n hn (τ t)).1 e he
    obtain ⟨e₂, q1, q2, q3⟩ := (hKk (τ t) n).1 e₁ p1
    exact ⟨e₂, q1, fun h => q2 (p2 h), by dsimp only; rw [p3, q3]⟩
  · obtain ⟨e₁, p1, p2, p3⟩ := (hKk (τ t) n).2 e he
    obtain ⟨e₂, q1, q2, q3⟩ := (hkeep n hn (τ t)).2 e₁ p1
    exact ⟨e₂, q1, fun h => q2 (p2 h), by dsimp only; rw [p3, q3]⟩
  refine ⟨fun t => 2 * π * L n hn (τ t) 0, ?_, ?_, ?_, fun t e he => ?_⟩
  · exact continuous_const.mul ((hLc n hn).comp
      (f := fun t => ((τ t : ℝ), (0 : ℝ)))
      ((continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))).prodMk
        continuous_const))
  · show 2 * π * L n hn (τ 0) 0 = 0
    rw [show τ 0 = 0 from projIcc_left _, show ((0 : I) : ℝ) = 0 from rfl, hL00, mul_zero]
  · -- the path of the point `1` shows how far the lift has gone
    have hc1 : Continuous fun t : I => L n hn t (angle n t / (2 * π)) :=
      (hLc n hn).comp (continuous_subtype_val.prodMk
        (((hac n hn).comp continuous_subtype_val).div_const _))
    have hz : ∀ t : I, Circle.exp (2 * π * L n hn t (angle n t / (2 * π))) =
        Circle.exp (2 * π * 0) := fun t => by
      have h := hL n hn (t : ℝ) (angle n t / (2 * π))
      rw [mul_div_cancel₀ _ (by positivity), hangle n hn t t.2] at h
      rw [mul_zero, Circle.exp_zero]
      exact Subtype.ext (slotPoint_injective n (Prod.ext_iff.1 h).1).symm
    have h := ShadowRow.sub_eq_sub_of_exp_turns_eq hc1 continuous_const hz 1 0
    simp only [show ((1 : I) : ℝ) = 1 from rfl, show ((0 : I) : ℝ) = 0 from rfl, ha0 n hn,
      zero_div, hL00, sub_zero] at h
    have he := haL n hn 1 (angle n 1 / (2 * π))
    rw [hao n hn, Pi.zero_apply, show ((1 : I) : ℝ) = 1 from rfl, h] at he
    show 2 * π * L n hn (τ 1) 0 = -angle n 1
    rw [show τ 1 = 1 from projIcc_right _, show ((1 : I) : ℝ) = 1 from rfl]
    field_simp at he ⊢
    linarith
  · refine slotTurn_eq_of_apply ?_
    obtain ⟨x, hx⟩ := ShadowRow.exists_exp_turns ⟨e, mem_sphere_zero_iff_norm.2 he⟩
    obtain rfl : (Circle.exp (2 * π * x) : ℂ) = e := congrArg Subtype.val hx
    have hk := hKa (τ t) n (x + L n hn (τ t) 0)
    rw [hamt n hn, haL, add_sub_cancel, ← hL n hn] at hk
    dsimp only
    rw [hk, mul_add, Circle.exp_add, Circle.coe_mul, mul_comm, Circle.coe_exp]

variable {τ : ℂ × ℝ → ℂ × ℝ} {S : Finset (Fin 4)} {π' : Equiv.Perm (Fin 4)} {swap : Bool}

/-- **Untwisting from an isotopy and a map of nodes.**  If the isotopy ends in half turns of the
circles, the twist is undone with as many half turns the other way. -/
theorem exists_isUntwist_of_isotopy {turns : Fin 4 → ℤ} {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ContinuousOn g (nodePatch S)) (hgb : BijOn g (nodePatch S) (nodePatch (S.image π')))
    (hm : ∀ t, MapsTo (H t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hm' : ∀ t, MapsTo (H' t) (coneBoundaryModel false) (coneBoundaryModel false))
    (hleft : ∀ t, LeftInvOn (H' t) (H t) (coneBoundaryModel false))
    (hright : ∀ t, LeftInvOn (H t) (H' t) (coneBoundaryModel false))
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (hc' : ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (h0 : ∀ x ∈ coneBoundaryModel false, H 0 x = x)
    (hτ : MapsTo τ (coneBoundaryModel false) (coneBoundaryModel false))
    (hcoord : ∀ b, ∀ p ∈ nodePatch S, H 1 (τ (usedNodeCoord S b p)) =
      usedNodeCoord (S.image π') (xor b swap) (g p))
    (hkeep : ∀ m ∈ S, ∀ t, KeepsSlot (H t) (π' m) ∧ KeepsSlot (H' t) (π' m))
    (hhalf : ∀ m ∈ S, ∀ e : ℂ, ‖e‖ ≤ 1 →
      H' 1 (slotPoint (π' m) e, -1) = (slotPoint (π' m) (halfTurn swap e), -1))
    {angle : Fin 4 → ℝ → ℝ} (hac : ∀ m ∈ S, Continuous (angle (π' m)))
    (ha0 : ∀ m ∈ S, angle (π' m) 0 = 0)
    (hangle : ∀ m ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, H' t (slotPoint (π' m) 1, -1) =
      (slotPoint (π' m) (Complex.exp (angle (π' m) t * Complex.I)), -1))
    (hend : ∀ m ∈ S, angle (π' m) 1 = -(π * turns m)) :
    ∃ G G', IsUntwist τ S π' swap turns g G G' := by
  have hin : ∀ {n : Fin 4}, n ∈ S.image π' → ∃ m ∈ S, π' m = n := fun {n} hn =>
    Finset.mem_image.1 hn
  have hsign : ∀ e, halfTurn swap e = halfTurn swap 1 * e := fun e => by
    cases swap <;> simp [halfTurn]
  obtain ⟨G, G', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ :=
    exists_rigidIsotopy (S := S.image π') (w := halfTurn swap 1) (angle := angle) hm hm' hleft
      hright hc hc' h0 (fun n hn => by obtain ⟨m, hm, rfl⟩ := hin hn; exact hkeep m hm)
      (fun n hn e he => by
        obtain ⟨m, hm, rfl⟩ := hin hn
        have h := hright 1 (slotPoint_mem (π' m) (e := halfTurn swap 1 * e)
          (by rw [← hsign, norm_halfTurn, he])).2
        rw [← hsign] at h ⊢
        rw [hhalf m hm _ (by rw [norm_halfTurn, he]), halfTurn_halfTurn] at h
        exact h)
      (fun n hn => by obtain ⟨m, hm, rfl⟩ := hin hn; exact hac m hm)
      (fun n hn => by obtain ⟨m, hm, rfl⟩ := hin hn; exact ha0 m hm)
      (fun n hn t ht => by
        obtain ⟨m, hm, rfl⟩ := hin hn
        have h := hright t (slotPoint_mem (π' m) (e := 1) (by simp)).2
        rw [hangle m hm t ht] at h
        rw [Circle.coe_exp]
        exact h)
  refine ⟨G, G', hg, hgb, fun b p hp => ?_, g1, g2, g3, g4, g5, g6, g7,
    fun m hm => g9 _ (Finset.mem_image_of_mem _ hm), fun m hm => ?_, fun m hm => ?_⟩
  · rw [g8 _ (hτ (((sideHoles_eq_inter _ _).subset ((bijOn_usedNodeCoord S b).mapsTo hp)).1
      |> coneHalf_subset b))]
    exact hcoord b p hp
  · obtain ⟨φ, h1, h2, h3, h4⟩ := g10 _ (Finset.mem_image_of_mem π' hm)
    exact ⟨φ, h1, h2, by rw [h3, hend m hm, neg_neg], h4⟩
  · -- the end turns the point `1` by the parity
    have h := hangle m hm 1 ⟨zero_le_one, le_rfl⟩
    rw [hhalf m hm 1 (by simp), hend m hm] at h
    have h' := slotPoint_injective _ (Prod.ext_iff.1 h).1
    have hexp : Complex.exp (((-(π * turns m) : ℝ) : ℂ) * Complex.I) = (-1 : ℂ) ^ turns m := by
      rw [show (((-(π * turns m) : ℝ) : ℂ) * Complex.I) =
          -((turns m : ℂ) * (π * Complex.I)) by push_cast; ring,
        Complex.exp_neg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rcases Int.even_or_odd (turns m) with hp | hp
      · simp [hp.neg_one_zpow]
      · simp [hp.neg_one_zpow]
    rw [hexp] at h'
    rcases Int.even_or_odd (turns m) with hp | hp <;> rw [hp.neg_one_zpow] at h' <;>
      cases swap <;> simp [halfTurn, Int.not_odd_iff_even, hp] at h' ⊢
    all_goals norm_num at h'

/-- **A match of nodes untwists.** -/
theorem NodeMatch.exists_isUntwist {next : Fin 4 → Fin 4} {turn : Fin 4 → ℝ}
    (M : NodeMatch τ next swap turn)
    (hτ : MapsTo τ (coneBoundaryModel false) (coneBoundaryModel false))
    (htwist : ∀ m e, ‖e‖ ≤ 1 → τ (slotPoint m e, -1) = (slotPoint (next m) e, -1))
    (hπ : ⇑π' = next) {turns : Fin 4 → ℤ} (hturns : ∀ m ∈ S, turn (next m) = -(π * turns m)) :
    ∃ G G', IsUntwist τ S π' swap turns M.plane G G' := by
  subst hπ
  refine exists_isUntwist_of_isotopy (H := M.isotopyInv) (H' := M.isotopy) (angle := M.angle)
    (M.continuousOn_plane.mono (nodePatch_subset S)) (M.bijOn_plane S) M.mapsTo_isotopyInv
    M.mapsTo_isotopy M.isotopy_isotopyInv M.isotopyInv_isotopy M.continuousOn_isotopyInv
    M.continuousOn_isotopy (fun x hx => ?_) hτ (fun b p hp => ?_)
    (fun m _ t => (M.keepsSlot t _).symm) (fun m _ e he => ?_) (fun m _ => M.continuous_angle _)
    (fun m _ => M.angle_zero _) (fun m _ t ht => M.isotopy_angle _ t ht)
    fun m hm => (M.angle_one _).trans (hturns m hm)
  · conv_lhs => rw [← M.isotopy_zero x hx]
    exact M.isotopyInv_isotopy 0 hx
  · have hx := coneHalf_subset b ((sideHoles_eq_inter _ _).subset
      ((bijOn_usedNodeCoord S b).mapsTo hp)).1
    have h := M.isotopy_one _ (M.mapsTo_face hx)
    rw [M.faceInv_face hx] at h
    rw [← h, M.isotopyInv_isotopy 1 (M.mapsTo_face hx)]
    exact M.face_coord S b p hp
  · have hn : ‖halfTurn swap e‖ ≤ 1 := by rwa [norm_halfTurn]
    have h := M.faceInv_face (slotPoint_mem m hn).2
    rw [M.face_point m _ hn, halfTurn_halfTurn] at h
    rw [M.isotopy_one _ (slotPoint_mem _ he).2, h, htwist m _ hn]

end Canon.CraneYetter

end
