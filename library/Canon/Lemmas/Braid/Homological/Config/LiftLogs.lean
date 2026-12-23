import Canon.Lemmas.Braid.Homological.Config.Connected
import Canon.Lemmas.Topology.LogChange

/-!
# The logarithms of the lift of a homeomorphism of the disc

Let `h` be a member of `Braid.discHomeoGroup P` that is joined to the identity by a continuous
family `J` of injective maps of the disc into the plane fixing the boundary circle (the marked
points may move), and let `F` be the lift of the action of `h` on the configurations of `n`
points that fixes a point above a configuration of boundary points.  Then `F` adds to the two
logarithms the changes of the logarithms of the differences of the moving points along the
family, so on any set with given branches of the two logarithms the lift is known as soon as
those changes are.

## Main results

* `Braid.Config.log_lift_of_family`: the logarithms of the lift.
* `Braid.Config.logChange_movedProd`, `Braid.Config.logChange_movedSep`: the changes as sums
  over the differences of two points.
-/

open Set Metric Function UnorderedConfigurationSpace

namespace Braid.Config

variable {P : Finset (ball (0 : ℂ) 1)} {n : ℕ} {J : unitInterval → closedBall (0 : ℂ) 1 → ℂ}

/-- At a configuration of boundary points fixed by the family, the moved product of squared
differences is constant in time, so its logarithm does not change. -/
theorem logChange_movedSep_of_boundary (hfix : ∀ s, ∀ z : closedBall (0 : ℂ) 1,
    ‖(z : ℂ)‖ = 1 → J s z = z) (w : Tuples P n) (hw : ∀ i, ‖point w i‖ = 1) :
    Complex.logChange (fun s => movedSep (J s) (mk w)) = 0 := by
  have h : (fun s => movedSep (J s) (mk w)) = fun _ => sepSq (mk w) := by
    funext s
    show (∏ i, ∏ j ∈ Finset.Ioi i, (J s (w.1 i).1 - J s (w.1 j).1) ^ 2) = _
    simp only [hfix s _ (hw _)]
    rfl
  rw [h]
  exact Complex.logChange_const (movedSep_ne_zero Subtype.val_injective _)

/-- **The logarithms of the lift.**  Along a family of injective maps that starts at the inclusion
and ends at `h`, the lift of `h` fixing `x₀` adds to each logarithm the change of the logarithm of
the moved function, less that change at `x₀`. -/
theorem log_lift_of_family
    (hJc : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => J q.1 q.2)
    (hinj : ∀ s, Injective (J s)) (h0 : ∀ z, J 0 z = z) {h : discHomeoGroup P}
    (h1 : ∀ z, J 1 z = h.1 z)
    {F : LogCover.Total (funs (P := P) (n := n)) → LogCover.Total (funs (P := P) (n := n))}
    (hF : Continuous F) (hFp : ∀ x, LogCover.proj (F x) = mapFun h (LogCover.proj x))
    (hFd : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    {x₀ : LogCover.Total (funs (P := P) (n := n))} (hx₀ : F x₀ = x₀)
    (x : LogCover.Total (funs (P := P) (n := n))) :
    LogCover.log (F x) 0 = LogCover.log x 0 +
        (Complex.logChange (fun s => movedProd (J s) (LogCover.proj x)) -
          Complex.logChange (fun s => movedProd (J s) (LogCover.proj x₀))) ∧
      LogCover.log (F x) 1 = LogCover.log x 1 +
        (Complex.logChange (fun s => movedSep (J s) (LogCover.proj x)) -
          Complex.logChange (fun s => movedSep (J s) (LogCover.proj x₀))) := by
  let G : Fin 2 → unitInterval × Space P n → ℂ :=
    ![fun q => movedProd (J q.1) q.2, fun q => movedSep (J q.1) q.2]
  have hc := continuous_moved (P := P) (n := n) (J := J) hJc
  have hG : ∀ i, Continuous (G i) := fun i => by fin_cases i; exacts [hc.1, hc.2]
  have hG0 : ∀ i q, G i q ≠ 0 := fun i q => by
    fin_cases i
    exacts [movedProd_ne_zero (hinj q.1) q.2, movedSep_ne_zero (hinj q.1) q.2]
  have hJ0 : J 0 = Subtype.val := funext h0
  have hzero : ∀ i c, G i (0, c) = funs i c := fun i c => by
    fin_cases i
    exacts [congrArg (fun j => movedProd j c) hJ0, congrArg (fun j => movedSep j c) hJ0]
  obtain ⟨U, hU, hUexp, hU0, hUdeck⟩ :=
    LogCover.exists_log_continuation (g := funs (P := P) (n := n)) hG hG0 hzero
  have hfix : mapFun h (LogCover.proj x₀) = LogCover.proj x₀ := by rw [← hFp, hx₀]
  have hone : ∀ i x, Complex.exp (U i (1, x)) = funs i (mapFun h (LogCover.proj x)) := fun i x => by
    rw [hUexp]
    fin_cases i
    exacts [(moved_eq_of_mem h h1 _).1, (moved_eq_of_mem h h1 _).2]
  have hκ : ∀ i, Complex.exp (U i (1, x₀) - LogCover.log x₀ i) = 1 := fun i => by
    rw [Complex.exp_sub, hone, hfix, LogCover.exp_log, div_self (funs_ne_zero i _)]
  let F' : LogCover.Total (funs (P := P) (n := n)) → LogCover.Total (funs (P := P) (n := n)) :=
    fun x => ⟨(mapFun h (LogCover.proj x), fun i => U i (1, x) - (U i (1, x₀) - LogCover.log x₀ i)),
      fun i => by rw [Complex.exp_sub, hκ, div_one, hone]⟩
  have heq : F = F' := by
    refine lift_unique hF ?_ (fun x => hFp x) hFd (fun a x => LogCover.ext rfl fun i => ?_)
      (x₀ := x₀) (hx₀.trans (LogCover.ext hfix.symm fun i => ?_))
    · exact LogCover.continuous_of_components
        ((continuous_mapFun h).comp LogCover.continuous_proj) fun i =>
          ((hU i).comp (continuous_const.prodMk continuous_id)).sub continuous_const
    · show U i (1, LogCover.deck a x) - (U i (1, x₀) - LogCover.log x₀ i) =
        U i (1, x) - (U i (1, x₀) - LogCover.log x₀ i) + _
      rw [hUdeck]
      ring
    · show LogCover.log x₀ i = U i (1, x₀) - (U i (1, x₀) - LogCover.log x₀ i)
      ring
  have key : ∀ i x, LogCover.log (F x) i = LogCover.log x i +
      (Complex.logChange (fun s => G i (s, LogCover.proj x)) -
        Complex.logChange (fun s => G i (s, LogCover.proj x₀))) := by
    intro i y
    have hch : ∀ z, Complex.logChange (fun s => G i (s, LogCover.proj z)) =
        U i (1, z) - LogCover.log z i := fun z => by
      rw [Complex.logChange_eq (ℓ := fun s => U i (s, z))
        ((hU i).comp (continuous_id.prodMk continuous_const)) fun s => hUexp i s z, hU0]
    rw [heq, hch, hch]
    show U i (1, y) - (U i (1, x₀) - LogCover.log x₀ i) = _
    ring
  exact ⟨key 0 x, key 1 x⟩

/-- The change of the logarithm of the moved product is the sum of the changes along the
differences of the moving points and the moving marked points. -/
theorem logChange_movedProd
    (hJc : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => J q.1 q.2)
    (hinj : ∀ s, Injective (J s)) (w : Tuples P n) :
    Complex.logChange (fun s => movedProd (J s) (mk w)) =
      ∑ i, ∑ p ∈ P, Complex.logChange (fun s => J s (w.1 i).1 - markedImage (J s) p) := by
  have hp : ∀ z, Continuous fun s => J s z := fun z =>
    hJc.comp (continuous_id.prodMk continuous_const)
  have hc : ∀ i p, Continuous fun s => J s (w.1 i).1 - markedImage (J s) p := fun i p =>
    (hp _).sub (hp _)
  have h0 : ∀ i, ∀ p ∈ P, ∀ s, J s (w.1 i).1 - markedImage (J s) p ≠ 0 := fun i p hpP s =>
    sub_ne_zero.2 fun e => (w.1 i).2 ⟨p, hpP, (congrArg Subtype.val (hinj s e)).symm⟩
  show Complex.logChange (fun s => ∏ i, ∏ p ∈ P, (J s (w.1 i).1 - markedImage (J s) p)) = _
  rw [Complex.logChange_prod Finset.univ (fun i s => ∏ p ∈ P, (J s (w.1 i).1 - markedImage (J s) p))
    (fun i _ => continuous_finsetProd _ fun p _ => hc i p)
    fun i _ s => Finset.prod_ne_zero_iff.2 fun p hpP => h0 i p hpP s]
  exact Finset.sum_congr rfl fun i _ =>
    Complex.logChange_prod P _ (fun p _ => hc i p) fun p hpP => h0 i p hpP

/-- The change of the logarithm of the moved product of squared differences is twice the sum of
the changes along the differences of the moving points. -/
theorem logChange_movedSep
    (hJc : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => J q.1 q.2)
    (hinj : ∀ s, Injective (J s)) (w : Tuples P n) :
    Complex.logChange (fun s => movedSep (J s) (mk w)) =
      2 * ∑ i, ∑ j ∈ Finset.Ioi i,
        Complex.logChange (fun s => J s (w.1 i).1 - J s (w.1 j).1) := by
  have hp : ∀ z, Continuous fun s => J s z := fun z =>
    hJc.comp (continuous_id.prodMk continuous_const)
  have hc : ∀ i j, Continuous fun s => J s (w.1 i).1 - J s (w.1 j).1 := fun i j =>
    (hp _).sub (hp _)
  have h0 : ∀ i, ∀ j ∈ Finset.Ioi i, ∀ s, J s (w.1 i).1 - J s (w.1 j).1 ≠ 0 := fun i j hj s =>
    sub_ne_zero.2 fun e => (Finset.mem_Ioi.1 hj).ne (w.2 (Subtype.ext (hinj s e)))
  show Complex.logChange (fun s =>
    ∏ i, ∏ j ∈ Finset.Ioi i, (J s (w.1 i).1 - J s (w.1 j).1) ^ 2) = _
  rw [Complex.logChange_prod Finset.univ
    (fun i s => ∏ j ∈ Finset.Ioi i, (J s (w.1 i).1 - J s (w.1 j).1) ^ 2)
    (fun i _ => continuous_finsetProd _ fun j _ => (hc i j).pow 2)
    fun i _ s => Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero 2 (h0 i j hj s), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.logChange_prod (Finset.Ioi i) (fun j s => (J s (w.1 i).1 - J s (w.1 j).1) ^ 2)
    (fun j _ => (hc i j).pow 2) fun j hj s => pow_ne_zero 2 (h0 i j hj s), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [pow_two, two_mul]
  exact Complex.logChange_mul (hc i j) (h0 i j hj) (hc i j) (h0 i j hj)

end Braid.Config
