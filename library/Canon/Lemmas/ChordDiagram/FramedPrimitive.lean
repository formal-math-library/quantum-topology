/-
The primitive elements of framed and of unframed chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.ReducedBialgebra
import Canon.Lemmas.ChordDiagram.SplitDeframe
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Primitive elements and deframing

The deframing operator of chord diagrams on a circle commutes with the coproduct, so it lifts a
primitive unframed class to a primitive class modulo the four-term relations alone. In
characteristic zero it fixes the primitive classes of degree at least two, so the projection onto
unframed chord diagrams is injective on them.

## Main results

* `ChordDiagram.comul_deframe`: the deframing operator is a map of coalgebras.
* `ChordDiagram.deframe_eq_self_of_comul_eq`: it fixes primitive classes of degree at least two.
-/

noncomputable section

open scoped TensorProduct
open Finset

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- The coproduct of the diagram with one chord. -/
theorem comul_of_one_chord :
    comul R 1 (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
      = Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ⊗ₜ[R] 1
        + 1 ⊗ₜ[R] Space.of R (OnCircles.mk ![[0, 0]] (by decide)) := by
  have hw : IsCode (![[0, 0]] : Fin 1 → List ℕ) := by decide
  rw [← Space.ofWords_of_isCode R hw, comul_ofWords R hw, comulWords,
    show (flat ![[0, 0]]).toFinset = insert (0 : ℕ) ∅ by decide,
    sum_powerset_insert (notMem_empty _), powerset_empty, sum_singleton, sum_singleton,
    show restrict ![[0, 0]] ∅ = (fun _ => [] : Fin 1 → List ℕ) by decide,
    show restrict ![[0, 0]] (insert 0 ∅ \ ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 0]] (insert 0 ∅) = ![[0, 0]] by decide,
    show restrict ![[0, 0]] (insert 0 ∅ \ insert 0 ∅) = (fun _ => [] : Fin 1 → List ℕ) by decide,
    Space.ofWords_of_isCode R isCode_empty, ← Space.one_eq_of, add_comm]

/-- All chords of a Gauss code on one circle have both feet on that circle. -/
theorem toFinset_flat_subset_selfOn {w : Fin 1 → List ℕ} (hw : IsCode w) :
    (flat w).toFinset ⊆ selfOn 0 w := fun a ha => by
  obtain ⟨c, hc⟩ := mem_flat.mp (List.mem_toFinset.mp ha)
  rw [Subsingleton.elim c 0] at hc
  exact mem_selfOn.mpr (isCode_one_iff.mp hw a hc)

/-- Sending a diagram with `n` chords to `t ^ n` respects the coproducts when `t` is primitive. -/
theorem comul_onlyOn_pow {t : Space R 1} (ht : comul R 1 t = t ⊗ₜ[R] 1 + 1 ⊗ₜ[R] t)
    (x : Space R 1) :
    comul R 1 (onlyOn R 0 (fun j => t ^ j) x)
      = TensorProduct.map (onlyOn R 0 fun j => t ^ j) (onlyOn R 0 fun j => t ^ j)
          (comul R 1 x) := by
  suffices h : (comul R 1).comp (onlyOn R 0 fun j => t ^ j)
      = (TensorProduct.map (onlyOn R 0 fun j => t ^ j) (onlyOn R 0 fun j => t ^ j)).comp
          (comul R 1) from LinearMap.congr_fun h x
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have hsub := toFinset_flat_subset_selfOn hw
  have hpow : ∀ n : ℕ, comul R 1 (t ^ n) = (t ⊗ₜ[R] 1 + 1 ⊗ₜ[R] t) ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, ChordDiagram.comul_one, Algebra.TensorProduct.one_def]
    | succ n ih => rw [pow_succ, pow_succ, ChordDiagram.comul_mul, ih, ht]
  rw [← Space.ofWords_of_isCode R hw, LinearMap.comp_apply, LinearMap.comp_apply,
    comul_ofWords R hw, comulWords, map_sum]
  have h1 := onlyOn_restrict R 0 (fun j => t ^ j) hw (J := (flat w).toFinset) subset_rfl
  rw [restrict_toFinset_flat, if_pos hsub] at h1
  rw [h1, hpow, (Commute.all _ _).add_pow]
  have hterm : ∀ J ∈ (flat w).toFinset.powerset,
      TensorProduct.map (onlyOn R 0 fun j => t ^ j) (onlyOn R 0 fun j => t ^ j)
          (Space.ofWords R (restrict w J)
            ⊗ₜ[R] Space.ofWords R (restrict w ((flat w).toFinset \ J)))
        = (t ^ J.card) ⊗ₜ[R] (t ^ ((flat w).toFinset.card - J.card)) := by
    intro J hJ
    rw [TensorProduct.map_tmul, onlyOn_restrict R 0 _ hw (mem_powerset.mp hJ),
      onlyOn_restrict R 0 _ hw sdiff_subset, if_pos ((mem_powerset.mp hJ).trans hsub),
      if_pos (sdiff_subset.trans hsub), card_sdiff_of_subset (mem_powerset.mp hJ)]
  rw [sum_congr rfl hterm, sum_powerset_apply_card (f := fun m =>
    (t ^ m) ⊗ₜ[R] (t ^ ((flat w).toFinset.card - m)))]
  refine sum_congr rfl fun m _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, nsmul_eq_mul, mul_comm]

/-- Sending a diagram with `n` chords to `t ^ n` respects the counits when `t` is primitive of
degree one. -/
theorem counit_onlyOn_pow {t : Space R 1} (ht : (Space.unitCounit R).2 t = 0) (x : Space R 1) :
    (Space.unitCounit R).2 (onlyOn R 0 (fun j => t ^ j) x) = (Space.unitCounit R).2 x := by
  suffices h : (Space.unitCounit R).2.comp (onlyOn R 0 fun j => t ^ j) = (Space.unitCounit R).2
    from LinearMap.congr_fun h x
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have hval := onlyOn_restrict R 0 (fun j => t ^ j) hw (J := (flat w).toFinset) subset_rfl
  rw [restrict_toFinset_flat, if_pos (toFinset_flat_subset_selfOn hw),
    Space.ofWords_of_isCode R hw] at hval
  rw [LinearMap.comp_apply, hval, Space.unitCounit_snd_of, OnCircles.order_mk_eq_card hw]
  rcases Nat.eq_zero_or_pos (flat w).toFinset.card with h | h
  · rw [h, pow_zero, if_pos rfl, Space.unitCounit_snd_one]
  · rw [if_neg h.ne', ← Nat.succ_pred_eq_of_pos h, pow_succ, Space.unitCounit_snd_mul, ht,
      mul_zero]

/-- The deframing operator of chord diagrams on a circle is a map of coalgebras. -/
theorem comul_deframe (x : Space R 1) :
    comul R 1 (deframe R 1 x)
      = TensorProduct.map (deframe R 1) (deframe R 1) (comul R 1 x) := by
  set t : Space R 1 := -Space.of R (OnCircles.mk ![[0, 0]] (by decide)) with ht
  have htc : comul R 1 t = t ⊗ₜ[R] 1 + 1 ⊗ₜ[R] t := by
    rw [ht, map_neg, comul_of_one_chord, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_add]
  have hte : (Space.unitCounit R).2 t = 0 := by
    rw [ht, map_neg, Space.unitCounit_snd_of, OnCircles.order_theta, if_neg one_ne_zero, neg_zero]
  letI : Coalgebra.IsCocomm R (Space R 1) :=
    ⟨LinearMap.ext fun y => comm_comul R y⟩
  let f : Space R 1 →ₗc[R] Space R 1 :=
    { toLinearMap := onlyOn R 0 fun j => t ^ j
      counit_comp := LinearMap.ext (counit_onlyOn_pow R hte)
      map_comp_comul := LinearMap.ext fun y => (comul_onlyOn_pow R htc y).symm }
  let F : Space R 1 →ₗc[R] Space R 1 := (Bialgebra.mulCoalgHom R (Space R 1)).comp
    ((Coalgebra.TensorProduct.map f (CoalgHom.id R (Space R 1))).comp
      (Coalgebra.comulCoalgHom R (Space R 1)))
  have hF : F.toLinearMap = deframe R 1 := by
    rw [deframe_eq_deframeOn]
    rfl
  rw [← hF]
  exact (CoalgHomClass.map_comp_comul_apply F x).symm

/-- The deframing operator fixes the primitive classes of degree at least two in characteristic
zero. -/
theorem deframe_eq_self_of_comul_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {x : Space K 1} (hd : x ∈ Space.degree K 1 n)
    (hp : comul K 1 x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x) : deframe K 1 x = x := by
  have hcount : onlyOn K 0 (fun _ => (1 : K)) x = 0 := by
    have h := mul'_map_onlyOn_comul K 0 (1 : K) x
    rw [hp, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply,
      onlyOn_eq_zero_of_mem_degree K 0 (g := fun j => if j = 1 then (1 : K) else 0)
        (n := n) (by exact if_neg (by omega)) hd,
      onlyOn_eq_zero_of_mem_degree K 0 (g := fun j => if j = 1 then (1 : K) else 0)
        (n := 0) (by exact if_neg zero_ne_one)
        (SetLike.GradedOne.one_mem (A := Space.degree K 1)),
      zero_mul, zero_mul, add_zero] at h
    rw [onlyOn_congr_of_mem_degree K 0 (g := fun j => (j : K) • (1 : K) ^ j)
      (g' := fun _ => (n : K) • (1 : K)) (by rw [one_pow]) hd] at h
    rw [onlyOn_smul K 0 (n : K) (fun _ => (1 : K)), LinearMap.smul_apply] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  set t : Space K 1 := -Space.of K (OnCircles.mk ![[0, 0]] (by decide)) with ht
  have hx : onlyOn K 0 (fun j => t ^ j) x = 0 := by
    rw [onlyOn_congr_of_mem_degree K 0 (g' := fun _ => t ^ n) rfl hd, onlyOn_const,
      LinearMap.comp_apply, hcount, map_zero]
  have hone : onlyOn K 0 (fun j => t ^ j) (1 : Space K 1) = 1 := by
    rw [Space.one_eq_of, ← Space.ofWords_of_isCode K isCode_empty,
      onlyOn_ofWords K 0 _ isCode_empty, onlyWords, if_pos fun _ _ => rfl, List.length_nil,
      Nat.zero_div, pow_zero, Space.ofWords_of_isCode K isCode_empty, ← Space.one_eq_of]
  rw [deframe_eq_deframeOn]
  change TensorProduct.lift (Space.connectedSum (0 : Fin 1))
    (TensorProduct.map (onlyOn K 0 fun j => t ^ j) LinearMap.id (comul K 1 x)) = x
  rw [hp, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, TensorProduct.lift.tmul, hx, hone, LinearMap.map_zero₂,
    zero_add, LinearMap.id_apply, ← Space.mul_eq_connectedSum, one_mul]

/-- In every degree the projection onto unframed chord diagrams maps the primitive classes onto
the primitive unframed classes: deframing gives a primitive preimage. -/
theorem comul_unframedSection {y : ReducedSpace R 1}
    (hy : ReducedSpace.comul R 1 y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    comul R 1 (unframedSection R 1 y)
      = unframedSection R 1 y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] unframedSection R 1 y := by
  set x := unframedSection R 1 y with hx
  have hfix : deframe R 1 x = x := by
    rw [hx, ← unframedSection_toReduced, toReduced_unframedSection]
  have h := comul_deframe R x
  rw [hfix, ← unframedSection_comp_toReduced, TensorProduct.map_comp, LinearMap.comp_apply,
    ← ReducedSpace.comul_toReduced, hx, toReduced_unframedSection, hy, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul, unframedSection_one] at h
  exact h

end ChordDiagram

end
