/-
Multiplicative universal Vassiliev invariants of pure braids.
-/
import Canon.Lemmas.Braid.Magnus.LowerCentral
import Canon.Lemmas.Braid.UniversalVassiliev

/-!
# Multiplicative universal Vassiliev invariants of pure braids

A homomorphism from the pure braid group to the completed algebra of horizontal chord diagrams
whose values have constant term `1` and whose term of degree one takes the generator `A s t` to
the chord between the strands `s` and `t` is a universal Vassiliev invariant: on the `n`-th
power of the augmentation ideal its term of degree `n` is that of the Magnus expansion. Such a
homomorphism, for example a holonomy, therefore identifies the completion of the group algebra
with the completed algebra of horizontal chord diagrams.

## Main results

* `Braid.component_lin_monoidHom_eq_leading`: the term of degree `n` on the `n`-th power.
* `Braid.isUniversalVassiliev_monoidHom`: the homomorphism is a universal Vassiliev invariant.
-/

open MonoidAlgebra GroupAlgebra ChordDiagram GradedCompletion

namespace Braid

variable {k : Type*} [CommRing k] {m : ℕ}
  (f : ↥(PureBraidGroup m) →* GradedCompletion (HorizontalAlgebra.gradedPart k m))
  (hf : ∀ g, component (HorizontalAlgebra.gradedPart k m) 0 (f g) = 1)

include hf in
/-- The term of degree one of a homomorphism with constant term `1` is additive. -/
theorem component_one_monoidHom_mul (g h : ↥(PureBraidGroup m)) :
    component (HorizontalAlgebra.gradedPart k m) 1 (f (g * h)) =
      component (HorizontalAlgebra.gradedPart k m) 1 (f g) +
        component (HorizontalAlgebra.gradedPart k m) 1 (f h) := by
  rw [map_mul, component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [hf, add_comm]

variable (h1 : ∀ s t (h : s ≠ t), s < t → component (HorizontalAlgebra.gradedPart k m) 1
  (f (pureA s t)) = HorizontalAlgebra.chord k s t h)

include hf h1 in
/-- The term of degree one of such a homomorphism is that of the Magnus expansion. -/
theorem component_one_monoidHom_eq (g : ↥(PureBraidGroup m)) :
    component (HorizontalAlgebra.gradedPart k m) 1 (f g) =
      component (HorizontalAlgebra.gradedPart k m) 1 (magnus k m g) := by
  let a : ↥(PureBraidGroup m) →* Multiplicative (HorizontalAlgebra k m) :=
    { toFun := fun g => Multiplicative.ofAdd
        (component (HorizontalAlgebra.gradedPart k m) 1 (f g))
      map_one' := by
        rw [map_one, component_one, if_neg one_ne_zero]
        rfl
      map_mul' := fun g h => by rw [component_one_monoidHom_mul f hf]; rfl }
  let b : ↥(PureBraidGroup m) →* Multiplicative (HorizontalAlgebra k m) :=
    { toFun := fun g => Multiplicative.ofAdd
        (component (HorizontalAlgebra.gradedPart k m) 1 (magnus k m g))
      map_one' := by
        rw [magnus_one, component_one, if_neg one_ne_zero]
        rfl
      map_mul' := fun g h => by rw [component_one_magnus_mul]; rfl }
  have e : a = b := MonoidHom.eq_of_eqOn_dense (closure_pureA m) (by
    rintro _ ⟨s, t, hst, rfl⟩
    refine congrArg Multiplicative.ofAdd ?_
    rw [h1 s t hst.ne hst, ← leading_single_pureA_sub_one k hst.ne, map_sub, one_def,
      leading_apply, leading_apply, magnusLin_single, magnusLin_single, one_smul, one_smul,
      magnus_one, component_one, if_neg one_ne_zero, sub_zero])
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e g)

include hf h1 in
/-- On the `n`-th power of the augmentation ideal the term of degree `n` of such a homomorphism
is that of the Magnus expansion. -/
theorem component_lin_monoidHom_eq_leading {n : ℕ} {x : MonoidAlgebra k ↥(PureBraidGroup m)}
    (hx : x ∈ augPow k ↥(PureBraidGroup m) n) :
    component (HorizontalAlgebra.gradedPart k m) n (lin k f x) = leading k m n x := by
  have hlow : ∀ d, d ≤ 1 → ∀ z : MonoidAlgebra k ↥(PureBraidGroup m),
      component (HorizontalAlgebra.gradedPart k m) d (lin k f z) = leading k m d z := by
    intro d hd z
    induction z using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add z w hz hw => rw [map_add, map_add, map_add, hz, hw]
    | single g c =>
      rw [lin_single, leading_apply, magnusLin_single, map_smul, map_smul]
      interval_cases d
      · rw [hf, component_zero_magnus]
      · rw [component_one_monoidHom_eq f hf h1]
  induction n generalizing x with
  | zero => exact hlow 0 zero_le_one x
  | succ n ih =>
    rw [augPow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [← augPow_one] at ha
      rw [lin_mul, show n + 1 = 1 + n from add_comm _ _, leading_mul k ha hb, ← ih hb,
        ← hlow 1 le_rfl a, component_mul, Finset.sum_eq_single (1, n)]
      · intro p hp hne
        have hp' : p.1 + p.2 = 1 + n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rcases Nat.lt_or_ge p.1 1 with h | h
        · rw [mem_degreeGE.1 (lin_mem_degreeGE f hf ha) _ h, zero_mul]
        · have h' : p.2 < n := by
            by_contra h''
            exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
          rw [mem_degreeGE.1 (lin_mem_degreeGE f hf hb) _ h', mul_zero]
      · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2
          (rfl : (1, n).1 + (1, n).2 = 1 + n)) h
    · rw [map_add, map_add, map_add, ha, hb]

include hf h1 in
/-- Such a homomorphism is a universal Vassiliev invariant of pure braids. -/
theorem isUniversalVassiliev_monoidHom : IsUniversalVassiliev f := by
  intro s hs
  obtain ⟨y, hy, e1, -⟩ := exists_desingularize_eq_mul (k := k) s _ rfl
  have hρ : SingularBraidMonoid.resolve m 1 s ∈ PureBraidGroup m :=
    PureBraidGroup.mem_iff.2 hs
  set x := y * single (⟨_, hρ⟩ : ↥(PureBraidGroup m)) (1 : k)
  have hx : x ∈ augPow k ↥(PureBraidGroup m) s.doublePoints := mul_mem_augPow_right hy _
  have hxs : MonoidAlgebra.mapDomain Subtype.val x = SingularBraidMonoid.desingularize k m s := by
    change subgroupIncl k (PureBraidGroup m) x = _
    rw [map_mul, subgroupIncl_single, e1]
  refine ⟨x, hxs, fun d hd => mem_degreeGE.1 (lin_mem_degreeGE f hf hx) d hd, ?_⟩
  rw [← lin_apply, component_lin_monoidHom_eq_leading f hf h1 hx]
  exact leading_eq_chordDiagram hs hxs

end Braid
