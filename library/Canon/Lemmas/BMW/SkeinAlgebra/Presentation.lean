import Canon.Lemmas.BMW.ShortPresentation
import Canon.Lemmas.BMW.SkeinAlgebra.Minus
import Canon.Lemmas.BMW.TangleEquiv

/-!
# The short presentation and the algebra of tangles

The generators and relations of Birman and Wenzl present the algebra of tangles modulo the skein
relation and the relation for a curl, if there is at least one strand.

## Main results

* `BMWShortAlgebra.existsUnique_skeinEquiv`: the isomorphism that preserves the generators.
* `BMWShortAlgebra.exists_surjective_tangles`: the same, with the congruence written out.
* `BMWShortAlgebra.SkeinAlgebra.subsingleton_bmw`: for other parameters the algebra of tangles is
  zero.
-/

open FurtherNotions FurtherNotions.UndirectedTangle

namespace BMWShortAlgebra

/-- Over a ring with a square root of `-1` the algebra of generators and relations is the algebra
of tangles. -/
theorem exists_skeinEquiv {R : Type*} [CommRing R] (l m j : Rˣ) (hj : (j : R) * j = -1) {n : ℕ}
    (hn : 0 < n) : ∃ f : BMWShortAlgebra R l m n ≃ₐ[R] SkeinAlgebra R (l : R) m n, ∀ i,
      f (g l m i : BMWShortAlgebra R l m n) =
          SkeinAlgebra.mk (l : R) m (place i (crossing true)) ∧
        f (e l m i) = SkeinAlgebra.mk (l : R) m (place i (comp cap cup)) := by
  have hinv := BWMAlgebra.val_inv_of_mul_self j hj
  have h : (((j⁻¹ * l)⁻¹ : Rˣ) : R) - (j⁻¹ * l : Rˣ) =
      (j⁻¹ * m : Rˣ) * (-BMWAlgebraB.delta l m - 1) := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul, hinv, BMWAlgebraB.delta]
    linear_combination (-(j : R) * (l + (l⁻¹ : Rˣ))) * m.mul_inv
  let F := AlgEquiv.ofBijective _ (BWMAlgebra.toTangle_bijective (j⁻¹ * m) h hn)
  refine ⟨(equivBMWAlgebraB l m).trans ((BWMAlgebra.plusFormEquiv l m j hj n).symm.trans
    (F.trans (SkeinAlgebra.kauffmanEquiv l m hj hn).symm)), fun i => ⟨?_, ?_⟩⟩
  · simp only [AlgEquiv.trans_apply]
    rw [AlgEquiv.symm_apply_eq, SkeinAlgebra.kauffmanEquiv_crossing, hinv,
      ← BWMAlgebra.toTangle_g, ← map_smul, ← BWMAlgebra.ofPlus_g l m j hj, ← toBMWAlgebraB_g]
    rfl
  · simp only [AlgEquiv.trans_apply]
    rw [AlgEquiv.symm_apply_eq, SkeinAlgebra.kauffmanEquiv_cupCap, ← BWMAlgebra.toTangle_e,
      ← map_neg, ← BWMAlgebra.ofPlus_e l m j hj]
    exact congrArg (fun x => F (BWMAlgebra.ofPlus l m j hj n x))
      ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

open MonoidAlgebra (of) in
/-- **The algebra of Birman and Wenzl is the source's algebra of tangles**, for nonzero complex
numbers `l`, `m` and at least one strand.  The latter is the algebra of the monoid of framed tangles
divided by two relations: in any region with `a` and `b` vertical strands beside it, `v` below and
`u` above it, the two crossings add up to `m` times the sum of the two smoothings, and a minimum
with a curl is `l` times the minimum.  There is exactly one isomorphism of algebras that sends `g i`
to the crossing of the strands `i`, `i + 1` and `e i` to the minimum over a maximum at these
strands. -/
theorem existsUnique_skeinEquiv (l m : ℂˣ) {n : ℕ} (hn : 0 < n) :
    ∃! f : BMWShortAlgebra ℂ l m n ≃ₐ[ℂ]
        RingQuot fun x y : MonoidAlgebra ℂ (UndirectedTangle n n) => ∃ a b : ℕ,
          (∃ (v : UndirectedTangle n (a + (2 + b))) (u : UndirectedTangle (a + (2 + b)) n),
            x = of ℂ _ (plug v u (crossing true)) + of ℂ _ (plug v u (crossing false)) ∧
              y = m.1 • (of ℂ _ (plug v u (comp cap cup)) + of ℂ _ (plug v u (strands 2)))) ∨
          ∃ (v : UndirectedTangle n (a + (0 + b))) (u : UndirectedTangle (a + (2 + b)) n),
            x = of ℂ _ (plug v u (comp cup (crossing false))) ∧ y = l.1 • of ℂ _ (plug v u cup),
      ∀ i, f (g l m i).1 = RingQuot.mkAlgHom ℂ _ (of ℂ _ (place i (crossing true))) ∧
        f (e l m i) = RingQuot.mkAlgHom ℂ _ (of ℂ _ (place i (comp cap cup))) := by
  obtain ⟨f, hf⟩ := exists_skeinEquiv l m (Units.mkOfMulEqOne Complex.I (-Complex.I) (by simp))
    Complex.I_mul_I hn
  refine ⟨f, hf, fun f' hf' => AlgEquiv.coe_toAlgHom_injective (algHom_ext l m fun i => ?_)⟩
  exact (hf' i).1.trans (hf i).1.symm

open MonoidAlgebra (single) in
/-- The algebra of Birman and Wenzl as a quotient of the algebra of the monoid of framed tangles:
the tangles on at least one strand map onto it, crossings to `g i` and a minimum over a maximum to
`e i`, and two elements have the same image exactly when the skein relation and the relation for a
curl make them congruent. -/
theorem exists_surjective_tangles (l m : ℂˣ) {n : ℕ} (hn : 0 < n) :
    ∃ F : MonoidAlgebra ℂ (UndirectedTangle n n) →ₐ[ℂ] BMWShortAlgebra ℂ l m n,
      Function.Surjective F ∧
      (∀ i, F (single (place i (crossing true)) 1) = (g l m i).1 ∧
        F (single (place i (comp cap cup)) 1) = e l m i) ∧
      ∀ x y, F x = F y ↔ RingConGen.Rel (fun x y => ∃ a b : ℕ,
          (∃ (v : UndirectedTangle n (a + (2 + b))) (u : UndirectedTangle (a + (2 + b)) n),
            x = single (plug v u (crossing true)) 1 + single (plug v u (crossing false)) 1 ∧
              y = m.1 • (single (plug v u (comp cap cup)) 1 + single (plug v u (strands 2)) 1)) ∨
          ∃ (v : UndirectedTangle n (a + (0 + b))) (u : UndirectedTangle (a + (2 + b)) n),
            x = single (plug v u (comp cup (crossing false))) 1 ∧
              y = l.1 • single (plug v u cup) 1) x y := by
  obtain ⟨f, hf, -⟩ := existsUnique_skeinEquiv l m hn
  have h (r) (x y : MonoidAlgebra ℂ (UndirectedTangle n n)) :
      RingQuot.mkAlgHom ℂ r x = RingQuot.mkAlgHom ℂ r y ↔ RingConGen.Rel r x y := by
    rw [← RingQuot.eqvGen_rel_eq, ← Quot.eq]
    simp [RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def]
  exact ⟨f.symm.toAlgHom.comp (RingQuot.mkAlgHom ℂ _),
    f.symm.surjective.comp (RingQuot.mkAlgHom_surjective ℂ _),
    fun i => ⟨f.symm_apply_eq.2 (hf i).1.symm, f.symm_apply_eq.2 (hf i).2.symm⟩,
    fun x y => f.symm.injective.eq_iff.trans (h _ x y)⟩

open Diagram Diagram.Sliced KauffmanTangleAlgebra in
/-- For the other complex numbers `l`, `m` the algebra of tangles on at least one strand is zero,
unless `m = 0` and `l ^ 2 = -1`. -/
theorem SkeinAlgebra.subsingleton_bmw {l m : ℂ} (h : l = 0 ∨ m = 0 ∧ l ^ 2 ≠ -1) {n : ℕ}
    (hn : 0 < n) : Subsingleton (SkeinAlgebra ℂ l m n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hw (w : List (List Elementary)) (hw : IsSliced w 1 1) :
      IsSliced (inContext [] [] n 0 w) (n + 1) (n + 1) :=
    isSliced_stack (isSliced_padded hw n 0) rfl
  have h₁ : mk l m (ofRows [] (show IsSliced [] (n + 1) (n + 1) from rfl)) = 1 :=
    (congrArg _ (ofRows_nil (n + 1))).trans (map_one _)
  have hneg := class_strand_neg l m (x := inContext [] [] n 0 [[.id, .max], [.crossNeg, .id],
    [.id, .min]]) rfl (hw _ (by decide)) rfl
  rw [h₁] at hneg
  refine subsingleton_of_zero_eq_one ?_
  obtain rfl | ⟨rfl, h⟩ := h
  · rw [← hneg, zero_smul]
  · have hpos := class_strand_pos l 0 (x := inContext [] [] n 0 [[.id, .max], [.crossPos, .id],
      [.id, .min]]) rfl (hw _ (by decide)) rfl
    have key := class_skein l 0 [pad n 0 [.id, .max]] [pad n 0 [.id, .min]] n 1
      (p := inContext [] [] n 0 [[.id, .max], [.crossPos, .id], [.id, .min]])
      (q := inContext [] [] n 0 [[.id, .max], [.crossNeg, .id], [.id, .min]])
      (e := inContext [] [] n 0 [[.id, .max], [.min, .id], [.max, .id], [.id, .min]])
      (i := inContext [] [] n 0 [[.id, .max], [.id, .id, .id], [.id, .min]])
      (by simp [inContext, pad]) (by simp [inContext, pad]) (by simp [inContext, pad])
      (by simp [inContext, pad]) (hw _ (by decide)) (hw _ (by decide)) (hw _ (by decide))
      (hw _ (by decide))
    rw [hpos, h₁, zero_smul] at key
    have h' := congrArg (l • ·) key
    simp only [smul_add, hneg, smul_zero, smul_smul] at h'
    rw [← sq, ← one_smul ℂ (1 : SkeinAlgebra ℂ l 0 (n + 1)), smul_smul, ← add_smul, mul_one] at h'
    exact ((smul_eq_zero.1 h').resolve_left fun h₀ => h (eq_neg_of_add_eq_zero_left h₀)).symm

end BMWShortAlgebra
