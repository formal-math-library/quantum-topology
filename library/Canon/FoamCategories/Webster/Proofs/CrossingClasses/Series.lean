import Canon.Lemmas.FloerLinks.Webster.TensorCorner
import Canon.FoamCategories.Webster.Braiding
import Canon.FoamCategories.Webster.Proofs.RedKLR.Order
import Canon.FoamCategories.Webster.Proofs.RedOrder.OrderedReds
import Canon.Bridge.Proofs.Stendhal.Equiv

/-!
# Graded dimensions as series

With degrees in units of `1 / D` the series of a graded dimension is the image of the polynomial
with `T ^ (-D)` for the variable.  So the graded dimensions of `T^λ`, and those of the bimodule of
a crossing once its corners are those of the algebra of coloured red strands, are images of
`seqGdim`.

## Main definitions

* `FloerLinks.Webster.HasCrossingCorners`: the dimensions of the corners of the bimodule of a
  crossing.

## Main results

* `FloerLinks.Webster.gram_eq_seqGdim`
* `FloerLinks.Webster.pieceSeries_crossing_eq_seqGdim`
-/

universe u v

open scoped LaurentPolynomial

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

/-- A power of the variable. -/
theorem zpow_val_eq_T {z : ℤ[T;T⁻¹]ˣ} (hz : (z : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (m : ℤ) :
    ((z ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T m := by
  induction m with
  | zero => simp
  | succ m ih => rw [zpow_add_one, Units.val_mul, ih, hz, ← LaurentPolynomial.T_add]
  | pred m ih =>
    refine (Units.mul_left_inj z).1 ?_
    rw [hz, ← LaurentPolynomial.T_add, sub_add_cancel, ← ih]
    conv_lhs => rw [← hz, ← Units.val_mul, ← zpow_add_one, sub_add_cancel]

/-- The coefficient of `q^(-j/D)` of the series of a polynomial. -/
theorem coeff_algebraMap (p : ℤ[T;T⁻¹]) (j : ℤ) :
    QSeries.coeff (algebraMap ℤ[T;T⁻¹] QSeries p) j = p.coeff (-j) := by
  have h := coeff_shiftHom (LaurentPolynomial.invert p) j
  rw [LaurentPolynomial.invert_apply] at h
  rw [← h]
  refine congrArg (fun x => QSeries.coeff (QSeries.ofPolynomial x) j) ?_
  exact LaurentPolynomial.ext fun a => by
    show _ = (LaurentPolynomial.invert (LaurentPolynomial.invert p)).coeff a
    rw [LaurentPolynomial.invert_apply, LaurentPolynomial.invert_apply, neg_neg]

/-- The coefficients of a polynomial in `T ^ (-D)` times a power of `T`. -/
theorem coeff_zpow_mul_eval₂ {D : ℕ} [NeZero D] {z : ℤ[T;T⁻¹]ˣ}
    (hz : (z : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (F : ℤ) (p : ℤ[T;T⁻¹]) (j : ℤ) :
    (((z ^ F : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (z ^ (-(D : ℤ))) p).coeff (-j) =
      if (D : ℤ) ∣ j + F then p.coeff ((j + F) / D) else 0 := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | C_mul_T n a =>
    rw [LaurentPolynomial.eval₂_C_mul_T, Int.coe_castRingHom, ← zpow_mul, ← mul_left_comm, zpow_val_eq_T hz,
      zpow_val_eq_T hz, ← LaurentPolynomial.T_add, ← zsmul_eq_mul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T_apply,
      ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      LaurentPolynomial.T_apply]
    by_cases h : (D : ℤ) ∣ j + F
    · obtain ⟨m, hm⟩ := h
      rw [hm, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (NeZero.ne _)]
      refine congrArg (a • ·) ?_
      by_cases hn : n = m
      · rw [if_pos hn, if_pos (by rw [hn]; linarith)]
      · rw [if_neg hn, if_neg fun e => hn (mul_left_cancel₀ (NeZero.ne (D : ℤ)) (by linarith))]
    · rw [if_neg h, if_neg fun e => h ⟨n, by linarith⟩, smul_zero]

/-- A series with the coefficients of a polynomial in every `D`-th degree is its image. -/
theorem eq_algebraMap_of_coeff {D : ℕ} [NeZero D] {z : ℤ[T;T⁻¹]ˣ}
    (hz : (z : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) {F : ℤ} {p : ℤ[T;T⁻¹]} {f : QSeries}
    (h₁ : ∀ n : ℤ, QSeries.coeff f (D * n - F) = p.coeff n)
    (h₂ : ∀ j : ℤ, ¬ (D : ℤ) ∣ j + F → QSeries.coeff f j = 0) :
    f = algebraMap ℤ[T;T⁻¹] QSeries (((z ^ F : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (z ^ (-(D : ℤ))) p) := by
  refine qSeries_ext fun j => ?_
  rw [coeff_algebraMap, coeff_zpow_mul_eval₂ hz]
  split_ifs with h
  · rw [← h₁, Int.mul_ediv_cancel' h, add_sub_cancel_right]
  · exact h₂ j h

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [hQ : Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The weights `1` of the red colours of an extended datum. -/
abbrev redOrigin (I : Type u) : Fin 1 → I ⊕ ℕ → ℕ :=
  fun _ => Sum.elim (fun _ => 0) fun _ => 1

/-- The corners of `T^λ` of this library and of the other one have the same dimensions. -/
theorem finrank_corner_eq_gdim {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (s t : StendhalTriple ls ν) (n : ℤ) :
    (Module.finrank k (IdemModule.corner (TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q
        ls ν) (TensorProductAlgebra.idem Q ls s) (TensorProductAlgebra.idem Q ls t) n) : ℤ) =
      (Canon.TensorProductAlgebra.gdim hQ.out.toOther ls (s.toTriple hν) (t.toTriple hν)).coeff
        n := by
  rw [Canon.TensorProductAlgebra.coeff_gdim]
  let e := TensorProductAlgebra.otherEquiv hQ.out ls hν
  have hid : ∀ u : StendhalTriple ls ν, TensorProductAlgebra.idem Q ls u * TensorProductAlgebra.idem Q ls u =
      TensorProductAlgebra.idem Q ls u := TensorProductAlgebra.idem_mul_idem Q ls
  refine congrArg Nat.cast (LinearEquiv.finrank_eq
    { toFun := fun x => ⟨e x.1, TensorProductAlgebra.otherEquiv_mem_degreePiece hQ.out hν x.2.2,
        ?_, ?_⟩
      invFun := fun y => ⟨e.symm y.1, ?_,
        TensorProductAlgebra.otherEquiv_symm_mem_grading hQ.out hν y.2.1⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul e r x.1) })
  · rw [← TensorProductAlgebra.otherEquiv_idem hQ.out hν s, ← map_mul]
    exact congrArg e (by rw [← x.2.1, ← mul_assoc, ← mul_assoc, hid])
  · rw [← TensorProductAlgebra.otherEquiv_idem hQ.out hν t, ← map_mul]
    exact congrArg e (by rw [← x.2.1, mul_assoc, hid])
  · refine e.injective ?_
    rw [map_mul, map_mul, e.apply_symm_apply, TensorProductAlgebra.otherEquiv_idem,
      TensorProductAlgebra.otherEquiv_idem, y.2.2.1, y.2.2.2]

variable [NeZero D] {z : ℤ[T;T⁻¹]ˣ}

/-- **The graded dimensions of `T^λ`** are images of those modulo red dots. -/
theorem gram_eq_seqGdim (hz : (z : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) {μ : I →₀ ℕ}
    (hν : Finsupp.toMultiset μ = ν) (s t : StendhalTriple ls ν) :
    gram C Q D ls s t = algebraMap ℤ[T;T⁻¹] QSeries
      (LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (z ^ (-(D : ℤ)))
        (RedOrder.seqGdim (Canon.Stendhal.extParams hQ.out.toOther ls) (redOrigin I)
          (Set.range Sum.inr) (s.toTriple hν).toSeq (t.toTriple hν).toSeq)) := by
  rw [RedOrder.seqGdim_toSeq hQ.out.toOther ls (fun m => funext (Canon.Stendhal.redValue_fin rfl))
    (redOrigin I) (fun _ => rfl) (fun _ _ => rfl)]
  refine (eq_algebraMap_of_coeff hz (F := 0) (p := Canon.TensorProductAlgebra.gdim hQ.out.toOther ls
    (s.toTriple hν) (t.toTriple hν)) (fun n => ?_) fun j hj =>
    coeff_gram_eq_zero s t (by rwa [add_zero] at hj)).trans ?_
  · rw [sub_zero, coeff_gram_mul, finrank_corner_eq_gdim hν]
  · rw [zpow_zero, Units.val_one, one_mul]

variable [Fintype I] [DecidableEq I]

variable (C Q D) in
/-- The corners of the bimodule of a crossing have the graded dimensions of the colour sequences
modulo red dots, shifted by the degree of the crossing of the two red strands. -/
abbrev HasCrossingCorners (lam : Fin l → I → ℕ) (i : Fin (l - 1)) (ν : Multiset I) : Prop :=
  ∀ (μ : I →₀ ℕ) (hν : Finsupp.toMultiset μ = ν) (t : StendhalTriple lam ν)
    (s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν),
    (∀ n : ℤ, (Module.finrank k (bimoduleCorner (crossingBimodule C D Q lam i ν) t s
        (D * n - redPair C D lam (KLRAlgebra.lo i) (KLRAlgebra.hi i))) : ℤ) =
      (RedOrder.seqGdim (Canon.Stendhal.extParams hQ.out.toOther lam) (redOrigin I)
        (Set.range Sum.inr) (RedKLR.orderSeq μ (crossingPerm i) (s.toTriple hν))
        (t.toTriple hν).toSeq).coeff n) ∧
      ∀ j : ℤ, ¬ (D : ℤ) ∣ j + redPair C D lam (KLRAlgebra.lo i) (KLRAlgebra.hi i) →
        Module.finrank k (bimoduleCorner (crossingBimodule C D Q lam i ν) t s j) = 0

/-- **The values of the bimodule of a crossing on the projective modules** are images of graded
dimensions modulo red dots. -/
theorem pieceSeries_crossing_eq_seqGdim (hz : (z : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    {lam : Fin l → I → ℕ} {i : Fin (l - 1)}
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν)
      (crossingBimodule C D Q lam i ν).carrier)]
    (hcor : HasCrossingCorners C Q D lam i ν) {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    (t : StendhalTriple lam ν) (s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν) :
    pieceSeries s ((tensorWith (crossingBimodule C D Q lam i ν)).obj (projObj C Q D t)) =
      algebraMap ℤ[T;T⁻¹] QSeries
        (((z ^ redPair C D lam (KLRAlgebra.lo i) (KLRAlgebra.hi i) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (z ^ (-(D : ℤ)))
            (RedOrder.seqGdim (Canon.Stendhal.extParams hQ.out.toOther lam) (redOrigin I)
              (Set.range Sum.inr) (RedKLR.orderSeq μ (crossingPerm i) (s.toTriple hν))
              (t.toTriple hν).toSeq)) := by
  refine eq_algebraMap_of_coeff hz (fun n => ?_) fun j hj => ?_
  · rw [coeff_pieceSeries, finrank_piece_tensorWith_projObj]
    exact (hcor μ hν t s).1 n
  · rw [coeff_pieceSeries, finrank_piece_tensorWith_projObj, (hcor μ hν t s).2 j hj,
      Nat.cast_zero]

end FloerLinks.Webster
