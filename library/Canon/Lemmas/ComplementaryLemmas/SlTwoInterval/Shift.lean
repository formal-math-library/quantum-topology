import Canon.Lemmas.ComplementaryLemmas.SlTwoInterval.Faithful

/-!
# The nil affine Hecke algebra of an interval of strands

The dots and crossings of `c` consecutive strands among `m` strands satisfy the relations of the nil
affine Hecke algebra of `c` strands, and no others: the two algebras act on polynomials in the same
way.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

variable (k : Type u) [CommRing k] {c m s : ℕ}

/-- The strand `r` among `c` consecutive strands, counted among all `m` strands. -/
def strand (h : c + s ≤ m) (r : Fin c) : Fin m := ⟨r + s, by omega⟩

/-- Different strands of the interval are different strands. -/
theorem strand_injective (h : c + s ≤ m) : Function.Injective (strand h) := fun _ _ hab =>
  Fin.ext (Nat.add_right_cancel (congrArg Fin.val hab))

/-- The dots and crossings of `c` strands, from the strand `s` on, among `m` strands. -/
theorem isAction_shift (h : c + s ≤ m) :
    IsAction (fun r : Fin c => NilAffineHecke.dot k m (strand h r))
      fun j : Fin (c - 1) => NilAffineHecke.cross k m ⟨j + s, by omega⟩ where
  comm a b := (NilAffineHecke.dot_commute k m _ _).eq
  sq i := by
    simpa [Hull.gen, evalMul] using NilAffineHecke.hull_rel k m (Rel.quad ⟨i + s, _⟩ fun _ => ())
  far i j hij := by
    simpa [Hull.gen] using NilAffineHecke.hull_rel k m
      (Rel.far ⟨i + s, by omega⟩ ⟨j + s, by omega⟩ (fun _ => ()) (Or.inl (by simp only; omega)))
  braid i j hij := by
    have h := NilAffineHecke.hull_rel k m (Rel.braid ⟨i + s, by omega⟩ ⟨j + s, by omega⟩
      (fun _ => ()) (by simp only; omega))
    refine (sub_eq_zero.1 ?_).symm
    simpa [Hull.gen, braidRHS] using h
  mixed i a := by
    have hl : lft ⟨i + s, by omega⟩ = strand h (lft i) := rfl
    have hr : rgt ⟨i + s, by omega⟩ = strand h (rgt i) := Fin.ext (Nat.add_right_comm _ _ _)
    have h := NilAffineHecke.cross_dot k m ⟨i + s, by omega⟩ (strand h a)
    rw [sw, hl, hr, (strand_injective _).swap_apply] at h
    simp only [(strand_injective _).eq_iff] at h
    exact sub_eq_iff_eq_add'.1 h

/-- The homomorphism from the nil affine Hecke algebra of `c` strands to the one of `m` strands that
shifts the strands by `s`. -/
def shiftHom (h : c + s ≤ m) : NilAffineHecke k c →ₐ[k] NilAffineHecke k m :=
  (isAction_shift k h).lift

/-- The shift of a dot. -/
theorem shiftHom_dot (h : c + s ≤ m) (r : Fin c) :
    shiftHom k h (NilAffineHecke.dot k c r) = NilAffineHecke.dot k m (strand h r) :=
  (isAction_shift k h).lift_dot r

/-- The shift of a crossing. -/
theorem shiftHom_T (h : c + s ≤ m) (j : ℕ) : shiftHom k h (NilAffineHecke.T k c j) =
    if j < c - 1 then NilAffineHecke.T k m (j + s) else 1 := by
  rw [shiftHom, IsAction.lift_T, atIndex]
  split_ifs
  · rw [NilAffineHecke.T, dif_pos]
  · rfl

/-- The shift of a polynomial in the dots. -/
theorem shiftHom_poly (h : c + s ≤ m) (f : MvPolynomial (Fin c) k) :
    shiftHom k h (NilAffineHecke.poly k c f) = NilAffineHecke.poly k m (rename (strand h) f) := by
  have key : (shiftHom k h).comp ((NilAffineHecke.Dots k c).val.comp (NilAffineHecke.ev k c)) =
      ((NilAffineHecke.Dots k m).val.comp (NilAffineHecke.ev k m)).comp (rename (strand h)) := by
    refine algHom_ext fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, rename_X,
      Subalgebra.val_apply, Subalgebra.val_apply, NilAffineHecke.ev_X, NilAffineHecke.ev_X,
      shiftHom_dot]
  rw [NilAffineHecke.poly_eq_ev, NilAffineHecke.poly_eq_ev]
  exact DFunLike.congr_fun key f

/-- The divided differences of the shifted variables. -/
theorem dd_rename (h : c + s ≤ m) (j : Fin (c - 1)) (f : MvPolynomial (Fin c) ℤ) :
    dd m ⟨j + s, by omega⟩ (rename (strand h) f) = rename (strand h) (dd c j f) := by
  have hl : lft ⟨j + s, by omega⟩ = strand h (lft j) := rfl
  have hr : rgt ⟨j + s, by omega⟩ = strand h (rgt j) := Fin.ext (Nat.add_right_comm _ _ _)
  refine dd_unique _ ?_
  have e := congrArg (rename (strand h)) (mul_dd j f)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename] at e
  rw [hl, hr, e, rename_rename]
  congr 3
  funext a
  exact (((strand_injective h).swap_apply (lft j) (rgt j) a).symm.trans (by rw [sw, hl, hr]; rfl))

/-- The shifted algebra acts on the polynomials in the shifted variables as the algebra acts on the
polynomials. -/
theorem leftRep_shiftHom (h : c + s ≤ m) (x : NilAffineHecke k c) (f : MvPolynomial (Fin c) k) :
    leftRep k m (shiftHom k h x) (rename (strand h) f) =
      rename (strand h) (leftRep k c x f) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction a using FreeAlgebra.induction generalizing f with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | grade1 g =>
    cases g with
    | idem ν =>
      have h' : RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Gen.idem ν)) = (1 : NilAffineHecke k c) :=
        NilAffineHecke.idem_eq_one k c
      rw [h', map_one, map_one, map_one]
      rfl
    | dot a ν =>
      change leftRep k m (shiftHom k h (NilAffineHecke.dot k c a)) _ =
        rename _ (leftRep k c (NilAffineHecke.dot k c a) f)
      rw [shiftHom_dot, ← NilAffineHecke.ev_X, ← NilAffineHecke.ev_X, ← NilAffineHecke.poly_eq_ev,
        ← NilAffineHecke.poly_eq_ev, leftRep_poly, leftRep_poly, map_mul, rename_X]
    | cross i ν =>
      have e : RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Gen.cross i ν)) =
          NilAffineHecke.T k c i := by
        rw [NilAffineHecke.T, dif_pos i.2]
        rfl
      rw [e, shiftHom_T, if_pos i.2, leftRep_T, leftRep_T, atIndex, atIndex, dif_pos i.2,
        dif_pos (show (i : ℕ) + s < m - 1 by omega)]
      have key : extend k (dd m ⟨i + s, by omega⟩) ∘ₗ (rename (strand h)).toLinearMap =
          (rename (strand h)).toLinearMap ∘ₗ extend k (dd c i) := linearMap_ext_map fun f => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, extend_map, ← map_rename,
          dd_rename]
      exact LinearMap.congr_fun key f
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, hb, ha]

/-- The shift is injective. -/
theorem shiftHom_injective (h : c + s ≤ m) : Function.Injective (shiftHom k h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine (injective_iff_map_eq_zero _).1 (leftRep_injective k c) x (LinearMap.ext fun f => ?_)
  refine rename_injective _ (strand_injective h) ?_
  rw [← leftRep_shiftHom, hx, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end ComplementaryLemmas.SlTwoMultiplicity
