import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Free
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange

/-!
# Classes of odd derivations and linear parts

The class in `H₀` of the value of an odd derivation only depends on the linear part of the
argument.  For the derivations of two homotopic maps of differentials the difference only depends
on the linear part of the differential of the argument.

* `DerivedGeometry.FreeGenerators.classZero_derivation`: the pairing with linear parts;
* `DerivedGeometry.FreeGenerators.exists_classZero_sub_eq`: homotopic maps.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat DerivedGeometry.DG DerivedGeometry.DGModule

namespace DerivedGeometry.FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

omit [Algebra ℚ k] in
theorem classZero_twist (a : A.obj.carrier) :
    G.classZero (Twist.twist A.obj a) = G.classZero a := by
  rw [Twist.twist_eq_twistPow, classZero_twistPow]

/-- The class of the value of an odd derivation pairs the linear part with the classes of its
values on the generators. -/
theorem classZero_derivation (δ : oddDerivations A.obj) (r : A.obj.carrier) :
    G.classZero (δ.1 r) =
      Finsupp.linearCombination A.zeroHomology (fun j => G.classZero (δ.1 (G.gen j)))
        (G.linearPart r) := by
  induction r using G.induction_on with
  | hone => rw [oddDerivations_one, map_zero, G.linearPart_one, map_zero]
  | hzero => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha =>
    rw [map_smul, map_smul, ha, map_smul, ← algebraMap_smul A.zeroHomology c (G.linearPart a),
      map_smul, algebraMap_smul]
  | hgen i a ha =>
    rw [δ.2.2.1, map_add, map_mul, map_mul, G.classZero_twist, ha, G.linearPart_mul, map_add,
      map_smul, map_smul, G.linearPart_gen, Finsupp.linearCombination_single, one_smul,
      smul_eq_mul, smul_eq_mul]
    ring

/-- The same for the derivation underlying a map of differentials of degree zero. -/
theorem classZero_hom_universalDerivation
    {h : (differentials A).carrier →+ A.obj.carrier}
    (hh : h ∈ gradedHom (differentials A) (DGModule.self A.obj) 0) (r : A.obj.carrier) :
    G.classZero (h (universalDerivation A r)) =
      Finsupp.linearCombination A.zeroHomology
        (fun j => G.classZero (h (universalDerivation A (G.gen j)))) (G.linearPart r) := by
  have hlp : G.linearPart r = (G.partialD r).mapRange G.classZero (map_zero _) :=
    Finsupp.ext fun j => (G.classZero_partialD r j).symm
  rw [G.universalDerivation_eq_combineD r, hlp]
  induction G.partialD r using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy, Finsupp.mapRange_add (map_add G.classZero), map_add]
  | single j a =>
    rw [combineD, Finsupp.linearCombination_single, Finsupp.mapRange_single,
      Finsupp.linearCombination_single, smul_eq_mul]
    have e : h (a • universalDerivation A (G.gen j)) =
        Twist.twistPow A.obj 0 a * h (universalDerivation A (G.gen j)) :=
      map_smul_twist (N := DGModule.self A.obj) hh a _
    rw [e, map_mul, classZero_twistPow]

/-- Homotopic maps of differentials give derivations whose classes differ by a function of the
linear part of the differential. -/
theorem exists_classZero_sub_eq
    {ξ η : homCycles (differentials A) (DGModule.self A.obj) (-1)}
    (h : homClass ξ = homClass η) :
    ∃ c : G.Index → A.zeroHomology, ∀ r,
      G.classZero ((derivationOfCycle ξ).1 r) - G.classZero ((derivationOfCycle η).1 r) =
        Finsupp.linearCombination A.zeroHomology c (G.linearPart (A.obj.d r)) := by
  have h0 : homClass (ξ - η) = 0 :=
    (QuotientAddGroup.mk_sub _ ξ η).trans (sub_eq_zero.2 h)
  obtain ⟨w, hw, hdw⟩ := (homClass_eq_zero_iff _).1 h0
  rw [show (-1 : ℤ) + 1 = 0 from rfl] at hw hdw
  refine ⟨fun j => -G.classZero (w (universalDerivation A (G.gen j))), fun r => ?_⟩
  have e : (derivationOfCycle ξ).1 r - (derivationOfCycle η).1 r =
      (DGModule.self A.obj).d (w (universalDerivation A r)) -
        w (universalDerivation A (A.obj.d r)) := by
    rw [universalDerivation_d]
    have := DFunLike.congr_fun hdw (universalDerivation A r)
    rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul] at this
    exact this.symm
  let x : A.obj.carrier := w (universalDerivation A r)
  let y : A.obj.carrier := w (universalDerivation A (A.obj.d r))
  rw [← map_sub, show (derivationOfCycle ξ).1 r - (derivationOfCycle η).1 r = A.obj.d x - y from e,
    map_sub, G.classZero_d, zero_sub,
    show G.classZero y = _ from G.classZero_hom_universalDerivation hw _,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, ← Finsupp.sum_neg]
  exact Finsupp.sum_congr fun _ _ => (smul_neg _ _).symm

end DerivedGeometry.FreeGenerators
