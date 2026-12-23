import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomFlatBaseChange

/-!
# Classes of maps into restrictions of scalars

The classes of maps from a semifree module over `A` to the restriction of scalars of a module over
`B` are those from its base change, so that they only depend on the base change of the source.

## Main result

* `DerivedGeometry.SemifreeModule.homComp_eq_zero_of_baseChange`
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} (φ : A ⟶ B)
  {P Q : SemifreeModule A.obj}

/-- A class that base change takes to zero composes to zero with the classes of maps into a
restriction of scalars. -/
theorem homComp_eq_zero_of_baseChange {l : ℤ} {s : homHomology P.toDGModule Q.toDGModule l}
    (hs : baseChangeHomHomology φ P Q l s = 0) {N : DGModule B.obj} {m n : ℤ} (h : l + m = n)
    (y : homHomology Q.toDGModule (N.restrictScalars φ.hom) m) : homComp h y s = 0 := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨Y, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨H, hH, hd⟩ := (homClass_eq_zero_iff _).1 hs
  let u (x : Q.toDGModule.carrier) : (Q.baseChange φ.hom).toDGModule.carrier :=
    Q.toBaseChange φ.hom x
  let u' : P.toDGModule.carrier →+ (P.baseChange φ.hom).toDGModule.carrier := P.toBaseChange φ.hom
  -- the extension of scalars of `Y`
  obtain ⟨Z, hZ, hZY⟩ :
      ∃ Z ∈ gradedHom (Q.baseChange φ.hom).toDGModule N m, ∀ x, Z (u x) = Y.1 x := by
    have hZ := extendDeg_mem (F := Q.baseChange φ.hom) (V := N) m
      (v := fun i : Q.basis => Y.1 (Q.gen i).val) fun i => Y.2.1.1 (Q.gen_mem i)
    refine ⟨_, hZ, fun x => apply_congr (V := N.restrictScalars φ.hom)
      (f := ((Q.baseChange φ.hom).extendDeg (V := N) m
        fun i : Q.basis => Y.1 (Q.gen i).val).comp (Q.toBaseChange φ.hom))
      ⟨fun hx => hZ.1 (Q.toBaseChange_mem φ.hom hx), fun {e a} ha x => ?_⟩ Y.2.1 x fun i _ => ?_⟩
    · exact (congrArg _ (Q.toBaseChange_smul φ.hom a x)).trans (hZ.2 (φ.hom.map_mem ha) _)
    · exact (congrArg _ (toBaseChange_gen φ.hom i)).trans
        (extendDeg_gen (F := Q.baseChange φ.hom) m _ i)
  have hZd (z : (Q.baseChange φ.hom).toDGModule.carrier) :
      N.d (Z z) = (m.negOnePow : ℤ) • Z ((Q.baseChange φ.hom).toDGModule.d z) := by
    have h0 : homD (Q.baseChange φ.hom).toDGModule N m Z = 0 :=
      hom_ext_gen (φ := φ.hom) (homD_mem _ _ hZ) (zero_mem _) fun i => by
        exact (congrArg₂ (fun a b => N.d a - (m.negOnePow : ℤ) • b) (hZY _)
          ((congrArg Z (Q.toBaseChange_d φ.hom _).symm).trans (hZY _))).trans
            (DFunLike.congr_fun (show homD Q.toDGModule (N.restrictScalars φ.hom) m Y.1 = 0
              from Y.2.2) (Finsupp.single i 1 : Q.basis →₀ A.obj.carrier))
    exact sub_eq_zero.1 (DFunLike.congr_fun h0 z)
  have hu' (x : P.toDGModule.carrier) : (P.baseChange φ.hom).toDGModule.d (u' x) =
      u' (P.toDGModule.d x) := (P.toBaseChange_d φ.hom x).symm
  subst h
  refine (homClass_eq_zero_iff _).2 ⟨(m.negOnePow : ℤ) • (Z.comp H).comp u', ?_, ?_⟩
  · have hZH := comp_mem_gradedHom hZ hH
    rw [show l + 1 + m = l + m + 1 by ring] at hZH
    exact (gradedHom P.toDGModule (N.restrictScalars φ.hom) (l + m + 1)).zsmul_mem
      ⟨fun hx => hZH.1 (P.toBaseChange_mem φ.hom hx), fun {e a} ha x =>
        (congrArg _ (P.toBaseChange_smul φ.hom a x)).trans (hZH.2 (φ.hom.map_mem ha) _)⟩ _
  · refine AddMonoidHom.ext fun x => ?_
    have h := congrArg Z (DFunLike.congr_fun hd (u' x))
    rw [homD_apply, map_sub, map_zsmul] at h
    change N.d ((m.negOnePow : ℤ) • Z (H (u' x))) - ((l + m + 1).negOnePow : ℤ) •
      (m.negOnePow : ℤ) • Z (H (u' (P.toDGModule.d x))) = Y.1 (s.1 x)
    rw [map_zsmul, hZd, ← hu', smul_smul, smul_smul]
    have h1 : Y.1 (s.1 x) = Z ((homCyclesBaseChange φ P Q l s).1 (u' x)) :=
      (hZY _).symm.trans (congrArg Z (homBaseChange_toBaseChange s.2.1 x).symm)
    rw [h1]
    refine Eq.trans ?_ h
    rw [← Units.val_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
      ← Int.negOnePow_add, show l + m + 1 + m = l + 1 + 2 * m by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, mul_one]

end DerivedGeometry.SemifreeModule
