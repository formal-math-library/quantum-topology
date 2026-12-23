import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear

/-!
# Modules with homology in one degree

Over a semifree dg algebra `R` a semifree module whose homology is concentrated in one degree is
determined by that homology, as a module over `H₀(R)`, up to isomorphism in the homotopy category.

## Main definitions

* `DerivedGeometry.DGModule.homologyShift`: the map on homology of a cycle of maps of any degree.

## Main results

* `DerivedGeometry.DGModule.nonempty_hoObj_iso_of_homology`
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k]

section Cycles

variable {A : CommDGAlgCat.{u} k} {M N : DGModule A.obj} {m n l : ℤ}

/-- A cycle of maps of degree `n` on the cycles of degree `m`. -/
def cyclesShift (f : homCycles M N n) (h : m + n = l) : M.cycles m →+ N.cycles l :=
  (f.1.comp (M.cycles m).subtype).codRestrict (N.cycles l) fun x => ⟨h ▸ f.2.1.1 x.2.1, by
    have e := DFunLike.congr_fun f.2.2 x.1
    rw [homD_apply, show M.d x.1 = 0 from x.2.2, map_zero, smul_zero, sub_zero] at e
    exact e⟩

/-- The map on homology of a cycle of maps of degree `n`, linear over `H₀`. -/
def homologyShift (f : homCycles M N n) (h : m + n = l) :
    M.homology m →ₗ[CommDGAlgCat.zeroHomology A] N.homology l where
  toFun := QuotientAddGroup.map _ _ (cyclesShift f h) fun x hx => by
    obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hx
    have e' : N.d (f.1 y) = (n.negOnePow : ℤ) • f.1 (M.d y) :=
      sub_eq_zero.1 (DFunLike.congr_fun f.2.2 y)
    refine AddSubgroup.mem_map.2 ⟨(n.negOnePow : ℤ) • f.1 y, zsmul_mem ?_ _, ?_⟩
    · rw [← h, add_right_comm]
      exact f.2.1.1 hy
    · refine (map_zsmul N.d _ _).trans ?_
      rw [e', smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      exact congrArg f.1 e
  map_add' := map_add _
  map_smul' r c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
    show f.1 (a.1 • x.1) = a.1 • f.1 x.1
    rw [f.2.1.2 a.2.1, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]

/-- The homology of a shift is that of the module in another degree. -/
theorem nonempty_homology_shift_equiv (M : SemifreeModule A.obj) (h : m + n = l) :
    Nonempty (M.toDGModule.homology m ≃ₗ[CommDGAlgCat.zeroHomology A]
      (M.shift n).toDGModule.homology l) := by
  obtain ⟨i, r, hri, hir⟩ := M.exists_shiftCycles n
  refine ⟨LinearEquiv.ofLinearMap (homologyShift r h) (homologyShift i (by omega)) ?_ ?_⟩
  all_goals
    refine LinearMap.ext fun c => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  · exact hri x.1
  · exact hir x.1

variable {M N : SemifreeModule A.obj}

/-- Two modules over a connective algebra with homology in degree zero alone and isomorphic there
are homotopy equivalent. -/
theorem exists_homComp_eq_homId_zero (hA : ∀ j < 0, A.obj.deg j = ⊥)
    (hM : ∀ j ≠ 0, M.toDGModule.HomologyVanishes j) (hN : ∀ j ≠ 0, N.toDGModule.HomologyVanishes j)
    (φ : M.toDGModule.homology 0 ≃ₗ[CommDGAlgCat.zeroHomology A] N.toDGModule.homology 0) :
    ∃ (f : homHomology M.toDGModule N.toDGModule 0) (g : homHomology N.toDGModule M.toDGModule 0),
      homComp (add_zero 0) g f = homId M.toDGModule ∧
        homComp (add_zero 0) f g = homId N.toDGModule := by
  have bij : ∀ {P Q : SemifreeModule A.obj}, (∀ j ≠ 0, P.toDGModule.HomologyVanishes j) →
      (∀ j ≠ 0, Q.toDGModule.HomologyVanishes j) →
        Function.Bijective (homologyZeroMap (M := P.toDGModule) (N := Q.toDGModule)) :=
    fun hP hQ => SemifreeModule.homologyZeroMap_bijective hA (fun j hj => hP j hj.ne)
      fun j hj => hQ j hj.ne'
  have key : ∀ {P Q : SemifreeModule A.obj}, (∀ j ≠ 0, P.toDGModule.HomologyVanishes j) →
      ∀ {f : homHomology P.toDGModule Q.toDGModule 0} {g : homHomology Q.toDGModule P.toDGModule 0},
        (homologyZeroMap g).comp (homologyZeroMap f) = LinearMap.id →
          homComp (add_zero 0) g f = homId P.toDGModule := fun {P Q} hP f g h => by
    refine (bij hP hP).1 ?_
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
    refine Eq.trans (LinearMap.ext fun c => ?_) (h.trans (LinearMap.ext fun c => ?_))
    all_goals
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
      rfl
  obtain ⟨f, hf⟩ := (bij hM hN).2 φ.toLinearMap
  obtain ⟨g, hg⟩ := (bij hN hM).2 φ.symm.toLinearMap
  exact ⟨f, g, key hM (by rw [hf, hg]; exact φ.symm_comp),
    key hN (by rw [hf, hg]; exact φ.comp_symm)⟩

/-- Two modules over a connective algebra with homology in degree `n` alone and isomorphic there
are homotopy equivalent. -/
theorem exists_homComp_eq_homId (hA : ∀ j < 0, A.obj.deg j = ⊥)
    (hM : ∀ j ≠ n, M.toDGModule.HomologyVanishes j) (hN : ∀ j ≠ n, N.toDGModule.HomologyVanishes j)
    (φ : M.toDGModule.homology n ≃ₗ[CommDGAlgCat.zeroHomology A] N.toDGModule.homology n) :
    ∃ (f : homHomology M.toDGModule N.toDGModule 0) (g : homHomology N.toDGModule M.toDGModule 0),
      homComp (add_zero 0) g f = homId M.toDGModule ∧
        homComp (add_zero 0) f g = homId N.toDGModule := by
  have van : ∀ {P : SemifreeModule A.obj}, (∀ j ≠ n, P.toDGModule.HomologyVanishes j) →
      ∀ j ≠ 0, (P.shift (-n)).toDGModule.HomologyVanishes j := fun {P} hP j hj => by
    obtain ⟨i, r, hri, -⟩ := P.exists_shiftCycles (-n)
    exact HomologyVanishes.of_retract (neg_add_cancel (-n)) i r
      ((homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext hri))))
      (hP _ (by omega))
  obtain ⟨eM⟩ := nonempty_homology_shift_equiv M (add_neg_cancel n)
  obtain ⟨eN⟩ := nonempty_homology_shift_equiv N (add_neg_cancel n)
  obtain ⟨f, g, hgf, hfg⟩ := exists_homComp_eq_homId_zero hA (van hM) (van hN)
    (eM.symm.trans (φ.trans eN))
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨i, r, hri, hir⟩ := M.exists_shiftCycles (-n)
  obtain ⟨i', r', hri', hir'⟩ := N.exists_shiftCycles (-n)
  have hn := add_neg_cancel (-n)
  have key : ∀ {P Q : SemifreeModule A.obj}
      {f : homCycles (P.shift (-n)).toDGModule (Q.shift (-n)).toDGModule 0}
      {g : homCycles (Q.shift (-n)).toDGModule (P.shift (-n)).toDGModule 0}
      {i : homCycles (P.shift (-n)).toDGModule P.toDGModule (- -n)}
      {r : homCycles P.toDGModule (P.shift (-n)).toDGModule (-n)}
      {i' : homCycles (Q.shift (-n)).toDGModule Q.toDGModule (- -n)}
      {r' : homCycles Q.toDGModule (Q.shift (-n)).toDGModule (-n)},
      (∀ x, i.1 (r.1 x) = x) → (∀ x, r'.1 (i'.1 x) = x) →
      homComp (add_zero 0) (homClass g) (homClass f) = homId _ →
        homComp (add_zero 0)
          (homComp hn (homClass i) (homComp (add_zero (-n)) (homClass g) (homClass r')))
          (homComp hn (homClass i') (homComp (add_zero (-n)) (homClass f) (homClass r))) =
            homId P.toDGModule := fun {P Q f g i r i' r'} hir hri h => by
    refine Eq.trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
      congrArg (fun y => i.1 (g.1 y)) (hri (f.1 (r.1 x)))))) ((congrArg (fun c =>
        homComp hn (homClass i) (homComp (add_zero (-n)) c (homClass r))) h).trans
          (congrArg homClass (Subtype.ext (AddMonoidHom.ext hir))))
  exact ⟨_, _, key hir hri' hgf, key hir' hri hfg⟩

end Cycles

variable [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M N : SemifreeModule R.1.obj}
  {n : ℤ}

/-- **Modules with homology in one degree** are determined by it: two semifree modules over a
semifree algebra `R` with homology in degree `n` alone, isomorphic there over `H₀(R)`, are
isomorphic in the homotopy category. -/
theorem nonempty_hoObj_iso_of_homology (hM : ∀ j ≠ n, M.toDGModule.HomologyVanishes j)
    (hN : ∀ j ≠ n, N.toDGModule.HomologyVanishes j)
    (φ : M.toDGModule.homology n ≃ₗ[CommDGAlgCat.zeroHomology R.1] N.toDGModule.homology n) :
    Nonempty ((SSet.hoObj (moduleObject R M) : SSet.hoFunctor.obj (moduleCategory R)) ≅
      SSet.hoObj (moduleObject R N)) := by
  obtain ⟨f, g, hgf, hfg⟩ := exists_homComp_eq_homId R.2.deg_eq_bot hM hN φ
  exact ⟨⟨hoClass f, hoClass g,
    (hoClass_homComp g f).symm.trans ((congrArg hoClass hgf).trans hoClass_homId),
    (hoClass_homComp f g).symm.trans ((congrArg hoClass hfg).trans hoClass_homId)⟩⟩

end DerivedGeometry.DGModule
