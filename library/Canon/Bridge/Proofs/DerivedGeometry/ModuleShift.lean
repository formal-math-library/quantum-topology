import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.DGModule.ScalarCone
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeSupport
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# The shift of a module in the homotopy category

The cone of the identity of a semifree module is contractible, and the quotient of a cone by the
cells of its target is the shift by one.  So in the homotopy category of modules the shift by one
of the object of a semifree module is the object of the shifted module, and likewise, up to
isomorphism, by minus one.

## Main results

* `DerivedGeometry.isSuspension_shift_one`: shifting is suspending.
* `DerivedGeometry.nonempty_shift_one_iso`, `DerivedGeometry.nonempty_shift_neg_one_iso`.
-/

universe u

open CategoryTheory Opposite Simplicial Limits SSet InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry

open DGModule (homClass homCycleOfHom homD homComp homId homCycles homD_one_mem_homCycles)

namespace SemifreeModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} (M : SemifreeModule A)

/-- The identity of the cone of an identity is null homotopic. -/
theorem homClass_id_cone_id_eq_zero :
    homClass (homCycleOfHom (𝟙 (cone (𝟙 M.toDGModule)).toDGModule)) = 0 :=
  homClass_cone_scalar_eq_zero (a := (1 : A.carrier)) (SetLike.one_mem_graded A.deg)
    (f := 𝟙 M.toDGModule) (fun _ => rfl) _ fun _ => (one_smul _ _).symm

end SemifreeModule

section Classes

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P Q : SemifreeModule R.1.obj}

/-- Inverse homotopy classes give isomorphic objects. -/
theorem nonempty_iso_of_homClass (f : homCycles P.toDGModule Q.toDGModule 0)
    (g : homCycles Q.toDGModule P.toDGModule 0)
    (hfg : homComp (add_zero 0) (homClass g) (homClass f) = homId P.toDGModule)
    (hgf : homComp (add_zero 0) (homClass f) (homClass g) = homId Q.toDGModule) :
    Nonempty (hoObj (moduleObject R P) ≅ hoObj (moduleObject R Q)) := by
  refine ⟨⟨Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) f).toTruncated,
    Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) g).toTruncated, ?_, ?_⟩⟩
  · exact (homMk_chainMapEdge_comp f g).trans ((homMk_chainMapEdge_eq_iff.2
      ((DGModule.homComp_homClass (add_zero 0) g f).symm.trans
        (hfg.trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))))).trans
      homMk_chainMapEdge_id)
  · exact (homMk_chainMapEdge_comp g f).trans ((homMk_chainMapEdge_eq_iff.2
      ((DGModule.homComp_homClass (add_zero 0) f g).symm.trans
        (hgf.trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))))).trans
      homMk_chainMapEdge_id)

/-- Shifting back gives the module. -/
theorem nonempty_shift_shift_iso (M : SemifreeModule R.1.obj) {n m : ℤ} (h : n + m = 0) :
    Nonempty (hoObj (moduleObject R ((M.shift n).shift m)) ≅ hoObj (moduleObject R M)) := by
  obtain ⟨i, r, hri, hir⟩ := SemifreeModule.exists_shiftCycles M n
  obtain ⟨i', r', hri', hir'⟩ := SemifreeModule.exists_shiftCycles (M.shift n) m
  refine nonempty_iso_of_homClass ⟨i.1.comp i'.1,
      DGModule.comp_mem_homCycles (show -m + -n = 0 by omega) i.2 i'.2⟩
    ⟨r'.1.comp r.1, DGModule.comp_mem_homCycles h r'.2 r.2⟩ ?_ ?_
  · exact (DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
      (AddMonoidHom.ext fun x => (congrArg r'.1 (hri (i'.1 x))).trans (hri' x))))
  · exact (DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
      (AddMonoidHom.ext fun x => (congrArg i.1 (hir' (r.1 x))).trans (hir x))))

end Classes

section Shift

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The cone of an identity is a zero object. -/
theorem isZeroVertex_cone_id (M : SemifreeModule R.1.obj) :
    IsZeroVertex (moduleCategory R)
      (moduleObject R (SemifreeModule.cone (𝟙 M.toDGModule))) := by
  have := quasicategory_moduleCategory R
  let K := SemifreeModule.cone (𝟙 M.toDGModule)
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  obtain ⟨i⟩ := nonempty_iso_of_homClass (R := R) (P := K) (Q := Z)
    (homCycleOfHom 0) (homCycleOfHom 0)
    ((DGModule.homComp_homClass _ _ _).trans (Eq.trans
      (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))
      (Eq.trans (QuotientAddGroup.mk_zero _)
        (M.homClass_id_cone_id_eq_zero.symm.trans
          (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))))))
    ((DGModule.homComp_homClass _ _ _).trans
      (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
        Finsupp.ext fun b => isEmptyElim (α := Z.basis) b))))
  refine isZeroVertex_of_iso i.symm (toModuleCategory_vertexOf Z ▸ ?_)
  exact isZeroVertex_app_iso (moduleNerveIso R)
    (isZeroVertex_of_isEmpty (Z := (Z : (semifreeModules R).Obj)) _ rfl)

/-- The shifted module is a suspension of the module. -/
theorem isSuspension_shift_one (M : SemifreeModule R.1.obj) :
    InfinityCat.IsSuspension (moduleCategory R) (moduleObject R M)
      (moduleObject R (M.shift 1)) := by
  obtain ⟨q, e, hq⟩ := M.exists_isCellQuotient_cone (𝟙 M.toDGModule)
  obtain ⟨z, h₀₁, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_nullPushout_quotient hq
  have hs := isSuspension_of_square z h₀₁ (h₁₀.symm ▸ isZeroVertex_cone_id M) hpo
  rw [h₀₀, h₁₁] at hs
  exact hs

variable [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  (φ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
  (M : SemifreeModule R.1.obj)

include φ

/-- **The shift by one is the shifted module.** -/
theorem nonempty_shift_one_iso :
    Nonempty ((hoObj (moduleObject R M))⟦(1 : ℤ)⟧ ≅ hoObj (moduleObject R (M.shift 1))) :=
  have := quasicategory_moduleCategory R
  nonempty_shift_iso_of_isSuspension φ (isSuspension_shift_one M)

/-- The shift by minus one is the module shifted by minus one. -/
theorem nonempty_shift_neg_one_iso :
    Nonempty ((hoObj (moduleObject R M))⟦(-1 : ℤ)⟧ ≅ hoObj (moduleObject R (M.shift (-1)))) := by
  obtain ⟨a⟩ := nonempty_shift_one_iso φ (M.shift (-1))
  obtain ⟨b⟩ := nonempty_shift_shift_iso (R := R) M (neg_add_cancel (1 : ℤ))
  exact ⟨(shiftFunctor _ (-1 : ℤ)).mapIso (a ≪≫ b).symm ≪≫
    (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (by omega)).app _⟩

end Shift

end DerivedGeometry

end
