import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeExtension

/-!
# Colimits in full parts

A cylinder in a full part which is a colimit cylinder in the whole is one in the part.

## Main results

* `SSet.IsColimitCylinder.fullSubcomplex`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {K X : SSet.{u}} {P : X _⦋0⦌ → Prop}

/-- A cylinder in a full part which is a colimit cylinder in the whole is one in the part. -/
theorem IsColimitCylinder.fullSubcomplex {k : K ⊗ Δ[1] ⟶ (X.fullSubcomplex_o P : SSet.{u})}
    {z : (X.fullSubcomplex_o P : SSet.{u}) _⦋0⦌} (hk₁ : ι₁ ≫ k = const z)
    (hk : IsColimitCylinder (k ≫ (X.fullSubcomplex_o P).ι) z.1) : IsColimitCylinder k z := by
  let H : Homotopy (ι₀ ≫ k) (const z) := Homotopy.ofCylinder k rfl hk₁
  refine (isColimitCylinder_iff H).2 fun m φ hφ ↦ ?_
  let i := (X.fullSubcomplex_o P).ι
  obtain ⟨σ, hσ⟩ := (isColimitCylinder_comp_iff H i).1 hk m
    (φ ≫ coconeSpace_o.map (ι₀ ≫ k) i)
    (congrArg ((coconeSpace_o.map (ι₀ ≫ k) i).app _) hφ)
  let s : CoconeSimplex ((ι₀ ≫ k) ≫ i) (op ⦋m + 1⦌) := yonedaEquiv σ
  have hapex : s.apex ∈ (X.fullSubcomplex_o P).obj (op ⦋m + 1⦌) := fun l ↦ by
    have hl : stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ l) ∈
        (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (m + 1)]
      trivial
    have e : σ.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ l)) =
        (coconeSpace_o ((ι₀ ≫ k) ≫ i)).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ l).op s := by
      conv_lhs => rw [← yonedaEquiv.symm_apply_apply σ]
      rfl
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) ⟨_, hl⟩
    refine (congrArg P (congrArg CoconeSimplex.apex (e.symm.trans e'))).mpr ?_
    have hy := ((φ.app (op ⦋0⦌) ⟨_, hl⟩).apex).2 0
    refine (congrArg P ?_).mp hy
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
    rfl
  have hhom : Subcomplex.range s.hom ≤ X.fullSubcomplex_o P := by
    rintro l _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply s.hom]
    let y := ((K ⊗ stdSimplex.obj ⦋m + 1⦌) ⊗ Δ[1]).map
      (SimplexCategory.const ⦋0⦌ l.unop v).op x
    show P (s.hom.app _ y)
    rcases eq_or_eq_of_mem_boundary_one (m := op ⦋0⦌) (e := y.2)
      (by rw [boundary_obj_eq_univ 0 1]; trivial) with hs | hs
    · obtain he : y = (ι₀ : K ⊗ stdSimplex.obj ⦋m + 1⦌ ⟶ _).app _ y.1 :=
        Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ hs j)
      rw [he, ← NatTrans.comp_app_apply, s.hom_zero]
      refine (congrArg P ?_).mp (((ι₀ ≫ k).app (op ⦋0⦌) y.1.1).2 0)
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from Subsingleton.elim _ _, op_id,
        Functor.map_id_apply]
      rfl
    · obtain he : y = (ι₁ : K ⊗ stdSimplex.obj ⦋m + 1⦌ ⟶ _).app _ y.1 :=
        Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ hs j)
      rw [he, ← NatTrans.comp_app_apply, s.hom_one]
      obtain ⟨l', hl'⟩ := stdSimplex.obj₀Equiv.symm.surjective y.1.2
      refine (congrArg P ?_).mp (hapex l')
      show _ = (yonedaEquiv.symm s.apex).app _ y.1.2
      rw [← hl']
      rfl
  let s' : CoconeSimplex (ι₀ ≫ k) (op ⦋m + 1⦌) :=
    { apex := ⟨s.apex, hapex⟩
      hom := Subcomplex.lift s.hom hhom
      hom_zero := by
        refine (cancel_mono i).1 ?_
        exact ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) (Subcomplex.lift_ι _ _))).trans
          (s.hom_zero.trans (Category.assoc _ _ _).symm)
      hom_one := by
        refine (cancel_mono i).1 ?_
        exact ((Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) (Subcomplex.lift_ι _ _))).trans
          (s.hom_one.trans ((congrArg (snd _ _ ≫ ·) (yonedaEquiv_symm_comp
            (⟨s.apex, hapex⟩ : (X.fullSubcomplex_o P : SSet.{u}).obj (op ⦋m + 1⦌)) i).symm).trans
            (Category.assoc _ _ _).symm)) }
  refine ⟨yonedaEquiv.symm s', ?_⟩
  have hinj : ∀ {l} (a b : (coconeSpace_o (ι₀ ≫ k)).obj l),
      (coconeSpace_o.map (ι₀ ≫ k) i).app l a = (coconeSpace_o.map (ι₀ ≫ k) i).app l b → a = b :=
    fun a b h ↦ CoconeSimplex.ext (Subtype.ext (congrArg CoconeSimplex.apex h :))
      ((cancel_mono i).1 (congrArg CoconeSimplex.hom h :))
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hinj _ _ ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hσ l) x)
  show _ = σ.app l x.1
  conv_rhs => rw [← yonedaEquiv.symm_apply_apply σ]
  rfl

end SSet
