/-
Equivalences of centered bimodule categories from equivalences of the underlying categories.
-/
import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.PrTensor.Centered

/-!
# Equivalences of centered bimodule categories

* `BraidedDualizability.centering_comm_of_rightInverse`: a bimodule functor that is a right
  inverse, up to isomorphism, of a faithful centered bimodule functor is centered.
* `BraidedDualizability.exists_centeredEquivalence_hom_eq`: a centered bimodule functor whose
  underlying functor is an equivalence of categories is the forward functor of an equivalence
  of centered bimodule categories.
-/

universe u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}
  {M N : CenteredBimod C D}

/-- A bimodule functor `G` with `G ≫ F ≅ 𝟙`, for a faithful centered bimodule functor `F`,
commutes with the centered structures. -/
theorem centering_comm_of_rightInverse (F : M ⟶ N)
    [F.toHom.toBimoduleFunctor.toFunctor.Faithful] (G : N.toBimodCatB ⟶ M.toBimodCatB)
    (ε : G ≫ F.toHom ≅ 𝟙 N.toBimodCatB) (p : A.carrier × B.bop.carrier) (n : N.carrier) :
    G.toBimoduleFunctor.toFunctor.map (N.centering p n).hom ≫
        δᵣ G.toBimoduleFunctor.toFunctor n (D.functor.obj p).1 =
      δₗ G.toBimoduleFunctor.toFunctor (C.functor.obj p).1 n ≫
        (M.centering p (G.toBimoduleFunctor.toFunctor.obj n)).hom := by
  refine F.toHom.toBimoduleFunctor.toFunctor.map_injective ?_
  have : IsIso (ε.hom.1.app n) :=
    ⟨ε.inv.1.app n, congrArg (fun t => t.1.app n) ε.hom_inv_id,
      congrArg (fun t => t.1.app n) ε.inv_hom_id⟩
  let e : F.toHom.toBimoduleFunctor.toFunctor.obj (G.toBimoduleFunctor.toFunctor.obj n) ⟶ n :=
    ε.hom.1.app n
  have : IsIso e := inferInstanceAs (IsIso (ε.hom.1.app n))
  have hl : F.toHom.toBimoduleFunctor.toFunctor.map
        (δₗ G.toBimoduleFunctor.toFunctor (C.functor.obj p).1 n) ≫
      δₗ F.toHom.toBimoduleFunctor.toFunctor (C.functor.obj p).1
        (G.toBimoduleFunctor.toFunctor.obj n) ≫ (C.functor.obj p).1 ⊴ₗ e =
      ε.hom.1.app ((C.functor.obj p).1 ⊙ₗ n) :=
    (Category.assoc _ _ _).symm.trans
      ((ε.hom.2.1 (C.functor.obj p).1 n).trans (Category.comp_id _))
  have hr : F.toHom.toBimoduleFunctor.toFunctor.map
        (δᵣ G.toBimoduleFunctor.toFunctor n (D.functor.obj p).1) ≫
      δᵣ F.toHom.toBimoduleFunctor.toFunctor (G.toBimoduleFunctor.toFunctor.obj n)
        (D.functor.obj p).1 ≫ e ⊵ᵣ (D.functor.obj p).1 =
      ε.hom.1.app (n ⊙ᵣ (D.functor.obj p).1) :=
    (Category.assoc _ _ _).symm.trans
      ((ε.hom.2.2 n (D.functor.obj p).1).trans (Category.comp_id _))
  have hn : F.toHom.toBimoduleFunctor.toFunctor.map
        (G.toBimoduleFunctor.toFunctor.map (N.centering p n).hom) ≫
      ε.hom.1.app (n ⊙ᵣ (D.functor.obj p).1) =
      ε.hom.1.app ((C.functor.obj p).1 ⊙ₗ n) ≫ (N.centering p n).hom :=
    ε.hom.1.naturality (N.centering p n).hom
  have hc : ((C.functor.obj p).1 ⊴ₗ e) ≫ (N.centering p n).hom =
      (N.centering p (F.toHom.toBimoduleFunctor.toFunctor.obj
        (G.toBimoduleFunctor.toFunctor.obj n))).hom ≫
        (e ⊵ᵣ (D.functor.obj p).1) :=
    CenteredBimod.actionHomRight_comp_centering N p e
  rw [← cancel_mono (δᵣ F.toHom.toBimoduleFunctor.toFunctor
    (G.toBimoduleFunctor.toFunctor.obj n) (D.functor.obj p).1), Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc,
    F.centering_comm p (G.toBimoduleFunctor.toFunctor.obj n),
    ← cancel_mono (e ⊵ᵣ (D.functor.obj p).1)]
  simp only [Category.assoc]
  rw [hr]
  refine hn.trans ((congrArg (fun t => t ≫ (N.centering p n).hom) hl).symm.trans ?_)
  simp only [Category.assoc]
  rw [hc]

/-- A centered bimodule functor whose underlying functor is an equivalence of categories is the
forward functor of an equivalence of centered bimodule categories. -/
theorem exists_centeredEquivalence_hom_eq (F : M ⟶ N)
    [F.toHom.toBimoduleFunctor.toFunctor.IsEquivalence] :
    ∃ e : Bicategory.Equivalence M N, e.hom = F := by
  obtain ⟨e, he⟩ := exists_equivalence_hom_eq F.toHom
  let ε : e.inv ≫ F.toHom ≅ 𝟙 N.toBimodCatB := eqToIso (by rw [he]) ≪≫ e.counit
  let η : 𝟙 M.toBimodCatB ≅ F.toHom ≫ e.inv := e.unit ≪≫ eqToIso (by rw [he])
  let G : N ⟶ M := ⟨e.inv, centering_comm_of_rightInverse F e.inv ε⟩
  let η' : 𝟙 M ≅ F ≫ G :=
    ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩
  let ε' : G ≫ F ≅ 𝟙 N :=
    ⟨ε.hom, ε.inv, ε.hom_inv_id, ε.inv_hom_id⟩
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η' ε', rfl⟩

end BraidedDualizability
