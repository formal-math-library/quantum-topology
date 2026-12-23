/-
Restriction to disks in dimension zero.
-/
import Canon.FactorizationHomology.Basic
import Canon.Lemmas.FactorizationHomology.DimensionZero
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Restriction to disks in dimension zero

In dimension `0` the inclusion of disks in manifolds is an isomorphism, so restriction along it
is an isomorphism of the simplicial sets of symmetric monoidal functors.

## Main results

* `HomologyTheories.exists_iso_algDisk_homologyTheory_zero`: if all symmetric monoidal functors
  on `0`-manifolds satisfy ⊗-excision, restriction to disks is an isomorphism from homology
  theories to disk algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed InfinityCat FactorizationHomology

noncomputable section

namespace HomologyTheories

variable {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})

/-- Precomposition with a map over `N(Fin_*)` that keeps symmetric monoidal functors symmetric
monoidal sends the simplicial set of these functors into that of the other source. -/
theorem range_pre_le_funTensor {A B : SSet.{u + 1}} {pA : A ⟶ NFin.{u + 1}}
    {pB : B ⟶ NFin.{u + 1}} (j : A ⟶ B) (hj : j ≫ pB = pA)
    (h : ∀ G : B ⟶ V, IsSymMonFunctor pB q G → IsSymMonFunctor pA q (j ≫ G)) :
    Subcomplex.range ((FunTensor pB q).ι ≫ (pre j).app V) ≤ FunTensor pA q := by
  subst hj
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y => ?_)
  · have h' : (FunTensor pB q).ι ≫ (ihom B).map q = SSet.const (homVertexEquiv _ _ pB) := by
      change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
      rw [Category.assoc, fibre_ι_comp, comp_const]
      rfl
    rw [Category.assoc, ← (pre j).naturality q, ← Category.assoc, h', const_comp]
    rfl
  · obtain ⟨G, hG⟩ := (homVertexEquiv B V).surjective y.1
    have hy : IsSymMonFunctor pB q ((homVertexEquiv B V).symm y.1) :=
      (vertex_mem_fullSubcomplex_iff _).1 y.2.2
    show IsSymMonFunctor (j ≫ pB) q ((homVertexEquiv _ V).symm (((pre j).app V).app _ y.1))
    rw [← hG, Equiv.symm_apply_apply] at hy
    rw [← hG, show ((pre j).app V).app _ (homVertexEquiv B V G) = homVertexEquiv A V (j ≫ G)
      from rfl, Equiv.symm_apply_apply]
    exact h G hy

/-- A symmetric monoidal functor on `0`-manifolds restricts to one on disks. -/
theorem isSymMonFunctor_ι_comp_zero {G : MfldOp.{u} 0 ⟶ V}
    (hG : IsSymMonFunctor (MfldOp.proj 0) q G) :
    IsSymMonFunctor ((DiskOp.{u} 0).ι ≫ MfldOp.proj 0) q ((DiskOp.{u} 0).ι ≫ G) :=
  ⟨by rw [Category.assoc, hG.1], fun e he =>
    hG.2 _ (isCoCartesianEdge_ι_of_eq_top _ _ diskOp_zero_eq_top e he)⟩

/-- A symmetric monoidal functor on `0`-dimensional disks is the restriction of one on
manifolds. -/
theorem isSymMonFunctor_inv_ι_comp_zero [IsIso (DiskOp.{u} 0).ι]
    {G : (DiskOp.{u} 0 : SSet.{u + 1}) ⟶ V}
    (hG : IsSymMonFunctor ((DiskOp.{u} 0).ι ≫ MfldOp.proj 0) q G) :
    IsSymMonFunctor (MfldOp.proj 0) q (inv (DiskOp.{u} 0).ι ≫ G) := by
  refine ⟨by rw [Category.assoc, hG.1, IsIso.inv_hom_id_assoc], fun e he => hG.2 _ ?_⟩
  refine isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (IsIso.inv_hom_id (DiskOp.{u} 0).ι) _) e).symm ▸ he

variable [IsSymmetricMonoidal q]

/-- If every symmetric monoidal functor on `0`-manifolds satisfies ⊗-excision, restriction to
disks is an isomorphism from homology theories to disk algebras. -/
theorem exists_iso_algDisk_homologyTheory_zero
    (hexc : ∀ F : MfldOp.{u} 0 ⟶ V, IsSymMonFunctor (MfldOp.proj 0) q F → IsExcisive 0 q F) :
    ∃ e : AlgDisk 0 q ≅ HomologyTheory 0 q, IsDiskRestriction 0 q e.inv ∧
      ∀ A, AlgDisk.toHom 0 q A =
        (DiskOp.{u} 0).ι ≫ HomologyTheory.toHom 0 q (e.hom.hom.app _ A) := by
  let ι := (DiskOp.{u} 0).ι
  have : IsIso ι := by
    show IsIso (DiskOp.{u} 0).ι
    rw [diskOp_zero_eq_top]
    exact (Subcomplex.topIso _).isIso_hom
  let T := FunTensor (MfldOp.proj.{u} 0) q
  let D := FunTensor ((DiskOp.{u} 0).ι ≫ MfldOp.proj 0) q
  let H : (T : SSet.{u + 1}).Subcomplex := fullSubcomplex (T : SSet.{u + 1})
    {F | IsExcisive 0 q ((homVertexEquiv (MfldOp.{u} 0) V).symm F.1)}
  let r : (T : SSet.{u + 1}) ⟶ D := Subcomplex.lift (T.ι ≫ (pre ι).app V)
    (range_pre_le_funTensor q _ rfl fun _ => isSymMonFunctor_ι_comp_zero q)
  let s₀ : (D : SSet.{u + 1}) ⟶ T := Subcomplex.lift (D.ι ≫ (pre (inv ι)).app V)
    (range_pre_le_funTensor q _ (IsIso.inv_hom_id_assoc ι _)
      fun _ => isSymMonFunctor_inv_ι_comp_zero q)
  let s : (D : SSet.{u + 1}) ⟶ H := Subcomplex.lift s₀ (range_le_fullSubcomplex _ fun y =>
    hexc _ ((vertex_mem_fullSubcomplex_iff _).1 (s₀.app _ y).2.2))
  have hr : r ≫ D.ι = T.ι ≫ (pre ι).app V := Subcomplex.lift_ι _ _
  have hs : s ≫ H.ι ≫ T.ι = D.ι ≫ (pre (inv ι)).app V := by
    rw [Subcomplex.lift_ι_assoc]
    exact Subcomplex.lift_ι _ _
  have hsr : s ≫ H.ι ≫ r = 𝟙 _ := by
    refine (cancel_mono D.ι).1 ?_
    rw [Category.assoc, Category.assoc, hr, reassoc_of% hs, Category.id_comp,
      ← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id, NatTrans.id_app, Category.comp_id]
  have hrs : (H.ι ≫ r) ≫ s = 𝟙 _ := by
    refine (cancel_mono (H.ι ≫ T.ι)).1 ?_
    rw [Category.assoc, Category.assoc, hs, reassoc_of% hr, Category.id_comp,
      ← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id, NatTrans.id_app, Category.comp_id]
  let e : AlgDisk 0 q ≅ HomologyTheory 0 q :=
    { hom := ObjectProperty.homMk s
      inv := ObjectProperty.homMk (H.ι ≫ r)
      hom_inv_id := InducedCategory.hom_ext hsr
      inv_hom_id := InducedCategory.hom_ext hrs }
  refine ⟨e, (Category.assoc _ _ _).trans (congrArg (H.ι ≫ ·) hr), fun A => ?_⟩
  obtain ⟨G, hG⟩ := (homVertexEquiv _ V).surjective A.1
  show (homVertexEquiv _ V).symm A.1 =
    ι ≫ (homVertexEquiv _ V).symm ((s ≫ H.ι ≫ T.ι).app _ A)
  rw [hs]
  show (homVertexEquiv _ V).symm A.1 = ι ≫
    (homVertexEquiv _ V).symm (((pre (inv ι)).app V).app _ A.1)
  rw [← hG, show ((pre (inv ι)).app V).app _ (homVertexEquiv _ V G) =
    homVertexEquiv _ V (inv ι ≫ G) from rfl, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    IsIso.hom_inv_id_assoc]

end HomologyTheories

end
