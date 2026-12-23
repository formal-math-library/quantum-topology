/-
The derived external product as a derived tensor product of pullbacks.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackExternal

/-!
# The external product of pullbacks

* `GradedRingDiagram.nonempty_derivedExternalProduct_iso`: the external product of `K` and `L` is
  the derived tensor product of the derived pullbacks of `K` and `L` along the two projections.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P)
  (Y : GradedRingDiagram Q)

/-- The two projections of the diagonal of a product. -/
theorem Map.diagonal_comp_prodMap_fst_snd :
    (Map.diagonal (X.prod Y)).comp (Map.prodMap (Map.fst X Y) (Map.snd X Y)) =
      Map.id (X.prod Y) := by
  refine Map.ext_of_app rfl fun U =>
    heq_of_eq (AlgHom.ext fun f : X.ring U.1 ⊗[ℂ] Y.ring U.2 => ?_)
  let l := ((Map.diagonal (X.prod Y)).comp (Map.prodMap (Map.fst X Y) (Map.snd X Y))).app U
  show l f = f
  induction f using TensorProduct.induction_on with
  | zero => exact map_zero l
  | add f g hf hg => exact (map_add l f g).trans (congrArg₂ (· + ·) hf hg)
  | tmul a b =>
    show (Map.diagonal (X.prod Y)).app U ((Map.prodMap (Map.fst X Y) (Map.snd X Y)).app (U, U)
      (a ⊗ₜ[ℂ] b)) = a ⊗ₜ[ℂ] b
    refine (congrArg ((Map.diagonal (X.prod Y)).app U)
      (Map.prodMap_app_tmul (Map.fst X Y) (Map.snd X Y) (U, U) a b)).trans
      ((Map.diagonal_app_tmul (X.prod Y) U _ _).trans ?_)
    show (a ⊗ₜ[ℂ] (1 : Y.ring U.2)) * ((1 : X.ring U.1) ⊗ₜ[ℂ] b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- **The external product is the derived tensor product of the pullbacks** along the two
projections, `K ⊠ L = π₁^* K ⊗ π₂^* L`, naturally in both variables. -/
theorem nonempty_derivedExternalProduct_iso :
    Nonempty (derivedExternalProduct X Y ≅
      derivedPullback (Map.fst X Y) ⋙ derivedTensor (X.prod Y) ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback (Map.snd X Y))) := by
  have e := derivedPullbackExternalIso (Map.fst X Y) (Map.snd X Y)
  have i : derivedPullback (Map.prodMap (Map.fst X Y) (Map.snd X Y)) ⋙
      derivedPullback (Map.diagonal (X.prod Y)) ≅ 𝟭 _ :=
    derivedPullbackCompIso _ _ ≪≫
      eqToIso (congrArg derivedPullback (Map.diagonal_comp_prodMap_fst_snd X Y)) ≪≫
      derivedPullbackIdIso _
  refine ⟨?_ ≪≫ Functor.isoWhiskerRight e
    ((Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.diagonal (X.prod Y)))) ≪≫ ?_⟩
  · exact (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft (derivedExternalProduct X Y)
      ((NatIso.ofComponents fun F => (Functor.rightUnitor F).symm) ≪≫
        (Functor.whiskeringRight _ _ _).mapIso i.symm)
  · exact NatIso.ofComponents (fun A => NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end AlgebraicGeometry.GradedRingDiagram

end
