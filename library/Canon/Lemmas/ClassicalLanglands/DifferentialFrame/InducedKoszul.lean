import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.InducedDeRham
import Canon.Lemmas.ClassicalLanglands.Koszul.Coordinates
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The Koszul complex of the tensor connection on a twisted induced module

Let `g` be commuting endomorphisms of a group `G` which an isomorphism with `(D ⊗ Q) ⊗ N` turns
into the operators of the tensor connection of a differential frame. Their Koszul complex is
exact outside degree `0`, and there every element is uniquely the image of one of `Q ⊗ N` modulo
the images of the endomorphisms.

## Main results

* `DifferentialFrame.exactAt_koszulComplex_twist`
* `DifferentialFrame.exists_twistBase_add_sum`, `DifferentialFrame.eq_zero_of_twistBase_eq_sum`
-/

noncomputable section

open CategoryTheory Limits TensorProduct

universe u

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {N : Type u} [AddCommGroup N] [Module R N] {nabla : Fin n → N →+ N}
  (hleib : ∀ i (r : R) (s : N), nabla i (r • s) = Φ.der i r • s + r • nabla i s)
  (hcomm : ∀ i j (s : N), nabla i (nabla j s) = nabla j (nabla i s))
  (Q : Type u) [AddCommGroup Q] [Module R Q] {G : AddCommGrpCat.{u}} (g : Fin n → (G ⟶ G))
  (hg : ∀ i j, g i ≫ g j = g j ≫ g i) (e : Φ.InducedLeft Q ⊗[R] N ≃+ G)
  (he : ∀ i x, e (Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i x) = g i (e x))

include hleib hcomm he

/-- Every element is the image of one of `Q ⊗ N` up to images of the endomorphisms. -/
theorem exists_twistBase_add_sum (y : G) :
    ∃ (z : Q ⊗[R] N) (w : Fin n → G), y = e (Φ.twistBase Q z) + ∑ i, g i (w i) := by
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨t, rfl⟩ := (Φ.inducedTwistEquiv hleib hcomm Q).symm.surjective x
  classical
  induction t using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add t t' ht ht' =>
    obtain ⟨z, w, h⟩ := ht
    obtain ⟨z', w', h'⟩ := ht'
    refine ⟨z + z', w + w', ?_⟩
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, h, h']
    abel
  | single α z =>
    have hsingle : (Φ.inducedTwistEquiv hleib hcomm Q).symm (Finsupp.single α z) =
        Φ.twistInj hleib hcomm Q α z := Finsupp.liftAddHom_apply_single _ _ _
    rw [hsingle]
    by_cases hα : α = 0
    · subst hα
      refine ⟨z, 0, ?_⟩
      simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
      refine congrArg e ?_
      rw [twistInj, ofAdd_zero, map_one]
      rfl
    · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := not_forall.1 fun h => hα (Finsupp.ext h)
      refine ⟨0, Pi.single i (e (Φ.twistInj hleib hcomm Q (α - Finsupp.single i 1) z)), ?_⟩
      rw [map_zero (Φ.twistBase Q), map_zero, zero_add,
        Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp),
        Pi.single_eq_same, ← he]
      refine congrArg e ((Φ.inducedTwistEquiv hleib hcomm Q).injective ?_)
      rw [inducedTwistEquiv_twistInj, inducedTwistEquiv_tensorOp, inducedTwistEquiv_twistInj]
      change _ = Finsupp.mapDomain _ (Finsupp.single _ z)
      rw [Finsupp.mapDomain_single]
      congr 1
      exact (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm

/-- An element of `Q ⊗ N` that is a sum of images of the endomorphisms vanishes. -/
theorem eq_zero_of_twistBase_eq_sum (z : Q ⊗[R] N) (w : Fin n → G)
    (h : e (Φ.twistBase Q z) = ∑ i, g i (w i)) : z = 0 := by
  have h' : Φ.twistBase Q z =
      ∑ i, Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i (e.symm (w i)) := by
    refine e.injective ?_
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [he, e.apply_symm_apply]
  have h'' := congrArg (fun t => Φ.inducedTwistEquiv hleib hcomm Q t 0) h'
  have hz : Φ.twistBase Q z = Φ.twistInj hleib hcomm Q 0 z := by
    rw [twistInj, ofAdd_zero, map_one]
    rfl
  simp only [hz, inducedTwistEquiv_twistInj, map_sum, Finsupp.finsetSum_apply,
    Finsupp.single_eq_same] at h''
  refine h''.trans (Finset.sum_eq_zero fun i _ => ?_)
  rw [inducedTwistEquiv_tensorOp]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨β, hβ⟩
  simpa using DFunLike.congr_fun hβ i

/-- The Koszul complex is exact outside degree zero. -/
theorem exactAt_koszulComplex_twist {m : ℤ} (hm : m ≠ 0) :
    (CochainComplex.koszulComplex n g hg).ExactAt m := by
  let K := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R Q)
  let a : Φ.twistInducedComplex (N := N) K ≅ CochainComplex.inDegreeZero G :=
    (HomologicalComplex.singleMapHomologicalComplex (Φ.twistInducedFunctor N) _ 0).app
        (ModuleCat.of R Q) ≪≫
      (HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.up ℤ) 0).mapIso
        e.toAddCommGrpIso
  have ha : ∀ i, Φ.twistOp hleib K i ≫ a.hom =
      a.hom ≫ CochainComplex.endInDegreeZero g i := fun i => by
    refine HomologicalComplex.to_single_hom_ext ?_
    have hnat : (Φ.twistOpNat hleib i).app (ModuleCat.of R Q) ≫ e.toAddCommGrpIso.hom =
        e.toAddCommGrpIso.hom ≫ g i := AddCommGrpCat.hom_ext <| AddMonoidHom.ext (he i)
    simp only [a, K, twistOp, CochainComplex.endInDegreeZero, HomologicalComplex.comp_f,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self, NatTrans.mapHomologicalComplex_app_f, Category.assoc,
      Iso.inv_hom_id_assoc]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
      ← NatTrans.naturality_assoc, reassoc_of% hnat]
    rfl
  have := Φ.quasiIso_twistDeRhamAug hleib hcomm K (N := N)
  refine HomologicalComplex.ExactAt.of_iso (L := CochainComplex.koszulComplex n g hg) ?_
    (CochainComplex.iteratedConeIso n (Φ.twistOp hleib K) (CochainComplex.endInDegreeZero g)
      (Φ.twistOp_comm hleib hcomm K) _ a ha)
  rw [exactAt_iff_of_quasiIsoAt (Φ.twistDeRhamAug hleib hcomm K) m]
  exact (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0 _ m hm).of_iso
    ((HomologicalComplex.singleMapHomologicalComplex (twistBaseFunctor N) _ 0).app _).symm

end DifferentialFrame

end
