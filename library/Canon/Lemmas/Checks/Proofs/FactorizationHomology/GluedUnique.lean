import Canon.FactorizationHomology.GluedHomology
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Equivalence
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Formal.Uniqueness
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Uniqueness of factorization homology of topological manifolds

In a symmetric monoidal ∞-category with sifted colimits that the tensor product preserves in each
variable, the factorization homology of finitary manifolds with coefficients in a disk algebra is
unique: two such functors are equivalent as symmetric monoidal functors.

## Main results

* `Checks.GluedUnique.areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open FurtherTheory FurtherTheory.GluedHomology

namespace Checks.GluedUnique

/-- Two symmetric monoidal left Kan extensions from a full part that agree there are equivalent. -/
theorem areNaturallyEquivalentOver_of_isExtendedFrom {X V D : SSet.{u + 1}} {π : X ⟶ NFin.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q] {P : X _⦋0⦌ → Prop}
    (h : HasMonoidalExtensions π q P) {j : D ⟶ X}
    (e : (X.fullSubcomplex_o P : SSet.{u + 1}) ≅ D) (he : e.hom ≫ j = (X.fullSubcomplex_o P).ι)
    {F G : X ⟶ V} (hF : IsSymMonFunctor π q F) (hG : IsSymMonFunctor π q G)
    (hF' : IsExtendedFrom π q P F) (hG' : IsExtendedFrom π q P G) (hFG : j ≫ F = j ≫ G) :
    AreNaturallyEquivalentOver q F G := by
  have := HomInitial.quasicategory_point.{u + 1}
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have hc : ∀ (F : X ⟶ V) (c : (Δ[0] : SSet.{u + 1}) _⦋0⦌),
      HomologyTheories.atVertex c ≫ fst X Δ[0] ≫ F = F := fun F c => by
    rw [lift_fst_assoc, Category.id_comp]
  have key := h.areNaturallyEquivalentOver_of_restrict (C := Δ[0]) e he
    (G₁ := fst _ _ ≫ F) (G₂ := fst _ _ ≫ G) (by rw [Category.assoc, hF.1])
    (by rw [Category.assoc, hG.1]) (fun c => (hc F c).symm ▸ hF) (fun c => (hc G c).symm ▸ hG)
    (fun c => (hc F c).symm ▸ hF') (fun c => (hc G c).symm ▸ hG') (by
      rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, hFG]
      exact AreNaturallyEquivalentOver.refl_of_quasicategory q _)
  have key' := CatTransfer.areNaturallyEquivalentOver_comp_left
    (HomologyTheories.atVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u + 1}) _⦋0⦌)) key
  rwa [hc, hc] at key'

/-- **Factorization homology is unique**: two functors that are the factorization homology with the
same coefficients are equivalent. -/
theorem areNaturallyEquivalentOver {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    {A : (GluedAlgDisk n q).obj _⦋0⦌} {F G : (GluedMfldOp.{u} n).1 ⟶ V}
    (hF : IsGluedFactorizationHomology n q A F) (hG : IsGluedFactorizationHomology n q A G) :
    AreNaturallyEquivalentOver q F G := by
  have hd := fullSubcomplex_isDiskVertex (gluedClass.{u} n)
  have hk : ∀ {F : (GluedMfldOp.{u} n).1 ⟶ V}, IsGluedFactorizationHomology n q A F →
      IsExtendedFrom (MfldOp.proj (gluedClass.{u} n)) q (IsDiskVertex (gluedClass n)) F :=
    fun hF => ⟨hF.1.1.1, fun x => by
      obtain ⟨M, rfl⟩ := exists_eq_mfldVertex x
      rw [hd]
      exact hF.2 M⟩
  exact areNaturallyEquivalentOver_of_isExtendedFrom (hasMonoidalExtensions (gluedClass.{u} n) hV)
    (Subcomplex.eqToIso hd) (j := (GluedDiskOp n).ι) rfl hF.1.1 hG.1.1 (hk hF) (hk hG)
    (hF.1.2.trans hG.1.2.symm)

end Checks.GluedUnique
