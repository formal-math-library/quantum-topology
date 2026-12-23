/-
Functors on tagged cubes extended to unions of pieces with a marked subset.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedDefect

/-!
# Extension from tagged cubes to unions of pieces

Tagged unions are the unions of disks among the unions of pieces with a marked subset, so a
symmetric monoidal functor on them extends to all unions of pieces by colimits and keeps its
values on tagged unions.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15.

## Main results

* `FieldTheoryResults.DefectTriple.exists_extension_taggedPieces`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat FactorizationHomology ChainFactorization
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A weak inverse of an equivalence, followed by it, does nothing. -/
theorem exists_rightInverse {X Y : SSet.{1}} {R : X ⟶ Y} (hR : InfinityCat.IsEquivalence R) :
    ∃ G : Y ⟶ X, AreNaturallyEquivalent (G ≫ R) (𝟙 Y) :=
  let ⟨_, _, G, _, h⟩ := hR
  ⟨G, h⟩

/-- **Functors on tagged unions extend to all unions of pieces** by colimits, keeping their
values on tagged unions. -/
theorem exists_extension_taggedPieces (d n : ℕ) {C : SymmetricMonoidalInfinityCategory.{1}}
    {κ : Cardinal.{0}} (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C) :
    ∃ J : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (defectProj d n) C.proj : SSet.{1}),
      (∀ x, IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) C.proj
        ((homVertexEquiv _ _).symm (J.app _ x).1)) ∧
      ∀ rT : (FunTensor (defectProj d n) C.proj : SSet.{1}) ⟶
          (FunTensor (taggedProj d n) C.proj : SSet.{1}),
        rT ≫ (FunTensor (taggedProj d n) C.proj).ι = (FunTensor (defectProj d n) C.proj).ι ≫
            (MonoidalClosed.pre (taggedPieces d n)).app _ →
        AreNaturallyEquivalent (J ≫ rT) (𝟙 _) := by
  have hq : InfinityCat.IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have hin : InnerFibration C.proj := hq.isCoCartesianFibration.1
  obtain ⟨hA, hD, G, res, hres, hGres, hG⟩ :=
    exists_adjunction_piecesPart (d := d) (n := n) (P := DefectPiece.IsDisk)
      (fun _ _ e h => DefectPiece.IsDisk.of_iso e h) hC
  have := quasicategory_diskPart d n
  have : InnerFibration (diskPartProj d n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have hT := (isSymmetricMonoidal_taggedProj d n).isCoCartesianFibration
  let rD : (FunTensor (diskPartProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (taggedProj d n) C.proj : SSet.{1}) :=
    Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_toDiskPart d n) C.proj)
  have hrD : rD ≫ (FunTensor (taggedProj d n) C.proj).ι =
      (FunTensor (diskPartProj d n) C.proj).ι ≫ (MonoidalClosed.pre (toDiskPart d n)).app _ :=
    Subcomplex.lift_ι _ _
  obtain ⟨I, hI⟩ := exists_rightInverse (isEquivalence_restriction_of_isEquivalence hT
    (isEquivalence_toDiskPart d n) (toDiskPart_proj d n) hrD)
  refine ⟨I ≫ G, fun x => (hG (I.app _ x)).1, fun rT hrT => ?_⟩
  obtain rfl : rT = res ≫ rD := by
    refine (cancel_mono (FunTensor _ C.proj).ι).1 ?_
    rw [hrT, Category.assoc, hrD, ← Category.assoc, hres, Category.assoc,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map, toDiskPart_ι]
  have h₁ := ((hGres.comp_right rD).comp_left I).symm
  rw [Category.id_comp] at h₁
  simp only [Category.assoc] at h₁ hI ⊢
  exact h₁.trans hI

end FieldTheoryResults.DefectTriple

end
