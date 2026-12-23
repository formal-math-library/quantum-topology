import Canon.Lemmas.StatementNotions.ModuliSpace.SEquivalence

/-!
# Moduli spaces of objects without degenerations

If the degenerations of an object are isomorphic to it, then S-equivalent objects are isomorphic,
and the points of a moduli space are isomorphism classes, as for a coarse moduli space.

## Main results

* `Checks.ModuliSpacePoints.isSEquivalent_iff_nonempty_iso`: S-equivalence is isomorphism.
* `Checks.ModuliSpacePoints.isModuliSpace_iff`: the moduli space is a coarse moduli space.
* `Checks.ModuliSpacePoints.isSEquivalent_iff_eq`: pairs that are no objects over the field.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry StatementNotions

namespace Checks.ModuliSpacePoints

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

section Field

variable {K : Type u} [Field K] {b : Spec (CommRingCat.of K) ⟶ B}
  {x y : CostructuredArrow π (Over.mk b)}

/-- If all degenerations are isomorphic to the object they come from, then two objects over a field
are S-equivalent exactly if they are isomorphic. -/
theorem isSEquivalent_iff_nonempty_iso [IsIso x.hom] [IsIso y.hom]
    (h : ∀ v w : CostructuredArrow π (Over.mk b), IsDegeneration v w → Nonempty (v ≅ w)) :
    IsSEquivalent x y ↔ Nonempty (x ≅ y) := by
  refine ⟨fun hxy => ?_, fun ⟨e⟩ => isSEquivalent_of_iso e⟩
  induction hxy with
  | rel v w hvw => exact h v w hvw
  | refl v => exact ⟨Iso.refl v⟩
  | symm v w _ ih => exact ih.map Iso.symm
  | trans v w z _ _ ih ih' => exact ih.elim fun e => ih'.map e.trans

/-- A pair whose map to the spectrum of the field is no isomorphism is related to itself only. -/
theorem isSEquivalent_iff_eq (hx : ¬IsIso x.hom) : IsSEquivalent x y ↔ x = y := by
  refine ⟨fun hxy => ?_, fun hxy => hxy ▸ .refl x⟩
  induction hxy with
  | rel v w hvw => exact (hx hvw.1).elim
  | refl v => rfl
  | symm v w hvw ih => exact (ih fun hv => hx ((IsSEquivalent.isIso_iff hvw).1 hv)).symm
  | trans v w z hvw _ ih ih' =>
    exact (ih hx).trans (ih' fun hw => hx ((IsSEquivalent.isIso_iff hvw).2 hw))

end Field

/-- If all degenerations over algebraically closed fields are isomorphic to the object they come
from, then a moduli space is a coarse moduli space: it is universal, and its points in an
algebraically closed field are the isomorphism classes of objects over this field. -/
theorem isModuliSpace_iff {c : Cocone π}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ B)
      (v w : CostructuredArrow π (Over.mk b)), IsDegeneration v w → Nonempty (v ≅ w)) :
    IsModuliSpace c ↔ Nonempty (IsColimit c) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ B)
        (p : Over.mk b ⟶ c.pt),
        ∃ (y : Y) (e : π.obj y ≅ Over.mk b), e.hom ≫ p = c.ι.app y) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ B)
        (x y : CostructuredArrow π (Over.mk b)) [IsIso x.hom] [IsIso y.hom],
        inv x.hom ≫ c.ι.app x.left = inv y.hom ≫ c.ι.app y.left ↔ Nonempty (x ≅ y) :=
  ⟨fun hc => ⟨hc.1, hc.2, fun K _ _ b x y _ _ =>
      (hc.3 K b x y).trans (isSEquivalent_iff_nonempty_iso (h K b))⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun K _ _ b x y _ _ =>
      (h₃ K b x y).trans (isSEquivalent_iff_nonempty_iso (h K b)).symm⟩⟩

end Checks.ModuliSpacePoints
