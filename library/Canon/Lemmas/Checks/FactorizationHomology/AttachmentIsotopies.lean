import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.InfinityCat.OperadicNervePaths

/-!
# The isotopies between attachments of discs, at every time

* `attachAssocPath_collar`: where the surface and the two discs lie at time `t` of the isotopy from
  multiplying two discs and attaching the product to attaching them one after the other.
* `triangle_eq_mulBesideTriangles_iff`: next to a surface, forgetting and multiplying commute by the
  constant isotopy and by no other, so that no turn of the two discs about each other comes in.
-/

universe w

open CategoryTheory FactorizationHomology FactorizationHomology.Surface IncreasingMap
open InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Mfld2Op

namespace Checks.AttachmentIsotopies

/-- At time `t` of the associativity isotopy the surface, the first disc and the second disc have
moved along the collar by the straight path between their positions at the two ends, and across
the collar nothing moves. -/
theorem attachAssocPath_collar {S : Surface.{w} false} (c : Surface.plane.{w} false ⟶ S)
    (hc : IsProperAtEnd c) (t : unitInterval) :
    ∃ (f : S ⟶ S) (g₁ g₂ : Surface.plane.{w} false ⟶ S),
      (attachAssocPath c hc t).1 (0 : Fin 3) = Sum.inr ⟨0, f⟩ ∧
      (attachAssocPath c hc t).1 (1 : Fin 3) = Sum.inr ⟨0, g₁⟩ ∧
      (attachAssocPath c hc t).1 (2 : Fin 3) = Sum.inr ⟨0, g₂⟩ ∧
      ∀ p, ∃ q q₁ q₂, Hom.toContinuousMap f (Hom.toContinuousMap c p) = Hom.toContinuousMap c q ∧
        Hom.toContinuousMap g₁ p = Hom.toContinuousMap c q₁ ∧
        Hom.toContinuousMap g₂ p = Hom.toContinuousMap c q₂ ∧
        ModelDisk.toPlane q 0 = (1 - (t : ℝ)) * squeeze (ModelDisk.toPlane p 0) +
          t * squeeze (squeeze (ModelDisk.toPlane p 0)) ∧
        ModelDisk.toPlane q₁ 0 =
          (1 - (t : ℝ)) * (Real.exp (-Real.exp (-ModelDisk.toPlane p 0)) + 2) +
            t * squeeze (Real.exp (ModelDisk.toPlane p 0) + 2) ∧
        ModelDisk.toPlane q₂ 0 =
          (1 - (t : ℝ)) * (Real.exp (Real.exp (ModelDisk.toPlane p 0)) + 2) +
            t * (Real.exp (ModelDisk.toPlane p 0) + 2) ∧
        ModelDisk.toPlane q 1 = ModelDisk.toPlane p 1 ∧
        ModelDisk.toPlane q₁ 1 = ModelDisk.toPlane p 1 ∧
        ModelDisk.toPlane q₂ 1 = ModelDisk.toPlane p 1 :=
  ⟨push c hc (mix t squeeze (squeeze.comp squeeze))
      (fixesNonpos_squeeze.mix (fixesNonpos_squeeze.comp fixesNonpos_squeeze) t),
    planeProd (mix t (negExp.comp beyond) (beyond.comp squeeze)) IncreasingMap.id ≫ c,
    planeProd (mix t (exp.comp beyond) beyond) IncreasingMap.id ≫ c, rfl, rfl, rfl, fun p =>
      ⟨Hom.toContinuousMap (planeProd (mix t squeeze (squeeze.comp squeeze)) IncreasingMap.id) p,
        Hom.toContinuousMap (planeProd (mix t (negExp.comp beyond) (beyond.comp squeeze))
          IncreasingMap.id) p,
        Hom.toContinuousMap (planeProd (mix t (exp.comp beyond) beyond) IncreasingMap.id) p,
        extend_apply c _ _ _ _ p, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Only the constant isotopy says that forgetting the surface commutes with multiplying the two
discs next to it. -/
theorem triangle_eq_mulBesideTriangles_iff (S : Surface.{w + 1} false)
    (γ : Path (attachMulHom S ≫ Fam.memberHom (withDisk S) 1)
      (attachMulHom S ≫ Fam.memberHom (withDisk S) 1))
    (δ : Path (forgetFirstHom S ≫ Disk2Op.mulMap.toHom)
      (forgetFirstHom S ≫ Disk2Op.mulMap.toHom)) :
    ![OperadicNerve.triangle (attachMulHom S) (Fam.memberHom (withDisk S) 1) γ,
        OperadicNerve.triangle (forgetFirstHom S) Disk2Op.mulMap.toHom δ] =
      mulBesideTriangles S ↔ γ = Path.refl _ ∧ δ = Path.refl _ := by
  refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
  · exact pathEdge_injective (CoherentNerve.triangle_injective _ _ (Fam.δ_zero_pathEdge _)
      (Fam.δ_zero_pathEdge _) (congrFun h 0))
  · exact pathEdge_injective (CoherentNerve.triangle_injective _ _ (Fam.δ_zero_pathEdge _)
      (Fam.δ_zero_pathEdge _) (congrFun h 1))
  · rintro ⟨rfl, rfl⟩
    rfl

end Checks.AttachmentIsotopies
