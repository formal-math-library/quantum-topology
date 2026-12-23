/-
Gluing a mapping cylinder of an isomorphism of decorated surfaces relabels an end.
-/
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnique
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.DGGPR.LawsHold.Relabel
import Canon.Lemmas.DGGPR.Operations.Gluing

/-!
# Gluing mapping cylinders

Gluing a mapping cylinder of an isomorphism to an end of a decorated cobordism coloured by a
category is reading that end through the isomorphism.  In particular mapping cylinders compose as
the isomorphisms do, and every isomorphism has an admissible one.

## Main results

* `DGGPR.DecoratedCobordism.IsMappingCylinder.gluing_left`,
  `IsMappingCylinder.gluing_right`: gluing a mapping cylinder relabels.
* `DGGPR.DecoratedCobordism.IsMappingCylinder.isDiffeomorphic_gluing`: mapping cylinders compose.
* `DGGPR.DecoratedCobordism.exists_isMappingCylinder`: existence.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T U : DecoratedSurface C}

/-- An isomorphism of decorated surfaces has an admissible mapping cylinder, an identity cylinder
with its incoming end read through it. -/
theorem exists_isMappingCylinder (g : SurfaceIso S T) :
    ∃ A : DecoratedCobordism S T, A.IsAdmissible ∧ A.IsMappingCylinder g.toDiffeomorph := by
  obtain ⟨I, hIa, hI⟩ := exists_isMappingCylinder_refl T
  exact ⟨I.relabelIn g, hIa.relabelIn g, g.toDiffeomorph.trans_refl ▸ hI.relabelIn g⟩

/-- Gluing a mapping cylinder of `g` to the incoming end reads that end through `g`. -/
theorem IsMappingCylinder.gluing_left {g : SurfaceIso R S} {A : DecoratedCobordism R S}
    (hA : A.IsMappingCylinder g.toDiffeomorph) {M : DecoratedCobordism S T}
    {X : DecoratedCobordism R T} (h : A.IsGluing M X) :
    X.IsDiffeomorphic (M.relabelIn g) := by
  obtain ⟨I, -, hI⟩ := exists_isMappingCylinder_refl S
  obtain ⟨X₀, hX₀⟩ := DecoratedCobordism.exists_isGluing I M
  have hA' : A.IsDiffeomorphic (I.relabelIn g) :=
    hA.isDiffeomorphic (g.toDiffeomorph.trans_refl ▸ hI.relabelIn g)
  exact (h.isDiffeomorphic_congr hA' (isDiffeomorphic_refl M) (hX₀.relabelIn g)).trans
    ((refl_gluing hI hX₀).relabelIn g)

/-- Gluing a mapping cylinder of `g` to the outgoing end reads that end through `g`. -/
theorem IsMappingCylinder.gluing_right {g : SurfaceIso T U} {A : DecoratedCobordism T U}
    (hA : A.IsMappingCylinder g.toDiffeomorph) {M : DecoratedCobordism S T}
    {X : DecoratedCobordism S U} (h : M.IsGluing A X) :
    X.IsDiffeomorphic (M.relabelOut g) := by
  obtain ⟨I, -, hI⟩ := exists_isMappingCylinder_refl U
  obtain ⟨X₀, hX₀⟩ := DecoratedCobordism.exists_isGluing (M.relabelOut g) I
  have hA' : A.IsDiffeomorphic (I.relabelIn g) :=
    hA.isDiffeomorphic (g.toDiffeomorph.trans_refl ▸ hI.relabelIn g)
  have h' : M.IsGluing (I.relabelIn g) X₀ := by
    simpa only [relabelOut_relabelOut_symm] using hX₀.relabel_middle g
  exact (h.isDiffeomorphic_congr (isDiffeomorphic_refl M) hA' h').trans (gluing_refl hI hX₀)

/-- **Mapping cylinders compose as isomorphisms do.** -/
theorem IsMappingCylinder.isDiffeomorphic_gluing {g : SurfaceIso R S} {h : SurfaceIso S T}
    {A : DecoratedCobordism R S} (hA : A.IsMappingCylinder g.toDiffeomorph)
    {B : DecoratedCobordism S T} (hB : B.IsMappingCylinder h.toDiffeomorph)
    {X Y : DecoratedCobordism R T} (hX : A.IsGluing B X)
    (hY : Y.IsMappingCylinder (g.trans h).toDiffeomorph) : X.IsDiffeomorphic Y :=
  (hA.gluing_left hX).trans ((hB.relabelIn g).isDiffeomorphic hY)

end DGGPR.DecoratedCobordism

end
