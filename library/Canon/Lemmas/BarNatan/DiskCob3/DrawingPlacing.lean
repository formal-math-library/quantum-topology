/-
Placing drawn tangle diagrams into the holes of a drawn planar arc diagram.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Collared
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Substitution
import Canon.Lemmas.BarNatan.CubeOperation
import Canon.Lemmas.BarNatan.DiskCob3.DrawingCube
import Canon.Lemmas.BarNatan.DiskCob3.PicturePlacing

/-!
# Drawn tangle diagrams in the holes of a drawn planar arc diagram

## Main results

* `BarNatan.PlanarArcDiagram.IsSubst.nonempty_cobOp_iso`: diagrams placed into the holes of a
  diagram act as the composite of the operations.
* `BarNatan.TangleDiagram.Drawing.exists_iso_of_isPlacement`: the cube of a tangle diagram that is
  composed of tangle diagrams is made of their cubes.
-/

open Set CategoryTheory

noncomputable section

namespace BarNatan

/-- Relisting the slots respects natural isomorphisms of functors. -/
def slotCompIso {ι ι' : Type} {C : ι → Type*} [∀ i, Category (C i)] {E : Type*} [Category E]
    (f : ι' ≃ ι) {H H' : (∀ c, C (f c)) ⥤ E} (α : H ≅ H') : slotComp f H ≅ slotComp f H' :=
  NatIso.ofComponents (fun X => α.app fun c => X (f c)) fun g => α.hom.naturality fun c => g (f c)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {κ : ι → Type}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ} {ι' : Type} [Fintype ι']
  [DecidableEq ι'] {τ : (Σ i, κ i) ≃ ι'}

/-- The operation of a drawing of the diagram made by placing diagrams into the holes of a diagram
is the composite of the operations of their drawings. -/
theorem PlanarArcDiagram.IsSubst.nonempty_cobOp_iso {D : PlanarArcDiagram ι ks k}
    {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)}
    {F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k} (h : D.IsSubst E τ F)
    (Q : D.Drawing) (P : ∀ i, (E i).Drawing) (R : F.Drawing) :
    Nonempty (slotComp (C := fun x : Σ i, κ i => DiskCob3 (circlePoints (ls x.1 x.2))) τ.symm
        R.cobOp ≅
      sigmaComp (C := fun x : Σ i, κ i => DiskCob3 (circlePoints (ls x.1 x.2))) (Equiv.refl _)
        (fun i => (P i).cobOp) Q.cobOp) := by
  obtain ⟨R', hR'⟩ := ArcPicture.exists_isPlacing_of_angle_eq (D := Q.toArcPicture)
    (E := fun i => (P i).toArcPicture) τ fun i p =>
      ((P i).isCollared.angle_eq none p).trans (Q.isCollared.angle_eq (some i) p).symm
  have hc := hR'.isCollared Q.isCollared fun i => (P i).isCollared
  obtain ⟨d, rfl, hd⟩ := Q.exists_isRecord
  choose e he he' using fun i => (P i).exists_isRecord
  obtain rfl : (fun i => mk (e i)) = E := funext he
  obtain ⟨f, hf⟩ := R'.exists_isRecord
  have hf' := isSubst_mk_iff.2 ⟨hR'.toArcDiagram_eq hd he' hf, hR'.exists_isGluing hd he' hf⟩
  obtain ⟨α⟩ := R.nonempty_cobOp_iso ⟨R', hc, f, hf'.unique h, hf⟩
  exact ⟨slotCompIso _ α ≪≫ hR'.actIso Q.isCollared (fun i => (P i).isCollared) hc⟩

/-- The cube of a drawing of the tangle diagram made by placing tangle diagrams into the holes of a
planar arc diagram is made of the cubes of their drawings. -/
theorem TangleDiagram.Drawing.exists_iso_of_isPlacement {d : ℕ} {ks : Fin d → ℕ}
    {D : PlanarArcCode (Fin d) ks k} {T : ∀ i, TangleDiagram (ks i)} {U : TangleDiagram k}
    (h : D.IsPlacement T U) (Q : (PlanarArcDiagram.mk D).Drawing) (P : ∀ i, (T i).Drawing)
    (R : U.Drawing) : ∃ (e : (Σ i, (T i).Crossing) ≃ U.Crossing)
      (θ : ∀ s, operationCubeObj Q.cobOp (fun i => (P i).smoothing) s ≅
        R.smoothing (cubeReindex e s)),
      ∀ s s', (θ s).hom ≫ R.cubeCob (cubeReindex e s) (cubeReindex e s') =
        operationCubeEdge Q.cobOp (fun i => (P i).cubeCob) s s' ≫ (θ s').hom := by
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨α⟩ := (PlanarArcDiagram.isSubst_mk_iff.2 hF).nonempty_cobOp_iso Q P R
  exact ⟨finSigmaFinEquiv,
    fun s => (α.app fun x => DiskCob3.crossing ((T x.1).oddOver x.2) (s x)).symm,
    fun s s' => (α.inv.naturality fun x =>
      DiskCob3.crossingCob ((T x.1).oddOver x.2) (s x) (s' x)).symm⟩

end BarNatan
