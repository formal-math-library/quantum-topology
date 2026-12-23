/-
The operation of a picture on embedded cobordisms lies over that on abstract cobordisms.
-/
import Canon.BarNatan.PlanarAlgebra.EmbeddedOperation
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Renaming
import Canon.Lemmas.BarNatan.ArcDrawing.Forget
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.SlotAdditiveIso
import Canon.Lemmas.BarNatan.Underlying.Quotient

/-!
# Forgetting how placed cobordisms lie in the cylinder

A picture of a planar arc diagram acts on the category of embedded cobordisms modulo the local
relations, and its wiring diagram on the category of abstract cobordisms. The two operations
correspond under the functor that forgets how a surface lies in the cylinder.

## Main results

* `RefinedNotions.ArcPicture.exists_op_comp_forget_iso`
-/

open CategoryTheory Set BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
  ComplementaryLemmas.PlanarMorphisms

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}
  {D : ArcDiagram (Fin d) ks k}

/-- **The operation of a picture lies over that of its wiring diagram**, through the renamings of
the loops. -/
theorem exists_op_comp_forget_iso (hP : P.IsPictureOf D) (hD : D.IsDrawable) :
    ∃ α : P.op ⋙ EmbeddedCob3l.forget P.strictMono_arg rfl ≅
        Functor.pi (fun i => EmbeddedCob3l.forget (strictMono_arg_markedPoint (ks i)) rfl) ⋙
          D.coblOp hD,
      ∀ X, α.app X = renameLoops (placeIso hP (fun i => (X i).as.2) hD) := by
  let K := fun i => EmbeddedCob3l.forget (strictMono_arg_markedPoint (ks i)) rfl
  let F := P.op ⋙ EmbeddedCob3l.forget P.strictMono_arg rfl
  let H := Functor.pi K ⋙ D.coblOp hD
  let a : ∀ X, F.obj X ≅ H.obj X := fun X =>
    renameLoops (placeIso hP (fun i => (X i).as.2) hD)
  have hK : ∀ i, (K i).Additive := fun i => inferInstance
  have key : ∃ α : F ≅ H, ∀ X, α.app X = a X := by
    refine @exists_iso_of_isSlotAdditive (Fin d) _ _ _ _ _ _ _
      (fun i => RefinedNotions.EmbeddedCob3.localRel (range (markedPoint (ks i)))) _
      (fun i => EmbeddedCob3l.quotient_additive _) F H (isSlotAdditive_comp P.isSlotAdditive_op _)
      (isSlotAdditive_pi_comp (D.isSlotAdditive_coblOp hD) K)
      (fun S => a fun i => EmbeddedCob3l.of (S i)) fun {S S'} f => ?_
    obtain ⟨C, hC, hv, rfl⟩ := exists_eq_homMk f
    have hX := fun i => (forget_map_homMk_eq_iff (strictMono_arg_markedPoint (ks i)) rfl
      (hC := hC i) (hv := hv i)).1 rfl
    have hM := (forget_map_homMk_eq_iff P.strictMono_arg rfl (S := P.placeObj S)
      (S' := P.placeObj S') (hC := P.isCobordism_surface hC)
      (hv := P.isVertical_surface (fun i => (hC i).2.2.2.1) hv)).1 rfl
    have h1 := ofIso_placeIso_comp_map hP hD hC hX hM
    have h2 := (congrArg (EmbeddedCob3l.forget P.strictMono_arg rfl).map (P.op_map_homMk fun i =>
      homMk (C i) (hC i) (hv i))).trans
        ((EmbeddedCob3l.forget_map_homMk' P.strictMono_arg rfl _).trans
          (congrArg (fun g => Cob3l.homMk ((Underlying.forget P.strictMono_arg rfl).map g))
            (P.placeMap_homMk hC hv)))
    have h3 := (congrArg (D.coblOp hD).map (funext fun i => EmbeddedCob3l.forget_map_homMk'
      (strictMono_arg_markedPoint (ks i)) rfl (homMk (C i) (hC i) (hv i)))).trans
        (D.coblOp_map hD _)
    refine (congrArg (· ≫ _) h2).trans (Eq.trans ?_ (congrArg (_ ≫ ·) h3.symm))
    exact (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk h1.symm).trans
      (Cob3l.homMk_comp _ _).symm)
  exact key

end RefinedNotions.ArcPicture
