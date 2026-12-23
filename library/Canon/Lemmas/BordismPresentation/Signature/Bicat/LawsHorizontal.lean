/-
The associator of the operations by chosen gluings is natural.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.LawsUnit
import Canon.Lemmas.BordismPresentation.Signature.Laws.Natural
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing

/-!
# Naturality of the associator

Where signatures are local and determine the classes, the associator by chosen gluings is
natural, as soon as the regroupings of surfaces extend over the bounding 3-manifolds and gluing
is neutral (`BordismPresentation.Signature.IsNeutral`).

## Main results

* `BordismPresentation.Signature.GluingData.hcomp_assoc`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

namespace GluingData

/-- **The associator is natural** for the compositions by chosen gluings. -/
theorem hcomp_assoc (G : GluingData) (hL : IsLocal) (hN : IsNeutral)
    (hext : ∀ {A B C D : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) (e : CSig.Hom C D),
      ExtendsOverBounding (f := (G.compData (G.compData f g).toHom e).toHom)
        (g := (G.compData f (G.compData g e).toHom).toHom)
        (assocDiffeo f.bordism g.bordism e.bordism))
    {A B C D : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} {e e' : CSig.Hom C D}
    (a : TwoClass f f') (b : TwoClass g g') (c : TwoClass e e') :
    G.operations.vcomp (G.operations.hcomp (G.operations.hcomp a b) c)
        (G.operations.assocHom f' g' e') =
      G.operations.vcomp (G.operations.assocHom f g e)
        (G.operations.hcomp a (G.operations.hcomp b c)) := by
  obtain ⟨x, rfl⟩ : ∃ x, TwoClass.mk x = a := Quot.exists_rep a
  obtain ⟨y, rfl⟩ : ∃ y, TwoClass.mk y = b := Quot.exists_rep b
  obtain ⟨v, rfl⟩ : ∃ v, TwoClass.mk v = c := Quot.exists_rep c
  obtain ⟨xy, _, _, _, _, hxy⟩ := G.exists_horizontal x y
  obtain ⟨l, _, _, _, _, hl⟩ := G.exists_horizontal xy v
  obtain ⟨yv, _, _, _, _, hyv⟩ := G.exists_horizontal y v
  obtain ⟨r, _, _, _, _, hr⟩ := G.exists_horizontal x yv
  obtain ⟨s, hs, hs0, hsm⟩ := G.exists_rep_cyl (G.compData (G.compData f g).toHom e).toHom
    (G.compData f (G.compData g e).toHom).toHom (assocDiffeo f.bordism g.bordism e.bordism)
  obtain ⟨t, ht, ht0, htm⟩ := G.exists_rep_cyl (G.compData (G.compData f' g').toHom e').toHom
    (G.compData f' (G.compData g' e').toHom).toHom (assocDiffeo f'.bordism g'.bordism e'.bordism)
  have hsc : Class.mk s.bordism = Class.ofDiffeo (assocDiffeo f.bordism g.bordism e.bordism) :=
    (congrArg TwoClass.bordismClass hs).trans (G.operations.bordismClass_cyl _ _ _)
  have htc : Class.mk t.bordism = Class.ofDiffeo (assocDiffeo f'.bordism g'.bordism e'.bordism) :=
    (congrArg TwoClass.bordismClass ht).trans (G.operations.bordismClass_cyl _ _ _)
  obtain ⟨z, _, _, _, _, hz⟩ := G.exists_stacked l t
  obtain ⟨z', _, _, _, _, hz'⟩ := G.exists_stacked s r
  calc _ = G.operations.vcomp (TwoClass.mk l) (TwoClass.mk t) :=
        congrArg₂ G.operations.vcomp
          ((congrArg (fun u => G.operations.hcomp u (TwoClass.mk v)) (G.hcomp_mk hL hxy)).trans
            (G.hcomp_mk hL hl)) ht.symm
    _ = TwoClass.mk z := G.vcomp_mk hL hz
    _ = TwoClass.mk z' := horizontal_assoc_natural (hL.determine A D) hxy hl hyv hr
        (α := assocDiffeo f.bordism g.bordism e.bordism) (assocDiffeo_left _ _ _)
        (assocDiffeo_middle _ _ _) (assocDiffeo_right _ _ _)
        (β := assocDiffeo f'.bordism g'.bordism e'.bordism) (assocDiffeo_left _ _ _)
        (assocDiffeo_middle _ _ _) (assocDiffeo_right _ _ _) hsc htc hz hz'
        (hN.stacked_left hz ((hext f' g' e').isGood htm).2 ht0)
        (hN.stacked_right hz' ((hext f g e).isGood hsm).1 hs0)
    _ = G.operations.vcomp (TwoClass.mk s) (TwoClass.mk r) := (G.vcomp_mk hL hz').symm
    _ = _ := congrArg₂ G.operations.vcomp hs
        ((congrArg (fun u => G.operations.hcomp (TwoClass.mk x) u) (G.hcomp_mk hL hyv)).trans
          (G.hcomp_mk hL hr)).symm

end GluingData

end BordismPresentation.Signature

end
