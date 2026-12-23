/-
The 2-morphism of an isomorphism of bordisms as a mapping cylinder.
-/
import Canon.Lemmas.Bordism.Oriented.LineMarks

/-!
# The 2-morphism of an isomorphism is a mapping cylinder

An isomorphism `p` of bordisms over diffeomorphisms `φ` and `ψ` of their ends gives an isomorphism
of the two composites with the cylinders of `ψ` and `φ`: the cylinder of `ψ` is squeezed into the
outgoing collar and that of `φ` is drawn out of the incoming collar.  So away from the collars it is
`p`.  The 2-morphism of `p` is the class of its mapping cylinder.

## Main results

* `Oriented.CobBicat.exists_ofDiffeo_eq_cell`
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB BordismB.TwoBordism

noncomputable section

namespace Oriented.CobBicat

variable {m : ℕ} {X X' Y Y' : CobBicat m}

/-- **The 2-morphism of an isomorphism of bordisms is the class of a mapping cylinder**, that of an
isomorphism of the two composites which is `p` outside the collars of width `1`. -/
theorem exists_ofDiffeo_eq_cell (φ : Tight X X') (ψ : Tight Y Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ)) :
    ∃ q : @CollarDiffeo _ X.as Y'.as (f ≫ companion ψ) (companion φ ≫ g),
      (cell φ ψ p).hom = Class.ofDiffeo q ∧
      ∀ w, w ∉ @BordismB.outCollar _ X.as Y.as f '' {t | t.1.1 0 < 1} →
        p w ∉ @BordismB.inCollar _ X'.as Y'.as g '' {t | t.1.1 0 < 1} →
        q (glueL f (companion ψ) w) = glueR (companion φ) g (p w) := by
  obtain ⟨-, -, -, -, hP⟩ := exists_rightUnitDiffeo_form (M := X.as) (N := Y.as) f one_pos
  obtain ⟨-, -, -, -, hQ⟩ := exists_leftUnitDiffeo_form (M := X'.as) (N := Y'.as) g one_pos
  let P := (rightUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos).relabelOut ψ
  let Q := (glueDiffeo (companionDiffeo φ) (CollarDiffeo.refl g)).trans
    ((leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos).relabelIn φ)
  refine ⟨P.trans (p.trans Q.symm), ?_, fun w hf hg => ?_⟩
  · have hinv : (inUnit φ g).inv = Class.ofDiffeo Q.symm :=
      inv_eq_ofDiffeo (X := X) (Y := Y') _ Q (inUnit_hom_eq_mapCyl φ g)
    refine (congrArg (fun c => (outUnit ψ f).hom ≫ (mapCyl (X := X) (Y := Y') p).hom ≫ c)
      hinv).trans ?_
    exact (congrArg (Class.vcomp (Class.ofDiffeo P)) (Class.vcomp_ofDiffeo p Q.symm)).trans
      (Class.vcomp_ofDiffeo P _)
  · refine (congrArg (fun v => Q.symm (p v)) (hP w hf)).trans ?_
    have h : Q (glueR (companion φ) g (p w)) = p w :=
      (congrArg (leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos).toDiffeomorph
        (glueDiffeo_glueR (companionDiffeo φ) (CollarDiffeo.refl g) (p w))).trans (hQ _ hg)
    exact (congrArg Q.symm h.symm).trans (Q.symm_apply_apply _)

end Oriented.CobBicat
