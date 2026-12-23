/-
Brundan's two maps are inverse isomorphisms on classes of 1-arrows.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.RankOneRouquier

/-!
# The classes of the categorified quantum group and of Rouquier's graded algebra

For cyclic parameters Brundan's maps between the categorified quantum group with unit bubbles
and Rouquier's graded algebra undo each other on generators, so they give inverse linear
bijections of the split Grothendieck groups.

## Main definitions

* `Canon.CategorifiedQuantumGroup.k0RouquierEquiv`: the bijection.
-/

noncomputable section

open CategoryTheory

namespace Canon.CategorifiedQuantumGroup

open TwoPresentation

section

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation k L X Γ} {T : TwoPresentation k L X Γ} {F : GeneratorMap S T}
  {G : GeneratorMap T S} {lam mu : X}

/-- A map that undoes another on generators undoes it on classes. -/
theorem k0Map_comp_k0Map (hF : F.Respects) (hG : G.Respects)
    (hGF : ∀ x g, S.Congr x (S.quiver.source g) (S.quiver.target g)
      (G.onDiagrams x (F.map x g)) (S.quiver.slice k [] g [])) :
    (GeneratorMap.k0Map hG lam mu).comp (GeneratorMap.k0Map hF lam mu) = AddMonoidHom.id _ := by
  refine SplitK0.hom_ext fun A => ?_
  exact (congrArg _ (LetterMap.k0Map_of hF.toLetterMap A)).trans
    ((LetterMap.k0Map_of hG.toLetterMap _).trans
      (SplitK0.of_eq_of_iso (GeneratorMap.onCompletionBackIso hF hG hGF A)))

end

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} (R : RootDatum D X) (P : KLRParameters D k) [P.IsCyclic]

/-- The map back undoes the map to Rouquier's algebra on generators. -/
theorem congr_fromRouquier_toRouquier (x : X) (g : Generator I) :
    (presentation R P).Congr x g.source g.target
      ((TwoKacMoody.fromRouquier R P).onDiagrams x ((toRouquier R P).map x g))
      ((quiver R).slice k [] g []) :=
  TwoKacMoody.relations_unitBubbles_le R P
    (TwoKacMoody.Brundan.congr_toCyclic_fromImage (unitBubbles R P) x g)

/-- The map to Rouquier's algebra undoes the map back on generators. -/
theorem congr_toRouquier_fromRouquier (x : X) (g : TwoKacMoody.Generator I) :
    (gradedTwoKacMoody R P).Congr x g.source g.target
      ((toRouquier R P).onDiagrams x ((TwoKacMoody.fromRouquier R P).map x g))
      ((gradedTwoKacMoody R P).quiver.slice k [] g []) :=
  TwoKacMoody.Brundan.congr_fromCyclic_cyclicImage
    (TwoKacMoody.Brundan.respects_fromCyclic (unitBubbles R P)) x g

variable {R P} {lam mu : X}

/-- The classes of the categorified quantum group as those of Rouquier's graded algebra. -/
def k0RouquierEquiv (lam mu : X) :
    K0 (presentation R P) lam mu ≃ₗ[LaurentPolynomial ℤ] K0 (gradedTwoKacMoody R P) lam mu :=
  { (AddMonoidHom.toAddEquiv (GeneratorMap.k0Map (respects_toRouquier R P) lam mu)
      (GeneratorMap.k0Map (TwoKacMoody.respects_fromRouquier R P) lam mu)
      (k0Map_comp_k0Map _ _ (congr_fromRouquier_toRouquier R P))
      (k0Map_comp_k0Map _ _ (congr_toRouquier_fromRouquier R P))) with
    map_smul' := fun c a => GeneratorMap.k0Map_smul (respects_toRouquier R P) c a }

/-- The class of a path goes to the class of the same path. -/
theorem k0RouquierEquiv_ofPath (v : SignedSequence I) (h : lam + R.seqWeight v = mu) :
    k0RouquierEquiv lam mu (K0.ofPath (S := presentation R P) v h) =
      K0.ofPath (S := gradedTwoKacMoody R P) v
        ((congrArg (lam + ·) (pathWeight_gradedTwoKacMoody R P v)).trans h) :=
  GeneratorMap.k0Map_ofPath (respects_toRouquier R P) v h

end Canon.CategorifiedQuantumGroup
