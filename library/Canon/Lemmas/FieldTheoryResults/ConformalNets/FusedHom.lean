/-
Fusion of two isomorphisms of defects.
-/
import Canon.Lemmas.ConformalNet.Dual.DefectIsoTransport
import Canon.Lemmas.ConformalNet.Dual.FusionUnique

/-!
# Fusion of two isomorphisms of defects

A normal homomorphism out of a fusion is determined on the images of the fused defects. So two
isomorphisms of defects have exactly one fusion, and a homomorphism out of a fusion of three defects
is determined on the images of the three.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fusedHom`: the fusion of two isomorphisms of defects.
* `FieldTheoryResults.ConformalNets.hom_ext_tripleFusion`: homomorphisms out of a fusion of three defects.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B C N : Net}

/-- Isomorphisms of defects with the same components are equal. -/
theorem defectIso_ext {D E : BicolouredNet A B} {α β : DefectIso D E}
    (h : ∀ I, α.hom I = β.hom I) : α = β := by
  obtain ⟨f, _, _, _, _⟩ := α
  obtain ⟨g, _, _, _, _⟩ := β
  obtain rfl : f = g := funext h
  rfl

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}

/-- **Two isomorphisms of defects over identities of conformal nets have exactly one fusion.** -/
theorem exists_fusedHom (hB : B.IsConformal) {D' : BicolouredNet A B} {E' : BicolouredNet B C}
    {F₀ : BicolouredNet A C} (φ : BicolouredNet.Fusion D E F)
    (φ' : BicolouredNet.Fusion D' E' F₀) (δ : DefectIso D D')
    (ε : DefectIso E E') :
    ∃ κ : DefectIso F F₀,
      (∀ I, (∀ x, κ.hom I (φ.left I x) = φ'.left I (δ.hom I.leftPart x)) ∧
        ∀ y, κ.hom I (φ.right I y) = φ'.right I (ε.hom I.rightPart y)) ∧
      ∀ κ' : DefectIso F F₀,
        (∀ I, (∀ x, κ'.hom I (φ.left I x) = φ'.left I (δ.hom I.leftPart x)) ∧
          ∀ y, κ'.hom I (φ.right I y) = φ'.right I (ε.hom I.rightPart y)) → κ' = κ := by
  obtain ⟨κ, hl, hr⟩ := φ.exists_iso hB (φ'.congr δ ε (DefectIso.refl _))
  exact ⟨κ, fun I => ⟨hl I, hr I⟩, fun κ' h => defectIso_ext fun I => φ.hom_ext
    (fun x => ((h I).1 x).trans (hl I x).symm) fun y => ((h I).2 y).trans (hr I y).symm⟩

/-- Two normal homomorphisms out of a fusion of three defects are equal if they agree on the images
of the three. -/
theorem hom_ext_tripleFusion {G : BicolouredNet C N} {P : BicolouredNet A N}
    (φ : BicolouredNet.Fusion D E F) (a : BicolouredNet.Fusion F G P) {I : BiInterval}
    {M : VonNeumannAlgCat.{0}} {g g' : NormalStarAlgHom (P.alg I).alg M.alg}
    (hx : ∀ x, g (a.left I (φ.left I.leftPart x)) = g' (a.left I (φ.left I.leftPart x)))
    (hy : ∀ y, g (a.left I (φ.right I.leftPart y)) = g' (a.left I (φ.right I.leftPart y)))
    (hz : ∀ z, g (a.right I z) = g' (a.right I z)) : g = g' :=
  a.hom_ext (fun w => congrArg (fun k : NormalStarAlgHom (F.alg I.leftPart).alg M.alg => k w)
    (φ.hom_ext (g := g.comp (a.left I)) (g' := g'.comp (a.left I)) hx hy)) hz

end FieldTheoryResults.ConformalNets
