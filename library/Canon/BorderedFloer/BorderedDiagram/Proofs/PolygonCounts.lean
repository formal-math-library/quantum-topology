/-
The polygons of a nice bordered diagram count its holomorphic curves.
-/
import Canon.Lemmas.BorderedFloer.PolygonCount.Proofs.StructureMatrix
import Canon.Lemmas.BorderedFloer.RigidPolygons.Proofs.Counts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Proofs.Rectangles

/-!
# Polygons and holomorphic curves

The structure matrix of a code read off a nice diagram with torus boundary is the part over the
torus algebra of the type D structure of the diagram, which counts holomorphic curves.

## Main results

* `BorderedFloer.exists_equiv_algebraPart_typeDCoefficient`: the two agree.
-/

open Set BorderedFloer.TorusPart FloerTheory.BorderedUniqueness
open BorderedFloer.AnalyticDiagramTest (torusCircle)

namespace BorderedFloer

/-- **The polygons of a nice diagram count its holomorphic curves.**  For a nice diagram with torus
boundary, a code read off it and any admissible almost complex structure, the coefficients of the
type D structure that counts holomorphic curves, read in the torus algebra, are the entries of
the structure matrix of the code. -/
theorem exists_equiv_algebraPart_typeDCoefficient {H : AnalyticBorderedDiagram torusCircle}
    {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ)
    (hN : IsNiceBorderedDiagram univ H.alpha (upperCircles H) γ) {m : ℕ} {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
    {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)}
    (hc : IsBorderedCode univ H.alpha (upperCircles H) γ p₀ edge low up P) :
    ∃ e : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} ≃ H.Generator,
      (∀ x, partIdem (H.occupied (e x))ᶜ = generatorIdem low x.1) ∧
        ∀ J ∈ H.admissibleStructures, ∀ x y,
          algebraPart (H.typeDCoefficient J (e x) (e y)) = typeDMatrix p₀ edge low up P x y := by
  have hnice := isNiceBordered_of_isNiceBorderedDiagram hγ hN
  obtain ⟨pt, c, w, h⟩ := hc
  obtain ⟨_, _, hd⟩ := FurtherTheory.BorderedCode.exists_isBorderedDiagram H hγ
  obtain ⟨e, he, hcount⟩ := RigidPolygons.exists_equiv_labelCount hγ h hnice
  have key : ∀ i : ZMod 2, partIdem ({if i = 0 then 0 else 1}ᶜ : Finset (Fin 2)) = i := by decide
  exact ⟨e, fun x => by rw [(he x).2]; exact key _, fun J hJ x y =>
    PolygonCount.algebraPart_typeDCoefficient hnice hJ
      (CodeGluing.isLoopCode_of_isBorderedCodeAt h hd (RigidPolygons.hasSmallFaces hγ h hnice)) x y
      (he x).2 (he y).2 (hcount x y).1 (hcount x y).2⟩

end BorderedFloer
