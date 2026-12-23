/-
The skein class of a link acts as the cylinder with that link in it.
-/
import Canon.Export.TQFT.CylinderGluing

/-!
# The representation of the skein algebra and the operators of link cylinders
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Export

open WRT

/-- **The skein action agrees with link cylinders.**  Let `F` be a closed oriented surface with a
partition into open pieces and Heegaard splittings along them.  Exactly one algebra homomorphism
`ρ`, the representation of the skein algebra, sends the class of each framed link to the operator
made of the skein operators of its parts.  For it, the class of a framed link `L` acts as the map
given by gluing the cylinder that contains `L` to the handlebodies, and this is the only linear
map given by that gluing.

Catalogue: qt-thm-w-export-istqftoperator-bhmvrepresentation
Convention: the surface is closed, as the state space needs; its space is `Export.surfaceStateSpace` of splittings along the pieces, defined for every commutative ring and unit `A`, so no condition on the order of `A` is kept; the cylinder is `F × ℝ`, glued by the collars. -/
theorem isTQFTOperator_bhmvRepresentation
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
    (oF : Manifold.Orientation (𝓡 2) F) {R : Type*} [CommRing R] (A : Rˣ)
    {m : ℕ} (U : Fin m → TopologicalSpace.Opens F)
    (oU : ∀ i, Manifold.Orientation (𝓡 2) (U i)) (g : Fin m → ℕ)
    (hU : ∀ x : F, ∃! i, x ∈ U i) (hoU : ∀ i, (oU i).Preserves oF Subtype.val)
    (s : ∀ i, HeegaardSplitting (oU i) (g i)) :
    (∃! ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) R A →ₐ[R]
        Module.End R (surfaceStateSpace s R A),
      ∀ L, IsCylinderOperator oF s L
        (ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A L))) ∧
    ∀ ρ : Skein.SkeinModule (Skein.thickenedOrientation oF) R A →ₐ[R]
        Module.End R (surfaceStateSpace s R A),
      (∀ L, IsCylinderOperator oF s L
        (ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A L))) →
      ∀ (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
        (T : Module.End R (surfaceStateSpace s R A)),
        IsCylinderGluingOperator oF s L T ↔
          T = ρ (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A L) := sorry

end Export

end
