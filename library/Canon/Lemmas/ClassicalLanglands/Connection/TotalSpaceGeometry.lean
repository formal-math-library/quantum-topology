import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-!
# The total space of a smooth family over an abelian variety

A smooth irreducible scheme over an algebraically closed field is smooth of relative dimension
its dimension. So the total space of a smooth morphism of relative dimension `n` with
geometrically irreducible fibres over an abelian variety of dimension `m` is connected and smooth
of relative dimension `n + m`.

## Main results

* `AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq`: the relative dimension.
* `ClassicalLanglands.connectedSpace_and_smoothOfRelativeDimension_total`: the total space.
-/

universe u

open CategoryTheory TopologicalSpace RingHom

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A smooth irreducible scheme of dimension `m` over an algebraically closed field is smooth of
relative dimension `m`. -/
theorem smoothOfRelativeDimension_of_topologicalKrullDim_eq {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] [IrreducibleSpace X] {m : ℕ}
    (hm : topologicalKrullDim X = m) : SmoothOfRelativeDimension m f where
  exists_isStandardSmoothOfRelativeDimension x := by
    obtain ⟨U, hU, V, hV, hx, e, hf⟩ := (Smooth.iff_forall_exists_isStandardSmooth f).1 ‹_› x
    refine ⟨U, hU, V, hV, hx, e, ?_⟩
    algebraize [(f.appLE U V e).hom]
    obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := Γ(Spec (CommRingCat.of k), U))
      (S := Γ(X, V))
    have hn : IsStandardSmoothOfRelativeDimension P.dimension (f.appLE U V e).hom :=
      P.isStandardSmoothOfRelativeDimension rfl
    suffices P.dimension = m by rwa [this] at hn
    have htop : U = ⊤ := top_le_iff.1 fun y _ ↦ by
      rw [Subsingleton.elim y (f x)]
      exact e hx
    subst htop
    let E : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    let ψ : k →+* Γ(X, V) := (f.appLE ⊤ V e).hom.comp E.toRingHom
    have hψ : ψ.IsStandardSmoothOfRelativeDimension P.dimension :=
      isStandardSmoothOfRelativeDimension_respectsIso.right _ E hn
    let : Algebra k Γ(X, V) := ψ.toAlgebra
    have : Algebra.IsStandardSmoothOfRelativeDimension P.dimension k Γ(X, V) := hψ
    have : Nonempty V := ⟨⟨x, hx⟩⟩
    have hV' : topologicalKrullDim V = P.dimension :=
      hV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
        ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, V)).trans
          (Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension k P.dimension))
    have hle := topologicalKrullDim_le_inter_of_isOpen f isClosed_univ
      (IrreducibleSpace.isIrreducible_univ X) V.2 ⟨x, trivial, hx⟩
    rw [Set.univ_inter,
      (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq] at hle
    have heq : topologicalKrullDim V = topologicalKrullDim X :=
      le_antisymm Topology.IsInducing.subtypeVal.topologicalKrullDim_le hle
    rw [hV', hm] at heq
    exact_mod_cast heq

end AlgebraicGeometry

namespace ClassicalLanglands

open AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {B S : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [IsAbelianVariety B]

/-- The total space of a smooth morphism of relative dimension `n` with geometrically irreducible
fibres over an abelian variety of dimension `m` is connected and smooth of relative dimension
`n + m`. -/
theorem connectedSpace_and_smoothOfRelativeDimension_total (π : S ⟶ B) {n m : ℕ}
    [SmoothOfRelativeDimension n π.left] [GeometricallyIrreducible π.left]
    (hm : topologicalKrullDim B.left = m) :
    ConnectedSpace S.left ∧ SmoothOfRelativeDimension (n + m) S.hom := by
  have := IsAbelianVariety.smooth B
  have := IsAbelianVariety.isIntegral B
  have := smoothOfRelativeDimension_of_topologicalKrullDim_eq B.hom hm
  have := SmoothOfRelativeDimension.smooth n π.left
  have : IrreducibleSpace S.left :=
    GeometricallyIrreducible.irreducibleSpace π.left π.left.isOpenMap
  exact ⟨inferInstance, Over.w π ▸ smoothOfRelativeDimension_comp n m π.left B.hom⟩

end ClassicalLanglands
