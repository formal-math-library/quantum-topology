/-
The invariance and pairing statements from invariance for diagrams of one manifold.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.Representatives
import Canon.Lemmas.BorderedFloer.Boundedness.Modules
import Canon.Lemmas.BorderedFloer.Transport.Proofs.Equivalence
import Canon.Lemmas.BorderedFloer.Twist.Invariance

/-!
# Invariance reduced to diagrams of one manifold

Equivalent bordered manifolds have the same diagrams, so invariance for equivalent manifolds
follows from invariance for the diagrams of one manifold.  The relation “the modules are
equivalent for generic structures” is transitive, and symmetric between diagrams whose modules do
not depend on the generic structure, so it suffices to prove it for single moves.  The pairing
theorem then needs one bounded pair.

## Main results

* `BorderedFloer.typeA_generic_trans`, `BorderedFloer.typeA_generic_symm`: composing moves.
* `BorderedFloer.typeA_invariance_of_typeAInvariant`: equivalent manifolds from one manifold.
* `BorderedFloer.typeDInvariant_of_typeAInvariant`: the type D invariant.
* `BorderedFloer.pairing_of_representatives`: the clauses of the pairing theorem from one pair.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BorderedFloer

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The type A modules of the two diagrams are homotopy equivalent for generic structures. -/
def TypeAGenericEquivalent (H H' : AnalyticBorderedDiagram Z) : Prop :=
  H.HoldsForGenericStructure fun J => H'.HoldsForGenericStructure fun J' =>
    ∀ M M', H.IsTypeAModule J M → H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M'

/-- **Moves compose.** -/
theorem typeA_generic_trans {H H' H'' : AnalyticBorderedDiagram Z}
    (h : TypeAGenericEquivalent H H')
    (hA : H'.HoldsForGenericStructure fun J' => ∃ M', H'.IsTypeAModule J' M')
    (h' : TypeAGenericEquivalent H' H'') : TypeAGenericEquivalent H H'' := fun V h₁ h₂ h₃ =>
  let ⟨G, hG, hGd, hP⟩ := h V h₁ h₂ h₃
  ⟨G, hG, hGd, fun J hJ =>
    let ⟨_, _, _, _, _, _, ⟨he, ⟨M', hM'⟩, he'⟩⟩ := exists_of_holdsForGenericStructure H'
      (holdsForGenericStructure_and H' (hP J hJ) (holdsForGenericStructure_and H' hA h'))
    fun V' h₁' h₂' h₃' =>
      let ⟨G'', hG'', hG''d, hP''⟩ := he' V' h₁' h₂' h₃'
      ⟨G'', hG'', hG''d, fun J'' hJ'' M M'' hM hM'' =>
        (he M M' hM hM').trans (hP'' J'' hJ'' M' M'' hM' hM'')⟩⟩

/-- **Moves reverse**, between diagrams whose modules do not depend on the generic structure. -/
theorem typeA_generic_symm {H H' : AnalyticBorderedDiagram Z}
    (h : TypeAGenericEquivalent H H') (hs : TypeAGenericEquivalent H H)
    (hs' : TypeAGenericEquivalent H' H')
    (hA : H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M)
    (hA' : H'.HoldsForGenericStructure fun J' => ∃ M', H'.IsTypeAModule J' M') :
    TypeAGenericEquivalent H' H := by
  obtain ⟨-, -, -, -, J₀, -, hJ₀, hs₀, M₀, hM₀⟩ := exists_of_holdsForGenericStructure H
    (holdsForGenericStructure_and H h (holdsForGenericStructure_and H hs hA))
  intro V' h₁' h₂' h₃'
  obtain ⟨G', hG', hG'd, hP'⟩ := hs' V' h₁' h₂' h₃'
  refine ⟨G', hG', hG'd, fun J' hJ' => ?_⟩
  obtain ⟨-, -, -, -, J'', -, he, he', M'', hM''⟩ := exists_of_holdsForGenericStructure H'
    (holdsForGenericStructure_and H' hJ₀ (holdsForGenericStructure_and H' (hP' J' hJ') hA'))
  intro V h₁ h₂ h₃
  obtain ⟨G, hG, hGd, hP⟩ := hs₀ V h₁ h₂ h₃
  exact ⟨G, hG, hGd, fun J hJ M' M hM' hM =>
    ((he' M' M'' hM' hM'').trans (he M₀ M'' hM₀ hM'').symm).trans (hP J hJ M₀ M hM₀ hM)⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
  [IsManifold (𝓡∂ 3) ∞ Y'] {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : Z.Surface → Y'}

/-- Equivalence of bordered manifolds is symmetric. -/
theorem IsBorderedEquivalent.symm (e : IsBorderedEquivalent o φ o' φ')
    (hY : IsBorderedManifold Z o φ) (hY' : IsBorderedManifold Z o' φ') :
    IsBorderedEquivalent o' φ' o φ := by
  obtain ⟨h, hp, hh⟩ := e
  refine ⟨h.symm, hp.symm_of_isInteriorPoint fun y hy => ?_,
    fun x => by rw [← hh x, h.symm_apply_apply]⟩
  by_contra hb
  rw [← (𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint] at hb
  obtain ⟨x, hx⟩ : h.symm y ∈ Set.range φ := hY.isEmbedding_boundary.2 ▸ hb
  refine ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint y).1 ?_ hy
  have : y = φ' x := by rw [← hh x, hx, h.apply_symm_apply]
  have hmem : y ∈ (𝓡∂ 3).boundary Y' := hY'.isEmbedding_boundary.2 ▸ ⟨x, this.symm⟩
  exact hmem

/-- **Invariance for equivalent manifolds from invariance for one.** -/
theorem typeA_invariance_of_typeAInvariant (hY : IsBorderedManifold Z o φ)
    (hinv : TypeAInvariant o φ) (e : IsBorderedEquivalent o φ o' φ')
    (H H' : AnalyticBorderedDiagram Z) (hH : H.Represents o φ) (hp : H.IsProvinciallyAdmissible)
    (hH' : H'.Represents o' φ') (hp' : H'.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J => H'.HoldsForGenericStructure fun J' =>
      ∀ M M', H.IsTypeAModule J M → H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M' :=
  hinv H H' hH hp (hH'.of_isBorderedEquivalent (e.symm hY hH'.1) hY) hp'

/-- **The type D invariant from the type A invariant.** -/
theorem typeDInvariant_of_typeAInvariant (hinv : TypeAInvariant o φ)
    (hA : ∀ H : AnalyticBorderedDiagram Z, H.Represents o φ → H.IsProvinciallyAdmissible →
      H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M) :
    TypeDInvariant o φ := fun H H' hH hp hH' hp' =>
  typeD_invariance_of_generic (hA H hH hp) (hA H' hH' hp') (hinv H H' hH hp hH' hp')

variable {W : PointedMatchedCircle k} {Y₁ : Type*} [TopologicalSpace Y₁] [T2Space Y₁]
  [ChartedSpace (EuclideanHalfSpace 3) Y₁] [IsManifold (𝓡∂ 3) ∞ Y₁]
  {o₁ : Manifold.Orientation (𝓡∂ 3) Y₁} {φ₁ : W.reverse.Surface → Y₁} {Y₂ : Type*}
  [TopologicalSpace Y₂] [T2Space Y₂] [ChartedSpace (EuclideanHalfSpace 3) Y₂]
  [IsManifold (𝓡∂ 3) ∞ Y₂] {o₂ : Manifold.Orientation (𝓡∂ 3) Y₂} {φ₂ : W.Surface → Y₂}

/-- **The clauses of the pairing theorem from one pair.** -/
theorem pairing_of_representatives {H₁ : AnalyticBorderedDiagram W.reverse}
    {H₂ : AnalyticBorderedDiagram W} (hr₁ : H₁.Represents o₁ φ₁) (ha₁ : H₁.IsAdmissible)
    (hr₂ : H₂.Represents o₂ φ₂) (ha₂ : H₂.IsAdmissible)
    (hA₁ : H₁.HoldsForGenericStructure fun J => ∃ M, H₁.IsTypeAModule J M)
    (hA₂ : H₂.HoldsForGenericStructure fun J => ∃ M, H₂.IsTypeAModule J M) :
    (∃ H : AnalyticBorderedDiagram W.reverse, H.Represents o₁ φ₁ ∧ H.IsAdmissible ∧
        H.HoldsForGenericStructure fun J =>
          ∃ M : AInfinityModule (borderedDGA W.reverse), H.IsTypeAModule J M ∧ M.IsBounded) ∧
      ∃ H : AnalyticBorderedDiagram W, H.Represents o₂ φ₂ ∧ H.IsAdmissible ∧
        H.HoldsForGenericStructure fun J =>
          ∃ N : TypeDStructure (borderedDGA W.reverse), H.IsTypeDStructure J N ∧ N.IsBounded :=
  ⟨⟨H₁, hr₁, ha₁, Boundedness.holdsForGenericStructure_bounded_typeA ha₁ hA₁⟩,
    H₂, hr₂, ha₂,
      Boundedness.holdsForGenericStructure_bounded_typeD ha₂ (exists_typeD_of_generic hA₂)⟩

end BorderedFloer
