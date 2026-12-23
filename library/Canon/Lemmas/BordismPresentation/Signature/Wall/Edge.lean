/-
Extending the one-cocycles of the seam over the outer boundary of a half.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Seam
import Canon.Lemmas.BordismPresentation.Signature.Wall.Vanishing

/-!
# The edge of a piece gluing

In a piece gluing the intersection of two thickened halves and of the boundary deforms into the
edge of the piece.  A one-cocycle of the intersection of the halves restricts to the edge as a
cocycle of the piece, so, when every such cocycle has on the cycles of the edge the values of a
cocycle of the boundary of the first half outside the piece, the cocycle has on the cycles of the
intersection with the boundary the values of a cocycle of the boundary of the first half.

## Main results

* `BordismPresentation.SignatureLayer.exists_extension_of_isCarriedBy`.
* `BordismB.IsPieceGluing.exists_extension_of_periods`,
  `BordismB.IsPieceGluing.exists_extension`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology Topology BordismB
open BordismPresentation.Signature
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {X D C : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace C]

/-- A cochain on a space extends over a set which carries it, as far as the cycles of a smaller
set with periods on the edge see, when a cocycle of the space has its values on the edge. -/
theorem exists_extension_of_isCarriedBy {T T' : Set X} {η : C(D, X)} {edge : C(D, C)}
    (hT : IsCarriedBy T η edge) (hT' : T' ⊆ T)
    (hret : ∀ c ∈ singularChainsIn X T' 1, singularChainBoundary X 1 c = 0 →
      ∃ d : singularChain D 1, singularChainBoundary D 1 d = 0 ∧
        ∀ φ : singularCochain X ℝ 1, IsVanishingOn (singularCoboundary ℝ X ℝ 1 φ) T' →
          Finsupp.linearCombination ℤ φ c = Finsupp.linearCombination ℤ φ
            (singularChainPush 1 η d))
    {γ : singularCochain X ℝ 1} (hγ : IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ) T')
    {x : singularCochain C ℝ 1} (hx : singularCoboundary ℝ C ℝ 1 x = 0)
    (hxγ : ∀ d : singularChain D 1, singularChainBoundary D 1 d = 0 →
      Finsupp.linearCombination ℤ x (singularChainPush 1 edge d) =
        Finsupp.linearCombination ℤ γ (singularChainPush 1 η d)) :
    ∃ γ' : singularCochain X ℝ 1, IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ') T ∧
      ∀ c ∈ singularChainsIn X T' 1, singularChainBoundary X 1 c = 0 →
        Finsupp.linearCombination ℤ γ' c = Finsupp.linearCombination ℤ γ c := by
  obtain ⟨γ', hγ', hγ'x⟩ := hT.exists_mem_closedCochains hx
  refine ⟨γ', hγ', fun c hc hc0 => ?_⟩
  obtain ⟨d, hd, hper⟩ := hret c hc hc0
  rw [hper γ hγ, hper γ' (IsVanishingOn.mono hγ' hT'), ← hxγ d hd,
    ← linearCombination_singularCochainMap_eq (R := ℝ), hγ'x,
    linearCombination_singularCochainMap_eq (R := ℝ)]

end BordismPresentation.SignatureLayer

namespace BordismB.IsPieceGluing

open BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {q : Manifold.Orientation I Q}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {W : Bounding I P o} {Y : Bounding I P' o'} {Z : Bounding I Q q} {e : F → P} {e' : F → P'}
  {j : W.carrier → Z.carrier} {j' : Y.carrier → Z.carrier}
  {A B : Set Z.carrier} {h : C(unitInterval × A, A)} {h' : C(unitInterval × B, B)}

/-- **A cocycle of the seam extends over the boundary of the first half** when on the cycles
of the edge it has the values of a cocycle of the outside of the piece. -/
theorem exists_extension_of_periods
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e)
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hB : IsThickening (range j') (range j) (((𝓡∂ 1).prod I).boundary Z.carrier) B h')
    (hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ))
    {γ : singularCochain Z.carrier ℝ 1}
    (hγ : IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ 1 γ) (A ∩ B))
    (η : C(↥(J.boundary F), Z.carrier))
    (hη₀ : ∀ y : ↥(J.boundary F), η y = j (W.collar (Manifold.halfLineMk 0, e y)))
    {x : singularCochain ↥(closure (range e)ᶜ) ℝ 1}
    (hx : singularCoboundary ℝ ↥(closure (range e)ᶜ) ℝ 1 x = 0)
    (hxγ : ∀ d : singularChain ↥(J.boundary F) 1, singularChainBoundary _ 1 d = 0 →
      Finsupp.linearCombination ℤ x (singularChainPush 1
        ⟨hedge.restrict, he.1.continuous.restrict hedge⟩ d) =
        Finsupp.linearCombination ℤ γ (singularChainPush 1 η d)) :
    ∃ γ' : singularCochain Z.carrier ℝ 1,
      IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ 1 γ')
          (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A) ∧
      ∀ c ∈ singularChainsIn Z.carrier (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A ∩ B) 1,
        singularChainBoundary Z.carrier 1 c = 0 →
          Finsupp.linearCombination ℤ γ' c = Finsupp.linearCombination ℤ γ c := by
  exact exists_extension_of_isCarriedBy (hj.isCarriedBy_outside he hA hedge η hη₀)
    inter_subset_left (fun _ hc hc0 => hj.exists_cycle_edge he hA hB η hη₀ hc hc0)
    (hγ.mono fun y hy => ⟨hy.1.2, hy.2⟩) hx hxγ

/-- **A cocycle of the seam extends over the boundary of the first half** when each cocycle of
the piece has, on the cycles of the edge, the values of a cocycle of the outside of the piece. -/
theorem exists_extension
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e)
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hB : IsThickening (range j') (range j) (((𝓡∂ 1).prod I).boundary Z.carrier) B h')
    (hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ))
    (hle : ∀ γ : singularCochain F ℝ 1, singularCoboundary ℝ F ℝ 1 γ = 0 →
      ∃ x : singularCochain ↥(closure (range e)ᶜ) ℝ 1,
        singularCoboundary ℝ ↥(closure (range e)ᶜ) ℝ 1 x = 0 ∧
        ∀ d : singularChain ↥(J.boundary F) 1, singularChainBoundary _ 1 d = 0 →
          Finsupp.linearCombination ℤ x (singularChainPush 1
            ⟨hedge.restrict, he.1.continuous.restrict hedge⟩ d) =
            Finsupp.linearCombination ℤ γ
              (singularChainPush 1 ((ContinuousMap.id F).restrict (J.boundary F)) d))
    {γ : singularCochain Z.carrier ℝ 1}
    (hγ : IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ 1 γ) (A ∩ B)) :
    ∃ γ' : singularCochain Z.carrier ℝ 1,
      IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ 1 γ')
          (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A) ∧
      ∀ c ∈ singularChainsIn Z.carrier (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A ∩ B) 1,
        singularChainBoundary Z.carrier 1 c = 0 →
          Finsupp.linearCombination ℤ γ' c = Finsupp.linearCombination ℤ γ c := by
  let θ : C(F, Z.carrier) :=
    ⟨fun y => j (W.collar (Manifold.halfLineMk 0, e y)), hj.1.1.comp
      (W.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk he.1.continuous))⟩
  have hθAB : ∀ y, θ y ∈ A ∩ B := fun y =>
    have h := hj.range_inter_range.ge ⟨y, rfl⟩
    ⟨hA.subset h.1, hB.subset h.2⟩
  obtain ⟨x, hx, hxγ⟩ := hle (singularCochainMap ℝ ℝ 1 θ γ) (by
    rw [← singularCochainMap_singularCoboundary]
    exact isVanishingOn_univ_iff.1 ((hγ.singularCochainMap ℝ θ).mono fun y _ => hθAB y))
  refine hj.exists_extension_of_periods he hA hB hedge hγ
    (θ.comp ((ContinuousMap.id F).restrict (J.boundary F))) (fun _ => rfl) hx fun d hd =>
    (hxγ d hd).trans ?_
  rw [linearCombination_singularCochainMap_eq (R := ℝ), ← singularChainPush_comp]

end BordismB.IsPieceGluing
