import Canon.DGGPR.StateSpace.BichromeGraph
import Canon.DGGPR.StateSpace.Proofs.Surgery.Loops
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.Lemmas.DGGPR.Bichrome.RedLinks
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.RecolourGraph
import Canon.Lyubashenko.Proofs.Bichrome.PresentationInvariance

/-!
# Surgery presentations of bichrome graphs have one normalised value

The red edges of a bichrome graph get one label. A value of graphs in space that obeys the laws of
red loops then has one normalised value on the presentations of a bichrome graph in a closed
manifold.

## Main results

* `CGP.IsSurgeryPresentation.normalised_eq`
* `DGGPR.IsRenormalizedValueAt.eq_of_redLaws`: **a bichrome graph in a closed manifold has at most
  one value**.
-/

open CategoryTheory MonoidalCategory Set Function Metric
open Canon.Skein.RibbonLevel (ClosedGraph)
open scoped Manifold ContDiff

noncomputable section

universe w x v u

section General

open Lyubashenko RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {M : Type x} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {T : InManifold C o}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}
  {n' : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {Tb' : Knot.Tube L'} {φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G' : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ' : Fin n' → Fin G'.graph.ribbons}
  {k : Type w} [Field k] {Z : ClosedGraph C → k} {ρ : C} {Adm : ClosedGraph C → Prop} {dp dm D : k}

/-- **Two presentations of one graph have one normalised value**, when the components of both links
have the colour `ρ` and graphs are of the given kind together with those with further loops. -/
theorem CGP.IsSurgeryPresentation.normalised_eq [T2Space M] [CompactSpace M] [Nonempty M]
    (hZ : Canon.RibbonValue.RedLaws Z ρ Adm dp dm) (hD : D ^ 2 = dp * dm)
    (hAdm : ∀ (G : ClosedGraph C) (L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hd : Disjoint L.image G.1.image),
      Adm (Canon.RibbonValue.withLoops G L (fun _ => ρ) hd) → Adm G)
    (h : CGP.IsSurgeryPresentation Tb φ G κ T) (h' : CGP.IsSurgeryPresentation Tb' φ' G' κ' T)
    (hκ : ∀ j, G.colouring.ribbon (κ j) = ρ) (hκ' : ∀ j, G'.colouring.ribbon (κ' j) = ρ)
    (RG : G.Realisation) (RG' : G'.Realisation) (hA : Adm RG.spaceGraph)
    (hA' : Adm RG'.spaceGraph) :
    D ^ (-1 - (n : ℤ)) * (D / dm) ^ (-((L.linkingMatrix fun j =>
        (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature) *
        Z RG.spaceGraph =
      D ^ (-1 - (n' : ℤ)) * (D / dm) ^ (-((L'.linkingMatrix fun j =>
        (Tb'.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature) *
        Z RG'.spaceGraph := by
  obtain ⟨R⟩ := h.rest.exists_realisation
  obtain ⟨R'⟩ := h'.rest.exists_realisation
  have e := h.isIsotopic_withLoops R RG hκ
  rw [hZ.value_congr e hA, hZ.value_congr (h'.isIsotopic_withLoops R' RG' hκ') hA']
  exact normalisedValue_eq_of_isPairDiffeomorphism (f := Diffeomorph.refl (𝓡 3) M ∞) hZ hD
    ⟨fun p => Manifold.Orientation.preservesAt_id o p, T.carries_id⟩ h h' R R'
    (hAdm _ _ _ (hZ.adm_congr e hA))

end General

namespace DGGPR

open RibbonGraphB BichromeColour Lyubashenko
open DefectTQFT.RT.Recolour (isSurgeryPresentation)
open LatticeConjectures.Skein (figure_mapGraph)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {M : Type x} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {T : InManifold (BichromeColour C) o}

/-- **A bichrome graph in a closed manifold has at most one value**, when the values of bichrome
graphs in space, with one new label on the red edges, are those of a function that obeys the laws
of red loops. -/
theorem IsRenormalizedValueAt.eq_of_redLaws [T2Space M] [CompactSpace M] [Nonempty M]
    (H : ∀ S : Set C, S.Finite → ∃ ρ ∉ S, ∃ (Z : ClosedGraph C → k) (Adm : ClosedGraph C → Prop),
      (∀ dp dm, IsStabilizationPair k θ i Λ dp dm → Canon.RibbonValue.RedLaws Z ρ Adm dp dm) ∧
      (∀ (G : ClosedGraph C) (L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hd : Disjoint L.image G.1.image),
        Adm (Canon.RibbonValue.withLoops G L (fun _ => ρ) hd) → Adm G) ∧
      ∀ (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty) (V : C) (x : k),
        IsGraphValueAt k θ hF Λ t G V x → (∀ r, G.colouring.ribbon r ≠ blue ρ) →
        ∀ R : (allLabelled G ρ).Realisation, Adm R.spaceGraph ∧ Z R.spaceGraph = x)
    {V V' : C} {z z' : k} (hz : IsRenormalizedValueAt k θ hF Λ t D δ T V z)
    (hz' : IsRenormalizedValueAt k θ hF Λ t D δ T V' z') : z = z' := by
  obtain ⟨⟨dp, dm, hs, hD, rfl⟩, n, L, Tb, φ, G, κ, x, h, hκ, hx, rfl⟩ := hz
  obtain ⟨-, n', L', Tb', φ', G', κ', x', h', hκ', hx', rfl⟩ := hz'
  have hfin : ∀ G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty,
      {W | ∃ r, G.colouring.ribbon r = blue W}.Finite := fun G =>
    (finite_range fun r => (G.colouring.ribbon r).obj ⟨𝟙_ C⟩).subset fun W ⟨r, hr⟩ =>
      ⟨r, congrArg (fun c : BichromeColour C => c.obj ⟨𝟙_ C⟩) hr⟩
  obtain ⟨ρ, hρ, Z, Adm, hZ, hAdm, hval⟩ := H _ ((hfin G).union (hfin G'))
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists] at hρ
  obtain ⟨hG, hG'⟩ := hρ
  have hρ := isStrictOnObjects_evaluation ρ
  obtain ⟨R⟩ := (allLabelled G ρ).exists_realisation
  obtain ⟨R'⟩ := (allLabelled G' ρ).exists_realisation
  obtain ⟨hA, rfl⟩ := hval G V x hx hG R
  obtain ⟨hA', rfl⟩ := hval G' V' x' hx' hG' R'
  exact CGP.IsSurgeryPresentation.normalised_eq (hZ dp dm hs) hD hAdm
    (isSurgeryPresentation hρ h (figure_mapGraph hρ T))
    (isSurgeryPresentation hρ h' (figure_mapGraph hρ T))
    (fun j => congrArg (fun c : BichromeColour C => c.obj ⟨ρ⟩) (hκ j))
    (fun j => congrArg (fun c : BichromeColour C => c.obj ⟨ρ⟩) (hκ' j)) R R' hA hA'

end DGGPR

end
