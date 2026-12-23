/-
Manifolds cut by tori into Seifert fibred pieces.
-/
import Canon.Bridge.Proofs.Manifold3.GraphFilling.Pieces
import Canon.Bridge.Proofs.Manifold3.GraphFilling.SmallSides

/-!
# Graph pieces along tori

A closed orientable irreducible 3-manifold with infinite torsion-free group and no thin cover by
sets with null-homotopic inclusions that is cut by disjoint collared tori into Seifert fibred
pieces is Seifert fibred or has a collared torus injective on fundamental groups.

Route: otherwise some piece has small outer sides. It is then filled, and the filling is Seifert
fibred.

## Main results

* `Manifold3.GraphFilling.nonempty_seifertFibration_or_exists_injective_torus`
-/

noncomputable section

open Set Function Topology
open scoped Manifold

namespace Manifold3.GraphFilling

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) 1 X]

/-- **Graph pieces along tori.** A manifold without torsion and without thin covers by sets with
null-homotopic inclusions, cut by disjoint collared tori into Seifert fibred pieces, is Seifert
fibred or has a collared torus injective on fundamental groups. -/
theorem nonempty_seifertFibration_or_exists_injective_torus
    (hor : Manifold.IsOrientableB (𝓡 3) X) (hirr : IsIrreducible X)
    (x₀ : X) [Infinite (FundamentalGroup X x₀)]
    (htf : ∀ (y : X) (g : FundamentalGroup X y), IsOfFinOrder g → g = 1)
    (hthin : ∀ (n : ℕ) (U : Fin n → Set X), (∀ a, IsOpen (U a)) → (∀ x, ∃ a, x ∈ U a) →
      (∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅) →
      (∀ a, (⟨Subtype.val, continuous_subtype_val⟩ : C(U a, X)).Nullhomotopic) → False)
    {ι : Type*} [Finite ι] {e : ι → Canon.Torus × ℝ → X} (he : ∀ i, IsOpenEmbedding (e i))
    (hdis : Pairwise (Disjoint on fun i => range (e i)))
    (hpieces : ∀ y ∈ (⋃ i, e i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ, ∀ C : Set X,
      C = connectedComponentIn (⋃ i, e i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y →
      Nonempty (SeifertFibration C)) :
    Nonempty (SeifertFibration X) ∨ ∃ c : Canon.Torus × ℝ → X, ∃ hc : IsOpenEmbedding c,
      Injective (FundamentalGroup.map
        (⟨fun x => c (x, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, X)) (1, 1)) := by
  refine or_iff_not_imp_right.2 fun hnt => ?_
  push Not at hnt
  obtain ⟨y, hy, C, hCeq, hC, J, e', he', hside, hdis', hfr, hsmall⟩ :=
    exists_piece_of_small_sides hirr x₀ hnt he hdis
  have hCc : IsPreconnected C := hCeq ▸ isPreconnected_connectedComponentIn
  obtain ⟨S⟩ := hpieces y hy C hCeq
  exact nonempty_seifertFibration_of_small_sides hor hirr hnt htf hthin hC hCc
    ⟨y, hCeq ▸ mem_connectedComponentIn hy⟩ S he' hside hdis' hfr hsmall

end Manifold3.GraphFilling
