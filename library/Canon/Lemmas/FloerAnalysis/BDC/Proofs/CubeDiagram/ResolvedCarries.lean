/-
A code with resolved strips carries the resolutions of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CoverCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedCircle
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedStages

/-!
# A code that carries the resolutions

A nice admissible code on one surface has a strip with a crosscut at every crossing of a diagram.
For each resolution the circles changed by the crosscuts are, by embeddings of the surface,
Heegaard diagrams of the double covers of the links of the resolved diagram.  Then the code
carries the resolutions.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.2.

## Main results

* `FloerAnalysis.BDC.carriesResolutions_of_isResolution`: the code carries the resolutions.
-/

noncomputable section

open Set Function Metric Manifold3 Diagram HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode)

/-- **The code carries the resolutions**, when the circles changed by the crosscuts of its strips
are diagrams of the double covers. -/
theorem carriesResolutions_of_isResolution {E : PD} [Nonempty E.Crossing] {X : Type}
    [TopologicalSpace X] [T2Space X] {m g : ℕ} {a b : Fin g × Circle → X} {w : X}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)} {pt : Fin m → X}
    {c : Fin m → OpenPartialHomeomorph (univ : Set X) ℂ} {arc : Fin m × ZMod 4 → ℝ → X}
    {hc : IsDartCode edge circ} {o : E.Crossing → Fin m × ZMod 4} {L k N : E.Crossing → ℕ}
    {γ : E.Crossing → ℝ → X} {t₀ t₁ : E.Crossing → ℝ}
    (hR : ∀ j, IsResolution univ a b w P pt c arc hc (o j) (L j) (k j) (N j) (γ j) (t₀ j) (t₁ j))
    (hdist : Injective fun j => circ ((o j).1, false)) (hgood : IsRigidBase edge P)
    (hadm : IsAdmissibleCode edge P) (hmeet : ∀ e i, ∃ p, circ (p, e) = i)
    (hcl : ∀ i, IsClosed (range fun u => a (i, u)))
    (hdisj : Pairwise fun i j => Disjoint (range fun u => a (i, u)) (range fun u => a (j, u)))
    (C : Finset E.Crossing → E.State → Fin g → Set X)
    (hkeep : ∀ T s i, (∀ j ∈ T, circ ((o j).1, false) ≠ i) → C T s i = range fun u => a (i, u))
    (hcut : ∀ T s, ∀ j ∈ T, C T s (circ ((o j).1, false)) =
      γ j '' Icc 0 1 ∪ choicePart hc (o j) arc (L j) (k j) (t₀ j) (t₁ j) (!s j))
    (hdiag : ∀ T s, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (f : X → Y)
      (H₁ H₂ : Set Y) (a₀ b₀ : Fin g → Circle → Y), Topology.IsEmbedding f ∧ range f = H₁ ∩ H₂ ∧
        IsHeegaardDiagram g H₁ H₂ a₀ b₀ ∧ (∀ i, range (a₀ i) = f '' C T s i) ∧
        ∀ i, range (b₀ i) = f '' range fun u => b (i, u))
    (hcover : ∀ (T : Finset E.Crossing) (s : E.State) (R : PD),
      E.IsResolution (fun e => if e ∈ T then some (s e) else none) R →
      ∀ (o' : R.Orientation) {n : ℕ}
        (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        R.IsDiagramOfSphere o' Lk →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (f : X → Y) (H₁ H₂ : Set Y)
        (a₀ b₀ : Fin g → Circle → Y), IsDoubleBranchedCover π Lk.carrier ∧
          Topology.IsEmbedding f ∧ range f = H₁ ∩ H₂ ∧ IsHeegaardDiagram g H₁ H₂ a₀ b₀ ∧
          (∀ i, range (a₀ i) = f '' C T s i) ∧
          ∀ i, range (b₀ i) = f '' range fun u => b (i, u)) :
    CarriesResolutions E hc P o L k N := by
  classical
  have C₀ : CellModel univ a b w edge circ P pt c arc := (hR (Classical.arbitrary _)).cells
  -- circles with cells on the surface
  have hlift : ∀ T s, ∃ a' : Fin g × Circle → X, IsCarried univ b w circ pt
      (cubeLower hc o a arc L k γ t₀ t₁ T s) (keptSet hc o L k T s) a' ∧ HasDiagram a' b ∧
        ∀ i, range (fun u => a' (i, u)) = C T s i := fun T s => by
    obtain ⟨Y, _, _, f, H₁, H₂, a₀, b₀, hf, hr, h, ha, hb⟩ := hdiag T s
    obtain ⟨a', hfa, hcar⟩ := exists_isCarried_of_diagram hf hr h ha hb
      (K := keptSet hc o L k T s) (pt := pt) (circ := circ) (w := w) fun p hp =>
        pt_mem_of_mem_keptSet hR (hkeep T s) (hcut T s) C₀ hp
    rw [iUnion_eq_cubeLower hR hdist hcl hdisj (hkeep T s) (hcut T s)] at hcar
    refine ⟨a', hcar, ⟨Y, _, ‹T2Space Y›, f, H₁, H₂, a₀, b₀, hf, hr, h, hfa, hb⟩, fun i => ?_⟩
    refine image_injective.2 hf.injective ?_
    rw [← range_comp, ← ha]
    exact congrArg range (funext fun u => congrFun hfa (i, u))
  choose A hA hD hrange using hlift
  have hA' := fun s => fun T' (_ : T' ⊆ (Finset.univ : Finset E.Crossing)) => And.intro
    (hA T' s) (hD T' s)
  refine
    { strip := fun j => (hR j).strip
      dist := hdist
      rigid := hgood
      admissible := hadm
      meets := fun T s => meetsCircles_keptSet hR hdist hgood hmeet hadm (fun T' => A T' s)
        fun T' _ => hA' s T' (Finset.subset_univ _)
      cover := fun T s R hres o' n Lk hLk m' e he hM hr => ?_ }
  obtain ⟨Y, _, _, π, f, H₁, H₂, a₀, b₀, hπ, hf, hrf, h, ha, hb⟩ := hcover T s R hres o' Lk hLk
  refine ⟨Y, _, ‹T2Space Y›, π, hπ, H₁, H₂, a₀, b₀, f w, h, ?_⟩
  exact exists_isCellCode_keptSet hR hdist hgood hmeet (fun T' => A T' s)
    (fun T' _ => hA' s T' (Finset.subset_univ _)) hf hrf (fun i => by rw [ha, hrange]) hb e he hM hr

end FloerAnalysis.BDC

end
