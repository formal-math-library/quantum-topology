/-
The link-splitting spectral sequence of Batson and Seed over a commutative ring, with weights that
may agree: proof.
-/
import Canon.FurtherTheorems.BatsonSeed.Statements
import Canon.Lemmas.Khovanov.BatsonSeedSplitting
import Canon.Lemmas.Khovanov.DeformedFirstPage
import Canon.Lemmas.StandardForms.BatsonSeed.Degeneration
import Canon.Lemmas.StandardForms.BatsonSeed.WeightClasses

/-!
# The link-splitting spectral sequence over a commutative ring, proved

The graded pieces of the deformed complex are the Khovanov complex, the complex does not depend on
the diagram up to filtered homotopy equivalence, and crossings between components of different
weights can be changed until the classes of equal weight are split.
-/

open scoped Manifold DirectSum
open Metric

namespace FurtherTheorems.BatsonSeed

open Diagram FilteredComplex KhovanovB

universe u

/-- **The link-splitting spectral sequence over a ring, with weights that may agree**, proved.

Route: the square of the deformed differential is zero
(`KhovanovB.batsonSeedDifferential_comp_self`); the first page is Khovanov homology
(`KhovanovB.nonempty_page_one_equiv_homology`); the pages do not depend on the diagram or the
signs (`KhovanovB.filteredHomotopyEquiv_batsonSeed`, from the Reidemeister moves and the change of
signs, with `FilteredComplex.FilteredHomotopyEquiv.exists_pageEquiv`); a change of a crossing
between components with invertible difference of weights is an isomorphism of complexes
(`StandardForms.BatsonSeed.exists_signs_homotopyEquiv_crossingChange`); the finite filtration
converges (`StandardForms.BatsonSeed.converges_batsonSeedDifferential`).  Departures from the
published proof: the changes are chosen by layering the classes of equal weight
(`StandardForms.BatsonSeed.exists_change_inverted`); the independence of the homology of the
choice of split union is got from the uniqueness of split unions up to isotopy
(`StandardForms.BatsonSeed.isotopicB_of_classBalls`). -/
theorem linkSplitting_spectralSequence_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (R : Type u) [CommRing R]
    (w : Fin n → R) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e) ∧
      ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e →
        (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
        ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
          let d := batsonSeedDifferential R D s (fun a => w (e a))
          let G := fun p => batsonSeedFiltration R D o (-p)
          ∃ hd : d ∘ₗ d = 0,
            (∀ p, G (p + 1) ≤ G p) ∧ (∀ p, G p ≤ (G p).comap d) ∧
            (∀ p : ℤ, Nonempty (page d d G G G 1 p ≃ₗ[R]
              ⨁ i : ℤ, homology R D o i ((n : ℤ) - 2 * p))) ∧
            Nonempty ((⨁ p : ℤ, page d d G G G 1 p) ≃ₗ[R]
              ⨁ ij : ℤ × ℤ, homology R D o ij.1 ij.2) ∧
            (∀ (D₂ : PD) (o₂ : D₂.Orientation) (e₂ : D₂.Component ≃ Fin n),
              D₂.IsNumberedDiagramOfSphere o₂ K e₂ →
              ∀ s₂ : Fin D₂.numCrossings → ℤˣ, D₂.IsSignAssignment s₂ →
                let d₂ := batsonSeedDifferential R D₂ s₂ (fun a => w (e₂ a))
                let G₂ := fun p => batsonSeedFiltration R D₂ o₂ (-p)
                ∀ (hd₂ : d₂ ∘ₗ d₂ = 0) (r : ℕ), 1 ≤ r →
                  ∃ φ : ∀ p : ℤ, page d d G G G r p ≃ₗ[R] page d₂ d₂ G₂ G₂ G₂ r p,
                    ∀ (p : ℤ) (x : page d d G G G r p),
                      φ (p + r) (pageDifferential d d d G G G G hd hd r p x) =
                        pageDifferential d₂ d₂ d₂ G₂ G₂ G₂ G₂ hd₂ hd₂ r p (φ p x)) ∧
            ((∀ i j : Fin n, w i ≠ w j → IsUnit (w i - w j)) →
              (∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ p : ℤ,
                pageDifferential d d d G G G G hd hd r p = 0) ∧
              Converges d d G G G ∧
              (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                  (o' : D'.Orientation),
                StandardForms.IsSplitUnionOfSublinks K w K' ∧ D'.IsDiagramOfSphere o' K') ∧
              ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                  (o' : D'.Orientation),
                StandardForms.IsSplitUnionOfSublinks K w K' → D'.IsDiagramOfSphere o' K' →
                Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
                  ≃ₗ[R] ⨁ ij : ℤ × ℤ, homology R D' o' ij.1 ij.2)) := by
  refine ⟨PD.exists_isNumberedDiagramOfSphere K,
    fun D o e hD => ⟨hD.isDiagramOfSphere.isPlanar.exists_signs, fun s hs => ?_⟩⟩
  intro d G
  have hplanar := hD.isDiagramOfSphere.isPlanar
  have hd : d ∘ₗ d = 0 := batsonSeedDifferential_comp_self s _ hplanar hs
  have hanti : Antitone G := batsonSeedFiltration_antitone o
  have hcard : (Fintype.card D.Component : ℤ) = n := by
    exact_mod_cast hD.isDiagramOfSphere.card_component
  refine ⟨hd, fun p => hanti (le_add_of_nonneg_right zero_le_one),
    batsonSeedDifferential_mem_batsonSeedFiltration o s _ hplanar, fun p => ?_,
    nonempty_directSum_page_one_equiv_homology hplanar o
      (fun _ _ => mem_batsonSeedFiltration_iff o)
      (fun q f hf => batsonSeedPerturbation_mem_batsonSeedFiltration o s _ hplanar q hf),
    fun D₂ o₂ e₂ hD₂ s₂ hs₂ => ?_, fun hw => ⟨?_,
      StandardForms.BatsonSeed.converges_batsonSeedDifferential hplanar hs _,
      StandardForms.BatsonSeed.exists_splitUnionOfSublinks K w, fun K' D' o' hK' hD' =>
        StandardForms.BatsonSeed.nonempty_homology_equiv_splitUnionOfSublinks hw hD hs hK' hD'⟩⟩
  · rw [← hcard]
    exact nonempty_page_one_equiv_homology hplanar o (fun _ _ => mem_batsonSeedFiltration_iff o)
      (fun q f hf => batsonSeedPerturbation_mem_batsonSeedFiltration o s _ hplanar q hf) p
  · intro d₂ G₂ hd₂ r hr
    exact (filteredHomotopyEquiv_batsonSeed hD hD₂ w hs hs₂).exists_pageEquiv hd hd₂ hanti
      (batsonSeedFiltration_antitone o₂) (by exact_mod_cast hr)
  · obtain ⟨N, hN⟩ := StandardForms.BatsonSeed.exists_degeneration_page (o := o) hplanar hs
      (fun a => w (e a)) hd
    exact ⟨N, fun r hr p => (hN r hr p).1⟩

end FurtherTheorems.BatsonSeed
