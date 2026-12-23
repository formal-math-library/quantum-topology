import Canon.Bridge.Proofs.HigherBord.Comparison.Criterion
import Canon.HigherFusion.Ribbon.Proofs.BeadModel

/-!
# The families of tangles with beads form Kan complexes

Families of tangles with beads glue along finite closed covers of the parameters, so a horn of
them extends by a retraction.  The same holds for those upright at their beads.

## Main results

* `HigherFusion.kanComplex_of_glueFamilies`: cut models whose families glue have Kan levels.
* `HigherFusion.Bead.kanComplex_beadModel`, `HigherFusion.Bead.kanComplex_uprightBeadModel`.
-/

open CategoryTheory Simplicial Opposite Set HigherBord
open TangleGeneral TangleGeneral.Excision TangleGeneral.Continuous

noncomputable section

namespace HigherFusion

variable {n N : ℕ} (M : CutModel n N)

/-- The families of a cut model glue along finite closed covers. -/
def GluesFamilies : Prop :=
  ∀ {K : Fin N → ℕ} {P : Type} [TopologicalSpace P] {v : P → M.Member K} {ι : Type} [Finite ι]
    (C : ι → Set P), (∀ j, IsClosed (C j)) → (∀ x, ∃ j, x ∈ C j) →
      (∀ j, M.IsFamily fun x : C j ↦ v x) → M.IsFamily v

variable {M}

/-- **Cut models whose families glue have Kan levels.** -/
theorem kanComplex_of_glueFamilies (h : GluesFamilies M) (K : Fin N → ℕ) :
    SSet.KanComplex (M.level K) := by
  refine Canon.kanComplex_of_glue
    (value := fun {l} x s ↦ (⟨fun _ ↦ x.1 s, M.isFamily_comp x.2 (ContinuousMap.const _ s)⟩ :
      (M.level K) _⦋0⦌))
    (fun _ _ _ ↦ rfl)
    (fun {l x y} he ↦ Subtype.ext <| funext fun s ↦
      congrFun (congrArg Subtype.val (he s)) (stdSimplex.vertex 0))
    fun {l l' ι} _ C hC hcov r σ _ hov ↦ ?_
  choose j hj using hcov
  let v : Canon.TopologicalSimplex l' → M.Member K := fun x ↦ (σ (j x)).1 (r (j x) ⟨x, hj x⟩)
  have hv : ∀ i (x : C i), v x.1 = (σ i).1 (r i x) := fun i x ↦
    congrFun (congrArg Subtype.val (hov (j x.1) i x.1 (hj x.1) x.2)) (stdSimplex.vertex 0)
  refine ⟨⟨v, h C hC (fun x ↦ ⟨j x, hj x⟩) fun i ↦ ?_⟩, fun i x ↦
    Subtype.ext (funext fun _ ↦ hv i x)⟩
  rw [show (fun x : C i ↦ v x.1) = (σ i).1 ∘ r i from funext (hv i)]
  exact M.isFamily_comp (σ i).2 (r i)

namespace Bead

variable (S : Type) [TopologicalSpace S] (c : ℕ)

/-- Families of tangles with beads glue. -/
theorem gluesFamilies_beadModel : GluesFamilies (beadModel S c) :=
  fun {_ _} _ {v _} _ C hC hcov hv ↦
    { isTangFamily := .of_closedCover C hC hcov fun j ↦ (hv j).isTangFamily
      passingUp := fun s ↦ by
        obtain ⟨j, hj⟩ := hcov s
        exact (hv j).passingUp ⟨s, hj⟩
      isMemberFamily := .of_closedCover C hC hcov fun j ↦ (hv j).isMemberFamily }

/-- Families of tangles upright at their beads glue. -/
theorem gluesFamilies_uprightBeadModel : GluesFamilies (uprightBeadModel S c) :=
  fun {_ _} _ {v _} _ C hC hcov hv ↦
    ⟨gluesFamilies_beadModel S c C hC hcov fun j ↦ (hv j).1, fun s ↦ by
      obtain ⟨j, hj⟩ := hcov s
      exact (hv j).2 ⟨s, hj⟩⟩

/-- The families of tangles with beads form Kan complexes. -/
theorem kanComplex_beadModel (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((beadModel S c).diagram.obj d) :=
  kanComplex_of_glueFamilies (gluesFamilies_beadModel S c) _

/-- The families of tangles upright at their beads form Kan complexes. -/
theorem kanComplex_uprightBeadModel (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((uprightBeadModel S c).diagram.obj d) :=
  kanComplex_of_glueFamilies (gluesFamilies_uprightBeadModel S c) _

end Bead

end HigherFusion

end
