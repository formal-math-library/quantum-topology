/-
A gluing with the collars of the two glued bordisms.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Gluing
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# The collars of the pieces on a gluing

A gluing agrees with its pieces only on some depth of the collars.  Their collars followed by the
two maps are collars of the glued manifold too, with the same ends; twists along them are twists
in the pieces.

## Main definitions and results

* `FieldTheoryResults.RTDefect.gluedRecollar`: the glued manifold with these collars.
* `FieldTheoryResults.RTDefect.inEnd_gluedRecollar`, `FieldTheoryResults.RTDefect.outEnd_gluedRecollar`
* `FieldTheoryResults.RTDefect.collarTwist_inCollar_left` and its three companions.
-/

open Set Function Manifold BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- A twist along a collar followed by an injective map is the twist along the collar. -/
theorem collarTwist_comp_injective {Z X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c : EuclideanHalfSpace 1 × Z → X} (hc : Injective c) {j : X → Y} (hj : Injective j)
    (φ : ℝ → ℝ) (x : X) : collarTwist (j ∘ c) φ (j x) = j (collarTwist c φ x) := by
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    rw [collarTwist_apply hc, show j (c q) = (j ∘ c) q from rfl, collarTwist_apply (hj.comp hc)]
    rfl
  · rw [collarTwist_of_notMem_range hx,
      collarTwist_of_notMem_range (c := j ∘ c) (fun ⟨q, hq⟩ => hx ⟨q, hj hq⟩)]

variable {m : ℕ} {A B E : ClosedOrientedManifold m} {W₁ : BordismB A B} {W₂ : BordismB B E}
  {X : BordismB A E} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The incoming collar of the first piece is off its outgoing end. -/
theorem inCollar_notMem_outLevel (q : EuclideanHalfSpace 1 × A.carrier) :
    W₁.inCollar q ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun h =>
  Set.disjoint_left.1 W₁.disjoint_range ⟨q, rfl⟩ (image_subset_range _ _ h)

/-- The outgoing collar of the second piece is off its incoming end. -/
theorem outCollar_notMem_inLevel (q : EuclideanHalfSpace 1 × E.carrier) :
    W₂.outCollar q ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun h =>
  Set.disjoint_right.1 W₂.disjoint_range ⟨q, rfl⟩ (image_subset_range _ _ h)

/-- **The glued manifold with the collars of the pieces.** -/
@[reducible]
def gluedRecollar (hj : IsGluing W₁ W₂ X j₁ j₂) : BordismB A E where
  carrier := X.carrier
  orientation := X.orientation
  inCollar := j₁ ∘ W₁.inCollar
  outCollar := j₂ ∘ W₂.outCollar
  isLocalDiffeomorph_inCollar q := (W₁.isLocalDiffeomorph_inCollar q).comp _ _
    (hj.isLocalDiffeomorphAt_left _ (inCollar_notMem_outLevel q))
  injective_inCollar := hj.injective_left.comp W₁.injective_inCollar
  preserves_inCollar q := (hj.preservesAt_left _ (inCollar_notMem_outLevel q)).comp
    (W₁.preserves_inCollar q)
    ((hj.isLocalDiffeomorphAt_left _ (inCollar_notMem_outLevel q)).mdifferentiableAt (by simp))
    ((W₁.isLocalDiffeomorph_inCollar q).mdifferentiableAt (by simp))
  isLocalDiffeomorph_outCollar q := (W₂.isLocalDiffeomorph_outCollar q).comp _ _
    (hj.isLocalDiffeomorphAt_right _ (outCollar_notMem_inLevel q))
  injective_outCollar := hj.injective_right.comp W₂.injective_outCollar
  reverses_outCollar q := (hj.preservesAt_right _ (outCollar_notMem_inLevel q)).neg.comp
    (W₂.reverses_outCollar q)
    ((hj.isLocalDiffeomorphAt_right _ (outCollar_notMem_inLevel q)).mdifferentiableAt (by simp))
    ((W₂.isLocalDiffeomorph_outCollar q).mdifferentiableAt (by simp))
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', h⟩
    obtain ⟨y, h₁, -⟩ := (hj.eq_iff _ _).1 h.symm
    exact Set.disjoint_left.1 W₁.disjoint_range ⟨q, rfl⟩ ⟨_, h₁.symm⟩
  boundary_eq := by
    obtain ⟨ε, hε, he⟩ := hj.exists_inCollar
    obtain ⟨δ, hδ, hd⟩ := hj.exists_outCollar
    rw [X.boundary_eq]
    refine congrArg₂ (· ∪ ·) (image_congr fun q hq => ?_) (image_congr fun q hq => ?_)
    · exact (he q ((show q.1.1 0 = 0 from hq).trans_lt hε)).symm
    · exact (hd q ((show q.1.1 0 = 0 from hq).trans_lt hδ)).symm

/-- Twists along the two collars of a bordism commute. -/
theorem collarTwist_comm (V : BordismB A B) (φ ψ : ℝ → ℝ) (x : V.carrier) :
    collarTwist V.inCollar φ (collarTwist V.outCollar ψ x) =
      collarTwist V.outCollar ψ (collarTwist V.inCollar φ x) := by
  have hd := V.disjoint_range
  by_cases hi : x ∈ range V.inCollar
  · obtain ⟨q, rfl⟩ := hi
    rw [collarTwist_of_notMem_range (Set.disjoint_left.1 hd ⟨q, rfl⟩) ψ,
      collarTwist_apply V.injective_inCollar,
      collarTwist_of_notMem_range (Set.disjoint_left.1 hd ⟨_, rfl⟩) ψ]
  rw [collarTwist_of_notMem_range hi φ]
  by_cases ho : x ∈ range V.outCollar
  · obtain ⟨q, rfl⟩ := ho
    rw [collarTwist_apply V.injective_outCollar,
      collarTwist_of_notMem_range (Set.disjoint_right.1 hd ⟨_, rfl⟩) φ]
  · rw [collarTwist_of_notMem_range ho ψ, collarTwist_of_notMem_range hi φ]

variable (hj : IsGluing W₁ W₂ X j₁ j₂)
include hj

/-- The incoming end is that of the gluing. -/
theorem inEnd_gluedRecollar (y : A.carrier) : (gluedRecollar hj).inEnd y = X.inEnd y := by
  obtain ⟨ε, hε, he⟩ := hj.exists_inCollar
  exact he (halfLineMk 0, y) (by simpa [halfLineMk] using hε)

/-- The outgoing end is that of the gluing. -/
theorem outEnd_gluedRecollar (y : E.carrier) : (gluedRecollar hj).outEnd y = X.outEnd y := by
  obtain ⟨ε, hε, he⟩ := hj.exists_outCollar
  exact he (halfLineMk 0, y) (by simpa [halfLineMk] using hε)

/-- In the first piece the incoming twist is that of the piece. -/
theorem collarTwist_inCollar_left (φ : ℝ → ℝ) (w : W₁.carrier) :
    collarTwist (gluedRecollar hj).inCollar φ (j₁ w) = j₁ (collarTwist W₁.inCollar φ w) :=
  collarTwist_comp_injective W₁.injective_inCollar hj.injective_left φ w

/-- In the second piece the outgoing twist is that of the piece. -/
theorem collarTwist_outCollar_right (φ : ℝ → ℝ) (w : W₂.carrier) :
    collarTwist (gluedRecollar hj).outCollar φ (j₂ w) = j₂ (collarTwist W₂.outCollar φ w) :=
  collarTwist_comp_injective W₂.injective_outCollar hj.injective_right φ w

/-- The first piece is off the outgoing collar. -/
theorem collarTwist_outCollar_left (φ : ℝ → ℝ) (w : W₁.carrier) :
    collarTwist (gluedRecollar hj).outCollar φ (j₁ w) = j₁ w :=
  collarTwist_of_notMem_range (fun ⟨q, hq⟩ => by
    obtain ⟨y, -, h₂⟩ := (hj.eq_iff _ _).1 hq.symm
    exact Set.disjoint_left.1 W₂.disjoint_range ⟨_, h₂.symm⟩ ⟨q, rfl⟩) φ

/-- The second piece is off the incoming collar. -/
theorem collarTwist_inCollar_right (φ : ℝ → ℝ) (w : W₂.carrier) :
    collarTwist (gluedRecollar hj).inCollar φ (j₂ w) = j₂ w :=
  collarTwist_of_notMem_range (fun ⟨q, hq⟩ => by
    obtain ⟨y, h₁, -⟩ := (hj.eq_iff _ _).1 hq
    exact Set.disjoint_left.1 W₁.disjoint_range ⟨q, rfl⟩ ⟨_, h₁.symm⟩) φ

end FieldTheoryResults.RTDefect

end
