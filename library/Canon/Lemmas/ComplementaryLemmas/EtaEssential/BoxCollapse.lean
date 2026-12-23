import Canon.Lemmas.ComplementaryLemmas.EtaEssential.BoxSuspension
import Canon.Lemmas.RelativeCohomology.Collapse
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# The smash product of a sphere and a cube

Let `κ` be a map from the product of a one-point compactification and a cube `[0, 1]^k` to a
Hausdorff space that takes the points at infinity and those over the boundary of the cube to one
point, and is injective elsewhere.  Its target has the cohomology of the product relative to a
neighbourhood of these points.
-/

open AlgebraicTopology OnePoint Function
open scoped unitInterval

namespace ComplementaryLemmas.EtaEssential

/-- A map from the product of a one-point compactification and a cube that takes the points at
infinity and those over the boundary of the cube to one point, and is injective elsewhere. -/
structure IsBoxCollapse {X T : Type*} {k : ℕ} (κ : OnePoint X × (Fin k → I) → T) (pt : T) :
    Prop where
  /-- The map is surjective. -/
  surjective : Surjective κ
  /-- Different points with the same image go to the base point. -/
  eq_or_eq : ∀ p p', κ p = κ p' → p = p' ∨ κ p = pt
  /-- The points over the base point. -/
  eq_iff : ∀ p, κ p = pt ↔ p.1 = ∞ ∨ ∃ i, p.2 i = 0 ∨ p.2 i = 1

namespace IsBoxCollapse

variable {X T : Type} [TopologicalSpace X] {k : ℕ} [TopologicalSpace T]
  {κ : C(OnePoint X × (Fin k → I), T)} {pt : T}

/-- The points over `x` with all coordinates in the cube between `1/3` and `2/3`. -/
def core (x : X) (k : ℕ) : Set (OnePoint X × (Fin k → I)) :=
  {p | p.1 = (x : OnePoint X) ∧ ∀ i, (1 / 3 : ℝ) ≤ p.2 i ∧ (p.2 i : ℝ) ≤ 2 / 3}

/-- These points do not go to the base point. -/
theorem ne_of_mem_core (h : IsBoxCollapse κ pt) {x : X} {p : OnePoint X × (Fin k → I)}
    (hp : p ∈ core x k) : κ p ≠ pt := fun hpt => by
  rcases (h.eq_iff p).1 hpt with h1 | ⟨i, h1 | h1⟩
  · exact infty_ne_coe x (h1.symm.trans hp.1)
  · have := (hp.2 i).1
    rw [h1] at this
    norm_num at this
  · have := (hp.2 i).2
    rw [h1] at this
    norm_num at this

/-- The points that do not go to the image of the core. -/
theorem preimage_compl_image_core (h : IsBoxCollapse κ pt) (x : X) :
    κ ⁻¹' (κ '' core x k)ᶜ = boxEnds ({(x : OnePoint X)}ᶜ : Set (OnePoint X)) k := by
  ext p
  have h1 : κ p ∈ κ '' core x k ↔ p ∈ core x k :=
    ⟨fun ⟨p', hp', e⟩ => (h.eq_or_eq p' p e).elim (fun e => e ▸ hp') fun e =>
      (h.ne_of_mem_core hp' e).elim, fun hp => ⟨p, hp, rfl⟩⟩
  rw [Set.mem_preimage, Set.mem_compl_iff, h1]
  simp only [core, boxEnds, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff,
    not_and_or, not_forall, not_le]

variable [T2Space X] [LocallyCompactSpace X] [T2Space T]

/-- The image of the core is closed. -/
theorem isClosed_image_core (x : X) : IsClosed (κ '' core x k) := by
  refine κ.continuous.isClosedMap _ ?_
  simp only [core, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq continuous_fst continuous_const).inter (isClosed_iInter fun i =>
    (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

/-- **The cohomology of the target** relative to the complement of the image of the core. -/
theorem bijective_map (h : IsBoxCollapse κ pt) (x : X) (n : ℕ)
    (hm : Set.MapsTo κ (boxEnds ({(x : OnePoint X)}ᶜ : Set (OnePoint X)) k) (κ '' core x k)ᶜ) :
    Bijective (relativeCohomology.map (ZMod 2) (ZMod 2) n κ hm) := by
  refine relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage_of_eq (ZMod 2) (ZMod 2) κ
    (isClosed_singleton (x := pt)) ?_ ?_ n (h.preimage_compl_image_core x) hm
  · rw [(isClosed_image_core x).isOpen_compl.interior_eq, Set.singleton_subset_iff]
    exact fun ⟨p, hp, e⟩ => h.ne_of_mem_core hp e
  · refine isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨κ.continuous.restrictPreimage, IsClosedMap.restrictPreimage κ.continuous.isClosedMap _,
        fun p p' e => ?_, h.surjective.restrictPreimage _⟩
    exact Subtype.ext ((h.eq_or_eq p.1 p'.1 (congrArg Subtype.val e)).resolve_right p.2)

end IsBoxCollapse

end ComplementaryLemmas.EtaEssential
