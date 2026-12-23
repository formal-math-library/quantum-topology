/-
Completing a covering of a complement over the removed set.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# The completion of a covering over a branch set

Let `p : E → Zᶜ` be a map to the complement of a subset `Z` of a space `X`.  The *completion* is
`E ⊔ Z` over `X`, with the coarsest topology in which the open sets of `E` are open and the
projection is continuous: the neighbourhoods of a point of `Z` are the preimages of its
neighbourhoods in `X`.  For a covering with finitely many sheets, connected near `Z`, this is the
branched covering extending `p`.

## Main definitions and results

* `CassonGordon.Completion p`, `CassonGordon.Completion.proj`.
* `CassonGordon.Completion.isOpenEmbedding_ofCover`, `CassonGordon.Completion.nhds_ofBranch`.
* `CassonGordon.Completion.continuous_iff`, `CassonGordon.Completion.isOpenEmbedding_of_cover`:
  maps into the completion.
-/

open Set Topology Filter

namespace CassonGordon

variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : Type} [TopologicalSpace E]

/-- The points of `E` together with the points of `Z`. -/
def Completion (_p : E → ↥Zᶜ) : Type := E ⊕ Z

namespace Completion

variable {p : E → ↥Zᶜ}

/-- A point of the covering, in the completion. -/
def ofCover (a : E) : Completion p := Sum.inl a

/-- A point of the branch set, in the completion. -/
def ofBranch (z : Z) : Completion p := Sum.inr z

/-- The projection of the completion. -/
def proj : Completion p → X
  | Sum.inl a => (p a : X)
  | Sum.inr z => (z : X)

omit [TopologicalSpace X] [TopologicalSpace E] in
@[simp] theorem proj_ofCover (a : E) : proj (ofCover (p := p) a) = p a := rfl

omit [TopologicalSpace X] [TopologicalSpace E] in
@[simp] theorem proj_ofBranch (z : Z) : proj (ofBranch (p := p) z) = z := rfl

omit [TopologicalSpace X] [TopologicalSpace E] in
theorem ofCover_injective : Function.Injective (ofCover (p := p)) := Sum.inl_injective

omit [TopologicalSpace X] [TopologicalSpace E] in
theorem exists_eq (u : Completion p) : (∃ a, ofCover a = u) ∨ ∃ z, ofBranch z = u :=
  match u with
  | Sum.inl a => Or.inl ⟨a, rfl⟩
  | Sum.inr z => Or.inr ⟨z, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace E] in
/-- A point over `Z` is the point of the branch set there. -/
theorem eq_ofBranch_of_proj_mem {u : Completion p} (h : proj u ∈ Z) :
    u = ofBranch ⟨proj u, h⟩ := by
  rcases exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
  · exact absurd h (p a).2
  · rfl

omit [TopologicalSpace X] [TopologicalSpace E] in
/-- A point off `Z` is a point of the covering. -/
theorem exists_ofCover_of_proj_notMem {u : Completion p} (h : proj u ∉ Z) :
    ∃ a, ofCover a = u := by
  rcases exists_eq u with h' | ⟨z, rfl⟩
  · exact h'
  · exact absurd z.2 h

omit [TopologicalSpace X] [TopologicalSpace E] in
theorem preimage_proj_compl : proj (p := p) ⁻¹' Zᶜ = range ofCover := by
  ext u
  exact ⟨exists_ofCover_of_proj_notMem, fun ⟨a, ha⟩ => ha ▸ (p a).2⟩

instance : TopologicalSpace (Completion p) :=
  TopologicalSpace.generateFrom
    {S | (∃ W, IsOpen W ∧ ofCover '' W = S) ∨ ∃ V, IsOpen V ∧ proj ⁻¹' V = S}

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj (p := p)) :=
  ⟨fun V hV => TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨V, hV, rfl⟩)⟩

theorem isOpen_image_ofCover {W : Set E} (hW : IsOpen W) :
    IsOpen (ofCover (p := p) '' W) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨W, hW, rfl⟩)

/-- A map into the completion is continuous when its projection is and the preimages of the open
sets of the covering are open. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {g : Y → Completion p} :
    Continuous g ↔ Continuous (proj ∘ g) ∧ ∀ W, IsOpen W → IsOpen (g ⁻¹' (ofCover '' W)) := by
  refine ⟨fun hg => ⟨continuous_proj.comp hg, fun W hW => (isOpen_image_ofCover hW).preimage hg⟩,
    fun ⟨h₁, h₂⟩ => continuous_generateFrom_iff.2 ?_⟩
  rintro S (⟨W, hW, rfl⟩ | ⟨V, hV, rfl⟩)
  · exact h₂ W hW
  · exact hV.preimage h₁

/-- The covering is an open part of the completion. -/
theorem isOpenEmbedding_ofCover (hp : Continuous p) : IsOpenEmbedding (ofCover (p := p)) :=
  .of_continuous_injective_isOpenMap
    (continuous_iff.2 ⟨continuous_subtype_val.comp hp, fun W hW => by
      rwa [ofCover_injective.preimage_image]⟩)
    ofCover_injective fun _ hW => isOpen_image_ofCover hW

/-- The neighbourhoods of a point of the branch set are the preimages of its neighbourhoods. -/
theorem nhds_ofBranch (z : Z) :
    𝓝 (ofBranch (p := p) z) = comap proj (𝓝 (z : X)) := by
  refine le_antisymm (continuous_proj.tendsto _).le_comap ?_
  rw [TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ fun S hS => ?_
  obtain ⟨hzS, ⟨W, hW, rfl⟩ | ⟨V, hV, rfl⟩⟩ := hS
  · obtain ⟨a, -, ha⟩ := hzS
    exact absurd ha (by simp [ofCover, ofBranch])
  · exact le_principal_iff.2 (preimage_mem_comap (hV.mem_nhds hzS))

/-- The completion is Hausdorff. -/
theorem t2Space [T2Space X] [T2Space E] : T2Space (Completion p) := by
  refine ⟨fun u v huv => ?_⟩
  by_cases h : proj u = proj v
  · have hu : proj u ∉ Z := fun hu =>
      huv ((eq_ofBranch_of_proj_mem hu).trans
        ((congrArg ofBranch (Subtype.ext h)).trans (eq_ofBranch_of_proj_mem (h ▸ hu)).symm))
    obtain ⟨a, rfl⟩ := exists_ofCover_of_proj_notMem hu
    obtain ⟨b, rfl⟩ := exists_ofCover_of_proj_notMem (h ▸ hu)
    obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation fun hab => huv (congrArg ofCover hab)
    exact ⟨_, _, isOpen_image_ofCover hU, isOpen_image_ofCover hV, mem_image_of_mem _ ha,
      mem_image_of_mem _ hb, disjoint_image_of_injective ofCover_injective hUV⟩
  · obtain ⟨U, V, hU, hV, hu, hv, hUV⟩ := t2_separation h
    exact ⟨_, _, hU.preimage continuous_proj, hV.preimage continuous_proj, hu, hv,
      hUV.preimage _⟩

/-- An injective map from a space `Y` into the completion that is an open embedding on the open
part `Y'` over the complement, and whose projection carries neighbourhoods of the other points to
neighbourhoods, up to preimages, is an open embedding. -/
theorem isOpenEmbedding_of_cover {Y : Type*} [TopologicalSpace Y] {g : Y → Completion p}
    (hinj : Function.Injective g) (hg : Continuous (proj ∘ g))
    (hoff : ∀ W, IsOpen W → IsOpen (g ⁻¹' (ofCover '' W)))
    (hoff' : ∀ O, IsOpen O → IsOpen (g '' O ∩ range ofCover))
    (hon : ∀ y, proj (g y) ∈ Z → ∀ O, IsOpen O → y ∈ O →
      ∃ V ∈ 𝓝 (proj (g y)), proj ⁻¹' V ⊆ g '' O) :
    IsOpenEmbedding g := by
  refine .of_continuous_injective_isOpenMap (continuous_iff.2 ⟨hg, hoff⟩) hinj fun O hO => ?_
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  by_cases h : proj (g y) ∈ Z
  · obtain ⟨V, hV, hVO⟩ := hon y h O hO hy
    exact mem_of_superset (continuous_proj.continuousAt.preimage_mem_nhds hV) hVO
  · exact mem_of_superset ((hoff' O hO).mem_nhds
      ⟨mem_image_of_mem g hy, exists_ofCover_of_proj_notMem h⟩) inter_subset_left

/-- The map of completions over a map of the bases. -/
def map {E' X' : Type} {Z' : Set X'} {p' : E' → ↥Z'ᶜ} (g : E → E') (φ : Z → Z')
    (u : Completion p) : Completion p' :=
  match u with
  | Sum.inl a => ofCover (g a)
  | Sum.inr z => ofBranch (φ z)

/-- The map of completions over a continuous map of the bases is continuous when the map of the
coverings is. -/
theorem continuous_map {E' X' : Type} [TopologicalSpace X'] [TopologicalSpace E'] {Z' : Set X'}
    {p' : E' → ↥Z'ᶜ} {g : E → E'} {φ : Z → Z'} (hg : Continuous g) {F : X → X'}
    (hF : Continuous F) (hgF : ∀ a, (p' (g a) : X') = F (p a))
    (hφF : ∀ z : Z, (φ z : X') = F z) :
    Continuous (map (p := p) (p' := p') g φ) := by
  refine continuous_iff.2 ⟨?_, fun W hW => ?_⟩
  · refine (hF.comp continuous_proj).congr fun u => ?_
    rcases exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · exact (hgF a).symm
    · exact (hφF z).symm
  · convert isOpen_image_ofCover (p := p) (hW.preimage hg) using 1
    ext u
    rcases exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · show ofCover (g a) ∈ ofCover '' W ↔ _
      rw [ofCover_injective.mem_set_image]
      exact (ofCover_injective.mem_set_image (s := g ⁻¹' W) (a := a)).symm
    · exact ⟨fun ⟨_, _, h⟩ => absurd h Sum.inl_ne_inr, fun ⟨_, _, h⟩ => absurd h Sum.inl_ne_inr⟩

end Completion

end CassonGordon
