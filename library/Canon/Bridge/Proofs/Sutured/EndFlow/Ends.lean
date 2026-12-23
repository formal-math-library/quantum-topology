/-
The compact space obtained from a height with values in `[-1, 1]` by collapsing its two ends.
-/
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Separation.Regular

/-!
# Collapsing the two ends of a height

For a continuous function `f` on a compact Hausdorff space the points of height `1` are
identified, and so are those of height `-1`.  The quotient is compact and Hausdorff, the height
descends, and so does every flow that fixes the points of these two heights.

## Main definitions

* `Sutured.EndFlow.Ends f`: the collapsed space.
* `Sutured.EndFlow.endFlow Θ hfix`: the flow on it.
-/

open Set Filter Function
open scoped Topology

noncomputable section

namespace Sutured.EndFlow

variable {M : Type*} [TopologicalSpace M] {f : M → ℝ}

/-- The points with the same end height are identified, the others only with themselves. -/
def endSetoid (f : M → ℝ) : Setoid M where
  r x y := x = y ∨ |f x| = 1 ∧ f x = f y
  iseqv :=
    ⟨fun _ => Or.inl rfl, fun {x y} h => h.elim (fun e => Or.inl e.symm)
      fun ⟨h₁, h₂⟩ => Or.inr ⟨h₂ ▸ h₁, h₂.symm⟩,
      fun {x y z} h h' => by
        rcases h with rfl | ⟨h₁, h₂⟩
        · exact h'
        · rcases h' with rfl | ⟨-, h₃⟩
          · exact Or.inr ⟨h₁, h₂⟩
          · exact Or.inr ⟨h₁, h₂.trans h₃⟩⟩

/-- The space with the two ends collapsed. -/
def Ends (f : M → ℝ) : Type _ := Quotient (endSetoid f)

/-- The quotient topology on the collapsed space. -/
instance : TopologicalSpace (Ends f) := inferInstanceAs (TopologicalSpace (Quotient (endSetoid f)))

/-- The collapsed space of a compact space is compact. -/
instance [CompactSpace M] : CompactSpace (Ends f) :=
  inferInstanceAs (CompactSpace (Quotient (endSetoid f)))

/-- The collapsing map. -/
def Ends.mk (f : M → ℝ) (x : M) : Ends f := Quotient.mk (endSetoid f) x

omit [TopologicalSpace M] in
/-- The collapsing map is onto. -/
theorem Ends.mk_surjective : Surjective (Ends.mk f) := Quotient.mk_surjective

/-- The collapsing map is continuous. -/
theorem Ends.continuous_mk : Continuous (Ends.mk f) := continuous_quotient_mk'

omit [TopologicalSpace M] in
/-- When two points have the same image. -/
theorem Ends.mk_eq_mk_iff {x y : M} :
    Ends.mk f x = Ends.mk f y ↔ x = y ∨ |f x| = 1 ∧ f x = f y :=
  Quotient.eq (r := endSetoid f)

omit [TopologicalSpace M] in
/-- Two end points of the same height have the same image. -/
theorem Ends.mk_eq_of_abs {x y : M} (hx : |f x| = 1) (h : f x = f y) :
    Ends.mk f x = Ends.mk f y :=
  Ends.mk_eq_mk_iff.2 (Or.inr ⟨hx, h⟩)

omit [TopologicalSpace M] in
/-- A point off the ends is alone over its image. -/
theorem Ends.eq_of_mk_eq {x y : M} (hx : |f x| ≠ 1) (h : Ends.mk f x = Ends.mk f y) : x = y :=
  (Ends.mk_eq_mk_iff.1 h).resolve_right fun h' => hx h'.1

/-- The height of the collapsed space. -/
def Ends.height : Ends f → ℝ :=
  Quotient.lift f fun _ _ h => h.elim (fun e => congrArg f e) And.right

omit [TopologicalSpace M] in
/-- The height over the image of a point. -/
@[simp]
theorem Ends.height_mk (x : M) : Ends.height (Ends.mk f x) = f x := rfl

/-- The height of the collapsed space is continuous. -/
theorem Ends.continuous_height (hf : Continuous f) : Continuous (Ends.height (f := f)) :=
  hf.quotient_lift _

/-- The collapsing map sends closed sets of a compact Hausdorff space to closed sets. -/
theorem Ends.isClosedMap_mk [T2Space M] [CompactSpace M] (hf : Continuous f) :
    IsClosedMap (Ends.mk f) := by
  intro C hC
  refine (isQuotientMap_quotient_mk' (s := endSetoid f)).isClosed_preimage.1 ?_
  have : Ends.mk f ⁻¹' (Ends.mk f '' C) = C ∪ ({x | |f x| = 1} ∩ f ⁻¹' (f '' C)) := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      rcases Ends.mk_eq_mk_iff.1 h with rfl | ⟨h₁, h₂⟩
      · exact Or.inl hy
      · exact Or.inr ⟨show |f x| = 1 by rw [← h₂]; exact h₁, y, hy, h₂⟩
    · rintro (hx | ⟨hx, y, hy, h⟩)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨y, hy, (Ends.mk_eq_of_abs hx h.symm).symm⟩
  show IsClosed (Ends.mk f ⁻¹' (Ends.mk f '' C))
  rw [this]
  exact hC.union ((isClosed_eq hf.abs continuous_const).inter
    ((hC.isCompact.image hf).isClosed.preimage hf))

/-- The collapsed space of a compact Hausdorff space is Hausdorff. -/
theorem Ends.t2Space [T2Space M] [CompactSpace M] (hf : Continuous f) : T2Space (Ends f) := by
  refine ⟨fun a b hab => ?_⟩
  have hone : ∀ c : Ends f, IsClosed {c} := fun c => by
    obtain ⟨x, rfl⟩ := Ends.mk_surjective c
    rw [← image_singleton]
    exact Ends.isClosedMap_mk hf _ isClosed_singleton
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := normal_separation
    ((hone a).preimage (Ends.continuous_mk (f := f))) ((hone b).preimage Ends.continuous_mk)
    (Disjoint.preimage _ (disjoint_singleton.2 hab))
  refine ⟨(Ends.mk f '' Uᶜ)ᶜ, (Ends.mk f '' Vᶜ)ᶜ,
    (Ends.isClosedMap_mk hf _ hU.isClosed_compl).isOpen_compl,
    (Ends.isClosedMap_mk hf _ hV.isClosed_compl).isOpen_compl,
    fun ⟨x, hx, h⟩ => hx (haU h), fun ⟨x, hx, h⟩ => hx (hbV h), ?_⟩
  refine disjoint_left.2 fun c hcU hcV => ?_
  obtain ⟨x, rfl⟩ := Ends.mk_surjective c
  exact hUV.le_bot ⟨by_contra fun h => hcU ⟨x, h, rfl⟩, by_contra fun h => hcV ⟨x, h, rfl⟩⟩

/-- The image of an open set off the ends is open. -/
theorem Ends.isOpen_image {U : Set M} (hU : IsOpen U) (hUf : ∀ x ∈ U, |f x| ≠ 1) :
    IsOpen (Ends.mk f '' U) := by
  refine (isQuotientMap_quotient_mk' (s := endSetoid f)).isOpen_preimage.1 ?_
  have : Ends.mk f ⁻¹' (Ends.mk f '' U) = U := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro x ⟨y, hy, h⟩
    exact Ends.eq_of_mk_eq (hUf y hy) h ▸ hy
  show IsOpen (Ends.mk f ⁻¹' (Ends.mk f '' U))
  rwa [this]

/-- The flow on the collapsed space of a flow that fixes the ends. -/
def endFlow [T2Space M] [CompactSpace M] (hf : Continuous f) (Θ : Flow ℝ M)
    (hfix : ∀ x, |f x| = 1 → ∀ t, Θ t x = x) : Flow ℝ (Ends f) where
  toFun t := Quotient.map' (s₁ := endSetoid f) (s₂ := endSetoid f) (Θ t) fun x y h => by
    rcases h with rfl | ⟨h₁, h₂⟩
    · exact Or.inl rfl
    · rw [hfix x h₁, hfix y (h₂ ▸ h₁)]
      exact Or.inr ⟨h₁, h₂⟩
  cont' := by
    have := Ends.t2Space hf
    have hq : Topology.IsQuotientMap (Prod.map id (Ends.mk f) : ℝ × M → ℝ × Ends f) :=
      (isProperMap_id.prodMap Ends.continuous_mk.isProperMap).isClosedMap.isQuotientMap
        (continuous_id.prodMap Ends.continuous_mk) (surjective_id.prodMap Ends.mk_surjective)
    refine hq.continuous_iff.2 ?_
    show Continuous fun q : ℝ × M => Ends.mk f (Θ q.1 q.2)
    exact Ends.continuous_mk.comp (Θ.continuous continuous_fst continuous_snd)
  map_add' s t c := by
    obtain ⟨x, rfl⟩ := Ends.mk_surjective c
    exact congrArg (Ends.mk f) (Θ.map_add s t x)
  map_zero' c := by
    obtain ⟨x, rfl⟩ := Ends.mk_surjective c
    exact congrArg (Ends.mk f) (Θ.map_zero_apply x)

/-- The collapsed flow over a point. -/
@[simp]
theorem endFlow_mk [T2Space M] [CompactSpace M] (hf : Continuous f) (Θ : Flow ℝ M)
    (hfix : ∀ x, |f x| = 1 → ∀ t, Θ t x = x) (t : ℝ) (x : M) :
    endFlow hf Θ hfix t (Ends.mk f x) = Ends.mk f (Θ t x) := rfl

end Sutured.EndFlow
