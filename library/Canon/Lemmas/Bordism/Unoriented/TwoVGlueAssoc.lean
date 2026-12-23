/-
The vertical composition of classes of bordisms between bordisms is associative.
-/
import Canon.Lemmas.Bordism.Unoriented.GluingAssoc
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueSegments

/-!
# Associativity of the vertical composition

Let `W₁`, `W₂`, `W₃` be bordisms between bordisms, stacked: from `S` to `T`, from `T` to `U` and
from `U` to `V`.  Let `X₁₂` be a vertical gluing of `W₁` and `W₂`, let `X₂₃` be a vertical gluing
of `W₂` and `W₃`, and let `Z` be a vertical gluing of `X₁₂` and `W₃`, all for one identification
`k₁`, `k₂` of two stacked segments with one.  Then `Z` is also a vertical gluing of `W₁` and
`X₂₃`: the first piece is included through `X₁₂`, and the second by the map which is the
inclusion through `X₁₂` on `W₂` and the inclusion of `W₃` on `W₃`.

The sides of this last gluing are glued by another identification of two stacked segments with
one: the first segment goes by `k₁ ∘ k₁`, and the second by the map
`Unoriented.BordismB.assocSegment k₁ k₂`, which is `k₁ ∘ k₂ ∘ k₁⁻¹` on the image of `k₁` and the
identity elsewhere.  As the vertical composite of two classes does not depend on the
identification of the segments, the vertical composition of classes is associative.

## Main definitions

* `Unoriented.BordismB.assocSegment k₁ k₂`: the map of the segment above.

## Main results

* `Unoriented.BordismB.isGluing_cylinderMap_assocSegment`: the pair `k₁ ∘ k₁`,
  `assocSegment k₁ k₂` identifies two stacked segments with one when `k₁`, `k₂` does.
* `Unoriented.BordismB.TwoBordism.IsVGluing.exists_assoc`: associativity of vertical gluings.
* `Unoriented.BordismB.TwoBordism.Class.IsVComp.assoc`: associativity of the vertical
  composition of classes.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

/-- The map of the segment `[0, 1]` which sends `k₁ u` to `k₁ (k₂ u)` and fixes the points
outside the image of `k₁`.  When `k₁`, `k₂` identify two stacked segments with one, it includes
the second of three stacked segments, bracketed to the right, into their union bracketed to the
left. -/
def assocSegment (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (u : Icc (0 : ℝ) 1) :
    Icc (0 : ℝ) 1 :=
  @dite _ (u ∈ range k₁) (Classical.propDecidable _) (fun h => k₁ (k₂ h.choose)) fun _ => u

/-- On the image of an injective `k₁` the map `assocSegment k₁ k₂` is `k₁ ∘ k₂ ∘ k₁⁻¹`. -/
theorem assocSegment_apply (hk : Injective k₁) (u : Icc (0 : ℝ) 1) :
    assocSegment k₁ k₂ (k₁ u) = k₁ (k₂ u) := by
  have hu : k₁ u ∈ range k₁ := mem_range_self u
  simp only [assocSegment, dif_pos hu]
  rw [hk hu.choose_spec]

/-- Outside the image of `k₁` the map `assocSegment k₁ k₂` is the identity. -/
theorem assocSegment_of_notMem {u : Icc (0 : ℝ) 1} (hu : u ∉ range k₁) :
    assocSegment k₁ k₂ u = u := by
  simp only [assocSegment, dif_neg hu]

/-- Every point of the cylinder lies on the segment over a point of the base. -/
theorem eq_cylinderSegment (A : ClosedManifold m) (c : (cylinder A).carrier) :
    c = cylinderSegment A (cylinderDiffeomorph A c).2 (cylinderDiffeomorph A c).1 :=
  ((cylinderDiffeomorph A).symm_apply_apply c).symm

/-- The segment over a point of the base is an injective curve in the cylinder. -/
theorem cylinderSegment_injective (A : ClosedManifold m) (x : A.carrier) :
    Injective (cylinderSegment A x) := fun u v huv => by
  have h := congrArg (cylinderDiffeomorph A) huv
  rw [cylinderDiffeomorph_cylinderSegment, cylinderDiffeomorph_cylinderSegment] at h
  exact (Prod.mk.inj h).1

/-- If the map `(u, x) ↦ (k u, x)` of the cylinder over a manifold with a point is injective,
so is `k`. -/
theorem injective_of_injective_cylinderMap {A : ClosedManifold m} (x : A.carrier)
    {k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hk : Injective (cylinderMap A k)) : Injective k :=
  fun u v huv => cylinderSegment_injective A x (hk (by
    rw [cylinderMap_cylinderSegment, cylinderMap_cylinderSegment, huv]))

section Cylinder

variable {A : ClosedManifold m}
  (hA : IsGluing (cylinder A) (cylinder A) (cylinder A) (cylinderMap A k₁) (cylinderMap A k₂))
include hA

/-- On the first of the two stacked cylinders, the map of the cylinder given by
`assocSegment k₁ k₂` is `k₁ ∘ k₂ ∘ k₁⁻¹`. -/
theorem cylinderMap_assocSegment_left (c : (cylinder A).carrier) :
    cylinderMap A (assocSegment k₁ k₂) (cylinderMap A k₁ c) =
      cylinderMap A k₁ (cylinderMap A k₂ c) := by
  rw [eq_cylinderSegment A c]
  simp only [cylinderMap_cylinderSegment]
  rw [assocSegment_apply
    (injective_of_injective_cylinderMap (cylinderDiffeomorph A c).2 hA.injective_left)]

/-- On the second of the two stacked cylinders, the map of the cylinder given by
`assocSegment k₁ k₂` is the identity. -/
theorem cylinderMap_assocSegment_right (c : (cylinder A).carrier) :
    cylinderMap A (assocSegment k₁ k₂) (cylinderMap A k₂ c) = cylinderMap A k₂ c := by
  rw [eq_cylinderSegment A c]
  simp only [cylinderMap_cylinderSegment]
  set x := (cylinderDiffeomorph A c).2
  set u := (cylinderDiffeomorph A c).1
  by_cases hu : k₂ u ∈ range k₁
  · have hk₁ : Injective k₁ := injective_of_injective_cylinderMap x hA.injective_left
    obtain ⟨v, hv⟩ := hu
    rw [← hv, assocSegment_apply hk₁]
    have e : cylinderMap A k₁ (cylinderSegment A x v) =
        cylinderMap A k₂ (cylinderSegment A x u) := by
      rw [cylinderMap_cylinderSegment, cylinderMap_cylinderSegment, hv]
    obtain ⟨y, hy₁, hy₂⟩ := (hA.eq_iff _ _).1 e
    have key := IsGluing.assoc_compat hA hA y
    rw [comp_apply, ← hy₁, ← hy₂] at key
    simpa only [cylinderMap_cylinderSegment, hv] using key
  · rw [assocSegment_of_notMem hu]

/-- If `k₁`, `k₂` identify two stacked segments with one, so do `k₁ ∘ k₁` and
`assocSegment k₁ k₂`: they present the cylinder over `A` as a gluing of two copies of
itself. -/
theorem isGluing_cylinderMap_assocSegment :
    IsGluing (cylinder A) (cylinder A) (cylinder A) (cylinderMap A (k₁ ∘ k₁))
      (cylinderMap A (assocSegment k₁ k₂)) := by
  have h := hA.assoc hA hA
  have e₁ : cylinderMap A k₁ ∘ cylinderMap A k₁ = cylinderMap A (k₁ ∘ k₁) :=
    funext fun c => cylinderMap_cylinderMap A k₁ k₁ c
  have e₂ : hA.desc (cylinderMap A k₁ ∘ cylinderMap A k₂) (cylinderMap A k₂) =
      cylinderMap A (assocSegment k₁ k₂) := by
    funext c
    have hc : c ∈ range (cylinderMap A k₁) ∪ range (cylinderMap A k₂) :=
      hA.range_union.symm ▸ mem_univ c
    rcases hc with ⟨c', rfl⟩ | ⟨c', rfl⟩
    · rw [hA.desc_left, cylinderMap_assocSegment_left hA, comp_apply]
    · rw [hA.desc_right (IsGluing.assoc_compat hA hA), cylinderMap_assocSegment_right hA]
  rwa [e₁, e₂] at h

end Cylinder

namespace TwoBordism

variable {S T U V : BordismB M N} {κ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {W₃ : TwoBordism U V}
  {X₁₂ : TwoBordism S U} {X₂₃ : TwoBordism T V} {Z : TwoBordism S V}
  {i₁ : W₁.carrier → X₁₂.carrier} {i₂ : W₂.carrier → X₁₂.carrier}
  {l₂ : W₂.carrier → X₂₃.carrier} {l₃ : W₃.carrier → X₂₃.carrier}
  {k₁₂ : X₁₂.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}

/-- **Associativity of vertical gluing.**  If `X₁₂` is a vertical gluing of `W₁` and `W₂`,
`X₂₃` a vertical gluing of `W₂` and `W₃`, and `Z` a vertical gluing of `X₁₂` and `W₃`, then `Z`
is also a vertical gluing of `W₁` and `X₂₃`, the second piece being included by a map `d` which
is `k₁₂ ∘ i₂` on `W₂` and `k₃` on `W₃`.  Its sides are glued by `k₁ ∘ k₁` and by any map `κ` of
the segment which is `k₁ ∘ k₂ ∘ k₁⁻¹` on the first of the two stacked segments and the identity
on the second, and which with `k₁ ∘ k₁` identifies two stacked segments with one. -/
theorem IsVGluing.exists_assoc (h₁₂ : IsVGluing k₁ k₂ W₁ W₂ X₁₂ i₁ i₂)
    (h₂₃ : IsVGluing k₁ k₂ W₂ W₃ X₂₃ l₂ l₃) (h : IsVGluing k₁ k₂ X₁₂ W₃ Z k₁₂ k₃)
    (hκM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M (k₁ ∘ k₁)) (cylinderMap M κ))
    (hκN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N (k₁ ∘ k₁)) (cylinderMap N κ))
    (hM₁ : ∀ c, cylinderMap M κ (cylinderMap M k₁ c) = cylinderMap M k₁ (cylinderMap M k₂ c))
    (hM₂ : ∀ c, cylinderMap M κ (cylinderMap M k₂ c) = cylinderMap M k₂ c)
    (hN₁ : ∀ c, cylinderMap N κ (cylinderMap N k₁ c) = cylinderMap N k₁ (cylinderMap N k₂ c))
    (hN₂ : ∀ c, cylinderMap N κ (cylinderMap N k₂ c) = cylinderMap N k₂ c) :
    ∃ d : X₂₃.carrier → Z.carrier, (∀ w, d (l₂ w) = k₁₂ (i₂ w)) ∧ (∀ w, d (l₃ w) = k₃ w) ∧
      IsVGluing (k₁ ∘ k₁) κ W₁ X₂₃ Z (k₁₂ ∘ i₁) d := by
  obtain ⟨⟨hi₁c, hi₂c⟩, ⟨hi₁i, hi₂i⟩, ⟨hicov, hiiff⟩, hiloc₁, hiloc₂, hibi, ⟨εa, hεa, hisrc⟩,
    ⟨εb, hεb, hitgt⟩, hM, hN, εc, hεc, hiin₁, hiin₂, hiout₁, hiout₂⟩ := h₁₂
  obtain ⟨⟨hl₂c, hl₃c⟩, ⟨hl₂i, hl₃i⟩, ⟨hlcov, hliff⟩, hlloc₂, hlloc₃, hlbi, ⟨εd, hεd, hlsrc⟩,
    ⟨εe, hεe, hltgt⟩, -, -, εf, hεf, hlin₂, hlin₃, hlout₂, hlout₃⟩ := h₂₃
  obtain ⟨⟨hk₁₂c, hk₃c⟩, ⟨hk₁₂i, hk₃i⟩, ⟨hkcov, hkiff⟩, hkloc₁₂, hkloc₃, hkbi,
    ⟨εg, hεg, hksrc⟩, ⟨εh, hεh, hktgt⟩, -, -, εi, hεi, hkin₁₂, hkin₃, hkout₁₂, hkout₃⟩ := h
  -- the faces of the intermediate gluings
  have F₁ : ∀ q : U.carrier, i₂ (W₂.targetCollar (halfLineMk 0, q)) =
      X₁₂.targetCollar (halfLineMk 0, q) := fun q => hitgt _ (halfLineMk_zero_lt hεb q)
  have F₂ : ∀ q : T.carrier, l₂ (W₂.sourceCollar (halfLineMk 0, q)) =
      X₂₃.sourceCollar (halfLineMk 0, q) := fun q => hlsrc _ (halfLineMk_zero_lt hεd q)
  -- the first piece does not meet the target face of the first gluing
  have G₁ : ∀ w : W₁.carrier, i₁ w ∉ X₁₂.targetCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    obtain ⟨q, hq⟩ := (mem_image_halfLine_zero_iff X₁₂.targetCollar (i₁ w)).1 hw
    rw [← F₁ q] at hq
    obtain ⟨q', -, hq'⟩ := (hiiff _ _).1 hq
    exact W₂.sourceCollar_ne_targetCollar _ _ hq'.symm
  -- a point of the second piece on the target face of the first gluing
  have G₂ : ∀ w : W₂.carrier, i₂ w ∈ X₁₂.targetCollar '' {p | p.1.1 0 = 0} →
      w ∈ W₂.targetCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    obtain ⟨q, hq⟩ := (mem_image_halfLine_zero_iff X₁₂.targetCollar (i₂ w)).1 hw
    rw [← F₁ q] at hq
    exact (mem_image_halfLine_zero_iff W₂.targetCollar w).2 ⟨q, hi₂i hq⟩
  -- the comparison map
  have hcompat : ∀ a b, l₂ a = l₃ b → k₁₂ (i₂ a) = k₃ b := by
    intro a b hab
    obtain ⟨q, rfl, rfl⟩ := (hliff a b).1 hab
    rw [F₁ q]
    exact (hkiff _ _).2 ⟨q, rfl, rfl⟩
  obtain ⟨d, hd₂, hd₃⟩ := exists_comparison_of_range_union (f₁ := fun a => k₁₂ (i₂ a))
    (f₂ := k₃) hlcov hl₂i hl₃i hcompat
  have hdc : Continuous d := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have key : d ⁻¹' C = l₂ '' ((fun a => k₁₂ (i₂ a)) ⁻¹' C) ∪ l₃ '' (k₃ ⁻¹' C) := by
      ext x
      have hx : x ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x
      constructor
      · intro hxC
        rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact Or.inl ⟨w, by simpa only [mem_preimage, hd₂] using hxC, rfl⟩
        · exact Or.inr ⟨w, by simpa only [mem_preimage, hd₃] using hxC, rfl⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · simpa only [mem_preimage, hd₂] using hw
        · simpa only [mem_preimage, hd₃] using hw
    rw [key]
    exact (hl₂c.isClosedMap _ (hC.preimage (hk₁₂c.comp hi₂c))).union
      (hl₃c.isClosedMap _ (hC.preimage hk₃c))
  have hdi : Injective d := by
    have key : ∀ (w : W₂.carrier) (w' : W₃.carrier), k₁₂ (i₂ w) = k₃ w' → l₂ w = l₃ w' := by
      intro w w' hww
      obtain ⟨q, hq, rfl⟩ := (hkiff _ _).1 hww
      rw [← F₁ q] at hq
      rw [hi₂i hq]
      exact (hliff _ _).2 ⟨q, rfl, rfl⟩
    intro x x' hxx
    have hx : x ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x
    have hx' : x' ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x'
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rcases hx' with ⟨w', rfl⟩ | ⟨w', rfl⟩
    · rw [hd₂, hd₂] at hxx
      exact congrArg l₂ (hi₂i (hk₁₂i hxx))
    · rw [hd₂, hd₃] at hxx
      exact key w w' hxx
    · rw [hd₃, hd₂] at hxx
      exact (key w' w hxx.symm).symm
    · rw [hd₃, hd₃] at hxx
      exact congrArg l₃ (hk₃i hxx)
  -- the comparison map at the seam between the middle and the last piece
  have hseam : ∀ q : U.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ d
        (l₂ (W₂.targetCollar (halfLineMk 0, q))) := by
    intro q
    have hb0 : verticalBicollar W₂ W₃ l₂ l₃ (0, q) = l₂ (W₂.targetCollar (halfLineMk 0, q)) := by
      simp [verticalBicollar]
    rw [← hb0]
    refine isLocalDiffeomorphAt_of_eventually_comp_eq (hlbi q) (hkbi q) ?_
    have hU : {u : ℝ × U.carrier | -εb < u.1} ∈ 𝓝 ((0 : ℝ), q) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by simpa using hεb)
    filter_upwards [hU] with u hu
    simp only [verticalBicollar]
    split_ifs with hs
    · rw [hd₂, hitgt]
      rw [halfLineMk_coord_eq]
      have hu' : -εb < u.1 := hu
      exact max_lt (by linarith) hεb
    · rw [hd₃]
  refine ⟨d, hd₂, hd₃, ⟨hk₁₂c.comp hi₁c, hdc⟩, ⟨hk₁₂i.comp hi₁i, hdi⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, hκM, hκN, ?_⟩
  · -- the two pieces cover
    refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ range k₁₂ ∪ range k₃ := hkcov ▸ mem_univ x
    rcases hx with ⟨x₁₂, rfl⟩ | ⟨w₃, rfl⟩
    · have hx' : x₁₂ ∈ range i₁ ∪ range i₂ := hicov ▸ mem_univ x₁₂
      rcases hx' with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
      · exact Or.inl ⟨w₁, rfl⟩
      · exact Or.inr ⟨l₂ w₂, hd₂ w₂⟩
    · exact Or.inr ⟨l₃ w₃, hd₃ w₃⟩
  · -- the two pieces meet along the face `T`
    intro w₁ x
    constructor
    · intro hx
      have hx' : x ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x
      rcases hx' with ⟨w₂, rfl⟩ | ⟨w₃, rfl⟩
      · rw [hd₂] at hx
        obtain ⟨q, rfl, rfl⟩ := (hiiff _ _).1 (hk₁₂i hx)
        exact ⟨q, rfl, F₂ q⟩
      · rw [hd₃] at hx
        obtain ⟨q, hq, -⟩ := (hkiff _ _).1 hx
        exact absurd ((mem_image_halfLine_zero_iff X₁₂.targetCollar (i₁ w₁)).2 ⟨q, hq⟩) (G₁ w₁)
    · rintro ⟨q, rfl, rfl⟩
      rw [← F₂ q, hd₂]
      exact congrArg k₁₂ ((hiiff _ _).2 ⟨q, rfl, rfl⟩)
  · -- the first piece off its target face
    intro w hw
    exact (hiloc₁ w hw).comp _ _ (hkloc₁₂ (i₁ w) (G₁ w))
  · -- the second piece off its source face
    intro x hx
    have hx' : x ∈ range l₂ ∪ range l₃ := hlcov ▸ mem_univ x
    rcases hx' with ⟨w₂, rfl⟩ | ⟨w₃, rfl⟩
    · have hin : w₂ ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0} := by
        intro hw
        obtain ⟨q, rfl⟩ := (mem_image_halfLine_zero_iff W₂.sourceCollar w₂).1 hw
        exact hx ((mem_image_halfLine_zero_iff X₂₃.sourceCollar _).2 ⟨q, F₂ q⟩)
      by_cases hout : w₂ ∈ W₂.targetCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (mem_image_halfLine_zero_iff W₂.targetCollar w₂).1 hout
        exact hseam q
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq (hlloc₂ w₂ hout)
          ((hiloc₂ w₂ hin).comp _ _ (hkloc₁₂ (i₂ w₂) fun hw => hout (G₂ w₂ hw)))
          (Filter.Eventually.of_forall hd₂)
    · by_cases hin : w₃ ∈ W₃.sourceCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (mem_image_halfLine_zero_iff W₃.sourceCollar w₃).1 hin
        rw [← (hliff _ _).2 ⟨q, rfl, rfl⟩]
        exact hseam q
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq (hlloc₃ w₃ hin) (hkloc₃ w₃ hin)
          (Filter.Eventually.of_forall hd₃)
  · -- the bicollar of the face `T`
    intro q
    have hk : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ k₁₂
        (verticalBicollar W₁ W₂ i₁ i₂ ((0 : ℝ), q)) := by
      simp only [verticalBicollar, le_refl, if_true]
      exact hkloc₁₂ _ (G₁ _)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq ((hibi q).comp _ _ hk) ?_
    have hU : {u : ℝ × T.carrier | u.1 < εd} ∈ 𝓝 ((0 : ℝ), q) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (by simpa using hεd)
    filter_upwards [hU] with u hu
    simp only [verticalBicollar, comp_apply]
    split_ifs with hs
    · rfl
    · rw [← hlsrc, hd₂]
      rw [halfLineMk_coord_eq]
      have hu' : u.1 < εd := hu
      exact max_lt hu' hεd
  · -- the collar of the source
    refine ⟨min εa εg, lt_min hεa hεg, fun p hp => ?_⟩
    rw [comp_apply, hisrc p (lt_of_lt_of_le hp (min_le_left _ _)),
      hksrc p (lt_of_lt_of_le hp (min_le_right _ _))]
  · -- the collar of the target
    refine ⟨min εe εh, lt_min hεe hεh, fun p hp => ?_⟩
    rw [← hltgt p (lt_of_lt_of_le hp (min_le_left _ _)), hd₃,
      hktgt p (lt_of_lt_of_le hp (min_le_right _ _))]
  · -- the collars of the two sides
    refine ⟨min εc (min εf εi), lt_min hεc (lt_min hεf hεi), fun p hp => ?_, fun p hp => ?_,
      fun p hp => ?_, fun p hp => ?_⟩
    · have hp₁ : p.1.1 0 < εc := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₃ : p.1.1 0 < εi :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      rw [comp_apply, hiin₁ p hp₁, hkin₁₂ (p.1, cylinderMap M k₁ p.2) hp₃,
        cylinderMap_cylinderMap]
    · have hp₁ : p.1.1 0 < εc := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₂ : p.1.1 0 < εf :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
      have hp₃ : p.1.1 0 < εi :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      have hc : p.2 ∈ range (cylinderMap M k₁) ∪ range (cylinderMap M k₂) :=
        hM.range_union.symm ▸ mem_univ p.2
      obtain ⟨t, c⟩ := p
      rcases hc with ⟨c', rfl⟩ | ⟨c', rfl⟩
      · rw [← hlin₂ (t, c') hp₂, hd₂, hiin₂ (t, c') hp₁,
          hkin₁₂ (t, cylinderMap M k₂ c') hp₃, hM₁]
      · rw [← hlin₃ (t, c') hp₂, hd₃, hkin₃ (t, c') hp₃, hM₂]
    · have hp₁ : p.1.1 0 < εc := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₃ : p.1.1 0 < εi :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      rw [comp_apply, hiout₁ p hp₁, hkout₁₂ (p.1, cylinderMap N k₁ p.2) hp₃,
        cylinderMap_cylinderMap]
    · have hp₁ : p.1.1 0 < εc := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₂ : p.1.1 0 < εf :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
      have hp₃ : p.1.1 0 < εi :=
        lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      have hc : p.2 ∈ range (cylinderMap N k₁) ∪ range (cylinderMap N k₂) :=
        hN.range_union.symm ▸ mem_univ p.2
      obtain ⟨t, c⟩ := p
      rcases hc with ⟨c', rfl⟩ | ⟨c', rfl⟩
      · rw [← hlout₂ (t, c') hp₂, hd₂, hiout₂ (t, c') hp₁,
          hkout₁₂ (t, cylinderMap N k₂ c') hp₃, hN₁]
      · rw [← hlout₃ (t, c') hp₂, hd₃, hkout₃ (t, c') hp₃, hN₂]

/-- **The vertical composition of classes is associative.**  For an identification `k₁`, `k₂`
of two stacked segments with one, if `fg` is the vertical composite of `f` and `g`, and `gh`
that of `g` and `h`, then every vertical composite of `fg` and `h` is a vertical composite of
`f` and `gh`. -/
theorem Class.IsVComp.assoc
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    {f : Class S T} {g : Class T U} {h : Class U V} {fg : Class S U} {gh : Class T V}
    {x : Class S V} (hfg : Class.IsVComp k₁ k₂ f g fg) (hgh : Class.IsVComp k₁ k₂ g h gh)
    (hx : Class.IsVComp k₁ k₂ fg h x) : Class.IsVComp k₁ k₂ f gh x := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₃, rfl⟩ := h.exists_rep
  obtain ⟨X₁₂, i₁, i₂, h₁₂⟩ := exists_isVGluing hM hN W₁ W₂
  obtain ⟨X₂₃, l₂, l₃, h₂₃⟩ := exists_isVGluing hM hN W₂ W₃
  obtain ⟨Z, k₁₂, k₃, hZ⟩ := exists_isVGluing hM hN X₁₂ W₃
  have e₁ : Class.mk X₁₂ = fg :=
    Class.IsVComp.unique ⟨W₁, W₂, X₁₂, i₁, i₂, rfl, rfl, rfl, h₁₂⟩ hfg
  have e₂ : Class.mk X₂₃ = gh :=
    Class.IsVComp.unique ⟨W₂, W₃, X₂₃, l₂, l₃, rfl, rfl, rfl, h₂₃⟩ hgh
  have e₃ : Class.mk Z = x :=
    Class.IsVComp.unique ⟨X₁₂, W₃, Z, k₁₂, k₃, e₁, rfl, rfl, hZ⟩ hx
  obtain ⟨d, -, -, hd⟩ := h₁₂.exists_assoc h₂₃ hZ (isGluing_cylinderMap_assocSegment hM)
    (isGluing_cylinderMap_assocSegment hN) (cylinderMap_assocSegment_left hM)
    (cylinderMap_assocSegment_right hM) (cylinderMap_assocSegment_left hN)
    (cylinderMap_assocSegment_right hN)
  exact Class.IsVComp.of_segments ⟨W₁, X₂₃, Z, _, d, rfl, e₂, e₃, hd⟩ hM hN

end TwoBordism

end BordismB

end

end Unoriented
