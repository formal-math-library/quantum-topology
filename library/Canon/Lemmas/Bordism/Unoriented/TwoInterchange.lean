/-
The interchange law for the vertical and the horizontal gluing of bordisms between bordisms.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoInterchangeCross
import Canon.Lemmas.Bordism.Unoriented.TwoVGlue

/-!
# The interchange law

Let `X₁` be a horizontal gluing of `W₁` and `W₁'`, let `X₂` be a horizontal gluing of `W₂` and
`W₂'`, and let `Z` be a vertical gluing of `X₁` and `X₂`.  Then `Z` is also a horizontal gluing
of a vertical gluing `Y` of `W₁` and `W₂` and a vertical gluing `Y'` of `W₁'` and `W₂'`: the
four pieces are included as before.  So the horizontal composite of two vertical composites of
classes is the vertical composite of the two horizontal composites.

## Main results

* `Unoriented.BordismB.TwoBordism.IsHGluing.exists_of_left_eq_targetCollar_zero` and its three
  companions: a point of a piece of a horizontal gluing which lies on the target (or source)
  face of the gluing lies on the target (or source) face of the piece.
* `Unoriented.BordismB.TwoBordism.IsVGluing.exists_isHGluing`: the interchange law for gluings.
* `Unoriented.BordismB.TwoBordism.Class.IsHComp.interchange`: the interchange law for classes.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P : ClosedManifold m} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  {S T U : BordismB M N} {S' T' U' : BordismB N P} {A B C : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
  {c₁ : U.carrier → C.carrier} {c₂ : U'.carrier → C.carrier}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {W₁' : TwoBordism S' T'} {W₂' : TwoBordism T' U'}
  {X₁ : TwoBordism A B} {X₂ : TwoBordism B C} {Y : TwoBordism S U} {Y' : TwoBordism S' U'}
  {Z : TwoBordism A C}
  {h₁ : W₁.carrier → X₁.carrier} {h₁' : W₁'.carrier → X₁.carrier}
  {h₂ : W₂.carrier → X₂.carrier} {h₂' : W₂'.carrier → X₂.carrier}
  {v₁ : W₁.carrier → Y.carrier} {v₂ : W₂.carrier → Y.carrier}
  {v₁' : W₁'.carrier → Y'.carrier} {v₂' : W₂'.carrier → Y'.carrier}
  {z₁ : X₁.carrier → Z.carrier} {z₂ : X₂.carrier → Z.carrier}

/-- A map out of a Hausdorff space covered by the images of two compact spaces is continuous as
soon as its composites with the two maps into the space are. -/
theorem continuous_of_range_union {A₁ A₂ X Y : Type*} [TopologicalSpace A₁] [CompactSpace A₁]
    [TopologicalSpace A₂] [CompactSpace A₂] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {j₁ : A₁ → X} {j₂ : A₂ → X} {f₁ : A₁ → Y} {f₂ : A₂ → Y} {ψ : X → Y}
    (hcover : range j₁ ∪ range j₂ = univ) (hj₁ : Continuous j₁) (hj₂ : Continuous j₂)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (h₁ : ∀ a, ψ (j₁ a) = f₁ a)
    (h₂ : ∀ b, ψ (j₂ b) = f₂ b) : Continuous ψ := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have key : ψ ⁻¹' C = j₁ '' (f₁ ⁻¹' C) ∪ j₂ '' (f₂ ⁻¹' C) := by
    ext x
    have hx : x ∈ range j₁ ∪ range j₂ := hcover ▸ mem_univ x
    constructor
    · intro hxC
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨w, by simpa only [mem_preimage, h₁] using hxC, rfl⟩
      · exact Or.inr ⟨w, by simpa only [mem_preimage, h₂] using hxC, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · simpa only [mem_preimage, h₁] using hw
      · simpa only [mem_preimage, h₂] using hw
  rw [key]
  exact (hj₁.isClosedMap _ (hC.preimage hf₁)).union (hj₂.isClosedMap _ (hC.preimage hf₂))

section Faces

variable (hX₁ : IsHGluing W₁ W₁' X₁ a₁ a₂ b₁ b₂ h₁ h₁')
include hX₁

/-- The first piece of a horizontal gluing carries its target face into the target face of the
gluing, by the presentation of the target. -/
theorem IsHGluing.left_targetCollar_zero (q : T.carrier) :
    h₁ (W₁.targetCollar (halfLineMk 0, q)) = X₁.targetCollar (halfLineMk 0, b₁ q) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨ε, hε, -, -, ht, -⟩, -, -⟩ := hX₁
  exact ht (halfLineMk 0, q) (halfLineMk_zero_lt hε q)

/-- The second piece of a horizontal gluing carries its target face into the target face of the
gluing, by the presentation of the target. -/
theorem IsHGluing.right_targetCollar_zero (q : T'.carrier) :
    h₁' (W₁'.targetCollar (halfLineMk 0, q)) = X₁.targetCollar (halfLineMk 0, b₂ q) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨ε, hε, -, -, -, ht⟩, -, -⟩ := hX₁
  exact ht (halfLineMk 0, q) (halfLineMk_zero_lt hε q)

/-- The first piece of a horizontal gluing carries its source face into the source face of the
gluing, by the presentation of the source. -/
theorem IsHGluing.left_sourceCollar_zero (p : S.carrier) :
    h₁ (W₁.sourceCollar (halfLineMk 0, p)) = X₁.sourceCollar (halfLineMk 0, a₁ p) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨ε, hε, hs, -, -, -⟩, -, -⟩ := hX₁
  exact hs (halfLineMk 0, p) (halfLineMk_zero_lt hε p)

/-- The second piece of a horizontal gluing carries its source face into the source face of the
gluing, by the presentation of the source. -/
theorem IsHGluing.right_sourceCollar_zero (p : S'.carrier) :
    h₁' (W₁'.sourceCollar (halfLineMk 0, p)) = X₁.sourceCollar (halfLineMk 0, a₂ p) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨ε, hε, -, hs, -, -⟩, -, -⟩ := hX₁
  exact hs (halfLineMk 0, p) (halfLineMk_zero_lt hε p)

/-- A point of the first piece of a horizontal gluing which lies on the target face of the
gluing lies on the target face of the piece. -/
theorem IsHGluing.exists_of_left_eq_targetCollar_zero {w : W₁.carrier} {b : B.carrier}
    (hw : h₁ w = X₁.targetCollar (halfLineMk 0, b)) :
    ∃ q : T.carrier, b = b₁ q ∧ w = W₁.targetCollar (halfLineMk 0, q) := by
  have F := hX₁.left_targetCollar_zero
  have F' := hX₁.right_targetCollar_zero
  obtain ⟨⟨-, hB⟩, -, ⟨hi, -⟩, ⟨-, hiff⟩, -⟩ := hX₁
  have hb : b ∈ range b₁ ∪ range b₂ := hB.range_union ▸ mem_univ b
  rcases hb with ⟨q, rfl⟩ | ⟨q', rfl⟩
  · exact ⟨q, rfl, hi (hw.trans (F q).symm)⟩
  · obtain ⟨c, -, hc⟩ := (hiff _ _).1 (hw.trans (F' q').symm)
    obtain ⟨δ, hδ, H⟩ := W₁'.exists_of_inCollar_eq_targetCollar_zero
    obtain ⟨x, -, rfl⟩ := H _ c q' (halfLineMk_zero_coord_lt hδ) hc.symm
    have e : b₁ (T.outCollar (halfLineMk 0, x)) = b₂ (T'.inCollar (halfLineMk 0, x)) :=
      (hB.eq_iff _ _).2 ⟨x, rfl, rfl⟩
    exact ⟨T.outCollar (halfLineMk 0, x), e.symm, hi (by rw [hw, ← e, F])⟩

/-- A point of the second piece of a horizontal gluing which lies on the target face of the
gluing lies on the target face of the piece. -/
theorem IsHGluing.exists_of_right_eq_targetCollar_zero {w : W₁'.carrier} {b : B.carrier}
    (hw : h₁' w = X₁.targetCollar (halfLineMk 0, b)) :
    ∃ q : T'.carrier, b = b₂ q ∧ w = W₁'.targetCollar (halfLineMk 0, q) := by
  have F := hX₁.left_targetCollar_zero
  have F' := hX₁.right_targetCollar_zero
  obtain ⟨⟨-, hB⟩, -, ⟨-, hi⟩, ⟨-, hiff⟩, -⟩ := hX₁
  have hb : b ∈ range b₁ ∪ range b₂ := hB.range_union ▸ mem_univ b
  rcases hb with ⟨q, rfl⟩ | ⟨q', rfl⟩
  · obtain ⟨c, hc, -⟩ := (hiff _ _).1 ((F q).trans hw.symm)
    obtain ⟨δ, hδ, H⟩ := W₁.exists_of_outCollar_eq_targetCollar_zero
    obtain ⟨y, -, rfl⟩ := H _ c q (halfLineMk_zero_coord_lt hδ) hc.symm
    have e : b₁ (T.outCollar (halfLineMk 0, y)) = b₂ (T'.inCollar (halfLineMk 0, y)) :=
      (hB.eq_iff _ _).2 ⟨y, rfl, rfl⟩
    exact ⟨T'.inCollar (halfLineMk 0, y), e, hi (by rw [hw, e, F'])⟩
  · exact ⟨q', rfl, hi (hw.trans (F' q').symm)⟩

/-- A point of the first piece of a horizontal gluing which lies on the source face of the
gluing lies on the source face of the piece. -/
theorem IsHGluing.exists_of_left_eq_sourceCollar_zero {w : W₁.carrier} {a : A.carrier}
    (hw : h₁ w = X₁.sourceCollar (halfLineMk 0, a)) :
    ∃ p : S.carrier, a = a₁ p ∧ w = W₁.sourceCollar (halfLineMk 0, p) := by
  have F := hX₁.left_sourceCollar_zero
  have F' := hX₁.right_sourceCollar_zero
  obtain ⟨⟨hA, -⟩, -, ⟨hi, -⟩, ⟨-, hiff⟩, -⟩ := hX₁
  have ha : a ∈ range a₁ ∪ range a₂ := hA.range_union ▸ mem_univ a
  rcases ha with ⟨p, rfl⟩ | ⟨p', rfl⟩
  · exact ⟨p, rfl, hi (hw.trans (F p).symm)⟩
  · obtain ⟨c, -, hc⟩ := (hiff _ _).1 (hw.trans (F' p').symm)
    obtain ⟨δ, hδ, H⟩ := W₁'.exists_of_inCollar_eq_sourceCollar_zero
    obtain ⟨x, -, rfl⟩ := H _ c p' (halfLineMk_zero_coord_lt hδ) hc.symm
    have e : a₁ (S.outCollar (halfLineMk 0, x)) = a₂ (S'.inCollar (halfLineMk 0, x)) :=
      (hA.eq_iff _ _).2 ⟨x, rfl, rfl⟩
    exact ⟨S.outCollar (halfLineMk 0, x), e.symm, hi (by rw [hw, ← e, F])⟩

/-- A point of the second piece of a horizontal gluing which lies on the source face of the
gluing lies on the source face of the piece. -/
theorem IsHGluing.exists_of_right_eq_sourceCollar_zero {w : W₁'.carrier} {a : A.carrier}
    (hw : h₁' w = X₁.sourceCollar (halfLineMk 0, a)) :
    ∃ p : S'.carrier, a = a₂ p ∧ w = W₁'.sourceCollar (halfLineMk 0, p) := by
  have F := hX₁.left_sourceCollar_zero
  have F' := hX₁.right_sourceCollar_zero
  obtain ⟨⟨hA, -⟩, -, ⟨-, hi⟩, ⟨-, hiff⟩, -⟩ := hX₁
  have ha : a ∈ range a₁ ∪ range a₂ := hA.range_union ▸ mem_univ a
  rcases ha with ⟨p, rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨c, hc, -⟩ := (hiff _ _).1 ((F p).trans hw.symm)
    obtain ⟨δ, hδ, H⟩ := W₁.exists_of_outCollar_eq_sourceCollar_zero
    obtain ⟨y, -, rfl⟩ := H _ c p (halfLineMk_zero_coord_lt hδ) hc.symm
    have e : a₁ (S.outCollar (halfLineMk 0, y)) = a₂ (S'.inCollar (halfLineMk 0, y)) :=
      (hA.eq_iff _ _).2 ⟨y, rfl, rfl⟩
    exact ⟨S'.inCollar (halfLineMk 0, y), e, hi (by rw [hw, e, F'])⟩
  · exact ⟨p', rfl, hi (hw.trans (F' p').symm)⟩

end Faces

/-- **The interchange law for gluings.**  If `X₁` is a horizontal gluing of `W₁` and `W₁'`,
`X₂` a horizontal gluing of `W₂` and `W₂'`, and `Z` a vertical gluing of `X₁` and `X₂`, then `Z`
is a horizontal gluing of any vertical gluing `Y` of `W₁` and `W₂` and any vertical gluing `Y'`
of `W₁'` and `W₂'`, by the maps which include the four pieces as before. -/
theorem IsVGluing.exists_isHGluing (hY : IsVGluing k₁ k₂ W₁ W₂ Y v₁ v₂)
    (hX₁ : IsHGluing W₁ W₁' X₁ a₁ a₂ b₁ b₂ h₁ h₁')
    (hX₂ : IsHGluing W₂ W₂' X₂ b₁ b₂ c₁ c₂ h₂ h₂') (hY' : IsVGluing k₁ k₂ W₁' W₂' Y' v₁' v₂')
    (hZ : IsVGluing k₁ k₂ X₁ X₂ Z z₁ z₂) :
    ∃ (e : Y.carrier → Z.carrier) (e' : Y'.carrier → Z.carrier),
      (∀ w, e (v₁ w) = z₁ (h₁ w)) ∧ (∀ w, e (v₂ w) = z₂ (h₂ w)) ∧
      (∀ w, e' (v₁' w) = z₁ (h₁' w)) ∧ (∀ w, e' (v₂' w) = z₂ (h₂' w)) ∧
      IsHGluing Y Y' Z a₁ a₂ c₁ c₂ e e' := by
  have hY₀ := hY
  have hY₀' := hY'
  have hZ₀ := hZ
  have hX₁₀ := hX₁
  have hX₂₀ := hX₂
  obtain ⟨⟨hv₁c, hv₂c⟩, ⟨hv₁i, hv₂i⟩, ⟨hvcov, hviff⟩, hvloc₁, hvloc₂, hvbi, ⟨εa, hεa, hvsrc⟩,
    ⟨εb, hεb, hvtgt⟩, hM, hN, εc, hεc, hvin₁, hvin₂, hvout₁, hvout₂⟩ := hY
  obtain ⟨⟨hv₁c', hv₂c'⟩, ⟨hv₁i', hv₂i'⟩, ⟨hvcov', hviff'⟩, hvloc₁', hvloc₂', hvbi',
    ⟨εa', hεa', hvsrc'⟩, ⟨εb', hεb', hvtgt'⟩, -, hP, εc', hεc', hvin₁', hvin₂', hvout₁',
    hvout₂'⟩ := hY'
  obtain ⟨⟨hz₁c, hz₂c⟩, ⟨hz₁i, hz₂i⟩, ⟨hzcov, hziff⟩, hzloc₁, hzloc₂, hzbi, ⟨εd, hεd, hzsrc⟩,
    ⟨εe, hεe, hztgt⟩, -, -, εf, hεf, hzin₁, hzin₂, hzout₁, hzout₂⟩ := hZ
  obtain ⟨⟨hA, hB⟩, ⟨hh₁c, hh₁c'⟩, ⟨hh₁i, hh₁i'⟩, ⟨hh₁cov, hh₁iff⟩, hh₁loc, hh₁loc', hh₁bi,
    ⟨ε₁, hε₁, hh₁src, hh₁src', hh₁tgt, hh₁tgt'⟩, ⟨ε₁i, hε₁i, hh₁in⟩, ε₁o, hε₁o, hh₁out⟩ := hX₁
  obtain ⟨⟨-, hC⟩, ⟨hh₂c, hh₂c'⟩, ⟨hh₂i, hh₂i'⟩, ⟨hh₂cov, hh₂iff⟩, hh₂loc, hh₂loc', hh₂bi,
    ⟨ε₂, hε₂, hh₂src, hh₂src', hh₂tgt, hh₂tgt'⟩, ⟨ε₂i, hε₂i, hh₂in⟩, ε₂o, hε₂o, hh₂out⟩ := hX₂
  -- the faces of the horizontal gluings along the seam of `Z`
  have F₁ := hX₁₀.left_targetCollar_zero
  have F₁' := hX₁₀.right_targetCollar_zero
  have F₂ := hX₂₀.left_sourceCollar_zero
  have F₂' := hX₂₀.right_sourceCollar_zero
  have K₁ : ∀ (w : W₁.carrier) (b : B.carrier), h₁ w = X₁.targetCollar (halfLineMk 0, b) →
      ∃ q : T.carrier, b = b₁ q ∧ w = W₁.targetCollar (halfLineMk 0, q) :=
    fun _ _ hw => hX₁₀.exists_of_left_eq_targetCollar_zero hw
  have K₁' : ∀ (w : W₁'.carrier) (b : B.carrier), h₁' w = X₁.targetCollar (halfLineMk 0, b) →
      ∃ q : T'.carrier, b = b₂ q ∧ w = W₁'.targetCollar (halfLineMk 0, q) :=
    fun _ _ hw => hX₁₀.exists_of_right_eq_targetCollar_zero hw
  have K₂ : ∀ (w : W₂.carrier) (b : B.carrier), h₂ w = X₂.sourceCollar (halfLineMk 0, b) →
      ∃ q : T.carrier, b = b₁ q ∧ w = W₂.sourceCollar (halfLineMk 0, q) :=
    fun _ _ hw => hX₂₀.exists_of_left_eq_sourceCollar_zero hw
  have K₂' : ∀ (w : W₂'.carrier) (b : B.carrier), h₂' w = X₂.sourceCollar (halfLineMk 0, b) →
      ∃ q : T'.carrier, b = b₂ q ∧ w = W₂'.sourceCollar (halfLineMk 0, q) :=
    fun _ _ hw => hX₂₀.exists_of_right_eq_sourceCollar_zero hw
  -- the sides of the vertical gluings over `N`
  have O₁ : ∀ c, v₁ (W₁.outCollar (halfLineMk 0, c)) =
      Y.outCollar (halfLineMk 0, cylinderMap N k₁ c) :=
    fun c => hvout₁ (halfLineMk 0, c) (halfLineMk_zero_lt hεc c)
  have O₂ : ∀ c, v₂ (W₂.outCollar (halfLineMk 0, c)) =
      Y.outCollar (halfLineMk 0, cylinderMap N k₂ c) :=
    fun c => hvout₂ (halfLineMk 0, c) (halfLineMk_zero_lt hεc c)
  have I₁ : ∀ c, v₁' (W₁'.inCollar (halfLineMk 0, c)) =
      Y'.inCollar (halfLineMk 0, cylinderMap N k₁ c) :=
    fun c => hvin₁' (halfLineMk 0, c) (halfLineMk_zero_lt hεc' c)
  have I₂ : ∀ c, v₂' (W₂'.inCollar (halfLineMk 0, c)) =
      Y'.inCollar (halfLineMk 0, cylinderMap N k₂ c) :=
    fun c => hvin₂' (halfLineMk 0, c) (halfLineMk_zero_lt hεc' c)
  have hcorner : ∀ y : N.carrier,
      cylinderMap N k₁ ((BordismB.cylinder N).outCollar (halfLineMk 0, y)) =
        cylinderMap N k₂ ((BordismB.cylinder N).inCollar (halfLineMk 0, y)) :=
    fun y => (hN.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  -- the two comparison maps
  obtain ⟨e, he₁, he₂⟩ := exists_comparison_of_range_union (f₁ := fun a => z₁ (h₁ a))
    (f₂ := fun a => z₂ (h₂ a)) hvcov hv₁i hv₂i (by
      intro a b hab
      obtain ⟨q, rfl, rfl⟩ := (hviff a b).1 hab
      show z₁ (h₁ _) = z₂ (h₂ _)
      rw [F₁ q, F₂ q]
      exact (hziff _ _).2 ⟨b₁ q, rfl, rfl⟩)
  obtain ⟨e', he₁', he₂'⟩ := exists_comparison_of_range_union (f₁ := fun a => z₁ (h₁' a))
    (f₂ := fun a => z₂ (h₂' a)) hvcov' hv₁i' hv₂i' (by
      intro a b hab
      obtain ⟨q, rfl, rfl⟩ := (hviff' a b).1 hab
      show z₁ (h₁' _) = z₂ (h₂' _)
      rw [F₁' q, F₂' q]
      exact (hziff _ _).2 ⟨b₂ q, rfl, rfl⟩)
  have he₁ : ∀ w, e (v₁ w) = z₁ (h₁ w) := he₁
  have he₂ : ∀ w, e (v₂ w) = z₂ (h₂ w) := he₂
  have he₁' : ∀ w, e' (v₁' w) = z₁ (h₁' w) := he₁'
  have he₂' : ∀ w, e' (v₂' w) = z₂ (h₂' w) := he₂'
  have hec : Continuous e := continuous_of_range_union hvcov hv₁c hv₂c (hz₁c.comp hh₁c)
    (hz₂c.comp hh₂c) he₁ he₂
  have hec' : Continuous e' := continuous_of_range_union hvcov' hv₁c' hv₂c' (hz₁c.comp hh₁c')
    (hz₂c.comp hh₂c') he₁' he₂'
  have hei : Injective e := by
    have key : ∀ w w', z₁ (h₁ w) = z₂ (h₂ w') → v₁ w = v₂ w' := by
      intro w w' hww
      obtain ⟨b, hb₁, hb₂⟩ := (hziff _ _).1 hww
      obtain ⟨q, rfl, rfl⟩ := K₁ w b hb₁
      obtain ⟨q₂, hq₂, rfl⟩ := K₂ w' _ hb₂
      rw [hB.injective_left hq₂]
      exact (hviff _ _).2 ⟨q₂, rfl, rfl⟩
    intro x x' hxx
    have hx : x ∈ range v₁ ∪ range v₂ := hvcov ▸ mem_univ x
    have hx' : x' ∈ range v₁ ∪ range v₂ := hvcov ▸ mem_univ x'
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rcases hx' with ⟨w', rfl⟩ | ⟨w', rfl⟩
    · rw [he₁, he₁] at hxx
      exact congrArg v₁ (hh₁i (hz₁i hxx))
    · rw [he₁, he₂] at hxx
      exact key w w' hxx
    · rw [he₂, he₁] at hxx
      exact (key w' w hxx.symm).symm
    · rw [he₂, he₂] at hxx
      exact congrArg v₂ (hh₂i (hz₂i hxx))
  have hei' : Injective e' := by
    have key : ∀ w w', z₁ (h₁' w) = z₂ (h₂' w') → v₁' w = v₂' w' := by
      intro w w' hww
      obtain ⟨b, hb₁, hb₂⟩ := (hziff _ _).1 hww
      obtain ⟨q, rfl, rfl⟩ := K₁' w b hb₁
      obtain ⟨q₂, hq₂, rfl⟩ := K₂' w' _ hb₂
      rw [hB.injective_right hq₂]
      exact (hviff' _ _).2 ⟨q₂, rfl, rfl⟩
    intro x x' hxx
    have hx : x ∈ range v₁' ∪ range v₂' := hvcov' ▸ mem_univ x
    have hx' : x' ∈ range v₁' ∪ range v₂' := hvcov' ▸ mem_univ x'
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rcases hx' with ⟨w', rfl⟩ | ⟨w', rfl⟩
    · rw [he₁', he₁'] at hxx
      exact congrArg v₁' (hh₁i' (hz₁i hxx))
    · rw [he₁', he₂'] at hxx
      exact key w w' hxx
    · rw [he₂', he₁'] at hxx
      exact (key w' w hxx.symm).symm
    · rw [he₂', he₂'] at hxx
      exact congrArg v₂' (hh₂i' (hz₂i hxx))
  -- the first comparison map at the seam of `Y`, off the side over `N`
  have hseam : ∀ q : T.carrier, q ∉ T.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ e
        (v₁ (W₁.targetCollar (halfLineMk 0, q))) := by
    intro q hq
    have hb0 : verticalBicollar W₁ W₂ v₁ v₂ (0, q) = v₁ (W₁.targetCollar (halfLineMk 0, q)) := by
      simp [verticalBicollar]
    rw [← hb0]
    have hprod : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞
        (Prod.map (id : ℝ → ℝ) b₁) ((0 : ℝ), q) :=
      IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0)
        (hB.isLocalDiffeomorphAt_left q hq)
    refine isLocalDiffeomorphAt_of_eventually_comp_eq (hvbi q)
      (hprod.comp _ _ (hzbi (b₁ q))) ?_
    have hU : ∀ᶠ u : ℝ × T.carrier in 𝓝 ((0 : ℝ), q), u.1 ∈ Ioo (-ε₁) ε₂ :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hε₁) hε₂)
    filter_upwards [hU] with u hu
    simp only [verticalBicollar, comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    split_ifs with hs
    · rw [he₁, hh₁tgt]
      rw [halfLineMk_coord_eq]
      exact max_lt (by linarith [hu.1]) hε₁
    · rw [he₂, hh₂src]
      rw [halfLineMk_coord_eq]
      exact max_lt hu.2 hε₂
  -- the second comparison map at the seam of `Y'`, off the side over `N`
  have hseam' : ∀ q : T'.carrier, q ∉ T'.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ e'
        (v₁' (W₁'.targetCollar (halfLineMk 0, q))) := by
    intro q hq
    have hb0 : verticalBicollar W₁' W₂' v₁' v₂' (0, q) =
        v₁' (W₁'.targetCollar (halfLineMk 0, q)) := by
      simp [verticalBicollar]
    rw [← hb0]
    have hprod : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞
        (Prod.map (id : ℝ → ℝ) b₂) ((0 : ℝ), q) :=
      IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0)
        (hB.isLocalDiffeomorphAt_right q hq)
    refine isLocalDiffeomorphAt_of_eventually_comp_eq (hvbi' q)
      (hprod.comp _ _ (hzbi (b₂ q))) ?_
    have hU : ∀ᶠ u : ℝ × T'.carrier in 𝓝 ((0 : ℝ), q), u.1 ∈ Ioo (-ε₁) ε₂ :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hε₁) hε₂)
    filter_upwards [hU] with u hu
    simp only [verticalBicollar, comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    split_ifs with hs
    · rw [he₁', hh₁tgt']
      rw [halfLineMk_coord_eq]
      exact max_lt (by linarith [hu.1]) hε₁
    · rw [he₂', hh₂src']
      rw [halfLineMk_coord_eq]
      exact max_lt hu.2 hε₂
  refine ⟨e, e', he₁, he₂, he₁', he₂', ⟨hA, hC⟩, ⟨hec, hec'⟩, ⟨hei, hei'⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- the two pieces cover
    refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ range z₁ ∪ range z₂ := hzcov ▸ mem_univ x
    rcases hx with ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩
    · have hx' : x₁ ∈ range h₁ ∪ range h₁' := hh₁cov ▸ mem_univ x₁
      rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨v₁ w, he₁ w⟩
      · exact Or.inr ⟨v₁' w, he₁' w⟩
    · have hx' : x₂ ∈ range h₂ ∪ range h₂' := hh₂cov ▸ mem_univ x₂
      rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨v₂ w, he₂ w⟩
      · exact Or.inr ⟨v₂' w, he₂' w⟩
  · -- the two pieces meet along the side over `N`
    intro w w'
    constructor
    · intro hww
      have hw : w ∈ range v₁ ∪ range v₂ := hvcov ▸ mem_univ w
      have hw' : w' ∈ range v₁' ∪ range v₂' := hvcov' ▸ mem_univ w'
      rcases hw with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases hw' with ⟨u', rfl⟩ | ⟨u', rfl⟩
      · rw [he₁, he₁'] at hww
        obtain ⟨c, rfl, rfl⟩ := (hh₁iff _ _).1 (hz₁i hww)
        exact ⟨cylinderMap N k₁ c, O₁ c, I₁ c⟩
      · rw [he₁, he₂'] at hww
        obtain ⟨b, hb₁, hb₂⟩ := (hziff _ _).1 hww
        obtain ⟨q, rfl, rfl⟩ := K₁ u b hb₁
        obtain ⟨q', hq', rfl⟩ := K₂' u' _ hb₂
        obtain ⟨y, rfl, rfl⟩ := (hB.eq_iff _ _).1 hq'
        refine ⟨cylinderMap N k₁ ((BordismB.cylinder N).outCollar (halfLineMk 0, y)), ?_, ?_⟩
        · rw [W₁.targetCollar_outCollar_zero, O₁]
        · rw [W₂'.sourceCollar_inCollar_zero, I₂, hcorner]
      · rw [he₂, he₁'] at hww
        obtain ⟨b, hb₁, hb₂⟩ := (hziff _ _).1 hww.symm
        obtain ⟨q', rfl, rfl⟩ := K₁' u' b hb₁
        obtain ⟨q, hq, rfl⟩ := K₂ u _ hb₂
        obtain ⟨y, rfl, rfl⟩ := (hB.eq_iff _ _).1 hq.symm
        refine ⟨cylinderMap N k₂ ((BordismB.cylinder N).inCollar (halfLineMk 0, y)), ?_, ?_⟩
        · rw [W₂.sourceCollar_outCollar_zero, O₂]
        · rw [W₁'.targetCollar_inCollar_zero, I₁, hcorner]
      · rw [he₂, he₂'] at hww
        obtain ⟨c, rfl, rfl⟩ := (hh₂iff _ _).1 (hz₂i hww)
        exact ⟨cylinderMap N k₂ c, O₂ c, I₂ c⟩
    · rintro ⟨c, rfl, rfl⟩
      have hc : c ∈ range (cylinderMap N k₁) ∪ range (cylinderMap N k₂) :=
        hN.range_union ▸ mem_univ c
      rcases hc with ⟨c₀, rfl⟩ | ⟨c₀, rfl⟩
      · rw [← O₁, ← I₁, he₁, he₁']
        exact congrArg z₁ ((hh₁iff _ _).2 ⟨c₀, rfl, rfl⟩)
      · rw [← O₂, ← I₂, he₂, he₂']
        exact congrArg z₂ ((hh₂iff _ _).2 ⟨c₀, rfl, rfl⟩)
  · -- the first piece off its side over `N`
    intro w hw
    have hw' : w ∈ range v₁ ∪ range v₂ := hvcov ▸ mem_univ w
    rcases hw' with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have hout : u ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
        intro hu
        obtain ⟨c, rfl⟩ := (mem_image_halfLine_zero_iff W₁.outCollar u).1 hu
        exact hw ((mem_image_halfLine_zero_iff Y.outCollar _).2 ⟨_, O₁ c⟩)
      by_cases htgt : u ∈ W₁.targetCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (mem_image_halfLine_zero_iff W₁.targetCollar u).1 htgt
        refine hseam q fun hq => hout ?_
        obtain ⟨y, rfl⟩ := (mem_image_halfLine_zero_iff T.outCollar q).1 hq
        exact (mem_image_halfLine_zero_iff W₁.outCollar _).2
          ⟨_, W₁.targetCollar_outCollar_zero y⟩
      · refine isLocalDiffeomorphAt_of_eventually_comp_eq (hvloc₁ u htgt)
          ((hh₁loc u hout).comp _ _ (hzloc₁ (h₁ u) fun hu => htgt ?_))
          (Filter.Eventually.of_forall he₁)
        obtain ⟨b, hb⟩ := (mem_image_halfLine_zero_iff X₁.targetCollar (h₁ u)).1 hu
        obtain ⟨q, -, rfl⟩ := K₁ u b hb
        exact (mem_image_halfLine_zero_iff W₁.targetCollar _).2 ⟨q, rfl⟩
    · have hout : u ∉ W₂.outCollar '' {p | p.1.1 0 = 0} := by
        intro hu
        obtain ⟨c, rfl⟩ := (mem_image_halfLine_zero_iff W₂.outCollar u).1 hu
        exact hw ((mem_image_halfLine_zero_iff Y.outCollar _).2 ⟨_, O₂ c⟩)
      by_cases hsrc : u ∈ W₂.sourceCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (mem_image_halfLine_zero_iff W₂.sourceCollar u).1 hsrc
        rw [← (hviff _ _).2 ⟨q, rfl, rfl⟩]
        refine hseam q fun hq => hout ?_
        obtain ⟨y, rfl⟩ := (mem_image_halfLine_zero_iff T.outCollar q).1 hq
        exact (mem_image_halfLine_zero_iff W₂.outCollar _).2
          ⟨_, W₂.sourceCollar_outCollar_zero y⟩
      · refine isLocalDiffeomorphAt_of_eventually_comp_eq (hvloc₂ u hsrc)
          ((hh₂loc u hout).comp _ _ (hzloc₂ (h₂ u) fun hu => hsrc ?_))
          (Filter.Eventually.of_forall he₂)
        obtain ⟨b, hb⟩ := (mem_image_halfLine_zero_iff X₂.sourceCollar (h₂ u)).1 hu
        obtain ⟨q, -, rfl⟩ := K₂ u b hb
        exact (mem_image_halfLine_zero_iff W₂.sourceCollar _).2 ⟨q, rfl⟩
  · -- the second piece off its side over `N`
    intro w hw
    have hw' : w ∈ range v₁' ∪ range v₂' := hvcov' ▸ mem_univ w
    rcases hw' with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have hin : u ∉ W₁'.inCollar '' {p | p.1.1 0 = 0} := by
        intro hu
        obtain ⟨c, rfl⟩ := (mem_image_halfLine_zero_iff W₁'.inCollar u).1 hu
        exact hw ((mem_image_halfLine_zero_iff Y'.inCollar _).2 ⟨_, I₁ c⟩)
      by_cases htgt : u ∈ W₁'.targetCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (mem_image_halfLine_zero_iff W₁'.targetCollar u).1 htgt
        refine hseam' q fun hq => hin ?_
        obtain ⟨y, rfl⟩ := (mem_image_halfLine_zero_iff T'.inCollar q).1 hq
        exact (mem_image_halfLine_zero_iff W₁'.inCollar _).2
          ⟨_, W₁'.targetCollar_inCollar_zero y⟩
      · refine isLocalDiffeomorphAt_of_eventually_comp_eq (hvloc₁' u htgt)
          ((hh₁loc' u hin).comp _ _ (hzloc₁ (h₁' u) fun hu => htgt ?_))
          (Filter.Eventually.of_forall he₁')
        obtain ⟨b, hb⟩ := (mem_image_halfLine_zero_iff X₁.targetCollar (h₁' u)).1 hu
        obtain ⟨q, -, rfl⟩ := K₁' u b hb
        exact (mem_image_halfLine_zero_iff W₁'.targetCollar _).2 ⟨q, rfl⟩
    · have hin : u ∉ W₂'.inCollar '' {p | p.1.1 0 = 0} := by
        intro hu
        obtain ⟨c, rfl⟩ := (mem_image_halfLine_zero_iff W₂'.inCollar u).1 hu
        exact hw ((mem_image_halfLine_zero_iff Y'.inCollar _).2 ⟨_, I₂ c⟩)
      by_cases hsrc : u ∈ W₂'.sourceCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (mem_image_halfLine_zero_iff W₂'.sourceCollar u).1 hsrc
        rw [← (hviff' _ _).2 ⟨q, rfl, rfl⟩]
        refine hseam' q fun hq => hin ?_
        obtain ⟨y, rfl⟩ := (mem_image_halfLine_zero_iff T'.inCollar q).1 hq
        exact (mem_image_halfLine_zero_iff W₂'.inCollar _).2
          ⟨_, W₂'.sourceCollar_inCollar_zero y⟩
      · refine isLocalDiffeomorphAt_of_eventually_comp_eq (hvloc₂' u hsrc)
          ((hh₂loc' u hin).comp _ _ (hzloc₂ (h₂' u) fun hu => hsrc ?_))
          (Filter.Eventually.of_forall he₂')
        obtain ⟨b, hb⟩ := (mem_image_halfLine_zero_iff X₂.sourceCollar (h₂' u)).1 hu
        obtain ⟨q, -, rfl⟩ := K₂' u b hb
        exact (mem_image_halfLine_zero_iff W₂'.sourceCollar _).2 ⟨q, rfl⟩
  · -- the bicollar of the side over `N`
    intro c
    have hc : c ∈ range (cylinderMap N k₁) ∪ range (cylinderMap N k₂) :=
      hN.range_union ▸ mem_univ c
    have hcross : ∀ y : N.carrier,
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
          (horizontalBicollar Y Y' e e')
          (0, cylinderMap N k₁ ((BordismB.cylinder N).outCollar (halfLineMk 0, y))) :=
      fun y => isLocalDiffeomorphAt_horizontalBicollar_crossing hX₁₀ hX₂₀ hY₀ hY₀' hZ₀ he₁ he₂
        he₁' he₂' y
    rcases hc with ⟨c₀, rfl⟩ | ⟨c₀, rfl⟩
    · by_cases hend : c₀ ∈ (BordismB.cylinder N).outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_image_halfLine_zero_iff _ c₀).1 hend
        exact hcross y
      · have hprod : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)))
            (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞ (Prod.map (id : ℝ → ℝ) (cylinderMap N k₁))
            ((0 : ℝ), c₀) :=
          IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0)
            (hN.isLocalDiffeomorphAt_left c₀ hend)
        have hz : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
            z₁ (horizontalBicollar W₁ W₁' h₁ h₁' ((0 : ℝ), c₀)) := by
          have hb0 : horizontalBicollar W₁ W₁' h₁ h₁' ((0 : ℝ), c₀) =
              h₁ (W₁.outCollar (halfLineMk 0, c₀)) := by
            simp [horizontalBicollar]
          rw [hb0]
          refine hzloc₁ _ fun hu => hend ?_
          obtain ⟨b, hb⟩ := (mem_image_halfLine_zero_iff X₁.targetCollar _).1 hu
          obtain ⟨q, -, hq⟩ := K₁ _ b hb
          obtain ⟨δ, hδ, H⟩ := W₁.exists_of_outCollar_eq_targetCollar_zero
          obtain ⟨y, rfl, -⟩ := H _ c₀ q (halfLineMk_zero_coord_lt hδ) hq
          exact (mem_image_halfLine_zero_iff _ _).2 ⟨y, rfl⟩
        refine isLocalDiffeomorphAt_of_eventually_comp_eq
          (j := Prod.map (id : ℝ → ℝ) (cylinderMap N k₁)) (w := ((0 : ℝ), c₀)) hprod
          ((hh₁bi c₀).comp _ _ hz) ?_
        have hU : ∀ᶠ u : ℝ × (BordismB.cylinder N).carrier in 𝓝 ((0 : ℝ), c₀),
            u.1 ∈ Ioo (-εc) εc' :=
          continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hεc) hεc')
        filter_upwards [hU] with u hu
        simp only [horizontalBicollar, comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
        split_ifs with hs
        · have hp : ((halfLineMk (-u.1), u.2) :
              EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier).1.1 0 < εc := by
            show (halfLineMk (-u.1)).1 0 < εc
            rw [halfLineMk_coord_eq]
            exact max_lt (by linarith [hu.1]) hεc
          have e₁ := hvout₁ (halfLineMk (-u.1), u.2) hp
          simp only at e₁
          rw [← e₁, he₁]
        · have hp : ((halfLineMk u.1, u.2) :
              EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier).1.1 0 < εc' := by
            show (halfLineMk u.1).1 0 < εc'
            rw [halfLineMk_coord_eq]
            exact max_lt hu.2 hεc'
          have e₁ := hvin₁' (halfLineMk u.1, u.2) hp
          simp only at e₁
          rw [← e₁, he₁']
    · by_cases hend : c₀ ∈ (BordismB.cylinder N).inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_image_halfLine_zero_iff _ c₀).1 hend
        rw [← hcorner y]
        exact hcross y
      · have hprod : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)))
            (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞ (Prod.map (id : ℝ → ℝ) (cylinderMap N k₂))
            ((0 : ℝ), c₀) :=
          IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0)
            (hN.isLocalDiffeomorphAt_right c₀ hend)
        have hz : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
            z₂ (horizontalBicollar W₂ W₂' h₂ h₂' ((0 : ℝ), c₀)) := by
          have hb0 : horizontalBicollar W₂ W₂' h₂ h₂' ((0 : ℝ), c₀) =
              h₂ (W₂.outCollar (halfLineMk 0, c₀)) := by
            simp [horizontalBicollar]
          rw [hb0]
          refine hzloc₂ _ fun hu => hend ?_
          obtain ⟨b, hb⟩ := (mem_image_halfLine_zero_iff X₂.sourceCollar _).1 hu
          obtain ⟨q, -, hq⟩ := K₂ _ b hb
          obtain ⟨δ, hδ, H⟩ := W₂.exists_of_outCollar_eq_sourceCollar_zero
          obtain ⟨y, rfl, -⟩ := H _ c₀ q (halfLineMk_zero_coord_lt hδ) hq
          exact (mem_image_halfLine_zero_iff _ _).2 ⟨y, rfl⟩
        refine isLocalDiffeomorphAt_of_eventually_comp_eq
          (j := Prod.map (id : ℝ → ℝ) (cylinderMap N k₂)) (w := ((0 : ℝ), c₀)) hprod
          ((hh₂bi c₀).comp _ _ hz) ?_
        have hU : ∀ᶠ u : ℝ × (BordismB.cylinder N).carrier in 𝓝 ((0 : ℝ), c₀),
            u.1 ∈ Ioo (-εc) εc' :=
          continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hεc) hεc')
        filter_upwards [hU] with u hu
        simp only [horizontalBicollar, comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
        split_ifs with hs
        · have hp : ((halfLineMk (-u.1), u.2) :
              EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier).1.1 0 < εc := by
            show (halfLineMk (-u.1)).1 0 < εc
            rw [halfLineMk_coord_eq]
            exact max_lt (by linarith [hu.1]) hεc
          have e₁ := hvout₂ (halfLineMk (-u.1), u.2) hp
          simp only at e₁
          rw [← e₁, he₂]
        · have hp : ((halfLineMk u.1, u.2) :
              EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier).1.1 0 < εc' := by
            show (halfLineMk u.1).1 0 < εc'
            rw [halfLineMk_coord_eq]
            exact max_lt hu.2 hεc'
          have e₁ := hvin₂' (halfLineMk u.1, u.2) hp
          simp only at e₁
          rw [← e₁, he₂']
  · -- the collars of the source and of the target
    refine ⟨min (min (min εa εa') (min εb εb')) (min (min ε₁ ε₂) (min εd εe)),
      lt_min (lt_min (lt_min hεa hεa') (lt_min hεb hεb'))
        (lt_min (lt_min hε₁ hε₂) (lt_min hεd hεe)),
      fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · have hpa : p.1.1 0 < εa := lt_of_lt_of_le hp
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hpd : p.1.1 0 < εd := lt_of_lt_of_le hp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [← hvsrc p hpa, he₁, hh₁src p hp₁]
      exact hzsrc (p.1, a₁ p.2) hpd
    · have hpa : p.1.1 0 < εa' := lt_of_lt_of_le hp
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hpd : p.1.1 0 < εd := lt_of_lt_of_le hp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [← hvsrc' p hpa, he₁', hh₁src' p hp₁]
      exact hzsrc (p.1, a₂ p.2) hpd
    · have hpb : p.1.1 0 < εb := lt_of_lt_of_le hp
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hp₂ : p.1.1 0 < ε₂ := lt_of_lt_of_le hp
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hpe : p.1.1 0 < εe := lt_of_lt_of_le hp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      rw [← hvtgt p hpb, he₂, hh₂tgt p hp₂]
      exact hztgt (p.1, c₁ p.2) hpe
    · have hpb : p.1.1 0 < εb' := lt_of_lt_of_le hp
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hp₂ : p.1.1 0 < ε₂ := lt_of_lt_of_le hp
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hpe : p.1.1 0 < εe := lt_of_lt_of_le hp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      rw [← hvtgt' p hpb, he₂', hh₂tgt' p hp₂]
      exact hztgt (p.1, c₂ p.2) hpe
  · -- the collar of the side over `M`
    refine ⟨min (min εc εf) (min ε₁i ε₂i), lt_min (lt_min hεc hεf) (lt_min hε₁i hε₂i),
      fun p hp => ?_⟩
    have hpc : p.1.1 0 < εc := lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _))
    have hpf : p.1.1 0 < εf := lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _))
    have hp₁ : p.1.1 0 < ε₁i := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
    have hp₂ : p.1.1 0 < ε₂i := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
    have hc : p.2 ∈ range (cylinderMap M k₁) ∪ range (cylinderMap M k₂) :=
      hM.range_union ▸ mem_univ p.2
    obtain ⟨t, c⟩ := p
    rcases hc with ⟨c', rfl⟩ | ⟨c', rfl⟩
    · rw [← hvin₁ (t, c') hpc, he₁, hh₁in (t, c') hp₁]
      exact hzin₁ (t, c') hpf
    · rw [← hvin₂ (t, c') hpc, he₂, hh₂in (t, c') hp₂]
      exact hzin₂ (t, c') hpf
  · -- the collar of the side over `P`
    refine ⟨min (min εc' εf) (min ε₁o ε₂o), lt_min (lt_min hεc' hεf) (lt_min hε₁o hε₂o),
      fun p hp => ?_⟩
    have hpc : p.1.1 0 < εc' := lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _))
    have hpf : p.1.1 0 < εf := lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _))
    have hp₁ : p.1.1 0 < ε₁o := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
    have hp₂ : p.1.1 0 < ε₂o := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
    have hc : p.2 ∈ range (cylinderMap P k₁) ∪ range (cylinderMap P k₂) :=
      hP.range_union ▸ mem_univ p.2
    obtain ⟨t, c⟩ := p
    rcases hc with ⟨c', rfl⟩ | ⟨c', rfl⟩
    · rw [← hvout₁' (t, c') hpc, he₁', hh₁out (t, c') hp₁]
      exact hzout₁ (t, c') hpf
    · rw [← hvout₂' (t, c') hpc, he₂', hh₂out (t, c') hp₂]
      exact hzout₂ (t, c') hpf

/-- **The interchange law.**  For an identification `k₁`, `k₂` of two stacked segments with one
and presentations of the composite bordisms `A`, `B`, `C`: if `x₁` is the horizontal composite
of `f` and `f'`, `x₂` that of `g` and `g'`, `y` the vertical composite of `f` and `g`, and `y'`
that of `f'` and `g'`, then every vertical composite of `x₁` and `x₂` is the horizontal
composite of `y` and `y'`. -/
theorem Class.IsHComp.interchange
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (hP : IsGluing (BordismB.cylinder P) (BordismB.cylinder P) (BordismB.cylinder P)
      (cylinderMap P k₁) (cylinderMap P k₂))
    {f : Class S T} {g : Class T U} {f' : Class S' T'} {g' : Class T' U'} {x₁ : Class A B}
    {x₂ : Class B C} {y : Class S U} {y' : Class S' U'} {z : Class A C}
    (hx₁ : Class.IsHComp a₁ a₂ b₁ b₂ f f' x₁) (hx₂ : Class.IsHComp b₁ b₂ c₁ c₂ g g' x₂)
    (hy : Class.IsVComp k₁ k₂ f g y) (hy' : Class.IsVComp k₁ k₂ f' g' y')
    (hz : Class.IsVComp k₁ k₂ x₁ x₂ z) : Class.IsHComp a₁ a₂ c₁ c₂ y y' z := by
  obtain ⟨W₁, W₁', X₁, h₁, h₁', rfl, rfl, rfl, hX₁⟩ := hx₁
  obtain ⟨W₂, W₂', X₂, h₂, h₂', rfl, rfl, rfl, hX₂⟩ := hx₂
  obtain ⟨Y, v₁, v₂, hY⟩ := exists_isVGluing hM hN W₁ W₂
  obtain ⟨Y', v₁', v₂', hY'⟩ := exists_isVGluing hN hP W₁' W₂'
  obtain ⟨Z, z₁, z₂, hZ⟩ := exists_isVGluing hM hP X₁ X₂
  have e₁ : Class.mk Y = y :=
    Class.IsVComp.unique ⟨W₁, W₂, Y, v₁, v₂, rfl, rfl, rfl, hY⟩ hy
  have e₂ : Class.mk Y' = y' :=
    Class.IsVComp.unique ⟨W₁', W₂', Y', v₁', v₂', rfl, rfl, rfl, hY'⟩ hy'
  have e₃ : Class.mk Z = z :=
    Class.IsVComp.unique ⟨X₁, X₂, Z, z₁, z₂, rfl, rfl, rfl, hZ⟩ hz
  obtain ⟨e, e', -, -, -, -, hH⟩ := hY.exists_isHGluing hX₁ hX₂ hY' hZ
  exact ⟨Y, Y', Z, e, e', e₁, e₂, e₃, hH⟩

end TwoBordism

end BordismB

end

end Unoriented
