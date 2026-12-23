import Canon.Lemmas.CoendAlgebra.CrossedCoend

/-!
# Maps of `F ⊗ F` with given legs, for the coend of crossed sets

For the coend `F` of the braided category of crossed `G`-sets and relations, whose points are the
pairs `(s, c)` of elements of `G`, a map of `F ⊗ F` is computed on points from its legs on the
free crossed sets.  The bijections of pairs of points that the linked and the nested braids give
are written out.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.CrossedRel

variable {G : Type} [Group G]

/-- A map of `F ⊗ F`, for the coend `F` of crossed sets, with given legs on the free crossed
sets on points of degrees `s₁` and `s₂`, is computed on the points `(s₁, c₁)` and `(s₂, c₂)`
from the legs. -/
theorem rel_of_legs {s₁ s₂ : G} (L : coend G ⊗ coend G ⟶ coend G ⊗ coend G)
    (B : ((orbit s₁)ᘁ ⊗ orbit s₁) ⊗ ((orbit s₂)ᘁ ⊗ orbit s₂) ⟶
      ((orbit s₂)ᘁ ⊗ orbit s₂) ⊗ ((orbit s₁)ᘁ ⊗ orbit s₁))
    (h : (coendι (orbit s₁) ⊗ₘ coendι (orbit s₂)) ≫ L =
      B ≫ (coendι (orbit s₂) ⊗ₘ coendι (orbit s₁)))
    (c₁ c₂ : G) (y : (G × G) × (G × G))
    (hB : ∀ y', Hom.rel B (((1, c₁), (1, c₂)) : (G × G) × (G × G)) y' ↔ y = y')
    (q : CoendPt G × CoendPt G) :
    Hom.rel L ((⟨s₁, c₁⟩, ⟨s₂, c₂⟩) : CoendPt G × CoendPt G) q ↔
      q = (⟨y.1.1 * s₂ * y.1.1⁻¹, y.1.2 * y.1.1⁻¹⟩, ⟨y.2.1 * s₁ * y.2.1⁻¹, y.2.2 * y.2.1⁻¹⟩) := by
  have h' := congrArg (fun f => Hom.rel f (((1, c₁), (1, c₂)) : (G × G) × (G × G)) q) h
  simp only [eq_iff_iff] at h'
  constructor
  · intro hq
    obtain ⟨y', hy, hy₁, hy₂⟩ := h'.1
      ⟨(⟨s₁, c₁⟩, ⟨s₂, c₂⟩),
        ⟨(rel_coendι_orbit s₁ c₁ _).2 rfl, (rel_coendι_orbit s₂ c₂ _).2 rfl⟩, hq⟩
    obtain rfl := (hB y').1 hy
    exact _root_.Prod.ext ((rel_coendι_orbit' _ _ _ _).1 hy₁) ((rel_coendι_orbit' _ _ _ _).1 hy₂)
  · rintro rfl
    obtain ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, hq⟩ := h'.2
      ⟨y, (hB y).2 rfl, (rel_coendι_orbit' _ _ _ _).2 rfl, (rel_coendι_orbit' _ _ _ _).2 rfl⟩
    obtain rfl := (rel_coendι_orbit s₁ c₁ _).1 hq₁
    obtain rfl := (rel_coendι_orbit s₂ c₂ _).1 hq₂
    exact hq

/-- The degree of the second point of a pair `(v, c • v)` with `v` of degree `s`:
`c s c⁻¹`. -/
def CoendPt.target (p : CoendPt G) : G :=
  p.move * p.base * p.move⁻¹

/-- The linked crossing of the coend of crossed sets, on points. -/
def linkedPt (p₁ p₂ : CoendPt G) : CoendPt G × CoendPt G :=
  (⟨p₁.twist * p₂.base * p₁.twist⁻¹, p₁.target * p₂.move * p₁.twist⁻¹⟩,
    ⟨p₁.target * p₂.target⁻¹ * p₁.target⁻¹ * p₁.base * (p₁.target * p₂.target * p₁.target⁻¹),
      p₁.move * (p₁.target * p₂.target * p₁.target⁻¹)⟩)

/-- The nested crossing of the coend of crossed sets, on points. -/
def nestedPt (p₁ p₂ : CoendPt G) : CoendPt G × CoendPt G :=
  (⟨p₁.twist * p₂.base * p₁.twist⁻¹, p₂.move * p₁.twist⁻¹⟩,
    ⟨p₂.target⁻¹ * p₁.base * p₂.target, p₂.target⁻¹ * p₁.move * p₂.target⟩)

end CategoryTheory.CrossedRel
