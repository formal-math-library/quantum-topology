/-
The dimension of a smooth stack.
-/
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.CommonRestriction
import Canon.Lemmas.ClassicalLanglands.RelativeDimensionUnique

/-!
# The dimension of a smooth stack is unique

## Main results

* `CategoryTheory.Functor.IsSmoothOfDimension.unique`: the dimension of a stack with a family.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands

namespace CategoryTheory.Functor

/-- **The dimension of a smooth stack is unique**, if it has a family over a nonempty base. -/
theorem IsSmoothOfDimension.unique {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳]
    {p : 𝒳 ⥤ Over B} [p.IsFiberedInGroupoids] {d d' : ℤ} (h : p.IsSmoothOfDimension d)
    (h' : p.IsSmoothOfDimension d') (a : 𝒳) [Nonempty (p.obj a).left] : d = d' := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨y, hy, h'⟩ := h'
  obtain ⟨c, φ, ψ, -, -, hs⟩ := hy a
  obtain ⟨v, -⟩ := hs.surj (Classical.arbitrary (p.obj a).left)
  obtain ⟨y', j', r', n', -, ⟨v', -⟩, hr', hn', rfl⟩ := h' ((p.map φ).left v)
  obtain ⟨c', φ', ψ', -, -, hs'⟩ := hx y'
  obtain ⟨u, -⟩ := hs'.surj v'
  obtain ⟨x', j, r, n, -, hu, hr, hn, rfl⟩ := h ((p.map φ').left u)
  obtain ⟨e, he, ⟨l⟩, ⟨m⟩⟩ := exists_common_restriction φ' j ⟨_, ⟨u, rfl⟩, hu⟩
  obtain ⟨b, f, g, ⟨hb⟩, hg⟩ := hr y'
  obtain ⟨b', g', f', ⟨hb'⟩, hf'⟩ := hr' x'
  let q : b ≅ b' := hb.conePointUniqueUpToIso (BinaryFan.isLimitFlip hb')
  have : IsIso (p.map q.hom).left := inferInstanceAs (IsIso ((p ⋙ Over.forget _).map q.hom))
  obtain ⟨t, -⟩ := BinaryFan.IsLimit.lift' hb m (l ≫ ψ')
  have : Nonempty (p.obj b).left := he.map (p.map t).left
  have h₁ : SmoothOfRelativeDimension (r + n') (p.obj b).hom :=
    Over.w (p.map g) ▸ smoothOfRelativeDimension_comp r n' (p.map g).left (p.obj y').hom
  have h₂ : SmoothOfRelativeDimension (r' + n) (p.obj b').hom :=
    Over.w (p.map f') ▸ smoothOfRelativeDimension_comp r' n (p.map f').left (p.obj x').hom
  have h₃ : SmoothOfRelativeDimension (0 + (r' + n)) (p.obj b).hom :=
    Over.w (p.map q.hom) ▸ smoothOfRelativeDimension_comp 0 _ (p.map q.hom).left (p.obj b').hom
  have := SmoothOfRelativeDimension.unique _ h₁ h₃
  omega

end CategoryTheory.Functor
