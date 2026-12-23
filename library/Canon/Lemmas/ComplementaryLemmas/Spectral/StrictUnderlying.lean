import Canon.Lemmas.ComplementaryLemmas.Spectral.LatticePowerMonoid
import Canon.Lemmas.ComplementaryLemmas.Spectral.StrictAbelianSchemes

/-!
# Preservation of finite products and nerve maps
-/

universe v u

open CategoryTheory Limits AlgebraicGeometry SSet Simplicial Opposite ComplementaryLemmas.NerveMonoids

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- A functor whose nerve preserves finite products preserves them. -/
theorem limits_preservesFiniteProducts_of_nerveMap {D D' : Type (max u v)} [Category.{v} D]
    [Category.{v} D'] {F : D ⥤ D'} (h : SSet.PreservesFiniteProducts (nerveMap F)) :
    Limits.PreservesFiniteProducts F := by
  let φ := SSet.nerveOppositeIso D
  let ψ := SSet.nerveOppositeIso D'
  have e : nerveMap F.op ≫ ψ.hom = φ.hom ≫ opFunctor.map (nerveMap F) := rfl
  have := (InfinityCat.preservesFiniteCoproducts_nerveMap_iff_limits.{v, u} F.op).1 <| by
    intro K _ _ p c hc
    rw [(Iso.eq_comp_inv ψ).2 e, Category.assoc]
    exact (mapsToColimit_of_isIso φ.hom hc).comp fun c₁ h₁ ↦
      (h K _ c₁ h₁).comp fun c₂ h₂ ↦ mapsToColimit_of_isIso ψ.inv h₂
  exact Limits.preservesFiniteProducts_unop F.op

variable {R : CommRingCat.{u}}

end ComplementaryLemmas.Spectral
