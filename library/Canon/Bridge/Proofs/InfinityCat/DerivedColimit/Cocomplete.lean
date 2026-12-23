import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Colimit
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.DerivedColimit.DiagramComplex
import Canon.Lemmas.InfinityCat.SmallColimits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# Small colimits in the derived infinity-category

A diagram of fibrant complexes indexed by a small simplicial set has a colimit: a fibrant
replacement of the complex of the diagram.

## Main results

* `InfinityCat.exists_isColimitCocone_derived_diagramComplex`: the colimit and its comparison
  with the complex of the diagram.
* `InfinityCat.exists_isColimitCocone_derived_of_small`,
  `InfinityCat.isCocomplete_derivedInfinityCategory`: small colimits exist.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite MonoidalCategory

noncomputable section

namespace InfinityCat

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  {K : SSet.{max u v}}

/-- A diagram in the derived infinity-category has a colimit whose complex receives a monomorphic
quasi-isomorphism from the complex of the diagram. -/
theorem exists_isColimitCocone_derived_diagramComplex
    [HasCoproductsOfShape (Σ a : ℕ, K.nonDegenerate a) A] (p : K ⟶ derivedInfinityCategory A) :
    ∃ (h : K ⊗ Δ[1] ⟶ derivedInfinityCategory A) (x : (derivedInfinityCategory A) _⦋0⦌)
      (i : DiagramComplex.diagramComplex (p ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
        {x | IsFibrantComplex A (x.obj 0)}).ι) ⟶ derivedUnderlying A x),
      ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ Mono i ∧ QuasiIso i := by
  let q := p ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
    {x | IsFibrantComplex A (x.obj 0)}).ι
  obtain ⟨c, hc, -⟩ := DiagramComplex.exists_isUniversal q
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  let i : DiagramComplex.diagramComplex q ⟶ (R.obj (DiagramComplex.diagramComplex q)).obj :=
    η.app _
  have : Mono i := (hη (DiagramComplex.diagramComplex q)).1
  have : QuasiIso i := (hη (DiagramComplex.diagramComplex q)).2
  obtain ⟨h, x, h₀, hh, hx⟩ := exists_isColimitCocone_derived (p := p) c
    ⟨fun {V} _ => hc.eq_zero (Set.mem_univ V), fun {V} _ => hc.exists_comp_eq (Set.mem_univ V)⟩
    (R.obj (DiagramComplex.diagramComplex q)).property i
  exact ⟨h, x, i ≫ eqToHom hx.symm, h₀, hh, mono_comp _ _, inferInstance⟩

omit [IsGrothendieckAbelian.{w} A] in
/-- A Grothendieck abelian category has the coproducts over small index types. -/
theorem hasCoproductsOfShape_of_small [Abelian A] [IsGrothendieckAbelian.{w} A] (J : Type (max u v))
    [Small.{w} J] : HasCoproductsOfShape J A :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink J).symm)

/-- Every diagram indexed by a small simplicial set has a colimit in the derived
infinity-category. -/
theorem exists_isColimitCocone_derived_of_small (hK : ∀ n, Small.{w} (K.obj n))
    (p : K ⟶ derivedInfinityCategory A) :
    ∃ (h : K ⊗ Δ[1] ⟶ derivedInfinityCategory A) (x : (derivedInfinityCategory A) _⦋0⦌),
      ι₀ ≫ h = p ∧ IsColimitCocone h x := by
  have : ∀ a : ℕ, Small.{w} (K.obj (op ⦋a⦌)) := fun a => hK _
  have := hasCoproductsOfShape_of_small.{w} (A := A) (Σ a : ℕ, K.nonDegenerate a)
  obtain ⟨h, x, -, h₀, hh, -⟩ := exists_isColimitCocone_derived_diagramComplex p
  exact ⟨h, x, h₀, hh⟩

variable (A) in
/-- The derived infinity-category of a Grothendieck abelian category is cocomplete. -/
theorem isCocomplete_derivedInfinityCategory :
    SSet.IsCocomplete.{w} (derivedInfinityCategory A) := by
  intro K hK p
  obtain ⟨h, x, rfl, hh⟩ := exists_isColimitCocone_derived_of_small hK p
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  exact ⟨c, IsColimitCocone.sset (by rwa [hc, hx])⟩

end InfinityCat
