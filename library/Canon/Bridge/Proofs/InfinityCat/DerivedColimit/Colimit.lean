import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.TailSlice
import Canon.Lemmas.InfinityCat.DerivedCategory.Quasicategory
import Canon.Lemmas.InfinityCat.DerivedColimit.ExtensionEdge

/-!
# Colimit cocones in the derived infinity-category

If the apex of a cocone on a diagram of fibrant complexes is universal for fibrant complexes, any
monomorphic quasi-isomorphism from it into a fibrant complex gives a colimit cocone in the derived
infinity-category with that complex as apex.

## Main results

* `InfinityCat.exists_isColimitCocone_derived`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory

noncomputable section

namespace InfinityCat

open EnrichedDGCategory DGNerve

variable {A : Type u} [Category.{v} A] [Abelian A] {K : SSet.{max u v}}

/-- A universal apex and a monomorphic quasi-isomorphism from it to a fibrant complex give a
colimit cocone with that complex as apex. -/
theorem exists_isColimitCocone_derived {p : K ⟶ derivedInfinityCategory A} {T : ChainComplex A ℤ}
    (c : TopCocone (p ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
      {x | IsFibrantComplex A (x.obj 0)}).ι) T)
    (hc : c.IsUniversal {M | IsFibrantComplex A M}) {R : ChainComplex A ℤ}
    (hR : IsFibrantComplex A R) (i : T ⟶ R) [Mono i] [QuasiIso i] :
    ∃ (h : K ⊗ Δ[1] ⟶ derivedInfinityCategory A) (x : (derivedInfinityCategory A) _⦋0⦌),
      ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ derivedUnderlying A x = R := by
  have : Quasicategory (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v}) :=
    quasicategory_derivedInfinityCategory A
  let y₀ : Simplex ℤ (ChainComplex A ℤ) 1 := (nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ ((chainMapCycles A).map i))
  refine exists_isColimitCocone_of_topCocone (p := p) hc hR y₀ rfl rfl ?_
    (fun V hV => isExtensionEdge_of_mono_quasiIso i hV)
  exact heq_of_eq (y₀.rawValue_eq ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0,
    fun t => t.elim0⟩)

end InfinityCat
