/-
The spaces of algebras in the categories of strong arrows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Segal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.DoubleCategory
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Levels
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Segal
import Canon.Lemmas.HigherCat.AlgRowsConst

/-!
# The spaces of algebras in the categories of strong arrows

An algebra of strong arrows is determined by its chain of maps between algebras, so the levels of
the double category of algebras in the categories of strong arrows are, up to isomorphism, the cores
of infinity-categories of composite algebras.

## Main results

* `ComparisonTheorems.TCPresentation.StrongArrows.mono_toChains`
* `ComparisonTheorems.TCPresentation.StrongArrows.IsStrongAlgebras.kanComplex`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open SSet
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

section

variable {A B K T : SSet.{u}} {d : A ⟶ B} {p : B ⟶ NFin.{u}} {v₀ : K _⦋0⦌} {n : ℕ}
  {k : SegalGamma} {I : Fin n → SimplexCategory}
  {R : ((ihom (NDelta.over.{u} I)).obj
    (deltaPower (strongMaps.proj d p v₀) n k : SSet.{u})).Subcomplex}

/-- An algebra of strong maps is determined by its chain of algebras. -/
theorem mono_toChains
    (hR : R ≤ DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj (strongMaps.proj d p v₀) n k)) :
    Mono (toChains R) := by
  refine ⟨fun f g e => ?_⟩
  have e' := MonoidalClosed.curry_injective
    ((comp_toChains f).symm.trans (e.trans (comp_toChains g)))
  have h := (family_ofFamily _ _).symm.trans ((congrArg family e').trans (family_ofFamily _ _))
  have h' := strongMaps.hom_ext ((cancel_epi _).1 (MonoidalClosed.curry_injective h))
  have h'' : f ≫ powerMaps R = g ≫ powerMaps R := by
    rw [← ofFamily_family (f ≫ powerMaps R) (NDelta.overProj.{u} I) (uncurry_comp_powerMaps hR f),
      ← ofFamily_family (g ≫ powerMaps R) (NDelta.overProj.{u} I) (uncurry_comp_powerMaps hR g),
      MonoidalClosed.uncurry_injective h']
  exact (cancel_mono (powerMaps R)).1 h''

end

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
include hπ hdeg

/-- The composite algebras of strong arrows form an infinity-category. -/
theorem quasicategory_strongAlg (k : SegalGamma) (I : Fin n → SimplexCategory)
    (l : Fin m → SimplexCategory) {K : SSet.{u}} (v₀ : K _⦋0⦌) :
    Quasicategory (strongAlg π n k I l v₀ : SSet.{u}) := by
  have hp := map_toZero_comp π l
  have hq := strongMaps.isSymmetricMonoidal_proj (hp ▸ hπ _) (hπ (op l)) (hp ▸ hdeg l) v₀
  have h := Bridge.quasicategory_rowAlg (π := constRows 0 _) (n := n) (fun _ => hq) k I
    (zeroIndex 0)
  rwa [rowAlg_constRows] at h

/-- A simplicial set with the algebras of strong arrows as its image is a Kan complex. -/
theorem kanComplex_of_range_eq {k : SegalGamma} {I : Fin n → SimplexCategory}
    {l : Fin m → SimplexCategory} {K : SSet.{u}} {v₀ : K _⦋0⦌} {Z : SSet.{u}} {f : Z ⟶ _}
    (hf : Mono f) (h : Subcomplex.range f = Subcomplex.range
      ((InfinityCat.core (strongAlg π n k I l v₀ : SSet.{u})).ι ≫ toChains _)) : KanComplex Z := by
  have := quasicategory_strongAlg hπ hdeg k I l v₀
  have := InfinityCat.kanComplex_core (strongAlg π n k I l v₀ : SSet.{u})
  have := mono_toChains (R := strongAlg π n k I l v₀) inf_le_left
  obtain ⟨e, -⟩ := exists_iso_comp_eq_of_range_eq f _ h
  exact kanComplex_of_isIso e.hom

/-- The spaces of algebras in the categories of strong arrows are Kan complexes. -/
theorem IsStrongAlgebras.kanComplex {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    {δ : D ⟶ rowsAmbient 𝒱 n} (h : IsStrongAlgebras π δ) (k : SegalGamma)
    (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) : KanComplex ((D.obj k).obj K) :=
  kanComplex_of_range_eq hπ hdeg (h k K.unop).1 (h k K.unop).2

end ComparisonTheorems.TCPresentation.StrongArrows
