import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Model
import Canon.HigherFusion.Condensation.Proofs.Fibration.UnderlyingComplete
import Canon.HigherFusion.Condensation.Proofs.Locality.SourceConstant
import Canon.HigherFusion.Condensation.Proofs.Locality.SuspensionTests
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Homotopy

/-!
# Condensation completeness of underlying fold spaces

The suspended inclusions of walking condensation monads join fold Segal spaces, whose maps into
the underlying fold Segal space of a diagram are, up to homotopy, their maps into the diagram.
So if maps into an injectively fibrant n-uple Segal space extend up to homotopy along these
inclusions, its underlying n-fold Segal space is condensation complete.

## Main results

* `HigherFusion.Condensation.exists_underlyingSegal_comparison`
* `HigherFusion.Condensation.isCondensationComplete_underlyingSegal_of_exists_extension`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

open Canon (mapSpace IsInjectivelyFibrant)

variable {n : ℕ}

/-- The underlying n-fold Segal space compares, by a levelwise weak equivalence, with a universal
map out of a fold space into the diagram. -/
theorem exists_underlyingSegal_comparison {M : NUpleSimplicialSpace.{u} (n + 1)}
    (hM : IsInjectivelyFibrant M) (hS : IsNUpleSegal M) :
    ∃ (U : NUpleSimplicialSpace.{u} (n + 1)) (ι : U ⟶ M),
      Canon.MultiSimplicialSpace.IsUnderlyingNFold ι ∧
      ∃ g : (underlyingSegal (n + 1)).obj M ⟶ U, ∀ K, IsWeakEquivalence (g.app K) := by
  let E := prod.leftUnitorEquivalence.{0} (Canon.MultiSimplex (n + 1))ᵒᵖ
  have kM := hM.kanComplex_obj
  obtain ⟨U', η, hU', hund, -⟩ := Canon.vertexProducts.exists_underlying
    (X := E.functor ⋙ M) (hM.comp_equivalence E)
    fun _ => ⟨fun _ => kM _, fun i k => Bridge.canon_isSegalSpace (hS i k)⟩
  let ι : Prod.sectR single _ ⋙ U' ⟶ M := Functor.whiskerLeft (Prod.sectR single _) η
  have hι : Canon.MultiSimplicialSpace.IsUnderlyingNFold ι := hund single
  have hF := isNFoldSegal_underlyingSegal (n + 1) M kM hS
  obtain ⟨c, hc⟩ := (hι.universal _ (Bridge.canon_isNFoldSegalSpace hF
    (kanComplex_underlyingSegal_obj _ M kM))).bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom ((underlyingSegalCounit (n + 1)).app M)))
  obtain ⟨y, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective y
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hc
  obtain ⟨q, hq₀, hq₁⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq hM hc
  exact ⟨_, ι, hι, g, fun K => Bridge.isWeakEquivalence_app_of_isUnderlyingNFold hι kM hS
    (isWeakEquivalence_underlyingSegal_map_counit_app _ M kM) (𝟙 M)
    (fun _ => isWeakEquivalence_id _) g q hq₀ (hq₁.trans (Category.comp_id _).symm) K⟩

/-- Extensions up to homotopy into a diagram give extensions into a universal fold space over
it, along monomorphisms of fold spaces. -/
theorem exists_extension_of_isUnderlyingNFold {A A' U M : NUpleSimplicialSpace.{u} n} {ι : U ⟶ M}
    (hι : Canon.MultiSimplicialSpace.IsUnderlyingNFold ι) (f : A ⟶ A') [Mono f]
    (hA : IsNFoldSegal A ∧ ∀ k, SSet.KanComplex (A.obj k))
    (hA' : IsNFoldSegal A' ∧ ∀ k, SSet.KanComplex (A'.obj k))
    (h : ∀ v : A ⟶ M, ∃ w : A' ⟶ M,
      SSet.π₀.mk (mapSpace.ofHom (f ≫ w)) = SSet.π₀.mk (mapSpace.ofHom v))
    (v : A ⟶ U) : ∃ w : A' ⟶ U, f ≫ w = v := by
  have := mapSpace.fibration_precomp f hι.fibrant_source
  have := mapSpace.kanComplex (X := A) hι.fibrant_source
  obtain ⟨w₁, hw₁⟩ := h (v ≫ ι)
  obtain ⟨c, hc⟩ :=
    (hι.universal _ (Bridge.canon_isNFoldSegalSpace hA'.1 hA'.2)).bijective_mapπ₀.2
    (SSet.π₀.mk (mapSpace.ofHom w₁))
  obtain ⟨y, rfl⟩ := c.mk_surjective
  obtain ⟨w, rfl⟩ := mapSpace.ofHom_surjective y
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hc
  have e : SSet.π₀.mk (mapSpace.ofHom (f ≫ w)) = SSet.π₀.mk (mapSpace.ofHom v) := by
    refine (hι.universal _ (Bridge.canon_isNFoldSegalSpace hA.1 hA.2)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.postcomp_ofHom, mapSpace.postcomp_ofHom,
      Category.assoc, mapSpace.π₀_mk_ofHom_comp_left f hc, hw₁]
  rw [← mapSpace.precomp_ofHom] at e
  obtain ⟨y, hy⟩ := Bridge.exists_app_eq_of_π₀_mk_eq _ _ _ e
  obtain ⟨w', rfl⟩ := mapSpace.ofHom_surjective y
  rw [mapSpace.precomp_ofHom] at hy
  exact ⟨w', mapSpace.ofHom_injective hy⟩

/-- **Completeness by extension.** If maps into an injectively fibrant n-uple Segal space extend
up to homotopy along suspended monad inclusions, its underlying n-fold Segal space is
condensation complete. -/
theorem isCondensationComplete_underlyingSegal_of_exists_extension
    {M : NUpleSimplicialSpace.{u} n} (hM : IsInjectivelyFibrant M) (hS : IsNUpleSegal M)
    (h : ∀ {A A' : NUpleSimplicialSpace.{u} n} (f : A ⟶ A'), IsSuspendedMonadInclusion f →
      ∀ v : A ⟶ M, ∃ w : A' ⟶ M,
        SSet.π₀.mk (mapSpace.ofHom (f ≫ w)) = SSet.π₀.mk (mapSpace.ofHom v)) :
    IsCondensationComplete ((underlyingSegal n).obj M) := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨U, ι, hι, g, hg⟩ := exists_underlyingSegal_comparison hM hS
    have kG := kanComplex_underlyingSegal_obj (n + 1) M hM.kanComplex_obj
    refine isCondensationComplete_of_surjective_precomp kG fun f hf => ?_
    have := hf.mono
    rw [surjective_precomp_iff_of_levelwise f g kG hι.fibrant_source.kanComplex_obj hg,
      surjective_precomp_iff_exists_extension f hι.fibrant_source]
    exact exists_extension_of_isUnderlyingNFold hι f hf.isNFoldSegal.1 hf.isNFoldSegal.2 (h f hf)

end HigherFusion.Condensation
