/-
Composite algebras of strong maps.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Colimits
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Powers
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Segal

/-!
# Composite algebras of strong maps

Let `d : A ⟶ B` be a symmetric monoidal functor that is a monomorphism and preserves the colimits
with which `A` is compatible.  Then the strong maps from `K` to `B` are compatible with these
colimits, and an algebra of strong maps is composite if and only if its values at the vertices of
`K` are composite algebras in `A`.

## Main results

* `InfinityCat.strongMaps.isCompatibleWithColimitsOfShape_proj`
* `InfinityCat.strongMaps.isComposite_deltaPower_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.strongMaps

variable {A B K J : SSet.{u}} {d : A ⟶ B} [Mono d] {p : B ⟶ NFin.{u}}
  (hA : IsSymmetricMonoidal (d ≫ p)) (hB : IsSymmetricMonoidal p)
  (hd : ∀ e, IsCoCartesianEdge (d ≫ p) e → IsCoCartesianEdge p (d.app _ e)) (v₀ : K _⦋0⦌)
include hA hB hd

/-- The values at the vertices detect colimits. -/
theorem detectsColimits_eval (hc : HasColimitsOfShape J (underlying (d ≫ p) : SSet.{u}))
    (hdc : PreservesColimitsOfShape J (fibreMap d (rfl : d ≫ p = _) (NFin.pt 1))) :
    DetectsColimits J fun v => eval_comp_comp d p v v₀ :=
  fun _ _ hx => isColimitCocone_iff v₀ hA.1 hB.1 hd _ hc hdc hx

/-- **The strong maps are compatible with the colimits with which `A` is.** -/
theorem isCompatibleWithColimitsOfShape_proj
    (h : IsCompatibleWithColimitsOfShape J (𝟙 NFin.{u}) (d ≫ p))
    (hdc : PreservesColimitsOfShape J (fibreMap d (rfl : d ≫ p = _) (NFin.pt 1))) :
    IsCompatibleWithColimitsOfShape J (𝟙 NFin.{u}) (proj d p v₀) := by
  refine (detectsColimits_eval hA hB hd v₀ (h.1 _ rfl) hdc).isCompatibleWithColimitsOfShape hA
    (isSymmetricMonoidal_proj hA hB hd v₀)
    (fun v e he => (isCoCartesianEdge_proj_iff hA.1 hB.1 hd v₀ e).1 he v) (fun q => ?_) h
  obtain ⟨c, x, hc, hx, -⟩ := exists_isColimitCocone v₀ hA.1 hB.1 _ (h.1 _ rfl) hdc q
  exact ⟨c, x, hc, hx⟩

variable (h : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (d ≫ p))
  (hdr : PreservesColimitsOfShape (NDelta.{u} 1) (fibreMap d (rfl : d ≫ p = _) (NFin.pt 1)))

include h hdr in
/-- The strong maps have good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_proj {D : SSet.{u}} {r : D ⟶ NDelta.{u} 1}
    (hr : IsDeltaOfSymmetric (proj d p v₀) r) : HasGoodRelativeTensorProducts r :=
  have := isSymmetricMonoidal_proj hA hB hd v₀
  hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric
    (isCompatibleWithColimitsOfShape_proj hA hB hd v₀ h hdr) hr

include h hdr in
/-- **An algebra of strong maps is composite if and only if its values at the vertices are.** -/
theorem isComposite_deltaPower_iff {n : ℕ} (hn : 1 ≤ n) {I : Fin n → SimplexCategory}
    (hI : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I,
      HasColimitsOfShape (nerve (DeltaN.ActCell ξ)ᵒᵖ) (underlying (d ≫ p) : SSet.{u}) ∧
        PreservesColimitsOfShape (nerve (DeltaN.ActCell ξ)ᵒᵖ)
          (fibreMap d (rfl : d ≫ p = _) (NFin.pt 1))) {k : HigherCat.SegalGamma}
    {X : NDelta.over.{u} I ⟶ (deltaPower (proj d p v₀) n k : SSet.{u})}
    (hX : X ≫ deltaPower.proj (proj d p v₀) n k = NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (deltaPower.proj (proj d p v₀) n k) I X ↔
      ∀ v, DeltaAlg.IsComposite (deltaPower.proj (d ≫ p) n k) I
        (X ≫ deltaPowerPush (eval_comp_comp d p v v₀)
          (fun e he => (isCoCartesianEdge_proj_iff hA.1 hB.1 hd v₀ e).1 he v) n k) :=
  isComposite_deltaPower_iff_of_detectsColimits hA (isSymmetricMonoidal_proj hA hB hd v₀)
    (fun _ _ hr => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric h hr)
    (fun _ _ hr => hasGoodRelativeTensorProducts_proj hA hB hd v₀ h hdr hr)
    (isCoCartesianEdge_proj_iff hA.1 hB.1 hd v₀)
    (fun ξ => detectsColimits_eval hA hB hd v₀ (hI ξ).1 (hI ξ).2) hn hX

omit hA hB hd in
/-- An algebra of strong maps is composite if and only if its values at the vertices are the members
of composite algebras. -/
theorem isComposite_deltaPower_iff_exists {q : A ⟶ NFin.{u}} (hq : d ≫ p = q)
    (hA : IsSymmetricMonoidal q) (hB : IsSymmetricMonoidal p)
    (hd : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (d.app _ e))
    (h : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    (hdr : PreservesColimitsOfShape (NDelta.{u} 1) (fibreMap d hq (NFin.pt 1))) {n : ℕ} (hn : 1 ≤ n)
    {I : Fin n → SimplexCategory} (hI : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I,
      HasColimitsOfShape (nerve (DeltaN.ActCell ξ)ᵒᵖ) (underlying q : SSet.{u}) ∧
        PreservesColimitsOfShape (nerve (DeltaN.ActCell ξ)ᵒᵖ) (fibreMap d hq (NFin.pt 1)))
    {k : HigherCat.SegalGamma} {X : NDelta.over.{u} I ⟶ (deltaPower (proj d p v₀) n k : SSet.{u})}
    (hX : X ≫ deltaPower.proj (proj d p v₀) n k = NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (deltaPower.proj (proj d p v₀) n k) I X ↔
      ∀ v, ∃ c, DeltaAlg.IsComposite (deltaPower.proj q n k) I c ∧ c ≫ (deltaPower q n k).ι =
        X ≫ (deltaPower (proj d p v₀) n k).ι ≫
          (ihom (gammaUnder.{u}.obj (op k))).map (eval d p v) ▷ NDelta.{u} n := by
  subst hq
  refine (isComposite_deltaPower_iff hA hB hd v₀ h hdr hn hI hX).trans (forall_congr' fun v =>
    ⟨fun h => ⟨_, h, Category.assoc _ _ _⟩, fun ⟨c, hc, e⟩ => ?_⟩)
  refine (congrArg (DeltaAlg.IsComposite _ I) ?_).mp hc
  rw [← cancel_mono (deltaPower (d ≫ p) n k).ι, e, Category.assoc]
  rfl

end InfinityCat.strongMaps
