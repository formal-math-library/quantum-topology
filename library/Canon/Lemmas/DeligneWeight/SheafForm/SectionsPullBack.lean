/-
Pull-backs of derived sections.
-/
import Canon.Lemmas.DeligneWeight.Comparison.PullBack
import Canon.Lemmas.DeligneWeight.Godement.Composition
import Canon.Lemmas.DeligneWeight.Godement.PullBack
import Canon.Lemmas.DeligneWeight.SheafForm.Sections

/-!
# Pull-backs of derived sections

Let `g : Y → X` be a continuous map, and let a complex `A` of presheaves on `X` have a map to the
direct image of a complex `B` on `Y`.  It gives pull-backs of the global and of the derived sections
of `A` to those of `B`, as complexes with local conditions.

## Main definitions

* `FurtherNotions.DeligneWeight.sectionsPullBack`: the pull-back of the global sections.
* `FurtherNotions.DeligneWeight.derivedPullBack`: the pull-back of the derived sections.

## Main results

* `FurtherNotions.DeligneWeight.toDerivedSections_sectionsPullBack`: the pull-backs are natural.
* `FurtherNotions.DeligneWeight.pullSection_comp`: the pull-back along a composite.
-/

open ComparisonTheorems.DeligneWeight CategoryTheory Opposite TopCat.Presheaf TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {X Y : TopCat.{0}} {g : Y ⟶ X} {A : ℕ → RationalPresheaf X} {B : ℕ → RationalPresheaf Y}
  {d : ∀ q, A q ⟶ A (q + 1)} {e : ∀ q, B q ⟶ B (q + 1)} (ψ : ∀ q, A q ⟶ g _* B q)

/-- The pull-back of the sections of the Godement resolutions along a map of presheaves to a direct
image. -/
def resolutionPullback (b q : ℕ) : godement (A q) b ⟶ g _* godement (B q) b :=
  godementMap (ψ q) b ≫ godementPullback g (B q) b

/-- The pull-backs commute with the coboundaries of the resolutions. -/
theorem godementCoboundary_comp_resolutionPullback (b q : ℕ) :
    godementCoboundary (A q) b ≫ resolutionPullback ψ (b + 1) q =
      resolutionPullback ψ b q ≫ (pushforward _ g).map (godementCoboundary (B q) b) := by
  rw [resolutionPullback, ← Category.assoc, ← godementMap_comp_godementCoboundary, Category.assoc,
    godementCoboundary_comp_godementPullback, resolutionPullback, Category.assoc]

variable (hψ : ∀ q, d q ≫ ψ (q + 1) = ψ q ≫ (pushforward _ g).map (e q))

include hψ in
/-- The pull-backs commute with the coboundaries of the coefficients. -/
theorem godementMap_comp_resolutionPullback (b q : ℕ) :
    godementMap (d q) b ≫ resolutionPullback ψ b (q + 1) =
      resolutionPullback ψ b q ≫ (pushforward _ g).map (godementMap (e q) b) := by
  rw [resolutionPullback, ← Category.assoc, ← godementMap_comp, hψ, godementMap_comp,
    Category.assoc, godementMap_comp_godementPullback, resolutionPullback, Category.assoc]

/-- The pull-back of the global sections of the Godement resolutions. -/
def pullSection (b q : ℕ) : (godement (A q) b).obj (op ⊤) →ₗ[ℚ] (godement (B q) b).obj (op ⊤) :=
  ((resolutionPullback ψ b q).app (op ⊤)).hom

/-- The germ of a pull-back at a point depends on that of the section at its image. -/
theorem germAt_pullSection {b q : ℕ} (y : Y) (s : (godement (A q) b).obj (op ⊤)) :
    germAt _ y (pullSection ψ b q s) = (godement (B q) b).stalkPushforward _ g y
      (stalkMap (resolutionPullback ψ b q) (g y) (germAt _ (g y) s)) := by
  rw [← germAt_app]
  exact (ConcreteCategory.congr_hom (stalkPushforward_germ _ g (godement (B q) b) ⊤ y trivial)
    ((resolutionPullback ψ b q).app (op ⊤) s)).symm

variable {ψ} in
include hψ in
/-- The pull-backs respect the canonical truncations. -/
theorem germAt_pullSection_mem {m : WithTop ℤ} {b q : ℕ} {y : Y} {s : (godement (A q) b).obj (op ⊤)}
    (hs : germAt _ (g y) s ∈ stalkTruncation d m b q (g y)) :
    germAt _ y (pullSection ψ b q s) ∈ stalkTruncation e m b q y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [germAt_pullSection, hs.1 h, map_zero]
    exact map_zero ((godement (B q) b).stalkPushforward _ g y).hom
  · have h₁ : (godementMap (e q) b).app (op ⊤) (pullSection ψ b q s) =
        pullSection ψ b (q + 1) ((godementMap (d q) b).app (op ⊤) s) :=
      (congrArg (fun φ => φ.app (op ⊤) s) (godementMap_comp_resolutionPullback ψ hψ b q)).symm
    rw [← germAt_app, h₁, germAt_pullSection, germAt_app, hs.2 h, map_zero]
    exact map_zero ((godement (B (q + 1)) b).stalkPushforward _ g y).hom

variable (hd : ∀ q, d q ≫ d (q + 1) = 0) (he : ∀ q, e q ≫ e (q + 1) = 0) (c : ℤ →o WithTop ℤ)

/-- The **pull-back of the global sections** of complexes of presheaves. -/
def sectionsPullBack :
    LocalComplex.PullBack g (globalSections d hd c) (globalSections e he c) where
  f := (LinearMap.pi fun q => pullSection ψ 0 q ∘ₗ LinearMap.proj q).toAddMonoidHom
  f_d a := by
    funext q
    rcases q with _ | q
    · exact map_zero (pullSection ψ 0 0)
    · exact congrArg (fun φ => φ.app (op ⊤) (a q)) (godementMap_comp_resolutionPullback ψ hψ 0 q)
  f_mem ha q := ⟨fun h => (congrArg (pullSection ψ 0 q) ((ha q).1 h)).trans (map_zero _),
    fun y hy => germAt_pullSection_mem hψ ((ha q).2 (g y) hy)⟩

/-- The **pull-back of the derived sections** of complexes of presheaves. -/
def derivedPullBack :
    LocalComplex.PullBack g (derivedSections d hd c) (derivedSections e he c) where
  f := (LinearMap.pi fun b => LinearMap.pi fun q =>
    pullSection ψ (b + 1) q ∘ₗ LinearMap.proj q ∘ₗ LinearMap.proj b).toAddMonoidHom
  f_d v := by
    funext b q
    change pullSection ψ (b + 1) q (DerivedSections.coboundary d v b q) =
      DerivedSections.coboundary e (fun b q => pullSection ψ (b + 1) q (v b q)) b q
    rw [coboundary_apply, coboundary_apply, map_add, map_smul]
    congr 2
    · rcases q with _ | q
      · exact map_zero (pullSection ψ (b + 1) 0)
      · exact congrArg (fun φ => φ.app (op ⊤) (v b q))
          (godementMap_comp_resolutionPullback ψ hψ (b + 1) q)
    · rcases b with _ | b
      · exact map_zero (pullSection ψ 1 q)
      · exact congrArg (fun φ => φ.app (op ⊤) (v b q))
          (godementCoboundary_comp_resolutionPullback ψ (b + 1) q)
  f_mem hv b q := ⟨fun h => (congrArg (pullSection ψ (b + 1) q) ((hv b q).1 h)).trans (map_zero _),
    fun y hy => germAt_pullSection_mem hψ ((hv b q).2 (g y) hy)⟩

/-- The map from the global to the derived sections commutes with the pull-backs. -/
theorem toDerivedSections_sectionsPullBack (a : ∀ q, (A q).obj (op ⊤)) :
    (toDerivedSections he c).f ((sectionsPullBack ψ hψ hd he c).f a) =
      (derivedPullBack ψ hψ hd he c).f ((toDerivedSections hd c).f a) := by
  funext b q
  rcases b with _ | b
  · exact (congrArg (fun φ => φ.app (op ⊤) (a q))
      (godementCoboundary_comp_resolutionPullback ψ 0 q)).symm
  · exact (map_zero (pullSection ψ (b + 2) q)).symm

/-! ### Composites -/

section Composite

variable {Z : TopCat.{0}} {h : Z ⟶ Y} {C : ℕ → RationalPresheaf Z} {ψ : ∀ q, A q ⟶ g _* B q}
  {χ : ∀ q, B q ⟶ h _* C q} {ω : ∀ q, A q ⟶ (h ≫ g) _* C q}
  (hω : ∀ q, ω q = ψ q ≫ (pushforward _ g).map (χ q))

include hω in
/-- The pull-back of sections along a composite is the composite of the pull-backs. -/
theorem pullSection_comp (b q : ℕ) (s : (godement (A q) b).obj (op ⊤)) :
    pullSection ω b q s = pullSection χ b q (pullSection ψ b q s) := by
  have h₁ : (godementMap (ω q) b).app (op ⊤) s = (godementMap ((pushforward _ g).map (χ q)) b).app
      (op ⊤) ((godementMap (ψ q) b).app (op ⊤) s) := by
    rw [hω]
    exact congrArg (fun φ => φ.app (op ⊤) s)
      (godementMap_comp (ψ q) ((pushforward _ g).map (χ q)) b)
  refine (godementPullback_comp_apply h g (C q) b ⊤ _).trans
    (congrArg ((godementPullback h (C q) b).app (op ⊤)) ?_)
  refine (congrArg ((godementPullback g (h _* C q) b).app (op ⊤)) h₁).trans ?_
  exact congrArg (fun φ => φ.app (op ⊤) ((godementMap (ψ q) b).app (op ⊤) s))
    (godementMap_comp_godementPullback g (χ q) b)

end Composite

end FurtherNotions.DeligneWeight

end
