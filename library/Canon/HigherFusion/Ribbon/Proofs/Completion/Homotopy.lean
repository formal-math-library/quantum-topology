import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherFusion.Ribbon.Proofs.ComponentTransport
import Canon.TangleGeneral.Free.Proofs.Completion.Inner

/-!
# Maps of diagrams up to homotopy

Small facts on the homotopy category of diagrams of simplicial sets: restriction only depends on
the component of a map, a map with inverses up to weak equivalence is one, and the two ways of
saying that a diagram of Kan complexes inverts a map agree.

## Main results

* `StatementNotions.RibbonCompletion.isWeakEquivalence_of_isHomotopic`
* `StatementNotions.RibbonCompletion.isWeakEquivalence_precomp_of_π₀_eq`
* `StatementNotions.RibbonCompletion.isWeakEquivalence_coherentNat_precomp_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace IsHomotopic)

universe u

noncomputable section

namespace StatementNotions.RibbonCompletion

variable {X Y : SSet.{u}}

/-- A map homotopic to a weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_isHomotopic {f g : X ⟶ Y} (h : IsHomotopic f g)
    (hf : Canon.IsWeakEquivalence f) : Canon.IsWeakEquivalence g := by
  intro Z hZ
  have e : SSet.mapπ₀ ((MonoidalClosed.pre g).app Z) = SSet.mapπ₀ ((MonoidalClosed.pre f).app Z) :=
    funext (Canon.π₀_ihom_induction fun u => by
      rw [Canon.mapπ₀_pre_ihomVertex, Canon.mapπ₀_pre_ihomVertex]
      exact (h.postcomp u).symm)
  rw [e]
  exact @hf Z hZ

/-- A map with a left and a right inverse up to weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_comp {p : X ⟶ Y} {g : Y ⟶ X} (hl : Canon.IsWeakEquivalence (g ≫ p))
    (hr : Canon.IsWeakEquivalence (p ≫ g)) : Canon.IsWeakEquivalence p := by
  intro Z hZ
  have e : ∀ {A B C : SSet.{u}} (a : A ⟶ B) (b : B ⟶ C),
      SSet.mapπ₀ ((MonoidalClosed.pre (a ≫ b)).app Z) =
        SSet.mapπ₀ ((MonoidalClosed.pre a).app Z) ∘
          SSet.mapπ₀ ((MonoidalClosed.pre b).app Z) := fun a b => by
    funext x
    simp
  have h₁ := @hl Z hZ
  have h₂ := @hr Z hZ
  rw [e] at h₁ h₂
  exact ⟨h₁.1.of_comp, h₂.2.of_comp⟩

/-- Isomorphic maps are weak equivalences together. -/
theorem isWeakEquivalence_iff_of_arrowIso {A A' : SSet.{u}} {f : X ⟶ Y} {g : A ⟶ A'}
    (e : Arrow.mk f ≅ Arrow.mk g) :
    Canon.IsWeakEquivalence f ↔ Canon.IsWeakEquivalence g := by
  rw [← Canon.IsWeakEquivalence.comp_iff_left (f := f)
      (Canon.IsWeakEquivalence.of_isIso e.hom.right),
    show f ≫ e.hom.right = e.hom.left ≫ g from (Arrow.w e.hom).symm,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso e.hom.left)]

variable {J : Type} [SmallCategory J] {A B W : J ⥤ SSet.{u}}

/-- Isomorphic maps of diagrams are inverted together. -/
theorem isWeakEquivalence_precomp_iff_of_arrowIso {A' B' : J ⥤ SSet.{u}} {f : A ⟶ B}
    {g : A' ⟶ B'} (e : Arrow.mk f ≅ Arrow.mk g) (Z : J ⥤ SSet.{u}) :
    Canon.IsWeakEquivalence (mapSpace.precomp f Z) ↔
      Canon.IsWeakEquivalence (mapSpace.precomp g Z) :=
  isWeakEquivalence_iff_of_arrowIso (Arrow.isoMk
    ((mapSpace.functor Z).mapIso (asIso e.inv.right).op)
    ((mapSpace.functor Z).mapIso (asIso e.inv.left).op) (by
      change mapSpace.precomp e.inv.right Z ≫ mapSpace.precomp g Z =
        mapSpace.precomp f Z ≫ mapSpace.precomp e.inv.left Z
      rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
      exact congrArg (mapSpace.precomp · Z) (Arrow.w e.inv).symm))

/-- Maps of diagrams in one component into a fibrant diagram restrict homotopically. -/
theorem isWeakEquivalence_precomp_of_π₀_eq {u v : A ⟶ B} (hB : Canon.IsInjectivelyFibrant B)
    (h : SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom v))
    (hu : Canon.IsWeakEquivalence (mapSpace.precomp u W)) :
    Canon.IsWeakEquivalence (mapSpace.precomp v W) := by
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hB h
  exact isWeakEquivalence_of_isHomotopic
    (IsHomotopic.of_homotopy _ (Canon.mapSpace.ι₀_precompHomotopy h₀ W)
      (Canon.mapSpace.ι₁_precompHomotopy h₁ W)) hu

/-- Coherent transformations into a diagram invert a map exactly when the maps into its
replacement do. -/
theorem isWeakEquivalence_coherentNat_precomp_iff (m : A ⟶ B) (G : J ⥤ SSet.{u}) :
    HigherCat.IsWeakEquivalence (HigherCat.coherentNat.precomp m G) ↔
      Canon.IsWeakEquivalence (mapSpace.precomp m (Canon.InjectiveReplacement.obj G)) := by
  rw [← HigherCat.Bridge.isWeakEquivalence_iff, HigherCat.Bridge.precomp_eq,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
    Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)]

/-- Maps into a fibrant diagram extend, uniquely up to homotopy, along a map that it inverts. -/
theorem exists_extension {a : A ⟶ B} (ha : Canon.IsWeakEquivalence (mapSpace.precomp a W))
    (b : A ⟶ W) :
    ∃ u : B ⟶ W, SSet.π₀.mk (mapSpace.ofHom (a ≫ u)) = SSet.π₀.mk (mapSpace.ofHom b) := by
  obtain ⟨c, hc⟩ := ha.bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom b))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨u, rfl⟩ := Canon.mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hc
  exact ⟨u, hc⟩

/-- Two maps into a fibrant diagram agree up to homotopy when they do on an inverted map. -/
theorem π₀_eq_of_precomp {a : A ⟶ B} (ha : Canon.IsWeakEquivalence (mapSpace.precomp a W))
    {u v : B ⟶ W}
    (h : SSet.π₀.mk (mapSpace.ofHom (a ≫ u)) = SSet.π₀.mk (mapSpace.ofHom (a ≫ v))) :
    SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom v) :=
  ha.bijective_mapπ₀.1 (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom]
    exact h)

end StatementNotions.RibbonCompletion

end
