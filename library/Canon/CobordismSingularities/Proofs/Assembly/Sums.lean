import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Product

/-!
# Products of weak equivalences and disjoint unions of diagrams

A product over any index type of weak equivalences of Kan complexes is one, since they are
homotopy equivalences.  Spaces of maps out of a disjoint union of diagrams are the products of the
spaces of maps out of the summands, naturally in the summands, so disjoint unions preserve
equivalences for a target and squares which are homotopy fibre squares of such spaces.

## Main results

* `CobordismSingularities.isWeakEquivalence_piMap`: products of weak equivalences.
* `CobordismSingularities.isWeakEquivalence_lift_piMap`: products of homotopy fibre squares.
* `CobordismSingularities.isEquivFor_sigmaMap`: disjoint unions of equivalences for a target.
* `CobordismSingularities.isIso_coherentNat_sigma`: coherent transformations out of a disjoint
  union.
* `CobordismSingularities.isWeakEquivalence_lift_mapSpace_sigma`: disjoint unions of squares.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (Diagram model sigmaDiagram sigmaι sigmaMap sigmaDesc IsTarget
  isIso_mapSpace_sigma kanComplex_mapSpace_model)

noncomputable section

namespace CobordismSingularities

universe u

/-! ### Products of simplicial sets -/

section Products

variable {J : Type}

/-- Maps into a product of Kan complexes are homotopic when their components are. -/
theorem isHomotopic_piLift {K : J → SSet.{u}} [∀ j, SSet.KanComplex (K j)] {T : SSet.{u}}
    {u v : T ⟶ ∏ᶜ K} (h : ∀ j, Canon.IsHomotopic (u ≫ Pi.π K j) (v ≫ Pi.π K j)) :
    Canon.IsHomotopic u v := by
  choose H h₀ h₁ using fun j ↦ (h j).exists_homotopy
  refine Canon.IsHomotopic.of_homotopy (Pi.lift H) ?_ ?_ <;>
    refine Pi.hom_ext _ _ fun j ↦ ?_ <;>
    simp only [Category.assoc, Pi.lift_π, h₀, h₁]

/-- A product over any index type of weak equivalences of Kan complexes is a weak equivalence. -/
theorem isWeakEquivalence_piMap {K L : J → SSet.{u}} [∀ j, SSet.KanComplex (K j)]
    [∀ j, SSet.KanComplex (L j)] (f : ∀ j, K j ⟶ L j)
    (h : ∀ j, Canon.IsWeakEquivalence (f j)) :
    Canon.IsWeakEquivalence (Limits.Pi.map f) := by
  choose g hg hg' using fun j ↦ (h j).exists_homotopy_inverse
  refine Canon.IsWeakEquivalence.of_isHomotopic (g := Limits.Pi.map g)
    (isHomotopic_piLift fun j ↦ ?_) (isHomotopic_piLift fun j ↦ ?_)
  · rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, Category.id_comp]
    exact ((hg j).precomp _).trans (Canon.IsHomotopic.of_eq (Category.comp_id _))
  · rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, Category.id_comp]
    exact ((hg' j).precomp _).trans (Canon.IsHomotopic.of_eq (Category.comp_id _))

/-- A product over any index type of weak homotopy equivalences of Kan complexes is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_piMap' {K L : J → SSet.{u}} [∀ j, SSet.KanComplex (K j)]
    [∀ j, SSet.KanComplex (L j)] (f : ∀ j, K j ⟶ L j) (h : ∀ j, IsWeakEquivalence (f j)) :
    IsWeakEquivalence (Limits.Pi.map f) :=
  (Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_piMap f fun j ↦ (Bridge.isWeakEquivalence_iff _).2 (h j))

variable {W X Y Z : J → SSet.{u}} {a : ∀ j, W j ⟶ X j} {b : ∀ j, W j ⟶ Y j}
  {f : ∀ j, X j ⟶ Z j} {g : ∀ j, Y j ⟶ Z j}

/-- A family of commuting squares gives a commuting square of products. -/
theorem piMap_square (w : ∀ j, a j ≫ f j = b j ≫ g j) :
    Limits.Pi.map a ≫ Limits.Pi.map f = Limits.Pi.map b ≫ Limits.Pi.map g :=
  Pi.hom_ext _ _ fun j ↦ by simp [w j]

/-- A product of squares of Kan complexes, each weakly equivalent to its homotopy fibre product,
is weakly equivalent to its homotopy fibre product. -/
theorem isWeakEquivalence_lift_piMap [∀ j, SSet.KanComplex (W j)] [∀ j, SSet.KanComplex (X j)]
    [∀ j, SSet.KanComplex (Y j)] [∀ j, SSet.KanComplex (Z j)]
    (w : ∀ j, a j ≫ f j = b j ≫ g j) (h : ∀ j, IsWeakEquivalence (hoPullback.lift (w j))) :
    IsWeakEquivalence (hoPullback.lift (piMap_square w)) := by
  have := fun j ↦ kanComplex_hoPullback (f j) (g j)
  have e : hoPullback.lift (piMap_square w) ≫ (hoPullbackPiIso f g).hom =
      Limits.Pi.map fun j ↦ hoPullback.lift (w j) := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.assoc, Limits.Pi.map_π]
    refine (congrArg (hoPullback.lift (piMap_square w) ≫ ·) (Pi.lift_π _ j)).trans ?_
    refine (hoPullback.lift_map (piMap_square w) _ _ _ _ _).trans ?_
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (Limits.Pi.map_π a j) (Limits.Pi.map_π b j)
  have hP := isWeakEquivalence_piMap' _ h
  rw [← e] at hP
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) hP

end Products

/-! ### Maps out of disjoint unions -/

section Sigma

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {J : Type}
  {X Y : J → Diagram N}

/-- Maps out of a disjoint union, read on the summands. -/
abbrev mapSpaceSigma (X : J → Diagram N) (Z : Diagram N) :
    Canon.mapSpace (sigmaDiagram X) Z ⟶ ∏ᶜ fun j ↦ Canon.mapSpace (X j) Z :=
  Pi.lift fun j ↦ Canon.mapSpace.precomp (sigmaι (X := X) j) Z

/-- A summand followed by a map out of a disjoint union is the map on that summand. -/
theorem sigmaι_desc {A : Diagram N} (f : ∀ j, X j ⟶ A) (j : J) :
    sigmaι j ≫ sigmaDesc f = f j := rfl

/-- A summand followed by a disjoint union of maps. -/
theorem sigmaι_map (f : ∀ j, X j ⟶ Y j) (j : J) : sigmaι j ≫ sigmaMap f = f j ≫ sigmaι j := rfl

/-- The reading on the summands is natural in the summands. -/
theorem precomp_sigmaMap_mapSpaceSigma (f : ∀ j, X j ⟶ Y j) (Z : Diagram N) :
    Canon.mapSpace.precomp (sigmaMap f) Z ≫ mapSpaceSigma X Z =
      mapSpaceSigma Y Z ≫ Limits.Pi.map fun j ↦ Canon.mapSpace.precomp (f j) Z :=
  Pi.hom_ext _ _ fun j ↦ by
    simp only [Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc,
      ← Canon.mapSpace.precomp_comp, sigmaι_map]

/-- A disjoint union of equivalences for a target is one. -/
theorem isEquivFor_sigmaMap (hC : IsTarget C) (f : ∀ j, X j ⟶ Y j)
    (h : ∀ j, CobordismProgram.Retract.IsEquivFor C (f j)) :
    CobordismProgram.Retract.IsEquivFor C (sigmaMap f) := by
  have := fun j ↦ kanComplex_mapSpace_model hC (X j)
  have := fun j ↦ kanComplex_mapSpace_model hC (Y j)
  have : IsIso (mapSpaceSigma X (model C)) := isIso_mapSpace_sigma X (model C)
  have : IsIso (mapSpaceSigma Y (model C)) := isIso_mapSpace_sigma Y (model C)
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso (mapSpaceSigma X (model C)))).1 ?_
  rw [precomp_sigmaMap_mapSpaceSigma]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_piMap _ h)

/-- Coherent transformations out of a disjoint union, read on the summands. -/
abbrev coherentNatSigma (X : J → Diagram N) (G : Diagram N) :
    coherentNat (sigmaDiagram X) G ⟶ ∏ᶜ fun j ↦ coherentNat (X j) G :=
  Pi.lift fun j ↦ coherentNat.precomp (sigmaι (X := X) j) G

/-- Coherent transformations out of a disjoint union form the product. -/
theorem isIso_coherentNat_sigma (X : J → Diagram N) (G : Diagram N) :
    IsIso (coherentNatSigma X G) := by
  have : IsIso (mapSpaceSigma X (Canon.InjectiveReplacement.obj G)) :=
    isIso_mapSpace_sigma X (Canon.InjectiveReplacement.obj G)
  have e : coherentNatSigma X G = (Bridge.coherentNatIso (sigmaDiagram X) G).hom ≫
      mapSpaceSigma X (Canon.InjectiveReplacement.obj G) ≫
        Limits.Pi.map fun j ↦ (Bridge.coherentNatIso (X j) G).inv :=
    Pi.hom_ext _ _ fun j ↦ by
      simp only [Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc, Bridge.precomp_eq]
  rw [e]
  infer_instance

/-- The reading of coherent transformations on the summands is natural in the summands. -/
theorem precomp_sigmaMap_coherentNatSigma (f : ∀ j, X j ⟶ Y j) (G : Diagram N) :
    coherentNat.precomp (sigmaMap f) G ≫ coherentNatSigma X G =
      coherentNatSigma Y G ≫ Limits.Pi.map fun j ↦ coherentNat.precomp (f j) G :=
  Pi.hom_ext _ _ fun j ↦ by
    simp only [Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc,
      ← coherentNat.precomp_comp, sigmaι_map]

/-- Restriction along a map out of a disjoint union, read on the summands. -/
theorem precomp_sigmaDesc_coherentNatSigma {A : Diagram N} (f : ∀ j, X j ⟶ A) (G : Diagram N) :
    coherentNat.precomp (sigmaDesc f) G ≫ coherentNatSigma X G =
      Pi.lift fun j ↦ coherentNat.precomp (f j) G :=
  Pi.hom_ext _ _ fun j ↦ by
    simp only [Category.assoc, Pi.lift_π, ← coherentNat.precomp_comp, sigmaι_desc]

variable {S T U V : J → Diagram N} {t : ∀ j, S j ⟶ T j} {l : ∀ j, S j ⟶ U j}
  {r : ∀ j, T j ⟶ V j} {b : ∀ j, U j ⟶ V j}

/-- A family of commuting squares gives a commuting square of disjoint unions. -/
theorem sigmaMap_square (w : ∀ j, t j ≫ r j = l j ≫ b j) :
    sigmaMap t ≫ sigmaMap r = sigmaMap l ≫ sigmaMap b :=
  CobordismLow.Local.sigma_hom_ext fun j ↦ by
    simp only [← Category.assoc, sigmaι_map]
    simp only [Category.assoc, sigmaι_map]
    simp only [← Category.assoc, w j]

/-- **Disjoint unions of squares, for maps into the replacement of a target.** -/
theorem isWeakEquivalence_lift_mapSpace_sigma (hC : IsTarget C)
    (w : ∀ j, Canon.mapSpace.precomp (r j) (model C) ≫ Canon.mapSpace.precomp (t j) (model C) =
      Canon.mapSpace.precomp (b j) (model C) ≫ Canon.mapSpace.precomp (l j) (model C))
    (h : ∀ j, IsWeakEquivalence (hoPullback.lift (w j)))
    (w' : Canon.mapSpace.precomp (sigmaMap r) (model C) ≫
        Canon.mapSpace.precomp (sigmaMap t) (model C) =
      Canon.mapSpace.precomp (sigmaMap b) (model C) ≫
        Canon.mapSpace.precomp (sigmaMap l) (model C)) :
    IsWeakEquivalence (hoPullback.lift w') := by
  let G := model C
  have := fun j ↦ kanComplex_mapSpace_model hC (S j)
  have := fun j ↦ kanComplex_mapSpace_model hC (T j)
  have := fun j ↦ kanComplex_mapSpace_model hC (U j)
  have := fun j ↦ kanComplex_mapSpace_model hC (V j)
  have := kanComplex_mapSpace_model hC (sigmaDiagram S)
  have := kanComplex_mapSpace_model hC (sigmaDiagram T)
  have := kanComplex_mapSpace_model hC (sigmaDiagram U)
  have := kanComplex_pi fun j ↦ Canon.mapSpace (S j) G
  have := kanComplex_pi fun j ↦ Canon.mapSpace (T j) G
  have := kanComplex_pi fun j ↦ Canon.mapSpace (U j) G
  have : IsIso (mapSpaceSigma S G) := isIso_mapSpace_sigma S G
  have : IsIso (mapSpaceSigma T G) := isIso_mapSpace_sigma T G
  have : IsIso (mapSpaceSigma U G) := isIso_mapSpace_sigma U G
  have : IsIso (mapSpaceSigma V G) := isIso_mapSpace_sigma V G
  have hsq : (mapSpaceSigma V G ≫ Limits.Pi.map fun j ↦ Canon.mapSpace.precomp (r j) G) ≫
        Limits.Pi.map (fun j ↦ Canon.mapSpace.precomp (t j) G) =
      (mapSpaceSigma V G ≫ Limits.Pi.map fun j ↦ Canon.mapSpace.precomp (b j) G) ≫
        Limits.Pi.map (fun j ↦ Canon.mapSpace.precomp (l j) G) := by
    simp only [G, Category.assoc, piMap_square w]
  have h₁ : IsWeakEquivalence (hoPullback.lift hsq) := by
    rw [← hoPullback.comp_lift (w := piMap_square w) (mapSpaceSigma V G)]
    exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_lift_piMap w h)
  have hsq' : (Canon.mapSpace.precomp (sigmaMap r) G ≫ mapSpaceSigma T G) ≫
        Limits.Pi.map (fun j ↦ Canon.mapSpace.precomp (t j) G) =
      (Canon.mapSpace.precomp (sigmaMap b) G ≫ mapSpaceSigma U G) ≫
        Limits.Pi.map (fun j ↦ Canon.mapSpace.precomp (l j) G) := by
    rw [precomp_sigmaMap_mapSpaceSigma, precomp_sigmaMap_mapSpaceSigma, hsq]
  refine (isWeakEquivalence_hoPullback_lift_comp_iff
    (isWeakEquivalence_of_isIso (mapSpaceSigma T G))
    (isWeakEquivalence_of_isIso (mapSpaceSigma U G))
    (isWeakEquivalence_of_isIso (mapSpaceSigma S G))
    (precomp_sigmaMap_mapSpaceSigma t G) (precomp_sigmaMap_mapSpaceSigma l G) w' hsq').1 ?_
  rwa [hoPullback.lift_congr hsq' (precomp_sigmaMap_mapSpaceSigma r G)
    (precomp_sigmaMap_mapSpaceSigma b G)]

end Sigma

end CobordismSingularities

end
