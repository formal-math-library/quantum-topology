import Canon.HigherFusion.Ribbon.Proofs.EquivalentDelooping
import Canon.HigherFusion.Ribbon.Proofs.GridHomSpaces
import Canon.HigherFusion.Ribbon.Proofs.SectionTurn
import Canon.HigherFusion.Ribbon.Proofs.TruncationFree
import Canon.Lemmas.HigherCat.HomSpaceDiscrete
import Canon.Lemmas.HigherFusion.Ribbon.StackAssociator

/-!
# Ordinary ribbon categories as complete ribbon (∞,1)-categories

For a ribbon category `E` with twist `θ` the twisted sections extend the grid delooping to rotated
pictures.  A reading of its truncation in `E` that sends the paths of the full turn to the values of
the isomorphisms of the sections carries the induced twist to `θ`, so it makes the truncation
equivalent to `E` as a ribbon category.  The grid delooping is equivalent to a 2-monoidal Segal
space, and over this the sections are a complete ribbon (∞,1)-category with discrete spaces of
morphisms.

## Main results

* `HigherFusion.exists_complete_ribbonCategory_of_reading`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]

/-- The loop of the full turn on twisted sections is the twist that an equivalence carries to `θ`,
if it reads the paths of the turn as the isomorphisms of the sections. -/
theorem endHom_comp_of_reading {θ : 𝟭 E ≅ 𝟭 E} {hv : ∀ J : BoxCell,
      (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence}
    {G : BraidedTruncation (gridDelooping E) ⥤ E} [G.IsEquivalence]
    (hG : ∀ (φ : TwistedSection θ (PictureCell.mk (squareCell 0))) (v : Fin 2),
      let C := sectionRibbon θ hv
      let a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌ := ComposableArrows.mk₀ φ
      ∃ (p : G.obj (hoCat.mk (C.turnedPoint a)) = _) (q : G.obj (C.objectClass a) = _),
        G.map (C.endHom a v) = eqToHom p ≫ (squareValue E).map (φ.obj.step (turnEnd v)
          (map_turnEnd (𝟙 (PictureCell.mk (squareCell 0))) v)) ≫ eqToHom q.symm)
    {φ : 𝟭 (BraidedTruncation (gridDelooping E)) ≅ 𝟭 (BraidedTruncation (gridDelooping E))}
    (hφ : ∀ x, G.map (φ.hom.app x) = θ.hom.app (G.obj x))
    (a : ((sectionRibbon θ hv).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    (sectionRibbon θ hv).endHom a 0 ≫ φ.hom.app ((sectionRibbon θ hv).objectClass a) =
      (sectionRibbon θ hv).endHom a 1 := by
  refine G.map_injective ?_
  obtain ⟨ψ, rfl⟩ : ∃ ψ, ComposableArrows.mk₀ ψ = a := ⟨a.obj 0, ComposableArrows.ext₀ rfl⟩
  obtain ⟨p₀, q₀, h₀⟩ := hG ψ 0
  obtain ⟨p₁, q₁, h₁⟩ := hG ψ 1
  refine (G.map_comp _ _).trans ((congrArg (_ ≫ ·) (hφ _)).trans ?_)
  refine (congrArg (· ≫ _) h₀).trans (Eq.trans ?_ h₁.symm)
  refine (Category.assoc _ _ _).trans (congrArg (eqToHom p₀ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine ((congrArg (_ ≫ ·) (θ.hom.naturality (eqToHom q₀.symm))).trans
    (Category.assoc _ _ _).symm).trans ?_
  exact congrArg (· ≫ eqToHom q₀.symm) (ψ.property (𝟙 _))

/-- **A ribbon category is the truncation of the ribbon category of its twisted sections**, given
the values of the sections and a reading of the truncation. -/
theorem exists_complete_ribbonCategory_of_reading (θ : 𝟭 E ≅ 𝟭 E) (hθ : TensorCat.IsRibbon θ)
    (hv : ∀ J : BoxCell,
      (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence)
    (G : BraidedTruncation (gridDelooping E) ⥤ E) [G.IsEquivalence] (A : AlongComparisons G)
    (hG : ∀ (φ : TwistedSection θ (PictureCell.mk (squareCell 0))) (v : Fin 2),
      let C := sectionRibbon θ hv
      let a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌ := ComposableArrows.mk₀ φ
      ∃ (p : G.obj (hoCat.mk (C.turnedPoint a)) = _) (q : G.obj (C.objectClass a) = _),
        G.map (C.endHom a v) = eqToHom p ≫ (squareValue E).map (φ.obj.step (turnEnd v)
          (map_turnEnd (𝟙 (PictureCell.mk (squareCell 0))) v)) ≫ eqToHom q.symm) :
    ∃ (D : RotatedPictureExtension), D.IsFixedPoint ∧
      (∀ p q : NUpleSimplicialSpace.Obj ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)),
        IsHomotopicallyDiscrete (NUpleSimplicialSpace.homSpace
          ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)) p q).core) ∧
      ∃ (_ : MonoidalCategory (BraidedTruncation D.Y))
        (_ : BraidedCategory (BraidedTruncation D.Y))
        (_ : RigidCategory (BraidedTruncation D.Y))
        (φ : 𝟭 (BraidedTruncation D.Y) ≅ 𝟭 (BraidedTruncation D.Y))
        (F : E ⥤ BraidedTruncation D.Y) (_ : F.Braided),
        Nonempty (D.FullTurnTwistComparisons φ) ∧ F.IsEquivalence ∧
          TensorCat.IsRibbonFunctor F θ φ := by
  let C := sectionRibbon θ hv
  have h := isKMonoidal_gridDelooping E
  obtain ⟨m, b, r, φ, _, F, hFb, hF, hφ, hGφ, hFφ, -⟩ := exists_ribbon_transport θ hθ G
  obtain ⟨B⟩ := A.nonempty_comparisons (A.isAssociator_stackIso h.1.1 (h.2 1 rfl))
  let m' : MonoidalCategory (BraidedTruncation C.Y) := m
  let b' : BraidedCategory (BraidedTruncation C.Y) := b
  let r' : RigidCategory (BraidedTruncation C.Y) := r
  have B' : C.FullTurnTwistComparisons φ := ⟨B, endHom_comp_of_reading hG hGφ⟩
  -- pass to an equivalent 2-monoidal Segal space
  obtain ⟨T, t, ht, hT⟩ := exists_isKMonoidal_of_isHybrid h.1 h.2
  have kT : ∀ k, SSet.KanComplex (T.obj k) := fun _ => hT.1.1.kanComplex_level _
  have hA : HasAdjoints T :=
    (hasAdjoints_iff_of_levelwise t (kanComplex_gridDelooping E) kT ht).1
      (hasAdjoints_gridDelooping E)
  obtain ⟨m₁, b₁, r₁, φ₁, K, hKb, hB, hK, -, hφ₁, hKφ⟩ :=
    C.exists_fullTurnTwistComparisons_replace t ht hT hA hφ B'
  let F' : E ⥤ BraidedTruncation C.Y := F
  let : F'.Braided := hFb
  have : F'.IsEquivalence := hF
  exact ⟨C.replace t ht hT hA, RotatedPictureExtension.isFixedPoint_of_isKMonoidal _ hT hA,
    HigherCat.isHomotopicallyDiscrete_homSpace_of_isWeakEquivalence
      ((firstDirectionMap t ⦋1⦌).app (op ⦋1⦌)) (fun _ => kanComplex_gridDelooping E _)
      (fun _ => kT _) (fun _ => ht _) (isHomotopicallyDiscrete_homSpace_gridDelooping E),
    m₁, b₁, r₁, φ₁, F' ⋙ K, inferInstance, hB, inferInstance, hθ, hφ₁, fun x =>
      (congrArg K.map (hFφ x)).trans (hKφ _)⟩

end HigherFusion

end
