import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.LevelPaths
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherFusion.Ribbon.DirectionLevels
import Canon.Lemmas.HigherFusion.Ribbon.DiscreteExtension
import Canon.HigherFusion.Ribbon.Proofs.ClassifyingUnit
import Canon.HigherFusion.Ribbon.Proofs.TurnReading

/-!
# Paths of values on the cell of one point

The comparison of a ribbon category at the cell of one point is a weak equivalence, so every path
between the objects of two values is, up to homotopy, the image of a path of values.  When the
delooping is complete every isomorphism between these objects is the morphism of such a path, and
this morphism commutes with the two morphisms at the ends of the full turn.

## Main definitions

* `HigherFusion.RotatedPictureExtension.turnIso`: the loop of the full turn at a value.

## Main results

* `HigherFusion.exists_path_lift_of_isWeakEquivalence`: lifts of paths.
* `HigherFusion.RotatedPictureExtension.isCompleteNFoldSegal_truncationSpace`
* `HigherFusion.RotatedPictureExtension.exists_valuePath`: isomorphisms come from paths of values.
* `HigherFusion.RotatedPictureExtension.turnIso_natural`: the loops commute with isomorphisms.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

/-- **Paths lift along weak equivalences of Kan complexes** up to homotopy. -/
theorem exists_path_lift_of_isWeakEquivalence {K L : SSet.{0}} [SSet.KanComplex K]
    [SSet.KanComplex L] {f : K ⟶ L} (hf : IsWeakEquivalence f) {x y : K _⦋0⦌} {x' y' : L _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') (Q : Δ[1] ⟶ L)
    (h₀ : intervalVertex 0 ≫ Q = SSet.const x') (h₁ : intervalVertex 1 ≫ Q = SSet.const y') :
    ∃ (P : Δ[1] ⟶ K) (_ : intervalVertex 0 ≫ P = SSet.const x)
      (_ : intervalVertex 1 ≫ P = SSet.const y)
      (g₀ : intervalVertex 0 ≫ P ≫ f = SSet.const x')
      (g₁ : intervalVertex 1 ≫ P ≫ f = SSet.const y'),
      SSet.π₀.mk (pathVertex (P ≫ f) g₀ g₁) = SSet.π₀.mk (pathVertex Q h₀ h₁) := by
  have ex : (SSet.const x : Δ[0] ⟶ K) ≫ f = 𝟙 _ ≫ SSet.const x' := by
    rw [SSet.const_comp, hx, Category.id_comp]
  have ey : (SSet.const y : Δ[0] ⟶ K) ≫ f = 𝟙 _ ≫ SSet.const y' := by
    rw [SSet.const_comp, hy, Category.id_comp]
  have := kanComplex_stdSimplex_zero.{0}
  obtain ⟨c, hc⟩ := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) hf ex ey).bijective_mapπ₀.2
      (SSet.π₀.mk (pathVertex Q h₀ h₁))
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨P, p₀, p₁, rfl⟩ := exists_pathVertex_eq v
  have g₀ : intervalVertex 0 ≫ P ≫ f = SSet.const x' := by
    rw [← Category.assoc, p₀, SSet.const_comp, hx]
  have g₁ : intervalVertex 1 ≫ P ≫ f = SSet.const y' := by
    rw [← Category.assoc, p₁, SSet.const_comp, hy]
  refine ⟨P, p₀, p₁, g₀, g₁, ?_⟩
  rw [← map_pathVertex f ex ey P p₀ p₁ g₀ g₁, ← SSet.mapπ₀_mk]
  exact hc

namespace RotatedPictureExtension

variable (C : RotatedPictureExtension)

/-- **The truncation space of a complete delooping is complete.** -/
theorem isCompleteNFoldSegal_truncationSpace (hY : IsKMonoidal 2 0 C.Y) :
    IsCompleteNFoldSegal C.truncationSpace := by
  refine ⟨(hY.1.1.curry_obj ⦋1⦌).curry_obj ⦋1⦌, fun k => hY.1.2.1 _, fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact ((hY.1.2.2.1 2 le_rfl).curry_obj ⦋1⦌).curry_obj ⦋1⦌

variable {C} {a a' : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌}

/-- The path of values along an edge is that of its image by the comparison. -/
theorem yonedaEquiv_symm_valueEdge
    (σ : SSet.Edge (X := (BoxCell.toPicture.op ⋙ C.G).obj (op (squareBox 0))) a a') :
    SSet.yonedaEquiv.symm (coherentNat.valueEdge (op (squareBox 0)) (.id C.comparison) σ).edge =
      SSet.yonedaEquiv.symm σ.edge ≫ coherentNat.component C.comparison (op (squareBox 0)) := by
  apply SSet.yonedaEquiv.injective
  refine (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans (Eq.trans ?_
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg
      ((coherentNat.component C.comparison (op (squareBox 0))).app (op ⦋1⦌))
      (Equiv.apply_symm_apply SSet.yonedaEquiv σ.edge))).symm)
  refine (coherentNat.evalAlong_id_apply (op (squareBox 0)) _ σ.edge).trans ?_
  refine congrArg ((C.comparison.1 0 (ComposableArrows.mk₀ (op (squareBox 0)))).app (op ⦋1⦌))
    (Prod.ext rfl (Prod.ext ?_ ?_))
  all_goals exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- **Over a complete delooping every isomorphism between the objects of values is the morphism
of a path of values.** -/
theorem exists_valuePath (hY : IsKMonoidal 2 0 C.Y)
    (u : C.objectClass a ≅ C.objectClass a') :
    ∃ σ : SSet.Edge (X := (BoxCell.toPicture.op ⋙ C.G).obj (op (squareBox 0))) a a',
      valuePath 0 (.id C.comparison) σ = u.hom := by
  have hV := C.isCompleteNFoldSegal_truncationSpace hY
  obtain ⟨Q, q₀, q₁, hu⟩ := @exists_homOfPath_eq _ _ _ _ hV u.hom u.isIso_hom
  have : SSet.KanComplex ((BoxCell.toPicture.op ⋙ C.G).obj (op (squareBox 0))) :=
    C.kanComplex _
  have : SSet.KanComplex (C.truncationSpace.zeroSlice _⦋0⦌) := hV.2.1 _
  let f := coherentNat.component C.comparison (op (squareBox 0)) ≫ C.squarePaths
  have hf : IsWeakEquivalence f := by
    have : IsIso (C.truncationSpace.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) :=
      ⟨C.truncationSpace.map Ribbon.fromZero.op,
        (C.truncationSpace.map_comp _ _).symm.trans ((congrArg
          (fun u => C.truncationSpace.map (Quiver.Hom.op u)) (funext fun _ =>
            Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _ : Ribbon.fromZero ≫ _ = 𝟙 _)).trans
              (C.truncationSpace.map_id _)),
        Ribbon.map_fromZero_comp_map_toZero C.truncationSpace⟩
    have h₁ : IsIso C.squareObjects := Functor.map_isIso C.Y _
    have : IsIso C.squarePaths := IsIso.comp_isIso' h₁ this
    exact (C.isWeakEquivalence_comparison _).comp (isWeakEquivalence_of_isIso C.squarePaths)
  have hv : ∀ b, f.app (op ⦋0⦌) b = C.truncationSpace.objZero
      ((C.squareObjects).app (op ⦋0⦌) (C.comparisonFamily.pointAt (op (squareBox 0)) b)) :=
    fun b => congrArg (fun z => C.squarePaths.app (op ⦋0⦌) z)
      (component_app_vertex C.comparison (op (squareBox 0)) b)
  obtain ⟨P, p₀, p₁, g₀, g₁, h⟩ :=
    exists_path_lift_of_isWeakEquivalence hf (hv a) (hv a') Q q₀ q₁
  let σ : SSet.Edge (X := (BoxCell.toPicture.op ⋙ C.G).obj (op (squareBox 0))) a a' :=
    SSet.Edge.mk (SSet.yonedaEquiv P)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
        ← intervalVertex, p₀]; exact SSet.yonedaEquiv_const _)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
        ← intervalVertex, p₁]; exact SSet.yonedaEquiv_const _)
  refine ⟨σ, Eq.trans ?_ ((homOfPath_eq_of_π₀_mk_eq h).trans hu)⟩
  have e : SSet.yonedaEquiv.symm (coherentNat.valueEdge (op (squareBox 0)) (.id C.comparison)
      σ).edge ≫ C.squarePaths = P ≫ f := by
    rw [yonedaEquiv_symm_valueEdge, Category.assoc]
    exact congrArg (· ≫ f) (SSet.yonedaEquiv.symm_apply_apply P)
  exact eq_of_heq (Ribbon.homOfPath_heq rfl rfl e (C.intervalVertex_edge _).1
    (C.intervalVertex_edge _).2 g₀ g₁)

/-- The morphisms at the ends of the full turn are invertible. -/
instance isIso_endHom (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) (v : Fin 2) :
    IsIso (C.endHom a v) := by
  rw [endHom_eq_pathHom]
  exact C.isIso_pathHom _

variable (C) in
/-- The loop of the full turn at a value, as an automorphism of its object. -/
def turnIso (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    C.objectClass a ≅ C.objectClass a :=
  (asIso (C.endHom a 0)).symm ≪≫ asIso (C.endHom a 1)

/-- **It commutes with the isomorphisms between values.** -/
theorem turnIso_natural (hY : IsKMonoidal 2 0 C.Y)
    (u : C.objectClass a ≅ C.objectClass a') :
    (C.turnIso a).hom ≫ u.hom = u.hom ≫ (C.turnIso a').hom := by
  obtain ⟨σ, hσ⟩ := exists_valuePath hY u
  let σ₁ : SSet.Edge (X := (BoxCell.toPicture.op ⋙ C.G).obj (op (squareBox 1)))
      (C.turnVertex a) (C.turnVertex a') :=
    SSet.Edge.map (σ : SSet.Edge (X := C.G.obj (op (PictureCell.mk (squareCell 0)))) a a')
      (C.G.map fullTurnPicture.op)
  have h : ∀ v, valuePath 1 (.id C.comparison) σ₁ ≫ C.endHom a' v = C.endHom a v ≫ u.hom :=
    fun v => by
      rw [endHom_eq_pathHom, endHom_eq_pathHom, ← hσ]
      exact valuePath_endEdge (.id C.comparison) σ₁ σ v (C.map_turn_end_app v a)
        (C.map_turn_end_app v a') (C.map_turn_end_app v σ.edge)
  rw [← cancel_epi (C.endHom a 0)]
  simp only [turnIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    IsIso.hom_inv_id_assoc]
  exact (h 1).symm.trans (((congrArg (_ ≫ ·)
    (IsIso.hom_inv_id_assoc (C.endHom a' 0) (C.endHom a' 1)).symm).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ _) (h 0)).trans (Category.assoc _ _ _)))

end RotatedPictureExtension

end HigherFusion

end
