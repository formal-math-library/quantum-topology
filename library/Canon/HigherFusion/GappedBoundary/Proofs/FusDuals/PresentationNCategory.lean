/-
Presented 3-categories of finite tensor categories are 3-categories.
-/
import Canon.FusionFieldTheory.Proofs.Powers.CellsCircle
import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.Main

/-!
# A presented 3-category of finite tensor categories is a 3-category

Its spaces of 3-morphisms are homotopy discrete: those between labels are, and every cell is
equivalent to a label.

## Main results

* `HigherFusion.isNCategory_of_tcPresentation`: a presented 3-category is a 3-category.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open HigherFusion.Condensation

noncomputable section

namespace HigherFusion

variable {n : ℕ}

/-- In a complete (n+1)-fold Segal space the arrows between two objects form an n-category when
those between two equivalent objects do. -/
theorem isNCategory_homSpace_of_isEquivalentObj {V : NUpleSimplicialSpace.{u} (n + 1)}
    (hV : IsCompleteNFoldSegal V) {x x' y y' : V.Obj} (hx : IsEquivalentObj V x x')
    (hy : IsEquivalentObj V y y') (h : IsNCategory (V.homSpace x y)) :
    IsNCategory (V.homSpace x' y') := by
  let B : NUpleSimplicialSpace.{u} (n + 1) := V ⋙ ihom Δ[1]
  let ev (i : Fin 2) : B ⟶ V :=
    { app := fun M => pathSpace.ev (V.obj M) i
      naturality := fun _ _ φ => pathSpace.map_ev (V.map φ) i }
  have kV : ∀ M, SSet.KanComplex (V.obj M) := fun M => hV.2.1 M.unop
  have kB : ∀ M, SSet.KanComplex (B.obj M) := fun M =>
    have := kV M
    kanComplex_pathSpace _
  have path : ∀ {a b : V.Obj}, IsEquivalentObj V a b →
      ∃ γ : B.Obj, objMap (ev 0) γ = a ∧ objMap (ev 1) γ = b := fun {a b} hab => by
    have := kV (op (zeroIndex (n + 1)))
    obtain ⟨c, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge a b).2
      (nonempty_edge_of_π₀_mk_eq _ ((isEquivalentObj_iff_of_isCompleteNFoldSegal hV a b).1 hab))
    refine ⟨SSet.yonedaEquiv c, ?_, ?_⟩
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _))
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _))
  obtain ⟨γ, g₀, g₁⟩ := path hx
  obtain ⟨δ, d₀, d₁⟩ := path hy
  have w : ∀ (i : Fin 2) (M : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence ((ev i).app M) := fun i M =>
    have := kV M
    isWeakEquivalence_pathSpace_ev _ i
  have h₀ := isTruncatedMap_id_of_levelwise (homSpaceMapOfEq (ev 0) g₀ d₀)
    (kanComplex_homSpace_obj kB _ _) (kanComplex_homSpace_obj kV _ _)
    (isWeakEquivalence_homSpaceMapOfEq_app _ g₀ d₀ kB kV (w 0))
    ((isTruncatedMap_id_iff_isNCategory (isCompleteNFoldSegal_homSpace hV x y)).2 h)
  exact (isTruncatedMap_id_iff_isNCategory (isCompleteNFoldSegal_homSpace hV x' y')).1
    (isTruncatedMap_id_map_of_levelwise (homSpaceMapOfEq (ev 1) g₁ d₁)
      (kanComplex_homSpace_obj kB _ _) (kanComplex_homSpace_obj kV _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app _ g₁ d₁ kB kV (w 1)) h₀)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **A presented 3-category of finite tensor categories is a 3-category.** -/
theorem isNCategory_of_tcPresentation {k : Type} [Field k] [PerfectField k]
    (P : TCPresentation k A) : IsNCategory (A.obj (1 : ℕ)) := by
  have hA := P.monoidal.2 (1 : ℕ)
  refine ⟨hA, fun x y => ?_⟩
  obtain ⟨C, hC⟩ := P.obj_essSurj x
  obtain ⟨D, hD⟩ := P.obj_essSurj y
  refine isNCategory_homSpace_of_isEquivalentObj hA hC hD ?_
  have h₁ := isCompleteNFoldSegal_homSpace hA (P.obj C) (P.obj D)
  refine ⟨h₁, fun f g => ?_⟩
  obtain ⟨M, hM⟩ := P.one_essSurj f
  obtain ⟨N, hN⟩ := P.one_essSurj g
  refine isNCategory_homSpace_of_isEquivalentObj h₁ hM hN ?_
  have h₂ := isCompleteNFoldSegal_homSpace h₁ (P.one M) (P.one N)
  refine ⟨h₂, fun c d => ⟨isCompleteNFoldSegal_homSpace h₂ c d, ?_⟩⟩
  exact (isWeakEquivalence_toComponents_iff_exists _).2
    (FusionFieldTheory.Powers.isHomotopyDiscrete_twoHom P c d)

end HigherFusion
