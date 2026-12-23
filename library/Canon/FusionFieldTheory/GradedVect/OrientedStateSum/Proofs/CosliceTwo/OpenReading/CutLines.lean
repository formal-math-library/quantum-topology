/-
Surfaces of any length above the lines of closed cells, with a given long side.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceFibration
import Canon.FusionFieldTheory.Proofs.LaxCoslice.SquareComponents
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Surfaces of any length above lines

Restriction of total spaces along a map of simplices with a retraction is a Kan fibration, so
restriction of the lines and of the surfaces at a unit is one, and the comparison of surfaces
with lines is a weak equivalence over restriction.  So a family of lines, a family of surfaces of
the restricted length and a homotopy between the two families of restricted lines come from one
family of surfaces: its restriction is exactly the given one and its lines are homotopic to the
given ones by a homotopy with exactly the given restriction.

## Main results

* `FusionFieldTheory.exists_lift_of_square`: relative lifts along a weak equivalence of
  fibrations.
* `FusionFieldTheory.Codiagonal.fibration_total_map`: **restriction of total spaces.**
* `FusionFieldTheory.CosliceTwo.exists_cutSurface`: **surfaces with a given restriction.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.Local (IsTarget)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

universe u

/-- Along a weak equivalence of fibrations, a family in the target with a homotopy from its image
in the base to the image of a family in the base of the source lifts: the lift lies exactly over
the given family, and its homotopy to the given one exactly over the given homotopy. -/
theorem exists_lift_of_square {S S₁ R R₁ W : SSet.{u}} [SSet.KanComplex S] [SSet.KanComplex S₁]
    [SSet.KanComplex R] [SSet.KanComplex R₁] {p : S ⟶ S₁} {q : R ⟶ R₁} [Fibration p] [Fibration q]
    {a : S ⟶ R} {a₁ : S₁ ⟶ R₁} (h : p ≫ a₁ = a ≫ q) (ha : HigherCat.IsWeakEquivalence a)
    (ha₁ : HigherCat.IsWeakEquivalence a₁) (y : W ⟶ S₁) (x : W ⟶ R) (γ : W ⟶ pathSpace R₁)
    (h₀ : γ ≫ pathSpace.ev R₁ 0 = y ≫ a₁) (h₁ : γ ≫ pathSpace.ev R₁ 1 = x ≫ q) :
    ∃ (D : W ⟶ S) (δ : W ⟶ pathSpace R), D ≫ p = y ∧ δ ≫ pathSpace.ev R 0 = D ≫ a ∧
      δ ≫ pathSpace.ev R 1 = x ∧ δ ≫ (ihom Δ[1]).map q = γ := by
  let π : hoPullback a (𝟙 R) ⟶ hoPullback a₁ q :=
    hoPullback.map p (𝟙 R) q h.symm rfl
  have : SSet.KanComplex (hoPullback a (𝟙 R)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback a₁ q) := kanComplex_hoPullback _ _
  have : Fibration π := fibration_hoPullback_map _ _ _ _ _
  have hπ : HigherCat.IsWeakEquivalence π := by
    refine (isWeakEquivalence_hoPullback_snd_of_left q ha₁).of_comp_right ?_
    rw [hoPullback.map_snd, Category.comp_id]
    exact isWeakEquivalence_hoPullback_snd_of_left (𝟙 R) ha
  have := hasLiftingProperty_of_fibration_of_isWeakEquivalence hπ
    (SSet.Subcomplex.ι (⊥ : W.Subcomplex))
  let T : W ⟶ hoPullback a₁ q := hoPullback.mk y x γ h₀.symm h₁.symm
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to (hoPullback a (𝟙 R)))
      (SSet.Subcomplex.ι (⊥ : W.Subcomplex)) π T :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have hl : sq.lift ≫ π = T := sq.fac_right
  refine ⟨sq.lift ≫ hoPullback.fst a (𝟙 R), sq.lift ≫ hoPullback.path a (𝟙 R), ?_, ?_, ?_, ?_⟩
  · have e := congrArg (· ≫ hoPullback.fst a₁ q) hl
    simp only [T, π, Category.assoc, hoPullback.map_fst, hoPullback.mk_fst] at e ⊢
    exact e
  · rw [Category.assoc, Category.assoc, hoPullback.condition₀]
  · rw [Category.assoc, ← hoPullback.condition₁, Category.comp_id]
    have e := congrArg (· ≫ hoPullback.snd a₁ q) hl
    simp only [T, π, Category.assoc, hoPullback.map_snd, Category.comp_id,
      hoPullback.mk_snd] at e
    exact e
  · have e := congrArg (· ≫ hoPullback.path a₁ q) hl
    simp only [T, π, Category.assoc, hoPullback.map_path, hoPullback.mk_path] at e ⊢
    exact e

namespace Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (r : ℕ)

/-- **Restriction of a total space along a map with a retraction is a Kan fibration.** -/
theorem fibration_total_map (hC : IsTarget C) {a b : SimplexCategory} (c : a ⟶ b)
    [IsSplitMono c] : Fibration ((total C r).map c.op) := by
  let u : lineIndex r b ⟶ lineIndex r a := lineMap r c
  let s : lineIndex r a ⟶ lineIndex r b := lineMap r (retraction c)
  have hs : s ≫ u = 𝟙 _ := by
    refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun _ ↦ ?_))
    exact IsSplitMono.id c
  have : IsSplitMono (shapeMap u) := IsSplitMono.mk'
    ⟨shapeMap s, by rw [← shapeMap_comp, hs, shapeMap_id]⟩
  exact CobordismLow.Local.fibration_precomp_model (shapeMap u) hC

end Codiagonal

namespace CosliceTwo

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
  {k : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 1}
  {k₀ : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 0}
  (hT : ∀ n, IsTarget (T.obj n)) {a b : SimplexCategory} (c : a ⟶ b) [IsSplitMono c]

include hT

/-- Restriction of pairs at one point is a fibration. -/
theorem fibration_pairs_map :
    Fibration ((hoPullbackFunctor (lift (familyTotalEnd T 0) (familyTotalEnd T 1))
      (lift k k)).map c.op) := by
  have h : ∀ n m, Fibration ((Codiagonal.total (T.obj (op n)) m).map c.op) := fun n m ↦
    Codiagonal.fibration_total_map m (hT _) c
  have := h ⦋1⦌ 1
  have := h ⦋0⦌ 1
  have : Fibration (((𝟙_ (SimplicialObject SSet.{0})).map c.op)) :=
    inferInstanceAs (Fibration (𝟙 (𝟙_ SSet.{0})))
  have : Fibration ((Codiagonal.total (T.obj (op ⦋0⦌)) 1 ⊗
      Codiagonal.total (T.obj (op ⦋0⦌)) 1).map c.op) := fibration_tensorHom _ _
  exact fibration_hoPullback_map _ _ _
    ((lift (familyTotalEnd T 0) (familyTotalEnd T 1)).naturality c.op).symm
    ((lift k k).naturality c.op).symm

/-- Restriction of lines with ends at units is a fibration. -/
theorem fibration_lines_map :
    Fibration ((relHom (familyObjUnit T)).map (lineHom c).op) := by
  have h : ∀ (n : SimplexCategory) (m : ℕ), Fibration ((((familyObj T).obj
      (m : SegalGamma)).curry.obj (op n)).map (lineHom c).op) := fun n m ↦ by
    rw [← total_map m n c]
    exact Codiagonal.fibration_total_map m (hT _) c
  have := h ⦋1⦌ 1
  have := h ⦋0⦌ 1
  have := h ⦋0⦌ 0
  have : Fibration ((((familyObj T).obj (1 : ℕ)).curry _⦋0⦌ ⊗
      ((familyObj T).obj (1 : ℕ)).curry _⦋0⦌).map (lineHom c).op) := fibration_tensorHom _ _
  have : Fibration ((((familyObj T).obj (0 : ℕ)).curry _⦋0⦌ ⊗
      ((familyObj T).obj (0 : ℕ)).curry _⦋0⦌).map (lineHom c).op) := fibration_tensorHom _ _
  exact fibration_hoPullback_map _ _ _
    (((familyObj T).obj (1 : ℕ)).ends.naturality (lineHom c).op).symm
    (((curryMap (familyObjUnit T)).app (op ⦋0⦌) ⊗ₘ
      (curryMap (familyObjUnit T)).app (op ⦋0⦌)).naturality (lineHom c).op).symm

variable (hk : k₀ ≫ familyTotalUnit T = k) {W : SSet.{0}}

include hk

/-- **Pairs with a given restriction above given lines.** -/
theorem exists_cutPairs
    (y : W ⟶ (hoPullbackFunctor (lift (familyTotalEnd T 0) (familyTotalEnd T 1))
      (lift k k)).obj (op a))
    (x : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel b)))
    (γ : W ⟶ pathSpace ((relHom (familyObjUnit T)).obj (op (lineLevel a))))
    (h₀ : γ ≫ pathSpace.ev _ 0 = y ≫ lineOfPair hk a)
    (h₁ : γ ≫ pathSpace.ev _ 1 = x ≫ (relHom (familyObjUnit T)).map (lineHom c).op) :
    ∃ (D : W ⟶ (hoPullbackFunctor (lift (familyTotalEnd T 0) (familyTotalEnd T 1))
        (lift k k)).obj (op b))
      (δ : W ⟶ pathSpace ((relHom (familyObjUnit T)).obj (op (lineLevel b)))),
      D ≫ (hoPullbackFunctor (lift (familyTotalEnd T 0) (familyTotalEnd T 1))
          (lift k k)).map c.op = y ∧
        δ ≫ pathSpace.ev _ 0 = D ≫ lineOfPair hk b ∧ δ ≫ pathSpace.ev _ 1 = x ∧
          δ ≫ (ihom Δ[1]).map ((relHom (familyObjUnit T)).map (lineHom c).op) = γ := by
  have := kanComplex_pairs (k := k) hT a
  have := kanComplex_pairs (k := k) hT b
  have := kanComplex_lines hT a
  have := kanComplex_lines hT b
  have := fibration_pairs_map (k := k) hT c
  have := fibration_lines_map hT c
  exact exists_lift_of_square (lineOfPair_map hk c) (isWeakEquivalence_lineOfPair hk hT b)
    (isWeakEquivalence_lineOfPair hk hT a) y x γ h₀ h₁

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

omit hT hk in
/-- **Surfaces with a given restriction above given lines**: for a map of lengths with a
retraction, such as the long edge of a string of vertices, a family of surfaces of the shorter
length, lines of the longer one and a homotopy between the restricted lines come from one family
of surfaces of the longer length with exactly that restriction and a homotopy to the lines with
exactly the given one as restriction. -/
theorem exists_cutSurface (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (y : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op a))
    (x : W ⟶ (relHom (familyObjUnit (levels Z))).obj (op (lineLevel b)))
    (γ : W ⟶ pathSpace ((relHom (familyObjUnit (levels Z))).obj (op (lineLevel a))))
    (h₀ : γ ≫ pathSpace.ev _ 0 = y ≫ lineOfSurface z₀ a)
    (h₁ : γ ≫ pathSpace.ev _ 1 = x ≫ (relHom (familyObjUnit (levels Z))).map (lineHom c).op) :
    ∃ (D : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op b))
      (δ : W ⟶ pathSpace ((relHom (familyObjUnit (levels Z))).obj (op (lineLevel b)))),
      D ≫ (surfaces Z 1 (totalUnitPoint z₀)).map c.op = y ∧
        δ ≫ pathSpace.ev _ 0 = D ≫ lineOfSurface z₀ b ∧ δ ≫ pathSpace.ev _ 1 = x ∧
          δ ≫ (ihom Δ[1]).map
            ((relHom (familyObjUnit (levels Z))).map (lineHom c).op) = γ :=
  exists_cutPairs (fun n ↦ isTarget_levels hZ hZ' n) c (constantSimplex_unit z₀) y x γ h₀ h₁

end CosliceTwo

end FusionFieldTheory
