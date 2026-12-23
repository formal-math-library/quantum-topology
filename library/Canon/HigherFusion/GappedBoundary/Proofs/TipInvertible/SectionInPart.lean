/-
Boundary values with fusion endomorphisms over a fusion loop category have sections.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.TargetLoops
import Canon.HigherFusion.GappedBoundary.Proofs.EndFusionValue
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ScalarExistence
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.NullWhiskering
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# Sections in the fully dualizable part

In the fully dualizable part 1-morphisms and 2-morphisms have adjoints. An arrow whose
endomorphisms form a non-zero category is not absorbed by the scalar `0`, so it has a section
when the loops at its target form a fusion category.

* `HigherFusion.exists_adjunction_hasPartner`: right adjoints, with adjoint units and counits.
* `HigherFusion.FusEmbedding.exists_hasSection`: sections.
-/

universe v

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading TensorCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- Every class has an adjoint class when the arrows have adjoints. -/
theorem exists_isAdjointPair_of_admitsAdjointCells {n : ℕ}
    {Y : NUpleSimplicialSpace.{0} (n + 2)} (hY : IsCompleteNFoldSegal Y)
    (h : AdmitsAdjointCells (Y.cells 1)) {a b : Y.Obj} (φ : hoCat.mk a ⟶ hoCat.mk b) :
    ∃ ψ, IsAdjointPair hY φ ψ := by
  obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice φ
  obtain ⟨-, g, ⟨A⟩⟩ := adjoints_of_admitsAdjointCells hY h ((markedHom hY a b).obj (hoCat.mk p))
  have := essSurj_markedHom hY b a
  exact ⟨_, p, ((markedHom hY b a).objPreimage g).as, rfl, rfl,
    ⟨A.ofIsoRight ((markedHom hY b a).objObjPreimageIso g).symm⟩⟩

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)

/-- **Arrows have right adjoints with adjoint units and counits** when arrows and the arrows
between them have adjoints. -/
theorem exists_adjunction_hasPartner (h₁ : AdmitsAdjointCells (X.cells 1))
    (h₂ : ∀ a b, AdmitsAdjointCells ((X.homSpace a b).cells 1)) {u x : X.Obj}
    (f : (X.homSpace u x).Obj) :
    ∃ (g : (X.homSpace x u).Obj) (adj : Bicategory.Adjunction
        ((arrowHom hX u x).obj (hoCat.mk f)) ((arrowHom hX x u).obj (hoCat.mk g))),
      HasPartner hX adj.unit ∧ HasPartner hX adj.counit := by
  obtain ⟨-, g, ⟨A⟩⟩ := adjoints_of_admitsAdjointCells (n := n + 1) hX h₁
    ((arrowHom hX u x).obj (hoCat.mk f))
  have := essSurj_markedHom (n := n + 1) hX x u
  let adj := A.ofIsoRight ((arrowHom hX x u).objObjPreimageIso g).symm
  have key : ∀ {a b : X.Obj} {F G : markedObj (n := n + 1) hX a ⟶ markedObj (n := n + 1) hX b}
      (θ : F ⟶ G), HasPartner hX θ := fun {a b F G} θ => by
    obtain ⟨p, ⟨i⟩⟩ := exists_arrowHom_iso hX F
    obtain ⟨q, ⟨j⟩⟩ := exists_arrowHom_iso hX G
    obtain ⟨ψ, hψ⟩ := exists_isAdjointPair_of_admitsAdjointCells
      (isCompleteNFoldSegal_homSpace hX a b) (h₂ a b)
      ((arrowHom hX a b).preimage (i.inv ≫ θ ≫ j.hom))
    exact ⟨p, q, i, j, _, ψ, by simp, hψ⟩
  exact ⟨((arrowHom hX x u).objPreimage g).as, adj, key _, key _⟩

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An arrow with non-zero endomorphisms is not absorbed by the scalar `0`. -/
theorem not_isNullCell_idHom {u x : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace u x).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) (hf : E.IsEndCategory Φ.carrier f)
    {o : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} {ψ : o ⟶ o}
    (hψ : E.IsUnitScalar 0 ψ) :
    ¬ IsNullCell ψ (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u x).idHom f)) := fun H => by
  obtain ⟨EC, hEC⟩ := (FurtherNotions.EndAlgebra.isEndCategory_iff E).1 hf
  have h0 := hEC 0 (𝟙 _) (𝟙 _) ⟨o, ψ, hψ, H⟩
  rw [zero_smul, CategoryTheory.Functor.map_id] at h0
  exact hΦ.2 ((IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 h0)
    (realizeIdIso (X := E.part.obj (1 : ℕ)) EC).symm))

set_option maxHeartbeats 1600000 in
/-- **An arrow with non-zero endomorphisms has a section** with a right adjoint, whose unit and
counit have partners, when the loops at its target are semisimple with simple identity. -/
theorem exists_hasSection_of_simple {u x : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace u x).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) (hf : E.IsEndCategory Φ.carrier f) {B : Type 1} [Category.{0} B]
    [Abelian B] [IsSemisimple B]
    (R : hoCat ((((E.part.obj (1 : ℕ)).homSpace x x).homSpace ((E.part.obj (1 : ℕ)).idHom x))
      ((E.part.obj (1 : ℕ)).idHom x)) ⥤ B) [R.IsEquivalence]
    [Simple (R.obj (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace x x).idHom
      ((E.part.obj (1 : ℕ)).idHom x))))] :
    ∃ (g : ((E.part.obj (1 : ℕ)).homSpace x u).Obj) (adj : Bicategory.Adjunction
        ((arrowHom (E.part_complete.2 (1 : ℕ)) u x).obj (hoCat.mk f))
        ((arrowHom (E.part_complete.2 (1 : ℕ)) x u).obj (hoCat.mk g))),
      HasPartner (E.part_complete.2 (1 : ℕ)) adj.unit ∧
        HasPartner (E.part_complete.2 (1 : ℕ)) adj.counit ∧
          HasSection (E.part_complete.2 (1 : ℕ)) f g := by
  obtain ⟨g, adj, hη, hε⟩ := exists_adjunction_hasPartner (n := 0) (X := E.part.obj (1 : ℕ))
    (E.part_complete.2 (1 : ℕ)) (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2)
    (admitsAdjointCells_homSpace E.isPart.2.1.2) f
  obtain ⟨c, ψ, hψ⟩ := E.exists_isScalar 0
  exact ⟨g, adj, hη, hε, hasSection_of_adjunction E.part_complete adj hε (o := c) (Iso.refl _)
    (E.not_isNullCell_idHom hΦ hf hψ) R⟩

set_option maxHeartbeats 1600000 in
/-- **An arrow with non-zero endomorphisms into an object with fusion loops has a section** with
a right adjoint, whose unit and counit have partners. -/
theorem exists_hasSection {u x : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace u x).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) (hf : E.IsEndCategory Φ.carrier f) {B : Type 1} [Category.{0} B]
    [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B]
    (hx : E.IsLoopCategory B x) :
    ∃ (g : ((E.part.obj (1 : ℕ)).homSpace x u).Obj) (adj : Bicategory.Adjunction
        ((arrowHom (E.part_complete.2 (1 : ℕ)) u x).obj (hoCat.mk f))
        ((arrowHom (E.part_complete.2 (1 : ℕ)) x u).obj (hoCat.mk g))),
      HasPartner (E.part_complete.2 (1 : ℕ)) adj.unit ∧
        HasPartner (E.part_complete.2 (1 : ℕ)) adj.counit ∧
          HasSection (E.part_complete.2 (1 : ℕ)) f g := by
  obtain ⟨LC, -⟩ := hx
  obtain ⟨hab, heq⟩ := IsLocallyFinite.abelian (k := ℂ) (C := B)
  subst heq
  have := LC.isEquivalence
  have hs : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
  have := Simple.of_iso (realizeIdIso (X := E.part.obj (1 : ℕ)) LC.toEndComparisons)
  exact E.exists_hasSection_of_simple hΦ hf LC.realize

end FusEmbedding

end HigherFusion

end
