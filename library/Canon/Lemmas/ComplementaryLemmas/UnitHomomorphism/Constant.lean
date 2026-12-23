/-
A constant symmetric monoidal homomorphism to a bicategory with one object and one 1-cell.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Source
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon
import Canon.Lemmas.Bicategory.BraidSquares
import Canon.Lemmas.Bicategory.PentagonSquares

/-!
# Constant homomorphisms to a bicategory with one object and one 1-cell

A symmetric monoidal category has a symmetric monoidal homomorphism to each symmetric monoidal
bicategory with one object and one 1-cell.  Its cells correct the pentagonator and the hexagonators
of the target.
-/

universe w v u

open CategoryTheory Bicategory DiscDeloop Supplements
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

variable (D : Type u) [Category.{v} D] (K : Type w) [AddCommGroup K]

/-- The constant homomorphism. -/
def constantFunctor : LocallyDiscrete D ⥤ᵖ DiscDeloop PUnit.{1} K where
  obj _ := ⟨⟨⟩⟩
  map _ := 𝟙 _
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := val_injective (add_zero (0 : K)).symm
  map₂_whisker_left _ _ _ _ := val_injective (by simp)
  map₂_whisker_right _ _ := val_injective (by simp)
  map₂_associator _ _ _ := val_injective (by simp)
  map₂_left_unitor _ := val_injective (by simp)
  map₂_right_unitor _ := val_injective (by simp)

section Values

variable {D K} {X Y Z : LocallyDiscrete D}

/-- The constant homomorphism sends 2-cells to identities. -/
@[simp] theorem val_constantFunctor_map₂ {f g : X ⟶ Y} (η : f ⟶ g) :
    val K ((constantFunctor D K).map₂ η) = 0 := rfl

/-- The unit constraint of the constant homomorphism is an identity. -/
@[simp] theorem val_constantFunctor_mapId :
    val K ((constantFunctor D K).mapId X).hom = 0 := rfl

/-- The composition constraint of the constant homomorphism is an identity. -/
@[simp] theorem val_constantFunctor_mapComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    val K ((constantFunctor D K).mapComp f g).hom = 0 := rfl

end Values

section Monoidal

variable [MonoidalCategory D]

/-- The comparison of tensor products of the constant homomorphism. -/
def constantComparison : Bicategory.Equivalence
    (((constantFunctor D K).prod (constantFunctor D K)).comp (DiscDeloop.tensor PUnit.{1} K))
    ((LocallyDiscrete.monoidalBicategory D).tensor.comp (constantFunctor D K)) :=
  equivOfEq _ _ (fun _ => rfl) (fun _ => add_zero (0 : K)) (fun _ => by
    show ((0 : K) + 0) + 0 = 0 + 0
    simp) fun _ _ => by
    show ((0 : K) + 0) + 0 = 0 + 0
    simp

/-- The comparison of tensor products is natural with identities. -/
@[simp] theorem val_constantComparison {X X' : LocallyDiscrete D × LocallyDiscrete D} (f : X ⟶ X') :
    val K ((constantComparison D K).hom.naturality f).hom = 0 := rfl

variable {K} (p : K)

/-- The cells of the constant homomorphism. -/
def constantData : MonoidalHomomorphismData (LocallyDiscrete.monoidalBicategory D).tensorUnit
    (tensorUnit PUnit.{1} K) where
  toPseudofunctor := constantFunctor D K
  χ := constantComparison D K
  ι := Bicategory.Equivalence.id _
  ω _ _ _ := isoOf (-p)
  ω_naturality _ _ _ := val_injective (by
    set_option backward.isDefEq.respectTransparency false in
      simp [tensorComparisonNat, Pseudofunctor.mapSquare])
  γ _ := isoOf (-p)
  γ_naturality _ := val_injective (by
    set_option backward.isDefEq.respectTransparency false in
      simp [tensorComparisonNat, Pseudofunctor.mapSquare])
  δ _ := isoOf 0
  δ_naturality _ := val_injective (by
    set_option backward.isDefEq.respectTransparency false in
      simp [tensorComparisonNat, Pseudofunctor.mapSquare])

/-- The cells of the constant homomorphism satisfy (HTA1). -/
theorem constantData_hta1 :
    (constantData D p).HTA1 (LocallyDiscrete.monoidalBicategory D) (pointMonoidal p) := by
  refine (MonoidalHomomorphismData.hta1_iff (MB' := pointMonoidal p) (constantData D p)).2
    fun A B X Y => val_injective ?_
  set_option backward.isDefEq.respectTransparency false in
    simp [MonoidalHomomorphismData.pentagonFirst, MonoidalHomomorphismData.pentagonMiddle,
      MonoidalHomomorphismData.pentagonLast, MonoidalHomomorphismData.pentagonSecond,
      MonoidalHomomorphismData.pentagonFourth, MonoidalHomomorphismData.tensorSquare,
      MonoidalHomomorphismData.ωSquareAt, MonoidalHomomorphismData.ωSquare, conjSquare,
      MonoidalHomomorphismData.idSquare, MonoidalHomomorphismData.unitEnd, sqVPaste,
      MonoidalHomomorphismData.splitLeft, MonoidalHomomorphismData.splitRight,
      tensorComparisonNat, Pseudofunctor.mapComp₃, constantData, pointMonoidal]

end Monoidal

variable [MonoidalCategory D] [SymmetricCategory D] {K} (p s : K)

/-- The braided cells of the constant homomorphism. -/
def constantBraidedData : BraidedMonoidalHomomorphismData
    (LocallyDiscrete.symMonBicat D).sylleptic.toBraidedMonoidalBicategory (pointBraided p s) where
  toMonoidalHomomorphismData := constantData D p
  u _ _ := isoOf (-(p + s))
  u_naturality _ _ := val_injective (by
    set_option backward.isDefEq.respectTransparency false in
      simp [tensorComparisonNat, Pseudofunctor.mapSquare, constantData, pointMonoidal,
        pointBraided, SymmetricBicategory.braidedOf])

/-- The cells of the constant homomorphism satisfy (BHA1). -/
theorem constantBraidedData_bha1 : (constantBraidedData D p s).BHA1 := by
  refine (BraidedMonoidalHomomorphismData.bha1_iff _).2 fun A B X => val_injective ?_
  set_option backward.isDefEq.respectTransparency false in
    simp [BraidedMonoidalHomomorphismData.braidOuter, BraidedMonoidalHomomorphismData.braidLeft,
      BraidedMonoidalHomomorphismData.braidRight, MonoidalHomomorphismData.ωSquare, sqVPaste,
      MonoidalHomomorphismData.idSquare, tensorComparisonNat, Pseudofunctor.mapComp₃,
      constantData, constantBraidedData, pointMonoidal, pointBraided, SymmetricBicategory.braidedOf]
  change 2 • p + s + (-s + -p + -s) = p + -s
  abel

/-- The cells of the constant homomorphism satisfy (BHA2). -/
theorem constantBraidedData_bha2 : (constantBraidedData D p s).BHA2 := by
  refine (BraidedMonoidalHomomorphismData.bha2_iff _).2 fun A B X => val_injective ?_
  set_option backward.isDefEq.respectTransparency false in
    simp [BraidedMonoidalHomomorphismData.braidOuterLeft, BraidedMonoidalHomomorphismData.braidLeft,
      BraidedMonoidalHomomorphismData.braidRight, BraidedMonoidalHomomorphismData.ωStarSquare,
      MonoidalHomomorphismData.ωStar, TensorComparison.ωStar, sqVPaste,
      MonoidalHomomorphismData.idSquare, tensorComparisonNat, Pseudofunctor.mapComp₃,
      constantData, constantBraidedData, pointMonoidal, pointBraided, SymmetricBicategory.braidedOf]
  change s + (-s + -p + (-p + (-s + -p))) = -p + (-s + -p + -p)
  abel

/-- The cells of the constant homomorphism satisfy (SHA1). -/
theorem constantBraidedData_sha1 : TensorComparison.SyllepsisCompatible
    (Sy := (LocallyDiscrete.symMonBicat D).sylleptic) (Sy' := pointSylleptic p s)
    (constantBraidedData D p s).χ.hom (constantBraidedData D p s).u := fun A B => by
  have h := DiscDeloopLaws.val_fullTwistIso (pointSylleptic p s).syllepsis
    ((constantBraidedData D p s).obj A) ((constantBraidedData D p s).obj B)
  apply val_injective
  set_option backward.isDefEq.respectTransparency false in
    simp [constantBraidedData, constantData]
  exact h.trans (show -(2 • p + 2 • s) = _ by abel)

end ComplementaryLemmas.UnitHomomorphism
