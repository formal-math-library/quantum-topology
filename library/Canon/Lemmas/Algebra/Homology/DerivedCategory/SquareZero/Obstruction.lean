/-
The obstruction class of a square-zero thickening of complexes.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Complexes

/-!
# The obstruction class of a square-zero thickening of complexes

For a square-zero thickening of the category of complexes of `B` with a natural flat cover, the
class of a flat presentation of a complex `N` is a morphism `N ⟶ (T N)⟦2⟧` of the derived
category, natural in `N`, independent of the presentation and of the cover, and it descends to the
derived category.

## Main definitions and results

* `CategoryTheory.SquareZeroThickening.Presentation.cls`, `Presentation.cls_naturality`
* `CategoryTheory.SquareZeroThickening.Cover.classNatTrans`,
  `Cover.classNatTrans_app_eq`
* `CategoryTheory.SquareZeroThickening.Cover.obstruction`, `Cover.obstruction_app`
-/

universe w v v' u u'

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace CategoryTheory.SquareZeroThickening

variable {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory.{w} B]
  {B' : Type u'} [Category.{v'} B'] [Abelian B']
  {𝔗 : SquareZeroThickening (CochainComplex B ℤ) B'} {N N' : CochainComplex B ℤ}

namespace Presentation

variable (P : 𝔗.Presentation N) (P' : 𝔗.Presentation N')

/-- The exact sequence with four terms of a flat presentation. -/
def fourTerm : CochainComplex.FourTerm (𝔗.T.obj N) N :=
  have := P.mono_left
  have := P.epi_right
  .ofExact P.left P.mid P.right P.left_mid P.mid_right P.exact_left_mid P.exact_mid_right

/-- The class of a flat presentation. -/
def cls : Q.obj N ⟶ (Q.obj (𝔗.T.obj N))⟦(2 : ℤ)⟧ :=
  P.fourTerm.cls

/-- **The class is natural in maps of presentations.** -/
theorem cls_naturality (n : N ⟶ N') (w : P.W ⟶ P'.W) (hw : P.π ≫ 𝔗.i.map n = w ≫ P'.π) :
    P.cls ≫ (Q.map (𝔗.T.map n))⟦(2 : ℤ)⟧' = Q.map n ≫ P'.cls := by
  obtain ⟨k, hk⟩ : ∃ k : P.K ⟶ P'.K, k ≫ P'.ι = P.ι ≫ w :=
    ⟨_, P'.shortExact.exact.lift_f (P.ι ≫ w) (by
      show (P.ι ≫ w) ≫ P'.π = 0
      rw [assoc, ← hw, reassoc_of% P.zero, zero_comp])⟩
  have := P.mono_left
  have := P.epi_right
  have := P'.mono_left
  have := P'.epi_right
  refine CochainComplex.FourTerm.cls_naturality P.fourTerm P'.fourTerm (𝔗.T.map n)
    (𝔗.red.map k) (𝔗.red.map w) n (P.left_naturality P' n k w hk.symm hw).symm ?_
    (P.right_naturality P' n w hw)
  simp only [fourTerm, CochainComplex.FourTerm.mid_ofExact]
  exact (𝔗.red.map_comp _ _).symm.trans ((congrArg 𝔗.red.map hk.symm).trans (𝔗.red.map_comp _ _))

end Presentation

namespace Cover

variable (𝔠 : 𝔗.Cover)

/-- **The classes of the presentations by a cover.** -/
def classNatTrans : Q ⟶ 𝔗.T ⋙ Q ⋙ shiftFunctor (DerivedCategory B) (2 : ℤ) where
  app N := (𝔠.presentation N).cls
  naturality N N' n := ((𝔠.presentation N).cls_naturality (𝔠.presentation N') n
    (𝔠.F.map (𝔗.i.map n)) (𝔠.η.naturality (𝔗.i.map n)).symm).symm

/-- **Every flat presentation computes the class.** -/
theorem classNatTrans_app_eq (P : 𝔗.Presentation N) : 𝔠.classNatTrans.app N = P.cls := by
  let P₁ : 𝔗.Presentation N :=
    { K := kernel (𝔠.η.app P.W ≫ P.π)
      W := 𝔠.F.obj P.W
      ι := kernel.ι _
      π := 𝔠.η.app P.W ≫ P.π
      zero := kernel.condition _
      shortExact :=
        have : Epi (𝔠.η.app P.W ≫ P.π) := epi_comp _ _
        { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
      isFlat := 𝔠.isFlat _ }
  have h₀ := P₁.cls_naturality (𝔠.presentation N) (𝟙 N) (𝔠.F.map P.π) (by
    show (𝔠.η.app P.W ≫ P.π) ≫ _ = 𝔠.F.map P.π ≫ 𝔠.η.app (𝔗.i.obj N)
    rw [𝔗.i.map_id, comp_id]
    exact (𝔠.η.naturality P.π).symm)
  have h := P₁.cls_naturality P (𝟙 N) (𝔠.η.app P.W) (by
    show (𝔠.η.app P.W ≫ P.π) ≫ _ = _
    rw [𝔗.i.map_id, comp_id])
  simp only [CategoryTheory.Functor.map_id, comp_id, id_comp] at h₀ h
  exact h₀.symm.trans h

variable (Td : DerivedCategory B ⥤ DerivedCategory B) (e : Q ⋙ Td ≅ 𝔗.T ⋙ Q)

/-- **The obstruction on the derived category**, for a functor induced by the twist. -/
def obstruction : 𝟭 (DerivedCategory B) ⟶ Td ⋙ shiftFunctor (DerivedCategory B) (2 : ℤ) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) (Q ⋙ 𝟭 _)
    (Q ⋙ Td ⋙ shiftFunctor (DerivedCategory B) (2 : ℤ)) _ _
    (𝔠.classNatTrans ≫ Functor.whiskerRight e.inv (shiftFunctor _ (2 : ℤ)))

/-- The obstruction at a complex is the class of any of its flat presentations. -/
theorem obstruction_app (P : 𝔗.Presentation N) :
    (𝔠.obstruction Td e).app (Q.obj N) = P.cls ≫ (e.inv.app N)⟦(2 : ℤ)⟧' := by
  rw [← 𝔠.classNatTrans_app_eq P]
  simp [obstruction, Localization.liftNatTrans_app]

end Cover

end CategoryTheory.SquareZeroThickening

end
