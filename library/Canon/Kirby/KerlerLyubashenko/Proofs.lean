/-
Kerler–Lyubashenko functors on 4-dimensional 2-handlebodies: proofs.
-/
import Canon.Kirby.HandlebodyPresentation.Proofs
import Canon.Kirby.KerlerLyubashenko.Proofs.Existence
import Canon.Kirby.KerlerLyubashenko.Statements
import Canon.Lemmas.TensorCat.LyubashenkoEndExistence
import Canon.Lemmas.TensorCat.LyubashenkoEndIntegral

/-!
# Existence of Kerler–Lyubashenko functors: proofs

The proof of `Kirby.exists_kerlerLyubashenko`.
-/

universe w v u

open CategoryTheory MonoidalCategory

-- The instance path of the statements: the quiver of a category is that of its category structure.
attribute [local instance 2000] CategoryTheory.CategoryStruct.toQuiver

namespace Kirby

/-- Existence of the 4-dimensional Kerler–Lyubashenko functor.

Route: the genus one object is a BP Hopf algebra by the calculus of handles
(`Kirby.exists_bpHopfObj_one_proved`). The end is built from a projective generator
(`CategoryTheory.RibbonCategory.LyubashenkoEnd.nonempty_of_isFiniteAbelian`) and its integrals, by
the theorem of Lyubashenko and Shimizu, come from the distinguished invertible object being the unit
(`CategoryTheory.RibbonCategory.LyubashenkoEnd.exists_integral_cointegral`). The functor is the
contraction of diagrams on the coend (`Kirby.exists_kerlerLyubashenko_of_isTwoSidedIntegral`): a
component is closed by an element absorbing parallel strands and a dotted component by an
endomorphism of the identity functor, words of elementary pieces act on families indexed by colours,
in place of the functor of Reshetikhin and Turaev, 2-deformations keep that action
(`Kirby.KL.valueRule_of_data`), and the value of each handle is the structure morphism of the end.
Departure: the algebraic presentation of Bobtcheva and Piergallini is not used to define the
functor; its invariance is checked on diagrams. -/
theorem exists_kerlerLyubashenko_proved
    (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] (hC : IsUnimodularCategory k C) :
    (∃ H : BPHopfObj HandlebodyCat.one, H.HasStructureMaps HandlebodyCat.mulHandle
      HandlebodyCat.unitHandle HandlebodyCat.comulHandle HandlebodyCat.counitHandle
      HandlebodyCat.antipodeHandle HandlebodyCat.ribbonHandle HandlebodyCat.integralHandle
      HandlebodyCat.cointegralHandle) ∧
    Nonempty (RibbonCategory.LyubashenkoEnd C) ∧
    ∀ E : RibbonCategory.LyubashenkoEnd C,
      (∃ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
          (∀ l', E.IsTwoSidedIntegral l' → ∃ c : k, l' = c • l) ∧
          (∀ L', E.IsTwoSidedCointegral L' → ∃ c : k, L' = c • L)) ∧
      ∀ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l → E.IsTwoSidedCointegral L → L ≫ l = 𝟙 (𝟙_ C) →
          ∃ (J : HandlebodyCat ⥤ C) (_ : J.Braided), IsKerlerLyubashenko J E l L :=
  ⟨exists_bpHopfObj_one_proved.imp fun _ h => h.1,
    RibbonCategory.LyubashenkoEnd.nonempty_of_isFiniteAbelian k C,
    fun E => ⟨E.exists_integral_cointegral k hC,
      fun _ _ hl hL hLl => exists_kerlerLyubashenko_of_isTwoSidedIntegral k hl hL hLl⟩⟩

end Kirby
