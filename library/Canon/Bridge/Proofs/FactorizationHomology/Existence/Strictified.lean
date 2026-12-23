/-
The symmetric monoidal functor of coherent data with given readings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.GaugeReadings
import Canon.Bridge.Proofs.FactorizationHomology.Families.SymMon

/-!
# Coherent data with given readings as a functor

Replacing the values of coherent data on all families of surfaces by isomorphic readings keeps
the universality of the values at covers, so the replaced data still give a symmetric monoidal
functor.

* `FamPseudo.isUniversalHom_strictify`, `FamPseudo.isSymMonFunctor_strictify`.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge.FamPseudo

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
    fun _ => True}
  (G : V.Gauge)

/-- Replaced values are universal where the values are. -/
theorem isUniversalHom_strictify {X Y : FamIn (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) fun _ => True} (f : X.1 ⟶ Y.1)
    (h : IsUniversalHom ((V.val X Y).obj ⟨f⟩)) :
    IsUniversalHom (((strictify G).val X Y).obj ⟨f⟩) :=
  isUniversalHom_of_iso h (Groupoid.inv (G.iso f))

/-- With universal values at covers the replaced data give a symmetric monoidal functor. -/
theorem isSymMonFunctor_strictify
    (hV : ∀ (X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) (F : X ⟶ Y), IsCoverHom F →
        IsUniversalHom ((V.val ⟨X, fun _ => trivial⟩ ⟨Y, fun _ => trivial⟩).obj ⟨F⟩)) :
    IsSymMonFunctor (Mfld2Op.{w + 1} false).2 (PrOp.proj k)
      ((strictify G).toMap (𝟙 (Mfld2Op.{w + 1} false).1) fun _ _ => trivial) :=
  toOn_toMap (strictify G) (𝟙 _) (fun _ _ => trivial) ▸
    FamPseudoOn.isSymMonFunctor_toMap (strictify G).toOn fun X Y F hF =>
      isUniversalHom_strictify G (X := ⟨X, fun _ => trivial⟩) (Y := ⟨Y, fun _ => trivial⟩)
        F (hV X Y F hF)

end FactorizationHomology.Bridge.FamPseudo

end
