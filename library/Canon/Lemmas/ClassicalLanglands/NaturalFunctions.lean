import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.Curve.Square.Integral
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ConstantFunctions

/-!
# Functions on a proper variety are constant

A function on a prestack gives an element of `R` for every point over an algebra `R`, natural in the
point.  On a scheme it is a global function, so on a proper integral scheme over an algebraically
closed field it is a constant.

## Main results

* `AlgebraicGeometry.Scheme.exists_appTop_eq_of_natural`: natural functions are global functions.
* `ClassicalLanglands.hasConstantFunctions_schemePrestack`: natural functions are constants, also on
  products (`ClassicalLanglands.hasConstantFunctions_schemePrestack_tensor`).
-/

universe u

open CategoryTheory Opposite Polynomial DerivedGeometry MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : CommRingCat.{u}} {W : Over (Spec k)}

/-- A natural function on the points of a scheme is a global function. -/
theorem exists_appTop_eq_of_natural (f : ∀ R : CommAlgCat.{u} k, ((schemePoints k).obj W).obj R → R)
    (hf : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) x,
      f S (((schemePoints k).obj W).map φ x) = φ.hom (f R x)) :
    ∃ s : Γ(W.left, ⊤), ∀ R (x : (algSpec k).obj (op R) ⟶ W),
      x.left.appTop s = (ΓSpecIso (CommRingCat.of R)).inv (f R x) := by
  let τ : (schemePoints k).obj W ⟶
      (schemePoints k).obj ((algSpec k).obj (op (CommAlgCat.of k k[X]))) :=
    { app R := ↾fun x => (algSpec k).map (CommAlgCat.ofHom (aeval (f R x))).op
      naturality R S φ := by
        ext x
        refine Eq.trans (congrArg (fun a => (algSpec k).map (Quiver.Hom.op a)) ?_)
          ((algSpec k).map_comp φ.op (CommAlgCat.ofHom (aeval (f R x))).op)
        refine CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)
        exact (aeval_X _).trans ((hf φ x).trans (congrArg φ.hom (aeval_X (f R x)).symm)) }
  obtain ⟨g, hg⟩ := exists_hom_schemePoints τ
  refine ⟨g.left.appTop ((ΓSpecIso (CommRingCat.of k[X])).inv X), fun R x => ?_⟩
  have h : x ≫ g = (algSpec k).map (CommAlgCat.ofHom (aeval (f R x))).op :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg R) x
  have h' := congrArg (fun a => a.left.appTop ((ΓSpecIso (CommRingCat.of k[X])).inv X)) h
  have e := ConcreteCategory.congr_hom (ΓSpecIso_inv_naturality (R := CommRingCat.of k[X])
    (S := CommRingCat.of R) (CommRingCat.ofHom (aeval (R := k) (f R x)).toRingHom)) X
  refine h'.trans (e.symm.trans (congrArg (ΓSpecIso (CommRingCat.of R)).inv (aeval_X _)))

end AlgebraicGeometry.Scheme

namespace ClassicalLanglands

open AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {W : Over (Spec (CommRingCat.of k))}

/-- **Functions on a proper variety are constants.** -/
theorem hasConstantFunctions_schemePrestack [IsIntegral W.left] [UniversallyClosed W.hom]
    [LocallyOfFiniteType W.hom] : (schemePrestack W).HasConstantFunctions := by
  intro f hf
  obtain ⟨s, hs⟩ := Scheme.exists_appTop_eq_of_natural (W := W) (fun R x => f ⟨R, x⟩)
    fun {R S} φ x => (hf (CategoryOfElements.homMk ⟨R, x⟩ ⟨S, _⟩ φ rfl)).symm
  obtain ⟨c, rfl⟩ := (bijective_appTop_of_universallyClosed W.hom).2 s
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom c, fun ⟨R, x⟩ => ?_⟩
  have h : (x.left ≫ W.hom).appTop c = (Scheme.ΓSpecIso (CommRingCat.of R)).inv (f ⟨R, x⟩) :=
    hs R x
  rw [Over.w x] at h
  have e := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k R))) c
  exact ((Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of R)) _).symm.trans
    (congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom h.symm)).trans e

/-- Functions on a product of smooth proper connected schemes are constants. -/
theorem hasConstantFunctions_schemePrestack_tensor {V W : Over (Spec (CommRingCat.of k))}
    [IsProper V.hom] [Smooth V.hom] [ConnectedSpace V.left]
    [IsProper W.hom] [Smooth W.hom] [ConnectedSpace W.left] :
    (schemePrestack (V ⊗ W)).HasConstantFunctions := by
  have : IsProper (V ⊗ W).hom :=
    inferInstanceAs (IsProper (Limits.pullback.fst V.hom W.hom ≫ V.hom))
  have : IsIntegral (V ⊗ W).left := isIntegral_pullback_of_smooth V.hom W.hom
  exact hasConstantFunctions_schemePrestack

end ClassicalLanglands

end
