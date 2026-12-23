import Canon.Lemmas.ClassicalLanglands.Fourier.InducedDeRham
import Canon.Lemmas.ClassicalLanglands.Fourier.MukaiTransform
import Canon.Lemmas.ClassicalLanglands.Fourier.Transform
import Canon.Lemmas.SatakeTheory.RankOne.ComplexTransformations
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Top forms inside the total de Rham complex

With a global frame of `n` vector fields on `X` a section of a module on `Z` gives the top form
with that value on the frame. Applied to `p^* M ⊗ P`, this puts the complex of the `p^* Mⁱ ⊗ P`
in the top degree of `DR(p^* M ⊗ P)`, naturally in the complex `M` of quasi-coherent `D_X`-modules:
the differential of each de Rham complex ends there.

## Main definitions

* `ClassicalLanglands.topForm`: sections as top forms.
* `ClassicalLanglands.ConnectionAlong.deRhamTopInclusion`: the natural map of complexes.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {n : ℕ}

section TopForm

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}
  (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))
  (p : Z ⟶ X)

/-- The values on the frame of the form given by a constant family. -/
theorem frameValues_ofFrame_const {N : Z.left.Modules} {W : Z.left.Opens} (x : Γ(N, W))
    (s : Set.powersetCard (Fin n) n) :
    (RelativeForm.ofFrame (p := p) F hF fun _ => x).frameValues F s = x :=
  congrFun ((RelativeForm.frameEquiv (p := p) F hF).apply_symm_apply fun _ => x) s

/-- The top form with the given value on the frame. -/
def topForm (N : Z.left.Modules) : N ⟶ (relativeForms p n).obj N :=
  Scheme.Modules.homOfSections (M := N) (N := (relativeForms p n).obj N)
    (fun W => AddMonoidHom.mk'
      (fun x => (RelativeForm.ofFrame F hF fun _ => x : RelativeForm p N n W))
      fun x y => (RelativeForm.frameEquiv F hF).symm.map_add (fun _ => x) fun _ => y)
    (fun {W V} h x => (RelativeForm.frameEquiv F hF).injective (funext fun s => by
      change (RelativeForm.ofFrame (p := p) F hF fun _ => N.res h x).frameValues F s =
        (RelativeForm.restrict h (RelativeForm.ofFrame (p := p) F hF fun _ => x)).frameValues F s
      rw [RelativeForm.frameValues_restrict, frameValues_ofFrame_const, frameValues_ofFrame_const]))
    (fun W c x => (RelativeForm.frameEquiv F hF).injective (funext fun s => by
      change (RelativeForm.ofFrame (p := p) F hF fun _ => c • x).frameValues F s =
        (c • RelativeForm.ofFrame (p := p) F hF fun _ => x).frameValues F s
      rw [RelativeForm.frameValues_smul, frameValues_ofFrame_const, frameValues_ofFrame_const]))

/-- `topForm` is natural. -/
theorem topForm_naturality {N N' : Z.left.Modules} (φ : N ⟶ N') :
    φ ≫ topForm F hF p N' = topForm F hF p N ≫ (relativeForms p n).map φ :=
  Scheme.Modules.hom_ext _ _ fun W => by
    ext x
    refine (RelativeForm.frameEquiv F hF).injective (funext fun s => ?_)
    change (RelativeForm.ofFrame (p := p) F hF fun _ => (φ.app W).hom x).frameValues F s =
      (RelativeForm.mapValues φ (RelativeForm.ofFrame (p := p) F hF fun _ => x)).frameValues F s
    rw [RelativeForm.frameValues_mapValues, frameValues_ofFrame_const, frameValues_ofFrame_const]

end TopForm

namespace ConnectionAlong

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))}
  (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))
  {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules}

/-- `p^* M ⊗ P` over the functions pulled back from the base, for quasi-coherent `D_X`-modules. -/
abbrev restrictedTensor (p : Z ⟶ X) (q : Z ⟶ S) (P : Z.left.Modules) [P.IsQuasicoherent] :
    DModule X ⥤ SheafOfModules.{u} (pulledBackSheaf q.left) :=
  forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P ⋙ (Scheme.Modules.qcProp Z.left).ι ⋙
    SheafOfModules.restrictScalars (pulledBackInclusion q.left)

instance [P.IsQuasicoherent] : (restrictedTensor p q P).Additive where
  map_add {_ _ f g} := by
    exact congrArg (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
      (congrArg InducedCategory.Hom.hom
        ((relativeTensorQuasicoherent p P).map_add (f := (forgetQuasicoherent X).map f)
          (g := (forgetQuasicoherent X).map g)))

variable (C : ConnectionAlong p q P) [P.IsQuasicoherent]

/-- `p^* M ⊗ P` as the top degree of `DR(p^* M ⊗ P)`. -/
def deRhamTopMap : restrictedTensor p q P ⟶
    (isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙ HomologicalComplex.eval _ _ 0 :=
  SatakeTheory.RankOne.insertTransformation (F₁ := forgetQuasicoherent X)
    (F₂ := relativeTensorQuasicoherent p P) (F₃ := (Scheme.Modules.qcProp Z.left).ι)
    (R := SheafOfModules.restrictScalars (pulledBackInclusion q.left)) (topForm F hF p)
    (topForm_naturality F hF p) (C.deRhamFunctorEvalIso n n 0 (by simp)).inv

/-- The complex of the `p^* Mⁱ ⊗ P` maps to `DR(p^* M ⊗ P)` through the top forms, naturally
in `M`. -/
def deRhamTopInclusion : (restrictedTensor p q P).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    C.totalDeRham n :=
  SatakeTheory.RankOne.columnInclusion (C.deRhamTopMap F hF) fun M =>
    C.isZero_deRhamFunctor_obj_X_one F hF M.obj

end ConnectionAlong

end ClassicalLanglands

end
