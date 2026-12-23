import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.Fourier.TensorAffine
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Stability

/-!
# Exactness of the tensor product with a line bundle along a flat morphism

For a flat `p : Z ⟶ X` and an invertible `P` on `Z`, the functor `M ↦ p⁻¹M ⊗ P` on quasi-coherent
modules is exact: on affine opens it is tensoring with flat modules.

## Main results

* `ClassicalLanglands.relativeTensorQuasicoherent`: the functor.
* `ClassicalLanglands.preservesHomology_relativeTensorQuasicoherent`: it is exact.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace TensorProduct

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)
  (P : Z.left.Modules) {U : X.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)

/-- On affine opens the sections of an invertible module are flat over the functions on `X` if
`p` is flat. -/
theorem flat_pulledModule (hflat : Flat p.left) (hP : P.IsInvertible) (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) :
    letI := pulledModule p P h
    Module.Flat Γ(X.left, U) Γ(P, W) := by
  let := pulledModule p P h
  let : Algebra Γ(X.left, U) Γ(Z.left, W) := (p.left.appLE U W h).hom.toAlgebra
  have : IsScalarTower Γ(X.left, U) Γ(Z.left, W) Γ(P, W) := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat Γ(X.left, U) Γ(Z.left, W) := p.left.flat_appLE hU hW h
  have := hP.invertible_sections hW
  exact Module.Flat.trans Γ(X.left, U) Γ(Z.left, W) Γ(P, W)

variable [P.IsQuasicoherent]

/-- `M ↦ p⁻¹M ⊗ P` on quasi-coherent modules. -/
def relativeTensorQuasicoherent :
    (Scheme.Modules.qcProp X.left).FullSubcategory ⥤
      (Scheme.Modules.qcProp Z.left).FullSubcategory :=
  (Scheme.Modules.qcProp Z.left).lift
    ((Scheme.Modules.qcProp X.left).ι ⋙ SheafOfModules.forget _ ⋙ (moduleBimodule p P).sheafTensor)
    fun M => isQuasicoherent_relativeTensor p M.obj P

instance : (relativeTensorQuasicoherent p P).Additive where
  map_add {_ _ f g} := InducedCategory.hom_ext
    ((moduleBimodule p P).sheafTensor.map_add (f := f.hom.val) (g := g.hom.val))

omit [P.IsQuasicoherent] in
/-- Sections on affine opens, naturally. -/
theorem map_affinePair {M N : X.left.Modules} (f : M ⟶ N)
    (a : letI := pulledModule p P h
      Γ(P, W) ⊗[Γ(X.left, U)] Γ(M, U)) :
    letI := pulledModule p P h
    Scheme.Modules.Hom.app (M := relativeTensor p M P) (N := relativeTensor p N P)
        ((moduleBimodule p P).sheafTensor.map f.val) W
        (Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W
          (presheafPairing p M P h a)) =
      Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj N.val) W
        (presheafPairing p N P h (LinearMap.lTensor Γ(P, W)
          ({ toFun := f.app U
             map_add' := map_add _
             map_smul' := f.app_smul } : Γ(M, U) →ₗ[Γ(X.left, U)] Γ(N, U)) a)) := by
  let := pulledModule p P h
  refine (Scheme.Modules.map_sheafificationSection ((moduleBimodule p P).tensorMap f.val) W _).trans
    (congrArg (Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj N.val) W) ?_)
  induction a using TensorProduct.induction_on with
  | zero =>
    rw [map_zero (presheafPairing p M P h), map_zero (LinearMap.lTensor Γ(P, W) _),
      map_zero (presheafPairing p N P h)]
    exact map_zero ((moduleBimodule p P).tensorMapApp f.val W)
  | tmul t m =>
    exact ((moduleBimodule p P).tensorMapApp_tmul (M := M.val) f.val ⟨U, h⟩ t m)
  | add a b ha hb =>
    rw [map_add (presheafPairing p M P h), map_add (LinearMap.lTensor Γ(P, W) _),
      map_add (presheafPairing p N P h)]
    exact (map_add ((moduleBimodule p P).tensorMapApp f.val W) _ _).trans
      (congrArg₂ (· + ·) ha hb)

/-- `M ↦ p⁻¹M ⊗ P` is exact on quasi-coherent modules for a flat `p` and an invertible `P`. -/
theorem exact_map_relativeTensorQuasicoherent (hflat : Flat p.left) (hP : P.IsInvertible)
    {S : ShortComplex (Scheme.Modules.qcProp X.left).FullSubcategory} (hS : S.Exact) :
    (S.map (relativeTensorQuasicoherent p P)).Exact := by
  refine Scheme.Modules.exact_of_exact_affineSections (fun U : X.left.affineOpens => p.left ⁻¹ᵁ U.1)
    (by rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]) ?_
  rintro W hW ⟨⟨U, hU⟩, h⟩
  have : S.X₁.obj.IsQuasicoherent := S.X₁.property
  have : S.X₂.obj.IsQuasicoherent := S.X₂.property
  have : S.X₃.obj.IsQuasicoherent := S.X₃.property
  let := pulledModule p P h
  have := flat_pulledModule p P h hflat hP hU hW
  let lin {M N : X.left.Modules} (f : M ⟶ N) : Γ(M, U) →ₗ[Γ(X.left, U)] Γ(N, U) :=
    { toFun := f.app U
      map_add' := map_add _
      map_smul' := f.app_smul }
  have hex : Function.Exact (lin S.f.hom) (lin S.g.hom) := by
    intro m
    refine ⟨fun hm => (ShortComplex.ab_exact_iff _).1
      (Scheme.Modules.exact_affineSections hU hS) m hm, ?_⟩
    rintro ⟨a, rfl⟩
    exact congr(($(congrArg InducedCategory.Hom.hom S.zero)).app U a)
  have hT := Module.Flat.lTensor_exact Γ(P, W) hex
  refine (ShortComplex.ab_exact_iff _).2 fun y hy => ?_
  obtain ⟨b, rfl⟩ := (bijective_affinePair p S.X₂.obj P h hU hW).2 y
  have hb : LinearMap.lTensor Γ(P, W) (lin S.g.hom) b = 0 :=
    (bijective_affinePair p S.X₃.obj P h hU hW).1
      ((map_affinePair p P h S.g.hom b).symm.trans (hy.trans
        ((congrArg _ (map_zero (presheafPairing p S.X₃.obj P h))).trans (map_zero _)).symm))
  obtain ⟨a, rfl⟩ := (hT b).1 hb
  exact ⟨_, map_affinePair p P h S.f.hom a⟩

/-- `M ↦ p⁻¹M ⊗ P` preserves homology on quasi-coherent modules. -/
theorem preservesHomology_relativeTensorQuasicoherent (hflat : Flat p.left) (hP : P.IsInvertible) :
    (relativeTensorQuasicoherent p P).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS =>
    exact_map_relativeTensorQuasicoherent p P hflat hP hS

end ClassicalLanglands

end
