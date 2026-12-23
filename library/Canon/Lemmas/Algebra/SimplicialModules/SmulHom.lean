import Canon.Lemmas.Algebra.SimplicialModules.TensorHom
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Base change of simplicial modules

A map of simplicial modules over a map of simplicial rings extends to the tensor product with the
target ring, which is bijective when bases go to bases.

## Main definitions and results

* `SimplicialDifferential.smulHom v g`, with `smulHom_tmul`, `differential_comp_smulHom`.
* `SimplicialDifferential.smulHom_bijective`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct

namespace SimplicialDifferential

variable {A R : SimplicialObject CommRingCat.{u}}
  (v : A ⋙ forget₂ CommRingCat RingCat ⟶ R ⋙ forget₂ CommRingCat RingCat)
  {K : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
  {T : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}
  (g : K ⟶ (PresheafOfModules.restrictScalars v).obj T)

/-- The target ring, as a module over the source ring. -/
noncomputable abbrev ringModule : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  (PresheafOfModules.restrictScalars v).obj
    (PresheafOfModules.unit (R ⋙ forget₂ CommRingCat RingCat))

/-- The product of a scalar of the target ring and a value of `g`. -/
noncomputable def smulValue (n : SimplexCategoryᵒᵖ) (x : K.obj n) (r : (ringModule v).obj n) :
    ((PresheafOfModules.restrictScalars v).obj T).obj n :=
  ((show R.obj n from r) • (show T.obj n from g.app n x) : T.obj n)

/-- The extension of `g` to the tensor product with the target ring. -/
noncomputable def smulHom : K ⊗ ringModule v ⟶ (PresheafOfModules.restrictScalars v).obj T :=
  bilinearHom (smulValue v g)
    (fun n x x' r => by
      change (show R.obj n from r) • (show T.obj n from g.app n (x + x')) = _
      rw [map_add]
      exact smul_add _ _ _)
    (fun n a x r => by
      change (show R.obj n from r) • (show T.obj n from g.app n (a • x)) =
        (show R.obj n from (v.app n).hom a) •
          ((show R.obj n from r) • (show T.obj n from g.app n x))
      rw [map_smul]
      exact smul_comm (show R.obj n from r) (show R.obj n from (v.app n).hom a)
        (show T.obj n from g.app n x))
    (fun n x r r' => add_smul (show R.obj n from r) (show R.obj n from r')
      (show T.obj n from g.app n x))
    (fun n a x r => mul_smul (show R.obj n from (v.app n).hom a) (show R.obj n from r)
      (show T.obj n from g.app n x))
    (fun {n l} f x r => by
      change T.map f ((show R.obj n from r) • (show T.obj n from g.app n x)) =
        (show R.obj l from R.map f r) • (show T.obj l from g.app l (K.map f x))
      rw [PresheafOfModules.naturality_apply g f x]
      exact T.map_smul f r _)

theorem smulHom_tmul (n : SimplexCategoryᵒᵖ) (x : K.obj n) (r : (ringModule v).obj n) :
    (smulHom v g).app n (x ⊗ₜ[A.obj n] r) = smulValue v g n x r :=
  rfl

/-- The extension turns a differential on the source into the differential of the target. -/
theorem differential_comp_smulHom (d e : K ⟶ K) (d' : T ⟶ T)
    (h : d ≫ g = g ≫ (PresheafOfModules.restrictScalars v).map d') :
    (d ▷ ringModule v + e ⊗ₘ 0) ≫ smulHom v g =
      smulHom v g ≫ (PresheafOfModules.restrictScalars v).map d' := by
  refine tensor_hom_ext fun n x r => ?_
  have h' : g.app n (d.app n x) = d'.app n (show T.obj n from g.app n x) :=
    congrArg (fun f : K ⟶ (PresheafOfModules.restrictScalars v).obj T => f.app n x) h
  let G : K.obj n ⊗[A.obj n] (ringModule v).obj n →ₗ[A.obj n]
      ((PresheafOfModules.restrictScalars v).obj T).obj n :=
    ((smulHom v g).app n).hom
  change G (d.app n x ⊗ₜ[A.obj n] r + e.app n x ⊗ₜ[A.obj n] (0 : (ringModule v).obj n)) =
    d'.app n (show T.obj n from smulValue v g n x r)
  rw [TensorProduct.tmul_zero, add_zero]
  refine (smulHom_tmul v g n _ r).trans ?_
  refine Eq.trans ?_
    ((d'.app n).hom.map_smul (show R.obj n from r) (show T.obj n from g.app n x)).symm
  exact congrArg (fun y : T.obj n => (show R.obj n from r) • y) h'

/-- The extension is bijective at a level where a basis goes to a basis. -/
theorem smulHom_bijective {n : SimplexCategoryᵒᵖ} {ι : Type u}
    (e : Module.Basis ι (A.obj n) (K.obj n)) (b : Module.Basis ι (R.obj n) (T.obj n))
    (h : ∀ i, (show T.obj n from g.app n (e i)) = b i) :
    Function.Bijective ((smulHom v g).app n) := by
  classical
  let N := (ringModule v).obj n
  let E : K.obj n ⊗[A.obj n] N ≃ₗ[A.obj n] ι →₀ N := TensorProduct.equivFinsuppOfBasisLeft e
  let Φ : K.obj n ⊗[A.obj n] N →+ T.obj n := ((smulHom v g).app n).hom.toAddMonoidHom
  let B : (ι →₀ N) →+ T.obj n := b.repr.symm.toLinearMap.toAddMonoidHom
  have key : Φ.comp E.symm.toLinearMap.toAddMonoidHom = B := by
    refine Finsupp.addHom_ext fun i r => ?_
    have hE : E.symm (Finsupp.single i r) = e i ⊗ₜ[A.obj n] r := by
      rw [LinearEquiv.symm_apply_eq]
      ext j
      simp [E, Finsupp.single_apply]
    change Φ (E.symm (Finsupp.single i r)) =
      b.repr.symm (Finsupp.single i (show R.obj n from r))
    rw [hE, Module.Basis.repr_symm_single, ← h]
    rfl
  have hb : Function.Bijective B := b.repr.symm.bijective
  change Function.Bijective Φ
  have hΦ : ⇑Φ = B ∘ E := funext fun x => by
    rw [← key]
    exact (congrArg Φ (E.symm_apply_apply x)).symm
  rw [hΦ]
  exact hb.comp E.bijective

end SimplicialDifferential
