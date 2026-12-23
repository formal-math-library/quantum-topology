import Canon.Lemmas.TensorCat.Dual.DeligneProjective
import Canon.Lemmas.TensorCat.FiniteModules.TensorHom
import Canon.TensorCat.DeligneIdempotent
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Modules over a semisimple tensor product of algebras

For finite-dimensional semisimple algebras `A` and `B` over a field `k`, the tensor product of
modules makes the finitely generated modules over `A ⊗[k] B` the idempotent complete product of
those over `A` and over `B` exactly when the algebra `A ⊗[k] B` is semisimple.
-/

namespace Checks.ModuleProduct

open CategoryTheory CategoryTheory.Limits TensorProduct TensorCat TensorCat.FiniteModules

universe v w

/-- A ring whose finitely generated modules are all projective is semisimple. -/
theorem isSemisimpleRing_of_projective {R : Type v} [Ring R]
    (h : ∀ X : FGModuleCat.{v} R, Projective X) : IsSemisimpleRing R := by
  refine (isSemisimpleModule_iff R R).2 ⟨fun I => ?_⟩
  have hp : Projective (FGModuleCat.of R (R ⧸ I)) := h _
  have he : Epi (FGModuleCat.ofHom I.mkQ) := epi_of_surjective _ I.mkQ_surjective
  let s := Projective.factorThru (𝟙 (FGModuleCat.of R (R ⧸ I))) (FGModuleCat.ofHom I.mkQ)
  have hs : ∀ y : R ⧸ I, I.mkQ (s.hom.hom y) = y := fun y =>
    congrArg (fun t => t.hom.hom y)
      (Projective.factorThru_comp (𝟙 (FGModuleCat.of R (R ⧸ I))) (FGModuleCat.ofHom I.mkQ))
  let f : R →ₗ[R] I := LinearMap.codRestrict I (LinearMap.id - s.hom.hom ∘ₗ I.mkQ) fun x => by
    rw [← Submodule.Quotient.mk_eq_zero]
    have := hs (I.mkQ x)
    change I.mkQ (x - s.hom.hom (I.mkQ x)) = 0
    rw [map_sub, this, sub_self]
  refine ⟨LinearMap.ker f, LinearMap.isCompl_of_proj (f := f) fun x => Subtype.ext ?_⟩
  change (x : R) - s.hom.hom (I.mkQ x) = x
  rw [show I.mkQ (x : R) = 0 from (Submodule.Quotient.mk_eq_zero I).2 x.2, map_zero, sub_zero]

variable (k : Type w) [Field k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [Module.Finite k A] [Module.Finite k B]

/-- The finitely generated modules over a semisimple tensor product of algebras are the idempotent
complete product of the modules over the factors. -/
theorem isKaroubiDeligneProduct_tensorFunctor [IsSemisimpleRing (A ⊗[k] B)] :
    IsKaroubiDeligneProduct k (Functor.uncurry.obj (tensorFunctor k (A := A) (B := B))) where
  hasFiniteBiproducts := Abelian.hasFiniteBiproducts
  isIdempotentComplete := inferInstance
  exists_homEquiv X X' Y Y' := exists_linearEquiv_hom_tensorFunctor k X X' Y Y'
  exists_retract Z := by
    have := Module.projective_of_isSemisimpleRing (A ⊗[k] B) Z
    obtain ⟨n, s, r, hsr⟩ := exists_retract_freeObj Z (projective_of_module_projective Z)
    refine ⟨n, fun _ => FGModuleCat.of A A, fun _ => FGModuleCat.of B B,
      fun i => s ≫ freeπ (A ⊗[k] B) n i ≫ (tensorRingIso k A B).inv,
      fun i => (tensorRingIso k A B).hom ≫ freeι (A ⊗[k] B) n i ≫ r, ?_⟩
    have h : ∀ i, (s ≫ freeπ (A ⊗[k] B) n i ≫ (tensorRingIso k A B).inv) ≫
        (tensorRingIso k A B).hom ≫ freeι (A ⊗[k] B) n i ≫ r =
        s ≫ (freeπ (A ⊗[k] B) n i ≫ freeι (A ⊗[k] B) n i) ≫ r := fun i => by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine (Finset.sum_congr rfl fun i _ => h i).trans ?_
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, free_total, Category.id_comp, hsr]

/-- For semisimple algebras the modules over the tensor product are the idempotent complete product
of the modules over the factors exactly when the tensor product is semisimple. -/
theorem isKaroubiDeligneProduct_tensorFunctor_iff [IsSemisimpleRing A] [IsSemisimpleRing B] :
    IsKaroubiDeligneProduct k (Functor.uncurry.obj (tensorFunctor k (A := A) (B := B))) ↔
      IsSemisimpleRing (A ⊗[k] B) := by
  refine ⟨fun h => isSemisimpleRing_of_projective fun Z => ?_,
    fun _ => isKaroubiDeligneProduct_tensorFunctor k⟩
  obtain ⟨n, X, Y, a, b, hab⟩ := h.exists_retract Z
  refine projective_of_sum_comp_eq_id _ a b (fun i => ?_) hab
  have := Module.projective_of_isSemisimpleRing A (X i)
  have := Module.projective_of_isSemisimpleRing B (Y i)
  exact projective_tensorFunctor_obj_obj k (X i) (Y i) (projective_of_module_projective _)
    (projective_of_module_projective _)

end Checks.ModuleProduct
