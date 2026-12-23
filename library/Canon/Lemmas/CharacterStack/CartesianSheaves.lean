import Canon.CharacterStack.QCoh
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Quasi-coherent sheaves on a stack by extensions of scalars

## Main results

* `CategoryTheory.BasedCategory.QCoh.exists_iff_tensorProduct`: modules over the points of a stack
  with restriction maps are a quasi-coherent sheaf exactly when every restriction map identifies the
  extension of scalars of its source with its target.
-/

open CategoryTheory TensorProduct ChangeOfRings

universe u v w

namespace CategoryTheory.BasedCategory.QCoh

/-- A semilinear map has the universal property of the extension of scalars exactly when it is
one. -/
private theorem existsUnique_iff_tensorProduct {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} (t : M →ₛₗ[algebraMap R S] N) :
    (∀ (P : ModuleCat.{u} S) (g : M →ₛₗ[algebraMap R S] P),
      ∃! h : N →ₗ[S] P, ∀ m : M, h (t m) = g m) ↔
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ m, e (1 ⊗ₜ m) = t m := by
  have lift : ∀ (P : ModuleCat.{u} S) (g : M →ₛₗ[algebraMap R S] P),
      ∃ h : S ⊗[R] M →ₗ[S] P, ∀ m, h (1 ⊗ₜ m) = g m := fun P g => by
    let _ : Module R P := Module.compHom P (algebraMap R S)
    have : IsScalarTower R S P := ⟨fun r s p => by
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
    let g' : M →ₗ[R] P := ⟨g.toAddHom, fun r m => g.map_smulₛₗ r m⟩
    exact ⟨g'.liftBaseChange S, fun m => (g'.liftBaseChange_tmul S 1 m).trans (one_smul S _)⟩
  have hext : ∀ (P : ModuleCat.{u} S) {h h' : S ⊗[R] M →ₗ[S] P},
      (∀ m, h (1 ⊗ₜ m) = h' (1 ⊗ₜ m)) → h = h' := fun P h h' hh => LinearMap.ext fun x => by
    induction x with
    | zero => rw [map_zero, map_zero]
    | tmul s m =>
      rw [show s ⊗ₜ[R] m = s • (1 : S) ⊗ₜ[R] m by rw [smul_tmul', smul_eq_mul, mul_one], map_smul,
        map_smul, hh]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  constructor
  · intro ht
    obtain ⟨k, hk⟩ := lift N t
    let j : M →ₛₗ[algebraMap R S] ModuleCat.of S (S ⊗[R] M) :=
      { toFun := fun m => 1 ⊗ₜ m
        map_add' := fun m m' => tmul_add 1 m m'
        map_smul' := fun r m => by
          rw [tmul_smul, ← algebraMap_smul S r] }
    obtain ⟨h, hh, -⟩ := ht (ModuleCat.of S (S ⊗[R] M)) j
    exact ⟨LinearEquiv.ofLinearMap k h
      ((ht N t).unique (fun m => (congrArg k (hh m)).trans (hk m)) fun _ => rfl)
      (hext (ModuleCat.of S (S ⊗[R] M)) fun m => (congrArg h (hk m)).trans (hh m)), hk⟩
  · rintro ⟨e, he⟩ P g
    obtain ⟨h, hh⟩ := lift P g
    refine ⟨h ∘ₗ e.symm, fun m => ?_, fun h' hh' => ?_⟩
    · rw [← he, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, hh]
    · rw [← hext P (h := h' ∘ₗ e) (h' := h) fun m => by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hh', hh]]
      exact LinearMap.ext fun n => by simp

variable {k : Type u} [CommRing k] {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)}

/-- **A quasi-coherent sheaf on a stack is a cartesian family of modules.**  Modules `M x` over the
points `x` with restriction maps `r`, which respect identities and composition, are isomorphic to a
quasi-coherent sheaf exactly when for every morphism `φ : x ⟶ y` of points, over a map of algebras
`A → B`, the module `M y` is `B ⊗[A] M x` by the restriction map. -/
theorem exists_iff_tensorProduct (M : ∀ x : 𝒳.obj, ModuleCat.{u} (𝒳.p.obj x))
    (r : ∀ {x y : 𝒳.obj} (φ : x ⟶ y), M x →ₛₗ[(𝒳.p.map φ).hom.toRingHom] M y)
    (hid : ∀ (x : 𝒳.obj) (m : M x), r (𝟙 x) m = m)
    (hcomp : ∀ {x y z : 𝒳.obj} (φ : x ⟶ y) (ψ : y ⟶ z) (m : M x), r (φ ≫ ψ) m = r ψ (r φ m)) :
    (∃ (F : QCoh 𝒳) (e : ∀ x, F.module x ≃ₗ[𝒳.p.obj x] M x),
      ∀ {x y : 𝒳.obj} (φ : x ⟶ y) (m : F.module x), e y (F.map φ m) = r φ (e x m)) ↔
    ∀ {x y : 𝒳.obj} (φ : x ⟶ y),
      ∃ e : (ModuleCat.extendScalars (𝒳.p.map φ).hom.toRingHom).obj (M x) ≃ₗ[𝒳.p.obj y] M y,
        ∀ m, e ((1 : 𝒳.p.obj y) ⊗ₜ[𝒳.p.obj x, (𝒳.p.map φ).hom.toRingHom] m) = r φ m := by
  constructor
  · rintro ⟨F, e, he⟩ x y φ
    let _ := (𝒳.p.map φ).hom.toRingHom.toAlgebra
    obtain ⟨c, hc⟩ := (existsUnique_iff_tensorProduct (F.map φ)).1 (F.cartesian φ)
    have h (m : M x) : ((e x).symm.baseChange _ _ _ _).trans (c.trans (e y)) (1 ⊗ₜ m) = r φ m := by
      simp [hc, he]
    exact ⟨_, h⟩
  · intro h
    exact ⟨⟨M, r, hid, hcomp, fun φ => by
      let _ := (𝒳.p.map φ).hom.toRingHom.toAlgebra
      exact (existsUnique_iff_tensorProduct (r φ)).2 (h φ)⟩, fun _ => .refl _ _, fun _ _ => rfl⟩

end CategoryTheory.BasedCategory.QCoh
