/-
The relative tensor product of bimodules preserves colimits.
-/
import Canon.Lemmas.Morita.Alg2
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The relative tensor product has right adjoints

In the Morita bicategory composition with a fixed bimodule, on either side, is a left adjoint: its
right adjoint takes a bimodule to the maps of left, or of right, modules out of the fixed one.
So composition preserves all colimits in each variable.

## Main results

* `ComplementaryLemmas.BivariantExtension.isLeftAdjoint_precomp`
* `ComplementaryLemmas.BivariantExtension.isLeftAdjoint_postcomp`
-/

universe u

open CategoryTheory Morita MulOpposite Bicategory

namespace ComplementaryLemmas.BivariantExtension

variable {k : Type u} [CommRing k] {A B C : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The maps `X → Y` that commute with the left actions of `A`. -/
def leftHom (s : Bimodule k A B X) (t : Bimodule k A C Y) : Submodule k (X →ₗ[k] Y) where
  carrier := {φ | ∀ a x, φ (s.lsmul a x) = t.lsmul a (φ x)}
  add_mem' {φ ψ} hφ hψ a x := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hφ, hψ, map_add]
  zero_mem' a x := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  smul_mem' c φ hφ a x := by rw [LinearMap.smul_apply, LinearMap.smul_apply, hφ, map_smul]

/-- The maps of left `A`-modules from an `(A, B)`-bimodule to an `(A, C)`-bimodule form a
`(B, C)`-bimodule. -/
def leftHomBimodule (s : Bimodule k A B X) (t : Bimodule k A C Y) :
    Bimodule k B C (leftHom s t) where
  lsmul := AlgHom.ofLinearMap
    { toFun := fun b =>
        { toFun := fun φ => ⟨φ.1 ∘ₗ s.rsmul (op b), fun a x => by
            rw [LinearMap.comp_apply, LinearMap.comp_apply, ← s.lsmul_rsmul, φ.2]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun b b' => by
        ext φ x
        exact (congrArg φ.1 (by rw [op_add, map_add, LinearMap.add_apply])).trans (map_add φ.1 _ _)
      map_smul' := fun c b => by
        ext φ x
        exact (congrArg φ.1 (by rw [op_smul, map_smul, LinearMap.smul_apply]; rfl)).trans
          (map_smul φ.1 _ _) }
    (by ext φ x; exact congrArg φ.1 (by rw [op_one, map_one, Module.End.one_apply]))
    (fun b b' => by
      ext φ x
      exact congrArg φ.1 (by rw [op_mul, map_mul, Module.End.mul_apply]))
  rsmul := AlgHom.ofLinearMap
    { toFun := fun c =>
        { toFun := fun φ => ⟨t.rsmul c ∘ₗ φ.1, fun a x => by
            rw [LinearMap.comp_apply, LinearMap.comp_apply, φ.2, t.lsmul_rsmul]⟩
          map_add' := fun φ ψ => Subtype.ext (LinearMap.comp_add _ _ _)
          map_smul' := fun r φ => Subtype.ext (LinearMap.comp_smul _ _ _) }
      map_add' := fun c c' => by
        ext φ x
        change t.rsmul (c + c') (φ.1 x) = t.rsmul c (φ.1 x) + t.rsmul c' (φ.1 x)
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r c => by
        ext φ x
        change t.rsmul (r • c) (φ.1 x) = r • t.rsmul c (φ.1 x)
        rw [map_smul, LinearMap.smul_apply] }
    (by
      ext φ x
      change t.rsmul 1 (φ.1 x) = φ.1 x
      rw [map_one, Module.End.one_apply])
    (fun c c' => by
      ext φ x
      change t.rsmul (c * c') (φ.1 x) = t.rsmul c (t.rsmul c' (φ.1 x))
      rw [map_mul, Module.End.mul_apply])
  lsmul_rsmul _ _ _ := rfl

variable {Z : Type u} [AddCommGroup Z] [Module k Z]

/-- The maps `Y → Z` that commute with the right actions of `C`. -/
def rightHom (t : Bimodule k B C Y) (s : Bimodule k A C Z) : Submodule k (Y →ₗ[k] Z) where
  carrier := {φ | ∀ c y, φ (t.rsmul c y) = s.rsmul c (φ y)}
  add_mem' {φ ψ} hφ hψ c y := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hφ, hψ, map_add]
  zero_mem' c y := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  smul_mem' r φ hφ c y := by rw [LinearMap.smul_apply, LinearMap.smul_apply, hφ, map_smul]

/-- The maps of right `C`-modules from a `(B, C)`-bimodule to an `(A, C)`-bimodule form an
`(A, B)`-bimodule. -/
def rightHomBimodule (t : Bimodule k B C Y) (s : Bimodule k A C Z) :
    Bimodule k A B (rightHom t s) where
  lsmul := AlgHom.ofLinearMap
    { toFun := fun a =>
        { toFun := fun φ => ⟨s.lsmul a ∘ₗ φ.1, fun c y => by
            rw [LinearMap.comp_apply, LinearMap.comp_apply, φ.2, s.lsmul_rsmul]⟩
          map_add' := fun φ ψ => Subtype.ext (LinearMap.comp_add _ _ _)
          map_smul' := fun r φ => Subtype.ext (LinearMap.comp_smul _ _ _) }
      map_add' := fun a a' => by
        ext φ y
        change s.lsmul (a + a') (φ.1 y) = s.lsmul a (φ.1 y) + s.lsmul a' (φ.1 y)
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r a => by
        ext φ y
        change s.lsmul (r • a) (φ.1 y) = r • s.lsmul a (φ.1 y)
        rw [map_smul, LinearMap.smul_apply] }
    (by
      ext φ y
      change s.lsmul 1 (φ.1 y) = φ.1 y
      rw [map_one, Module.End.one_apply])
    (fun a a' => by
      ext φ y
      change s.lsmul (a * a') (φ.1 y) = s.lsmul a (s.lsmul a' (φ.1 y))
      rw [map_mul, Module.End.mul_apply])
  rsmul := AlgHom.ofLinearMap
    { toFun := fun b =>
        { toFun := fun φ => ⟨φ.1 ∘ₗ t.lsmul (unop b), fun c y => by
            rw [LinearMap.comp_apply, LinearMap.comp_apply, t.lsmul_rsmul, φ.2]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun b b' => by
        ext φ y
        exact (congrArg φ.1 (by rw [unop_add, map_add, LinearMap.add_apply])).trans
          (map_add φ.1 _ _)
      map_smul' := fun c b => by
        ext φ y
        exact (congrArg φ.1 (by rw [unop_smul, map_smul, LinearMap.smul_apply]; rfl)).trans
          (map_smul φ.1 _ _) }
    (by ext φ y; exact congrArg φ.1 (by rw [unop_one, map_one, Module.End.one_apply]))
    (fun b b' => by
      ext φ y
      exact congrArg φ.1 (by rw [unop_mul, map_mul, Module.End.mul_apply]))
  lsmul_rsmul _ _ _ := rfl

section

variable {A B C : Alg2.{u} k}

/-- Maps out of the relative tensor product `M ⊗_B N` are maps from `M` to the bimodule of maps
of right modules out of `N`. -/
def rightHomEquiv (N : B ⟶ C) (M : A ⟶ B) (P : A ⟶ C) :
    (M ≫ N ⟶ P) ≃ (M ⟶ (BimoduleCat.of (rightHomBimodule N.str P.str) : A ⟶ B)) where
  toFun f := BimoduleCat.Hom.mk'
    { toFun := fun m => ⟨(BimoduleCat.Hom.toLinearMap f).comp
          (Bimodule.tmul M.str N.str m), fun c n =>
            Alg2.map_rsmul f c (Bimodule.tmul M.str N.str m n)⟩
      map_add' := fun m m' => Subtype.ext (LinearMap.ext fun n => by
        change f (Bimodule.tmul M.str N.str (m + m') n) = _
        rw [map_add, LinearMap.add_apply, map_add]
        rfl)
      map_smul' := fun c m => Subtype.ext (LinearMap.ext fun n => by
        change f (Bimodule.tmul M.str N.str (c • m) n) = _
        rw [map_smul, LinearMap.smul_apply, map_smul]
        rfl) }
    ⟨fun a m => Subtype.ext (LinearMap.ext fun n =>
        Alg2.map_lsmul f a (Bimodule.tmul M.str N.str m n)),
      fun b m => Subtype.ext (LinearMap.ext fun n =>
        congrArg f (Bimodule.tmul_rsmul (unop b) m n))⟩
  invFun g := BimoduleCat.Hom.mk' (Bimodule.Tensor.lift
      ((rightHom N.str P.str).subtype ∘ₗ BimoduleCat.Hom.toLinearMap g)
      fun b m n => congrArg (fun φ : rightHom N.str P.str => φ.1 n) (Alg2.map_rsmul g (op b) m))
    ⟨fun a z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => simp only [map_zero]
        | tmul m n => exact congrArg (fun φ : rightHom N.str P.str => φ.1 n) (Alg2.map_lsmul g a m)
        | add z w hz hw => simp only [map_add, hz, hw],
      fun c z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => simp only [map_zero]
        | tmul m n => exact (g m).2 c n
        | add z w hz hw => simp only [map_add, hz, hw]⟩
  left_inv f := by ext m n; rfl
  right_inv g := by ext m n; rfl

/-- Tensoring with a bimodule on the right is a left adjoint. -/
theorem isLeftAdjoint_postcomp (N : B ⟶ C) : (postcomp A N).IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight (F := postcomp A N) (rightHomEquiv N)
    fun _ _ _ _ _ => by ext m n; rfl).isLeftAdjoint

/-- Maps out of the relative tensor product `M ⊗_B N` are maps from `N` to the bimodule of maps
of left modules out of `M`. -/
def leftHomEquiv (M : A ⟶ B) (N : B ⟶ C) (P : A ⟶ C) :
    (M ≫ N ⟶ P) ≃ (N ⟶ (BimoduleCat.of (leftHomBimodule M.str P.str) : B ⟶ C)) where
  toFun f := BimoduleCat.Hom.mk'
    { toFun := fun n => ⟨(BimoduleCat.Hom.toLinearMap f).comp
          ((Bimodule.tmul M.str N.str).flip n), fun a m =>
            Alg2.map_lsmul f a (Bimodule.tmul M.str N.str m n)⟩
      map_add' := fun n n' => Subtype.ext (LinearMap.ext fun m => by
        change f (Bimodule.tmul M.str N.str m (n + n')) = _
        rw [map_add, map_add]
        rfl)
      map_smul' := fun c n => Subtype.ext (LinearMap.ext fun m => by
        change f (Bimodule.tmul M.str N.str m (c • n)) = _
        rw [map_smul, map_smul]
        rfl) }
    ⟨fun b n => Subtype.ext (LinearMap.ext fun m => congrArg f (Bimodule.tmul_rsmul b m n).symm),
      fun c n => Subtype.ext (LinearMap.ext fun m =>
        Alg2.map_rsmul f c (Bimodule.tmul M.str N.str m n))⟩
  invFun g := BimoduleCat.Hom.mk' (Bimodule.Tensor.lift
      (LinearMap.flip ((leftHom M.str P.str).subtype ∘ₗ BimoduleCat.Hom.toLinearMap g))
      fun b m n => (congrArg (fun φ : leftHom M.str P.str => φ.1 m) (Alg2.map_lsmul g b n)).symm)
    ⟨fun a z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => simp only [map_zero]
        | tmul m n => exact (g n).2 a m
        | add z w hz hw => simp only [map_add, hz, hw],
      fun c z => by
        induction z using Bimodule.Tensor.induction_on with
        | zero => simp only [map_zero]
        | tmul m n => exact congrArg (fun φ : leftHom M.str P.str => φ.1 m) (Alg2.map_rsmul g c n)
        | add z w hz hw => simp only [map_add, hz, hw]⟩
  left_inv f := by ext m n; rfl
  right_inv g := by ext n m; rfl

/-- Tensoring with a bimodule on the left is a left adjoint. -/
theorem isLeftAdjoint_precomp (M : A ⟶ B) : (precomp C M).IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight (F := precomp C M) (leftHomEquiv M)
    fun _ _ _ _ _ => by ext n m; rfl).isLeftAdjoint

end

end ComplementaryLemmas.BivariantExtension
