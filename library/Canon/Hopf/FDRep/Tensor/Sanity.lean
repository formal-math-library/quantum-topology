import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hopf.SweedlerRep
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RepresentationTheory.FDRep

/-!
# Tests for the tensor product of finite-dimensional representations of a bialgebra

The action on a tensor product goes through the coproduct, first leg on the first factor; the
unit object is the ground field with the action through the counit; the tensor product of
morphisms and the associativity and unit isomorphisms are those of vector spaces. The examples
are representations of Sweedler's four-dimensional Hopf algebra, whose coproduct is not
cocommutative: there the order of the two legs is visible, and the flip of the two factors is
not a morphism. Over a monoid algebra the tensor product and the unit are those of Mathlib's
representations of the monoid, and those of Mathlib's monoidal category `FDRep k G`. The
forgetful functor to vector spaces is faithful and monoidal.
-/

namespace Hopf

namespace FDRep

namespace TensorSanity

universe u v

open CategoryTheory TensorProduct

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- Value. An element acts on a tensor product through its coproduct, the first leg on the
first factor: if `Δ a = ∑ xᵢ ⊗ yᵢ`, then `a • (m ⊗ n) = ∑ xᵢ • m ⊗ yᵢ • n`. -/
theorem tensorObj_ρ_tmul {ι : Type*} (s : Finset ι) (x y : ι → A) {a : A}
    (ha : Coalgebra.comul (R := k) a = ∑ i ∈ s, x i ⊗ₜ[k] y i) (M N : FDRep k A) (m : M.V)
    (n : N.V) :
    (monoidalCategory.tensorObj M N).ρ a (m ⊗ₜ[k] n) =
      ∑ i ∈ s, M.ρ (x i) m ⊗ₜ[k] N.ρ (y i) n := by
  change tensorRep M.ρ N.ρ a (m ⊗ₜ[k] n) = _
  rw [tensorRep_apply, ha, map_sum, map_sum, LinearMap.sum_apply]
  rfl

/-- Value. A group-like element acts on a tensor product diagonally. -/
theorem tensorObj_ρ_of_isGroupLikeElem {g : A} (hg : IsGroupLikeElem k g) (M N : FDRep k A)
    (m : M.V) (n : N.V) :
    (monoidalCategory.tensorObj M N).ρ g (m ⊗ₜ[k] n) = M.ρ g m ⊗ₜ[k] N.ρ g n := by
  change tensorRep M.ρ N.ρ g (m ⊗ₜ[k] n) = _
  rw [tensorRep_of_isGroupLikeElem M.ρ N.ρ hg]
  rfl

/-- Value. The unit object is the ground field, on which an element acts as multiplication by
its counit. -/
theorem tensorUnit_ρ_apply (a : A) (c : k) :
    (monoidalCategory.tensorUnit : FDRep k A).ρ a c = Coalgebra.counit (R := k) a * c :=
  rfl

/-- Value. The unit object has dimension one. -/
theorem finrank_tensorUnit :
    Module.finrank k (monoidalCategory.tensorUnit : FDRep k A).V = 1 :=
  Module.finrank_self k

/-- Property. Dimensions multiply under the tensor product. -/
theorem finrank_tensorObj (M N : FDRep k A) :
    Module.finrank k (monoidalCategory.tensorObj M N).V =
      Module.finrank k M.V * Module.finrank k N.V :=
  Module.finrank_tensorProduct

/-- Value. The tensor product of two morphisms acts factor by factor. -/
theorem tensorHom_val_tmul {M N M' N' : FDRep k A} (f : M ⟶ M') (g : N ⟶ N') (m : M.V)
    (n : N.V) : (monoidalCategory.tensorHom f g).1 (m ⊗ₜ[k] n) = f.1 m ⊗ₜ[k] g.1 n :=
  rfl

/-- Value. Whiskering a morphism on the left applies it to the second factor. -/
theorem whiskerLeft_val_tmul (M : FDRep k A) {N N' : FDRep k A} (g : N ⟶ N') (m : M.V)
    (n : N.V) : (monoidalCategory.whiskerLeft M g).1 (m ⊗ₜ[k] n) = m ⊗ₜ[k] g.1 n :=
  rfl

/-- Value. Whiskering a morphism on the right applies it to the first factor. -/
theorem whiskerRight_val_tmul {M M' : FDRep k A} (f : M ⟶ M') (N : FDRep k A) (m : M.V)
    (n : N.V) : (monoidalCategory.whiskerRight f N).1 (m ⊗ₜ[k] n) = f.1 m ⊗ₜ[k] n :=
  rfl

/-- Value. The associativity isomorphism moves the brackets. -/
theorem associator_hom_val_tmul (M N P : FDRep k A) (m : M.V) (n : N.V) (p : P.V) :
    (monoidalCategory.associator M N P).hom.1 ((m ⊗ₜ[k] n) ⊗ₜ[k] p) = m ⊗ₜ[k] (n ⊗ₜ[k] p) :=
  rfl

/-- Value. The left unit isomorphism multiplies by the scalar. -/
theorem leftUnitor_hom_val_tmul (M : FDRep k A) (c : k) (m : M.V) :
    (monoidalCategory.leftUnitor M).hom.1 (c ⊗ₜ[k] m) = c • m :=
  rfl

/-- Value. The right unit isomorphism multiplies by the scalar. -/
theorem rightUnitor_hom_val_tmul (M : FDRep k A) (m : M.V) (c : k) :
    (monoidalCategory.rightUnitor M).hom.1 (m ⊗ₜ[k] c) = c • m :=
  rfl

/-- Property. A morphism into a tensor product of morphisms factors through whiskerings. -/
theorem tensorHom_eq_whisker {M N M' N' : FDRep k A} (f : M ⟶ M') (g : N ⟶ N') :
    monoidalCategory.tensorHom f g =
      monoidalCategory.whiskerRight f N ≫ monoidalCategory.whiskerLeft M' g :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

end Bialgebra

section Sweedler

variable (k : Type u) [Field k]

/-- The two-dimensional representation of Sweedler's Hopf algebra: `g` acts by `diag(1, -1)` and
`x` sends the second basis vector to the first and kills the first. -/
abbrev plane : FDRep k (Sweedler k) where
  V := Fin 2 → k
  ρ := Sweedler.rep

/-- The sign character of Sweedler's Hopf algebra as a one-dimensional representation: `g` acts
by `-1` and `x` by `0`. -/
abbrev sign : FDRep k (Sweedler k) where
  V := k
  ρ := (Algebra.lmul k k).comp Sweedler.signChar

variable {k}

/-- Example. In the plane `x` sends the second basis vector to the first. -/
theorem plane_ρ_x_single : (plane k).ρ Sweedler.x (Pi.single 1 1) = Pi.single 0 1 := by
  change Sweedler.rep Sweedler.x (Pi.single 1 1) = Pi.single 0 1
  rw [Sweedler.rep_apply, Sweedler.repMatrix_x]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Example. On the sign character `g` acts by `-1` and `x` by `0`. -/
theorem sign_ρ_apply (c : k) :
    (sign k).ρ Sweedler.g c = -c ∧ (sign k).ρ Sweedler.x c = 0 := by
  constructor
  · change Sweedler.signChar (Sweedler.g : Sweedler k) * c = -c
    simp
  · change Sweedler.signChar (Sweedler.x : Sweedler k) * c = 0
    simp

/-- Value. In Sweedler's algebra `Δ x = x ⊗ g + 1 ⊗ x`, so on the tensor product of the plane
with the sign character `x` acts as minus its action on the plane: the second leg `g` of the
first summand acts on the sign character. With the legs exchanged the sign would be plus. -/
theorem sweedler_x_tmul_sign (v : Fin 2 → k) (c : k) :
    (monoidalCategory.tensorObj (plane k) (sign k)).ρ Sweedler.x (v ⊗ₜ[k] c) =
      -((plane k).ρ Sweedler.x v ⊗ₜ[k] c) := by
  have h := tensorObj_ρ_tmul (k := k) (Finset.univ : Finset (Fin 2))
    ![Sweedler.x, (1 : Sweedler k)] ![Sweedler.g, Sweedler.x] (a := Sweedler.x)
    (by simp [Fin.sum_univ_two]) (plane k) (sign k) v c
  rw [h, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(sign_ρ_apply c).1, (sign_ρ_apply c).2, TensorProduct.tmul_zero, add_zero,
    TensorProduct.tmul_neg]

/-- Value. On the tensor product of the sign character with the plane `x` acts through the
second factor alone. -/
theorem sweedler_x_sign_tmul (c : k) (v : Fin 2 → k) :
    (monoidalCategory.tensorObj (sign k) (plane k)).ρ Sweedler.x (c ⊗ₜ[k] v) =
      c ⊗ₜ[k] (plane k).ρ Sweedler.x v := by
  have h := tensorObj_ρ_tmul (k := k) (Finset.univ : Finset (Fin 2))
    ![Sweedler.x, (1 : Sweedler k)] ![Sweedler.g, Sweedler.x] (a := Sweedler.x)
    (by simp [Fin.sum_univ_two]) (sign k) (plane k) c v
  rw [h, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(sign_ρ_apply c).2, TensorProduct.zero_tmul, zero_add, map_one]
  rfl

/-- Non-example. When `2 ≠ 0` in `k`, the flip of the two factors is not a morphism from the
tensor product of the plane with the sign character to the tensor product in the other order:
the tensor product of representations of a bialgebra that is not cocommutative is not
symmetric through the flip. -/
theorem sweedler_flip_not_hom (h2 : (2 : k) ≠ 0) :
    ¬ ∃ F : monoidalCategory.tensorObj (plane k) (sign k) ⟶
        monoidalCategory.tensorObj (sign k) (plane k),
      F.1 = (TensorProduct.comm k (Fin 2 → k) k).toLinearMap := by
  rintro ⟨F, hF⟩
  have h := F.2.apply Sweedler.x ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (1 : k))
  rw [hF, sweedler_x_tmul_sign, map_neg] at h
  change -((1 : k) ⊗ₜ[k] (plane k).ρ Sweedler.x (Pi.single 1 1)) =
    (monoidalCategory.tensorObj (sign k) (plane k)).ρ Sweedler.x
      ((1 : k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) at h
  rw [sweedler_x_sign_tmul, plane_ρ_x_single] at h
  have h' := congrArg (fun t => TensorProduct.lid k (Fin 2 → k) t 0) h
  simp only [map_neg, TensorProduct.lid_tmul, one_smul, Pi.neg_apply, Pi.single_eq_same] at h'
  exact h2 (by linear_combination (-1 : k) * h')

end Sweedler

section Monoid

variable {k G : Type u} [Field k] [Monoid G] {V W : Type u} [AddCommGroup V] [Module k V]
  [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Finite k W]

/-- Link with Mathlib. Over a monoid algebra `k[G]`, the tensor product of the objects that two
representations `ρ` and `σ` of `G` define is the object of Mathlib's tensor product of
representations, on which `g` acts as `ρ g ⊗ σ g`. -/
theorem tensorObj_asAlgebraHom (ρ : Representation k G V) (σ : Representation k G W) :
    (monoidalCategory.tensorObj (⟨V, ρ.asAlgebraHom⟩ : FDRep k (MonoidAlgebra k G))
      ⟨W, σ.asAlgebraHom⟩).ρ = (ρ.tprod σ).asAlgebraHom :=
  tensorRep_asAlgebraHom ρ σ

/-- Link with Mathlib. Over a monoid algebra `k[G]` the unit object is Mathlib's trivial
representation of `G` on `k`. -/
theorem tensorUnit_monoidAlgebra :
    (monoidalCategory.tensorUnit : FDRep k (MonoidAlgebra k G)).ρ =
      (Representation.trivial k G k).asAlgebraHom :=
  trivialRep_monoidAlgebra

end Monoid

section MathlibMonoidal

variable {k G : Type u} [Field k] [Monoid G]

/-- Link with Mathlib. For two objects `X` and `Y` of Mathlib's monoidal category `FDRep k G` of
finite-dimensional representations of a monoid, the tensor product of the objects that they
define over the monoid algebra `k[G]` is the object that Mathlib's `X ⊗ Y` defines. -/
theorem tensorObj_mathlib (X Y : _root_.FDRep k G) :
    monoidalCategory.tensorObj
        (⟨X, Representation.asAlgebraHom X.ρ⟩ : FDRep k (MonoidAlgebra k G))
        ⟨Y, Representation.asAlgebraHom Y.ρ⟩ =
      ⟨(MonoidalCategory.tensorObj X Y : _root_.FDRep k G),
        Representation.asAlgebraHom (MonoidalCategory.tensorObj X Y).ρ⟩ :=
  congrArg (fun r => (⟨X ⊗[k] Y, r⟩ : FDRep k (MonoidAlgebra k G)))
    (tensorObj_asAlgebraHom X.ρ Y.ρ)

/-- Link with Mathlib. The unit object over the monoid algebra `k[G]` is the object that the
unit object of Mathlib's monoidal category `FDRep k G` defines. -/
theorem tensorUnit_mathlib :
    (monoidalCategory.tensorUnit : FDRep k (MonoidAlgebra k G)) =
      ⟨MonoidalCategory.tensorUnit (_root_.FDRep k G),
        Representation.asAlgebraHom (MonoidalCategory.tensorUnit (_root_.FDRep k G)).ρ⟩ :=
  congrArg (fun r => (⟨k, r⟩ : FDRep k (MonoidAlgebra k G))) tensorUnit_monoidAlgebra

end MathlibMonoidal

section Forget

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

variable (k A) in
/-- The forgetful functor from the finite-dimensional representations of a bialgebra to vector
spaces: the underlying space of an object and the underlying linear map of a morphism. -/
def forget : FDRep k A ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k M.V
  map f := ModuleCat.ofHom f.1

/-- Property. The forgetful functor to vector spaces is faithful. -/
theorem forget_faithful : (forget k A).Faithful :=
  ⟨fun {_ _} _ _ h => hom_ext (congrArg ModuleCat.Hom.hom h)⟩

/-- Property. The forgetful functor to vector spaces is monoidal with identity maps as its
structure isomorphisms: the tensor product, the unit, the associator and the unitors of
representations are those of the underlying vector spaces. -/
@[instance_reducible]
noncomputable def forgetMonoidal :
    @Functor.Monoidal _ _ (monoidalCategory (k := k) (A := A)) _ _ _ (forget k A) :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

/-- Value. The structure map of the forgetful functor at two representations `M` and `N` is
the identity of `M ⊗ N`: it sends `m ⊗ n` to `m ⊗ n`. -/
theorem forgetMonoidal_μ_tmul (M N : FDRep k A) (m : M.V) (n : N.V) :
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (forget k A) forgetMonoidal.toLaxMonoidal M N).hom
      (m ⊗ₜ[k] n) = m ⊗ₜ[k] n :=
  rfl

end Forget

end TensorSanity

end FDRep

end Hopf
