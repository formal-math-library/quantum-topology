import Canon.FrobeniusSchur.Generalized
import Canon.Lemmas.Center.Rotate
import Canon.Lemmas.DrinfeldCenter.TwistKink
import Canon.Lemmas.FrobeniusSchur.CenterTurn
import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Lemmas.FrobeniusSchur.Pointed
import Canon.Lemmas.FrobeniusSchur.Rotation
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Lemmas.TensorCat.VecSpherical
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for the generalized Frobenius–Schur indicators

The rules that hold in every pivotal category are proved in
`Canon.Lemmas.FrobeniusSchur.GenRotation`; the sections `Rules…` state the main ones again as
tests.  The other sections treat the unit object of the centre and compute the indicators in
examples.

* For the unit object of the centre the rotation is the rotation of the Frobenius–Schur
  indicators, so that `ν^𝟙_{n,1}(V) = ν_n(V)` for `n ≥ 1`; for `m = 0` the rotation and the
  reverse rotation send the identity of the unit object to the two dimensions of `V`.
* With at least one tensor factor the reverse rotation is the inverse of the rotation, in every
  pivotal category, so that `E^{(m,l)}` is the `l`-th power of the rotation for every integer
  `l`.
* The full turn: applying the rotation `m` times to a morphism `X ⟶ V^{⊗m}` composes it with
  the inverse of the twist of `X` in the Drinfeld centre, for every `m`; hence
  `ν^X_{m,l+m}(V) = θ_X⁻¹ · ν^X_{m,l}(V)` when the twist of `X` is the scalar `θ_X` (`m ≥ 1`).
* For the unit object of the centre the `n`-th power of the rotation operator on
  `Hom(𝟙, V^{⊗n})` is the identity, so that the rotation generates an action of `ℤ/n` on this
  space.  In a pivotal multitensor category over an algebraically closed field the second
  indicator `ν^𝟙_{2,1}(V)` of a simple object `V` is `0` when `V` is not isomorphic to its dual,
  and `1` or `-1` when it is.
* In a modular category, with the pivotal structure of its twist, the indicators at the unit
  object of the centre are given by the formula of Bantay, Ng and Schauenburg:
  `dim C · ν^𝟙_{n,1}(V) = ∑_{a,b} N_{a,V}^b d_a d_b (θ_b / θ_a)^n`.
* For `m = 0` the reverse loop of `V` around `X` is the loop of the dual of `V`, so that
  `ν^X_{0,-n}(V) = ν^X_{0,n}(Vᘁ)`.
* The rotation is natural in the object of the centre.  In a braided pivotal category, for an
  object `W` with the half-braiding given by the braiding, one tensor factor turned around `W`
  composes with the inverse twist of `W`, and the loop of `V` around `W` multiplies by the
  dimension of `V`.
* In the fusion category of finite-dimensional vector spaces, with any pivotal structure:
  `ν^W_{0,n}(V) = dim W · (dim V)^n` and `ν^W_{1,l}(V) = dim W · dim V`.
* `ν^X_{m,0}(V)` is the dimension of `Hom(X, V^{⊗m})`.
* In the pointed category of a group `G`, with any pivotal structure, for the object `(g, χ)` of
  the centre and an object `x` of degree `h`: `ν^{(g,χ)}_{m,l}(x)` is `(j χ(h))^{-l}` when
  `g = m • h` and zero otherwise, where `j` is the scalar of the pivotal isomorphism of `x`.
* At the unit object of the centre of the pointed category: `ν^𝟙_{m,l}(x)` is `j^{-l}` when
  `m • h = 0` and zero otherwise.  For a character `χ` of a finite abelian group `A`, in the
  pointed category of the group of characters: `|A| · ν^𝟙_{m,1}(χ) = j⁻¹ · ∑_a χ(a^m)`, which for
  `j = 1` is the formula of Frobenius and Schur.
* Values over the complex numbers for `G = ℤ/4`, among them `-i` and the values `0` and `1` of
  the second indicator; the value `-1` of the second indicator for `G = ℤ/2` with the pivotal
  structure of the character `(-1)^x`; and values of the operators in the pointed category of
  `ℤ/12` over the field with thirteen elements.
-/

namespace FrobeniusSchur

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed BraidRep

section RulesPivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

namespace genIndicator

/-- For the unit object of the centre and `n + 1` tensor factors, the rotation around `X` is the
rotation `rotate` of the Frobenius–Schur indicators followed by the reassociation. -/
theorem rotate_unit_succ_eq_rotate (V : C) (n : ℕ) (f : 𝟙_ C ⟶ V ⊗ tensorPow V n) :
    rotate (𝟙_ (Center C)) V (n + 1) f = FrobeniusSchur.rotate f ≫ (tensorPowShift V n).hom :=
  rotate_unit_succ V n f

/-- For the unit object of the centre and no tensor factor, the rotation sends the identity of
the unit object to the dimension of `V`: the loop closed by the left trace. -/
theorem rotate_unit_zero_eq_dim (V : C) :
    rotate (𝟙_ (Center C)) V 0 (𝟙 (𝟙_ C)) = PivotalCategoryB.dim V :=
  rotate_unit_zero V

/-- For the unit object of the centre and no tensor factor, the reverse rotation sends the
identity of the unit object to the right trace of the identity of `V`: the loop closed on the
other side. -/
theorem rotateInv_unit_zero_eq_rightTrace (V : C) :
    rotateInv (𝟙_ (Center C)) V 0 (𝟙 (𝟙_ C)) = PivotalCategoryB.rightTrace (𝟙 V) :=
  rotateInv_unit_zero V

/-- With at least one tensor factor, the reverse rotation undoes the rotation. -/
theorem rotateInv_rotate_succ_eq_self (X : Center C) (V : C) (m : ℕ)
    (f : X.1 ⟶ tensorPow V (m + 1)) :
    rotateInv X V (m + 1) (rotate X V (m + 1) f) = f :=
  rotateInv_rotate_succ X V m f

/-- With at least one tensor factor, the rotation undoes the reverse rotation. -/
theorem rotate_rotateInv_succ_eq_self (X : Center C) (V : C) (m : ℕ)
    (f : X.1 ⟶ tensorPow V (m + 1)) :
    rotate X V (m + 1) (rotateInv X V (m + 1) f) = f :=
  rotate_rotateInv_succ X V m f

/-- With no tensor factor, the reverse loop of `V` around `X` is the loop of the dual of `V`. -/
theorem rotateInv_zero_eq_rotate_dual (X : Center C) (V : C) (f : X.1 ⟶ 𝟙_ C) :
    rotateInv X V 0 f = rotate X (Vᘁ : C) 0 f :=
  rotateInv_zero_eq_rotate_rightDual X V f

/-- The rotation is natural in the object of the centre: for a morphism `φ : Y ⟶ X` of the
centre, rotating `φ ≫ g` around `Y` is `φ` followed by the rotation of `g` around `X`. -/
theorem rotate_comp_centerHom {X Y : Center C} (φ : Y ⟶ X) (V : C) (m : ℕ)
    (g : X.1 ⟶ tensorPow V m) :
    rotate Y V m (φ.f ≫ g) = φ.f ≫ rotate X V m g :=
  rotate_comp φ V m g

end genIndicator

end RulesPivotal

section RulesTwist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

namespace genIndicator

/-- **The full turn for one tensor factor.**  Rotating the only tensor factor of a morphism
`f : X ⟶ V^{⊗1}` once around `X` composes `f` with the inverse of the twist of `X` in the
Drinfeld centre, for the pivotal structure that the centre inherits from `C`. -/
theorem rotate_one_eq_inv_twist_comp (X : DrinfeldCenter C) (V : C)
    (f : (DrinfeldCenter.forget C).obj X ⟶ tensorPow V 1) :
    rotate X V 1 f =
      (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality).inv.app X) ≫ f :=
  rotate_one_eq_twist_inv_comp X V f

/-- **The full turn.**  For every `m`, turning each of the `m` tensor factors of a morphism
`f : X ⟶ V^{⊗m}` once around `X`, that is applying the rotation `m` times, composes `f` with the
inverse of the twist of `X` in the Drinfeld centre.  For `m = 0` this says that the twist of
`X` acts trivially on the morphisms from `X` to the unit object. -/
theorem iterate_rotate_self_eq_inv_twist_comp (X : DrinfeldCenter C) (V : C) (m : ℕ)
    (f : (DrinfeldCenter.forget C).obj X ⟶ tensorPow V m) :
    (rotate X V m)^[m] f =
      (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality).inv.app X) ≫ f :=
  iterate_rotate_self X V m f

end genIndicator

end RulesTwist

section RulesLinear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

namespace genIndicator

/-- With at least one tensor factor, the operators `E^{(m,l)}` are the integer powers of the
rotation operator: `E^{(m,l+l')} = E^{(m,l)} E^{(m,l')}` for all integers `l` and `l'`. -/
theorem rotationPow_succ_add_eq_mul (X : Center C) (V : C) (m : ℕ) (l l' : ℤ) :
    rotationPow k X V (m + 1) (l + l') =
      rotationPow k X V (m + 1) l * rotationPow k X V (m + 1) l' :=
  rotationPow_succ_add k X V m l l'

end genIndicator

/-- For `m < 0` the indicator of `V` at `(m, l)` is the indicator of the dual at `(-m, -l)`. -/
theorem genIndicator_neg_succ_eq_rightDual (X : Center C) (V : C) (m : ℕ) (l : ℤ) :
    genIndicator k X V (-((m + 1 : ℕ) : ℤ)) l =
      genIndicator k X (Vᘁ : C) ((m + 1 : ℕ) : ℤ) (-l) :=
  genIndicator_neg_succ k X V m l

/-- `ν^X_{m,0}(V)` is the dimension of `Hom(X, V^{⊗m})`. -/
theorem genIndicator_natCast_zero_eq_finrank (X : Center C) (V : C) (m : ℕ) :
    genIndicator k X V m 0 = (Module.finrank k (X.1 ⟶ tensorPow V m) : k) :=
  genIndicator_natCast_zero k X V m

/-- For `m = 0` and `l ≤ 0` the indicator of `V` is the indicator of the dual at `-l`:
`ν^X_{0,-n}(V) = ν^X_{0,n}(Vᘁ)`. -/
theorem genIndicator_zero_neg_eq_rightDual (X : Center C) (V : C) (n : ℕ) :
    genIndicator k X V 0 (-(n : ℤ)) = genIndicator k X (Vᘁ : C) 0 n :=
  genIndicator_zero_neg_natCast k X V n

/-- For the unit object of the centre, `ν^𝟙_{n,1}(V)` is the Frobenius–Schur indicator `ν_n(V)`,
for `n ≥ 1`: the generalized indicators give the indicators back. -/
theorem genIndicator_unit_one_eq_indicator (V : C) (n : ℕ) :
    genIndicator k (𝟙_ (Center C)) V ((n + 1 : ℕ) : ℤ) 1 = indicator k (n + 1) V :=
  genIndicator_unit_one k V n

end RulesLinear

section RulesFullTurn

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

namespace genIndicator

/-- The `m`-th power of the rotation operator on `Hom(X, V^{⊗m})` is composition with the
inverse of the twist of `X` in the Drinfeld centre: `(E_{X,V}^{(m,1)})^m = (θ_X⁻¹ ≫ ·)`. -/
theorem rotation_pow_self_eq_inv_twist (X : DrinfeldCenter C) (V : C) (m : ℕ) :
    rotation k X V m ^ m =
      Linear.leftComp k (tensorPow V m)
        ((DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).inv.app X)) :=
  rotation_pow_self k X V m

end genIndicator

/-- **Full turns multiply the indicator by the inverse twist.**  If the inverse of the twist of
`X` in the Drinfeld centre is the scalar `c`, then `ν^X_{m,l+m}(V) = c · ν^X_{m,l}(V)` for every
`m ≥ 1` and every integer `l`. -/
theorem genIndicator_add_self_eq_mul (X : DrinfeldCenter C) (V : C) (m : ℕ) (l : ℤ) (c : k)
    (hc : (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality).inv.app X) =
      c • 𝟙 ((DrinfeldCenter.forget C).obj X)) :
    genIndicator k X V ((m + 1 : ℕ) : ℤ) (l + ((m + 1 : ℕ) : ℤ)) =
      c * genIndicator k X V ((m + 1 : ℕ) : ℤ) l :=
  genIndicator_add_self k X V m l c hc

end RulesFullTurn

section UnitTurn

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

namespace genIndicator

/-- **The action of the cyclic group.**  For the unit object of the centre the `n`-th power of
the rotation operator on `Hom(𝟙, V^{⊗n})` is the identity: the rotation generates an action of
`ℤ/n` on this space. -/
theorem rotation_unit_pow_self (V : C) (n : ℕ) :
    rotation k (𝟙_ (Center C)) V n ^ n = 1 := by
  let _ : RigidCategory C := PivotalCategoryB.rigidCategory C
  have h0 := iterate_rotate_self (𝟙_ (DrinfeldCenter C)) V 0 (𝟙 (𝟙_ C))
  have h1 : (DrinfeldCenter.forget C).map
      ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app
        (𝟙_ (DrinfeldCenter C))) = 𝟙 (𝟙_ C) :=
    (Category.comp_id _).symm.trans h0.symm
  refine (rotation_pow_self k (𝟙_ (DrinfeldCenter C)) V n).trans ?_
  rw [h1]
  ext f
  exact Category.id_comp f

end genIndicator

end UnitTurn

section SecondIndicator

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsMultitensor k C]

/-- **The second indicator of a simple object that is not self-dual.**  In a pivotal multitensor
category over an algebraically closed field, a simple object `V` that is not isomorphic to its
dual has `ν^𝟙_{2,1}(V) = 0`. -/
theorem genIndicator_unit_two_eq_zero (V : C) [Simple V] (h : IsEmpty (V ≅ (Vᘁ : C))) :
    genIndicator k (𝟙_ (Center C)) V 2 1 = 0 := by
  have hker := IsLocallyFinite.hasKernels k C
  have hfin : ∀ A B : C, Module.Finite k (A ⟶ B) := fun A B => IsLocallyFinite.finite_hom A B
  have hs : Simple (Vᘁ : C) := IsMultitensor.simple_of_exactPairing k V (Vᘁ : C)
  have h0 : Module.finrank k ((𝟙_ (Center C)).1 ⟶ tensorPow V 2) = 0 :=
    ((CategoryTheory.Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) V (Vᘁ : C)
      (V ⊗ 𝟙_ C)).finrank_eq.symm.trans
        (Linear.homCongr k (ρ_ (Vᘁ : C)) (ρ_ V)).finrank_eq).trans
      ((finrank_hom_simple_simple_eq_zero_iff k (Vᘁ : C) V).mpr ⟨fun e => h.false e.symm⟩)
  have hsub : Subsingleton ((𝟙_ (Center C)).1 ⟶ tensorPow V 2) :=
    (Module.finrank_zero_iff (R := k)).mp h0
  have hzero : genIndicator.rotationPow k (𝟙_ (Center C)) V 2 1 = 0 :=
    LinearMap.ext fun f => Subsingleton.elim _ _
  exact (congrArg (LinearMap.trace k ((𝟙_ (Center C)).1 ⟶ tensorPow V 2)) hzero).trans
    (map_zero _)

/-- **The second indicator of a self-dual simple object.**  In a pivotal multitensor category
over an algebraically closed field, a simple object `V` that is isomorphic to its dual has
`ν^𝟙_{2,1}(V) = 1` or `ν^𝟙_{2,1}(V) = -1`. -/
theorem genIndicator_unit_two_eq_one_or_neg_one (V : C) [Simple V] (e : V ≅ (Vᘁ : C)) :
    genIndicator k (𝟙_ (Center C)) V 2 1 = 1 ∨ genIndicator k (𝟙_ (Center C)) V 2 1 = -1 := by
  have hker := IsLocallyFinite.hasKernels k C
  have hfin : ∀ A B : C, Module.Finite k (A ⟶ B) := fun A B => IsLocallyFinite.finite_hom A B
  have hs : Simple (Vᘁ : C) := IsMultitensor.simple_of_exactPairing k V (Vᘁ : C)
  have h1 : Module.finrank k ((𝟙_ (Center C)).1 ⟶ tensorPow V 2) = 1 :=
    ((CategoryTheory.Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) V (Vᘁ : C)
      (V ⊗ 𝟙_ C)).finrank_eq.symm.trans
        (Linear.homCongr k (ρ_ (Vᘁ : C)) (ρ_ V)).finrank_eq).trans
      ((finrank_hom_simple_simple_eq_one_iff k (Vᘁ : C) V).mpr ⟨e.symm⟩)
  have hrot : genIndicator.rotationPow k (𝟙_ (Center C)) V 2 1 =
      genIndicator.rotation k (𝟙_ (Center C)) V 2 := by
    simp [genIndicator.rotationPow]
  -- the rotation is a scalar of square one on a space of dimension one
  let b : Module.Basis (Fin 1) k ((𝟙_ (Center C)).1 ⟶ tensorPow V 2) :=
    Module.basisUnique (Fin 1) h1
  have h2 : LinearMap.toMatrix b b (genIndicator.rotation k (𝟙_ (Center C)) V 2) *
      LinearMap.toMatrix b b (genIndicator.rotation k (𝟙_ (Center C)) V 2) = 1 := by
    rw [← LinearMap.toMatrix_mul, ← pow_two]
    exact (congrArg (LinearMap.toMatrix b b) (genIndicator.rotation_unit_pow_self k V 2)).trans
      (LinearMap.toMatrix_one b)
  have h3 := congrFun (congrFun h2 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h3
  have htr : genIndicator k (𝟙_ (Center C)) V 2 1 =
      LinearMap.toMatrix b b (genIndicator.rotation k (𝟙_ (Center C)) V 2) 0 0 :=
    (congrArg (LinearMap.trace k ((𝟙_ (Center C)).1 ⟶ tensorPow V 2)) hrot).trans
      ((LinearMap.trace_eq_matrix_trace k b _).trans (Matrix.trace_fin_one _))
  rw [htr]
  exact mul_self_eq_one_iff.mp h3

end SecondIndicator


section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

namespace genIndicator

/-- In a braided category, with the half-braidings given by the braiding: the loop of `V`
around the unit object sends the identity of the unit object to the dimension of `V`. -/
theorem rotate_ofBraided_unit_zero (V : C) :
    rotate ((Center.ofBraided C).obj (𝟙_ C)) V 0 (𝟙 (𝟙_ C)) = PivotalCategoryB.dim V := by
  have hβ : (((Center.ofBraided C).obj (𝟙_ C)).2.β V).inv = (ρ_ V).hom ≫ (λ_ V).inv :=
    braiding_inv_tensorUnit_left V
  have hs : (tensorPowShift V 0).hom = (λ_ V).hom ≫ (ρ_ V).inv := rfl
  unfold rotate PivotalCategoryB.dim PivotalCategoryB.leftTrace
  rw [hβ, hs]
  show (λ_ (𝟙_ C)).inv ≫
      (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv) ▷ 𝟙_ C ≫
      (α_ (Vᘁ : C) V (𝟙_ C)).hom ≫
      (Vᘁ : C) ◁ (((ρ_ V).hom ≫ (λ_ V).inv) ≫ 𝟙 (𝟙_ C) ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv) ≫
      (α_ (Vᘁ : C) V (𝟙_ C)).inv ≫ ε_ V (Vᘁ : C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
  rw [Category.comp_id]
  monoidal

/-- In a braided category, with the half-braidings given by the braiding: the loop of `V`
around an object `W` multiplies a morphism `W ⟶ 𝟙` by the dimension of `V`. -/
theorem rotate_ofBraided_zero (W V : C) (f : W ⟶ 𝟙_ C) :
    rotate ((Center.ofBraided C).obj W) V 0 f = f ≫ PivotalCategoryB.dim V := by
  have h := rotate_comp ((Center.ofBraided C).map f) V 0 (𝟙 (𝟙_ C))
  rw [rotate_ofBraided_unit_zero] at h
  refine Eq.trans ?_ h
  exact congrArg (rotate ((Center.ofBraided C).obj W) V 0) (Category.comp_id f).symm

/-- In a braided pivotal category, with the half-braidings given by the braiding: rotating the
only tensor factor once around `W` composes with the inverse of the twist of `W`. -/
theorem rotate_ofBraided_one (W V : C) (f : W ⟶ tensorPow V 1) :
    rotate ((Center.ofBraided C).obj W) V 1 f = (pivotalTwist C
      pivotalIso pivotalIso_naturality).inv.app W ≫ f := by
  have h := @HalfBraiding.rotateEquiv_unit C _ _ W ((Center.ofBraided C).obj W).2 (Wᘁ : C) V
    (Vᘁ : C) _ (PivotalCategoryB.leftDualPairing W) _ (PivotalCategoryB.leftDualPairing V)
    ((show W ⟶ V ⊗ 𝟙_ C from f) ≫ (ρ_ V).hom) (PivotalCategoryB.matesAgree _)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  refine (rotate_succ ((Center.ofBraided C).obj W) V 0 f).trans ?_
  refine (congrArg (· ≫ (tensorPowShift V 0).hom) h).trans ?_
  rw [pivotalTwist_inv_app_eq_leftPartialTrace]
  have key : ∀ {A B : C} (t : A ⟶ B) (g : B ⟶ V ⊗ 𝟙_ C),
      (t ≫ (g ≫ (ρ_ V).hom) ≫ (λ_ V).inv) ≫ (λ_ V).hom ≫ (ρ_ V).inv = t ≫ g := by
    intro A B t g
    simp
  exact key _ f

end genIndicator

end Braided

section Modular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]

/-- **The formula of Bantay, Ng and Schauenburg.**  In a modular category, with the pivotal
structure of its twist `θ`, the generalized indicators at the unit object of the centre are
`dim C · ν^𝟙_{n,1}(V) = ∑_{a,b} N_{a,V}^b d_a d_b (θ_b / θ_a)^n` for `n ≥ 1`, where `a` and `b`
run through the classes of simple objects, `N_{a,V}^b` is the multiplicity of `X_b` in
`X_a ⊗ V`, the `d` are the dimensions and the `θ` the twists. -/
theorem premodularDim_mul_genIndicator_unit_one {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (V : C)
    (n : ℕ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    premodularDim k θ * genIndicator k (𝟙_ (Center C)) V ((n + 1 : ℕ) : ℤ) 1 =
      ∑ a : SimpleClass C, ∑ b : SimpleClass C, ribbonScalarDim k θ a.out *
        ((fusionCoeff k a.out V b.out : k) *
          ((twistScalar k θ b.out / twistScalar k θ a.out) ^ (n + 1) *
            ribbonScalarDim k θ b.out)) := by
  let _ : PivotalCategoryB C := twistPivotal θ h.1.2.1
  rw [genIndicator_unit_one]
  exact premodularDim_mul_indicator k h V n

end Modular

section Vec

variable {K : Type u} [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]

/-- **Vector spaces.**  In the fusion category of finite-dimensional vector spaces, with any
pivotal structure and an object `W` seen in the centre through the symmetry:
`ν^W_{0,n}(V) = dim W · (dim V)^n`. -/
theorem genIndicator_vec_zero (W V : FGModuleCat.{u} K) (n : ℕ) :
    genIndicator K ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 0 n =
      (Module.finrank K W : K) * (Module.finrank K V : K) ^ n := by
  have hdim : PivotalCategoryB.dim V =
      (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
    have h := fgModuleCat_pivotal_leftTrace (𝟙 V)
    rw [FGModuleCat.hom_hom_id, LinearMap.trace_id] at h
    exact h
  have key : ∀ f : W ⟶ 𝟙_ (FGModuleCat.{u} K),
      f ≫ PivotalCategoryB.dim V = (Module.finrank K V : K) • f := by
    intro f
    rw [hdim, Linear.comp_smul, Category.comp_id]
  have hrot : genIndicator.rotation K ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 0 =
      (Module.finrank K V : K) • (1 : Module.End K (W ⟶ 𝟙_ (FGModuleCat.{u} K))) :=
    LinearMap.ext fun f => (genIndicator.rotate_ofBraided_zero W V f).trans (key f)
  have hfin : Module.finrank K (W ⟶ 𝟙_ (FGModuleCat.{u} K)) = Module.finrank K W :=
    ((InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv :
      (W ⟶ 𝟙_ (FGModuleCat.{u} K)) ≃ₗ[K] (W →ₗ[K] K)).finrank_eq).trans
      (Subspace.dual_finrank_eq (K := K) (V := W))
  have htr : ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module.Finite K M] (c : K),
      LinearMap.trace K M ((c • (1 : Module.End K M)) ^ n) = c ^ n * (Module.finrank K M : K) := by
    intro M _ _ _ c
    rw [smul_pow, one_pow, map_smul, LinearMap.trace_one, smul_eq_mul]
  have hpow : genIndicator.rotationPow K ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 0 n =
      ((Module.finrank K V : K) • (1 : Module.End K (W ⟶ 𝟙_ (FGModuleCat.{u} K)))) ^ n :=
    (genIndicator.rotationPow_natCast K _ V 0 n).trans (congrArg (· ^ n) hrot)
  show LinearMap.trace K (W ⟶ 𝟙_ (FGModuleCat.{u} K)) (genIndicator.rotationPow K
    ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 0 n) = _
  rw [hpow, htr, hfin, mul_comm]

/-- **Vector spaces, one tensor factor.**  In the fusion category of finite-dimensional vector
spaces, with any pivotal structure and an object `W` seen in the centre through the symmetry:
`ν^W_{1,l}(V) = dim W · dim V` for every integer `l`. -/
theorem genIndicator_vec_one (W V : FGModuleCat.{u} K) (l : ℤ) :
    genIndicator K ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 1 l =
      (Module.finrank K W : K) * (Module.finrank K V : K) := by
  have htw : (pivotalTwist (FGModuleCat.{u} K)
    pivotalIso pivotalIso_naturality).inv.app W = 𝟙 W := by
    have h := fgModuleCat_natural_end_eq_smul K
      (fun V => (pivotalTwist (FGModuleCat.{u} K) pivotalIso pivotalIso_naturality).inv.app V)
      (fun f => (pivotalTwist (FGModuleCat.{u} K)
        pivotalIso pivotalIso_naturality).inv.naturality f) W
    have h1 : (pivotalTwist (FGModuleCat.{u} K)
      pivotalIso pivotalIso_naturality).inv.app (𝟙_ (FGModuleCat.{u} K)) =
        𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
      have h2 := (pivotalTwist (FGModuleCat.{u} K)
        pivotalIso pivotalIso_naturality).hom_inv_id_app (𝟙_ (FGModuleCat.{u} K))
      rw [(isTwist_pivotalTwist (FGModuleCat.{u} K)).app_unit] at h2
      exact (Category.id_comp _).symm.trans h2
    rw [h, h1]
    exact one_smul K _
  have hrot : genIndicator.rotation K ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 1 = 1 :=
    LinearMap.ext fun f => (genIndicator.rotate_ofBraided_one W V f).trans
      ((congrArg (· ≫ f) htw).trans (Category.id_comp f))
  have hinv : genIndicator.rotationInv K ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 1 =
      1 := by
    have h := genIndicator.rotationInv_mul_rotation_succ K
      ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 0
    rw [hrot, mul_one] at h
    exact h
  have hpow : genIndicator.rotationPow K ((Center.ofBraided (FGModuleCat.{u} K)).obj W) V 1 l =
      1 := by
    obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
    · rw [genIndicator.rotationPow_natCast, hrot, one_pow]
    · rw [genIndicator.rotationPow_neg_natCast, hinv, one_pow]
  have hfin : Module.finrank K (W ⟶ V ⊗ 𝟙_ (FGModuleCat.{u} K)) =
      Module.finrank K W * Module.finrank K V := by
    have e : (W ⟶ V ⊗ 𝟙_ (FGModuleCat.{u} K)) ≃ₗ[K] (W →ₗ[K] TensorProduct K V K) :=
      InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv
    rw [e.finrank_eq, Module.finrank_linearMap, Module.finrank_tensorProduct,
      Module.finrank_self, mul_one]
  have htr : LinearMap.trace K (W ⟶ V ⊗ 𝟙_ (FGModuleCat.{u} K)) 1 =
      (Module.finrank K W : K) * (Module.finrank K V : K) := by
    rw [LinearMap.trace_one, hfin, Nat.cast_mul]
  exact (congrArg (LinearMap.trace K (W ⟶ V ⊗ 𝟙_ (FGModuleCat.{u} K))) hpow).trans htr

end Vec

section PointedRing

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
  [PivotalCategoryB (Pointed b)]

namespace genIndicator

/-- In the pointed category with any pivotal structure, the rotation around the object `(g, χ)`
of the centre multiplies a morphism into a tensor power of `x` by the inverses of the pivotal
scalar of `x` and of the value of `χ` at the degree of `x`. -/
theorem scalar_rotate_pointed (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G)
    (x : Pointed b) (m : ℕ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar (rotate (centerObj g χ hχ) x m f) =
      scalar (PivotalCategoryB.pivotalIso x).inv * ↑(χ x.deg)⁻¹ * scalar f := by
  simp [rotate, scalar_tensorPowShift_hom]
  ring

/-- In the pointed category with any pivotal structure, the reverse rotation around the object
`(g, χ)` of the centre multiplies a morphism into a tensor power of `x` by the pivotal scalar of
`x` and the value of `χ` at the degree of `x`. -/
theorem scalar_rotateInv_pointed (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G)
    (x : Pointed b) (m : ℕ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar (rotateInv (centerObj g χ hχ) x m f) =
      scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg * scalar f := by
  simp [rotateInv, scalar_tensorPowShift_inv]
  ring

/-- In the pointed category the reverse rotation undoes the rotation, for every number of tensor
factors. -/
theorem rotateInv_rotate_pointed (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G)
    (x : Pointed b) (m : ℕ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    rotateInv (centerObj g χ hχ) x m (rotate (centerObj g χ hχ) x m f) = f := by
  refine hom_ext ?_
  rw [scalar_rotateInv_pointed, scalar_rotate_pointed]
  have h1 := scalar_pivotalIso_hom_mul_inv x
  have h2 : (χ x.deg : R) * ↑(χ x.deg)⁻¹ = 1 := Units.mul_inv _
  calc _ = scalar (PivotalCategoryB.pivotalIso x).hom * scalar (PivotalCategoryB.pivotalIso x).inv *
        ((χ x.deg : R) * ↑(χ x.deg)⁻¹) * scalar f := by ring
    _ = scalar f := by rw [h1, h2, one_mul, one_mul]

end genIndicator

end PointedRing

section PointedField

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)]

namespace genIndicator

/-- In the pointed category the `n`-th power of the rotation operator multiplies by the `n`-th
power of the inverse of the pivotal scalar times the value of the character. -/
theorem scalar_rotation_pow_pointed (χ : G → kˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G)
    (x : Pointed b) (m n : ℕ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar ((rotation k (centerObj g χ hχ) x m ^ n) f) =
      (scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg)⁻¹ ^ n * scalar f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    have h := scalar_rotate_pointed χ hχ g x m f
    have hj : scalar (PivotalCategoryB.pivotalIso x).inv =
        (scalar (PivotalCategoryB.pivotalIso x).hom)⁻¹ :=
      eq_inv_of_mul_eq_one_right (scalar_pivotalIso_hom_mul_inv x)
    simp only [rotation, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h, hj]
    simp only [Units.val_inv_eq_inv_val, mul_inv]
    ring

/-- In the pointed category the `n`-th power of the reverse rotation operator multiplies by the
`n`-th power of the pivotal scalar times the value of the character. -/
theorem scalar_rotationInv_pow_pointed (χ : G → kˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (g : G) (x : Pointed b) (m n : ℕ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar ((rotationInv k (centerObj g χ hχ) x m ^ n) f) =
      (scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg) ^ n * scalar f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    have h := scalar_rotateInv_pointed χ hχ g x m f
    simp only [rotationInv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h]
    ring

/-- In the pointed category the operator `E^{(m,l)}` multiplies by the `(-l)`-th power of the
pivotal scalar times the value of the character, for every integer `l`. -/
theorem scalar_rotationPow_pointed (χ : G → kˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G)
    (x : Pointed b) (m : ℕ) (l : ℤ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar (rotationPow k (centerObj g χ hχ) x m l f) =
      (scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg)⁻¹ ^ l * scalar f := by
  unfold rotationPow
  split_ifs with hl
  · rw [scalar_rotation_pow_pointed]
    congr 1
    conv_rhs => rw [← Int.toNat_of_nonneg hl]
    rw [zpow_natCast]
  · rw [scalar_rotationInv_pow_pointed]
    congr 1
    have hl' : l = -((-l).toNat : ℤ) := by omega
    conv_rhs => rw [hl']
    rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]

end genIndicator

/-- The generalized indicators of the pointed category of a group `G` over a field, with any
pivotal structure: for the object `(g, χ)` of the centre and an object `x`, the indicator
`ν^{(g,χ)}_{m,l}(x)` is the `(-l)`-th power of the pivotal scalar of `x` times the value of `χ` at
the degree of `x` when `g` is `m` times that degree, and zero otherwise, for all integers `m`
and `l`. -/
theorem genIndicator_pointed [DecidableEq G] (χ : G → kˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (g : G) (x : Pointed b) (m l : ℤ) :
    genIndicator k (centerObj g χ hχ) x m l =
      if g = m • x.deg then (scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg)⁻¹ ^ l
      else 0 := by
  cases m with
  | ofNat m =>
    refine (trace_eq_of_scalar _ _ (genIndicator.scalar_rotationPow_pointed χ hχ g x m l)).trans ?_
    simp [centerObj_fst, deg_tensorPow]
  | negSucc m =>
    refine (trace_eq_of_scalar _ _
      (genIndicator.scalar_rotationPow_pointed χ hχ g (xᘁ : Pointed b) (m + 1) (-l))).trans ?_
    have hj : scalar (PivotalCategoryB.pivotalIso x).inv =
        (scalar (PivotalCategoryB.pivotalIso x).hom)⁻¹ :=
      eq_inv_of_mul_eq_one_right (scalar_pivotalIso_hom_mul_inv x)
    simp only [centerObj_fst, deg_tensorPow, deg_rightDual, scalar_pivotalIso_rightDual, hj,
      map_neg_of_map_add χ hχ, Int.negSucc_eq, neg_smul, smul_neg]
    congr 1
    · rw [← Nat.cast_succ, natCast_zsmul]
    · simp only [Units.val_inv_eq_inv_val, zpow_neg, ← mul_inv, inv_inv, inv_zpow]

end PointedField

section PointedUnit

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The object of degree zero with the half-braidings of scalar one is the unit object of the
centre of the pointed category. -/
theorem centerObj_zero_one :
    centerObj (b := b) 0 (fun _ => 1) (fun _ _ => (one_mul 1).symm) =
      𝟙_ (Center (Pointed b)) := by
  have key : ∀ {X : Pointed b} (h h' : HalfBraiding X), h.β = h'.β → h = h' := by
    intro X h h' e
    cases h
    cases h'
    cases e
    rfl
  refine Sigma.ext rfl (heq_of_eq (key _ _ (funext fun u => Iso.ext (hom_ext ?_))))
  show 1 = scalar ((λ_ u).hom ≫ (ρ_ u).inv)
  simp

end PointedUnit

section PointedUnitField

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)]

/-- The generalized indicators of the pointed category of a group `G` at the unit object of the
centre, with any pivotal structure: `ν^𝟙_{m,l}(x)` is the `(-l)`-th power of the pivotal scalar
of `x` when `m` times the degree of `x` is zero, and zero otherwise. -/
theorem genIndicator_pointed_unit [DecidableEq G] (x : Pointed b) (m l : ℤ) :
    genIndicator k (𝟙_ (Center (Pointed b))) x m l =
      if m • x.deg = 0 then (scalar (PivotalCategoryB.pivotalIso x).hom)⁻¹ ^ l else 0 := by
  rw [← centerObj_zero_one, genIndicator_pointed]
  simp [eq_comm]

end PointedUnitField

section Characters

variable (k : Type v) [Field k] (A : Type u) [CommGroup A] [Fintype A]
  [PivotalCategoryB (Pointed (trivialBicharacter k (Additive (A →* kˣ))))]

open Classical in
/-- **The formula of Frobenius and Schur for the characters of a finite abelian group.**  In the
pointed category of the group of characters of a finite abelian group `A`, with any pivotal
structure, the object of a character `χ` has `|A| · ν^𝟙_{m,1}(χ) = j⁻¹ · ∑_a χ(a^m)` for every
integer `m`, where `j` is the scalar of the pivotal isomorphism of this object; when `j = 1`
this is the formula `ν_m(χ) = (1 / |A|) ∑_a χ(a^m)` for the representation `χ` of `A`. -/
theorem card_mul_genIndicator_character (χ : A →* kˣ) (m : ℤ) :
    (Fintype.card A : k) *
        genIndicator k (𝟙_ (Center (Pointed (trivialBicharacter k (Additive (A →* kˣ))))))
          ⟨Additive.ofMul χ⟩ m 1 =
      (scalar (PivotalCategoryB.pivotalIso
        (⟨Additive.ofMul χ⟩ : Pointed (trivialBicharacter k (Additive (A →* kˣ))))).hom)⁻¹ *
        ∑ a : A, (χ (a ^ m) : k) := by
  rw [genIndicator_pointed_unit, zpow_one]
  have hsum : ∑ a : A, (χ (a ^ m) : k) = ∑ a : A, ((Units.coeHom k).comp (χ ^ m)) a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [map_zpow]
  rw [hsum]
  by_cases h : χ ^ m = 1
  · rw [if_pos (by exact congrArg Additive.ofMul h), h]
    simp [mul_comm]
  · rw [if_neg (fun h' => h (by exact congrArg Additive.toMul h')), mul_zero]
    rw [sum_hom_units_eq_zero _ fun h' => h ?_, mul_zero]
    ext a
    have := congrArg (fun f : A →* k => f a) h'
    simpa using this

end Characters

section Complex

/-- The trivial bicharacter on `ℤ/4` with complex values. -/
def genBicharacterC : Bicharacter (ZMod 4) ℂ where
  toFun _ _ := 1
  map_add_left _ _ _ := (one_mul 1).symm
  map_add_right _ _ _ := (one_mul 1).symm

/-- The pivotal structure on the pointed category of `ℤ/4` over the complex numbers all of
whose pivotal isomorphisms have scalar one. -/
local instance genPivotalC : PivotalCategoryB (Pointed genBicharacterC) :=
  pivotalOfCharacter (fun _ => 1) (fun _ _ => (one_mul 1).symm)

/-- The imaginary unit as a unit of the complex numbers. -/
def genUnitI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩

/-- The character `x ↦ i^x` of `ℤ/4`. -/
def genCharacterC (x : ZMod 4) : ℂˣ := genUnitI ^ x.val

theorem genCharacterC_add (u v : ZMod 4) :
    genCharacterC (u + v) = genCharacterC u * genCharacterC v := by
  have h4 : genUnitI ^ 4 = 1 := Units.ext (by simp [genUnitI, Complex.I_pow_four])
  rw [genCharacterC, genCharacterC, genCharacterC, ← pow_add, ZMod.val_add]
  exact (pow_eq_pow_mod _ h4).symm

/-- The pivotal isomorphisms of `genPivotalC` have scalar one. -/
theorem scalar_genPivotalC (x : Pointed genBicharacterC) :
    scalar (PivotalCategoryB.pivotalIso x).hom = 1 :=
  rfl

/-- The character `genCharacterC` takes the value `i` at `1`. -/
theorem genCharacterC_one : ((genCharacterC 1 : ℂˣ) : ℂ) = Complex.I := by
  simp [genCharacterC, genUnitI, show (1 : ZMod 4).val = 1 from rfl]

/-- Over the complex numbers, for `G = ℤ/4`, the object `(2, χ)` of the centre with
`χ(x) = i^x` and the object `x` of degree `1`: `ν^{(2,χ)}_{2,1}(x) = -i`. -/
theorem genIndicator_complex_two_one :
    genIndicator ℂ (centerObj (b := genBicharacterC) 2 genCharacterC genCharacterC_add)
      ⟨1⟩ 2 1 = -Complex.I := by
  rw [genIndicator_pointed, if_pos (by decide), scalar_genPivotalC, genCharacterC_one]
  simp

/-- In the same example `ν^{(2,χ)}_{2,3}(x) = i`, the complex conjugate of `ν^{(2,χ)}_{2,1}(x)`. -/
theorem genIndicator_complex_two_three :
    genIndicator ℂ (centerObj (b := genBicharacterC) 2 genCharacterC genCharacterC_add)
      ⟨1⟩ 2 3 = Complex.I := by
  rw [genIndicator_pointed, if_pos (by decide), scalar_genPivotalC, genCharacterC_one]
  rw [one_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow,
    Complex.I_pow_three, inv_neg, Complex.inv_I, neg_neg]

/-- In the same example `ν^{(2,χ)}_{-2,1}(x) = -i`: the tensor power `x^{-2}` has degree
`-2 = 2`. -/
theorem genIndicator_complex_neg_two_one :
    genIndicator ℂ (centerObj (b := genBicharacterC) 2 genCharacterC genCharacterC_add)
      ⟨1⟩ (-2) 1 = -Complex.I := by
  rw [genIndicator_pointed, if_pos (by decide), scalar_genPivotalC, genCharacterC_one]
  simp

/-- In the same example `ν^{(1,χ)}_{2,1}(x) = 0`: there is no non-zero morphism from the object
of degree `1` to `x ⊗ x`. -/
theorem genIndicator_complex_one_two_one :
    genIndicator ℂ (centerObj (b := genBicharacterC) 1 genCharacterC genCharacterC_add)
      ⟨1⟩ 2 1 = 0 := by
  rw [genIndicator_pointed, if_neg (by decide)]

/-- In the same example the unit object with its trivial half-braiding gives the indicator of
the group: `ν^{(0,1)}_{4,1}(x) = 1`, as `4 • 1 = 0` in `ℤ/4`. -/
theorem genIndicator_complex_unit_four :
    genIndicator ℂ (centerObj (b := genBicharacterC) 0 (fun _ => 1)
      (fun _ _ => (one_mul 1).symm)) ⟨1⟩ 4 1 = 1 := by
  rw [genIndicator_pointed, if_pos (by decide), scalar_genPivotalC]
  simp

/-- In the same example the second indicator at the unit object of the centre vanishes on the
object of degree `1`: `ν^𝟙_{2,1}(x) = 0`, as `2 • 1 ≠ 0` in `ℤ/4`. -/
theorem genIndicator_complex_unit_two_zero :
    genIndicator ℂ (𝟙_ (Center (Pointed genBicharacterC))) ⟨1⟩ 2 1 = 0 := by
  rw [genIndicator_pointed_unit, if_neg (by decide)]

/-- In the same example the object of degree `2` has second indicator `ν^𝟙_{2,1}(x) = 1`, as
`2 • 2 = 0` in `ℤ/4`. -/
theorem genIndicator_complex_unit_two_one :
    genIndicator ℂ (𝟙_ (Center (Pointed genBicharacterC))) ⟨2⟩ 2 1 = 1 := by
  rw [genIndicator_pointed_unit, if_pos (by decide), scalar_genPivotalC]
  simp

end Complex

section Sign

/-- The character `x ↦ (-1)^x` of `ℤ/2`. -/
def genCharacterSign (x : ZMod 2) : ℚˣ := (-1) ^ x.val

theorem genCharacterSign_add (u v : ZMod 2) :
    genCharacterSign (u + v) = genCharacterSign u * genCharacterSign v := by
  have h2 : (-1 : ℚˣ) ^ 2 = 1 := by simp
  rw [genCharacterSign, genCharacterSign, genCharacterSign, ← pow_add, ZMod.val_add]
  exact (pow_eq_pow_mod _ h2).symm

/-- The pivotal structure on the pointed category of `ℤ/2` over the rational numbers, with the
trivial bicharacter, whose pivotal isomorphism at the object of degree `x` has scalar
`(-1)^x`. -/
local instance genPivotalSign : PivotalCategoryB (Pointed (trivialBicharacter ℚ (ZMod 2))) :=
  pivotalOfCharacter genCharacterSign genCharacterSign_add

/-- In the pointed category of `ℤ/2` over the rational numbers, with the pivotal structure of
the character `(-1)^x`, the object of degree `1` has second indicator `ν^𝟙_{2,1}(x) = -1`. -/
theorem genIndicator_sign_unit_two :
    genIndicator ℚ (𝟙_ (Center (Pointed (trivialBicharacter ℚ (ZMod 2))))) ⟨1⟩ 2 1 = -1 := by
  have h1 : scalar (PivotalCategoryB.pivotalIso
      (⟨1⟩ : Pointed (trivialBicharacter ℚ (ZMod 2)))).hom = -1 := by
    show ((genCharacterSign 1 : ℚˣ) : ℚ) = -1
    simp [genCharacterSign, show (1 : ZMod 2).val = 1 from rfl]
  rw [genIndicator_pointed_unit, if_pos (by decide), h1]
  norm_num

end Sign

section Closed

/-- Thirteen is a prime number. -/
local instance genFact13 : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The unit `2` of `ℤ/13`, a generator of the group of units. -/
def genTwo13 : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩

/-- The trivial bicharacter on `ℤ/12` with values in `ℤ/13`. -/
def genBicharacter13 : Bicharacter (ZMod 12) (ZMod 13) where
  toFun _ _ := 1
  map_add_left := by decide
  map_add_right := by decide

/-- The character `x ↦ 2^x` of `ℤ/12` with values in `ℤ/13`. -/
def genCharacter13 (x : ZMod 12) : (ZMod 13)ˣ := genTwo13 ^ x.val

/-- The character `x ↦ 3^x = 2^(4x)` of `ℤ/12` with values in `ℤ/13`. -/
def genPivotalCharacter13 (x : ZMod 12) : (ZMod 13)ˣ := genTwo13 ^ (4 * x.val)

theorem genCharacter13_add :
    ∀ u v, genCharacter13 (u + v) = genCharacter13 u * genCharacter13 v := by decide

theorem genPivotalCharacter13_add :
    ∀ u v, genPivotalCharacter13 (u + v) = genPivotalCharacter13 u * genPivotalCharacter13 v := by
  decide

/-- The pivotal structure on the pointed category of `ℤ/12` over `ℤ/13` whose pivotal
isomorphism at the object of degree `x` has scalar `3^x`. -/
local instance genPivotal13 : PivotalCategoryB (Pointed genBicharacter13) :=
  pivotalOfCharacter genPivotalCharacter13 genPivotalCharacter13_add

/-- The object of degree `x` of the pointed category of `ℤ/12` over `ℤ/13`. -/
def genObj13 (x : ZMod 12) : Pointed genBicharacter13 := ⟨x⟩

/-- The object of degree `g` with the half-braidings of scalar `2^u`, in the centre of the
pointed category of `ℤ/12` over `ℤ/13`. -/
def genCenterObj13 (g : ZMod 12) : Center (Pointed genBicharacter13) :=
  centerObj g genCharacter13 genCharacter13_add

namespace genIndicator

/-- The rotation of a morphism `(1, χ) ⟶ x`, for `x` of degree `1`, multiplies by
`(3 · 2)⁻¹ = 11`. -/
theorem rotate_closed_one :
    scalar (rotate (genCenterObj13 1) (genObj13 1) 1 (ofScalar 1 (by decide))) = 11 := by
  decide

/-- The reverse rotation of a morphism `(1, χ) ⟶ x` multiplies by `3 · 2 = 6`. -/
theorem rotateInv_closed_one :
    scalar (rotateInv (genCenterObj13 1) (genObj13 1) 1 (ofScalar 1 (by decide))) = 6 := by
  decide

/-- With no tensor factor, the loop of `x` around the unit object with half-braiding `χ`
multiplies by `11`. -/
theorem rotate_closed_zero :
    scalar (rotate (genCenterObj13 0) (genObj13 1) 0 (ofScalar 1 (by decide))) = 11 := by
  decide

/-- With no tensor factor, the loop of `x` in the other direction multiplies by `6`. -/
theorem rotateInv_closed_zero :
    scalar (rotateInv (genCenterObj13 0) (genObj13 1) 0 (ofScalar 1 (by decide))) = 6 := by
  decide

/-- The rotation operator on `Hom((2, χ), x ⊗ x)` multiplies by `11`. -/
theorem rotation_closed_two :
    scalar (rotation (ZMod 13) (genCenterObj13 2) (genObj13 1) 2 (ofScalar 1 (by decide))) =
      11 := by
  decide

/-- The reverse rotation operator on `Hom((2, χ), x ⊗ x)` multiplies by `6`. -/
theorem rotationInv_closed_two :
    scalar (rotationInv (ZMod 13) (genCenterObj13 2) (genObj13 1) 2
      (ofScalar 1 (by decide))) = 6 := by
  decide

/-- `E^{(2,2)}` multiplies by `11² = 4`. -/
theorem rotationPow_closed_two_two :
    scalar (rotationPow (ZMod 13) (genCenterObj13 2) (genObj13 1) 2 2
      (ofScalar 1 (by decide))) = 4 := by
  decide

/-- `E^{(3,-2)}` multiplies by `6² = 10`. -/
theorem rotationPow_closed_three_neg_two :
    scalar (rotationPow (ZMod 13) (genCenterObj13 3) (genObj13 1) 3 (-2)
      (ofScalar 1 (by decide))) = 10 := by
  decide

/-- `E^{(1,-1)}` multiplies by `6`. -/
theorem rotationPow_closed_one_neg_one :
    scalar (rotationPow (ZMod 13) (genCenterObj13 1) (genObj13 1) 1 (-1)
      (ofScalar 1 (by decide))) = 6 := by
  decide

/-- `E^{(1,0)}` is the identity. -/
theorem rotationPow_closed_one_zero :
    scalar (rotationPow (ZMod 13) (genCenterObj13 1) (genObj13 1) 1 0
      (ofScalar 5 (by decide))) = 5 := by
  decide

/-- For `m = -1` and `l = 1` the operator is the reverse rotation of the dual object, of degree
`11`, whose pivotal scalar times the value of `χ` is `11`. -/
theorem rotationZPow_closed_neg_one_one :
    scalar (rotationZPow (ZMod 13) (genCenterObj13 11) (genObj13 1) (-1) 1
      (ofScalar 1 (by decide))) = 11 := by
  decide

/-- For `m = -2` and `l = -1` the operator is the rotation of the dual object, which multiplies
by `11⁻¹ = 6`. -/
theorem rotationZPow_closed_neg_two_neg_one :
    scalar (rotationZPow (ZMod 13) (genCenterObj13 10) (genObj13 1) (-2) (-1)
      (ofScalar 1 (by decide))) = 6 := by
  decide

/-- For `m = 2` and `l = 3` the operator multiplies by `11³ = 5`. -/
theorem rotationZPow_closed_two_three :
    scalar (rotationZPow (ZMod 13) (genCenterObj13 2) (genObj13 1) 2 3
      (ofScalar 1 (by decide))) = 5 := by
  decide

/-- The tensor power `x^{-2}` of the object of degree `1` has degree `-2 = 10`. -/
theorem signedTensorPow_closed_neg_two : (signedTensorPow (genObj13 1) (-2)).deg = 10 := by
  decide

/-- The tensor power `x^{-1}` of the object of degree `1` has degree `-1 = 11`. -/
theorem signedTensorPow_closed_neg_one : (signedTensorPow (genObj13 1) (-1)).deg = 11 := by
  decide

/-- The tensor power `x^3` of the object of degree `1` has degree `3`. -/
theorem signedTensorPow_closed_three : (signedTensorPow (genObj13 1) 3).deg = 3 := by
  decide

end genIndicator

end Closed

end FrobeniusSchur
