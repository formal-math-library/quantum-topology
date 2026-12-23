/-
Tests for topological field theories with values in a symmetric tensor category.
-/
import Canon.Bordism.TensorTarget
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.OfBraided
import Canon.Lemmas.Bordism.ParityFunctor
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.CategoryTheory.KoszulLine
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for `Canon.Bordism.TensorTarget`

Atiyah's axioms, for every theory `Z` with values in a symmetric monoidal category `D`: the
empty manifold goes to the unit object and a disjoint union `Y₁ ⊔ Y₂` to `H_{Y₁} ⊗ H_{Y₂}`, up
to isomorphism; the class of a cylinder goes to an identity, equivalent bordisms to the same
morphism, a gluing to a composite and a disjoint union of bordisms to a tensor product of
morphisms; the exchange `Y₁ ⊔ Y₂ → Y₂ ⊔ Y₁` goes to the symmetry of `D`, and the two exchanges
compose to an identity.

Targets.  With values in vector spaces the empty manifold goes to a space of dimension one.
With values in the super lines, whose symmetry follows the Koszul sign rule, the exchange of two
copies of a manifold goes to the sign `-1` when the line of the manifold is odd.

Examples.  The trivial theory.  The colouring theory with a finite set of colours, with values
in modules: the module of a manifold is that of the functions on its colourings, the space of
the point has the number of colours as dimension, and the sphere goes to the multiplication by
the number of colours.  A theory composed with a symmetric monoidal functor of targets is a
theory.

What is not a theory.  A constant functor at an object which is not the unit.  The parity of the
number of points, a monoidal functor from the bordism category of dimension zero to the super
lines which takes the exchange of two points to the sign `1`.

The link with `BordismB.TQFT`: the two structures have the same theories.
-/

namespace TQFTInSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open BordismB BordismB.ClosedOrientedManifold

universe v u v' u'

variable {n : ℕ} {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-! ### Atiyah's axioms -/

/-- The value of a theory on the empty manifold is the unit object, up to isomorphism. -/
theorem unit_iso (Z : TQFTIn n D) : Nonempty (Z.toFunctor.obj (empty n) ≅ 𝟙_ D) :=
  ⟨(Functor.Monoidal.εIso Z.toFunctor).symm⟩

/-- The axiom on disjoint unions: `H_{Y₁ ⊔ Y₂} ≅ H_{Y₁} ⊗ H_{Y₂}`. -/
theorem sum_iso (Z : TQFTIn n D) (Y₁ Y₂ : ClosedOrientedManifold n) :
    Nonempty (Z.toFunctor.obj (Y₁.sum Y₂) ≅ Z.toFunctor.obj Y₁ ⊗ Z.toFunctor.obj Y₂) :=
  ⟨(Functor.Monoidal.μIso Z.toFunctor Y₁ Y₂).symm⟩

/-- A theory takes the class of the cylinder over `Y` to the identity of `H_Y`. -/
theorem map_mk_cylinder (Z : TQFTIn n D) (Y : ClosedOrientedManifold n) :
    Z.toFunctor.map (Hom.mk (cylinder Y) : Y ⟶ Y) = 𝟙 (Z.toFunctor.obj Y) :=
  Z.toFunctor.map_id Y

/-- Equivalent bordisms go to the same morphism. -/
theorem map_mk_eq_of_equiv (Z : TQFTIn n D) {Y Y' : ClosedOrientedManifold n}
    {W W' : BordismB Y Y'} (h : W.Equiv W') :
    Z.toFunctor.map (Hom.mk W : Y ⟶ Y') = Z.toFunctor.map (Hom.mk W' : Y ⟶ Y') :=
  congrArg Z.toFunctor.map (Hom.mk_eq_mk h)

/-- A theory takes a gluing of two bordisms to the composite of their morphisms. -/
theorem map_mk_eq_of_isGluing (Z : TQFTIn n D) {Y Y' Y'' : ClosedOrientedManifold n}
    {W₁ : BordismB Y Y'} {W₂ : BordismB Y' Y''} {X : BordismB Y Y''}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Z.toFunctor.map (Hom.mk X : Y ⟶ Y'') =
      Z.toFunctor.map (Hom.mk W₁ : Y ⟶ Y') ≫ Z.toFunctor.map (Hom.mk W₂ : Y' ⟶ Y'') := by
  rw [← Z.toFunctor.map_comp]
  exact congrArg Z.toFunctor.map (Hom.mk_comp_mk_eq_of_isGluing h).symm

/-- A theory takes the disjoint union of two bordisms to the tensor product of their morphisms,
through the isomorphisms `H_{Y₁} ⊗ H_{Y₂} ≅ H_{Y₁ ⊔ Y₂}`. -/
theorem μ_comp_map_mk_sum (Z : TQFTIn n D) {Y₁ Y₁' Y₂ Y₂' : ClosedOrientedManifold n}
    (W₁ : BordismB Y₁ Y₁') (W₂ : BordismB Y₂ Y₂') :
    μ Z.toFunctor Y₁ Y₂ ≫ Z.toFunctor.map (Hom.mk (W₁.sum W₂) : Y₁.sum Y₂ ⟶ Y₁'.sum Y₂') =
      (Z.toFunctor.map (Hom.mk W₁ : Y₁ ⟶ Y₁') ⊗ₘ Z.toFunctor.map (Hom.mk W₂ : Y₂ ⟶ Y₂')) ≫
        μ Z.toFunctor Y₁' Y₂' :=
  (μ_natural Z.toFunctor (Hom.mk W₁ : Y₁ ⟶ Y₁') (Hom.mk W₂ : Y₂ ⟶ Y₂')).symm

section Exchange

open scoped Manifold ContDiff

/-- A theory takes the exchange of the two pieces of a disjoint union, the class attached to
the diffeomorphism `Y₁ ⊔ Y₂ ≃ Y₂ ⊔ Y₁`, to the symmetry `H_{Y₁} ⊗ H_{Y₂} ≅ H_{Y₂} ⊗ H_{Y₁}` of
the target. -/
theorem μ_comp_map_exchange (Z : TQFTIn n D) (Y₁ Y₂ : ClosedOrientedManifold n) :
    μ Z.toFunctor Y₁ Y₂ ≫ Z.toFunctor.map
        (Hom.ofDiffeo (sumComm Y₁ Y₂) (preserves_sumComm Y₁ Y₂) : Y₁.sum Y₂ ⟶ Y₂.sum Y₁) =
      (β_ (Z.toFunctor.obj Y₁) (Z.toFunctor.obj Y₂)).hom ≫ μ Z.toFunctor Y₂ Y₁ :=
  Functor.LaxBraided.braided Y₁ Y₂

/-- The two exchanges compose to an identity, as the symmetry of the target is involutory. -/
theorem map_exchange_comp_map_exchange (Z : TQFTIn n D) (Y₁ Y₂ : ClosedOrientedManifold n) :
    Z.toFunctor.map
        (Hom.ofDiffeo (sumComm Y₁ Y₂) (preserves_sumComm Y₁ Y₂) : Y₁.sum Y₂ ⟶ Y₂.sum Y₁) ≫
      Z.toFunctor.map
        (Hom.ofDiffeo (sumComm Y₂ Y₁) (preserves_sumComm Y₂ Y₁) : Y₂.sum Y₁ ⟶ Y₁.sum Y₂) =
      𝟙 (Z.toFunctor.obj (Y₁.sum Y₂)) := by
  rw [← Z.toFunctor.map_comp]
  exact (congrArg Z.toFunctor.map (SymmetricCategory.symmetry Y₁ Y₂)).trans
    (Z.toFunctor.map_id _)

/-- With values in the super lines the exchange of two copies of a manifold goes to the Koszul
sign of its line: the sign `-1` when the line is odd and the sign `1` when it is even. -/
theorem map_exchange_sign (Z : TQFTIn n KoszulLine) (Y : ClosedOrientedManifold n) :
    (Z.toFunctor.map
        (Hom.ofDiffeo (sumComm Y Y) (preserves_sumComm Y Y) : Y.sum Y ⟶ Y.sum Y)).sign =
      if (Z.toFunctor.obj Y).parity = 1 then -1 else 1 := by
  have h := congrArg KoszulLine.Hom.sign (μ_comp_map_exchange Z Y Y)
  rw [KoszulLine.comp_sign, KoszulLine.comp_sign, KoszulLine.braiding_hom_sign,
    KoszulLine.koszul_self, mul_comm] at h
  exact mul_right_cancel h

end Exchange

/-- The value of a theory with values in vector spaces on the empty manifold has dimension
one. -/
theorem finrank_obj_empty {k : Type u} [Field k] (Z : TQFTIn n (ModuleCat.{u} k)) :
    Module.finrank k (Z.toFunctor.obj (empty n)) = 1 :=
  (Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

/-! ### The trivial theory, and theories along a functor of targets -/

/-- The trivial theory: every manifold goes to the unit object and every bordism to the
identity. -/
noncomputable def trivial (n : ℕ) (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] : TQFTIn n D :=
  letI := Functor.constUnitBraided (ClosedOrientedManifold n) (D := D)
  { toFunctor := (Functor.const (ClosedOrientedManifold n)).obj (𝟙_ D) }

/-- The trivial theory takes every manifold to the unit object. -/
theorem trivial_obj (Y : ClosedOrientedManifold n) : (trivial n D).toFunctor.obj Y = 𝟙_ D :=
  rfl

/-- The trivial theory takes every class of bordisms to the identity of the unit object. -/
theorem trivial_map {Y Y' : ClosedOrientedManifold n} (f : Y ⟶ Y') :
    (trivial n D).toFunctor.map f = 𝟙 (𝟙_ D) :=
  rfl

/-- A theory followed by a symmetric monoidal functor of targets is a theory. -/
noncomputable def pushforward {D' : Type u'} [Category.{v'} D'] [MonoidalCategory D']
    [SymmetricCategory D'] (Z : TQFTIn n D) (F : D ⥤ D') [F.Braided] : TQFTIn n D' where
  toFunctor := Z.toFunctor ⋙ F

/-- The theory followed by `F` takes the class of a bordism to the image under `F` of its
morphism. -/
theorem pushforward_map {D' : Type u'} [Category.{v'} D'] [MonoidalCategory D']
    [SymmetricCategory D'] (Z : TQFTIn n D) (F : D ⥤ D') [F.Braided]
    {Y Y' : ClosedOrientedManifold n} (f : Y ⟶ Y') :
    (pushforward Z F).toFunctor.map f = F.map (Z.toFunctor.map f) :=
  rfl

/-! ### The link with `BordismB.TQFT` -/

/-- The theories with values in `D` are the theories of `BordismB.TQFT`, with the same functor
and the same comparison maps. -/
noncomputable def equivTQFT : TQFTIn n D ≃ BordismB.TQFT n D where
  toFun Z := BordismB.TQFT.ofBraided Z.toFunctor Z.braided
  invFun Z := { toFunctor := Z.toFunctor }
  left_inv Z := by
    rcases Z with @⟨F, h⟩
    exact congrArg (fun h' => @TQFTIn.mk n D _ _ _ F h') (TQFT.toFunctorBraided_ofBraided F h)
  right_inv _ := rfl

/-- The two structures of a theory have the same functor. -/
theorem equivTQFT_toFunctor (Z : TQFTIn n D) : (equivTQFT Z).toFunctor = Z.toFunctor :=
  rfl

/-- The two structures of a theory have the same tensor comparison maps. -/
theorem μ_equivTQFT (Z : TQFTIn n D) (Y₁ Y₂ : ClosedOrientedManifold n) :
    μ (equivTQFT Z).toFunctor Y₁ Y₂ = μ Z.toFunctor Y₁ Y₂ :=
  rfl

/-! ### The colouring theory -/

section Colouring

variable (k : Type u) [CommRing k] (κ : Type) [Finite κ]

/-- The colouring theory with the finite set `κ` of colours: the module of a manifold is that
of the functions on its colourings, the locally constant maps to `κ`, and a bordism acts on a
function by summing it over the colourings of the bordism with a given restriction to the
outgoing end. -/
noncomputable def colouring (n : ℕ) : TQFTIn n (ModuleCat.{u} k) :=
  equivTQFT.symm (colouringTQFT k κ n)

/-- The colouring theory takes a manifold to the module of functions on its colourings. -/
theorem colouring_obj (Y : ClosedOrientedManifold n) :
    ((colouring k κ n).toFunctor.obj Y : Type u) = (LocallyConstant Y.carrier κ → k) :=
  rfl

/-- The colouring theory on a connected bordism with nonempty outgoing end: the image of a
function takes, at a constant colouring, the value of the function at the constant colouring of
the same colour. -/
theorem colouring_map_mk_apply_const {Y Y' : ClosedOrientedManifold n} (W : BordismB Y Y')
    [ConnectedSpace W.carrier] [Nonempty Y'.carrier] (f : LocallyConstant Y.carrier κ → k)
    (a : κ) :
    ((colouring k κ n).toFunctor.map (Hom.mk W : Y ⟶ Y')).hom f
        (LocallyConstant.const Y'.carrier a) = f (LocallyConstant.const Y.carrier a) :=
  Colouring.colourMap_apply_const W f a

/-- The sphere is connected. -/
theorem connectedSpace_sphere (n : ℕ) : ConnectedSpace (sphere n).carrier := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.zero_le n))
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)

/-- The colouring theory takes the sphere, a bordism from the empty manifold to itself, to the
multiplication by the number of colours. -/
theorem colouring_map_mk_sphere (f : LocallyConstant (empty n).carrier κ → k) :
    ((colouring k κ n).toFunctor.map (Hom.mk (sphere n) : empty n ⟶ empty n)).hom f =
      (Nat.card κ : k) • f := by
  classical
  have := connectedSpace_sphere n
  let _ := Fintype.ofFinite κ
  funext ψ
  refine (Colouring.colourMap_apply_of_isEmpty (sphere n) f ψ).trans ?_
  have h : ∀ a : κ, f (LocallyConstant.const (empty n).carrier a) = f ψ := fun a =>
    congrArg f (LocallyConstant.ext fun x => isEmptyElim x)
  simp only [h, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, Pi.smul_apply,
    nsmul_eq_mul, smul_eq_mul]

/-- Over a field, the space of the point under the colouring theory has the number of colours
as dimension. -/
theorem finrank_colouring_obj_point (k : Type u) [Field k] (κ : Type) [Finite κ] :
    Module.finrank k ((colouring k κ 0).toFunctor.obj point) = Nat.card κ := by
  classical
  let _ := Fintype.ofFinite κ
  let e : LocallyConstant point.carrier κ ≃ κ :=
    { toFun := fun c => c (0 : EuclideanSpace ℝ (Fin 0))
      invFun := fun a => LocallyConstant.const _ a
      left_inv := fun c => LocallyConstant.ext fun x =>
        congrArg c (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ x)
      right_inv := fun _ => rfl }
  let _ : Fintype (LocallyConstant point.carrier κ) := Fintype.ofEquiv κ e.symm
  change Module.finrank k (LocallyConstant point.carrier κ → k) = Nat.card κ
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr e]

/-- The colouring theory with two colours over the rationals is not the trivial theory: the
sphere goes to the multiplication by `2`. -/
theorem colouring_ne_trivial (n : ℕ) :
    colouring ℚ (Fin 2) n ≠ trivial n (ModuleCat.{0} ℚ) := fun h => by
  let g : LocallyConstant (empty n).carrier (Fin 2) → ℚ := fun _ => 1
  have h1 := colouring_map_mk_sphere ℚ (Fin 2) (n := n) g
  have h2 : ((colouring ℚ (Fin 2) n).toFunctor.map
      (Hom.mk (sphere n) : empty n ⟶ empty n)).hom g = g := by
    have h3 : ∀ Z : TQFTIn n (ModuleCat.{0} ℚ), Z = trivial n (ModuleCat.{0} ℚ) →
        ∀ x : Z.toFunctor.obj (empty n),
          (Z.toFunctor.map (Hom.mk (sphere n) : empty n ⟶ empty n)).hom x = x := by
      rintro Z rfl x
      rfl
    exact h3 _ h g
  have h4 := congrFun (h1.symm.trans h2) (LocallyConstant.const _ 0)
  simp [g] at h4

end Colouring

/-! ### What is not a theory -/

/-- A constant functor at an object which is not isomorphic to the unit object is the functor
of no theory. -/
theorem toFunctor_ne_const (Z : TQFTIn n D) (A : D) (hA : IsEmpty (A ≅ 𝟙_ D)) :
    Z.toFunctor ≠ (Functor.const (ClosedOrientedManifold n)).obj A := by
  intro h
  obtain ⟨e⟩ := unit_iso Z
  exact hA.false ((eqToIso (by rw [h]; rfl)).trans e)

/-- The parity of the number of points is the functor of no theory with values in the super
lines: it takes the exchange of two positive points to the sign `1`, and the symmetry of the odd
line with itself is the sign `-1`. -/
theorem toFunctor_ne_parityFunctor (Z : TQFTIn 0 KoszulLine) : Z.toFunctor ≠ parityFunctor := by
  rcases Z with @⟨F, hF⟩
  intro h
  subst h
  exact isEmpty_braided_parityFunctor.false hF

/-- A monoidal functor which does not preserve the symmetry is no theory: there is a monoidal
functor from the bordism category of dimension zero to the super lines, the parity of the number
of points, which takes the positive point to an odd line and every class of bordisms to the sign
`1`, and which is the functor of no theory. -/
theorem exists_monoidal_forall_toFunctor_ne :
    ∃ (F : ClosedOrientedManifold 0 ⥤ KoszulLine) (_ : F.Monoidal),
      (F.obj point).parity = 1 ∧
        (∀ {Y Y' : ClosedOrientedManifold 0} (f : Y ⟶ Y'), (F.map f).sign = 1) ∧
          ∀ Z : TQFTIn 0 KoszulLine, Z.toFunctor ≠ F :=
  ⟨parityFunctor, parityFunctorMonoidal, pointParity_point, fun _ => rfl,
    toFunctor_ne_parityFunctor⟩

end TQFTInSanity
