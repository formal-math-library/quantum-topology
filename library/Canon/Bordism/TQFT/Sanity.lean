/-
Tests for topological quantum field theories.
-/
import Canon.Bordism.TQFT
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.OfBraided
import Canon.Lemmas.Bordism.ParityFunctor
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.CategoryTheory.ModuleCatDual
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CategoryTheory.TensorBraided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for `Canon.Bordism.TQFT`

Examples: the trivial theory, and the colouring theory, whose value on a manifold is the module of
functions on its colourings, whose value on the sphere is the number of colours, and which has no
morphism to the trivial theory when there are two colours.

Values of a theory `Z`: the empty manifold goes to the unit object and a disjoint union of
manifolds to a tensor product, up to the structure isomorphisms of `Z`; the class of a cylinder
goes to an identity, the class of a gluing to a composite, the class of a disjoint union of
bordisms to a tensor product of morphisms, the class attached to a diffeomorphism to an
isomorphism, and the class attached to the exchange of two manifolds to the symmetry of the
target.  With values in modules, the value on a closed bordism is the multiplication by a scalar.
With values in vector spaces over a field, the value on the empty manifold has dimension one,
every value is finite dimensional, the value on a manifold with the opposite orientation is the
dual space, through the pairing which is the value on a bent cylinder, and the value on the closed
bordism made of the two bent cylinders is the dimension.  The constant functor at the unit object
is a theory, and a constant functor at any other object is none.

The link with symmetric monoidal functors: the comparison maps `η` and `δ` of a theory in the
other direction are two-sided inverses of `ε` and `μ`, and taking the functor of a theory with
its symmetric monoidal structure is a bijection from the theories to the functors with such a
structure.  A lax symmetric monoidal functor is not enough: the constant functor at the zero
vector space, with the zero maps as comparisons, is lax symmetric monoidal and underlies no
theory.  Nor does the truth value of the statement that a manifold bounds, whose unit comparison is
an isomorphism.  Nor is a monoidal functor which does not respect the symmetries enough: the parity
of the number of points, with values in the super lines.

The category of theories: its morphisms are the monoidal natural transformations, a morphism is
determined by its components at the connected manifolds, the doubling maps of the trivial theory
are a natural transformation which is not a morphism, there is no morphism from the colouring
theory with two colours to the trivial theory, and every morphism is an isomorphism.  A morphism
which is not an identity: renaming the colours of the colouring theory by a permutation, for
instance exchanging two colours.

The tensor product of theories: the pointwise tensor product of two theories is a theory, whose
tensor comparison is the interchange of the two middle factors, by the symmetry of the target,
followed by the tensor product of the two comparisons.  The invariants of a closed bordism
multiply, for instance on the sphere for two colouring theories, and so do the dimensions of the
values.  The tensor products of the components of two morphisms form a morphism, and the trivial
theory is a unit, through the right unitors of the target.
-/

namespace BordismB.TQFTSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold

universe v u

variable {m : ℕ} {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-! ### The trivial theory -/

/-- The trivial theory: every manifold goes to the unit object and every bordism to the
identity. -/
noncomputable def trivial (m : ℕ) (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] : TQFT m D :=
  .ofBraided ((Functor.const (ClosedOrientedManifold m)).obj (𝟙_ D))
    (Functor.constUnitBraided (ClosedOrientedManifold m))

/-- The trivial theory takes every manifold to the unit object. -/
theorem trivial_obj (M : ClosedOrientedManifold m) : (trivial m D).obj M = 𝟙_ D :=
  rfl

/-- The trivial theory takes every class of bordisms to the identity of the unit object. -/
theorem trivial_map {M N : ClosedOrientedManifold m} (f : M ⟶ N) :
    (trivial m D).map f = 𝟙 (𝟙_ D) :=
  rfl

/-! ### The colouring theory

A theory which is not trivial, in every dimension: `colouringTQFT k κ m`, for a finite set `κ` of
colours.  Its value on a manifold is the module of functions on the colourings of the manifold,
the locally constant maps to `κ`; a bordism `W` from `M` to `N` acts on a function `f` by summing
`f` over the colourings of `W` with a given restriction to `N`. -/

section Colouring

variable (k : Type u) [CommRing k] (κ : Type) [Finite κ]

/-- The colouring theory takes a manifold to the module of functions on the set of its
colourings, the locally constant maps to the set of colours. -/
theorem colouringTQFT_obj (M : ClosedOrientedManifold m) :
    ((colouringTQFT k κ m).obj M : Type u) = (LocallyConstant M.carrier κ → k) :=
  rfl

/-- The colouring theory on the class of a bordism `W` from `M` to `N`: the image of a function
`f` takes, at a colouring `ψ` of `N`, the sum of the values of `f` at the restrictions to `M` of
the colourings of `W` whose restriction to `N` is `ψ`. -/
theorem colouringTQFT_map_mk_apply {M N : ClosedOrientedManifold m} (W : BordismB M N)
    [Fintype (LocallyConstant W.carrier κ)] [DecidableEq (LocallyConstant N.carrier κ)]
    (f : LocallyConstant M.carrier κ → k) (ψ : LocallyConstant N.carrier κ) :
    ((colouringTQFT k κ m).map (Hom.mk W : M ⟶ N)).hom f ψ =
      ∑ c : LocallyConstant W.carrier κ,
        if c.comap (⟨fun y => W.outCollar (Manifold.halfLineMk 0, y),
            W.continuous_outCollar.comp (continuous_const.prodMk continuous_id)⟩ :
            C(N.carrier, W.carrier)) = ψ then
          f (c.comap (⟨fun x => W.inCollar (Manifold.halfLineMk 0, x),
            W.continuous_inCollar.comp (continuous_const.prodMk continuous_id)⟩ :
            C(M.carrier, W.carrier)))
        else 0 :=
  LinearMap.spanMap_apply _ _ f ψ

/-- The colouring theory on a connected bordism whose outgoing end is not empty: the value of
the image of a function at a constant colouring is the value of the function at the constant
colouring of the same colour. -/
theorem colouringTQFT_map_mk_apply_const {M N : ClosedOrientedManifold m} (W : BordismB M N)
    [ConnectedSpace W.carrier] [Nonempty N.carrier] (f : LocallyConstant M.carrier κ → k)
    (a : κ) :
    ((colouringTQFT k κ m).map (Hom.mk W : M ⟶ N)).hom f (LocallyConstant.const N.carrier a) =
      f (LocallyConstant.const M.carrier a) :=
  Colouring.colourMap_apply_const W f a

/-- The sphere is connected. -/
theorem connectedSpace_sphere (m : ℕ) : ConnectedSpace (sphere m).carrier := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.zero_le m))
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)

/-- The colouring theory takes a closed connected bordism to the multiplication by the number of
colours on its value on the empty manifold. -/
theorem colouringTQFT_map_mk_closed (X : BordismB (empty m) (empty m)) [ConnectedSpace X.carrier]
    (f : LocallyConstant (empty m).carrier κ → k) :
    ((colouringTQFT k κ m).map (Hom.mk X : empty m ⟶ empty m)).hom f = (Nat.card κ : k) • f := by
  classical
  let _ := Fintype.ofFinite κ
  funext ψ
  refine (Colouring.colourMap_apply_of_isEmpty X f ψ).trans ?_
  have h : ∀ a : κ, f (LocallyConstant.const (empty m).carrier a) = f ψ := fun a =>
    congrArg f (LocallyConstant.ext fun x => isEmptyElim x)
  simp only [h, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, Pi.smul_apply,
    nsmul_eq_mul, smul_eq_mul]

/-- The colouring theory takes the sphere to the multiplication by the number of colours. -/
theorem colouringTQFT_map_mk_sphere (f : LocallyConstant (empty m).carrier κ → k) :
    ((colouringTQFT k κ m).map (Hom.mk (sphere m) : empty m ⟶ empty m)).hom f =
      (Nat.card κ : k) • f :=
  have := connectedSpace_sphere m
  colouringTQFT_map_mk_closed k κ (sphere m) f

/-- There is no morphism from the colouring theory with two colours over the rationals to the
trivial theory: their values on the sphere are the multiplications by `2` and by `1`. -/
theorem isEmpty_hom_colouringTQFT_trivial (m : ℕ) :
    IsEmpty (colouringTQFT ℚ (Fin 2) m ⟶ trivial m (ModuleCat.{0} ℚ)) := by
  refine ⟨fun f => ?_⟩
  let g : LocallyConstant (empty m).carrier (Fin 2) → ℚ := fun _ => 1
  have hnat : (colouringTQFT ℚ (Fin 2) m).map (Hom.mk (sphere m) : empty m ⟶ empty m) ≫
      f.hom.hom.app (empty m) = f.hom.hom.app (empty m) ≫
        (trivial m (ModuleCat.{0} ℚ)).map (Hom.mk (sphere m) : empty m ⟶ empty m) :=
    f.hom.hom.naturality _
  have h1 : (f.hom.hom.app (empty m)).hom
      (((colouringTQFT ℚ (Fin 2) m).map (Hom.mk (sphere m) : empty m ⟶ empty m)).hom g) =
        (f.hom.hom.app (empty m)).hom g :=
    congrArg (fun φ => φ.hom g) hnat
  have h2 : (f.hom.hom.app (empty m)).hom g = (1 : ℚ) :=
    congrArg (fun φ => φ.hom (1 : ℚ)) f.hom.isMonoidal.unit
  have h3 : (f.hom.hom.app (empty m)).hom ((Nat.card (Fin 2) : ℚ) • g) =
      (Nat.card (Fin 2) : ℚ) • (f.hom.hom.app (empty m)).hom g :=
    map_smul (f.hom.hom.app (empty m)).hom (Nat.card (Fin 2) : ℚ) g
  have h4 : (Nat.card (Fin 2) : ℚ) • (1 : ℚ) = 1 :=
    ((congrArg (fun x => (Nat.card (Fin 2) : ℚ) • x) h2).symm.trans h3.symm).trans
      (((congrArg (f.hom.hom.app (empty m)).hom
        (colouringTQFT_map_mk_sphere ℚ (Fin 2) g)).symm.trans h1).trans h2)
  rw [Nat.card_fin] at h4
  norm_num at h4

/-- Over a field, the value of the colouring theory on the point is a vector space whose
dimension is the number of colours. -/
theorem finrank_colouringTQFT_obj_point (k : Type u) [Field k] (κ : Type) [Finite κ] :
    Module.finrank k ((colouringTQFT k κ 0).obj point) = Nat.card κ := by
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

end Colouring

/-! ### Values on objects -/

/-- The value of a theory on the empty manifold is the unit object, up to isomorphism. -/
theorem unit_iso (Z : TQFT m D) : Nonempty (Z.obj (empty m) ≅ 𝟙_ D) :=
  ⟨(Functor.Monoidal.εIso Z.toFunctor).symm⟩

/-- The value of a theory on a disjoint union of two manifolds is the tensor product of its
values on them, up to isomorphism. -/
theorem tensor_iso (Z : TQFT m D) (M N : ClosedOrientedManifold m) :
    Nonempty (Z.obj (M.sum N) ≅ Z.obj M ⊗ Z.obj N) :=
  ⟨(Functor.Monoidal.μIso Z.toFunctor M N).symm⟩

/-- The value of a theory with values in vector spaces on the empty manifold is a vector space
of dimension one. -/
theorem finrank_obj_empty {k : Type u} [Field k] (Z : TQFT m (ModuleCat.{u} k)) :
    Module.finrank k (Z.obj (empty m)) = 1 :=
  (Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

/-- The value of a theory with values in modules on a closed bordism, a bordism from the empty
manifold to itself, is the multiplication by a scalar, the invariant of the closed bordism. -/
theorem existsUnique_map_mk_closed {k : Type u} [CommRing k] (Z : TQFT m (ModuleCat.{u} k))
    (X : BordismB (empty m) (empty m)) :
    ∃! c : k, ∀ v : Z.obj (empty m), (Z.map (Hom.mk X : empty m ⟶ empty m)).hom v = c • v := by
  let e : k ≃ₗ[k] Z.obj (empty m) := (Functor.Monoidal.εIso Z.toFunctor).toLinearEquiv
  let φ : Z.obj (empty m) →ₗ[k] Z.obj (empty m) := (Z.map (Hom.mk X : empty m ⟶ empty m)).hom
  have hv : ∀ v : Z.obj (empty m), v = e.symm v • e 1 := fun v => by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  refine ⟨e.symm (φ (e 1)), fun v => ?_, fun c hc => ?_⟩
  · change φ v = e.symm (φ (e 1)) • v
    conv_lhs => rw [hv v, map_smul, hv (φ (e 1))]
    conv_rhs => rw [hv v]
    rw [smul_smul, smul_smul, mul_comm]
  · have h1 : φ (e 1) = c • e 1 := hc (e 1)
    rw [h1, map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one]

section OfDiffeo

open scoped Manifold ContDiff

/-- Manifolds which are diffeomorphic by an orientation-preserving diffeomorphism have
isomorphic values: the class attached to the diffeomorphism goes to an isomorphism. -/
theorem isIso_map_ofDiffeo (Z : TQFT m D) {M N : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f) :
    IsIso (Z.map (Hom.ofDiffeo f hf : M ⟶ N)) :=
  inferInstanceAs (IsIso (Z.map (isoOfDiffeo f hf).hom))

end OfDiffeo

/-! ### Values on bordisms -/

/-- A theory takes the class of the cylinder over `M` to the identity of its value on `M`. -/
theorem map_mk_cylinder (Z : TQFT m D) (M : ClosedOrientedManifold m) :
    Z.map (Hom.mk (cylinder M) : M ⟶ M) = 𝟙 (Z.obj M) :=
  Z.map_id M

/-- Equivalent bordisms have the same value under a theory. -/
theorem map_mk_eq_of_equiv (Z : TQFT m D) {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
    (h : W.Equiv W') : Z.map (Hom.mk W : M ⟶ N) = Z.map (Hom.mk W' : M ⟶ N) :=
  congrArg Z.map (Hom.mk_eq_mk h)

/-- A theory takes a gluing of two bordisms to the composite of their values. -/
theorem map_mk_eq_of_isGluing (Z : TQFT m D) {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Z.map (Hom.mk X : M ⟶ P) = Z.map (Hom.mk W₁ : M ⟶ N) ≫ Z.map (Hom.mk W₂ : N ⟶ P) := by
  rw [← Z.map_comp]
  exact congrArg Z.map (Hom.mk_comp_mk_eq_of_isGluing h).symm

/-- A theory takes the disjoint union of two bordisms to the tensor product of their values,
between the structure isomorphisms of the theory. -/
theorem map_mk_sum (Z : TQFT m D) {M N M' N' : ClosedOrientedManifold m} (W : BordismB M N)
    (W' : BordismB M' N') :
    Z.map (Hom.mk (W.sum W') : M.sum M' ⟶ N.sum N') =
      δ Z.toFunctor M M' ≫ (Z.map (Hom.mk W : M ⟶ N) ⊗ₘ Z.map (Hom.mk W' : M' ⟶ N')) ≫
        μ Z.toFunctor N N' :=
  Functor.Monoidal.map_tensor Z.toFunctor (Hom.mk W : M ⟶ N) (Hom.mk W' : M' ⟶ N')

/-- A theory takes the class attached to the exchange of the two summands of a disjoint union
to the symmetry of the target category, between the structure isomorphisms of the theory. -/
theorem map_ofDiffeo_sumComm (Z : TQFT m D) (M N : ClosedOrientedManifold m) :
    Z.map (Hom.ofDiffeo (sumComm M N) (preserves_sumComm M N) : M.sum N ⟶ N.sum M) =
      δ Z.toFunctor M N ≫ (β_ (Z.obj M) (Z.obj N)).hom ≫ μ Z.toFunctor N M :=
  Functor.map_braiding Z.toFunctor M N

/-- A theory takes the class attached to the reassociation of a disjoint union of three
manifolds to the associator of the target category, between its structure isomorphisms. -/
theorem map_ofDiffeo_sumAssoc (Z : TQFT m D) (M N P : ClosedOrientedManifold m) :
    Z.map (Hom.ofDiffeo (sumAssoc M N P) (preserves_sumAssoc M N P) :
        (M.sum N).sum P ⟶ M.sum (N.sum P)) =
      δ Z.toFunctor (M.sum N) P ≫ δ Z.toFunctor M N ▷ Z.obj P ≫
        (α_ (Z.obj M) (Z.obj N) (Z.obj P)).hom ≫ Z.obj M ◁ μ Z.toFunctor N P ≫
          μ Z.toFunctor M (N.sum P) :=
  Functor.Monoidal.map_associator Z.toFunctor M N P

/-- A theory takes the class attached to the diffeomorphism `∅ ⊔ M ≃ M` to the left unitor of
the target category, after its structure isomorphisms. -/
theorem map_ofDiffeo_emptySum (Z : TQFT m D) (M : ClosedOrientedManifold m) :
    Z.map (Hom.ofDiffeo (emptySum M) (preserves_emptySum M) : (empty m).sum M ⟶ M) =
      δ Z.toFunctor (empty m) M ≫ η Z.toFunctor ▷ Z.obj M ≫ (λ_ (Z.obj M)).hom :=
  Functor.Monoidal.map_leftUnitor Z.toFunctor M

/-! ### Duals and finiteness

The cylinder over `M`, read as a bordism from `M.reverse ⊔ M` to the empty manifold and as a
bordism from the empty manifold to `M ⊔ M.reverse`, makes `M.reverse` a dual of `M` in the
bordism category.  A theory carries these two bordisms to a perfect pairing of its values. -/

section Duals

open TensorProduct

variable {k : Type u}

/-- The values of a theory with values in modules over a commutative ring are finitely generated
modules. -/
theorem finite_obj [CommRing k] (Z : TQFT m (ModuleCat.{u} k)) (M : ClosedOrientedManifold m) :
    Module.Finite k (Z.obj M) :=
  letI := Functor.Monoidal.mapExactPairing Z.toFunctor M M.reverse
  ModuleCat.finite_of_exactPairing (Z.obj M) (Z.obj M.reverse)

/-- The value of a theory on the manifold with the opposite orientation is the dual of its value
on the manifold: the value of the theory on the bent cylinder from `M.reverse ⊔ M` to the empty
manifold is a perfect pairing. -/
theorem exists_dualEquiv [CommRing k] (Z : TQFT m (ModuleCat.{u} k))
    (M : ClosedOrientedManifold m) :
    ∃ e : Z.obj M.reverse ≃ₗ[k] Module.Dual k (Z.obj M), ∀ (b : Z.obj M.reverse) (a : Z.obj M),
      e b a = (η Z.toFunctor).hom
        ((Z.map (Hom.mk (cylinder M).bendOut : M.reverse.sum M ⟶ empty m)).hom
          ((μ Z.toFunctor M.reverse M).hom (b ⊗ₜ[k] a))) :=
  letI := Functor.Monoidal.mapExactPairing Z.toFunctor M M.reverse
  ⟨ModuleCat.exactPairingDualEquiv (Z.obj M) (Z.obj M.reverse), fun _ _ => rfl⟩

/-- The values of a theory with values in vector spaces on a manifold and on the manifold with
the opposite orientation have the same dimension. -/
theorem finrank_obj_reverse [Field k] (Z : TQFT m (ModuleCat.{u} k))
    (M : ClosedOrientedManifold m) :
    Module.finrank k (Z.obj M.reverse) = Module.finrank k (Z.obj M) :=
  letI := Functor.Monoidal.mapExactPairing Z.toFunctor M M.reverse
  ModuleCat.finrank_eq_of_exactPairing (Z.obj M) (Z.obj M.reverse)

/-- The value of a theory with values in vector spaces on the closed bordism made of the two
bent cylinders over `M`, joined through the exchange of `M` and `M.reverse`, is the dimension of
its value on `M`. -/
theorem map_bendIn_comp_sumComm_comp_bendOut [Field k] (Z : TQFT m (ModuleCat.{u} k))
    (M : ClosedOrientedManifold m) :
    (η Z.toFunctor).hom
      ((Z.map ((Hom.mk (cylinder M).bendIn : empty m ⟶ M.sum M.reverse) ≫
        (Hom.ofDiffeo (sumComm M M.reverse) (preserves_sumComm M M.reverse) :
          M.sum M.reverse ⟶ M.reverse.sum M) ≫
        (Hom.mk (cylinder M).bendOut : M.reverse.sum M ⟶ empty m))).hom
        ((ε Z.toFunctor).hom (1 : k))) = (Module.finrank k (Z.obj M) : k) := by
  let _ := Functor.Monoidal.mapExactPairing Z.toFunctor M M.reverse
  have h := congrArg (fun f => f.hom (1 : k))
    (Functor.Braided.map_coevaluation_braiding_evaluation Z.toFunctor M M.reverse)
  exact h.trans (ModuleCat.evaluation_braiding_coevaluation_apply (Z.obj M) (Z.obj M.reverse))

end Duals

/-! ### What is not a theory -/

/-- A constant functor at an object which is not isomorphic to the unit object underlies no
theory. -/
theorem toFunctor_ne_const (Z : TQFT m D) (A : D) (hA : IsEmpty (A ≅ 𝟙_ D)) :
    Z.toFunctor ≠ (Functor.const (ClosedOrientedManifold m)).obj A := by
  intro h
  obtain ⟨e⟩ := unit_iso Z
  exact hA.false ((eqToIso (by rw [h]; rfl)).trans e)

/-- A lax symmetric monoidal functor whose comparison maps are not isomorphisms is no theory:
the constant functor at the zero vector space, with the zero maps as its unit and tensor
comparisons, is lax symmetric monoidal, and it is the functor of no theory. -/
theorem exists_laxBraided_forall_toFunctor_ne (m : ℕ) :
    ∃ (F : ClosedOrientedManifold m ⥤ ModuleCat.{0} ℚ) (_ : F.LaxBraided),
      ∀ Z : TQFT m (ModuleCat.{0} ℚ), Z.toFunctor ≠ F := by
  have hz : Limits.IsZero (ModuleCat.of ℚ PUnit : ModuleCat.{0} ℚ) :=
    ModuleCat.isZero_of_subsingleton _
  let _ : MonObj (ModuleCat.of ℚ PUnit : ModuleCat.{0} ℚ) :=
    { one := 0
      mul := 0
      one_mul := hz.eq_of_tgt _ _
      mul_one := hz.eq_of_tgt _ _
      mul_assoc := hz.eq_of_tgt _ _ }
  let _ : IsCommMonObj (ModuleCat.of ℚ PUnit : ModuleCat.{0} ℚ) := ⟨hz.eq_of_tgt _ _⟩
  refine ⟨_, Functor.constLaxBraided (ClosedOrientedManifold m) (ModuleCat.of ℚ PUnit),
    fun Z => toFunctor_ne_const Z _ ⟨fun e => ?_⟩⟩
  have h1 : Subsingleton (𝟙_ (ModuleCat.{0} ℚ) : ModuleCat.{0} ℚ) :=
    ModuleCat.subsingleton_of_isZero (hz.of_iso e.symm)
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

/-- A lax symmetric monoidal functor whose tensor comparisons are not isomorphisms is no theory,
even if its unit comparison is an isomorphism.  In dimension zero, take a manifold to the truth
value of the statement that it bounds, a set with at most one element.  The empty manifold bounds,
and so does the disjoint union of two manifolds that bound.  But two points with opposite signs
bound together, and a single point does not. -/
theorem exists_laxBraided_isIso_ε_forall_isEmpty_iso :
    ∃ (F : ClosedOrientedManifold 0 ⥤ Type) (_ : F.LaxBraided), IsIso (ε F) ∧
      ∀ Z : TQFT 0 Type, IsEmpty (Z.toFunctor ≅ F) := by
  let F : ClosedOrientedManifold 0 ⥤ Type :=
    { obj := fun M => PLift (Nonempty (𝟙_ (ClosedOrientedManifold 0) ⟶ M))
      map := fun f => ↾fun h => ⟨h.down.map (· ≫ f)⟩ }
  have hF : ∀ {X : Type} {M : ClosedOrientedManifold 0} (f g : X ⟶ F.obj M), f = g :=
    fun f g => ConcreteCategory.hom_ext f g fun _ => Subsingleton.elim (α := PLift _) _ _
  let _ : F.LaxBraided :=
    { ε := ↾fun _ => ⟨⟨𝟙 _⟩⟩
      μ := fun M N => ↾fun p => ⟨p.1.down.elim fun f => p.2.down.elim fun g =>
        ⟨(λ_ _).inv ≫ (f ⊗ₘ g)⟩⟩
      μ_natural_left := fun _ _ => hF _ _
      μ_natural_right := fun _ _ => hF _ _
      associativity := fun _ _ _ => hF _ _
      left_unitality := fun _ => hF _ _
      right_unitality := fun _ => hF _ _
      braided := fun _ _ => hF _ _ }
  refine ⟨F, ‹_›, ⟨↾fun _ => PUnit.unit, rfl, hF _ _⟩, fun Z => ⟨fun e => ?_⟩⟩
  obtain ⟨i⟩ := tensor_iso Z point point.reverse
  obtain ⟨⟨f⟩⟩ := e.hom.app point (i.hom (e.inv.app (point.sum point.reverse)
    ⟨⟨(Hom.mk (cylinder point).bendIn : empty 0 ⟶ point.sum point.reverse)⟩⟩)).1
  exact zero_ne_one ((pointParity_tensorUnit.symm.trans (pointParity_eq_of_hom f)).trans
    pointParity_point)

/-- A monoidal functor which does not respect the symmetries is no theory: in dimension zero, no
theory with values in the super lines is isomorphic to the parity of the number of points, which
is a monoidal functor.  The theory would send the exchange of two positive points to the symmetry
of the odd line with itself, which is the sign `-1`. -/
theorem isEmpty_iso_parityFunctor (Z : TQFT 0 KoszulLine) :
    IsEmpty (Z.toFunctor ≅ parityFunctor) := by
  refine ⟨fun e => ?_⟩
  -- the theory sends every endomorphism to the sign `1`
  have h0 : ∀ {M : ClosedOrientedManifold 0} (f : M ⟶ M), (Z.map f).sign = 1 := fun {M} f => by
    have h := congrArg KoszulLine.Hom.sign (e.hom.naturality f)
    rw [KoszulLine.comp_sign, KoszulLine.comp_sign, parityFunctor_map_sign, mul_one] at h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  have hp : (Z.obj point).parity = 1 :=
    (congrArg KoszulLine.parity (e.hom.app point).eq).trans pointParity_point
  have h := congrArg KoszulLine.Hom.sign (Z.toFunctorBraided.braided point point)
  rw [KoszulLine.comp_sign, KoszulLine.comp_sign, KoszulLine.braiding_hom_sign, h0, hp,
    KoszulLine.koszul_one_one, mul_one] at h
  exact absurd (mul_right_cancel ((one_mul _).trans h)) (by decide : (1 : ℤˣ) ≠ -1)

/-! ### The link with symmetric monoidal functors

A theory is a symmetric monoidal functor, in the sense of the class
`CategoryTheory.Functor.Braided`, and every such functor is a theory: the comparison maps in the
other direction, which that class carries as data, are the inverses of `ε` and `μ`. -/

/-- The comparison `Z ∅ ⟶ 𝟙` of a theory is a two-sided inverse of its unit comparison. -/
theorem ε_comp_η (Z : TQFT m D) :
    ε Z.toFunctor ≫ η Z.toFunctor = 𝟙 (𝟙_ D) ∧
      η Z.toFunctor ≫ ε Z.toFunctor = 𝟙 (Z.obj (empty m)) :=
  ⟨Functor.Monoidal.ε_η Z.toFunctor, Functor.Monoidal.η_ε Z.toFunctor⟩

/-- The comparison `Z (M ⊔ N) ⟶ Z M ⊗ Z N` of a theory is a two-sided inverse of its tensor
comparison. -/
theorem μ_comp_δ (Z : TQFT m D) (M N : ClosedOrientedManifold m) :
    μ Z.toFunctor M N ≫ δ Z.toFunctor M N = 𝟙 (Z.obj M ⊗ Z.obj N) ∧
      δ Z.toFunctor M N ≫ μ Z.toFunctor M N = 𝟙 (Z.obj (M.sum N)) :=
  ⟨Functor.Monoidal.μ_δ Z.toFunctor M N, Functor.Monoidal.δ_μ Z.toFunctor M N⟩

/-- The source's case: a symmetric monoidal functor from the bordism category to the category of
vector spaces over a field is a theory. -/
theorem exists_toFunctor_eq {k : Type u} [Field k]
    (F : ClosedOrientedManifold m ⥤ ModuleCat.{u} k) [F.Braided] :
    ∃ Z : TQFT m (ModuleCat.{u} k), Z.toFunctor = F :=
  ⟨⟨F⟩, rfl⟩

/-- The theory of the symmetric monoidal functor of a theory is the theory itself. -/
theorem ofBraided_toFunctorBraided (Z : TQFT m D) :
    TQFT.ofBraided Z.toFunctor Z.toFunctorBraided = Z :=
  rfl

/-- The symmetric monoidal structure of the functor of the theory of a symmetric monoidal
functor is the structure the functor came with. -/
theorem toFunctorBraided_ofBraided (F : ClosedOrientedManifold m ⥤ D) (h : F.Braided) :
    (TQFT.ofBraided F h).toFunctorBraided = h :=
  TQFT.toFunctorBraided_ofBraided F h

/-- The theories are the symmetric monoidal functors: taking the functor of a theory with its
symmetric monoidal structure is a bijection from the theories with values in `D` to the functors
from the bordism category to `D` with a symmetric monoidal structure. -/
theorem bijective_toFunctorBraided :
    Function.Bijective fun Z : TQFT m D =>
      (⟨Z.toFunctor, Z.toFunctorBraided⟩ : Σ F : ClosedOrientedManifold m ⥤ D, F.Braided) :=
  Function.bijective_iff_has_inverse.2 ⟨fun p => TQFT.ofBraided p.1 p.2,
    fun Z => ofBraided_toFunctorBraided Z,
    fun p => congrArg (Sigma.mk p.1) (toFunctorBraided_ofBraided p.1 p.2)⟩

/-! ### Morphisms of theories -/

/-- A morphism of theories is a natural transformation which is compatible with the unit. -/
theorem hom_unit {Z Z' : TQFT m D} (f : Z ⟶ Z') :
    ε Z.toFunctor ≫ f.hom.hom.app (empty m) = ε Z'.toFunctor :=
  f.hom.isMonoidal.unit

/-- A morphism of theories is compatible with the disjoint union of manifolds. -/
theorem hom_tensor {Z Z' : TQFT m D} (f : Z ⟶ Z') (M N : ClosedOrientedManifold m) :
    μ Z.toFunctor M N ≫ f.hom.hom.app (M.sum N) =
      (f.hom.hom.app M ⊗ₘ f.hom.hom.app N) ≫ μ Z'.toFunctor M N :=
  f.hom.isMonoidal.tensor M N

/-- A morphism of theories is natural with respect to classes of bordisms. -/
theorem hom_naturality {Z Z' : TQFT m D} (f : Z ⟶ Z') {M N : ClosedOrientedManifold m}
    (W : BordismB M N) :
    Z.map (Hom.mk W : M ⟶ N) ≫ f.hom.hom.app N = f.hom.hom.app M ≫ Z'.map (Hom.mk W : M ⟶ N) :=
  f.hom.hom.naturality _

/-- Two morphisms of theories with the same components are equal. -/
theorem hom_ext {Z Z' : TQFT m D} (f g : Z ⟶ Z')
    (h : ∀ M, f.hom.hom.app M = g.hom.hom.app M) : f = g :=
  InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext h)))

/-- A morphism of theories is determined by its components at the connected manifolds. -/
theorem hom_ext_of_connected {Z Z' : TQFT m D} (f g : Z ⟶ Z')
    (h : ∀ C : ClosedOrientedManifold m, ConnectedSpace C.carrier →
      f.hom.hom.app C = g.hom.hom.app C) : f = g := by
  have aux : ∀ (τ σ : Z.toFunctor ⟶ Z'.toFunctor) {M N : ClosedOrientedManifold m}
      (e : M ≅ N), τ.app M = σ.app M → τ.app N = σ.app N := by
    intro τ σ M N e hM
    have h1 : τ.app N ≫ Z'.map e.inv = σ.app N ≫ Z'.map e.inv := by
      rw [← τ.naturality e.inv, ← σ.naturality e.inv, hM]
    exact (cancel_mono (Z'.map e.inv)).1 h1
  refine hom_ext f g fun M => ?_
  refine induction_on_components (P := fun M => f.hom.hom.app M = g.hom.hom.app M)
    (fun M N φ hφ hM => aux f.hom.hom g.hom.hom (isoOfDiffeo φ hφ) hM) ?_
    (fun C N hC hN => ?_) M
  · exact (cancel_epi (ε Z.toFunctor)).1 ((hom_unit f).trans (hom_unit g).symm)
  · have h1 : μ Z.toFunctor C N ≫ f.hom.hom.app (C.sum N) =
        μ Z.toFunctor C N ≫ g.hom.hom.app (C.sum N) :=
      (hom_tensor f C N).trans
        ((congrArg₂ (fun a b => (a ⊗ₘ b) ≫ μ Z'.toFunctor C N) (h C hC) hN).trans
          (hom_tensor g C N).symm)
    exact (cancel_epi (μ Z.toFunctor C N)).1 h1

/-- Every monoidal natural transformation between the functors of two theories is a morphism of
theories. -/
theorem exists_hom_of_isMonoidal {Z Z' : TQFT m D} (τ : Z.toFunctor ⟶ Z'.toFunctor)
    (hτ : NatTrans.IsMonoidal τ) : ∃ f : Z ⟶ Z', f.hom.hom = τ :=
  ⟨InducedCategory.homMk ⟨τ, hτ⟩, rfl⟩

/-- Every morphism of the trivial theory has the identity as its component at the empty
manifold. -/
theorem hom_trivial_app_empty (f : trivial m D ⟶ trivial m D) :
    f.hom.hom.app (empty m) = 𝟙 (𝟙_ D) :=
  (Category.id_comp _).symm.trans (hom_unit f)

/-- The doubling maps of the ground field form a natural transformation of the trivial theory of
rational vector spaces, which is not a morphism of theories: it is not monoidal. -/
theorem not_exists_hom_trivial_two_smul (m : ℕ) :
    ¬ ∃ f : trivial m (ModuleCat.{0} ℚ) ⟶ trivial m (ModuleCat.{0} ℚ),
      ∀ M, (f.hom.hom.app M).hom = (2 : ℚ) • LinearMap.id := by
  rintro ⟨f, hf⟩
  have h1 : (f.hom.hom.app (empty m)).hom (1 : ℚ) = (1 : ℚ) :=
    congrArg (fun φ => φ.hom (1 : ℚ)) (hom_trivial_app_empty f)
  have h2 : (f.hom.hom.app (empty m)).hom (1 : ℚ) = (2 : ℚ) • (1 : ℚ) :=
    congrArg (fun φ => φ (1 : ℚ)) (hf (empty m))
  have h3 : (1 : ℚ) = (2 : ℚ) • (1 : ℚ) := h1.symm.trans h2
  norm_num at h3

/-- Every morphism of theories is an isomorphism: theories form a groupoid. -/
theorem isIso_hom {Z Z' : TQFT m D} (f : Z ⟶ Z') : IsIso f := by
  have := LaxMonoidalFunctor.isIso_of_rightRigid f.hom
  exact ⟨⟨InducedCategory.homMk (inv f.hom), InducedCategory.hom_ext (IsIso.hom_inv_id f.hom),
    InducedCategory.hom_ext (IsIso.inv_hom_id f.hom)⟩⟩

/-- Every component of a morphism of theories is an isomorphism. -/
theorem isIso_hom_app {Z Z' : TQFT m D} (f : Z ⟶ Z') (M : ClosedOrientedManifold m) :
    IsIso (f.hom.hom.app M) :=
  haveI : NatTrans.IsMonoidal (F₁ := Z.toFunctor) (F₂ := Z'.toFunctor) f.hom.hom :=
    f.hom.isMonoidal
  NatTrans.IsMonoidal.isIso_app_of_exactPairing (F := Z.toFunctor) (G := Z'.toFunctor) f.hom.hom
    M M.reverse

/-! ### A morphism which is not an identity: renaming the colours -/

section Rename

variable (k : Type u) [CommRing k] {κ : Type} [Finite κ]

/-- Renaming the colours of the colourings of a space by a permutation of the colours. -/
def renameEquiv (σ : Equiv.Perm κ) (T : Type*) [TopologicalSpace T] :
    LocallyConstant T κ ≃ LocallyConstant T κ where
  toFun c := c.map σ
  invFun c := c.map σ.symm
  left_inv c := by ext x; simp
  right_inv c := by ext x; simp

/-- Renaming the colours commutes with the map which the colouring theory attaches to a
bordism. -/
theorem funLeft_renameEquiv_comp_colourMap (σ : Equiv.Perm κ) {M N : ClosedOrientedManifold m}
    (W : BordismB M N) :
    LinearMap.funLeft k k (renameEquiv σ N.carrier) ∘ₗ Colouring.colourMap k κ W =
      Colouring.colourMap k κ W ∘ₗ LinearMap.funLeft k k (renameEquiv σ M.carrier) := by
  unfold Colouring.colourMap
  rw [← LinearMap.spanMap_comp_right, ← LinearMap.spanMap_comp_left]
  exact LinearMap.spanMap_congr (renameEquiv σ W.carrier).symm
    (fun c => by ext x; simp [renameEquiv]) (fun c => by ext x; simp [renameEquiv])

/-- The natural transformation of the functor of the colouring theory which renames the colours
by a permutation `σ`: a function `f` on the colourings of `M` goes to the function
`ψ ↦ f (σ ∘ ψ)`. -/
def renameNatTrans (σ : Equiv.Perm κ) (m : ℕ) :
    (colouringTQFT k κ m).toFunctor ⟶ (colouringTQFT k κ m).toFunctor where
  app M := ModuleCat.ofHom (LinearMap.funLeft k k (renameEquiv σ M.carrier))
  naturality {M N} f := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    exact ModuleCat.hom_ext (funLeft_renameEquiv_comp_colourMap k σ W)

/-- Renaming the colours is a monoidal natural transformation. -/
theorem isMonoidal_renameNatTrans (σ : Equiv.Perm κ) (m : ℕ) :
    NatTrans.IsMonoidal (renameNatTrans k σ m) where
  unit := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  tensor _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Renaming the colours by a permutation `σ`, a morphism from the colouring theory to
itself. -/
noncomputable def rename (σ : Equiv.Perm κ) (m : ℕ) :
    colouringTQFT k κ m ⟶ colouringTQFT k κ m :=
  InducedCategory.homMk ⟨renameNatTrans k σ m, isMonoidal_renameNatTrans k σ m⟩

/-- The components of the renaming of the colours: a function `f` on the colourings of `M` goes
to the function `ψ ↦ f (σ ∘ ψ)`. -/
theorem rename_app_apply (σ : Equiv.Perm κ) (M : ClosedOrientedManifold m)
    (f : LocallyConstant M.carrier κ → k) (ψ : LocallyConstant M.carrier κ) :
    ((rename k σ m).hom.hom.app M).hom f ψ = f (ψ.map σ) :=
  rfl

/-- The renaming by the identity permutation is the identity morphism of the colouring
theory. -/
theorem rename_one (m : ℕ) : rename k (1 : Equiv.Perm κ) m = 𝟙 (colouringTQFT k κ m) :=
  hom_ext _ _ fun _ => rfl

/-- The composite of two renamings is the renaming by the product of the permutations. -/
theorem rename_comp_rename (σ τ : Equiv.Perm κ) (m : ℕ) :
    rename k σ m ≫ rename k τ m = rename k (σ * τ) m :=
  hom_ext _ _ fun _ => rfl

/-- Exchanging the two colours is a morphism of the colouring theory with two colours which is
not an identity: on the point it exchanges the values of a function at the two colourings. -/
theorem rename_swap_ne_id :
    rename ℚ (Equiv.swap (0 : Fin 2) 1) 0 ≠ 𝟙 (colouringTQFT ℚ (Fin 2) 0) := by
  intro h
  classical
  let f : LocallyConstant point.carrier (Fin 2) → ℚ := fun ψ =>
    if ψ (0 : EuclideanSpace ℝ (Fin 0)) = 0 then 1 else 0
  have h1 : ((rename ℚ (Equiv.swap (0 : Fin 2) 1) 0).hom.hom.app point).hom f
      (LocallyConstant.const point.carrier 1) = f (LocallyConstant.const point.carrier 1) :=
    congrArg (fun g : colouringTQFT ℚ (Fin 2) 0 ⟶ colouringTQFT ℚ (Fin 2) 0 =>
      (g.hom.hom.app point).hom f (LocallyConstant.const point.carrier 1)) h
  have h2 : f ((LocallyConstant.const point.carrier (1 : Fin 2)).map (Equiv.swap (0 : Fin 2) 1)) =
      1 := if_pos (Equiv.swap_apply_right (0 : Fin 2) 1)
  have h3 : f (LocallyConstant.const point.carrier (1 : Fin 2)) = 0 :=
    if_neg (by change (1 : Fin 2) ≠ 0; decide)
  rw [rename_app_apply, h2, h3] at h1
  exact one_ne_zero h1

end Rename

/-! ### The tensor product of theories

Two theories, and two morphisms of theories, can be multiplied pointwise: the tensor product of
symmetric monoidal functors and of monoidal natural transformations.  The trivial theory is a
unit for it, up to isomorphism. -/

section TensorProduct

/-- The tensor product of two theories: its value on a manifold is the tensor product of their
values, and its value on a class of bordisms is the tensor product of their values. -/
noncomputable def tensorProduct (Z Z' : TQFT m D) : TQFT m D :=
  .ofBraided (Functor.prod' Z.toFunctor Z'.toFunctor ⋙ tensor D)
    (Functor.prod'TensorBraided Z.toFunctor Z'.toFunctor)

/-- The value of the tensor product of two theories on a manifold is the tensor product of their
values. -/
theorem tensorProduct_obj (Z Z' : TQFT m D) (M : ClosedOrientedManifold m) :
    (tensorProduct Z Z').obj M = Z.obj M ⊗ Z'.obj M :=
  rfl

/-- The value of the tensor product of two theories on a class of bordisms is the tensor product
of their values. -/
theorem tensorProduct_map (Z Z' : TQFT m D) {M N : ClosedOrientedManifold m} (f : M ⟶ N) :
    (tensorProduct Z Z').map f = Z.map f ⊗ₘ Z'.map f :=
  rfl

/-- The unit comparison of the tensor product of two theories is the tensor product of their
unit comparisons, after the unitor `𝟙 ≅ 𝟙 ⊗ 𝟙` of the target. -/
theorem tensorProduct_ε (Z Z' : TQFT m D) :
    ε (tensorProduct Z Z').toFunctor = (λ_ (𝟙_ D)).inv ≫ (ε Z.toFunctor ⊗ₘ ε Z'.toFunctor) := by
  change ε (Functor.prod' Z.toFunctor Z'.toFunctor ⋙ tensor D) = _
  rw [Functor.LaxMonoidal.comp_ε, tensor_ε, tensor_map, Functor.prod'_ε_fst,
    Functor.prod'_ε_snd]

/-- The tensor comparison of the tensor product of two theories: the interchange of the two
middle factors of `(Z M ⊗ Z' M) ⊗ (Z N ⊗ Z' N)`, which uses the symmetry of the target, followed
by the tensor product of the tensor comparisons of the two theories. -/
theorem tensorProduct_μ (Z Z' : TQFT m D) (M N : ClosedOrientedManifold m) :
    μ (tensorProduct Z Z').toFunctor M N =
      tensorμ (Z.obj M) (Z'.obj M) (Z.obj N) (Z'.obj N) ≫
        (μ Z.toFunctor M N ⊗ₘ μ Z'.toFunctor M N) := by
  change μ (Functor.prod' Z.toFunctor Z'.toFunctor ⋙ tensor D) M N = _
  rw [Functor.LaxMonoidal.comp_μ, tensor_μ, tensor_map, Functor.prod'_μ_fst,
    Functor.prod'_μ_snd]
  rfl

/-- The invariants of a closed bordism multiply: if two theories with values in modules take a
closed bordism to the multiplications by `c` and by `c'`, then their tensor product takes it to
the multiplication by `c * c'`. -/
theorem tensorProduct_map_mk_closed {k : Type u} [CommRing k] (Z Z' : TQFT m (ModuleCat.{u} k))
    (X : BordismB (empty m) (empty m)) (c c' : k)
    (hc : ∀ v : Z.obj (empty m), (Z.map (Hom.mk X : empty m ⟶ empty m)).hom v = c • v)
    (hc' : ∀ v : Z'.obj (empty m), (Z'.map (Hom.mk X : empty m ⟶ empty m)).hom v = c' • v)
    (t : (tensorProduct Z Z').obj (empty m)) :
    ((tensorProduct Z Z').map (Hom.mk X : empty m ⟶ empty m)).hom t = (c * c') • t := by
  revert t
  change ∀ t : TensorProduct k (Z.obj (empty m)) (Z'.obj (empty m)),
    (Z.map (Hom.mk X : empty m ⟶ empty m) ⊗ₘ Z'.map (Hom.mk X : empty m ⟶ empty m)).hom t =
      (c * c') • t
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul v w =>
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, hc, hc', TensorProduct.smul_tmul_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- The tensor product of the colouring theories with the sets of colours `κ` and `κ'` takes the
sphere to the multiplication by the product of the numbers of colours. -/
theorem tensorProduct_colouringTQFT_map_mk_sphere (k : Type u) [CommRing k] (κ κ' : Type)
    [Finite κ] [Finite κ']
    (t : (tensorProduct (colouringTQFT k κ m) (colouringTQFT k κ' m)).obj (empty m)) :
    ((tensorProduct (colouringTQFT k κ m) (colouringTQFT k κ' m)).map
        (Hom.mk (sphere m) : empty m ⟶ empty m)).hom t =
      ((Nat.card κ : k) * (Nat.card κ' : k)) • t :=
  tensorProduct_map_mk_closed _ _ (sphere m) _ _ (colouringTQFT_map_mk_sphere k κ)
    (colouringTQFT_map_mk_sphere k κ') t

/-- Over a field, the dimension of the value of the tensor product of two theories on a manifold
is the product of the dimensions of their values. -/
theorem finrank_tensorProduct_obj {k : Type u} [Field k] (Z Z' : TQFT m (ModuleCat.{u} k))
    (M : ClosedOrientedManifold m) :
    Module.finrank k ((tensorProduct Z Z').obj M) =
      Module.finrank k (Z.obj M) * Module.finrank k (Z'.obj M) :=
  Module.finrank_tensorProduct

/-- The tensor product of two morphisms of theories: the tensor products of their components
are the components of a morphism between the tensor products of the theories. -/
theorem exists_hom_tensorProduct {Z₁ Z₂ Z₁' Z₂' : TQFT m D} (f : Z₁ ⟶ Z₂) (g : Z₁' ⟶ Z₂') :
    ∃ h : tensorProduct Z₁ Z₁' ⟶ tensorProduct Z₂ Z₂',
      ∀ M, h.hom.hom.app M = f.hom.hom.app M ⊗ₘ g.hom.hom.app M := by
  let α : Z₁.toFunctor ⟶ Z₂.toFunctor := f.hom.hom
  let β : Z₁'.toFunctor ⟶ Z₂'.toFunctor := g.hom.hom
  have hα : NatTrans.IsMonoidal α := f.hom.isMonoidal
  have hβ : NatTrans.IsMonoidal β := g.hom.isMonoidal
  have h : NatTrans.IsMonoidal (Functor.whiskerRight (NatTrans.prod' α β) (tensor D)) :=
    inferInstance
  exact ⟨InducedCategory.homMk ⟨_, h⟩, fun _ => rfl⟩

/-- The right unitors of the target form a natural transformation from the functor of the tensor
product of a theory `Z` with the trivial theory to the functor of `Z`. -/
def tensorProductTrivialNatTrans (Z : TQFT m D) :
    (tensorProduct Z (trivial m D)).toFunctor ⟶ Z.toFunctor where
  app M := (ρ_ (Z.obj M)).hom
  naturality {M N} f := by
    change (Z.map f ⊗ₘ 𝟙 (𝟙_ D)) ≫ (ρ_ (Z.obj N)).hom = (ρ_ (Z.obj M)).hom ≫ Z.map f
    rw [tensorHom_id, rightUnitor_naturality]

/-- The right unitors are a monoidal natural transformation from the tensor product of a theory
with the trivial theory to the theory. -/
theorem isMonoidal_tensorProductTrivialNatTrans (Z : TQFT m D) :
    NatTrans.IsMonoidal (tensorProductTrivialNatTrans Z) where
  unit := (congrArg (fun e => e ≫ (ρ_ (Z.obj (empty m))).hom)
    (tensorProduct_ε Z (trivial m D))).trans
      (leftUnitor_inv_comp_tensorHom_id_comp_rightUnitor (ε Z.toFunctor))
  tensor M N := (congrArg (fun e => e ≫ (ρ_ (Z.obj (M.sum N))).hom)
    (tensorProduct_μ Z (trivial m D) M N)).trans
      (tensorμ_comp_tensorHom_leftUnitor_comp_rightUnitor (μ Z.toFunctor M N))

/-- The trivial theory is a unit for the tensor product of theories: the tensor product of a
theory `Z` with the trivial theory is isomorphic to `Z`, by a morphism of theories whose
components are the right unitors of the target. -/
theorem exists_tensorProduct_trivial_iso (Z : TQFT m D) :
    ∃ e : tensorProduct Z (trivial m D) ≅ Z, ∀ M, e.hom.hom.hom.app M = (ρ_ (Z.obj M)).hom := by
  let f : tensorProduct Z (trivial m D) ⟶ Z := InducedCategory.homMk
    ⟨tensorProductTrivialNatTrans Z, isMonoidal_tensorProductTrivialNatTrans Z⟩
  have := isIso_hom f
  exact ⟨asIso f, fun _ => rfl⟩

end TensorProduct

end BordismB.TQFTSanity
