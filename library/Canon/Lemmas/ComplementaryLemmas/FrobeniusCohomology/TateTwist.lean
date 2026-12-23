import Canon.AlgebraicGeometry.Perverse.Weight
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # The formalism of Tate twists

The smallest `ℓ`-adic cohomology formalism in which not every object is zero: `D(X)` has the
objects `0` and `Q_ℓ(n)`, `n ∈ ℤ`, on every scheme `X`, and every `L`-scheme has the cohomology of
the point `Spec L`. -/

universe u v

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace ComplementaryLemmas.TateTwist

/-- The objects of `D(X)`: `0` and the Tate twists `Q_ℓ(n)`, with
`Q_ℓ(a) ⊗ Q_ℓ(b) = Q_ℓ(a + b)`. -/
abbrev Coefficient : Type := WithZero (Multiplicative ℤ)

/-- `Q_ℓ(n)`. -/
def twist (n : ℤ) : Coefficient := ((Multiplicative.ofAdd n : Multiplicative ℤ) : Coefficient)

/-- The pullback–tensor formalism `D(X) = {0} ∪ {Q_ℓ(n)}` with only identity morphisms, and
`f^*Q_ℓ(n) = Q_ℓ(n)`. -/
def formalism : PullbackTensorFormalism.{0, 0} Scheme.{u} where
  sheaves := LocallyDiscrete.mkPseudofunctor
    (fun _ ↦ Cat.of (Discrete Coefficient))
    (fun _ ↦ (Discrete.monoidalFunctor (MonoidHom.id Coefficient)).toCatHom)
    (fun _ ↦ Cat.Hom.isoMk (Discrete.natIso fun _ ↦ Iso.refl _))
    (fun _ _ ↦ Cat.Hom.isoMk (Discrete.natIso fun _ ↦ Iso.refl _))
    (by intros; ext; rfl)
    (by intros; ext; rfl)
    (by intros; ext; rfl)
  monoidal := fun _ ↦ Discrete.monoidal Coefficient
  inverseImageMonoidal := fun _ ↦ Discrete.monoidalFunctorMonoidal (MonoidHom.id Coefficient)

/-- There is at most one morphism between two objects of `D(X)`. -/
theorem hom_ext {X : Scheme.{u}} {K K' : formalism.Fiber X} (f g : K ⟶ K') : f = g :=
  have h {a b : Discrete Coefficient} (f g : a ⟶ b) : f = g := Subsingleton.elim f g
  h (a := K) (b := K') f g

/-- The tensor product of `D(X)` is symmetric. -/
@[instance_reducible]
def symmetric {X : Scheme.{u}} : SymmetricCategory (formalism.Fiber X) :=
  letI : BraidedCategory (formalism.Fiber X) := instBraidedCategoryDiscrete Coefficient
  { symmetry := fun _ _ ↦ hom_ext _ _ }

/-- All schemes have the same category of coefficients, and `f^*` is the identity. -/
def extension {X Y : Scheme.{u}} : formalism.Fiber X ⥤ formalism.Fiber Y := 𝟭 (Discrete Coefficient)

/-- The identity is left adjoint to `f^*`. -/
def extensionAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y) :
    extension ⊣ formalism.inverseImage f where
  unit := Discrete.natTrans fun _ ↦ 𝟙 _
  counit := Discrete.natTrans fun _ ↦ 𝟙 _
  left_triangle_components _ := hom_ext _ _
  right_triangle_components _ := hom_ext _ _

/-- All morphisms of coefficients are isomorphisms. -/
theorem isIso_unit {X Y : Scheme.{u}} (f : X ⟶ Y) : IsIso (extensionAdjunction f).unit :=
  have (K : formalism.Fiber X) : IsIso ((extensionAdjunction f).unit.app K) :=
    ⟨(𝟙 K : K ⟶ K), hom_ext _ _, hom_ext _ _⟩
  NatIso.isIso_of_isIso_app _

variable (k : Type u) [Field k] [Fintype k] (E : Type v) [Field E] [CharZero E] [IsAlgClosed E]

/-- The scalar by which the geometric Frobenius `F_{q^d}` acts on `Q_ℓ(n)`: `(q^d)^{-n}`. -/
noncomputable def scalar (d : ℕ) (K : Coefficient) : Eˣ :=
  Units.mk0 (Fintype.card k : E) (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ^
    (-(Multiplicative.toAdd (K.recZeroCoe 1 id) * d))

/-- `H^i(Spec F_{q^d} ⊗ k̄, K)`: a line for `i = 0` and `K = Q_ℓ(n)`, and zero otherwise. -/
noncomputable def stalk (d : ℕ+) (K : Coefficient) (i : ℤ) : FrobeniusModule k E where
  V := Fin (if i = 0 ∧ K ≠ 0 then 1 else 0) → E
  degree := d
  frobenius := LinearEquiv.smulOfUnit (scalar k E d K)

/-- Equal coefficients have the same cohomology. -/
noncomputable def stalkIso (d : ℕ+) {K K' : Coefficient} (h : K = K') (i : ℤ) :
    (stalk k E d K i).Iso (stalk k E d K' i) :=
  h ▸ ⟨rfl, LinearEquiv.refl E _, fun _ ↦ rfl⟩

/-- `stalkIso` respects composition. -/
theorem stalkIso_trans_apply (d : ℕ+) {K K' K'' : Coefficient} (h : K = K') (h' : K' = K'')
    (i : ℤ) (v : (stalk k E d K i).V) :
    (stalkIso k E d (h.trans h') i).toLinearEquiv v =
      (stalkIso k E d h' i).toLinearEquiv ((stalkIso k E d h i).toLinearEquiv v) := by
  subst h h'
  rfl

/-- A sheaf `K` has no cohomology at a point outside degree `0`. -/
theorem subsingleton_stalk (d : ℕ+) {K : Coefficient} {i : ℤ} (h : ¬ (i = 0 ∧ K ≠ 0)) :
    Subsingleton (stalk k E d K i).V := by
  change Subsingleton (Fin (if i = 0 ∧ K ≠ 0 then 1 else 0) → E)
  rw [if_neg h]
  infer_instance

/-- The stalk of `Q_ℓ(n)` is not zero. -/
theorem nontrivial_stalk (d : ℕ+) (n : ℤ) : Nontrivial (stalk k E d (twist n) 0).V := by
  change Nontrivial (Fin (if (0 : ℤ) = 0 ∧ twist n ≠ 0 then 1 else 0) → E)
  rw [if_pos ⟨rfl, WithZero.coe_ne_zero⟩]
  infer_instance

/-- `K` in degree `i = 0`, and `0` in the other degrees. -/
def truncate (K : Coefficient) (i : ℤ) : Coefficient := if i = 0 then K else 0

/-- The stalk of `truncate K i` in degree `0` is that of `K` in degree `i`. -/
theorem nonempty_stalkIso_truncate (d : ℕ+) (K : Coefficient) (i : ℤ) :
    Nonempty ((stalk k E d (truncate K i) 0).Iso (stalk k E d K i)) := by
  by_cases h : i = 0
  · subst h
    exact ⟨stalkIso k E d (if_pos rfl) 0⟩
  · have h₁ : Subsingleton (stalk k E d (truncate K i) 0).V :=
      subsingleton_stalk k E d fun h' ↦ h'.2 (if_neg h)
    have h₂ : Subsingleton (stalk k E d K i).V := subsingleton_stalk k E d fun h' ↦ h h'.1
    exact ⟨rfl, 0, fun _ ↦ Subsingleton.elim _ _⟩

omit [IsAlgClosed E] in
/-- `((q^d)^{-n})^m = (q^{dm})^{-n}`. -/
theorem scalar_pow (d m : ℕ) (K : Coefficient) :
    scalar k E d K ^ m = scalar k E (d * m) K := by
  rw [scalar, scalar, ← zpow_natCast, ← zpow_mul]
  push_cast
  ring_nf

/-- The `m`-th power of the Frobenius of `stalk` multiplies by `(q^{dm})^{-n}`. -/
theorem frobenius_pow_apply (d : ℕ+) (K : Coefficient) (i : ℤ) (m : ℕ)
    (v : (stalk k E d K i).V) :
    ((stalk k E d K i).frobenius ^ m) v = (scalar k E (d * m) K : E) • v := by
  rw [← scalar_pow]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, pow_succ', Units.val_mul, mul_smul]
    rfl

/-- The cohomology of Tate twists: every `L`-scheme has the cohomology of `Spec L`. -/
noncomputable def cohomology : FrobeniusCohomology.{0, 0} k E where
  formalism := formalism
  cohomology L _ _ _ _ _ K i :=
    stalk k E ⟨Module.finrank k L, Module.finrank_pos⟩ (Discrete.as K) i
  degree_cohomology _ _ _ _ _ _ _ _ := rfl
  cohomology_baseChange L L' _ _ _ _ _ _ _ _ _ _ K i :=
    ⟨⟨Module.finrank L L', Module.finrank_pos⟩,
      ⟨{ degree_eq := PNat.eq (Module.finrank_mul_finrank k L L').symm
         toLinearEquiv := LinearEquiv.refl E _
         map_frobenius := fun v ↦ by
           refine Eq.trans ?_ (frobenius_pow_apply k E ⟨Module.finrank k L, Module.finrank_pos⟩
             (Discrete.as K) i (Module.finrank L L') v).symm
           rw [PNat.mk_coe, Module.finrank_mul_finrank]
           rfl }⟩⟩
  cohomology_iso _ _ _ _ _ _ _ _ _ _ _ _ φ i :=
    ⟨stalkIso k E _ (Discrete.eq_of_hom φ.hom).symm i⟩

end ComplementaryLemmas.TateTwist
