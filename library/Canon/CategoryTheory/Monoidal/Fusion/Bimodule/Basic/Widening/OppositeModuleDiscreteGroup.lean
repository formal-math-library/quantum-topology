import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

universe u

namespace CategoryTheory.BimoduleBasicOppositeWidening

open MonoidalCategory Opposite MonoidalOpposite MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction

variable {G : Type u} [Group G]

omit [Group G] in
/-- Two parallel morphisms of `(Cᵒᵖ)ᴹᵒᵖ`, for `C` the discrete monoidal category of a group, are
equal: the hom-sets of a discrete category have at most one element.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
theorem hom_ext_mopOp {a b : (Discrete G)ᵒᵖᴹᵒᵖ} (f g : a ⟶ b) : f = g :=
  Quiver.Hom.unmop_inj (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- In the discrete monoidal category of a group, `g⁻¹` is a left dual of `g`: evaluation
`g ⊗ g⁻¹ ⟶ 𝟙` and coevaluation `𝟙 ⟶ g⁻¹ ⊗ g` are the identities `g * g⁻¹ = 1 = g⁻¹ * g`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def exactPairingInv (X : Discrete G) : ExactPairing (⟨X.as⁻¹⟩ : Discrete G) X where
  coevaluation' := Discrete.eqToHom (inv_mul_cancel X.as).symm
  evaluation' := Discrete.eqToHom (mul_inv_cancel X.as)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- The left dual of `g` in the discrete monoidal category of a group is `g⁻¹`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
scoped instance hasLeftDualInv (X : Discrete G) : HasLeftDual X where
  leftDual := ⟨X.as⁻¹⟩
  exact := exactPairingInv X

/-- The discrete monoidal category of a group is left rigid.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
scoped instance leftRigid : LeftRigidCategory (Discrete G) where
  leftDual X := hasLeftDualInv X

/-- An isomorphism `mop (op a) ≅ mop (op b)` in `(Cᵒᵖ)ᴹᵒᵖ` for objects `a, b` of the discrete
monoidal category of a group with the same underlying element.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
def isoMopOp (a b : Discrete G) (h : a.as = b.as) :
    (mop (op a) : (Discrete G)ᵒᵖᴹᵒᵖ) ≅ mop (op b) where
  hom := (Discrete.eqToHom h.symm).op.mop
  inv := (Discrete.eqToHom h).op.mop
  hom_inv_id := hom_ext_mopOp _ _
  inv_hom_id := hom_ext_mopOp _ _

/-- The left dual functor `g ↦ mop (op g⁻¹)` of the discrete monoidal category of a group is
monoidal: the inverse of a product is `(g * h)⁻¹ = h⁻¹ * g⁻¹`, and `1⁻¹ = 1`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
scoped instance leftDualFunctorMonoidal : (leftDualFunctor (Discrete G)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMopOp (𝟙_ (Discrete G)) ⟨(1 : G)⁻¹⟩ inv_one.symm
      μIso X Y := isoMopOp ⟨Y.as⁻¹ * X.as⁻¹⟩ ⟨(X.as * Y.as)⁻¹⟩ (mul_inv_rev X.as Y.as).symm
      μIso_hom_natural_left _ _ := hom_ext_mopOp _ _
      μIso_hom_natural_right _ _ := hom_ext_mopOp _ _
      associativity _ _ _ := hom_ext_mopOp _ _
      left_unitality _ := hom_ext_mopOp _ _
      right_unitality _ := hom_ext_mopOp _ _ }

/-- The tensorator of the left dual functor is the canonical `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX`: the pin that
the module's `leftActionOnOpposite` asks.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
theorem leftDual_μ (X Y : Discrete G) :
    Functor.LaxMonoidal.μ (leftDualFunctor (Discrete G)) X Y =
      (leftDualTensorIso X Y).hom.op.mop :=
  hom_ext_mopOp _ _

/-- The opposite module category `Gᵒᵖ` of the regular right module `G` over the discrete
monoidal category of the group `G`, built by the module's `leftActionOnOpposite`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.
Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def oppositeRegular : MonoidalLeftAction (Discrete G) (Discrete G)ᵒᵖ :=
  MonoidalCategory.MonoidalRightAction.leftActionOnOpposite (Discrete G) (Discrete G) leftDual_μ

/-- On `Gᵒᵖ` the left action is `g ⊙ op m = op (m * g⁻¹)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.
Catalogue: rt-def-opposite-module-category. -/
theorem oppositeRegular_actionObj (X m : Discrete G) :
    letI := oppositeRegular (G := G)
    (X ⊙ₗ op m).unop.as = m.as * X.as⁻¹ :=
  rfl

/-- The three-cycle `(0 1) * (1 2)` of the symmetric group on three letters.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
def cycle3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- At the symmetric group on three letters, with `g` the three-cycle `(0 1)(1 2)` and `m` the
transposition `(0 1)`, the action on the opposite module category is `op (m * g⁻¹)`, which is
neither `op (m * g)` (the dual left out) nor `op (g⁻¹ * m)` (the sides swapped).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.
Catalogue: rt-def-opposite-module-category. -/
theorem oppositeRegular_actionObj_perm :
    letI := oppositeRegular (G := Equiv.Perm (Fin 3))
    ((⟨cycle3⟩ : Discrete (Equiv.Perm (Fin 3))) ⊙ₗ
        op (⟨Equiv.swap 0 1⟩ : Discrete (Equiv.Perm (Fin 3)))).unop.as =
      Equiv.swap 0 1 * cycle3⁻¹ ∧
      Equiv.swap 0 1 * cycle3⁻¹ ≠ Equiv.swap 0 1 * cycle3 ∧
      Equiv.swap 0 1 * cycle3⁻¹ ≠ cycle3⁻¹ * Equiv.swap 0 1 :=
  ⟨rfl, by decide, by decide⟩

/-- In the discrete monoidal category of a group, `g⁻¹` is a right dual of `g`: coevaluation
`𝟙 ⟶ g ⊗ g⁻¹` and evaluation `g⁻¹ ⊗ g ⟶ 𝟙` are the identities `1 = g * g⁻¹`, `g⁻¹ * g = 1`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def exactPairingInvRight (X : Discrete G) : ExactPairing X (⟨X.as⁻¹⟩ : Discrete G) where
  coevaluation' := Discrete.eqToHom (mul_inv_cancel X.as).symm
  evaluation' := Discrete.eqToHom (inv_mul_cancel X.as)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- The right dual of `g` in the discrete monoidal category of a group is `g⁻¹`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
scoped instance hasRightDualInv (X : Discrete G) : HasRightDual X where
  rightDual := ⟨X.as⁻¹⟩
  exact := exactPairingInvRight X

/-- The discrete monoidal category of a group is right rigid.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
scoped instance rightRigid : RightRigidCategory (Discrete G) where
  rightDual X := hasRightDualInv X

/-- The right dual functor `g ↦ mop (op g⁻¹)` of the discrete monoidal category of a group is
monoidal: `(g * h)⁻¹ = h⁻¹ * g⁻¹`, and `1⁻¹ = 1`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
scoped instance rightDualFunctorMonoidal : (rightDualFunctor (Discrete G)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMopOp (𝟙_ (Discrete G)) ⟨(1 : G)⁻¹⟩ inv_one.symm
      μIso X Y := isoMopOp ⟨Y.as⁻¹ * X.as⁻¹⟩ ⟨(X.as * Y.as)⁻¹⟩ (mul_inv_rev X.as Y.as).symm
      μIso_hom_natural_left _ _ := hom_ext_mopOp _ _
      μIso_hom_natural_right _ _ := hom_ext_mopOp _ _
      associativity _ _ _ := hom_ext_mopOp _ _
      left_unitality _ := hom_ext_mopOp _ _
      right_unitality _ := hom_ext_mopOp _ _ }

/-- The tensorator of the right dual functor is the canonical `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`: the pin that
the module's `rightActionOnOpposite` asks.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
theorem rightDual_μ (X Y : Discrete G) :
    Functor.LaxMonoidal.μ (rightDualFunctor (Discrete G)) X Y =
      (rightDualTensorIso X Y).hom.op.mop :=
  hom_ext_mopOp _ _

/-- The opposite module category `Gᵒᵖ` of the regular left module `G` over the discrete
monoidal category of the group `G`, built by the module's `rightActionOnOpposite`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.
Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def oppositeRegularRight : MonoidalRightAction (Discrete G) (Discrete G)ᵒᵖ :=
  MonoidalCategory.MonoidalLeftAction.rightActionOnOpposite (Discrete G) (Discrete G) rightDual_μ

/-- At the symmetric group on three letters, with `g` the three-cycle `(0 1)(1 2)` and `n` the
transposition `(0 1)`, the right action on the opposite module category is `op (g⁻¹ * n)`, which
is not `op (n * g⁻¹)` (the sides swapped).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.
Catalogue: rt-def-opposite-module-category. -/
theorem oppositeRegularRight_actionObj_perm :
    letI := oppositeRegularRight (G := Equiv.Perm (Fin 3))
    (op (⟨Equiv.swap 0 1⟩ : Discrete (Equiv.Perm (Fin 3))) ⊙ᵣ
        (⟨cycle3⟩ : Discrete (Equiv.Perm (Fin 3)))).unop.as =
      cycle3⁻¹ * Equiv.swap 0 1 ∧
      cycle3⁻¹ * Equiv.swap 0 1 ≠ Equiv.swap 0 1 * cycle3⁻¹ :=
  ⟨rfl, by decide⟩

/-- The regular `(C, C)`-bimodule structure on a monoidal category `C`, acting on itself on both
sides by the tensor product, with the associator as middle associator.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.

Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def regularBimodule (C : Type*) [Category C] [MonoidalCategory C] : BimoduleAction C C C where
  middleAssoc c m d := α_ c m d
  middleAssoc_naturality_left f m d := by simp
  middleAssoc_naturality_mid c m m' g := by simp
  middleAssoc_naturality_right c m d d' h := by simp
  pentagon_left c c' m d := by simp
  pentagon_right c m d d' := by simp
  triangle_left m d := by simp
  triangle_right c m := by simp

/-- The opposite bimodule category `Gᵒᵖ` of the regular `(G, G)`-bimodule over the discrete
monoidal category of the group `G`, built by the module's `BimoduleAction.opposite`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.
Catalogue: rt-def-opposite-module-category. -/
@[instance_reducible]
def oppositeRegularBimodule :
    letI := oppositeRegular (G := G)
    letI := oppositeRegularRight (G := G)
    BimoduleAction (Discrete G) (Discrete G) (Discrete G)ᵒᵖ :=
  letI := regularBimodule (Discrete G)
  BimoduleAction.opposite (Discrete G) (Discrete G) (Discrete G) leftDual_μ rightDual_μ

/-- The discrete monoidal category of a nontrivial group admits no preadditive structure: the
hom-set from `1` to an element `g ≠ 1` is empty, so it has no zero morphism.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.
Catalogue: rt-def-opposite-module-category. -/
theorem not_nonempty_preadditive [Nontrivial G] : ¬ Nonempty (Preadditive (Discrete G)) := by
  rintro ⟨P⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (Discrete.eq_of_hom (@OfNat.ofNat ((⟨1⟩ : Discrete G) ⟶ ⟨g⟩) 0
    (@Zero.toOfNat0 _ (P.homGroup _ _).toZero))).symm

/-- The source's standing assumption fails: the discrete monoidal category of the symmetric group
on three letters, over which the opposite module category above is built, is not abelian, so it is
no fusion category (a fusion category is abelian: `IsFusionCategory` takes `[Abelian C]`).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.9, unnumbered
(prose), pdf p. 13.
Catalogue: rt-def-opposite-module-category. -/
theorem not_nonempty_abelian_perm : ¬ Nonempty (Abelian (Discrete (Equiv.Perm (Fin 3)))) :=
  fun ⟨A⟩ => not_nonempty_preadditive ⟨A.toPreadditive⟩

end CategoryTheory.BimoduleBasicOppositeWidening
