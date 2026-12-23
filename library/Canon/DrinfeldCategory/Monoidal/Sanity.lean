import Canon.DrinfeldCategory.Monoidal
import Canon.Associator.Drinfeld.Sanity
import Canon.DrinfeldCategory.Constraint.Sanity
import Canon.DrinfeldCategory.Associator.Sanity
import Canon.DrinfeldCategory.Basic.Sanity
import Canon.DrinfeldCategory.Braiding.Sanity
import Canon.Lemmas.DrinfeldCategory.Action
import Canon.Lemmas.DrinfeldCategory.AssociatorBridge
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.DrinfeldCategory.AssociatorTwist
import Canon.Lemmas.DrinfeldCategory.Monoidal
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.Lie.NotInvariant
import Canon.Lemmas.Lie.TripleCocycle
import Canon.Lemmas.Lie.TripleExp
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for the monoidal structure in which a series is the associativity constraint

The tests compute the data attached to a series `Φ`: the tensor product of morphisms on tensors
`u ⊗ w` and the unit constraints; the values of the associativity constraint are computed in
`Canon.DrinfeldCategory.Constraint.Sanity`.  A monoidal structure in which `Φ` is the associativity constraint exists for an
invertible invariant series that satisfies the pentagon relation and that the counit in the
middle factor sends to `1`: so for `Φ = 1`, for a series of `𝔤𝔩₂` whose coefficient of `ℏ²` is
not `0`, and for the twists of such series; with the hexagon relation it is braided.  For an
abelian Lie algebra and `ε` with `ε² = 0`, the series `1 + ε a ⊗ b ⊗ d` has such a structure, and
its associativity constraint is computed: the reassociation followed by
`1 + ε ρ(a) ⊗ ρ(b) ⊗ ρ(d)`; over a `ℚ`-algebra the series `exp(ℏ a ⊗ b ⊗ d)` has such a
structure, and the coefficient of `ℏ` of its constraint is the reassociation followed by
`ρ(a) ⊗ ρ(b) ⊗ ρ(d)`.  Such a
structure is unique, its unit constraints are the identifications of `k ⊗ V` and of `V ⊗ k` with
`V`, its associativity constraint is the reassociation followed by the action of `Φ`, and the
series is read off it.  Exactly one structure exists for each associator of a quasi-bialgebra
structure on `U(g)[[ℏ]]`, and for free `U(g)` the pentagon and triangle identities give back the
two laws of the series.  For torsion Lie algebras over a domain they do not, and two series show
that each law is needed; the series `1 + ℏ`, the series `0` and the series `1 + ℏ E₀₁ ⊗ 1 ⊗ 1`
of `𝔤𝔩₂` have no such structure.

The notion is that of every quasi-bialgebra on `U(g)[[ℏ]]`.  Drinfeld's associators of a symmetric
invariant tensor `t` are the series among them of the form `1 + ℏ² / 24 [t₁₂, t₂₃] + O(ℏ³)` for
which `exp(ℏ t / 2)` gives a braiding; the values of associators in two free variables have this
form, and `exp(ℏ a ⊗ b ⊗ d)` does not.
-/

namespace TopologicallyFreeLieModule

universe u

open CategoryTheory Finset
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

section Struct

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
variable (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))

/-- The unit of the structure is the module `k[[ℏ]]` with the zero action, whatever the
series. -/
theorem tensorUnit_drinfeldStruct :
    (drinfeldStruct k g Φ).tensorUnit = ofFormalAction k 0 :=
  rfl

/-- Every element of `g` acts by zero on the unit of the structure. -/
theorem tensorUnit_drinfeldStruct_ρ (x : g) : ((drinfeldStruct k g Φ).tensorUnit).ρ x = 0 :=
  unit_ρ_apply x

/-- On the unit of the structure, the constant series of an element of `g` in `U(g)[[ℏ]]`
acts by zero. -/
theorem actionHom_tensorUnit_drinfeldStruct_C_ι (x : g) :
    ((drinfeldStruct k g Φ).tensorUnit).actionHom
      (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) = 0 := by
  have h : ∀ X : TopologicallyFreeLieModule k g, X.ρ x = 0 →
      X.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) = 0 := fun X hX => by
    rw [actionHom_C, UniversalEnvelopingAlgebra.lift_ι_apply, hX, map_zero]
  exact h _ (unit_ρ_apply x)

/-- On the unit of the structure, a series `∑ uₙ ℏⁿ` over the enveloping algebra acts through
the zero representation of the Lie algebra: by the endomorphism of the series `∑ ℏⁿ ε(uₙ)`,
where `ε` is the extension of the zero map to the enveloping algebra. -/
theorem actionHom_tensorUnit_drinfeldStruct
    (p : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    ((drinfeldStruct k g Φ).tensorUnit).actionHom p = FormalHom.Series.endEquiv
      (PowerSeries.extend (UniversalEnvelopingAlgebra.lift k
        (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k k))).toRingHom p) :=
  actionHom_ofFormalAction k 0 p

/-- The Leibniz rule for the tensor product of the structure: on `u ⊗ w`, every coefficient of
the action of `x` is the sum of the coefficient of the action on `u` and of the action on
`w`. -/
theorem coeff_tensorObj_drinfeldStruct_ρ_tmul (X Y : TopologicallyFreeLieModule k g) (x : g)
    (n : ℕ) (u : X.V) (w : Y.V) :
    PowerSeries.coeff n (((drinfeldStruct k g Φ).tensorObj X Y).ρ x) (u ⊗ₜ[k] w) =
      PowerSeries.coeff n (X.ρ x) u ⊗ₜ[k] w + u ⊗ₜ[k] PowerSeries.coeff n (Y.ρ x) w := by
  have h := congrArg (fun a : PowerSeries (Module.End k (X.V ⊗[k] Y.V)) =>
    PowerSeries.coeff n a (u ⊗ₜ[k] w)) (tensorObj_ρ_apply X Y x)
  refine h.trans ?_
  simp [FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor]

/-- Tensoring a morphism with an object on the left acts on the second factor, coefficient by
coefficient. -/
theorem whiskerLeft_drinfeldStruct_val_tmul (X : TopologicallyFreeLieModule k g)
    {Y Y' : TopologicallyFreeLieModule k g} (f : Y ⟶ Y') (n : ℕ) (u : X.V) (w : Y.V) :
    ((drinfeldStruct k g Φ).whiskerLeft X f).1 n (u ⊗ₜ[k] w) = u ⊗ₜ[k] f.1 n w :=
  LinearMap.lTensor_tmul _ _ _ _

/-- Tensoring a morphism with an object on the right acts on the first factor, coefficient by
coefficient. -/
theorem whiskerRight_drinfeldStruct_val_tmul {X X' : TopologicallyFreeLieModule k g}
    (f : X ⟶ X') (Y : TopologicallyFreeLieModule k g) (n : ℕ) (u : X.V) (w : Y.V) :
    ((drinfeldStruct k g Φ).whiskerRight f Y).1 n (u ⊗ₜ[k] w) = f.1 n u ⊗ₜ[k] w :=
  LinearMap.rTensor_tmul _ _ _ _

/-- The tensor product of two morphisms is the tensor product of the two series of linear maps:
its coefficient of `ℏⁿ` sends `u ⊗ w` to the sum of the `fᵢ u ⊗ f'ⱼ w` over `i + j = n`. -/
theorem tensorHom_drinfeldStruct_val_tmul {X X' Y Y' : TopologicallyFreeLieModule k g}
    (f : X ⟶ X') (f' : Y ⟶ Y') (n : ℕ) (u : X.V) (w : Y.V) :
    ((drinfeldStruct k g Φ).tensorHom f f').1 n (u ⊗ₜ[k] w) =
      ∑ p ∈ antidiagonal n, f.1 p.1 u ⊗ₜ[k] f'.1 p.2 w := by
  change FormalHom.comp (FormalHom.lTensor X'.V f'.1) (FormalHom.rTensor Y.V f.1) n
    (u ⊗ₜ[k] w) = _
  rw [FormalHom.comp_apply, ← Finset.Nat.sum_antidiagonal_swap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [FormalHom.lTensor, FormalHom.rTensor]

/-- The left unit constraint is the identification of `k ⊗ V` with `V`: its constant term sends
`c ⊗ v` to `c v`, and its other coefficients are zero. -/
theorem leftUnitor_drinfeldStruct_hom_val (X : TopologicallyFreeLieModule k g) (c : k)
    (v : X.V) (n : ℕ) :
    ((drinfeldStruct k g Φ).leftUnitor X).hom.1 0 (c ⊗ₜ[k] v) = c • v ∧
      ((drinfeldStruct k g Φ).leftUnitor X).hom.1 (n + 1) = 0 :=
  ⟨TensorProduct.lid_tmul _ _, rfl⟩

/-- The right unit constraint is the identification of `V ⊗ k` with `V`. -/
theorem rightUnitor_drinfeldStruct_hom_val (X : TopologicallyFreeLieModule k g) (c : k)
    (v : X.V) (n : ℕ) :
    ((drinfeldStruct k g Φ).rightUnitor X).hom.1 0 (v ⊗ₜ[k] c) = c • v ∧
      ((drinfeldStruct k g Φ).rightUnitor X).hom.1 (n + 1) = 0 :=
  ⟨TensorProduct.rid_tmul _ _, rfl⟩

/-- The tensor category of topologically free modules, with the reassociation as associativity
constraint, is the monoidal structure in which the series `1` is the associativity constraint:
the pentagon and triangle identities hold, and the constraints are natural. -/
theorem exists_isDrinfeldMonoidal_one :
    ∃ M : MonoidalCategory (TopologicallyFreeLieModule k g), IsDrinfeldMonoidal k g 1 M := by
  obtain ⟨M, hM⟩ := exists_monoidalCategory_one (k := k) (g := g)
  exact ⟨M, .of_struct isUnit_one coeff_one_mem_invariants (by simp) (by simp) hM⟩

/-- The property that the notion is made for: an invertible series `Φ` with invariant
coefficients that satisfies the pentagon relation
`Φ₂₃₄ · (id ⊗ Δ ⊗ id)(Φ) · Φ₁₂₃ = (id ⊗ id ⊗ Δ)(Φ) · (Δ ⊗ id ⊗ id)(Φ)` and that the counit in
the middle factor sends to `1` makes the topologically free modules a monoidal category, in
which it is the associativity constraint. -/
theorem exists_isDrinfeldMonoidal_of_pentagon (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hp : PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ)
    (hc : PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 1).toRingHom Φ = 1) :
    ∃ M : MonoidalCategory (TopologicallyFreeLieModule k g), IsDrinfeldMonoidal k g Φ M :=
  ⟨monoidalOfPentagon h₁ h₂ hp hc, h₂, hp, hc, h₁, rfl⟩

/-- An example with a constraint that is not the reassociation: for `𝔤𝔩₂` over `ℚ` with its
Casimir tensor `t = ∑ E_{ij} ⊗ E_{ji}` there are a monoidal structure and an invertible series
`Φ` with invariant coefficients that is its associativity constraint, of the form
`1 + ℏ² [t₁₂, t₂₃] / 24 + O(ℏ³)` with a nonzero coefficient of `ℏ²`; the bracket is the
commutator `a b - b a` of the algebra. -/
theorem exists_isDrinfeldMonoidal_gl_two :
    ∃ (Φ : PowerSeries
        (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
      (M : MonoidalCategory (TopologicallyFreeLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ))),
      IsDrinfeldMonoidal ℚ (Matrix (Fin 2) (Fin 2) ℚ) Φ M ∧ IsUnit Φ ∧
      (∀ n, PowerSeries.coeff n Φ ∈
        UniversalEnvelopingAlgebra.invariants ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3) ∧
      PowerSeries.coeff 0 Φ = 1 ∧ PowerSeries.coeff 1 Φ = 0 ∧ PowerSeries.coeff 2 Φ ≠ 0 ∧
      PowerSeries.coeff 2 Φ = (1 / 24 : ℚ) •
        ⁅UniversalEnvelopingAlgebra.legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
            (∑ i : Fin 2, ∑ j : Fin 2,
              Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)),
          UniversalEnvelopingAlgebra.legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 2
            (∑ i : Fin 2, ∑ j : Fin 2,
              Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))⁆ := by
  obtain ⟨Φ, h, h2⟩ := LieAlgebra.exists_isDrinfeldAssociator_gl_two
  obtain ⟨M, -, hM, -⟩ := h.braided
  refine ⟨Φ, M, hM, h.isUnit, h.invariant, h.coeff_zero, h.coeff_one, h2, ?_⟩
  rw [Ring.lie_def]
  simpa using h.coeff_two

/-- The Knizhnik–Zamolodchikov associator of a symmetric invariant tensor of a complex Lie
algebra is an invertible series with invariant coefficients, and it is the associativity
constraint of a monoidal structure. -/
theorem exists_isDrinfeldMonoidal_kzAssociator {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {t : g ⊗[ℂ] g} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    IsUnit (LieAlgebra.kzAssociator g t) ∧
      (∀ n, PowerSeries.coeff n (LieAlgebra.kzAssociator g t) ∈
        UniversalEnvelopingAlgebra.invariants ℂ g 3) ∧
      ∃ M : MonoidalCategory (TopologicallyFreeLieModule ℂ g),
        IsDrinfeldMonoidal ℂ g (LieAlgebra.kzAssociator g t) M := by
  have h := LieAlgebra.isDrinfeldAssociator_kzAssociator ht
  obtain ⟨M, -, hM, -⟩ := h.braided
  exact ⟨h.isUnit, h.invariant, M, hM⟩

/-- Twisting: when the counit applied in any factor sends `Φ` to `1`, and `F` is an invertible
series of the tensor square with invariant coefficients that the counit applied in either factor
sends to `1`, the twist `F₂₃ · (id ⊗ Δ)(F) · Φ · (Δ ⊗ id)(F)⁻¹ · F₁₂⁻¹` of `Φ` is again the
associativity constraint of a monoidal structure. -/
theorem exists_isDrinfeldMonoidal_twistedAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF : ∀ n, PowerSeries.coeff n
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
        UniversalEnvelopingAlgebra.invariants k g 2)
    (hFc : ∀ i : Fin 2, PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g i).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hp : PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ)
    (hc : ∀ i : Fin 3,
      PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g i).toRingHom Φ = 1) :
    ∃ M : MonoidalCategory (TopologicallyFreeLieModule k g),
      IsDrinfeldMonoidal k g (UniversalEnvelopingAlgebra.twistedAssociator k g F⁻¹ Φ) M := by
  have hu : IsUnit (UniversalEnvelopingAlgebra.twistedAssociator k g F⁻¹ Φ) := by
    rw [UniversalEnvelopingAlgebra.twistedAssociator, inv_inv]
    exact ((((F.isUnit.map _).mul (F.isUnit.map _)).mul h₁).mul (F⁻¹.isUnit.map _)).mul
      (F⁻¹.isUnit.map _)
  exact ⟨monoidalOfPentagon hu
    (UniversalEnvelopingAlgebra.coeff_twistedAssociator_mem_invariants k g hF h₂)
    (UniversalEnvelopingAlgebra.pentagon_twistedAssociator k g F hF h₂ hp)
    (UniversalEnvelopingAlgebra.map_counitAt_twistedAssociator k g F hFc hc 1),
    UniversalEnvelopingAlgebra.coeff_twistedAssociator_mem_invariants k g hF h₂,
    UniversalEnvelopingAlgebra.pentagon_twistedAssociator k g F hF h₂ hp,
    UniversalEnvelopingAlgebra.map_counitAt_twistedAssociator k g F hFc hc 1, hu, rfl⟩

/-- A series `Φ` that satisfies the axioms of an associator of a symmetric invariant tensor `t`
in the tensor powers of `U(g)` (invariant coefficients, constant term `1`, the counits,
`Φ⁻¹ = Φ^{321}`, the pentagon relation and the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` with `R = exp(ℏ t / 2)`) is the associativity
constraint of a monoidal structure that is braided, with the exchange of the factors composed
with the action of `exp(ℏ t / 2)` as braiding. -/
theorem exists_braidedCategory_isDrinfeldMonoidal_of_isAlgAssociator [Algebra ℚ k]
    {t : g ⊗[k] g} (ht : LieAlgebra.IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : LieAlgebra.IsAlgAssociator k g t Φ) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      IsDrinfeldMonoidal k g Φ M ∧
        ∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
            (braidHom k g t X Y) := by
  obtain ⟨M, B, hM, hB⟩ := exists_braidedCategory_braidHom_of_isAlgAssociator ht h
  refine ⟨M, B, .of_struct ?_ h.invariant h.pentagon (h.counit 1) hM, hB⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    h.coeff_zero]
  exact isUnit_one

end Struct

section IsDrinfeldMonoidal

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
  {M : MonoidalCategory (TopologicallyFreeLieModule k g)}

/-- The tensor product and the unit of a monoidal structure in which a series is the
associativity constraint: the tensor product of `V[[ℏ]]` and `W[[ℏ]]` is the module
`(V ⊗ W)[[ℏ]]` with the action through the coproduct, and the unit is the module `k[[ℏ]]` with
the zero action. -/
theorem IsDrinfeldMonoidal.tensorObj_eq (h : IsDrinfeldMonoidal k g Φ M)
    (X Y : TopologicallyFreeLieModule k g) :
    @MonoidalCategoryStruct.tensorObj _ _ M.toMonoidalCategoryStruct X Y = tensorObj X Y ∧
      @MonoidalCategoryStruct.tensorUnit _ _ M.toMonoidalCategoryStruct = ofFormalAction k 0 := by
  rw [h.struct]
  exact ⟨rfl, rfl⟩

/-- On the tensor product of `V[[ℏ]]` and `W[[ℏ]]` in such a structure, an element `x` of `g`
acts through the coproduct `Δ x = x ⊗ 1 + 1 ⊗ x`, that is by `ρ_V(x) ⊗ 1 + 1 ⊗ ρ_W(x)`. -/
theorem IsDrinfeldMonoidal.tensorObj_ρ_apply (h : IsDrinfeldMonoidal k g Φ M)
    (X Y : TopologicallyFreeLieModule k g) (x : g) :
    HEq ((@MonoidalCategoryStruct.tensorObj _ _ M.toMonoidalCategoryStruct X Y).ρ x)
      (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) (X.ρ x) +
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ x)) := by
  have hM := h.struct
  clear h
  obtain ⟨S, _⟩ := M
  subst hM
  exact heq_of_eq (tensorObj_ρ_apply X Y x)

/-- Every element of `g` acts by zero on the unit of such a structure. -/
theorem IsDrinfeldMonoidal.tensorUnit_ρ_apply (h : IsDrinfeldMonoidal k g Φ M) (x : g) :
    (@MonoidalCategoryStruct.tensorUnit _ _ M.toMonoidalCategoryStruct).ρ x = 0 := by
  have hM := h.struct
  clear h
  obtain ⟨S, _⟩ := M
  subst hM
  exact unit_ρ_apply x

/-- The unit constraints of a monoidal structure in which a series is the associativity
constraint: the left unit constraint `k ⊗ V → V` and the right unit constraint `V ⊗ k → V` are
the identifications of `k ⊗ V` and of `V ⊗ k` with `V`, with no higher term in `ℏ` and whatever
the series is. -/
theorem IsDrinfeldMonoidal.unitor_hom_val (h : IsDrinfeldMonoidal k g Φ M)
    (X : TopologicallyFreeLieModule k g) :
    HEq (@MonoidalCategoryStruct.leftUnitor _ _ M.toMonoidalCategoryStruct X).hom.1
        (FormalHom.const (TensorProduct.lid k X.V).toLinearMap) ∧
      HEq (@MonoidalCategoryStruct.rightUnitor _ _ M.toMonoidalCategoryStruct X).hom.1
        (FormalHom.const (TensorProduct.rid k X.V).toLinearMap) := by
  have hM := h.struct
  clear h
  obtain ⟨S, _⟩ := M
  subst hM
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- In a monoidal structure in which an invertible series `Φ` with invariant coefficients is
the associativity constraint, the associativity constraint `(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` is the
reassociation followed by the action of the series `Φ` itself: its coefficient of `ℏⁿ` is the
reassociation followed by the sum over `i + j = n` of the coefficients of `ℏʲ` of the actions of
the coefficients of `ℏⁱ` of `Φ`. -/
theorem IsDrinfeldMonoidal.associator_hom_val (h : IsDrinfeldMonoidal k g Φ M)
    (X Y Z : TopologicallyFreeLieModule k g) (n : ℕ) :
    HEq ((@MonoidalCategoryStruct.associator _ _ M.toMonoidalCategoryStruct X Y Z).hom.1 n)
      ((∑ p ∈ antidiagonal n, PowerSeries.coeff p.2 (act₃ X Y Z (PowerSeries.coeff p.1 Φ))) ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  have hinv := h.invariant
  have hΦ := h.isUnit
  have hM := h.struct
  clear h
  obtain ⟨S, _⟩ := M
  subst hM
  exact heq_of_eq (associator_hom_val Φ hΦ hinv X Y Z n)

/-- The monoidal structure in which the series `1` is the associativity constraint has the
reassociation of tensor products of `k`-modules as associativity constraint. -/
theorem IsDrinfeldMonoidal.associator_hom_val_one (h : IsDrinfeldMonoidal k g 1 M)
    (X Y Z : TopologicallyFreeLieModule k g) :
    HEq (@MonoidalCategoryStruct.associator _ _ M.toMonoidalCategoryStruct X Y Z).hom.1
      (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  have hM := h.struct
  clear h
  obtain ⟨S, _⟩ := M
  subst hM
  exact heq_of_eq (assocSeries_one X Y Z)

/-- An example with a computed value.  For an abelian Lie algebra `g`, an element `ε` of `k`
with `ε² = 0` and `a`, `b`, `d` in `g`, the constant series `1 + ε a ⊗ b ⊗ d` satisfies the
pentagon relation, as `a ⊗ b ⊗ d` is a cocycle, and there is a monoidal structure in which it is
the associativity constraint.  The constant term of its associativity constraint
`(X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)` is the reassociation followed by
`1 + ε ρ_X(a) ⊗ ρ_Y(b) ⊗ ρ_Z(d)`, where `a`, `b` and `d` act by the constant terms of their
actions: the series itself acts, and not its inverse, its first factor on the first module, its
second factor on the second and its third factor on the third. -/
theorem exists_isDrinfeldMonoidal_one_add_smul_triple [IsLieAbelian g] (ε : k) (hε : ε * ε = 0)
    (a b d : g) :
    ∃ M : MonoidalCategory (TopologicallyFreeLieModule k g),
      IsDrinfeldMonoidal k g (PowerSeries.C (1 + ε •
        (UniversalEnvelopingAlgebra.legι k g 3 0 a * UniversalEnvelopingAlgebra.legι k g 3 1 b *
          UniversalEnvelopingAlgebra.legι k g 3 2 d))) M ∧
      ∀ X Y Z : TopologicallyFreeLieModule k g,
        HEq ((@MonoidalCategoryStruct.associator _ _ M.toMonoidalCategoryStruct X Y Z).hom.1 0)
          ((LinearMap.id + ε • TensorProduct.map (PowerSeries.coeff 0 (X.ρ a))
              (TensorProduct.map (PowerSeries.coeff 0 (Y.ρ b)) (PowerSeries.coeff 0 (Z.ρ d)))) ∘ₗ
            (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  have h₁ := UniversalEnvelopingAlgebra.isUnit_C_one_add_smul_triple k g hε a b d
  have h₂ := UniversalEnvelopingAlgebra.coeff_C_mem_invariants_of_isLieAbelian k g
    (1 + ε • (UniversalEnvelopingAlgebra.legι k g 3 0 a *
      UniversalEnvelopingAlgebra.legι k g 3 1 b * UniversalEnvelopingAlgebra.legι k g 3 2 d))
  obtain ⟨M, hM⟩ := exists_isDrinfeldMonoidal_of_pentagon _ h₁ h₂
    (UniversalEnvelopingAlgebra.pentagon_C_one_add_smul_triple k g hε a b d)
    (UniversalEnvelopingAlgebra.map_counitAt_C_one_add_smul_triple k g ε a b d)
  refine ⟨M, hM, fun X Y Z => (hM.associator_hom_val X Y Z 0).trans (heq_of_eq ?_)⟩
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_C, if_pos rfl,
    map_add, map_one, map_smul, map_mul, map_mul, act₃_legι_zero, act₃_legι_one, act₃_legι_two,
    map_add, PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_one, map_mul,
    map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, FormalHom.coeff_mapAlgHom_rTensor,
    FormalHom.coeff_mapAlgHom_lTensor, FormalHom.coeff_mapAlgHom_lTensor,
    FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor]
  congr 2
  ext u v w
  simp

/-- An example with a computed value over a field of characteristic zero.  For an abelian Lie
algebra `g` over a commutative `ℚ`-algebra `k` and `a`, `b`, `d` in `g`, the series
`exp(ℏ a ⊗ b ⊗ d)` satisfies the pentagon relation, as `a ⊗ b ⊗ d` is a cocycle, and there is a
monoidal structure in which it is the associativity constraint.  The coefficient of `ℏ` of its
associativity constraint `(X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)` is the reassociation followed by
`ρ_X(a) ⊗ ρ_Y(b) ⊗ ρ_Z(d)`, where `a`, `b` and `d` act by the constant terms of their actions:
the series itself acts, and not its inverse, its first factor on the first module, its second
factor on the second and its third factor on the third. -/
theorem exists_isDrinfeldMonoidal_exp_triple [Algebra ℚ k] [IsLieAbelian g] (a b d : g) :
    ∃ M : MonoidalCategory (TopologicallyFreeLieModule k g),
      IsDrinfeldMonoidal k g (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
        (UniversalEnvelopingAlgebra.legι k g 3 0 a * UniversalEnvelopingAlgebra.legι k g 3 1 b *
          UniversalEnvelopingAlgebra.legι k g 3 2 d) ^ n) M ∧
      ∀ X Y Z : TopologicallyFreeLieModule k g,
        HEq ((@MonoidalCategoryStruct.associator _ _ M.toMonoidalCategoryStruct X Y Z).hom.1 1)
          (TensorProduct.map (PowerSeries.coeff 0 (X.ρ a))
              (TensorProduct.map (PowerSeries.coeff 0 (Y.ρ b)) (PowerSeries.coeff 0 (Z.ρ d))) ∘ₗ
            (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  have h₁ := UniversalEnvelopingAlgebra.isUnit_exp_triple k g a b d
  have h₂ := UniversalEnvelopingAlgebra.coeff_exp_triple_mem_invariants k g a b d
  obtain ⟨M, hM⟩ := exists_isDrinfeldMonoidal_of_pentagon _ h₁ h₂
    (UniversalEnvelopingAlgebra.pentagon_exp_triple k g a b d)
    (UniversalEnvelopingAlgebra.map_counitAt_exp_triple k g a b d)
  refine ⟨M, hM, fun X Y Z => (hM.associator_hom_val X Y Z 1).trans (heq_of_eq ?_)⟩
  rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.map_singleton, Finset.sum_singleton, Function.Embedding.prodMap,
    Function.Embedding.coeFn_mk, Prod.map, Function.Embedding.refl_apply, Nat.succ_eq_add_one,
    zero_add, PowerSeries.coeff_mk]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul,
    pow_zero, pow_one, PowerSeries.coeff_one, one_ne_zero, if_false, zero_add]
  rw [map_mul (act₃ X Y Z), map_mul (act₃ X Y Z), act₃_legι_zero, act₃_legι_one, act₃_legι_two,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, FormalHom.coeff_mapAlgHom_rTensor,
    FormalHom.coeff_mapAlgHom_lTensor, FormalHom.coeff_mapAlgHom_lTensor,
    FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor]
  congr 1
  ext u v w
  simp

/-- A series is the associativity constraint of at most one monoidal structure. -/
theorem IsDrinfeldMonoidal.unique {M' : MonoidalCategory (TopologicallyFreeLieModule k g)}
    (h : IsDrinfeldMonoidal k g Φ M) (h' : IsDrinfeldMonoidal k g Φ M') : M = M' := by
  have hM := h.struct
  clear h
  have hM' := h'.struct
  clear h'
  obtain ⟨S, _⟩ := M
  obtain ⟨S', _⟩ := M'
  subst hM
  subst hM'
  rfl

/-- The series is read off the structure: when `U(g)` is free over `k`, two series that are the
associativity constraint of the same monoidal structure are equal, as one sees on the tensor
cube of the regular module `U(g)[[ℏ]]`. -/
theorem IsDrinfeldMonoidal.series_eq [Module.Free k (UniversalEnvelopingAlgebra k g)]
    {Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldMonoidal k g Φ M) (h' : IsDrinfeldMonoidal k g Φ' M) : Φ = Φ' := by
  refine actSeries₃_regular_injective k g (PowerSeries.ext fun n => ?_)
  have h1 := eq_of_heq
    ((h.associator_hom_val (regular k g) (regular k g) (regular k g) n).symm.trans
      (h'.associator_hom_val (regular k g) (regular k g) (regular k g) n))
  have h2 : ∀ Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g),
      ∑ p ∈ antidiagonal n, PowerSeries.coeff p.2
        (act₃ (regular k g) (regular k g) (regular k g) (PowerSeries.coeff p.1 Ψ)) =
      PowerSeries.coeff n (actSeries₃ (regular k g) (regular k g) (regular k g) Ψ) := fun Ψ => by
    rw [actSeries₃, PowerSeries.coeff_extend]
    rfl
  rw [h2, h2] at h1
  exact (LinearMap.cancel_right (LinearEquiv.surjective _)).1 h1

/-- For free `U(g)` the coherence of the constraints is the same as the two laws of the series:
when an invertible invariant series `Φ` gives the constraints of some monoidal category, the
triangle identity gives back `(id ⊗ ε ⊗ id)(Φ) = 1` on the tensor square of the regular module
`U(g)[[ℏ]]`, and the pentagon identity gives back equation (5.22) on its fourfold tensor power,
so that `Φ` is an associator. -/
theorem isDrinfeldMonoidal_of_struct [Module.Free k (UniversalEnvelopingAlgebra k g)]
    (hΦ : IsUnit Φ) (hinv : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hM : M.toMonoidalCategoryStruct = drinfeldStruct k g Φ) :
    IsDrinfeldMonoidal k g Φ M := by
  refine .of_struct hΦ hinv ?_ ?_ hM
  · obtain ⟨_, _, _, _, _, _, _, _, hpent, _⟩ := M
    subst hM
    have h3 := congrArg Subtype.val
      (hpent (regular k g) (regular k g) (regular k g) (regular k g))
    change FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor (regular k g).V
            (assocSeries Φ (regular k g) (regular k g) (regular k g)))
          (assocSeries Φ (regular k g) (tensorObj (regular k g) (regular k g)) (regular k g)))
        (FormalHom.rTensor (regular k g).V
          (assocSeries Φ (regular k g) (regular k g) (regular k g))) =
      FormalHom.comp
        (assocSeries Φ (regular k g) (regular k g) (tensorObj (regular k g) (regular k g)))
        (assocSeries Φ (tensorObj (regular k g) (regular k g)) (regular k g) (regular k g)) at h3
    exact actSeries₄_regular_injective k g ((pentagon_assocSeries_iff hΦ hinv (regular k g)
      (regular k g) (regular k g) (regular k g)).1 h3)
  · obtain ⟨_, _, _, _, _, _, _, _, _, htri⟩ := M
    subst hM
    have h3 := congrArg Subtype.val (htri (regular k g) (regular k g))
    change FormalHom.comp (FormalHom.lTensor (regular k g).V
        (FormalHom.const (TensorProduct.lid k (regular k g).V).toLinearMap))
        (assocSeries Φ (regular k g) (unit k g) (regular k g)) =
      FormalHom.rTensor (regular k g).V
        (FormalHom.const (TensorProduct.rid k (regular k g).V).toLinearMap) at h3
    have h4 := (triangle_assocSeries_iff hΦ hinv (regular k g) (regular k g)).1 h3
    exact actSeries₂_regular_injective k g (h4.trans (map_one _).symm)

/-- The coherence is derived and not assumed: a series is the associator of a quasi-bialgebra
structure on `U(g)[[ℏ]]` with the usual coproduct and counit, that is invertible, invariant, with
the pentagon relation and with `(id ⊗ ε ⊗ id)(Φ) = 1`, if and only if exactly one monoidal
category has its constraints. -/
theorem existsUnique_isDrinfeldMonoidal_iff :
    (∃! M : MonoidalCategory (TopologicallyFreeLieModule k g), IsDrinfeldMonoidal k g Φ M) ↔
      IsUnit Φ ∧
        (∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3) ∧
        PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
            PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
            PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
          PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ *
            PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ ∧
        PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 1).toRingHom Φ = 1 :=
  ⟨fun ⟨_, h, _⟩ => ⟨h.isUnit, h.invariant, h.pentagon, h.map_counitAt⟩,
    fun ⟨h₁, h₂, hp, hc⟩ =>
      (exists_isDrinfeldMonoidal_of_pentagon Φ h₁ h₂ hp hc).elim fun M hM =>
        ⟨M, hM, fun _ h' => h'.unique hM⟩⟩

/-- The tensor powers of the enveloping algebra are not the zero ring when `k` is not. -/
theorem nontrivial_tensorPower [Nontrivial k] (n : ℕ) :
    Nontrivial (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h2 := congrArg (UniversalEnvelopingAlgebra.tensorChar n
    (fun _ => (0 : g →ₗ[k] k)) (fun _ _ _ => rfl)) h
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- An invertible series with invariant coefficients that is not an associativity constraint:
over a ring `k` that is not zero, the series of scalars `1 + ℏ` is the associativity constraint
of no monoidal structure, because the counit in the middle factor does not send it to `1`. -/
theorem not_isDrinfeldMonoidal_one_add_X [Nontrivial k] :
    ¬ IsDrinfeldMonoidal k g (1 + PowerSeries.X) M := by
  intro h
  have : Nontrivial (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
    nontrivial_tensorPower 2
  have h1 := congrArg (PowerSeries.coeff 1) h.map_counitAt
  rw [PowerSeries.coeff_map, map_add, PowerSeries.coeff_one_X, PowerSeries.coeff_one,
    if_neg one_ne_zero, zero_add, PowerSeries.coeff_one, if_neg one_ne_zero] at h1
  exact one_ne_zero ((map_one _).symm.trans h1)

/-- A series that is not invertible is the associativity constraint of no monoidal structure:
over a ring that is not zero, the series `0` is not. -/
theorem not_isDrinfeldMonoidal_zero [Nontrivial k] : ¬ IsDrinfeldMonoidal k g 0 M := fun h => by
  have : Nontrivial (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) := nontrivial_tensorPower 3
  exact not_isUnit_zero h.isUnit

end IsDrinfeldMonoidal

section NotInvariant

/-- A series that does not commute with the diagonal action is the associativity constraint of no
monoidal structure: for `𝔤𝔩₂` over `ℚ`, the invertible series `1 + ℏ E₀₁ ⊗ 1 ⊗ 1` is not, as its
commutator with the diagonal of `E₁₀` is `(E₁₁ - E₀₀) ⊗ 1 ⊗ 1`, which acts on `ℚ²` tensored with
two trivial modules by a nonzero matrix. -/
theorem not_isDrinfeldMonoidal_one_add_X_legι
    (M : MonoidalCategory (TopologicallyFreeLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ))) :
    ¬ IsDrinfeldMonoidal ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (1 + PowerSeries.X * PowerSeries.C (UniversalEnvelopingAlgebra.legι ℚ
        (Matrix (Fin 2) (Fin 2) ℚ) 3 0 (Matrix.single 0 1 1))) M := by
  intro h
  have h1 := h.invariant 1
  rw [map_add, PowerSeries.coeff_one, if_neg one_ne_zero, zero_add,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, if_pos rfl] at h1
  exact UniversalEnvelopingAlgebra.legι_single_notMem_invariants h1

open UniversalEnvelopingAlgebra in
/-- Invariance is no consequence of the pentagon and counit laws: for `ε` with `ε² = 0` the series
`1 + ε a ⊗ b ⊗ d` satisfies both and is invertible, but it does not commute with the diagonal of
`y` when, for a representation `ρ` and a character `χ`, `ε χ(b) χ(d) ρ⁅y, a⁆` is not zero, as
for `𝔤𝔩₂` over the integers modulo `4` with `ε = 2`, `a = E₀₁`, `b = d = E₀₀`, `y = E₁₀` and
the trace as character. -/
theorem not_isDrinfeldMonoidal_one_add_smul_triple {k : Type u} [CommRing k] {g : Type u}
    [LieRing g] [LieAlgebra k g] {A : Type u} [Ring A] [Algebra k A] (ρ : g →ₗ⁅k⁆ A)
    (χ : g →ₗ[k] k) (hχ : ∀ x y : g, χ ⁅x, y⁆ = 0) (ε : k) (a b d y : g)
    (hne : (ε * (χ b * χ d)) • ρ ⁅y, a⁆ ≠ 0)
    (M : MonoidalCategory (TopologicallyFreeLieModule k g)) :
    ¬ IsDrinfeldMonoidal k g (PowerSeries.C (1 + ε •
      (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d))) M := fun h => by
  have h1 := h.invariant 0
  rw [PowerSeries.coeff_zero_C, invariants, Subalgebra.mem_centralizer_iff] at h1
  have h2 := h1 _ ⟨y, rfl⟩
  let c : UniversalEnvelopingAlgebra k g →ₐ[k] A := (Algebra.ofId k A).comp (charHom χ hχ)
  have hc : ∀ u m, Commute (c u) m := fun u m => Algebra.commute_algebraMap_left _ m
  have hφ : Pairwise fun i j => ∀ u v, Commute ((![lift k ρ, c, c] : Fin 3 → _) i u)
      ((![lift k ρ, c, c] : Fin 3 → _) j v) := by
    intro i j hij u v
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact hc _ _
        | exact (hc _ _).symm
  have h3 := congrArg (PiTensorProduct.liftCommute ![lift k ρ, c, c] hφ) h2
  simp only [UniversalEnvelopingAlgebra.diag, legSum_apply, Fin.sum_univ_three, map_add, map_mul, map_smul, map_one,
    legι_apply, PiTensorProduct.liftCommute_single] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
  simp only [c, AlgHom.comp_apply, charHom_ι, lift_ι_apply, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_smul, smul_add] at h3
  refine hne ?_
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, smul_sub, sub_eq_zero]
  rw [← sub_eq_zero] at h3 ⊢
  rw [← h3]
  simp only [mul_comm, mul_left_comm]
  abel

end NotInvariant


section Torsion

open UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {k : Type u} [CommRing k] [IsDomain k] {g : Type u} [LieRing g] [LieAlgebra k g]
  [IsLieAbelian g] {c : k} {R : Type u} [CommRing R] [Algebra k R]

omit [IsDomain k] in
/-- Every element of a tensor power of the enveloping algebra of an abelian Lie algebra is
invariant. -/
theorem mem_invariants_of_isLieAbelian {n : ℕ}
    (a : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) : a ∈ invariants k g n := by
  simpa [PowerSeries.constantCoeff_C] using coeff_C_mem_invariants_of_isLieAbelian k g a 0

omit [IsLieAbelian g] in
/-- A torsion Lie algebra acts by zero on every topologically free module over a domain. -/
theorem ρ_eq_zero_of_torsion (hc : c ≠ 0) (htor : ∀ y : g, c • y = 0)
    (X : TopologicallyFreeLieModule k g) (x : g) : X.ρ x = 0 := by
  have h : c • X.ρ x = 0 := by rw [← map_smul, htor, map_zero]
  refine PowerSeries.ext fun n => LinearMap.ext fun v => ?_
  have h2 := congrArg (fun a : PowerSeries (Module.End k X.V) => PowerSeries.coeff n a v) h
  simp only [PowerSeries.coeff_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply] at h2 ⊢
  exact (smul_eq_zero.1 h2).resolve_left hc

/-- For a torsion Lie algebra over a domain, a series that the zero character sends to `1` has the
constraints of the series `1`: its constraint does not see its coefficients of positive
degree. -/
theorem drinfeldStruct_eq_one_of_torsion (hc : c ≠ 0) (htor : ∀ y : g, c • y = 0)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (hu : IsUnit Φ)
    (h : PowerSeries.map (tensorChar (R := k) 3 (fun _ => (0 : g →ₗ[k] k))
      fun _ _ _ => rfl).toRingHom Φ = 1) :
    drinfeldStruct k g Φ = drinfeldStruct k g 1 := by
  have ha : associator Φ = associator 1 := by
    funext X Y Z
    refine Iso.ext (Subtype.ext ?_)
    have hact : act₃ X Y Z = (Algebra.ofId k _).comp
        (tensorChar (R := k) 3 (fun _ => (0 : g →ₗ[k] k)) fun _ _ _ => rfl) := by
      refine tensorPower_algHom_ext fun i x => ?_
      rw [AlgHom.comp_apply, tensorChar_legι, LinearMap.zero_apply, map_zero, act₃, legι_apply,
        PiTensorProduct.liftCommute_single]
      have e : ∀ W : TopologicallyFreeLieModule k g,
          W.act (UniversalEnvelopingAlgebra.ι k x) = 0 := fun W => by
        rw [act_ι, ρ_eq_zero_of_torsion hc htor]
      fin_cases i
      · change PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V))
          (X.act (UniversalEnvelopingAlgebra.ι k x)) = 0
        rw [e, map_zero]
      · change PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
          (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y.V Z.V)
            (Y.act (UniversalEnvelopingAlgebra.ι k x))) = 0
        rw [e, map_zero, map_zero]
      · change PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
          (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z.V Y.V)
            (Z.act (UniversalEnvelopingAlgebra.ι k x))) = 0
        rw [e, map_zero, map_zero]
    have hs : actSeries₃ X Y Z Φ = 1 := by
      ext1 n
      rw [actSeries₃, PowerSeries.coeff_extend, Finset.sum_eq_single (n, 0)]
      · have h1 := congrArg (PowerSeries.coeff n) h
        rw [PowerSeries.coeff_map] at h1
        change PowerSeries.coeff 0 (act₃ X Y Z (PowerSeries.coeff n Φ)) = _
        rw [hact, AlgHom.comp_apply]
        erw [h1]
        rw [PowerSeries.coeff_one, PowerSeries.coeff_one]
        split_ifs <;> simp
      · rintro ⟨p, q⟩ hpq hne
        have hq : q ≠ 0 := by
          rintro rfl
          rw [mem_antidiagonal, add_zero] at hpq
          exact hne (Prod.ext hpq rfl)
        change PowerSeries.coeff q (act₃ X Y Z (PowerSeries.coeff p Φ)) = 0
        rw [hact, AlgHom.comp_apply]
        simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, hq]
      · intro hn
        simp at hn
    change assocSeries Φ X Y Z = assocSeries 1 X Y Z
    rw [assocSeries, assocSeries, assocUnit_of_isUnit hu fun n => mem_invariants_of_isLieAbelian _,
      assocUnit_of_isUnit isUnit_one coeff_one_mem_invariants, hs, map_one]
  unfold drinfeldStruct
  rw [ha]

omit [IsDomain k] [IsLieAbelian g] in
/-- The laws of the series are not consequences of the structure: the series `1 + ℏ x₂` is not an
associator, as it fails the pentagon relation, for every `x` that some character does not kill,
although over a domain its constraints are those of `1` when `g` is abelian and torsion, as
`ℤ/2` over `ℤ` is. -/
theorem not_isDrinfeldMonoidal_one_add_X_legι_middle (χ : g →ₗ[k] R)
    (hχ : ∀ a b : g, χ ⁅a, b⁆ = 0) (x : g) (hx : χ x ≠ 0)
    (M : MonoidalCategory (TopologicallyFreeLieModule k g)) :
    ¬ IsDrinfeldMonoidal k g (1 + PowerSeries.X * PowerSeries.C (legι k g 3 1 x)) M := fun h => by
  have h2 := congrArg (fun a => tensorChar 4 (fun i : Fin 4 => if i = 1 then χ else 0)
    (fun i a b => by split_ifs <;> simp [hχ]) (PowerSeries.coeff 1 a)) h.pentagon
  have h11 : Fin.castSuccEmb (1 : Fin 3) = (1 : Fin 4) := rfl
  have h12 : Fin.succEmb 3 (1 : Fin 3) = (2 : Fin 4) := rfl
  have e0 : (Finset.univ.filter fun i : Fin 4 => (0 : Fin 3).predAbove i = 1) =
      {2} := by decide
  have e1 : (Finset.univ.filter fun i : Fin 4 => (1 : Fin 3).predAbove i = 1) =
      {1, 2} := by decide
  have e2 : (Finset.univ.filter fun i : Fin 4 => (2 : Fin 3).predAbove i = 1) =
      {1} := by decide
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, comulAt, tensorPowerMap_apply_legι,
    legs_apply_legι, tensorChar_legι, h11, h12, e0, e1, e2] at h2
  exact hx h2

omit [IsDomain k] [IsLieAbelian g] in
/-- The counit law is no consequence of the others: the twist of `1` by `1 + ℏ x₁`, which the
counit in its second factor does not send to `1`, is not an associator, as the counit in its
middle factor does not send it to `1`, for every `x` that some character does not kill; over a
domain it satisfies the pentagon relation and has the constraints of `1` when `g` is abelian and
torsion, as `ℤ/2` over `ℤ` is. -/
theorem not_isDrinfeldMonoidal_twistedAssociator_one_add_X_legι (χ : g →ₗ[k] R)
    (hχ : ∀ a b : g, χ ⁅a, b⁆ = 0) (x : g) (hx : χ x ≠ 0)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF : (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      1 + PowerSeries.X * PowerSeries.C (legι k g 2 0 x))
    (M : MonoidalCategory (TopologicallyFreeLieModule k g)) :
    ¬ IsDrinfeldMonoidal k g (twistedAssociator k g F⁻¹ 1) M := fun h => by
  have f0 : PowerSeries.coeff 0
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by simp [hF]
  have f1 : PowerSeries.coeff 1
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = legι k g 2 0 x := by
    simp [hF]
  have i0 : PowerSeries.coeff 0 ((F⁻¹ : (PowerSeries _)ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    have e := congrArg (PowerSeries.coeff 0) F.mul_inv
    rwa [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, f0, one_mul,
      PowerSeries.coeff_one, if_pos rfl] at e
  have i1 : PowerSeries.coeff 1 ((F⁻¹ : (PowerSeries _)ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = -legι k g 2 0 x := by
    have e := congrArg (PowerSeries.coeff 1) F.mul_inv
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg one_ne_zero,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      zero_add, f0, f1, i0, one_mul, mul_one] at e
    exact eq_neg_of_add_eq_zero_left e
  have h2 := congrArg (fun a => tensorChar 2 (fun i : Fin 2 => if i = 0 then χ else 0)
    (fun i a b => by split_ifs <;> simp [hχ]) (PowerSeries.coeff 1 a)) h.map_counitAt
  have h11 : Fin.castSuccEmb (0 : Fin 2) = (0 : Fin 3) := rfl
  have h12 : Fin.succEmb 2 (0 : Fin 2) = (1 : Fin 3) := rfl
  have e0 : (Finset.univ.filter fun i : Fin 2 => (1 : Fin 3).succAbove i = 0) =
      {0} := by decide
  rw [twistedAssociator, inv_inv] at h2
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, f0, f1, i0, i1, comulAt_zero_legι_zero,
    comulAt_one_legι_zero, counitAt, tensorPowerMap_apply_legι, legs_apply_legι, tensorChar_legι,
    h11, h12, e0] at h2
  exact hx h2

end Torsion

section DrinfeldForm

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {t : g ⊗[k] g}

/-- **Drinfeld's associators given back.**  The associators of a symmetric invariant tensor `t` are
the series of the form `1 + ℏ² / 24 [t₁₂, t₂₃] + O(ℏ³)` that are the associator of a monoidal
category of topologically free modules with the braiding of `exp(ℏ t / 2)`. -/
theorem isDrinfeldAssociator_iff_exists_isDrinfeldMonoidal
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} :
    LieAlgebra.IsDrinfeldAssociator k g t Φ ↔
      LieAlgebra.IsSymmInvariantTensor k t ∧
      (PowerSeries.coeff 0 Φ = 1 ∧ PowerSeries.coeff 1 Φ = 0 ∧
        PowerSeries.coeff 2 Φ =
          algebraMap ℚ k (1 / 24) • ⁅legPair k g 3 0 1 t, legPair k g 3 1 2 t⁆) ∧
      ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
        (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
        IsDrinfeldMonoidal k g Φ M ∧
          ∀ X Y : TopologicallyFreeLieModule k g,
            HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
              (braidHom k g t X Y) :=
  ⟨fun h => ⟨h.symmInvariant, ⟨h.coeff_zero, h.coeff_one, h.coeff_two⟩, h.braided⟩,
    fun ⟨ht, ⟨h0, h1, h2⟩, M, B, hM, hB⟩ =>
      ⟨ht, hM.invariant, h0, h1, h2, hM.pentagon, M, B, hM, hB⟩⟩

/-- The values `φ(ℏ t₁₂, ℏ t₂₃)` of a Drinfeld associator in two free variables with parameter `1`,
the series of Drinfeld's twist equivalence, have this form and are the associator of a monoidal
category. -/
theorem exists_isDrinfeldMonoidal_eval {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : k) φ) (ht : LieAlgebra.IsSymmInvariantTensor k t) :
    LieAlgebra.IsDrinfeldAssociator k g t
        (Associator.eval φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) ∧
      ∃ M : MonoidalCategory (TopologicallyFreeLieModule k g),
        IsDrinfeldMonoidal k g
          (Associator.eval φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) M := by
  have h := (hφ.isAlgAssociator_eval ht).isDrinfeldAssociator ht
    (by rw [Associator.coeff_eval,
      Associator.DrinfeldSanity.component_one_of_isDrinfeldAssociator hφ, map_zero])
    (by
      rw [Associator.coeff_eval,
        Associator.DrinfeldSanity.component_two_of_isDrinfeldAssociator hφ]
      simp [Algebra.smul_def])
  obtain ⟨M, -, hM, -⟩ := h.braided
  exact ⟨h, M, hM⟩

/-- The notion is that of every quasi-bialgebra: the series `exp(ℏ a ⊗ b ⊗ d)` of an abelian Lie
algebra is the associator of a monoidal category, but when some linear form is not `0` at `a`, `b`
and `d` it does not have Drinfeld's form, whatever the tensor: its coefficient of `ℏ` is not
`0`. -/
theorem not_isDrinfeldAssociator_exp_triple [IsLieAbelian g] (a b d : g) (χ : g →ₗ[k] k)
    (hχ : χ a * χ b * χ d ≠ 0) :
    ¬ LieAlgebra.IsDrinfeldAssociator k g t
      (PowerSeries.mk fun n => algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
        (legι k g 3 0 a * legι k g 3 1 b * legι k g 3 2 d) ^ n) := fun h => by
  have h1 := congrArg (tensorChar 3 (fun _ : Fin 3 => χ) fun _ x y => by
    rw [LieModule.IsTrivial.trivial, map_zero]) h.coeff_one
  simp [tensorChar_legι] at h1
  exact hχ h1

end DrinfeldForm

end TopologicallyFreeLieModule
