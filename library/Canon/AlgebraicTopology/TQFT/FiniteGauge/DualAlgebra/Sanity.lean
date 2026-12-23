/-
Tests for the dual algebra of a multiplicative line bundle over a finite groupoid.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.DualAlgebra
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra
import Canon.AlgebraicTopology.TQFT.FiniteGauge.LevelLineBundle.Sanity
import Canon.Lemmas.FiniteGauge.CocycleLineBundle
import Mathlib.Algebra.Ring.Ext

/-!
# Tests for `CategoryTheory.Groupoid.MultiplicativeLineBundle.dualAlgebra`

* the product of homogeneous elements: over composable arrows `f` and `g` it is concentrated in
  the summand of `f ≫ g`, where it is the functional which the gluing carries to the product of
  the two functionals, and over arrows which are not composable it is zero;
* the unit, the decomposition of an element into its components, and the dimension, which is the
  number of arrows;
* the product is dual to the coproduct of the coalgebra `A = ⊕ L_f` and the unit is its counit,
  under the pairing which identifies `A*` with the dual space of `A`;
* the product and the unit are those of `dualMul`, `dualOne` and `dualRing`, whose hypotheses
  hold;
* examples: for the bundle of a cocycle `c`, the components of a product of homogeneous elements
  are `(ξ η)_{f ≫ g} = c (f, g)⁻¹ ξ_f η_g`; the Pauli lines over `ℤ/2 × ℤ/2` give an algebra which
  is not commutative; over the groupoid of a group `Γ` acting on itself by conjugation, the case
  of the circle, the dimension is `|Γ|²`;
* the lines of a cocycle: for a finite group `Γ` and a normalised `3`-cocycle on it, the lines of
  `ChernSimons.Level.loopLineBundle` are glued by the transgression `τ` of the cocycle, and the
  delta functionals of the holonomy pairs multiply by
  `δ_⟨x, g₁⟩ δ_⟨g₁ x g₁⁻¹, g₂⟩ = exp (-2πi τ (x, g₂, g₁)) δ_⟨x, g₂ g₁⟩`; for the generator of
  `H³(ℤ/2; ℝ/ℤ)` the delta functional of `⟨g, g⟩` squares to minus the delta functional of
  `⟨g, 1⟩`, and for the zero cocycle no phase appears.
-/

namespace DualAlgebraSanity

open CategoryTheory TensorProduct Groupoid.MultiplicativeLineBundle

universe u v w

section General

variable {N : Type u} [Groupoid.{v} N] [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] (K : Groupoid.MultiplicativeLineBundle.{u, v, w} N)

/-- An element of `A*` which vanishes on the lines of the arrows other than `f` is the inclusion
of its component at `f`. -/
theorem eq_single {X Y : N} (f : X ⟶ Y) (ξ : K.dualAlgebra)
    (hξ : ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨X, Y, f⟩ → ξ i = 0) :
    ξ = DualAlgebra.single K f (ξ ⟨X, Y, f⟩) := by
  funext i
  by_cases h : i = ⟨X, Y, f⟩
  · subst h
    exact (DualAlgebra.single_apply_same f _).symm
  · rw [hξ i h]
    exact (DualAlgebra.single_apply_of_ne f _ h).symm

/-- The product of homogeneous elements over composable arrows (Freed–Quinn (4.1)): if `ξ` is
concentrated in the summand of `f` and `η` in the summand of `g`, then `ξ η` is concentrated in
the summand of `f ≫ g`, and its component there is the functional on `L_{f ≫ g}` whose value at
the gluing of `a ⊗ b` is `ξ_f (a) η_g (b)`.  As the gluing is an isomorphism, this determines the
product. -/
theorem mul_apply_of_homogeneous {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) (ξ η : K.dualAlgebra)
    (hξ : ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨X, Y, f⟩ → ξ i = 0)
    (hη : ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨Y, Z, g⟩ → η i = 0) :
    (∀ (a : K.line f) (b : K.line g),
        (ξ * η) ⟨X, Z, f ≫ g⟩ (K.mul rfl (a ⊗ₜ b)) = ξ ⟨X, Y, f⟩ a * η ⟨Y, Z, g⟩ b) ∧
      ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨X, Z, f ≫ g⟩ → (ξ * η) i = 0 := by
  have key : ξ * η =
      DualAlgebra.single K (f ≫ g) (K.dualGlue rfl (ξ ⟨X, Y, f⟩) (η ⟨Y, Z, g⟩)) :=
    (congrArg₂ (fun a b : K.dualAlgebra => a * b) (eq_single K f ξ hξ)
      (eq_single K g η hη)).trans (DualAlgebra.conv_single_single rfl _ _)
  refine ⟨fun a b => ?_, fun i hi => ?_⟩
  · rw [key, DualAlgebra.single_apply_same, dualGlue_apply_mul]
  · rw [key, DualAlgebra.single_apply_of_ne _ _ hi]

/-- The product of homogeneous elements over arrows which are not composable is zero. -/
theorem mul_eq_zero_of_not_composable {X Y Y' Z : N} (f : X ⟶ Y) (g : Y' ⟶ Z) (hY : Y ≠ Y')
    (ξ η : K.dualAlgebra) (hξ : ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨X, Y, f⟩ → ξ i = 0)
    (hη : ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨Y', Z, g⟩ → η i = 0) : ξ * η = 0 :=
  (congrArg₂ (fun a b : K.dualAlgebra => a * b) (eq_single K f ξ hξ)
    (eq_single K g η hη)).trans (DualAlgebra.conv_single_single_of_ne f g hY _ _)

/-- The component of the unit at an identity arrow is `1` at the unit vector.  As the line of
the identity arrow has dimension one, this determines the component. -/
theorem one_apply_id (X : N) : (1 : K.dualAlgebra) ⟨X, X, 𝟙 X⟩ (K.unit X) = 1 :=
  (LinearMap.congr_fun (DualAlgebra.one_apply_id (K := K) X) (K.unit X)).trans
    (K.dualUnit_apply_unit X)

/-- The components of the unit at the arrows which are not identities are zero. -/
theorem one_apply_of_ne {X Y : N} (g : X ⟶ Y)
    (hg : ∀ X' : N, (⟨X, Y, g⟩ : Σ X Y : N, X ⟶ Y) ≠ ⟨X', X', 𝟙 X'⟩) :
    (1 : K.dualAlgebra) ⟨X, Y, g⟩ = 0 :=
  DualAlgebra.one_apply_of_ne g hg

/-- `A*` is the direct sum of the duals of the lines: every element is the sum of the inclusions
of its components. -/
theorem eq_sum_single (ξ : K.dualAlgebra) :
    ξ = ∑ f : Σ X Y : N, X ⟶ Y, DualAlgebra.single K f.2.2 (ξ f) :=
  (DualAlgebra.sum_single ξ).symm

/-- The dimension of `A*` is the number of arrows of the groupoid. -/
theorem finrank_dualAlgebra :
    Module.finrank ℂ K.dualAlgebra = Fintype.card (Σ X Y : N, X ⟶ Y) := by
  have : ∀ f : Σ X Y : N, X ⟶ Y, Module.Finite ℂ (K.line f.2.2) :=
    fun f => Module.finite_of_finrank_eq_succ (K.line f.2.2).finrank_eq_one
  change Module.finrank ℂ (∀ f : Σ X Y : N, X ⟶ Y, Module.Dual ℂ (K.line f.2.2)) = _
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun f _ =>
    Subspace.dual_finrank_eq.trans (K.line f.2.2).finrank_eq_one, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]

/-- A property of the elements of `A*` which is additive and holds for zero and for the
homogeneous elements holds for every element. -/
theorem induction_single {P : K.dualAlgebra → Prop} (h0 : P 0)
    (hadd : ∀ ξ η, P ξ → P η → P (ξ + η))
    (hsingle : ∀ {X Y : N} (f : X ⟶ Y) (φ : Module.Dual ℂ (K.line f)),
      P (DualAlgebra.single K f φ))
    (ξ : K.dualAlgebra) : P ξ := by
  rw [eq_sum_single K ξ]
  exact Finset.sum_induction _ P hadd h0 fun f _ => hsingle f.2.2 _

/-- The pairing of `A*` with the coalgebra `A = ⊕ L_f`: an element of `A*` as the functional on
`A` which sends a family of vectors to the sum of the values of its components.  It identifies
`A*` with the dual space of `A`. -/
noncomputable def toDual : K.dualAlgebra ≃ₗ[ℂ] Module.Dual ℂ K.Sections :=
  LinearMap.lsum ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ℂ

/-- The pairing of an element of `A*` with a vector of one line is the value of its component. -/
theorem toDual_apply_single (ξ : K.dualAlgebra) (i : Σ X Y : N, X ⟶ Y) (x : K.line i.2.2) :
    toDual K ξ (Pi.single i x) = ξ i x :=
  LinearMap.lsum_piSingle ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ℂ ξ i x

omit [Fintype N] [∀ X Y : N, Fintype (X ⟶ Y)] in
/-- The value of a homogeneous element of `A*` on a vector of one line. -/
theorem single_apply_apply {X Y : N} (f : X ⟶ Y) (φ : Module.Dual ℂ (K.line f))
    (i : Σ X Y : N, X ⟶ Y) (x : K.line i.2.2) :
    DualAlgebra.single K f φ i x = φ ((Pi.single i x : K.Sections) ⟨X, Y, f⟩) := by
  by_cases h : i = ⟨X, Y, f⟩
  · subst h
    rw [DualAlgebra.single_apply_same, Pi.single_eq_same]
  · rw [DualAlgebra.single_apply_of_ne _ _ h, Pi.single_eq_of_ne (Ne.symm h), map_zero,
      LinearMap.zero_apply]

/-- The pairing with a homogeneous element: the functional evaluates the component. -/
theorem toDual_single {X Y : N} (f : X ⟶ Y) (φ : Module.Dual ℂ (K.line f)) :
    toDual K (DualAlgebra.single K f φ) =
      φ ∘ₗ LinearMap.proj (⟨X, Y, f⟩ : Σ X Y : N, X ⟶ Y) :=
  LinearMap.pi_ext fun i x =>
    (toDual_apply_single K _ i x).trans (single_apply_apply K f φ i x)

/-- A functional on `A ⊗ A` at the coproduct of a vector of `A`, as a sum over the pairs of
composable arrows. -/
theorem apply_comulTotal (T : Module.Dual ℂ (K.Sections ⊗[ℂ] K.Sections)) (a : K.Sections) :
    T (K.comulTotal a) = ∑ p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z),
      T (TensorProduct.map
        (LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ⟨_, _, p.2.2.2.1⟩)
        (LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ⟨_, _, p.2.2.2.2⟩)
        (K.comul p.2.2.2.1 p.2.2.2.2 a)) := by
  have hc : K.comulTotal a = ∑ p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z),
      TensorProduct.map
        (LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ⟨_, _, p.2.2.2.1⟩)
        (LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ⟨_, _, p.2.2.2.2⟩)
        (K.comul p.2.2.2.1 p.2.2.2.2 a) :=
    LinearMap.sum_apply _ _ _
  rw [hc, map_sum]

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The summand of a pair of composable arrows in the pairing of `ξ ⊗ η` with a coproduct. -/
theorem dualDistrib_comul {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) (φ : Module.Dual ℂ (K.line f))
    (ψ : Module.Dual ℂ (K.line g)) (a : K.Sections) :
    TensorProduct.dualDistrib ℂ _ _ (φ ⊗ₜ ψ) (K.comul f g a) =
      K.dualGlue rfl φ ψ (a ⟨X, Z, f ≫ g⟩) :=
  rfl

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
theorem dualDistrib_comul_left_zero {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z)
    (ψ : Module.Dual ℂ (K.line g)) (a : K.Sections) :
    TensorProduct.dualDistrib ℂ _ _ ((0 : Module.Dual ℂ (K.line f)) ⊗ₜ ψ) (K.comul f g a) = 0 := by
  rw [TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
theorem dualDistrib_comul_right_zero {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z)
    (φ : Module.Dual ℂ (K.line f)) (a : K.Sections) :
    TensorProduct.dualDistrib ℂ _ _ (φ ⊗ₜ (0 : Module.Dual ℂ (K.line g))) (K.comul f g a) = 0 := by
  rw [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]

/-- The pairing of `ξ ⊗ η` with the coproduct of a vector of `A`, as a sum over the pairs of
composable arrows. -/
theorem toDual_tmul_comulTotal (ξ η : K.dualAlgebra) (a : K.Sections) :
    TensorProduct.dualDistrib ℂ K.Sections K.Sections (toDual K ξ ⊗ₜ toDual K η)
        (K.comulTotal a) =
      ∑ p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z), TensorProduct.dualDistrib ℂ _ _
        (ξ ⟨_, _, p.2.2.2.1⟩ ⊗ₜ η ⟨_, _, p.2.2.2.2⟩) (K.comul p.2.2.2.1 p.2.2.2.2 a) := by
  have hR : ∀ (p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z))
      (t : K.line p.2.2.2.1 ⊗[ℂ] K.line p.2.2.2.2),
      TensorProduct.dualDistrib ℂ K.Sections K.Sections (toDual K ξ ⊗ₜ toDual K η)
        (TensorProduct.map
          (LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ⟨_, _, p.2.2.2.1⟩)
          (LinearMap.single ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ⟨_, _, p.2.2.2.2⟩)
          t) =
      TensorProduct.dualDistrib ℂ _ _ (ξ ⟨_, _, p.2.2.2.1⟩ ⊗ₜ η ⟨_, _, p.2.2.2.2⟩) t := by
    intro p t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.dualDistrib_apply,
        TensorProduct.dualDistrib_apply, LinearMap.coe_single, LinearMap.coe_single,
        toDual_apply_single, toDual_apply_single]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (apply_comulTotal K _ _).trans (Finset.sum_congr rfl fun p _ => hR p _)

omit [Fintype N] [∀ X Y : N, Fintype (X ⟶ Y)] in
/-- The summand of a pair of composable arrows vanishes for homogeneous elements unless the pair
is the pair of their arrows. -/
theorem dualDistrib_single_comul_eq_zero {X Y Y' Z X₁ Y₁ Z₁ : N} (f : X ⟶ Y) (g : Y' ⟶ Z)
    (φ : Module.Dual ℂ (K.line f)) (ψ : Module.Dual ℂ (K.line g)) (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁)
    (h : (⟨X₁, Y₁, f₁⟩ : Σ X Y : N, X ⟶ Y) ≠ ⟨X, Y, f⟩ ∨
      (⟨Y₁, Z₁, g₁⟩ : Σ X Y : N, X ⟶ Y) ≠ ⟨Y', Z, g⟩) (a : K.Sections) :
    TensorProduct.dualDistrib ℂ _ _ (DualAlgebra.single K f φ ⟨X₁, Y₁, f₁⟩ ⊗ₜ
      DualAlgebra.single K g ψ ⟨Y₁, Z₁, g₁⟩) (K.comul f₁ g₁ a) = 0 := by
  rcases h with h | h
  · rw [DualAlgebra.single_apply_of_ne f φ h]
    exact dualDistrib_comul_left_zero K f₁ g₁ _ _
  · rw [DualAlgebra.single_apply_of_ne g ψ h]
    exact dualDistrib_comul_right_zero K f₁ g₁ _ _

/-- The pairing of a product of homogeneous elements with the coalgebra `A`. -/
theorem toDual_single_mul_single {X Y Y' Z : N} (f : X ⟶ Y) (g : Y' ⟶ Z)
    (φ : Module.Dual ℂ (K.line f)) (ψ : Module.Dual ℂ (K.line g)) :
    toDual K (DualAlgebra.single K f φ * DualAlgebra.single K g ψ) =
      TensorProduct.dualDistrib ℂ K.Sections K.Sections
        (toDual K (DualAlgebra.single K f φ) ⊗ₜ toDual K (DualAlgebra.single K g ψ)) ∘ₗ
          K.comulTotal := by
  refine LinearMap.pi_ext fun h c => ?_
  refine (toDual_apply_single K _ h c).trans
    (Eq.trans ?_ (toDual_tmul_comulTotal K _ _ (Pi.single h c)).symm)
  by_cases hY : Y = Y'
  · subst hY
    refine ((congrArg (fun ζ : K.DualAlgebra => ζ h c)
      (DualAlgebra.conv_single_single rfl φ ψ)).trans
        (single_apply_apply K (f ≫ g) _ h c)).trans ?_
    symm
    refine (Finset.sum_eq_single (⟨X, Y, Z, (f, g)⟩ : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z))
      ?_ ?_).trans ?_
    · rintro ⟨X₁, Y₁, Z₁, f₁, g₁⟩ _ hp
      refine dualDistrib_single_comul_eq_zero K f g φ ψ f₁ g₁ ?_ _
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      apply hp
      obtain ⟨h1, h2⟩ := hc
      cases h1
      cases h2
      rfl
    · exact fun h' => absurd (Finset.mem_univ _) h'
    · change TensorProduct.dualDistrib ℂ _ _ (DualAlgebra.single K f φ ⟨X, Y, f⟩ ⊗ₜ
        DualAlgebra.single K g ψ ⟨Y, Z, g⟩) (K.comul f g (Pi.single h c)) = _
      rw [DualAlgebra.single_apply_same f φ, DualAlgebra.single_apply_same g ψ]
      rfl
  · refine (congrArg (fun ζ : K.DualAlgebra => ζ h c)
      (DualAlgebra.conv_single_single_of_ne f g hY φ ψ)).trans ?_
    symm
    refine Finset.sum_eq_zero ?_
    rintro ⟨X₁, Y₁, Z₁, f₁, g₁⟩ _
    refine dualDistrib_single_comul_eq_zero K f g φ ψ f₁ g₁ ?_ _
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hY ((congrArg (fun s : Σ X Y : N, X ⟶ Y => s.2.1) hc.1).symm.trans
      (congrArg Sigma.fst hc.2))

/-- The product of `A*` is dual to the coproduct of the coalgebra `A = ⊕ L_f` (Freed–Quinn
(4.1)): the pairing of `ξ η` with a vector `a` is the pairing of `ξ ⊗ η` with the coproduct of
`a`.  Over the groupoid of a group `Γ` acting on itself by conjugation, `A` is the coalgebra
`DijkgraafWitten.CircleCoalgebra` of the circle. -/
theorem toDual_mul (ξ η : K.dualAlgebra) :
    toDual K (ξ * η) =
      TensorProduct.dualDistrib ℂ K.Sections K.Sections (toDual K ξ ⊗ₜ toDual K η) ∘ₗ
        K.comulTotal := by
  revert η
  refine induction_single K (P := fun ξ => ∀ η : K.dualAlgebra, toDual K (ξ * η) =
    TensorProduct.dualDistrib ℂ K.Sections K.Sections (toDual K ξ ⊗ₜ toDual K η) ∘ₗ
      K.comulTotal) ?_ ?_ ?_ ξ
  · intro η
    rw [zero_mul, map_zero, TensorProduct.zero_tmul, map_zero, LinearMap.zero_comp]
  · intro ξ₁ ξ₂ h₁ h₂ η
    rw [add_mul, map_add, h₁ η, h₂ η, map_add, TensorProduct.add_tmul, map_add,
      LinearMap.add_comp]
  · intro X Y f φ η
    refine induction_single K (P := fun η : K.dualAlgebra =>
      toDual K (DualAlgebra.single K f φ * η) =
        TensorProduct.dualDistrib ℂ K.Sections K.Sections
          (toDual K (DualAlgebra.single K f φ) ⊗ₜ toDual K η) ∘ₗ K.comulTotal) ?_ ?_ ?_ η
    · rw [mul_zero, map_zero, TensorProduct.tmul_zero, map_zero, LinearMap.zero_comp]
    · intro η₁ η₂ h₁ h₂
      rw [mul_add, map_add, h₁, h₂, map_add, TensorProduct.tmul_add, map_add,
        LinearMap.add_comp]
    · intro Y' Z g ψ
      exact toDual_single_mul_single K f g φ ψ

/-- The unit of `A*` is the counit of the coalgebra `A`. -/
theorem toDual_one : toDual K 1 = K.counit := by
  rw [show (1 : K.dualAlgebra) = ∑ X : N, DualAlgebra.single K (𝟙 X) (K.dualUnit X) from rfl,
    map_sum, Groupoid.MultiplicativeLineBundle.counit]
  exact Finset.sum_congr rfl fun X _ => toDual_single K (𝟙 X) (K.dualUnit X)

/-- The composite of `φ ⊗ ψ` with the product of `ℂ`, as a functional on a tensor product. -/
theorem lid_comp_map {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
    [Module ℂ M'] (φ : Module.Dual ℂ M) (ψ : Module.Dual ℂ M') :
    (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map φ ψ =
      TensorProduct.dualDistrib ℂ M M' (φ ⊗ₜ ψ) :=
  TensorProduct.ext' fun a b => by simp [TensorProduct.dualDistrib_apply]

/-- The product `dualMul` of two families of functionals, as a sum over the pairs of composable
arrows. -/
theorem dualMul_apply (ξ η : K.DualSections) :
    K.dualMul ξ η = ∑ p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z),
      Pi.single (⟨_, _, p.2.2.2.1 ≫ p.2.2.2.2⟩ : Σ X Y : N, X ⟶ Y)
        (TensorProduct.dualDistrib ℂ _ _ (ξ ⟨_, _, p.2.2.2.1⟩ ⊗ₜ η ⟨_, _, p.2.2.2.2⟩) ∘ₗ
          (K.mul rfl).symm.toLinearMap) := by
  rw [Groupoid.MultiplicativeLineBundle.dualMul, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← lid_comp_map]
  rfl

/-- The product `dualMul` is dual to the coproduct of the coalgebra `A` as well. -/
theorem lsum_dualMul (ξ η : K.DualSections) (a : K.Sections) :
    LinearMap.lsum ℂ (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) ℂ (K.dualMul ξ η) a =
      ∑ p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z), TensorProduct.dualDistrib ℂ _ _
        (ξ ⟨_, _, p.2.2.2.1⟩ ⊗ₜ η ⟨_, _, p.2.2.2.2⟩) (K.comul p.2.2.2.1 p.2.2.2.2 a) := by
  rw [dualMul_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ =>
    LinearMap.congr_fun (toDual_single K (p.2.2.2.1 ≫ p.2.2.2.2) _) a

/-- The product of `A*` is the product `dualMul`. -/
theorem dualMul_eq_mul (ξ η : K.dualAlgebra) : K.dualMul ξ η = ξ * η :=
  (toDual K).injective (LinearMap.ext fun a =>
    (lsum_dualMul K ξ η a).trans ((toDual_tmul_comulTotal K ξ η a).symm.trans
      (LinearMap.congr_fun (toDual_mul K ξ η) a).symm))

/-- The unit of `A*` is the element `dualOne`. -/
theorem dualOne_eq_one : K.dualOne = (1 : K.dualAlgebra) :=
  rfl

/-- The hypotheses of `dualRing` hold: `dualMul` is associative and `dualOne` is a unit for
it. -/
theorem dualRing_hypotheses :
    (∀ ξ η ζ, K.dualMul (K.dualMul ξ η) ζ = K.dualMul ξ (K.dualMul η ζ)) ∧
      (∀ η, K.dualMul K.dualOne η = η) ∧ ∀ ξ, K.dualMul ξ K.dualOne = ξ := by
  refine ⟨fun (ξ η ζ : K.dualAlgebra) => ?_, fun (η : K.dualAlgebra) => ?_,
    fun (ξ : K.dualAlgebra) => ?_⟩
  · exact (dualMul_eq_mul K (K.dualMul ξ η) ζ).trans
      ((congrArg (fun t : K.dualAlgebra => t * ζ) (dualMul_eq_mul K ξ η)).trans
        ((_root_.mul_assoc ξ η ζ).trans ((congrArg (fun t : K.dualAlgebra => ξ * t)
          (dualMul_eq_mul K η ζ)).symm.trans (dualMul_eq_mul K ξ (K.dualMul η ζ)).symm)))
  · exact (dualMul_eq_mul K K.dualOne η).trans (one_mul η)
  · exact (dualMul_eq_mul K ξ K.dualOne).trans (mul_one ξ)

end General

section Examples

variable {N : Type u} [Groupoid.{v} N] [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)]

/-- Example (the bundle of a circle-valued cocycle `c`): every line is `ℂ`, so that a functional
on a line is a number, its value at `1`, and the product of homogeneous elements over composable
arrows `f` and `g` is the product of the numbers divided by the cocycle:
`(ξ η)_{f ≫ g} = c (f, g)⁻¹ ξ_f η_g`. -/
theorem ofCocycle_mul_apply (c : CircleCocycle N) {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z)
    (ξ η : (ofCocycle c).dualAlgebra)
    (hξ : ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨X, Y, f⟩ → ξ i = 0)
    (hη : ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨Y, Z, g⟩ → η i = 0) :
    (ξ * η) ⟨X, Z, f ≫ g⟩ (1 : ℂ) =
      ((c.1 f g : ℂ))⁻¹ * (ξ ⟨X, Y, f⟩ (1 : ℂ) * η ⟨Y, Z, g⟩ (1 : ℂ)) := by
  have h := (mul_apply_of_homogeneous (ofCocycle c) f g ξ η hξ hη).1
    (((c.1 f g : ℂ))⁻¹ • (1 : ℂ)) (1 : ℂ)
  have hm : (ofCocycle c).mul (rfl : f ≫ g = f ≫ g)
      ((((c.1 f g : ℂ))⁻¹ • (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) := by
    change (c.1 f g : ℂ) * (((c.1 f g : ℂ))⁻¹ • (1 : ℂ) * 1) = 1
    rw [smul_eq_mul, mul_one, mul_one, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  have hs : ξ ⟨X, Y, f⟩ (((c.1 f g : ℂ))⁻¹ • (1 : ℂ)) =
      ((c.1 f g : ℂ))⁻¹ * ξ ⟨X, Y, f⟩ (1 : ℂ) :=
    map_smul (ξ ⟨X, Y, f⟩) _ _
  exact (congrArg ((ξ * η) ⟨X, Z, f ≫ g⟩) hm).symm.trans
    (h.trans ((congrArg (· * η ⟨Y, Z, g⟩ (1 : ℂ)) hs).trans (mul_assoc _ _ _)))

/-- Example (the trivial bundle, the theory without twist): the product of homogeneous elements
over composable arrows is the product of numbers, `(ξ η)_{f ≫ g} = ξ_f η_g`. -/
theorem trivial_mul_apply {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z)
    (ξ η : (Groupoid.MultiplicativeLineBundle.trivial N).dualAlgebra)
    (hξ : ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨X, Y, f⟩ → ξ i = 0)
    (hη : ∀ i : Σ X Y : N, X ⟶ Y, i ≠ ⟨Y, Z, g⟩ → η i = 0) :
    (ξ * η) ⟨X, Z, f ≫ g⟩ (1 : ℂ) = ξ ⟨X, Y, f⟩ (1 : ℂ) * η ⟨Y, Z, g⟩ (1 : ℂ) := by
  have h := ofCocycle_mul_apply ⟨fun _ _ => 1, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    f g ξ η hξ hη
  rwa [show ((1 : Circle) : ℂ) = 1 from Circle.coe_one, inv_one, one_mul] at h

/-- Example (the Pauli lines over `ℤ/2 × ℤ/2` acting on itself by conjugation, a twisted theory
of an abelian group): the dual algebra is not commutative. -/
theorem pauli_not_commutative : ∃ ξ η : pauli.dualAlgebra, ξ * η ≠ η * ξ := by
  let x : ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2)) :=
    ⟨(), (1 : Multiplicative (ZMod 2 × ZMod 2))⟩
  have hx : ∀ g : Multiplicative (ZMod 2 × ZMod 2),
      ConjAct.toConjAct g • (1 : Multiplicative (ZMod 2 × ZMod 2)) = 1 := fun g => smul_one _
  let u : x ⟶ x := ⟨ConjAct.toConjAct (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)), hx _⟩
  let v : x ⟶ x := ⟨ConjAct.toConjAct (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)), hx _⟩
  have hc : ConjAct.toConjAct (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) *
      ConjAct.toConjAct (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) =
      ConjAct.toConjAct (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) *
        ConjAct.toConjAct (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) := by
    rw [← map_mul ConjAct.toConjAct, ← map_mul ConjAct.toConjAct, mul_comm]
  have hvu : v ≫ u = u ≫ v := Subtype.ext hc
  have e1 : pauli.mul (rfl : u ≫ v = u ≫ v) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) := by
    change (signCircle (pauliSign (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
      (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))) : ℂ) * ((1 : ℂ) * 1) = 1
    rw [show pauliSign (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
      (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) = 1 by decide, map_one, Circle.coe_one,
      mul_one, mul_one]
  have e2 : pauli.mul hvu ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (-1 : ℂ) := by
    change (signCircle (pauliSign (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) : ℂ) * ((1 : ℂ) * 1) = -1
    rw [show pauliSign (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) = -1 by decide, signCircle_neg_one,
      mul_one, mul_one]
    simp
  refine ⟨DualAlgebra.single pauli u LinearMap.id, DualAlgebra.single pauli v LinearMap.id,
    fun h => ?_⟩
  have h1 : pauli.dualGlue (rfl : u ≫ v = u ≫ v) LinearMap.id LinearMap.id =
      pauli.dualGlue hvu LinearMap.id LinearMap.id := by
    have := congrArg (fun ζ : pauli.DualAlgebra => ζ ⟨x, x, u ≫ v⟩)
      ((DualAlgebra.conv_single_single (K := pauli) rfl LinearMap.id LinearMap.id).symm.trans
        (h.trans (DualAlgebra.conv_single_single (K := pauli) hvu LinearMap.id LinearMap.id)))
    exact (DualAlgebra.single_apply_same (K := pauli) (u ≫ v) _).symm.trans
      (this.trans (DualAlgebra.single_apply_same (K := pauli) (u ≫ v) _))
  have h2 := pauli.dualGlue_apply_mul (rfl : u ≫ v = u ≫ v) LinearMap.id LinearMap.id
    (1 : ℂ) (1 : ℂ)
  have h3 := pauli.dualGlue_apply_mul hvu LinearMap.id LinearMap.id (1 : ℂ) (1 : ℂ)
  have h4 : pauli.dualGlue hvu LinearMap.id LinearMap.id (1 : ℂ) = (1 : ℂ) :=
    (LinearMap.congr_fun h1 (1 : ℂ)).symm.trans
      ((congrArg (pauli.dualGlue (rfl : u ≫ v = u ≫ v) LinearMap.id LinearMap.id) e1).symm.trans
        (h2.trans (mul_one _)))
  have h5 : pauli.dualGlue hvu LinearMap.id LinearMap.id (-(1 : ℂ)) = (1 : ℂ) :=
    (congrArg (pauli.dualGlue hvu LinearMap.id LinearMap.id) e2).symm.trans
      (h3.trans (mul_one _))
  have h6 : pauli.dualGlue hvu LinearMap.id LinearMap.id (-(1 : ℂ)) = -(1 : ℂ) :=
    (map_neg (pauli.dualGlue hvu LinearMap.id LinearMap.id) (1 : ℂ)).trans (congrArg Neg.neg h4)
  have h7 : (1 : ℂ) = -1 := h5.symm.trans h6
  norm_num at h7

/-- The arrows of the groupoid of a group `Γ` acting on itself by conjugation are the pairs
`(x, g)`, for the arrow `g : x ⟶ g x g⁻¹`. -/
def conjArrowEquiv (Γ : Type u) [Group Γ] : (Σ X Y : ConjGroupoid Γ, X ⟶ Y) ≃ Γ × Γ where
  toFun f := (f.1.back, ConjAct.ofConjAct f.2.2.val)
  invFun p := ⟨⟨(), p.1⟩, ⟨(), ConjAct.toConjAct p.2 • p.1⟩, ⟨ConjAct.toConjAct p.2, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, y⟩, ⟨g, hg⟩⟩
    change ConjAct Γ at g
    change @HSMul.hSMul (ConjAct Γ) Γ Γ _ g x = y at hg
    subst hg
    rfl
  right_inv _ := rfl

/-- The case of the circle: over the groupoid of a finite group `Γ` acting on itself by
conjugation, whose arrows are the classes of `Γ`-bundles over the cylinder, the dimension of the
dual algebra is `|Γ|²`. -/
theorem finrank_dualAlgebra_conjGroupoid {Γ : Type u} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (K : Groupoid.MultiplicativeLineBundle.{u, u, w} (ConjGroupoid Γ)) :
    Module.finrank ℂ K.dualAlgebra = Fintype.card Γ ^ 2 := by
  exact (finrank_dualAlgebra K).trans (Fintype.card_eq_nat_card.trans
    ((Nat.card_congr (conjArrowEquiv Γ)).trans
      (by rw [Nat.card_prod, Nat.card_eq_fintype_card, sq])))

end Examples

section Level

open LevelLineBundleSanity

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- The delta functional of a holonomy pair, for the lines of the gauge theory of a finite group
`Γ` with a normalised `3`-cocycle, the level `ℓ`: the element of the dual algebra of
`ℓ.loopLineBundle` whose component on the line `ℂ` of the arrow `f` is the identity of `ℂ`, and
whose components on the lines of the other arrows are zero. -/
noncomputable def levelDelta (ℓ : ChernSimons.Level Γ) {X Y : ConjGroupoid Γ} (f : X ⟶ Y) :
    ℓ.loopLineBundle.dualAlgebra :=
  DualAlgebra.single ℓ.loopLineBundle f LinearMap.id

/-- The lines of a cocycle (Freed–Quinn (4.1) for the lines of the gauge theory of a finite group
`Γ` with a normalised `3`-cocycle, the level `ℓ`).  The lines of `ℓ.loopLineBundle` over the
holonomy pairs are glued by the phase `exp (2πi τ)`, where `τ` is the transgression of the
cocycle to the groupoid of `Γ` acting on itself by conjugation.  In the dual algebra the delta
functionals of composable pairs `f = ⟨x, g₁⟩` and `g = ⟨g₁ x g₁⁻¹, g₂⟩` multiply to the delta
functional of the composite `⟨x, g₂ g₁⟩` divided by that phase:
`δ_f δ_g = exp (-2πi τ (x, g₂, g₁)) δ_{f ≫ g}`.  The delta functionals form a basis, so this
determines the product. -/
theorem levelDelta_mul_levelDelta (ℓ : ChernSimons.Level Γ) {X Y Z : ConjGroupoid Γ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    levelDelta ℓ f * levelDelta ℓ g =
      ((AddCircle.toCircle (ℓ.transgression X.back (ConjAct.ofConjAct g.val)
        (ConjAct.ofConjAct f.val)) : Circle) : ℂ)⁻¹ • levelDelta ℓ (f ≫ g) := by
  set c : ℂ := ((AddCircle.toCircle (ℓ.transgression X.back (ConjAct.ofConjAct g.val)
        (ConjAct.ofConjAct f.val)) : Circle) : ℂ) with hc
  have hc0 : c ≠ 0 := Circle.coe_ne_zero _
  have hg : ℓ.loopLineBundle.dualGlue (rfl : f ≫ g = f ≫ g) LinearMap.id LinearMap.id =
      c⁻¹ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    refine ℓ.loopLineBundle.dual_ext_mul (rfl : f ≫ g = f ≫ g) fun a b => ?_
    refine (dualGlue_apply_mul ℓ.loopLineBundle rfl LinearMap.id LinearMap.id a b).trans ?_
    show @id ℂ a * @id ℂ b = c⁻¹ * (c * (@id ℂ a * @id ℂ b))
    rw [inv_mul_cancel_left₀ hc0]
  exact (DualAlgebra.conv_single_single (K := ℓ.loopLineBundle) rfl LinearMap.id
    LinearMap.id).trans ((congrArg (DualAlgebra.single ℓ.loopLineBundle (f ≫ g)) hg).trans
      (map_smul _ _ _))

/-- The delta functionals of holonomy pairs which are not composable multiply to zero. -/
theorem levelDelta_mul_levelDelta_of_ne (ℓ : ChernSimons.Level Γ) {X Y Y' Z : ConjGroupoid Γ}
    (f : X ⟶ Y) (g : Y' ⟶ Z) (hY : Y ≠ Y') : levelDelta ℓ f * levelDelta ℓ g = 0 :=
  DualAlgebra.conv_single_single_of_ne f g hY _ _

/-- In the groupoid of `ℤ/2` acting on itself by conjugation, the arrow `⟨g, g⟩` of the
generator `g`, a loop at the object `g`, composed with itself is the identity arrow `⟨g, 1⟩`. -/
theorem loop_comp_loop : loop g2 g2 ≫ loop g2 g2 = 𝟙 (pt g2) := by
  refine Subtype.ext ?_
  rw [ActionCategory.comp_val, ActionCategory.id_val]
  change ConjAct.toConjAct g2 * ConjAct.toConjAct g2 = 1
  rw [← map_mul, show g2 * g2 = 1 by decide, map_one]

/-- Example (the double semion): for the gauge group `ℤ/2` with the cocycle
`ω (a, b, c) = abc / 2`, the generator of `H³(ℤ/2; ℝ/ℤ)`, the product of the dual algebra is
twisted by a sign.  The delta functional of the holonomy pair `⟨g, g⟩` of the generator `g`
squares to minus the delta functional of `⟨g, 1⟩`: the transgression of the cocycle at
`(g, g, g)` is `-1/2`. -/
theorem semion_levelDelta_mul_self :
    levelDelta semionLevel (loop g2 g2) * levelDelta semionLevel (loop g2 g2) =
      -levelDelta semionLevel (𝟙 (pt g2)) := by
  have h := levelDelta_mul_levelDelta semionLevel (loop g2 g2) (loop g2 g2)
  have hτ : semionLevel.transgression (pt g2).back (ConjAct.ofConjAct (loop g2 g2).val)
      (ConjAct.ofConjAct (loop g2 g2).val) = -toC2 1 := semion_transgression
  rw [hτ, toCircle_neg_half, loop_comp_loop] at h
  rw [h, inv_neg, inv_one, neg_smul, one_smul]

/-- Example (the theory without twist): for the zero cocycle on a finite group the delta
functionals of composable holonomy pairs multiply to the delta functional of the composite,
with no phase.  For `ℤ/2` the delta functional of `⟨g, g⟩` then squares to plus the delta
functional of `⟨g, 1⟩`, against the minus sign of the double semion. -/
theorem zeroLevel_levelDelta_mul_levelDelta {X Y Z : ConjGroupoid Γ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    levelDelta (zeroLevel Γ) f * levelDelta (zeroLevel Γ) g = levelDelta (zeroLevel Γ) (f ≫ g) := by
  have h := levelDelta_mul_levelDelta (zeroLevel Γ) f g
  have hτ : (zeroLevel Γ).transgression X.back (ConjAct.ofConjAct g.val)
      (ConjAct.ofConjAct f.val) = 0 := by
    simp only [ChernSimons.Level.transgression, zeroLevel, sub_self]
  rw [hτ, AddCircle.toCircle_zero, Circle.coe_one, inv_one, one_smul] at h
  exact h

/-- The untwisted value at the same arrows as the double semion: for the zero cocycle on `ℤ/2`
the delta functional of `⟨g, g⟩` squares to plus the delta functional of `⟨g, 1⟩`. -/
theorem zeroLevel_levelDelta_mul_self :
    levelDelta (zeroLevel (Multiplicative (ZMod 2))) (loop g2 g2) *
        levelDelta (zeroLevel (Multiplicative (ZMod 2))) (loop g2 g2) =
      levelDelta (zeroLevel (Multiplicative (ZMod 2))) (𝟙 (pt g2)) := by
  have h := zeroLevel_levelDelta_mul_levelDelta (Γ := Multiplicative (ZMod 2)) (loop g2 g2)
    (loop g2 g2)
  rwa [loop_comp_loop] at h

end Level

end DualAlgebraSanity
