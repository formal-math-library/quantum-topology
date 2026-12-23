import Canon.AlgebraicGeometry.DModule.Transfer.Reverse
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Order

/-!
# The two actions on the transfer bimodule for direct images

The densities on an open set of a real analytic manifold are a right module over the differential
operators there.  So the sections of `𝒟_{N ← M}` are a left module over the differential operators
on `N` and a right module over those on `M`.

The open sets are connected, since a differential operator on an open set with infinitely many
components need not have finite order.
-/

universe u v

open scoped Manifold ContDiff
open TopologicalSpace Set MulOpposite DerivedGeometry

noncomputable section

namespace ComplementaryLemmas

section Algebra

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {φ : B →ₐ[k] A} {X Y : Type*} [AddCommGroup X] [Module k X] [Module B X] [IsScalarTower k B X]
  [AddCommGroup Y] [Module k Y] [Module A Y] [IsScalarTower k A Y] {P : X →ₗ[k] Y}

/-- Composites with differential operators of the source. -/
theorem comp_mem_operatorsAlong (hP : P ∈ operatorsAlong φ X Y) {R : Module.End k X}
    (hR : ∃ n, IsDifferentialOperatorLE B n R) : P ∘ₗ R ∈ operatorsAlong φ X Y := by
  obtain ⟨m, hP⟩ := hP
  obtain ⟨n, hR⟩ := hR
  let := Module.compHom Y φ.toRingHom
  have : IsScalarTower k B Y :=
    ⟨fun c b y => (congrArg (· • y) (map_smul φ c b)).trans (smul_assoc c (φ b) y)⟩
  exact ⟨m + n, IsDifferentialOperatorLE.comp hP hR⟩

/-- Composites with differential operators of the target. -/
theorem operatorsAlong_comp_mem (hP : P ∈ operatorsAlong φ X Y) {S : Module.End k Y}
    (hS : ∃ n, IsDifferentialOperatorLE A n S) : S ∘ₗ P ∈ operatorsAlong φ X Y := by
  obtain ⟨m, hP⟩ := hP
  obtain ⟨n, hS⟩ := hS
  let := Module.compHom Y φ.toRingHom
  have : IsScalarTower k B Y :=
    ⟨fun c b y => (congrArg (· • y) (map_smul φ c b)).trans (smul_assoc c (φ b) y)⟩
  have h (n : ℕ) : ∀ S : Module.End k Y, IsDifferentialOperatorLE A n S →
      IsDifferentialOperatorLE B n S := by
    induction n with
    | zero => exact fun S hS b => hS (φ b)
    | succ n ih => exact fun S hS b => ih _ (hS (φ b))
  exact ⟨n + m, (h n S hS).comp hP⟩

variable (φ X Y) {R : Type*} [Ring R]

/-- A ring that acts on `X` from the right by differential operators acts from the left on the
operators from `X` to `Y`: `(r P)(x) = P(x r)`. -/
abbrev operatorsAlongLeft (ρ : Rᵐᵒᵖ →+* Module.End k X)
    (hρ : ∀ r, ∃ n, IsDifferentialOperatorLE B n (ρ r)) : Module R (operatorsAlong φ X Y) where
  smul r P := ⟨P.1 ∘ₗ ρ (op r), comp_mem_operatorsAlong P.2 (hρ (op r))⟩
  one_smul P := Subtype.ext (LinearMap.ext fun x => congrArg (fun S => P.1 (S x)) (map_one ρ))
  mul_smul r s P := Subtype.ext (LinearMap.ext fun x =>
    congrArg (fun S => P.1 (S x)) (map_mul ρ (op s) (op r)))
  smul_zero r := Subtype.ext (LinearMap.zero_comp (ρ (op r)))
  smul_add _ _ _ := rfl
  add_smul r s P := Subtype.ext (LinearMap.ext fun x =>
    (congrArg (fun S => P.1 (S x)) (map_add ρ (op r) (op s))).trans (map_add P.1 _ _))
  zero_smul P := Subtype.ext (LinearMap.ext fun x =>
    (congrArg (fun S => P.1 (S x)) (map_zero ρ)).trans (map_zero P.1))

/-- A ring that acts on `Y` from the right by differential operators acts from the right on the
operators from `X` to `Y`: `(P r)(x) = P(x) r`. -/
abbrev operatorsAlongRight (ρ : Rᵐᵒᵖ →+* Module.End k Y)
    (hρ : ∀ r, ∃ n, IsDifferentialOperatorLE A n (ρ r)) : Module Rᵐᵒᵖ (operatorsAlong φ X Y) where
  smul r P := ⟨ρ r ∘ₗ P.1, operatorsAlong_comp_mem P.2 (hρ r)⟩
  one_smul P := Subtype.ext (LinearMap.ext fun x => congrArg (fun S => S (P.1 x)) (map_one ρ))
  mul_smul r s P := Subtype.ext (LinearMap.ext fun x =>
    congrArg (fun S => S (P.1 x)) (map_mul ρ r s))
  smul_zero r := Subtype.ext (LinearMap.comp_zero (ρ r))
  smul_add r P Q := Subtype.ext (LinearMap.comp_add P.1 Q.1 (ρ r))
  add_smul r s P := Subtype.ext (LinearMap.ext fun x =>
    congrArg (fun S => S (P.1 x)) (map_add ρ r s))
  zero_smul P := Subtype.ext (LinearMap.ext fun x => congrArg (fun S => S (P.1 x)) (map_zero ρ))

end Algebra

open DensityOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M]

/-- **The right action of the differential operators on the densities**: a function acts by
multiplication, and a partial derivative of a chart by minus the partial derivative of the
coefficient in that chart. -/
def densityAction [I.Boundaryless] (U : Opens M) :
    (differentialOperatorSections I M U)ᵐᵒᵖ →ₐ[ℂ] Module.End ℂ (densitySections I M U) :=
  ((Pi.evalAlgHom ℂ (fun V : {V : Opens M // V ≤ U} => Module.End ℂ (densitySections I M V.1))
    ⟨U, le_rfl⟩).comp (densityEndomorphisms I U).val).comp (AlgHom.opComm (transpose I U))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ω N] {f : M → N} (hf : ContMDiff I J ω f) (U : Opens M)
  (V : Opens N) (h : MapsTo f U V)

/-- **The left action of the differential operators on `N`**: `(Q P)(s) = P(s Q)` for a density
`s` on `V`. -/
instance transferLeftModule [J.Boundaryless] [Fact (IsConnected (V : Set N))] :
    Module (differentialOperatorSections J N V) (transferBimoduleRev hf U V h) :=
  operatorsAlongLeft (realAnalyticPullback hf h) (densitySections J N V) (densitySections I M U)
    (densityAction V).toRingHom fun Q => exists_isDifferentialOperatorLE_transpose J
      (Fact.out : IsConnected (V : Set N)).isPreconnected Q.unop

/-- **The right action of the differential operators on `M`**: `(P R)(s) = P(s) R` for a density
`s` on `V`. -/
instance transferRightModule [I.Boundaryless] [Fact (IsConnected (U : Set M))] :
    Module (differentialOperatorSections I M U)ᵐᵒᵖ (transferBimoduleRev hf U V h) :=
  operatorsAlongRight (realAnalyticPullback hf h) (densitySections J N V) (densitySections I M U)
    (densityAction U).toRingHom fun Q => exists_isDifferentialOperatorLE_transpose I
      (Fact.out : IsConnected (U : Set M)).isPreconnected Q.unop

/-- A shortcut to the left action. -/
instance [J.Boundaryless] [Fact (IsConnected (V : Set N))] :
    SMul (differentialOperatorSections J N V) (transferBimoduleRev hf U V h) :=
  (transferLeftModule hf U V h).toDistribMulAction.toMulAction.toSMul

/-- A shortcut to the right action. -/
instance [I.Boundaryless] [Fact (IsConnected (U : Set M))] :
    SMul (differentialOperatorSections I M U)ᵐᵒᵖ (transferBimoduleRev hf U V h) :=
  (transferRightModule hf U V h).toDistribMulAction.toMulAction.toSMul

/-- The two actions commute. -/
instance [I.Boundaryless] [J.Boundaryless] [Fact (IsConnected (U : Set M))]
    [Fact (IsConnected (V : Set N))] : SMulCommClass (differentialOperatorSections J N V)
      (differentialOperatorSections I M U)ᵐᵒᵖ (transferBimoduleRev hf U V h) :=
  ⟨fun _ _ _ => rfl⟩

end ComplementaryLemmas
