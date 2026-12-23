import Canon.AlgebraicTopology.TQFT.OpenClosed.Equivariant
import Canon.RingTheory.GradedAlgebra.CrossedGroupAlgebra

open scoped TensorProduct

noncomputable section

universe u v w v' u'

namespace OpenClosedTransition

variable {K : Type w} [Field K] {B₀ : Type v} {C : ClosedStringAlgebra.{u} K}
  {A : OpenSectorAlgebra.{u} K B₀} (T : OpenClosedTransition C A)

/-- The map assigned to the index-1 interior move in which a closed string is absorbed into an
open string: `O_ab ⊗ C → O_ab`, `ψ ⊗ φ ↦ ι_a(φ) ψ`, the `C`-module structure of `O_ab`
through `ι_a`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §A.2, p. 72.
Catalogue: qt-con-algebraic-maps-assigned-to-the-open-string-index-1-interior. -/
def closedAbsorption (a b : B₀) : A.O a b ⊗[K] C.carrier →ₗ[K] A.O a b :=
  TensorProduct.lift (A.mul a a b ∘ₗ T.closedToOpen a).flip

end OpenClosedTransition

namespace OpenSectorAlgebra

variable {K : Type w} [Field K] {B₀ : Type v} (A : OpenSectorAlgebra.{u} K B₀)

/-- The map assigned to the index-1 interior move that reorganizes two open strings into two
others: `O_ab ⊗ O_cd → O_ad ⊗ O_cb`, `ψ ⊗ ψ' ↦ Σᵢ ψ ψ_i ⊗ ψ' ψ^i`, where `ψ_i` is a basis of
`O_bd` and `ψ^i ∈ O_db` its dual basis for the perfect pairing `θ_b(ψ₁ ψ₂)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §A.2, p. 72.
Catalogue: qt-con-algebraic-maps-assigned-to-the-open-string-index-1-interior. -/
def reorganization (hA : A.HasPerfectPairing) (a b c d : B₀) :
    A.O a b ⊗[K] A.O c d →ₗ[K] A.O a d ⊗[K] A.O c b :=
  haveI := hA.isPerfPair b d
  haveI := Module.IsReflexive.of_isPerfPair (A.pairing b d)
  haveI : Module.Finite K (A.O b d) := Module.instFiniteDimensionalOfIsReflexive K _
  ∑ i, TensorProduct.map ((A.mul a b d).flip (Module.finBasis K (A.O b d) i))
    ((A.mul c d b).flip
      ((A.pairing b d).flip.toPerfPair.symm ((Module.finBasis K (A.O b d)).coord i)))

end OpenSectorAlgebra

namespace EquivariantOpenClosedAlgebra

variable {K : Type w} [Field K] {G : Type v'} [Group G] {B₀ : Type v}
  (X : EquivariantOpenClosedAlgebra.{u} K G B₀)

/-- The states of an open string from `b` to `a` whose `G`-bundle has the `G`-set `T` of
trivialisations: functions `f : T → O_ab` with `f (g • t) = ρ_g (f t)`, i.e. a state read in the
trivialisation `g • t` is `ρ_g` of the state read in `t` (the associated space `T ×_G O_ab`). For a
`G`-torsor `T` (the bundle on an interval is trivial) reading in any `t` identifies it with `O_ab`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §A.4, unnumbered,
p. 84, prose.
Catalogue: qt-con-the-g-action-rho-g-on-the-open-string-space-o-ab-from-bundle. -/
def openStringStates (a b : B₀) (T : Type*) [MulAction G T] : Submodule K (T → X.O a b) where
  carrier := {f | ∀ (g : G) (t : T), f (g • t) = X.ρ a b g (f t)}
  add_mem' hf hf' g t := by simp only [Pi.add_apply, map_add, hf g t, hf' g t]
  zero_mem' g t := by simp only [Pi.zero_apply, map_zero]
  smul_mem' r f hf g t := by simp only [Pi.smul_apply, map_smul, hf g t]

/-- Reading a state of `openStringStates` in the trivialisation `t`; changing `t` to `g • t`
composes with `ρ_g`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §A.4, unnumbered,
p. 84, prose.
Catalogue: qt-con-the-g-action-rho-g-on-the-open-string-space-o-ab-from-bundle. -/
def trivializationEval (a b : B₀) {T : Type*} [MulAction G T] (t : T) :
    X.openStringStates a b T →ₗ[K] X.O a b :=
  LinearMap.proj t ∘ₗ (X.openStringStates a b T).subtype

/-- The equivariant joining map of fig. 48(i), `O_ab ⊗ O_bc → O_ac`,
`ψ ⊗ ψ' ↦ ρ_{g_a}(ψ) ρ_{g_b}(ψ')`, `g_a`, `g_b` the holonomies along the branes `a`, `b` (the
third, `g_c = g_a g_b⁻¹`, does not enter).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §A.4, unnumbered
(fig. 48(i)), p. 84, prose.
Catalogue: qt-con-the-equivariant-open-string-joining-map-o-ab-tensor-o-bc-o-a. -/
def openJoining (ga gb : G) (a b c : B₀) : X.O a b ⊗[K] X.O b c →ₗ[K] X.O a c :=
  TensorProduct.lift ((X.mul a b c).compl₂ (X.ρ b c gb) ∘ₗ X.ρ a b ga)

/-- The twisted double-twist map `π_{g,ba} : O_aa → O_bb`, `ψ ↦ Σ_μ ψ^μ ψ ρ_g(ψ_μ)`, `ψ_μ` a basis
of `O_ab` and `ψ^μ ∈ O_ba` its dual basis (7.27).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.4, unnumbered,
eqs. (7.19)-(7.27), pp. 60-62.
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
def doubleTwist (g : G) (a b : B₀) : X.O a a →ₗ[K] X.O b b :=
  ∑ μ, (X.mul b a b).flip (X.ρ a b g (Module.finBasis K (X.O a b) μ)) ∘ₗ
    X.mul b a a (X.dualVec a b μ)

/-- The `G`-twisted sewing conditions, relative to a Turaev algebra `(L, 𝒜, η, φ)` whose pieces
are identified with the closed sectors by `e g : C_g ≃ 𝒜 g` carrying `⟨·,·⟩_C` to `η`: (7.21)
`ι_{hgh⁻¹} ∘ φ_h = ρ_h ∘ ι_g`; (7.23) `ι_{g₁}(φ₁) ι_{g₂}(φ₂) = ι_{g₂g₁}(φ₂ φ₁)`; the unit
`ι_1(1) = 1_a`; (7.24) `ι_{g,a}(φ) ρ_g(ψ) = ψ ι_{g,b}(φ)` on every `O_ab`; (7.26) the Cardy
condition `ι_{g,b} ∘ ι^{g,a} = π_{g,ba}`. (7.19) is part of `X`, (7.25) defines `ι^{g,a}`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.4, unnumbered,
eqs. (7.19)-(7.27), pp. 60-62.
Catalogue: qt-def-g-twisted-sewing-conditions-for-an-equivariant-open-closed-2. -/
structure IsTwistedSewing {L : Type u'} [Ring L] [Algebra K L] (𝒜 : G → Submodule K L)
    (η : LinearMap.BilinForm K L) (φ : G →* L ≃ₐ[K] L) (e : ∀ g, X.C g ≃ₗ[K] 𝒜 g) : Prop where
  /-- The closed sector is a Turaev algebra (crossed `G`-algebra). -/
  isCrossed : IsCrossedGroupAlgebra 𝒜 η φ
  /-- `e` carries the closed pairing `C_{g⁻¹} ⊗ C_g → K` to `η`. -/
  closedPairing_eq : ∀ (g : G) (x : X.C g⁻¹) (y : X.C g),
    X.closedPairing g x y = η (e g⁻¹ x) (e g y)
  /-- (7.21) -/
  ι_equivariant : ∀ (h g : G) (a : B₀) (x : X.C g),
    X.ι (h * g * h⁻¹) a ((e _).symm ⟨φ h (e g x), isCrossed.map_mem h (e g x).2⟩) =
      X.ρ a a h (X.ι g a x)
  /-- (7.23) -/
  ι_mul : ∀ (g₁ g₂ : G) (a : B₀) (x₁ : X.C g₁) (x₂ : X.C g₂),
    X.mul a a a (X.ι g₁ a x₁) (X.ι g₂ a x₂) =
      X.ι (g₂ * g₁) a ((e _).symm ⟨e g₂ x₂ * e g₁ x₁, isCrossed.mul_mem (e g₂ x₂).2 (e g₁ x₁).2⟩)
  /-- The unit condition. -/
  ι_one : ∀ a : B₀, X.ι 1 a ((e 1).symm ⟨1, isCrossed.one_mem⟩) = X.one a
  /-- (7.24) -/
  central : ∀ (g : G) (a b : B₀) (x : X.C g) (ψ : X.O a b),
    X.mul a a b (X.ι g a x) (X.ρ a b g ψ) = X.mul a b b ψ (X.ι g b x)
  /-- (7.26)-(7.27) -/
  cardy : ∀ (g : G) (a b : B₀), X.ι g b ∘ₗ X.boundaryToBulk g a = X.doubleTwist g a b

/-- The boundary state of the gauged theory, `B_a = Σ_g ι^{g,a}(1_a) ∈ ⨁_g C_g`: the element with
`⟨φ, B_a⟩_C = θ_a(ι_{g⁻¹,a}(φ))` for `φ ∈ C_{g⁻¹}` (the disc with boundary condition `a` equals
the capped disc with `B_a` inserted).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.6, unnumbered,
p. 65, prose.
Catalogue: qt-def-boundary-state-3. -/
def boundaryState [Fintype G] (a : B₀) : DirectSum G fun g => X.C g :=
  DFinsupp.equivFunOnFintype.symm fun g => X.boundaryToBulk g a (X.one a)

end EquivariantOpenClosedAlgebra
