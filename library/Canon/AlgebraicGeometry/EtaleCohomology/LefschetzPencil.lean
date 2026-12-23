import Canon.AlgebraicGeometry.Perverse.Mixed
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.PicardGroup

universe v₁ u₁ v u

open TensorProduct CategoryTheory Limits

noncomputable section

namespace LinearMap.BilinMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The isometry group `Aut(M, B) = {g ∈ GL(M) | B(gx, gy) = B(x, y) for all x, y}` of a bilinear
map `B : M × M → N`; for the intersection form on `Ev(Y)` it is Deligne's `G` (symplectic for `n`
odd, orthogonal for `n` even).
See more: Deligne, La conjecture de Weil. II, §4.4, unnumbered (opening paragraph).
Catalogue: rt-con-g-automorphism-group-vanishing-cohomology. -/
def isometryGroup (B : LinearMap.BilinMap R M N) : Subgroup (M ≃ₗ[R] M) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {_ h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} hg x y := by
    have := hg (g.symm x) (g.symm y)
    simp only [LinearEquiv.apply_symm_apply] at this
    exact this.symm

end LinearMap.BilinMap

namespace AlgebraicGeometry.LefschetzPencil

/-- For `n = m + m`, the Tate twist of the form `ψ : Hⁿ × Hⁿ → R(-n)`: the `R`-valued form on
`Hⁿ(m) = Hⁿ ⊗ ⨂ᵐ R(1)`, `(x ⊗ a, y ⊗ b) ↦ ψ(x, y)(a ⊗ b)`; the vanishing cycles lie in `Hⁿ(m)`.
See more: Deligne, La conjecture de Weil. II, §4.4.8, unnumbered.
Catalogue: rt-con-tate-twist-intersection-form-normalised-vanishing-cycles. -/
def tateTwistForm {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommGroup L]
    [Module R L] {n : ℕ} (ψ : H →ₗ[R] H →ₗ[R] Module.Dual R (⨂[R]^n L)) (m : ℕ)
    (h : m + m = n) : LinearMap.BilinForm R (H ⊗[R] ⨂[R]^m L) :=
  TensorProduct.curry <| contractLeft R (⨂[R]^n L) ∘ₗ
    TensorProduct.map (TensorProduct.lift ψ) ((TensorPower.cast R L h).toLinearMap ∘ₗ
      (TensorPower.mulEquiv : ⨂[R]^m L ⊗[R] ⨂[R]^m L ≃ₗ[R] ⨂[R]^(m + m) L).toLinearMap) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R H (⨂[R]^m L) H (⨂[R]^m L)).toLinearMap

/-- The cohomological data of a Lefschetz pencil `f : X → D` of relative dimension `n` at a base
point `u ∈ U = D - S`: `Hⁿ(X_u)`; for each critical point `t ∈ S`, `Hⁿ(X_{η̄_t})` and its
vanishing cycle `δ_t ∈ Hⁿ(X_{η̄_t})(n')`, `n' = ⌊n/2⌋` (up to sign); `π₁(U, u)` acting on
`Hⁿ(X_u)`; the paths on `U` from `u` to `η̄_t`, a `π₁(U, u)`-set, with their transport
isomorphisms; the local monodromy `σ_c = c⁻¹σ_t c ∈ π₁(U, u)` along each path `c`; and the
intersection form `Tr(x ∪ y) ∈ R(-n)`, `(-1)ⁿ`-symmetric, respected by `π₁(U, u)` and, by Poincaré
duality, non-degenerate modulo torsion. For `n = 2m` the Picard–Lefschetz law
`σ_c y = y + (-1)^(m+1)(y, δ_c)δ_c` holds on `Hⁿ(X_u)(m)`, `(,)` the Tate-twisted form, with
`(δ_c, δ_c) = (-1)ᵐ·2`; for `n = 2m + 1` the datum carries the generator `t_ℓ(σ_t)` of `R(1)` and
the law `σ_c y = y + (-1)^(m+1)(y, δ_c)(δ_c ⊗ t_ℓ(σ_t))` holds on `Hⁿ(X_u)(m + 1)`; the sign is
`(-1)^((n+1)(n+2)/2)` of SGA 7 XV 3.4; `R(1)` is invertible. The scheme itself is no part of the
data, and not every such datum need come from a pencil.
See more: Deligne, La conjecture de Weil. II, Définition (4.2.4)(i); (4.2.1); 4.4.8; Katz, L-functions
and monodromy: four lectures on Weil II.
Catalogue: rt-def-set-vanishing-cycles. -/
structure VanishingCycleData (R : Type u) [CommRing R] (n : ℕ) where
  /-- The Tate module `R(1)`; `R(m) = ⨂ᵐ R(1)`. -/
  L : Type u
  [addCommGroupL : AddCommGroup L]
  [moduleL : Module R L]
  /-- `R(1)` is invertible (locally free of rank one), as `ℤ_ℓ(1)`, `ℚ_ℓ(1)`, `μ_{ℓᵐ}` are. -/
  [invertibleL : Module.Invertible R L]
  /-- `Hⁿ(X_u)`, the cohomology of the fibre at the base point. -/
  H : Type u
  [addCommGroupH : AddCommGroup H]
  [moduleH : Module R H]
  /-- `Hⁿ(X_u)` is finitely generated. -/
  [finiteH : Module.Finite R H]
  /-- The critical locus `S`. -/
  S : Type u
  /-- `Hⁿ(X_{η̄_t})`, `η̄_t` a generic geometric point of the henselisation `D_(t)`. -/
  Hloc : S → Type u
  [addCommGroupHloc : ∀ t, AddCommGroup (Hloc t)]
  [moduleHloc : ∀ t, Module R (Hloc t)]
  /-- The vanishing cycle `δ_t ∈ Hⁿ(X_{η̄_t})(n')`, `n' = ⌊n/2⌋`, defined up to sign. -/
  δ : ∀ t, Hloc t ⊗[R] ⨂[R]^(n / 2) L
  /-- The fundamental group `π₁(U, u)`. -/
  π : Type u
  [group : Group π]
  /-- The monodromy action of `π₁(U, u)` on `Hⁿ(X_u)`. -/
  ρ : π →* (H ≃ₗ[R] H)
  /-- The paths on `U` from `u` to `η̄_t`. -/
  Path : S → Type u
  /-- Loops at `u` act on paths by composition. -/
  [pathAction : ∀ t, MulAction π (Path t)]
  /-- `U` is connected: some path reaches `η̄_t`. -/
  nonempty_path : ∀ t, Nonempty (Path t)
  /-- Two paths from `u` to `η̄_t` differ by a loop at `u`. -/
  isPretransitive : ∀ t, MulAction.IsPretransitive π (Path t)
  /-- The transport `c_* : Hⁿ(X_{η̄_t}) ≃ Hⁿ(X_u)` along a path `c`. -/
  transport : ∀ t, Path t → (Hloc t ≃ₗ[R] H)
  /-- Transport along `γ ∘ c` is `ρ(γ) ∘ c_*`. -/
  transport_smul : ∀ t (γ : π) (c : Path t) (x : Hloc t),
    transport t (γ • c) x = ρ γ (transport t c x)
  /-- The local monodromy `σ_c = c⁻¹σ_t c ∈ π₁(U, u)` along a path `c` from `u` to `η̄_t`, `σ_t`
  a generator of the tame inertia at `t`. -/
  localMonodromy : ∀ t, Path t → π
  /-- Along `γ ∘ c` the local monodromy is conjugated by `γ`. -/
  localMonodromy_smul : ∀ t (γ : π) (c : Path t),
    localMonodromy t (γ • c) = γ * localMonodromy t c * γ⁻¹
  /-- The intersection form `(x, y) = Tr(x ∪ y)`, valued in `R(-n) = Hom(⨂ⁿ R(1), R)`. -/
  form : H →ₗ[R] H →ₗ[R] Module.Dual R (⨂[R]^n L)
  /-- Graded commutativity of the cup product: `(y, x) = (-1)ⁿ(x, y)`. -/
  form_swap : ∀ x y, form y x = (-1 : R) ^ n • form x y
  /-- Poincaré duality: a class orthogonal to every class is a torsion class. So the form is
  non-degenerate for `R = ℚ_ℓ`, and it is so modulo torsion for `R = ℤ_ℓ`. -/
  ker_form_le : LinearMap.ker form ≤ Submodule.torsion R H
  /-- `π₁(U, u)` respects the intersection form. -/
  form_ρ : ∀ (γ : π) (x y : H), form (ρ γ x) (ρ γ y) = form x y
  /-- Picard–Lefschetz for `n = 2m` even: on `Hⁿ(X_u)(m)`, with the Tate-twisted form `(,)`,
  `σ_c y = y + (-1)^(m+1)(y, δ_c)δ_c`, `δ_c = c_*(δ_t)`: the reflection in `δ_c`, as
  `(δ_c, δ_c) = (-1)ᵐ·2` (`tateTwistForm_δ_self`). For `n` odd the hypothesis `m + m = n` fails
  and nothing is asserted. -/
  rTensor_localMonodromy : ∀ t (c : Path t) (h : n / 2 + n / 2 = n)
    (y : H ⊗[R] ⨂[R]^(n / 2) L),
    (ρ (localMonodromy t c)).rTensor _ y = y +
      ((-1) ^ (n / 2 + 1) * tateTwistForm form (n / 2) h y ((transport t c).rTensor _ (δ t))) •
        (transport t c).rTensor _ (δ t)
  /-- Normalisation of the vanishing cycles for `n = 2m` even (Picard–Lefschetz, SGA 7 XV;
  Weil II (4.2.1), 4.4.8): `(δ_c, δ_c) = (-1)ᵐ·2` for the Tate-twisted form. For `n` odd the
  hypothesis `m + m = n` fails and nothing is asserted. -/
  tateTwistForm_δ_self : ∀ t (c : Path t) (h : n / 2 + n / 2 = n),
    tateTwistForm form (n / 2) h ((transport t c).rTensor _ (δ t))
      ((transport t c).rTensor _ (δ t)) = (-1) ^ (n / 2) * 2
  /-- The value `t_ℓ(σ_t) ∈ R(1)` of the tame character `t_ℓ : I_t → R(1)` at the generator `σ_t`
  of the tame inertia at `t`. -/
  tameGen : S → ⨂[R]^1 L
  /-- `t_ℓ(σ_t)` generates `R(1)` (`σ_t` generates the tame inertia, `t_ℓ` is onto). -/
  span_tameGen : ∀ t, Submodule.span R {tameGen t} = ⊤
  /-- Picard–Lefschetz for `n = 2m + 1` odd: on `Hⁿ(X_u)(m + 1)`,
  `σ_c y = y + (-1)^(m+1)(y, δ_c)(δ_c ⊗ t_ℓ(σ_t))`, `δ_c = c_*(δ_t)`, where `(,)` pairs
  `Hⁿ(m + 1)` with `Hⁿ(m)`, `(x ⊗ a, x' ⊗ b) ↦ (x, x')(a ⊗ b)`, and `δ_c ⊗ t_ℓ(σ_t) ∈ Hⁿ(m + 1)`;
  `(-1)^(m+1) = (-1)^((n+1)(n+2)/2)`, the sign of SGA 7 XV 3.4 (Weil II (4.2.1): `±`). For `n`
  even the hypothesis `m + 1 + m = n` fails and nothing is asserted. -/
  rTensor_localMonodromy_odd : ∀ t (c : Path t) (h : n / 2 + 1 + n / 2 = n)
    (y : H ⊗[R] ⨂[R]^(n / 2 + 1) L),
    (ρ (localMonodromy t c)).rTensor _ y = y +
      ((-1) ^ (n / 2 + 1) * contractLeft R (⨂[R]^n L)
        (TensorProduct.map (TensorProduct.lift form) ((TensorPower.cast R L h).toLinearMap ∘ₗ
          (TensorPower.mulEquiv :
            ⨂[R]^(n / 2 + 1) L ⊗[R] ⨂[R]^(n / 2) L ≃ₗ[R] ⨂[R]^(n / 2 + 1 + n / 2) L).toLinearMap)
          (TensorProduct.tensorTensorTensorComm R H (⨂[R]^(n / 2 + 1) L) H (⨂[R]^(n / 2) L)
            (y ⊗ₜ (transport t c).rTensor _ (δ t))))) •
        LinearMap.lTensor H
          (TensorPower.mulEquiv :
            ⨂[R]^(n / 2) L ⊗[R] ⨂[R]^1 L ≃ₗ[R] ⨂[R]^(n / 2 + 1) L).toLinearMap
          (TensorProduct.assoc R H _ _ ((transport t c).rTensor _ (δ t) ⊗ₜ tameGen t))

namespace VanishingCycleData

variable {R : Type u} [CommRing R] {n : ℕ} (D : VanishingCycleData R n)

instance : AddCommGroup D.L := D.addCommGroupL

instance : Module R D.L := D.moduleL

instance : Module.Invertible R D.L := D.invertibleL

instance : AddCommGroup D.H := D.addCommGroupH

instance : Module R D.H := D.moduleH

instance : Module.Finite R D.H := D.finiteH

instance (t : D.S) : AddCommGroup (D.Hloc t) := D.addCommGroupHloc t

instance (t : D.S) : Module R (D.Hloc t) := D.moduleHloc t

instance : Group D.π := D.group

instance (t : D.S) : MulAction D.π (D.Path t) := D.pathAction t

/-- The set of vanishing cycles: the classes `±δ_c = ±c_*(δ_t) ∈ Hⁿ(X_u)(n')`, `c` ranging over
the paths on `U` from `u` to `η̄_t` and `t` over the critical locus `S`.
See more: Deligne, La conjecture de Weil. II, Définition (4.2.4)(i).
Catalogue: rt-def-set-vanishing-cycles. -/
def vanishingCycles : Set (D.H ⊗[R] ⨂[R]^(n / 2) D.L) :=
  {x | ∃ t c, x = (D.transport t c).rTensor _ (D.δ t) ∨ x = -(D.transport t c).rTensor _ (D.δ t)}

/-- The vanishing part `Ev(X_u) ⊆ Hⁿ(X_u)`: the span of the `φδ`, `δ` a vanishing cycle and
`φ ∈ R(-n')`, `φδ` the contraction of `δ ∈ Hⁿ(X_u)(n')` with `φ`.
See more: Deligne, La conjecture de Weil. II, §4.4, unnumbered (opening paragraph).
Catalogue: rt-con-g-automorphism-group-vanishing-cohomology. -/
def vanishingPart : Submodule R D.H :=
  Submodule.span R {x | ∃ δ ∈ D.vanishingCycles, ∃ φ : Module.Dual R (⨂[R]^(n / 2) D.L),
    x = TensorProduct.rid R D.H (LinearMap.lTensor D.H φ δ)}

/-- Deligne's `G`: the automorphisms of `Ev(Y)` preserving the intersection form `(,)`.
See more: Deligne, La conjecture de Weil. II, §4.4, unnumbered (opening paragraph).
Catalogue: rt-con-g-automorphism-group-vanishing-cohomology. -/
def isometryGroup : Subgroup (D.vanishingPart ≃ₗ[R] D.vanishingPart) :=
  LinearMap.BilinMap.isometryGroup (D.form.compl₁₂ D.vanishingPart.subtype D.vanishingPart.subtype)

/-- The geometric monodromy group `M ⊆ G`: the image of `π₁(U, u)` in `G`, i.e. the elements of
`G` acting on `Ev(Y)` as some loop `γ` does.
See more: Deligne, La conjecture de Weil. II, §4.4, unnumbered (opening paragraph).
Catalogue: rt-con-monodromy-group-lefschetz-pencil. -/
def monodromyGroup : Subgroup D.isometryGroup where
  carrier := {g | ∃ γ : D.π, ∀ x : D.vanishingPart, (g.1 x : D.H) = D.ρ γ x}
  one_mem' := ⟨1, fun x => by
    simp only [OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, map_one]⟩
  mul_mem' := by
    rintro g h ⟨γ, hγ⟩ ⟨ε, hε⟩
    refine ⟨γ * ε, fun x => ?_⟩
    change (g.1 (h.1 x) : D.H) = _
    rw [hγ, hε, map_mul]
    rfl
  inv_mem' := by
    rintro g ⟨γ, hγ⟩
    refine ⟨γ⁻¹, fun x => ?_⟩
    have e := hγ ((g⁻¹).1 x)
    have e' : g.1 ((g⁻¹).1 x) = x := g.1.apply_symm_apply x
    rw [e'] at e
    rw [e, map_inv]
    exact ((D.ρ γ).symm_apply_apply _).symm

/-- Deligne's `Ev(Y)^⊥`: the orthogonal complement `{y | (x, y) = 0 for all x ∈ Ev(Y)}` of the
vanishing part for `(x, y) = Tr(x ∪ y)`, `Y = Y_o` the fibre of `f : X̃ → ℙ¹` over `o ∉ S`.
See more: Deligne, La conjecture de Weil. II, (4.3.1).
Catalogue: rt-con-blow-up-fibration-setup-direct-proof-monodromy-invariants-st. -/
def orthogonalVanishingPart : Submodule R D.H :=
  D.vanishingPart.orthogonalBilin D.form

end VanishingCycleData

end AlgebraicGeometry.LefschetzPencil

namespace CategoryTheory.PullbackTensorFormalism

variable {C : Type u} [Category.{v} C] (F : PullbackTensorFormalism.{v₁, u₁} C)

/-- The external square `K ⊠ K = pr₁^* K ⊗ pr₂^* K` on `X ×_S X` (Weil II (3.2.6):
`F_0 ⊠ F_0` on `X_0 × X_0`, `S = Spec F_q`).
See more: Deligne, La conjecture de Weil. II, §3.2.6.
Catalogue: rt-con-lefschetz-pencil-self-product-x-0-x-0-external-square-f. -/
def externalSquare {S X : C} (p : X ⟶ S) [HasPullback p p] (K : F.Fiber X) :
    F.Fiber (pullback p p) :=
  (F.externalTensor p p).obj (K, K)

end CategoryTheory.PullbackTensorFormalism
