import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Codifferential
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Nullstellensatz

universe u v

open MvPolynomial

namespace AlgebraicGeometry.Cotangent

/-- The tautological (Liouville) one-form `θ = ∑ᵢ ξᵢ dxᵢ` (⸢`p dq`⸣) on `T*𝔸^ι`:
`θ_p(v) = ξ(π_* v)` with `ξ = p ∘ inr`, `π_* v = v ∘ inl`. Its coefficients are linear in the
point, so `θ` is the bilinear map `p ↦ θ_p` (the matrix with `1` in the `(ξ, x)` block).
See more: Ginzburg, Perverse sheaves on a loop group and Langlands duality, §6.5, unnumbered (p. 73).
Catalogue: rt-def-tautological-one-form-cotangent-bundle. -/
noncomputable def tautologicalForm (ι : Type v) (k : Type u) [Field k] [Fintype ι]
    [DecidableEq ι] :
    (ι ⊕ ι → k) →ₗ[k] (ι ⊕ ι → k) →ₗ[k] k :=
  Matrix.toLinearMap₂' k (Matrix.fromBlocks 0 0 1 0)

/-- The identification `T*𝔸^(ι ⊕ κ) ≅ T*𝔸^ι × T*𝔸^κ` of Ginzburg: the standard one composed with
`-1` on the `κ`-covectors, `(x, y, ξ, η) ↦ ((x, ξ), (y, -η))`. Under it the tautological form of
`T*𝔸^(ι ⊕ κ)` becomes `θ_ι - θ_κ` (⸢`p₁dq₁ - p₂dq₂`⸣), and `T*𝔸^ι × T*𝔸^κ` gets the symplectic
form transported from `T*𝔸^(ι ⊕ κ)`.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands duality, §6.5, unnumbered (p. 73).
Catalogue: rt-def-tautological-one-form-cotangent-bundle. -/
def cotangentProdEquiv (ι κ : Type*) (k : Type u) [Field k] :
    ((ι ⊕ κ) ⊕ (ι ⊕ κ) → k) ≃ₗ[k] (ι ⊕ ι → k) × (κ ⊕ κ → k) where
  toFun p := (Sum.elim (fun i => p (.inl (.inl i))) (fun i => p (.inr (.inl i))),
    Sum.elim (fun j => p (.inl (.inr j))) (fun j => -p (.inr (.inr j))))
  invFun q := Sum.elim (Sum.elim (fun i => q.1 (.inl i)) (fun j => q.2 (.inl j)))
    (Sum.elim (fun i => q.1 (.inr i)) (fun j => -q.2 (.inr j)))
  map_add' p q := by
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;> rcases s with s | s <;>
      simp [add_comm]
  map_smul' c p := by
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;> rcases s with s | s <;> simp
  left_inv p := by funext s; rcases s with (s | s) | (s | s) <;> simp
  right_inv q := by
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_) <;> rcases s with s | s <;> simp

/-- The canonical symplectic form on `T*𝔸^ι`, normalised as `ω = -dθ`: as `θ` has linear
coefficients, `dθ(a, b) = θ_a(b) - θ_b(a)`, so `ω(a, b) = θ_b(a) - θ_a(b)`
`= ∑ᵢ (aₓᵢ b_ξᵢ - a_ξᵢ bₓᵢ)`, i.e. `ω = ∑ᵢ dxᵢ ∧ dξᵢ`; Nadler–Zaslow's `dθ` is `-ω`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.10, unnumbered.
Catalogue: rt-def-canonical-symplectic-form-cotangent-bundle. -/
noncomputable def symplecticForm (ι : Type v) (k : Type u) [Field k] [Fintype ι]
    [DecidableEq ι] :
    LinearMap.BilinForm k (ι ⊕ ι → k) :=
  (tautologicalForm ι k).flip - tautologicalForm ι k

variable {k : Type u} [Field k]

/-- The Zariski tangent space `H⁰(T_z Z)` at `z` of (the reduced closure of) `Z ⊆ k^κ`:
the common kernel of the differentials `dg_z`, `g` vanishing on `Z`.
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.2, unnumbered.
Catalogue: rt-def-strongly-isotropic-locally-closed-subset-cotangent. -/
noncomputable def tangentSpace {κ : Type*} [Fintype κ] (Z : Set (κ → k)) (z : κ → k) :
    Submodule k (κ → k) :=
  ⨅ g ∈ vanishingIdeal k Z,
    LinearMap.ker (Fintype.linearCombination k fun i => eval z (pderiv i g))

/-- The differential `dφ_x : k^κ → k^κ'`, `v ↦ ∑ᵢ vᵢ ∂φ/∂xᵢ(x)`, of a polynomial
map `φ`.
See more: AGKRRV, The stack of local systems with restricted variation, Remark D.1.3.
Catalogue: rt-def-semi-strongly-isotropic-locally-closed-subset. -/
noncomputable def differential {κ κ' : Type*} [Fintype κ] (φ : κ' → MvPolynomial κ k)
    (x : κ → k) : (κ → k) →ₗ[k] κ' → k :=
  Fintype.linearCombination k fun i j => eval x (pderiv i (φ j))

/-- The codifferential `df*_x : T*_{φ(x)}𝔸^κ' → T*_x 𝔸^κ`, `ξ ↦ ∑ⱼ ξⱼ dφⱼ(x)`, of
`φ : 𝔸^κ → 𝔸^κ'` (the fibrewise dual of `dφ_x`), i.e. `df* : T*(Y₂) ×_{Y₂} Y₁ → T*(Y₁)` on
charts, `(x, ξ) ↦ (x, df*_x ξ)`; on `Y₁ = V(I) ⊆ 𝔸^κ` it is read modulo `conormal I x`.
See more: AGKRRV, The stack of local systems with restricted variation, §20.1.2, unnumbered.
Catalogue: rt-not-codifferential-morphism. -/
noncomputable def codifferential {κ κ' : Type*} [Fintype κ'] (φ : κ' → MvPolynomial κ k)
    (x : κ → k) : (κ' → k) →ₗ[k] κ → k :=
  Fintype.linearCombination k fun j i => eval x (pderiv i (φ j))

variable {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- `Z ⊆ T*𝔸^ι` (for `Z ⊆ T*S` its conormal-saturated preimage) is strongly isotropic if the
symplectic form vanishes on `H⁰(T_z Z)` at every `z ∈ Z`; `k` algebraically closed (over a
finite field every `Z` would be). For `N ⊆ T*Y`: `N.IsStronglyIsotropic`.
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.2, unnumbered.
Catalogue: rt-def-strongly-isotropic-locally-closed-subset-cotangent. -/
def IsStronglyIsotropic [IsAlgClosed k] (Z : Set (ι ⊕ ι → k)) : Prop :=
  ∀ z ∈ Z, ∀ v ∈ tangentSpace Z z, ∀ w ∈ tangentSpace Z z, symplecticForm ι k v w = 0

/-- `Z ⊆ T*𝔸^ι` is isotropic if `ω` vanishes on `T_z Z` for `z` in a dense open `Z ∩ D(g)`
(for `k = k̄`, a hypothesis here, equivalent to: on a nonempty smooth open of each irreducible
component). For `N ⊆ T*Y`: `N.IsIsotropic`. The empty set is isotropic.
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.2, unnumbered.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands duality, §6.5, unnumbered (p. 72).
Catalogue: rt-def-isotropic-subvariety. -/
def IsIsotropic [IsAlgClosed k] (Z : Set (ι ⊕ ι → k)) : Prop :=
  ∃ g : MvPolynomial (ι ⊕ ι) k, (∀ f : MvPolynomial (ι ⊕ ι) k,
      (∀ z ∈ Z, eval z g ≠ 0 → eval z f = 0) → ∀ z ∈ Z, eval z f = 0) ∧
    ∀ z ∈ Z, eval z g ≠ 0 → ∀ v ∈ tangentSpace Z z, ∀ w ∈ tangentSpace Z z,
      symplecticForm ι k v w = 0

/-- `Z` is semi-strongly isotropic if `ω` pulls back to zero on every smooth `Z' → Z`; smooth
`Z'` are covered by `V(f) ⊆ 𝔸^m` near points where `df_x` is onto, with `T_x Z' = ker df_x`.
`k` is algebraically closed, so that `k`-points are dense in `V(f)` (over `ℚ` only `∅` passes).
See more: AGKRRV, The stack of local systems with restricted variation, Remark D.1.3.
Catalogue: rt-def-semi-strongly-isotropic-locally-closed-subset. -/
def IsSemiStronglyIsotropic [IsAlgClosed k] (Z : Set (ι ⊕ ι → k)) : Prop :=
  ∀ (m c : ℕ) (f : Fin c → MvPolynomial (Fin m) k) (φ : ι ⊕ ι → MvPolynomial (Fin m) k),
    (∀ x ∈ zeroLocus k (Ideal.span (Set.range f)), (fun j => eval x (φ j)) ∈ Z) →
    ∀ x ∈ zeroLocus k (Ideal.span (Set.range f)), Function.Surjective (differential f x) →
      ∀ v ∈ LinearMap.ker (differential f x), ∀ w ∈ LinearMap.ker (differential f x),
        symplecticForm ι k (differential φ x v) (differential φ x w) = 0

/-- `Z ⊆ T*𝔸^ι` (the saturated `N_S`, `S ⊆ 𝔸^ι`) is half-dimensional: `dim Z ≤ |ι|`, i.e.
`dim N_S ≤ dim S`; the empty set has dimension `⊥`; `k` algebraically closed. For `N ⊆ T*Y`:
`N.IsHalfDimensional`.
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.2, unnumbered.
Catalogue: rt-def-half-dimensional-subset-cotangent-stack. -/
def IsHalfDimensional [IsAlgClosed k] (Z : Set (ι ⊕ ι → k)) : Prop :=
  ringKrullDim (MvPolynomial (ι ⊕ ι) k ⧸ vanishingIdeal k Z) ≤ (Fintype.card ι : WithBot ℕ∞)

/-- `K_f ⊆ T*(Y₂) ×_{Y₂} Y₁`, the kernel of `df*` for `f = φ : Y₁ = V(I) ⊆ 𝔸^κ → 𝔸^κ'`: the
pairs `(x, ξ)`, `x ∈ Y₁`, with `df*_x ξ = 0` in `T*_x Y₁ = k^κ / conormal I x`; Zariski closed.
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.4, unnumbered.
Catalogue: rt-def-kernel-codifferential-schematic-map. -/
def codifferentialKernel {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (I : Ideal (MvPolynomial κ k)) (φ : κ' → MvPolynomial κ k) : Set ((κ → k) × (κ' → k)) :=
  {p | p.1 ∈ zeroLocus k I ∧ codifferential φ p.1 p.2 ∈ conormal I p.1}

/-- `N_S ⊆ T*S`, `S = V(I) ⊆ 𝔸^κ` mapping by `φ` to a chart of `Y` with `N ⊆ T*𝔸^κ'` there:
the image of `N ×_Y S` under the codifferential, saturated by the conormal of `S`.
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.2, unnumbered.
Catalogue: rt-def-pullback-n-s-locally-closed-subset-cotangent-stack-along-smo. -/
def cotangentPullback {κ κ' : Type*} [Fintype κ] [Fintype κ'] (I : Ideal (MvPolynomial κ k))
    (φ : κ' → MvPolynomial κ k) (N : Set (κ' ⊕ κ' → k)) : Set (κ ⊕ κ → k) :=
  {p | p ∘ Sum.inl ∈ zeroLocus k I ∧
    ∃ ξ : κ' → k, Sum.elim (fun j => eval (p ∘ Sum.inl) (φ j)) ξ ∈ N ∧
    p ∘ Sum.inr - codifferential φ (p ∘ Sum.inl) ξ ∈ conormal I (p ∘ Sum.inl)}

/-- A smooth stack `Y = [U/R]` over `k` through a smooth groupoid presentation in coordinates:
the atlas `U = V(f_U) ⊆ 𝔸^n`, the arrows `R = U ×_Y U = V(f_R) ⊆ 𝔸^m`, polynomial source,
target (`R → U`, maps of schemes: they pull `f_U` into the ideal of `R`), unit, inverse and
composition (on `R ×_{src,U,tgt} R ⊆ 𝔸^m × 𝔸^m`; an arrow `r` goes from `src r` to `tgt r`),
the groupoid laws on `k`-points, and Jacobian smoothness: `df_U`, `df_R` onto at every point,
and `d(src)`, `d(tgt) : T_r R = ker df_R → T U` onto. This is the coordinate form of the
library's `AlgebraicGeometry.ArtinStack` (which lives on Mathlib schemes, without cotangent
spaces); `T*(Y) ×_Y U` and the relative dimension of `U → Y` are computed from it
(`SmoothCharts.cotangent`, `SmoothCharts.relDim`). The groupoid laws and the Jacobian smoothness
are tested on `k`-points, which is faithful because `k = k̄` (a hypothesis, AGKRRV's setting):
`k`-points are dense in `V(f)` and a Jacobian-smooth `V(f)` is reduced.
See more: AGKRRV, The stack of local systems with restricted variation, §F.6.2.
Catalogue: rt-def-zariski-closed-subset-t-stack-y. -/
structure SmoothCharts (k : Type u) [Field k] [IsAlgClosed k] where
  /-- The ambient dimension of the atlas, `U ⊆ 𝔸^n`. -/
  n : ℕ
  /-- The number of equations of `U`. -/
  c : ℕ
  /-- The equations of `U = V(f_U)`. -/
  eqU : Fin c → MvPolynomial (Fin n) k
  /-- The ambient dimension of the arrows, `R ⊆ 𝔸^m`. -/
  m : ℕ
  /-- The number of equations of `R`. -/
  d : ℕ
  /-- The equations of `R = V(f_R)`. -/
  eqR : Fin d → MvPolynomial (Fin m) k
  /-- The source `R → U`. -/
  src : Fin n → MvPolynomial (Fin m) k
  /-- The target `R → U`. -/
  tgt : Fin n → MvPolynomial (Fin m) k
  /-- The identity arrows `U → R`. -/
  unit : Fin m → MvPolynomial (Fin n) k
  /-- The inverse `R → R`. -/
  inv : Fin m → MvPolynomial (Fin m) k
  /-- The composition `(r, r') ↦ r ∘ r'`, defined where `src r = tgt r'`. -/
  comp : Fin m → MvPolynomial (Fin m ⊕ Fin m) k
  src_mem (j : Fin c) : bind₁ src (eqU j) ∈ Ideal.span (Set.range eqR)
  tgt_mem (j : Fin c) : bind₁ tgt (eqU j) ∈ Ideal.span (Set.range eqR)
  unit_mem (j : Fin d) : bind₁ unit (eqR j) ∈ Ideal.span (Set.range eqU)
  inv_mem (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    (fun i => eval r (inv i)) ∈ zeroLocus k (Ideal.span (Set.range eqR))
  comp_mem (p : Fin m ⊕ Fin m → k) : p ∘ Sum.inl ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    p ∘ Sum.inr ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    (fun j => eval (p ∘ Sum.inl) (src j)) = (fun j => eval (p ∘ Sum.inr) (tgt j)) →
    (fun i => eval p (comp i)) ∈ zeroLocus k (Ideal.span (Set.range eqR))
  unit_src (u : Fin n → k) : u ∈ zeroLocus k (Ideal.span (Set.range eqU)) →
    ∀ j, eval u (bind₁ unit (src j)) = u j
  unit_tgt (u : Fin n → k) : u ∈ zeroLocus k (Ideal.span (Set.range eqU)) →
    ∀ j, eval u (bind₁ unit (tgt j)) = u j
  inv_src (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    ∀ j, eval r (bind₁ inv (src j)) = eval r (tgt j)
  inv_tgt (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    ∀ j, eval r (bind₁ inv (tgt j)) = eval r (src j)
  comp_src (p : Fin m ⊕ Fin m → k) : p ∘ Sum.inl ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    p ∘ Sum.inr ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    (fun j => eval (p ∘ Sum.inl) (src j)) = (fun j => eval (p ∘ Sum.inr) (tgt j)) →
    ∀ j, eval p (bind₁ comp (src j)) = eval (p ∘ Sum.inr) (src j)
  comp_tgt (p : Fin m ⊕ Fin m → k) : p ∘ Sum.inl ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    p ∘ Sum.inr ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    (fun j => eval (p ∘ Sum.inl) (src j)) = (fun j => eval (p ∘ Sum.inr) (tgt j)) →
    ∀ j, eval p (bind₁ comp (tgt j)) = eval (p ∘ Sum.inl) (tgt j)
  unit_comp (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    ∀ i, eval (Sum.elim (fun l => eval (fun j => eval r (tgt j)) (unit l)) r) (comp i) = r i
  comp_unit (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    ∀ i, eval (Sum.elim r (fun l => eval (fun j => eval r (src j)) (unit l))) (comp i) = r i
  inv_comp (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    ∀ i, eval (Sum.elim (fun l => eval r (inv l)) r) (comp i) =
      eval (fun j => eval r (src j)) (unit i)
  comp_inv (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    ∀ i, eval (Sum.elim r (fun l => eval r (inv l))) (comp i) =
      eval (fun j => eval r (tgt j)) (unit i)
  assoc (a b c : Fin m → k) : a ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    b ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    c ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    (fun j => eval a (src j)) = (fun j => eval b (tgt j)) →
    (fun j => eval b (src j)) = (fun j => eval c (tgt j)) →
    ∀ i, eval (Sum.elim (fun l => eval (Sum.elim a b) (comp l)) c) (comp i) =
      eval (Sum.elim a (fun l => eval (Sum.elim b c) (comp l))) (comp i)
  smooth_U (u : Fin n → k) : u ∈ zeroLocus k (Ideal.span (Set.range eqU)) →
    Function.Surjective (differential eqU u)
  smooth_R (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    Function.Surjective (differential eqR r)
  smooth_src (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    ∀ w, differential eqU (fun j => eval r (src j)) w = 0 →
      ∃ v, differential eqR r v = 0 ∧ differential src r v = w
  smooth_tgt (r : Fin m → k) : r ∈ zeroLocus k (Ideal.span (Set.range eqR)) →
    ∀ w, differential eqU (fun j => eval r (tgt j)) w = 0 →
      ∃ v, differential eqR r v = 0 ∧ differential tgt r v = w

namespace SmoothCharts

/-- `T*(Y) ×_Y U ⊆ T*U` (saturated, in `T*𝔸^n`): the kernel of the codifferential of the orbit
map, i.e. the `(u, ξ)`, `u ∈ U`, with `ξ` killing `d(tgt)(v)` for every `v` tangent to the
`src`-fibre at the identity arrow `e(u)` (`df_R v = 0`, `d(src) v = 0`), then saturated by the
conormal of `U`.
See more: AGKRRV, The stack of local systems with restricted variation, §F.6.2.
Catalogue: rt-def-zariski-closed-subset-t-stack-y. -/
def cotangent [IsAlgClosed k] (Y : SmoothCharts k) : Set (Fin Y.n ⊕ Fin Y.n → k) :=
  cotangentPullback (Ideal.span (Set.range Y.eqU)) X
    {p | p ∘ Sum.inl ∈ zeroLocus k (Ideal.span (Set.range Y.eqU)) ∧
      ∀ v, differential Y.eqR (fun i => eval (p ∘ Sum.inl) (Y.unit i)) v = 0 →
        differential Y.src (fun i => eval (p ∘ Sum.inl) (Y.unit i)) v = 0 →
        ∑ j, p (Sum.inr j) * differential Y.tgt (fun i => eval (p ∘ Sum.inl) (Y.unit i)) v j = 0}

/-- The relative dimension of the chart `U → Y` at `u ∈ U`: the dimension of the `src`-fibre
through the identity arrow `e(u)` (smooth, of dimension that of its tangent space
`ker df_R ∩ ker d(src)` at `e(u)`).
See more: AGKRRV, The stack of local systems with restricted variation, §F.6.2.
Catalogue: rt-def-good-stack. -/
noncomputable def relDim [IsAlgClosed k] (Y : SmoothCharts k) (u : Fin Y.n → k) : ℕ :=
  Module.finrank k ↥(LinearMap.ker (differential Y.eqR fun i => eval u (Y.unit i)) ⊓
    LinearMap.ker (differential Y.src fun i => eval u (Y.unit i)))

end SmoothCharts

/-- A subset `N ⊆ T*(Y)`: its saturated `N_U ⊆ T*(Y) ×_Y U`, compatible along the two chart maps
`src, tgt : R → U` (`N_R` computed through either is the same), which is AGKRRV's compatible
collection of `N_S` for the charts `U` and `R` of `Y`. Local closedness is
`CotangentSubset.IsLocallyClosed`.
See more: AGKRRV, The stack of local systems with restricted variation, §F.6.2.
Catalogue: rt-def-zariski-closed-subset-t-stack-y. -/
structure SmoothCharts.CotangentSubset [IsAlgClosed k] (Y : SmoothCharts k) where
  /-- `N_U`. -/
  sets : Set (Fin Y.n ⊕ Fin Y.n → k)
  sets_subset : sets ⊆ Y.cotangent
  saturated : cotangentPullback (Ideal.span (Set.range Y.eqU)) X sets = sets
  compat : cotangentPullback (Ideal.span (Set.range Y.eqR)) Y.src sets =
    cotangentPullback (Ideal.span (Set.range Y.eqR)) Y.tgt sets

namespace SmoothCharts.CotangentSubset

variable [IsAlgClosed k] {Y : SmoothCharts k}

/-- `N ⊆ T*(Y)` is Zariski locally closed: `N_U` is a difference of two common zero sets.
See more: AGKRRV, The stack of local systems with restricted variation, §F.6.2.
Catalogue: rt-def-zariski-closed-subset-t-stack-y. -/
def IsLocallyClosed (N : Y.CotangentSubset) : Prop :=
  ∃ s t : Set (MvPolynomial (Fin Y.n ⊕ Fin Y.n) k),
    N.sets = {p | ∀ g ∈ s, eval p g = 0} \ {p | ∀ g ∈ t, eval p g = 0}

/-- `N ⊆ T*(Y)` is Zariski closed: `N_U` is the common zero set of polynomials.
See more: AGKRRV, The stack of local systems with restricted variation, §F.6.2.
Catalogue: rt-def-zariski-closed-subset-t-stack-y. -/
def IsClosed (N : Y.CotangentSubset) : Prop :=
  ∃ s : Set (MvPolynomial (Fin Y.n ⊕ Fin Y.n) k), N.sets = {p | ∀ g ∈ s, eval p g = 0}

/-- `N ⊆ T*(Y)` has a chart property `P` (isotropic, strongly isotropic, half-dimensional) if
its `N_U` has it, `U` the atlas.
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.2, unnumbered.
Catalogue: rt-def-isotropic-subvariety. -/
def Holds (N : Y.CotangentSubset) (P : (n : ℕ) → Set (Fin n ⊕ Fin n → k) → Prop) : Prop :=
  P Y.n N.sets

/-- `N ⊆ T*(Y)` is isotropic: `N_U` is.
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.2, unnumbered.
Catalogue: rt-def-isotropic-subvariety. -/
def IsIsotropic (N : Y.CotangentSubset) : Prop :=
  N.Holds fun _ => Cotangent.IsIsotropic

/-- `N ⊆ T*(Y)` is strongly isotropic: `N_U` is.
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.2, unnumbered.
Catalogue: rt-def-strongly-isotropic-locally-closed-subset-cotangent. -/
def IsStronglyIsotropic (N : Y.CotangentSubset) : Prop :=
  N.Holds fun _ => Cotangent.IsStronglyIsotropic

/-- `N ⊆ T*(Y)` is half-dimensional: `N_U` is (`dim N_U ≤ dim U`).
See more: AGKRRV, The stack of local systems with restricted variation, §D.1.2, unnumbered.
Catalogue: rt-def-half-dimensional-subset-cotangent-stack. -/
def IsHalfDimensional (N : Y.CotangentSubset) : Prop :=
  N.Holds fun _ => Cotangent.IsHalfDimensional

end SmoothCharts.CotangentSubset

/-- `Y` is good if `dim T*Y = 2 dim Y`; at `u ∈ U` (`dim Y = dim U - r`, `dim T*Y =
dim T*(Y)_U - (n - dim U) - r`, `r = relDim u`) this reads `dim T*(Y)_U + r = n + dim U`;
`k` algebraically closed.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.1, eq. (2).
Catalogue: rt-def-good-stack. -/
def SmoothCharts.IsGood [IsAlgClosed k] (Y : SmoothCharts k) : Prop :=
  ∀ u ∈ zeroLocus k (Ideal.span (Set.range Y.eqU)),
    ringKrullDim (MvPolynomial (Fin Y.n ⊕ Fin Y.n) k ⧸ vanishingIdeal k Y.cotangent) +
      (Y.relDim u : WithBot ℕ∞) =
    (Y.n : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin Y.n) k ⧸
      vanishingIdeal k (zeroLocus k (Ideal.span (Set.range Y.eqU))))

end AlgebraicGeometry.Cotangent
