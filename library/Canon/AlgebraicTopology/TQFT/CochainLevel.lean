import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.LinearAlgebra.Complex.Module

open CategoryTheory CochainComplex.HomComplex Simplicial

noncomputable section

universe u v w

/-- The product `(s₁, s₂) ↦ s₁ s₂` of sections of `L₁` and `L₂` into sections of `T` (the
complexified tangent bundle of a spin^c 1-manifold), pointwise through the pairing `p`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, Ex. 2, p. 18,
eq. 2.24.
Catalogue: qt-con-n-2-super-virasoro-algebra-worldsheet-n-2-superconformal-lie. -/
def sectionPairing {ι : Type*} {L₁ L₂ T : ι → Type*} [∀ x, AddCommGroup (L₁ x)]
    [∀ x, Module ℂ (L₁ x)] [∀ x, AddCommGroup (L₂ x)] [∀ x, Module ℂ (L₂ x)]
    [∀ x, AddCommGroup (T x)] [∀ x, Module ℂ (T x)] (p : ∀ x, L₁ x →ₗ[ℂ] L₂ x →ₗ[ℂ] T x) :
    (∀ x, L₁ x) →ₗ[ℂ] (∀ x, L₂ x) →ₗ[ℂ] ∀ x, T x :=
  LinearMap.mk₂ ℂ (fun s₁ s₂ x ↦ p x (s₁ x) (s₂ x))
    (by intros; ext; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (by intros; ext; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply])
    (by intros; ext; simp only [Pi.add_apply, map_add])
    (by intros; ext; simp only [Pi.smul_apply, map_smul])

/-- The bracket `Λ¹ ⊗ Λ¹ → Λ⁰` on the odd part `Λ¹ = Γ(L₁) ⊕ Γ(L₂)` of the N=2 Lie superalgebra:
symmetric, zero on `Γ(L₁)` and on `Γ(L₂)`, and `m s₁ s₂` (the product in `Vect_ℂ(S)`) on mixed
pairs, so `[(a, b), (a', b')] = m a b' + m a' b`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, Ex. 2, p. 18,
eq. 2.24.
Catalogue: qt-con-n-2-super-virasoro-algebra-worldsheet-n-2-superconformal-lie. -/
def superVirasoroOddBracket {A B V : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup V] [Module ℂ V] (m : A →ₗ[ℂ] B →ₗ[ℂ] V) :
    A × B →ₗ[ℂ] A × B →ₗ[ℂ] V :=
  LinearMap.mk₂ ℂ (fun x y ↦ m x.1 y.2 + m y.1 x.2)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add])
    (by intros; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add])

/-- An N=1 superconformal theory over a conformal-spin background: state spaces `H`, cobordism
operators `U` compatible with gluing, the Virasoro action `D` of vector fields, and real-linear
`G_σ` for sections `σ` of the spin bundle with `G_σ² = D_{σ²}` (`σ² = sq σ σ`) and
`G_{σ₁} ∘ U_Σ = U_Σ ∘ G_{σ₀}` whenever `(σ₀, σ₁)` bounds a holomorphic section over `Σ`.
The source describes this structure in eqs. 2.20–2.22. `D` is asked to be an action, and to act
on `G`, through two bilinear maps given with the background, as `sq` is: a bracket `br` on
`Vect S` with `D_{[v, w]} = D_v ∘ D_w - D_w ∘ D_v` (`D_br`), and an action `act` of `Vect S` on
`Sec S` with `D_v ∘ G_σ - G_σ ∘ D_v = G_{v · σ}` (`D_G`). The source states neither equation,
and no Jacobi identity is asked of `br` and `act`: this is a convention of this library, not
settled by the source. `Vect S` is the module given with the background: it may be the vector
fields or their central extension, with `sq` landing there. Not encoded: `D` is supplied data,
where the source's `D` is the Virasoro action of the underlying conformal-spin theory; no clause
ties `D` to `U`, and `D = 0`, `G = 0` is a term (the trivial representation).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, Example 1,
p. 18, eqs. 2.20-2.22.
Catalogue: qt-def-n-1-superconformal-field-theory. -/
structure N1SuperconformalTheory {Obj : Type u} (Cob : Obj → Obj → Type v)
    (glue : ∀ {a b c : Obj}, Cob a b → Cob b c → Cob a c) (Sec Vect : Obj → Type*)
    [∀ S, AddCommGroup (Sec S)] [∀ S, Module ℝ (Sec S)] [∀ S, AddCommGroup (Vect S)]
    [∀ S, Module ℝ (Vect S)] (sq : ∀ S, Sec S →ₗ[ℝ] Sec S →ₗ[ℝ] Vect S)
    (br : ∀ S, Vect S →ₗ[ℝ] Vect S →ₗ[ℝ] Vect S) (act : ∀ S, Vect S →ₗ[ℝ] Sec S →ₗ[ℝ] Sec S)
    (bdry : ∀ {a b : Obj}, Cob a b → Set (Sec a × Sec b)) (H : Obj → ModuleCat.{w} ℂ) where
  /-- The operator `U_Σ : H_{S₀} → H_{S₁}`. -/
  U : ∀ {a b : Obj}, Cob a b → (H a ⟶ H b)
  U_glue : ∀ {a b c : Obj} (W : Cob a b) (W' : Cob b c), U (glue W W') = U W ≫ U W'
  /-- The Virasoro action `v ↦ D_v`. -/
  D : ∀ S, Vect S →ₗ[ℝ] (H S ⟶ H S)
  /-- The supercurrent action `σ ↦ G_σ`, real-linear in `σ`. -/
  G : ∀ S, Sec S →ₗ[ℝ] (H S ⟶ H S)
  G_comp_G : ∀ S (σ : Sec S), G S σ ≫ G S σ = D S (sq S σ σ)
  /-- `D` carries the bracket to the commutator: `D_{[v, w]} = D_v ∘ D_w - D_w ∘ D_v`. -/
  D_br : ∀ S (v w : Vect S), D S (br S v w) = D S w ≫ D S v - D S v ≫ D S w
  /-- `D` acts on `G` through `act`: `D_v ∘ G_σ - G_σ ∘ D_v = G_{v · σ}`. -/
  D_G : ∀ S (v : Vect S) (σ : Sec S), G S (act S v σ) = G S σ ≫ D S v - D S v ≫ G S σ
  U_comp_G : ∀ {a b : Obj} (W : Cob a b) (σ : Sec a × Sec b), σ ∈ bdry W →
    U W ≫ G b σ.2 = G a σ.1 ≫ U W

/-- An N=2 superconformal (topological-spin^c) theory: charge-graded state spaces `H S n`,
charge-preserving cobordism operators, the action `D` of the even part `Even S` of
`Λ(S; L₁, L₂)`, and the odd part acting by `G₁` (charge `+1`, on `Γ(L₁)`) and `G₂`
(charge `-1`, on `Γ(L₂)`) with anticommutators the bracket (2.24): zero within each `Γ(Lᵢ)`,
`D(s₁ s₂)` on mixed pairs; `G` intertwines `U`. The source describes this structure on p. 19.
The even–even and even–odd parts of that action are `D_br`, `D_G₁`, `D_G₂`, over three bilinear
maps given with the background, as `pr` is: a bracket `br` on `Even S` and actions `act₁`,
`act₂` of `Even S` on `Γ(L₁)`, `Γ(L₂)`. The source gives the even–even and even–odd brackets no
formula, and no Jacobi identity is asked of `br`, `act₁`, `act₂`: this is a convention of this
library, not settled by the source. `Even S` is the module given with the background for the
source's `Λ⁰` (p. 18: `Λ⁰` is obtained from the Lie algebra of the group by complexifying
`Vect(S)`); it may be a central extension; `Ω⁰(S)` and the group are not separate data.
Not encoded: no group acts on `H S n` here; `D` is supplied data, not tied to `U`, and `D = 0`,
`G₁ = 0`, `G₂ = 0` is a term (the trivial representation).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, Example 2,
eq. 2.23, p. 18-19.
Catalogue: qt-def-n-2-superconformal-field-theory. -/
structure N2SuperconformalTheory {Obj : Type u} (Cob : Obj → Obj → Type v)
    (glue : ∀ {a b c : Obj}, Cob a b → Cob b c → Cob a c) (Sec₁ Sec₂ Even : Obj → Type*)
    [∀ S, AddCommGroup (Sec₁ S)] [∀ S, Module ℂ (Sec₁ S)] [∀ S, AddCommGroup (Sec₂ S)]
    [∀ S, Module ℂ (Sec₂ S)] [∀ S, AddCommGroup (Even S)] [∀ S, Module ℂ (Even S)]
    (pr : ∀ S, Sec₁ S →ₗ[ℂ] Sec₂ S →ₗ[ℂ] Even S)
    (br : ∀ S, Even S →ₗ[ℂ] Even S →ₗ[ℂ] Even S)
    (act₁ : ∀ S, Even S →ₗ[ℂ] Sec₁ S →ₗ[ℂ] Sec₁ S) (act₂ : ∀ S, Even S →ₗ[ℂ] Sec₂ S →ₗ[ℂ] Sec₂ S)
    (bdry : ∀ {a b : Obj}, Cob a b → Set ((Sec₁ a × Sec₂ a) × (Sec₁ b × Sec₂ b)))
    (H : Obj → ℤ → ModuleCat.{w} ℂ) where
  /-- The charge-preserving operator `U_Σ`. -/
  U : ∀ {a b : Obj}, Cob a b → ∀ n, H a n ⟶ H b n
  U_glue : ∀ {a b c : Obj} (W : Cob a b) (W' : Cob b c) n, U (glue W W') n = U W n ≫ U W' n
  /-- The action of the even part. -/
  D : ∀ S n, Even S →ₗ[ℂ] (H S n ⟶ H S n)
  /-- The action of `Γ(L₁)`, raising charge. -/
  G₁ : ∀ S (m n : ℤ), m + 1 = n → Sec₁ S →ₗ[ℂ] (H S m ⟶ H S n)
  /-- The action of `Γ(L₂)`, lowering charge. -/
  G₂ : ∀ S (m n : ℤ), m = n + 1 → Sec₂ S →ₗ[ℂ] (H S m ⟶ H S n)
  G₁_anticomm : ∀ S (m n p : ℤ) (h : m + 1 = n) (h' : n + 1 = p) (s t : Sec₁ S),
    G₁ S m n h s ≫ G₁ S n p h' t + G₁ S m n h t ≫ G₁ S n p h' s = 0
  G₂_anticomm : ∀ S (m n p : ℤ) (h : m = n + 1) (h' : n = p + 1) (s t : Sec₂ S),
    G₂ S m n h s ≫ G₂ S n p h' t + G₂ S m n h t ≫ G₂ S n p h' s = 0
  G₁_G₂ : ∀ S (k m n : ℤ) (h : k + 1 = m) (h' : m + 1 = n) (s : Sec₁ S) (t : Sec₂ S),
    G₁ S m n h' s ≫ G₂ S n m h'.symm t + G₂ S m k h.symm t ≫ G₁ S k m h s = D S m (pr S s t)
  /-- `D` carries the bracket of the even part to the commutator:
  `D_{[a, b]} = D_a ∘ D_b - D_b ∘ D_a`. -/
  D_br : ∀ S n (a b : Even S), D S n (br S a b) = D S n b ≫ D S n a - D S n a ≫ D S n b
  /-- `D` acts on `G₁` through `act₁`: `D_a ∘ G₁(s) - G₁(s) ∘ D_a = G₁(a · s)`. -/
  D_G₁ : ∀ S (m n : ℤ) (h : m + 1 = n) (a : Even S) (s : Sec₁ S),
    G₁ S m n h (act₁ S a s) = G₁ S m n h s ≫ D S n a - D S m a ≫ G₁ S m n h s
  /-- `D` acts on `G₂` through `act₂`: `D_a ∘ G₂(t) - G₂(t) ∘ D_a = G₂(a · t)`. -/
  D_G₂ : ∀ S (m n : ℤ) (h : m = n + 1) (a : Even S) (t : Sec₂ S),
    G₂ S m n h (act₂ S a t) = G₂ S m n h t ≫ D S n a - D S m a ≫ G₂ S m n h t
  U_G₁ : ∀ {a b : Obj} (W : Cob a b) σ, σ ∈ bdry W → ∀ (m n : ℤ) (h : m + 1 = n),
    U W m ≫ G₁ b m n h σ.2.1 = G₁ a m n h σ.1.1 ≫ U W n
  U_G₂ : ∀ {a b : Obj} (W : Cob a b) σ, σ ∈ bdry W → ∀ (m n : ℤ) (h : m = n + 1),
    U W m ≫ G₂ b m n h σ.2.2 = G₂ a m n h σ.1.2 ≫ U W n

namespace N2SuperconformalTheory

variable {Obj : Type u} {Cob : Obj → Obj → Type v}
  {glue : ∀ {a b c : Obj}, Cob a b → Cob b c → Cob a c} {Sec₁ Sec₂ Even : Obj → Type*}
  [∀ S, AddCommGroup (Sec₁ S)] [∀ S, Module ℂ (Sec₁ S)] [∀ S, AddCommGroup (Sec₂ S)]
  [∀ S, Module ℂ (Sec₂ S)] [∀ S, AddCommGroup (Even S)] [∀ S, Module ℂ (Even S)]
  {pr : ∀ S, Sec₁ S →ₗ[ℂ] Sec₂ S →ₗ[ℂ] Even S} {br : ∀ S, Even S →ₗ[ℂ] Even S →ₗ[ℂ] Even S}
  {act₁ : ∀ S, Even S →ₗ[ℂ] Sec₁ S →ₗ[ℂ] Sec₁ S} {act₂ : ∀ S, Even S →ₗ[ℂ] Sec₂ S →ₗ[ℂ] Sec₂ S}
  {bdry : ∀ {a b : Obj}, Cob a b → Set ((Sec₁ a × Sec₂ a) × (Sec₁ b × Sec₂ b))}
  {H : Obj → ℤ → ModuleCat.{w} ℂ}
  (T : N2SuperconformalTheory Cob glue Sec₁ Sec₂ Even pr br act₁ act₂ bdry H)

/-- The A-model state complex on `S`: `H S n` in degree `n`, differential the action of a supplied
section `one` of `L₁` (`d² = 0` as `Γ(L₁)` anticommutes with itself). `one` is any element of
`Sec₁ S`: that `L₁` is trivial and `one` its constant section `1` is not typed, and `one = 0`
(so `d = 0`) is allowed.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, Ex. 2, p. 19,
prose.
Catalogue: qt-def-a-model-and-b-model-topological-field-theories. -/
def aModel (S : Obj) (one : Sec₁ S) : CochainComplex (ModuleCat.{w} ℂ) ℤ :=
  CochainComplex.of (H S) (fun n ↦ T.G₁ S n (n + 1) rfl one) fun n ↦ by
    have h := T.G₁_anticomm S n (n + 1) (n + 1 + 1) rfl rfl one one
    calc _ = (2⁻¹ : ℂ) • ((2 : ℂ) • (T.G₁ S n (n + 1) rfl one ≫ T.G₁ S (n + 1) (n + 1 + 1) rfl one))
          := by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = 0 := by rw [two_smul, h, smul_zero]

/-- The B-model state complex on `S`: `H S (-n)` in degree `n`, differential the action of a
supplied section `one` of `L₂`. `one` is any element of `Sec₂ S`: that `L₂` is trivial and `one`
its constant section `1` is not typed, and `one = 0` (so `d = 0`) is allowed.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, Ex. 2, p. 19,
prose.
Catalogue: qt-def-a-model-and-b-model-topological-field-theories. -/
def bModel (S : Obj) (one : Sec₂ S) : CochainComplex (ModuleCat.{w} ℂ) ℤ :=
  CochainComplex.of (fun n ↦ H S (-n)) (fun n ↦ T.G₂ S (-n) (-(n + 1)) (by ring) one) fun n ↦ by
    have h := T.G₂_anticomm S (-n) (-(n + 1)) (-(n + 1 + 1)) (by ring) (by ring) one one
    calc _ = (2⁻¹ : ℂ) • ((2 : ℂ) • (T.G₂ S (-n) (-(n + 1)) (by ring) one ≫
          T.G₂ S (-(n + 1)) (-(n + 1 + 1)) (by ring) one))
          := by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = 0 := by rw [two_smul, h, smul_zero]

end N2SuperconformalTheory

/-- The cochain-level operator of a cobordism with moduli space `M` (singular-chain form): a chain
map `U` from singular chains of `M` (a `k`-simplex in degree `-k`) to `Hom(X, Y)`, `X = C^{⊗p}`,
`Y = C^{⊗q}`: `δ U(σ) = 0` on points and `δ U(σ) = Σᵢ (-1)ⁱ U(∂ᵢσ)` on `(k+1)`-simplices.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (2.25)-(2.27),
prose.
Catalogue: qt-def-cochain-level-operator-of-a-cobordism. -/
structure CochainLevelOperator (M : TopCat.{0}) (X Y : CochainComplex (ModuleCat.{0} ℂ) ℤ) where
  /-- The operator `U(σ)` of degree `-k` of a singular `k`-simplex `σ`. -/
  op : ∀ k : ℕ, TopCat.toSSet.obj M _⦋k⦌ → Cochain X Y (-(k : ℤ))
  δ_op_zero : ∀ σ, δ _ 1 (op 0 σ) = 0
  δ_op_succ : ∀ (k : ℕ) σ, δ _ (-(k : ℤ)) (op (k + 1) σ) =
    ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • op k ((TopCat.toSSet.obj M).δ i σ)

namespace CochainLevelOperator

variable {M M₁ M₂ : TopCat.{0}} {X Y Z : CochainComplex (ModuleCat.{0} ℂ) ℤ}

/-- The operator `U_{Σ,μ}` of one conformal structure: `U` restricted to the point `μ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (2.25)-(2.27),
prose.
Catalogue: qt-def-cochain-level-operator-of-a-cobordism. -/
def atPoint (U : CochainLevelOperator M X Y) (μ : M) : X ⟶ Y :=
  Cocycle.homOf (Cocycle.mk (U.op 0 (TopCat.toSSetObj₀Equiv.symm μ)) 1 (by omega) (U.δ_op_zero _))

/-- Gluing compatibility at points: `U_{Σ₂∘Σ₁}` at the glued structure `g μ₁ μ₂` is
`U_{Σ₁,μ₁}` followed by `U_{Σ₂,μ₂}`.
The source (p. 20) asks that the diagram (2.26) commute: a square from `𝒞^{⊗p}` through
`Ω(ℳ_{Σ₁}; 𝒞^{⊗q})` and through `Ω(ℳ_{Σ₂∘Σ₁}; 𝒞^{⊗r})` to
`Ω(ℳ_{Σ₁} × ℳ_{Σ₂}; 𝒞^{⊗r}) = Ω(ℳ_{Σ₁}; Ω(ℳ_{Σ₂}; 𝒞^{⊗r}))`. This is the commutation of a
diagram of forms of every degree on `ℳ_{Σ₁} × ℳ_{Σ₂}` (in the singular-chain form (2.27) of
the operator: on chains of every degree). This predicate asks it only at points, the part of
degree `0`: for every `μ₁` and `μ₂` the operators at the points compose. The compatibility on
chains of positive degree is not asked.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, eqs. (2.25)-(2.27),
prose.
Catalogue: qt-def-cochain-level-operator-of-a-cobordism. -/
def IsGluing (U₁ : CochainLevelOperator M₁ X Y) (U₂ : CochainLevelOperator M₂ Y Z)
    (U : CochainLevelOperator M X Z) (g : M₁ → M₂ → M) : Prop :=
  ∀ μ₁ μ₂, U.atPoint (g μ₁ μ₂) = U₁.atPoint μ₁ ≫ U₂.atPoint μ₂

end CochainLevelOperator

/-- A cochain-level 2D theory: boundary complexes `X a`, and for each
cobordism `W` and conformal structure `μ` a cochain map `U W μ`, compatible with gluing, such that
changing `μ` changes `U W μ` only by a cochain homotopy. `X` is any family of complexes over
the abstract `Obj`: there is no complex `C` and no circle count, and that `X a` is `C^{⊗p}` for
`p` circles (a tensor or disjoint-union clause) is not typed.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.6, 'Cochain level
theories', p. 19, prose.
Catalogue: qt-con-cochain-level-2d-theory-cobordism-operators-as-cochain-maps. -/
structure CochainLevelTheory {Obj : Type u} (Cob : Obj → Obj → Type v)
    (glue : ∀ {a b c : Obj}, Cob a b → Cob b c → Cob a c) (Conf : ∀ {a b : Obj}, Cob a b → Type*)
    (glueConf : ∀ {a b c : Obj} {W : Cob a b} {W' : Cob b c}, Conf W → Conf W' → Conf (glue W W'))
    (X : Obj → CochainComplex (ModuleCat.{w} ℂ) ℤ) where
  /-- The cochain map `U_{Σ,μ}`. -/
  U : ∀ {a b : Obj} (W : Cob a b), Conf W → (X a ⟶ X b)
  U_glue : ∀ {a b c : Obj} (W : Cob a b) (W' : Cob b c) (μ : Conf W) (μ' : Conf W'),
    U (glue W W') (glueConf μ μ') = U W μ ≫ U W' μ'
  homotopic : ∀ {a b : Obj} (W : Cob a b) (μ μ' : Conf W), Nonempty (Homotopy (U W μ) (U W μ'))
