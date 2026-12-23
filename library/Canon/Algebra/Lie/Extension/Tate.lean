import Canon.AlgebraicGeometry.TateModule.Determinant
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Quotient
import Mathlib.RingTheory.SimpleModule.Basic

noncomputable section

open CliffordAlgebra

namespace LieAlgebra.Extension

variable {R M L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]

/-- An extension `0 → M → E → L → 0` of Lie algebras is *central* if `M` is central in `E`:
`⁅incl m, x⁆ = 0` for all `m ∈ M`, `x ∈ E` (so `M` is abelian). Any commutative ring `R`.
See more: Frenkel, Langlands correspondence for loop groups, §A.4, prose (p. 383).
Catalogue: rt-def-central-extension-lie-algebra. -/
def IsCentral (E : Extension R M L) : Prop :=
  ∀ (m : M) (x : E.L), ⁅E.incl m, x⁆ = 0

end LieAlgebra.Extension

section Finite

variable (k : Type*) [Field k] (F : Type*) [AddCommGroup F] [Module k F]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιF" => (ι (QuadraticForm.dualProd k F)).comp (LinearMap.inr k (Module.Dual k F) F)
set_option quotPrecheck false in
set_option hygiene false in
local notation "ιD" => (ι (QuadraticForm.dualProd k F)).comp (LinearMap.inl k (Module.Dual k F) F)

/-- The subspace `End♭` of `Cl(F ⊕ F*)` spanned by `1` and the products `ι v * ι φ`
(`v ∈ F`, `φ ∈ F*`). Here `F` is arbitrary; in the source it is finite-dimensional.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.1, p. 337, unnumbered.
Catalogue: rt-def-central-extension-e-end-f-end-cl-0-1. -/
def CliffordAlgebra.endFlat : Submodule k (CliffordAlgebra (QuadraticForm.dualProd k F)) :=
  Submodule.span k (insert 1 (Set.range fun p : F × Module.Dual k F => ιF p.1 * ιD p.2))

variable (n : Type*) [LieRing n] [LieAlgebra k n]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιn" => (ι (QuadraticForm.dualProd k n)).comp (LinearMap.inr k (Module.Dual k n) n)

/-- `n♭`, the pull-back of `E♭ = End_n^♭` along `ad : n → End(n)`: the pairs `(x, e)`, `e ∈ E♭`,
whose commutator action on `ι(n)` is `ad x`, `⁅e, ι w⁆ = ι ⁅x, w⁆`; the map `a : n♭ → Cl⁰` is `snd`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.6, p. 339.
Catalogue: rt-def-central-extension-n-lie-algebra-n. -/
def LieAlgebra.nFlat : Submodule k (n × CliffordAlgebra (QuadraticForm.dualProd k n)) where
  carrier := {p | p.2 ∈ CliffordAlgebra.endFlat k n ∧
    ∀ w : n, p.2 * ιn w - ιn w * p.2 = ιn ⁅p.1, w⁆}
  zero_mem' := ⟨zero_mem _, fun w => by
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero, sub_self, zero_lie, map_zero]⟩
  add_mem' {p q} hp hq := ⟨add_mem hp.1 hq.1, fun w => by
    simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add, add_lie, map_add, ← hp.2 w,
      ← hq.2 w]
    abel⟩
  smul_mem' r {p} hp := ⟨Submodule.smul_mem _ r hp.1, fun w => by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, mul_smul_comm, smul_lie,
      map_smul, ← hp.2 w, smul_sub]⟩

end Finite

section Tate

variable (k : Type*) [Field k] (F : Type*) [AddCommGroup F] [Module k F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ClT" =>
  CliffordAlgebra (M := F × Module.topDual k F) (Module.topDual.hyperbolicForm k F)
set_option quotPrecheck false in
set_option hygiene false in
local notation "ιl" =>
  (ι (M := F × Module.topDual k F) (Module.topDual.hyperbolicForm k F)).comp
    (LinearMap.inl k F (Module.topDual k F))

/-- The continuous functionals on `F` in the Clifford algebra of `F ⊕ F*`. -/
abbrev CliffordAlgebra.ιTopDual : Module.topDual k F →ₗ[k] ClT :=
  (ι (M := F × Module.topDual k F) (Module.topDual.hyperbolicForm k F)).comp
    (LinearMap.inr k F (Module.topDual k F))

/-- `C` is a *fermionic Fock space* of the Tate space `F`: an irreducible discrete module over
`Cl_F = Cl(F ⊕ F*)`, discrete meaning that the annihilator in `F ⊕ F*` of every `c ∈ C` is open.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.16, unnumbered (p. 344).
Catalogue: rt-def-fermionic-fock-space. -/
def CliffordAlgebra.IsFermionicFockSpace (C : Type*) [AddCommGroup C] [Module ClT C] : Prop :=
  IsSimpleModule ClT C ∧
    ∀ c : C, IsOpen {x : F × Module.topDual k F |
      ι (M := F × Module.topDual k F) (Module.topDual.hyperbolicForm k F) x • c = 0}

variable (C : Type*) [AddCommGroup C] [Module k C] [Module ClT C] [IsScalarTower k ClT C]
  [ContinuousConstSMul k F]

/-- Tate's central extension `E♮` of `E^Lie = End(F)` (continuous endomorphisms) by `k`, acting on
the fermionic Fock space `C` of `F`: the pairs `(A, e)`, `e ∈ End C`, with `⁅e, ι v⁆ = ι(A v)`
(`v ∈ F`) and `⁅e, ι φ⁆ = -ι(φ ∘ A)` (`φ ∈ F*`), i.e. `e` acts as `Ĉl⁰₁` does; the projection is
`(A, e) ↦ A`.  As `C` is irreducible, only scalars lie over `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §7.13.17, unnumbered
(p. 345).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.8, prose (p. 118).
Catalogue: rt-con-tate-s-central-extension. -/
def CliffordAlgebra.tateCentralExtension (_hC : CliffordAlgebra.IsFermionicFockSpace k F C) :
    Submodule k (Module.End k F × Module.End k C) where
  carrier := {p | Continuous p.1 ∧ (∀ v c, p.2 (ιl v • c) - ιl v • p.2 c = ιl (p.1 v) • c) ∧
    ∀ φ, ∃ ψ : Module.topDual k F, (∀ v, ψ.1 v = -φ.1 (p.1 v)) ∧
      ∀ c, p.2 (CliffordAlgebra.ιTopDual k F φ • c) - CliffordAlgebra.ιTopDual k F φ • p.2 c =
        CliffordAlgebra.ιTopDual k F ψ • c}
  zero_mem' := ⟨show Continuous fun _ : F => (0 : F) from continuous_const, fun v c => by
      simp only [Prod.fst_zero, Prod.snd_zero, LinearMap.zero_apply, smul_zero, sub_self, map_zero,
        zero_smul],
    fun φ => ⟨0, fun v => by
      simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply, Prod.fst_zero, map_zero, neg_zero],
      fun c => by
      simp only [Prod.snd_zero, LinearMap.zero_apply, smul_zero, sub_self, map_zero, zero_smul]⟩⟩
  add_mem' {p q} hp hq := by
    refine ⟨show Continuous fun x => p.1 x + q.1 x from hp.1.add hq.1, fun v c => ?_,
      fun φ => ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, add_smul, smul_add,
        ← hp.2.1 v c, ← hq.2.1 v c]
      abel
    · obtain ⟨ψ₁, h₁, h₁'⟩ := hp.2.2 φ
      obtain ⟨ψ₂, h₂, h₂'⟩ := hq.2.2 φ
      refine ⟨ψ₁ + ψ₂, fun v => ?_, fun c => ?_⟩
      · simp only [Submodule.coe_add, LinearMap.add_apply, Prod.fst_add, map_add, h₁, h₂, neg_add]
      · simp only [Prod.snd_add, LinearMap.add_apply, map_add, add_smul, smul_add, ← h₁' c, ← h₂' c]
        abel
  smul_mem' r {p} hp := by
    refine ⟨show Continuous fun x => r • p.1 x from hp.1.const_smul r,
      fun v c => ?_, fun φ => ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_assoc,
        ← hp.2.1 v c, smul_sub, smul_comm (ιl v) r]
    · obtain ⟨ψ, h, h'⟩ := hp.2.2 φ
      refine ⟨r • ψ, fun v => ?_, fun c => ?_⟩
      · simp only [Submodule.coe_smul, LinearMap.smul_apply, Prod.smul_fst, map_smul, h,
          smul_eq_mul, mul_neg]
      · simp only [Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_assoc, ← h' c, smul_sub,
          smul_comm (CliffordAlgebra.ιTopDual k F φ) r]

end Tate

section TateLie

variable (k : Type*) [Field k] (n : Type*) [LieRing n] [LieAlgebra k n] [TopologicalSpace n]
  [IsTopologicalAddGroup n] [ContinuousConstSMul k n] (C : Type*) [AddCommGroup C] [Module k C]
  [Module (CliffordAlgebra (M := n × Module.topDual k n) (Module.topDual.hyperbolicForm k n)) C]
  [IsScalarTower k
    (CliffordAlgebra (M := n × Module.topDual k n) (Module.topDual.hyperbolicForm k n)) C]
  (hC : CliffordAlgebra.IsFermionicFockSpace k n C)

/-- The pairs `(x, q)` with `x ∈ n` and `q` in Tate's central extension for `n` acting on `C`,
whose endomorphism component is `ad x`. The topology is not recorded.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.24, unnumbered (p. 351).
Catalogue: rt-con-central-extension-n-tate-lie-algebra-n. -/
def LieAlgebra.nNatural : Submodule k (n × CliffordAlgebra.tateCentralExtension k n C hC) where
  carrier := {q | ∀ w, (q.2 : Module.End k n × Module.End k C).1 w = ⁅q.1, w⁆}
  zero_mem' w := by
    simp only [Prod.snd_zero, ZeroMemClass.coe_zero, Prod.fst_zero, LinearMap.zero_apply, zero_lie]
  add_mem' {a b} ha hb w := by
    simp only [Prod.snd_add, Submodule.coe_add, Prod.fst_add, LinearMap.add_apply, ha w, hb w,
      add_lie]
  smul_mem' r {a} ha w := by
    simp only [Prod.smul_snd, Submodule.coe_smul, Prod.smul_fst, LinearMap.smul_apply, ha w,
      smul_lie]

end TateLie

/-- The fibre at `g` of the line bundle `P_can` realising the Tate extension `G_can` (`G` acting on
the Tate space `V` with lattice `L₀`, `V = 𝔤((t))`, `L₀ = 𝔤[[t]]` under `Ad`): the relative
determinant `det(L₀, Ad_g L₀) = det(g L₀/U) ⊗ det(L₀/U)^{-1}`, `U = L₀ ∩ g L₀`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §21.4, p. 131, unnumbered.
Catalogue: rt-con-determinant-line-bundle-tate-central-extension. -/
abbrev Submodule.canonicalDetLine {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (L₀ : Submodule k V) (g : V ≃ₗ[k] V) : Type _ :=
  Submodule.RelDet L₀ (L₀.map (g : V →ₗ[k] V))

namespace LieAlgebra.Extension

variable {R M L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]

/-- The fibre product `E₁ ×_L E₂` of two extensions of `L`, first step of their Baer sum.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.13, unnumbered (p. 342).
Catalogue: rt-con-reduced-lie-algebra-h-central-extension-h-flat. -/
def fiberProd (E₁ E₂ : Extension R M L) : LieSubalgebra R (E₁.L × E₂.L) where
  carrier := {p | E₁.proj p.1 = E₂.proj p.2}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, map_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at ha hb ⊢
    rw [ha, hb]
  smul_mem' r {a} ha := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smul] at ha ⊢
    rw [ha]
  lie_mem' {a b} ha hb := by
    have ha' : E₁.proj a.1 = E₂.proj a.2 := ha
    have hb' : E₁.proj b.1 = E₂.proj b.2 := hb
    show E₁.proj ⁅a.1, b.1⁆ = E₂.proj ⁅a.2, b.2⁆
    rw [LieHom.map_lie, LieHom.map_lie, ha', hb']

variable (E₀ E₁ : Extension R M L)

/-- The data of §7.13.13 from which `h♭` is formed (not constructed here from situation 7.13.11):
the central extensions `b₀` (normaliser of `l(n♭)`) and `b♭` (pull-back of `End♭`) of `b` by `C`,
the ideal `n ⊆ b`, and a splitting `s : n → b₀ ×_b b♭` lying over `n` (a Lie map into the fibre
product; the source's `s` lands in the Baer sum `b♮`) which is `b`-invariant in `b♮`:
`⁅y, s x⁆ - s ⁅ȳ, x⁆` lies in the antidiagonal `(incl c, -incl c)`, `ȳ` the image of `y` in `b`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.13, unnumbered (p. 342).
Catalogue: rt-con-reduced-lie-algebra-h-central-extension-h-flat. -/
structure ReductionDatum where
  /-- `b₀` is a central extension of `b` by `C`. -/
  isCentral₀ : E₀.IsCentral
  /-- `b♭` is a central extension of `b` by `C`. -/
  isCentral₁ : E₁.IsCentral
  /-- The ideal `n ⊆ b`. -/
  n : LieIdeal R L
  /-- The splitting `s : n → b₀ ×_b b♭` over `n`. -/
  s : n →ₗ⁅R⁆ fiberProd E₀ E₁
  /-- `s` lies over `n`: the `b₀`-component of `s x` projects to `x`. -/
  proj_s : ∀ x, E₀.proj (s x : E₀.L × E₁.L).1 = x
  /-- `s` is `b`-invariant in the Baer sum: `⁅y, s x⁆ - s ⁅ȳ, x⁆` is in the antidiagonal. -/
  invariant : ∀ (y : fiberProd E₀ E₁) (x : n), ∃ m : M,
    ((⁅y, s x⁆ - s ⟨⁅E₀.proj (y : E₀.L × E₁.L).1, (x : L)⁆, n.lie_mem x.2⟩ : fiberProd E₀ E₁) :
      E₀.L × E₁.L) = (E₀.incl m, -E₁.incl m)

variable {E₀ E₁}

/-- The ideal of `b₀ ×_b b♭` generated by the antidiagonal `(incl c, -incl c)` (the Baer sum
`b♮` is the quotient by it) and by `s(n)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.13, unnumbered (p. 342).
Catalogue: rt-con-reduced-lie-algebra-h-central-extension-h-flat. -/
def ReductionDatum.relations (D : ReductionDatum E₀ E₁) : LieIdeal R (fiberProd E₀ E₁) :=
  LieSubmodule.lieSpan R (fiberProd E₀ E₁)
    ({x | ∃ m, (x : E₀.L × E₁.L) = (E₀.incl m, -E₁.incl m)} ∪ Set.range D.s)

/-- `h♭ := b♮ / s(n)`, with `b♮` the Baer sum of `b₀` and `b♭`: a central extension of `b/n` by
`C`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.13, unnumbered (p. 342).
Catalogue: rt-con-reduced-lie-algebra-h-central-extension-h-flat. -/
abbrev ReductionDatum.hFlat (D : ReductionDatum E₀ E₁) : Type _ :=
  fiberProd E₀ E₁ ⧸ D.relations

/-- The centre of `h♭`: the Lie map `M → h♭`, `m ↦ [(incl m, 0)]`, the first map of the extension
`0 → C → h♭ → h → 0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.13, unnumbered (p. 342).
Catalogue: rt-con-reduced-lie-algebra-h-central-extension-h-flat. -/
def ReductionDatum.hFlatIncl (D : ReductionDatum E₀ E₁) : M →ₗ⁅R⁆ D.hFlat where
  toFun m := LieSubmodule.Quotient.mk' D.relations ⟨(E₀.incl m, 0), by
    show E₀.proj (E₀.incl m) = E₁.proj 0
    rw [Extension.proj_incl, map_zero]⟩
  map_add' m m' := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (Prod.ext (map_add E₀.incl m m') (add_zero 0).symm))
  map_smul' r m := by
    rw [← map_smul]
    exact congrArg _ (Subtype.ext (Prod.ext (map_smul E₀.incl r m) (smul_zero r).symm))
  map_lie' {m m'} := by
    show _ = LieSubmodule.Quotient.mk' D.relations ⁅_, _⁆
    exact congrArg _ (Subtype.ext (Prod.ext (LieHom.map_lie E₀.incl m m') (lie_zero 0).symm))

/-- The projection of `h♭` onto `h = b/n`: the Lie map `[(p₀, p₁)] ↦ [proj p₀]`, induced by
`E₀.proj` (it kills the antidiagonal and, as `s` lies over `n`, `s(n)`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.13, unnumbered (p. 342).
Catalogue: rt-con-reduced-lie-algebra-h-central-extension-h-flat. -/
def ReductionDatum.hFlatProj (D : ReductionDatum E₀ E₁) : D.hFlat →ₗ⁅R⁆ L ⧸ D.n :=
  let φ : fiberProd E₀ E₁ →ₗ⁅R⁆ L ⧸ D.n :=
    { toLinearMap := (LieSubmodule.Quotient.mk' D.n : L →ₗ[R] L ⧸ D.n) ∘ₗ
        (E₀.proj : E₀.L →ₗ[R] L) ∘ₗ LinearMap.fst R E₀.L E₁.L ∘ₗ
          (fiberProd E₀ E₁).toSubmodule.subtype
      map_lie' := fun {x y} => by
        show LieSubmodule.Quotient.mk' D.n (E₀.proj ⁅(x : E₀.L × E₁.L).1, (y : E₀.L × E₁.L).1⁆) = _
        rw [LieHom.map_lie]
        rfl }
  { D.relations.toSubmodule.liftQ (φ : fiberProd E₀ E₁ →ₗ[R] L ⧸ D.n) (by
      have h : D.relations ≤ φ.ker := LieSubmodule.lieSpan_le.mpr (by
        rintro p (⟨m, hm⟩ | ⟨x, rfl⟩) <;> rw [SetLike.mem_coe, LieHom.mem_ker]
        · show LieSubmodule.Quotient.mk' D.n (E₀.proj (p : E₀.L × E₁.L).1) = 0
          rw [hm, Extension.proj_incl, map_zero]
        · show LieSubmodule.Quotient.mk' D.n (E₀.proj (D.s x : E₀.L × E₁.L).1) = 0
          rw [D.proj_s, LieSubmodule.Quotient.mk_eq_zero]
          exact x.2)
      exact fun p hp => LieHom.mem_ker.mp (h hp)) with
    map_lie' := fun {x y} => by
      induction x using Quotient.inductionOn'
      induction y using Quotient.inductionOn'
      exact φ.map_lie _ _ }

end LieAlgebra.Extension
