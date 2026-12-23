import Canon.Algebra.Lie.LanglandsDual.Basic
import Canon.Algebra.Lie.Loop.Basic
import Canon.Algebra.Lie.Extension.Cocycle
import Canon.AlgebraicTopology.TQFT.FiniteGauge.CentralExtension
import Mathlib.Algebra.Lie.Classical
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open LieModule.Cohomology FreeGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The central element `𝟏 = (0, 1)` of the one-dimensional central extension `L ⊕ R𝟏` of `L`
defined by a two-cocycle `c` with trivial coefficients `R` (for `ĝ_κ`, `AffineKacMoody.center`).
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, p. 74, prose.
Catalogue: rt-def-level. -/
def ofTwoCocycle.central (c : twoCocycle R L (TrivialLieModule R L R)) : ofTwoCocycle c :=
  ofProd c (0, (TrivialLieModule.equiv R L R).symm 1)

/-- A representation `M` of the central extension `L̂ = ofTwoCocycle c` (e.g. `ĝ`) has *level*
`k` if the central element `𝟏` acts on `M` by multiplication by `k`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, p. 74, prose.
Catalogue: rt-def-level. -/
def HasLevel (c : twoCocycle R L (TrivialLieModule R L R)) (M : Type*) [AddCommGroup M]
    [Module R M] [LieRingModule (ofTwoCocycle c) M] (k : R) : Prop :=
  ∀ m : M, ⁅ofTwoCocycle.central c, m⁆ = k • m

variable (R L) [Invertible (2 : R)]

/-- The *critical invariant form* `κ_c = -½ κ_Kil`, minus one half of the Killing form.
Representations of `ĝ_{κ_c}` of level one are the representations of critical level.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
algebras*, p. 2, prose.
See more: Frenkel, *Langlands correspondence for loop groups*, Formula (2.1-10), p. 38, prose.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §8.1, p. 86.
See more: Frenkel, *Langlands correspondence for loop groups*, §1.3.6, unnumbered, p. 30.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture II*, §2.1.5.
See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL(2)*, §10.1.9.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §8, p. 85.
See more: Frenkel, *Langlands correspondence for loop groups*, p. 64, prose.
Catalogue: rt-def-critical-level. -/
def criticalForm : LinearMap.BilinForm R L :=
  -(⅟2 : R) • killingForm R L

variable {R L}

/-- The level `κ' = -κ + 2κ_c` that Frenkel–Gaitsgory §10.2 pair with `κ`: the Tate extension of
the adjoint action has the level `κ_Kil = -2κ_c`, so its Baer sum with the extension of level `κ'`
has level `-κ`, and the critical level is paired with itself. The source has `-κ - 2κ_c`, where, as we read it,
neither holds; the sign of `κ_c` looks like a misprint and differs here.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
algebras*, §10.2, unnumbered.
Catalogue: rt-con-central-extensions-l-g-l-b-l-b-l-b-l-h-l-h. -/
def tateComplementLevel (κ : LinearMap.BilinForm R L) : LinearMap.BilinForm R L :=
  -κ + (2 : R) • criticalForm R L

/-- The central extension of the loop algebra `P[t, t⁻¹]` of a subalgebra `P ⊆ 𝔤`
induced from `ĝ_κ` along `P ⊆ 𝔤`: the residue cocycle of `κ|_P`, with the sign of
`AffineKacMoody`, so `[a_m, b_n] = [a, b]_{m+n} + m κ(a, b) δ_{m+n,0} 𝟏`. For `P = 𝔭⁻` it is
`𝔭̂⁻_κ`; for `P = 𝔟` it is `L_{𝔟,κ}`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III*, §3.2.1, unnumbered.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
algebras*, §10.2, unnumbered.
Catalogue: rt-con-central-extension-phat-kappa-l. -/
abbrev inducedLoopExtension [IsAddTorsionFree R] (P : LieSubalgebra R L)
    (κ : LinearMap.BilinForm R L) (hκ : κ.IsSymm ∧ κ.lieInvariant L) : Type _ :=
  ofTwoCocycle (LoopAlgebra.twoCocycleOfBilinear R ℤ P
    (-κ.compl₁₂ P.incl.toLinearMap P.incl.toLinearMap)
    (fun x y z => by simp [hκ.2 (x : L) y z])
    (LinearMap.BilinForm.isSymm_def.mpr fun x y => by simp [hκ.1.eq (x : L) y]))

set_option maxSynthPendingDepth 3 in
/-- `𝔤'^-_can`: the Baer sum of the canonical (Tate) central extension `𝔤^-_can`, of cocycle
`cCan`, with the opposite of the central extension `𝔤'` of cocycle `c'`; that is, the extension
of cocycle `cCan - c'`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
algebras*, §21.9, p. 136, unnumbered.
Catalogue: rt-con-central-extension-g-can. -/
abbrev canonicalBaerDifference {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] (cCan c' : twoCocycle R L M) : Type _ :=
  ofTwoCocycle (cCan - c')

end LieAlgebra

namespace LieAlgebra.SpecialLinear

variable (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]

/-- The normalized invariant form `κ₀(x, y) = tr(xy)` on `𝔰𝔩_n`, so on `𝔰𝔩₂` `κ₀(h, h) = 2` and
`κ₀(e, f) = 1`; the form `k κ₀` is labelled by the level `k`, the critical one being `k = -2`.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.2.2, unnumbered, p. 174.
Catalogue: rt-not-normalized-invariant-form-level-k-sl2. -/
def normalizedForm : LinearMap.BilinForm R (sl n R) :=
  ((LinearMap.mul R (Matrix n n R)).compl₁₂ (sl n R).incl.toLinearMap
    (sl n R).incl.toLinearMap).compr₂ (Matrix.traceLinearMap n R R)

end LieAlgebra.SpecialLinear

/-- A central extension `Ĝ = E` of the loop group `G((t))` by `𝔾_m`, at `k`-points: a central
group extension `1 → kˣ → E → G(k((t))) → 1`, where `G = Spec H`.
See more: Frenkel, *Langlands correspondence for loop groups*, §1.3.1, unnumbered, p. 20.
Catalogue: rt-def-central-extension-loop-group-g. -/
structure HopfAlgebra.LoopGroupCentralExtension (k H E : Type*) [CommRing k] [CommRing H]
    [HopfAlgebra k H] [Group E] where
  /-- The extension `1 → kˣ → Ĝ → G((t)) → 1`. -/
  toGroupExtension : GroupExtension kˣ E (WithConv (H →ₐ[k] LaurentSeries k))ˣ
  /-- `kˣ` is central in `Ĝ`. -/
  isCentral : toGroupExtension.IsCentral

namespace MonoidHom

variable {μ P Γ : Type*} [CommGroup μ] [Group P] [Group Γ] (φ : Γ →* P) (E : Type*)
  [MulAction (P →* μ) E]

/-- The relations of `G(K_S)^E` on the symbols `α ∈ μ` and `⟨g, e⟩`: `α β = (αβ)`,
`⟨g₁g₂, e⟩ = ⟨g₁, e⟩⟨g₂, e⟩`, `⟨g, χe⟩ = χ(φ g)⟨g, e⟩`, `α⟨g, e⟩ = ⟨g, e⟩α`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §4.1.8, unnumbered.
Catalogue: rt-con-central-extension-g-e-g-∞-generators-relations. -/
def torsorExtensionRels : Set (FreeGroup (μ ⊕ Γ × E)) :=
  {r | (∃ a b : μ, r = of (.inl a) * of (.inl b) * (of (.inl (a * b)))⁻¹) ∨
    (∃ g₁ g₂ e, r = of (.inr (g₁ * g₂, e)) * (of (.inr (g₁, e)) * of (.inr (g₂, e)))⁻¹) ∨
    (∃ (g : Γ) (e : E) (χ : P →* μ),
      r = of (.inr (g, χ • e)) * (of (.inl (χ (φ g))) * of (.inr (g, e)))⁻¹) ∨
    (∃ a g e, r = of (.inl a) * of (.inr (g, e)) * (of (.inr (g, e)) * of (.inl a))⁻¹)}

/-- The group `G(K_S)^E` generated by `μ` (the source's `μ_∞`) and symbols `⟨g, e⟩`, `g ∈ Γ`
(the source's `G(K_S)`), `e ∈ E` (the source's `E_S`, a torsor under `(Π^∨)^S = Hom(P, μ)`),
subject to `torsorExtensionRels`: a central extension of `Γ` by `μ`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §4.1.8, unnumbered.
Catalogue: rt-con-central-extension-g-e-g-∞-generators-relations. -/
abbrev torsorExtension : Type _ :=
  PresentedGroup (torsorExtensionRels (μ := μ) φ E)

end MonoidHom

namespace GroupExtension

variable {ι k : Type*} [CommRing k] {G Et : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (Et i)]
  (S : ∀ i, GroupExtension kˣ (Et i) (G i)) (θ : ∀ i, G i →* Multiplicative (ZMod 2))

/-- The super-sum relations on the symbols `(c)`, `c ∈ 𝔾_m = kˣ`, and `⟨i, x⟩`, `x ∈ G̃_i`:
`(c)(d) = (cd)`, each `G̃_i` maps homomorphically, `⟨i, c⟩ = (c)` for `c ∈ kˣ ⊆ G̃_i` (so the copies
of `𝔾_m` are identified with the `(c)`), and for `i ≠ j` the symbols super-commute:
`⟨i, x⟩⟨j, y⟩ = ⟨j, y⟩⟨i, x⟩ ((-1)^{θ_i(x) θ_j(y)})` (the sign of the standard extension `A`).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §4.3.6, Remark.
Catalogue: rt-def-super-sum-central-extensions. -/
def superSumRels : Set (FreeGroup (kˣ ⊕ Σ i, Et i)) :=
  {r | (∃ c d : kˣ, r = of (.inl c) * of (.inl d) * (of (.inl (c * d)))⁻¹) ∨
    (∃ (i : ι) (x y : Et i),
      r = of (.inr ⟨i, x⟩) * of (.inr ⟨i, y⟩) * (of (.inr ⟨i, x * y⟩))⁻¹) ∨
    (∃ (i : ι) (c : kˣ), r = of (.inr ⟨i, (S i).inl c⟩) * (of (.inl c))⁻¹) ∨
    (∃ (i j : ι) (x : Et i) (y : Et j), i ≠ j ∧ r = of (.inr ⟨i, x⟩) * of (.inr ⟨j, y⟩) *
      (of (.inr ⟨j, y⟩) * of (.inr ⟨i, x⟩) * of (.inl ((-1) ^ (Multiplicative.toAdd
        (θ i ((S i).rightHom x)) * Multiplicative.toAdd (θ j ((S j).rightHom y))).val)))⁻¹)}

/-- The *super-sum* of central extensions `G̃_i` of `G_i` by `𝔾_m` relative to `θ_i : G_i → ℤ/2`:
the Baer sum of the `G̃_i` twisted by the pullback along `⊕ θ_i` of the standard extension
`A = ⟨𝔾_m, e_i | e_i² = 1, e_i e_j = -e_j e_i⟩`, presented by `superSumRels`. `𝔾_m` has its own
generators `(c)`, so for `I = ∅` the super-sum is `𝔾_m = kˣ`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §4.3.6, Remark.
Catalogue: rt-def-super-sum-central-extensions. -/
abbrev superSum : Type _ :=
  PresentedGroup (superSumRels S θ)

end GroupExtension
