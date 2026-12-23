import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.Topology.FiberBundle.SphereBundle
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u

open Matrix CategoryTheory PointedTopCat
open scoped Topology

noncomputable section

namespace Bundle

/-- A real vector bundle `V ⊆ X × ℝ^ι`: continuous orthogonal projections `P x` onto `V_x`.
Only bundles embedded in X × ℝ^ι: all over compact Hausdorff X (Hatcher 1.4), not the
tautological line over ℝP^∞; rank may jump between components.  It is the carrier of the embedded
models below; the Donovan–Karoubi twisting of an arbitrary real vector bundle is
`Bundle.cliffordBundle`. -/
structure EmbeddedBundle (X : Type u) [TopologicalSpace X] (ι : Type) [Fintype ι] where
  /-- The projections `P x` onto the fibres `V_x ⊆ ℝ^ι`. -/
  proj : C(X, Matrix ι ι ℝ)
  /-- Each `P x` is an orthogonal projection: symmetric and idempotent. -/
  isProj : ∀ x, (proj x)ᵀ = proj x ∧ IsIdempotentElem (proj x)

variable {X : Type u} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- The pullback `f^*V`, with projections `P ∘ f`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
def EmbeddedBundle.pullback {Y : Type u} [TopologicalSpace Y] (V : EmbeddedBundle X ι)
    (f : C(Y, X)) : EmbeddedBundle Y ι := ⟨V.proj.comp f, fun y => V.isProj (f y)⟩

/-- The Whitney sum `V ⊕ V' ⊆ X × ℝ^{ι ⊕ κ}`, with block-diagonal projections `diag(P, P')`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
def EmbeddedBundle.sum {κ : Type} [Fintype κ] (V : EmbeddedBundle X ι) (V' : EmbeddedBundle X κ) :
    EmbeddedBundle X (ι ⊕ κ) where
  proj := ⟨fun x => fromBlocks (V.proj x) 0 0 (V'.proj x),
    V.proj.continuous.matrix_fromBlocks continuous_const continuous_const V'.proj.continuous⟩
  isProj x := by
    refine ⟨?_, ?_⟩
    · simp only [ContinuousMap.coe_mk, fromBlocks_transpose, (V.isProj x).1, (V'.isProj x).1,
        transpose_zero]
    · simp only [IsIdempotentElem, ContinuousMap.coe_mk, fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, (V.isProj x).2.eq, (V'.isProj x).2.eq]

/-- The trivial bundle `X × ℝ^κ`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.7).
Catalogue: qt-def-spin-c-orientation-of-k-theory. -/
def EmbeddedBundle.trivial (X : Type u) [TopologicalSpace X] (κ : Type) [Fintype κ]
    [DecidableEq κ] : EmbeddedBundle X κ :=
  ⟨ContinuousMap.const X 1, fun _ => ⟨transpose_one, IsIdempotentElem.one⟩⟩

/-- `V ≅ V'`: continuous `A x : ℝ^ι → ℝ^κ`, `B x : ℝ^κ → ℝ^ι` with `A = P' A P`, `B = P B P'`,
`B A = P`, `A B = P'`, i.e. mutually inverse linear isomorphisms `V_x ≅ V'_x`, continuous in `x`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.12).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Manifolds,
and Homotopy.
Catalogue: qt-def-the-spectrum-picg-k-the-connective-spectrum-ko-and-the-twist. -/
def EmbeddedBundle.Isomorphic {κ : Type} [Fintype κ] (V : EmbeddedBundle X ι)
    (V' : EmbeddedBundle X κ) : Prop :=
  ∃ (A : C(X, Matrix κ ι ℝ)) (B : C(X, Matrix ι κ ℝ)), ∀ x,
    A x = V'.proj x * A x * V.proj x ∧ B x = V.proj x * B x * V'.proj x ∧
      B x * A x = V.proj x ∧ A x * B x = V'.proj x

/-- `V`, `V'` are stably isomorphic: `V ⊕ ℝⁿ ≅ V' ⊕ ℝⁿ` for some common `n`, i.e. `[V] = [V']` in
the Grothendieck group `KO⁰(X)` of real bundles, for `X` compact Hausdorff.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.12).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Manifolds,
and Homotopy.
Catalogue: qt-def-the-spectrum-picg-k-the-connective-spectrum-ko-and-the-twist. -/
def EmbeddedBundle.StablyIsomorphic {κ : Type} [Fintype κ] (V : EmbeddedBundle X ι)
    (V' : EmbeddedBundle X κ) : Prop :=
  ∃ n : ℕ, (V.sum (.trivial X (Fin n))).Isomorphic (V'.sum (.trivial X (Fin n)))

/-- The complexified fibre `V_x ⊗ ℂ = range (P x) ⊆ ℂ^ι`.
Only for `V` embedded in `X × ℝ^ι` (all bundles when `X` is compact Hausdorff).
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered (K-theory).
Catalogue: qt-def-donovan-karoubi-twisting-of-k-theory. -/
def complexFibre (V : EmbeddedBundle X ι) (x : X) : Submodule ℂ (ι → ℂ) :=
  LinearMap.range ((V.proj x).map ((↑) : ℝ → ℂ)).mulVecLin

/-- The quadratic form `v ↦ Σᵢ sᵢ vᵢ²` on `V_x ⊗ ℂ`, for signs `sᵢ = ±1`.
The metric is the one induced from `ℝ^ι`. `s` is a sign device (`-1` on `V`, `+1` on a
subtracted summand); the form may degenerate for other `s`; the source prints no sign.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered (K-theory).
Catalogue: qt-def-donovan-karoubi-twisting-of-k-theory. -/
def cliffordForm (V : EmbeddedBundle X ι) (s : ι → ℤˣ) (x : X) :
    QuadraticForm ℂ (complexFibre V x) :=
  (QuadraticMap.weightedSumSquares ℂ fun i => ((s i : ℤ) : ℂ)).comp (complexFibre V x).subtype

/-- The Clifford algebra `Cl(V_x ⊗ ℂ)`, `v² = -|v|²`, of the fibre at `x`: the fibre of the
twisting `τ_V` in the embedded model, without a topology of a bundle of algebras. -/
abbrev EmbeddedBundle.cliffordAlgebra (V : EmbeddedBundle X ι) (x : X) : Type :=
  CliffordAlgebra (cliffordForm V (fun _ => -1) x)

/-- Clifford multiplication `c(v) = Σᵢ vᵢ γᵢ` by `v ∈ ℂ^ι`.
The page prints no formula `c(v) = Σ vᵢγᵢ`. It is defined for all `v ∈ ℂ^ι`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered (after 2.7).
Catalogue: qt-def-twisted-k-theory-class-twisted-vector-bundle. -/
def cliffordMul {κ : Type} [Fintype κ] (γ : ι → Matrix κ κ ℂ) (v : ι → ℂ) : Matrix κ κ ℂ :=
  ∑ i, v i • γ i

/-- A bundle of graded modules over the Clifford algebras `Cl(V_x ⊗ ℂ, Σ sᵢ vᵢ²)` of the fibres of
an embedded bundle `V`: a subbundle `W ⊆ X × ℂ^κ` stable under the grading `ε`, with an odd
multiplication `c(v) = Σ vᵢ γᵢ`, continuous in `x`, such that `c(v)² = Σ sᵢ vᵢ²` on `W_x` for
`v ∈ V_x ⊗ ℂ`. The signs `s = -1` give the modules over the Donovan–Karoubi twisting of `V`.
This is the carrier of the embedded models below; the modules over an arbitrary bundle of graded
algebras are `KTheory.GradedTwistedBundle`. -/
structure CliffordModuleBundle (V : EmbeddedBundle X ι) (s : ι → ℤˣ) (κ : Type) [Fintype κ]
    [DecidableEq κ] where
  /-- The projections `W x` onto the fibres `W_x ⊆ ℂ^κ`. -/
  W : C(X, Matrix κ κ ℂ)
  /-- Each `W x` is idempotent. -/
  W_idem : ∀ x, IsIdempotentElem (W x)
  /-- The grading involution `ε` of `ℂ^κ`. -/
  ε : Matrix κ κ ℂ
  /-- `ε² = 1`. -/
  ε_sq : ε * ε = 1
  /-- `W` is graded: `W x` commutes with `ε`. -/
  W_ε : ∀ x, W x * ε = ε * W x
  /-- Clifford multiplication `γ x i` by the `i`-th basis vector of `ℂ^ι`. -/
  γ : C(X, ι → Matrix κ κ ℂ)
  /-- Clifford multiplication preserves `W`. -/
  γ_W : ∀ x i, γ x i * W x = W x * γ x i
  /-- Clifford multiplication is odd: it anticommutes with `ε`. -/
  γ_ε : ∀ x i, γ x i * ε = -(ε * γ x i)
  /-- The Clifford relation `c(v)² = Σ sᵢ vᵢ²` on `W_x`, for `v ∈ V_x ⊗ ℂ`. -/
  clifford : ∀ x, ∀ v ∈ complexFibre V x,
    cliffordMul (γ x) v * cliffordMul (γ x) v * W x =
      QuadraticMap.weightedSumSquares ℂ (fun i => ((s i : ℤ) : ℂ)) v • W x

namespace CliffordModuleBundle
variable {V : EmbeddedBundle X ι} {s : ι → ℤˣ} {κ : Type} [Fintype κ] [DecidableEq κ]
  (E : CliffordModuleBundle V s κ)

/-- The module structure `Cl(V_x ⊗ ℂ) → End(W_x)` induced by `c` (universal property).
The fibre at `x` of the left `A`-module structure (the print says neither left nor right),
for `V ⊆ X × ℝ^ι`, `W ⊆ X × ℂ^κ` (compact Hausdorff regime), graded modules.
`action x (ι v) w = c(v) w` is `DonovanKaroubiSanity.action_ι_val`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered (after 2.7).
Catalogue: qt-def-twisted-k-theory-class-twisted-vector-bundle. -/
def action (x : X) :
    CliffordAlgebra (cliffordForm V s x) →ₐ[ℂ] Module.End ℂ (LinearMap.range (E.W x).mulVecLin) :=
  have hc (v : ι → ℂ) : cliffordMul (E.γ x) v * E.W x = E.W x * cliffordMul (E.γ x) v := by
    simp only [cliffordMul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, E.γ_W]
  CliffordAlgebra.lift _
    ⟨{ toFun := fun v => (cliffordMul (E.γ x) v).mulVecLin.restrict fun w ⟨u, hu⟩ =>
          ⟨cliffordMul (E.γ x) v *ᵥ u, by
            rw [← hu, mulVecLin_apply, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
              mulVec_mulVec, hc]⟩
       map_add' := fun v w => by
         ext z
         simp only [cliffordMul, Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
           mulVecLin_add, LinearMap.coe_restrict_apply, LinearMap.add_apply, Submodule.coe_add]
       map_smul' := fun c v => by
         ext z
         simp only [cliffordMul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
           ← Finset.smul_sum, map_smul, LinearMap.coe_restrict_apply, LinearMap.smul_apply,
           RingHom.id_apply] },
     fun v => by
       ext ⟨z, u, rfl⟩ : 2
       simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
         LinearMap.coe_restrict_apply, mulVecLin_apply, mulVec_mulVec, ← mul_assoc,
         E.clifford x v v.2, smul_mulVec, cliffordForm, QuadraticMap.comp_apply,
         Submodule.subtype_apply, Module.algebraMap_end_apply, SetLike.mk_smul_mk]⟩

/-- `E` trivializes the twisting: `Cl(V_x ⊗ ℂ) ≅ End(W_x)` for every `x`.
`W` too is embedded, in `X × ℂ^κ` (the ranges of the idempotents `W x`, graded by a constant
`ε`), so `W` ranges over graded subbundles of `X × ℂ^κ` only.
Only for `V` embedded in `X × ℝ^ι` (all bundles when `X` is compact Hausdorff).
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered (K-theory).
Catalogue: qt-def-donovan-karoubi-twisting-of-k-theory. -/
def IsMoritaTrivialization : Prop := ∀ x, Function.Bijective (E.action x)

end CliffordModuleBundle

/-- `τ_V` has a Morita trivialization `Cl(V) ≅ End(W)` on a graded subbundle `W ⊆ X × ℂ^n`, in the
embedded model; for arbitrary bundles see `Bundle.VirtualBundle.IsTwistingTrivial`. -/
def EmbeddedBundle.HasMoritaTrivialization (V : EmbeddedBundle X ι) : Prop :=
  ∃ (n : ℕ) (E : CliffordModuleBundle V (fun _ => -1) (Fin n)), E.IsMoritaTrivialization

end Bundle

namespace KTheory
open Bundle

/-- The `0`-space `Y₀` of an Ω-spectrum `Y` (May's infinite loop sequence).
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
abbrev zeroSpace (Y : LoopSequence.{0} ⊤) : PointedTopCat.{0} := (LoopSequence.forget ⊤).obj Y

/-- The loop product `μ : Y₀ × Y₀ → Y₀` of an Ω-spectrum: concatenation of loops under the
identification `Y₀ ≅ ΩY₁`, the H-space structure of the infinite loop space `Y₀`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
def loopMul (Y : LoopSequence.{0} ⊤) :
    C((zeroSpace Y).right × (zeroSpace Y).right, (zeroSpace Y).right) :=
  let e := Y.iso 0 le_top
  let f : C((zeroSpace Y).right, Path (Y.obj ⟨1, le_top⟩).pt (Y.obj ⟨1, le_top⟩).pt) :=
    e.hom.right.hom
  e.inv.right.hom.comp ⟨fun p => (f p.1).trans (f p.2),
    (f.continuous.comp continuous_fst).path_trans (f.continuous.comp continuous_snd)⟩

/-- The identification `Y₀ ≅ ΩY₁` of an Ω-spectrum, as a map to loops.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
def loopZero (Y : LoopSequence.{0} ⊤) :
    C((zeroSpace Y).right, Path (Y.obj ⟨1, le_top⟩).pt (Y.obj ⟨1, le_top⟩).pt) :=
  (Y.iso 0 le_top).hom.right.hom

/-- The identification `Y₁ ≅ ΩY₂` of an Ω-spectrum, as a map to loops.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
def loopOne (Y : LoopSequence.{0} ⊤) :
    C((Y.obj ⟨1, le_top⟩).right, Path (Y.obj ⟨2, le_top⟩).pt (Y.obj ⟨2, le_top⟩).pt) :=
  (Y.iso 1 le_top).hom.right.hom

/-- A point `a ∈ Y₀ ≅ Ω²Y₂` as a square `I × I → Y₂`, `(s, t) ↦ a(s)(t)`, `∂(I × I) ↦ *`.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
def loopSquare (Y : LoopSequence.{0} ⊤) (a : (zeroSpace Y).right) :
    C(unitInterval × unitInterval, (Y.obj ⟨2, le_top⟩).right) :=
  ⟨fun p => loopOne Y (loopZero Y a p.1) p.2,
    continuous_eval.comp (((loopOne Y).continuous.comp
      ((loopZero Y a).continuous.comp continuous_fst)).prodMk continuous_snd)⟩

/-- The coordinate `r ↦ 1/2 + r`, clamped to `[0, 1]`: `(-1/2, 1/2)² ≅ (0, 1)²`, the rest of `ℂ`
to the boundary of the square.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
def squareCoord (r : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one (1 / 2 + r)

/-- A point `a ∈ Y₀` as a map `S² = ℂ ∪ {∞} → Y₂`: `loopSquare` on `(-1/2, 1/2)²`, `*` elsewhere.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
def sphereMap (Y : LoopSequence.{0} ⊤) (a : (zeroSpace Y).right) :
    C(OnePoint ℂ, (Y.obj ⟨2, le_top⟩).right) :=
  OnePoint.continuousMapMk
    ((loopSquare Y a).comp ⟨fun z => (squareCoord z.re, squareCoord z.im),
      ((continuous_projIcc.comp (continuous_const.add Complex.continuous_re)).prodMk
        (continuous_projIcc.comp (continuous_const.add Complex.continuous_im)))⟩)
    (Y.obj ⟨2, le_top⟩).pt (by
      have h₁ : loopOne Y (Y.obj ⟨1, le_top⟩).pt = Path.refl _ :=
        ConcreteCategory.congr_hom (Under.w (Y.iso 1 le_top).hom) PUnit.unit
      have hb (p : unitInterval × unitInterval) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) :
          loopSquare Y a p = (Y.obj ⟨2, le_top⟩).pt := by
        rcases hp with h | h | h | h <;>
          simp only [loopSquare, ContinuousMap.coe_mk, h, Path.source, Path.target, h₁,
            Path.refl_apply]
      have hc (r : ℝ) (h : 1 / 2 < |r|) : squareCoord r = 0 ∨ squareCoord r = 1 := by
        rcases lt_abs.1 h with h | h
        · exact .inr (Set.projIcc_of_right_le _ (by linarith))
        · exact .inl (Set.projIcc_of_le_left _ (by linarith))
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.coclosedCompact_eq_cocompact]
      filter_upwards [(isCompact_closedBall (0 : ℂ) 1).compl_mem_cocompact] with z hz
      have hz : 1 < ‖z‖ := by simpa using hz
      refine (hb _ ?_).symm
      by_cases hr : 1 / 2 < |z.re|
      · rcases hc _ hr with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · have hi : 1 / 2 < |z.im| := by
          have := Complex.norm_le_abs_re_add_abs_im z
          by_contra hi
          linarith
        rcases hc _ hi with h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h)))

/-- `η` on `π₀` of an Ω-spectrum `Y`: for `a ∈ Y₀`, the map `S³ → S² → Y₂`, `a` as a map
`S² → Y₂` (`sphereMap`) after the Hopf map; its class in `π₃ Y₂ ≅ π₁ Y₀` is `η · [a]`. Not claimed:
the identification `π₃ Y₂ ≅ π₁ Y₀` and the additivity of `η` are not built here.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §3, unnumbered (p. 17).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
def eta (Y : LoopSequence.{0} ⊤) (a : (zeroSpace Y).right) :
    C(Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, (Y.obj ⟨2, le_top⟩).right) :=
  (sphereMap Y a).comp EulerCircleBundle.hopfMap

/-- An Ω-spectrum with properties of `picg K`, which stands in for it: the ring spectrum `K`, its
Picard spectrum `pic K` of invertible `K`-modules, the truncation `picg K` and the map between them
are not built, and no Ω-spectrum with these properties is. Its `0`-space has the homotopy groups of
`Pic^g K ≃ K(ℤ/2,0) × K(ℤ/2,1) × K(ℤ,3)` (2.11) and classifies twistings: naturally, `τ_V` is null
iff `Cl(V)` is Morita trivial, the twist of a Whitney sum is the loop product of the twists, and
`η : π₀ → π₁` is not zero, as in the Postnikov section of `KO`. Not claimed: that
twistings on `M` are `[M, Pic^g K]`. Only vector-bundle twistings are carried (Remark 2.9): `twist`
is given on `EmbeddedBundle`s alone.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.11).
Catalogue: qt-def-picard-spectrum-of-a-ring-spectrum. -/
structure PicardModel where
  /-- The Ω-spectrum of the model; not pinned as `picg K`. -/
  spectrum : LoopSequence.{0} ⊤
  /-- The classifying map `M → Pic^g K` of the twisting `τ_V`. -/
  twist {M : Type} [TopologicalSpace M] {ι : Type} [Fintype ι] :
    EmbeddedBundle M ι → C(M, (zeroSpace spectrum).right)
  /-- `twist` is natural under pullback, up to homotopy. -/
  twist_pullback {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {ι : Type} [Fintype ι]
    (V : EmbeddedBundle M ι) (f : C(M', M)) : (twist (V.pullback f)).Homotopic ((twist V).comp f)
  /-- Over compact Hausdorff `M`, `twist V` is null iff `τ_V` is Morita trivial. -/
  twist_null_iff {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] {ι : Type}
    [Fintype ι] (V : EmbeddedBundle M ι) :
    (twist V).Homotopic (.const M (zeroSpace spectrum).pt) ↔ V.HasMoritaTrivialization
  /-- `twist` is additive: `twist (V ⊕ V') ≃ μ ∘ (twist V, twist V')`, `μ` the loop product
  (`τ_{V ⊕ V'} = τ_V ⊗̂ τ_{V'}`). -/
  twist_add {M : Type} [TopologicalSpace M] {ι κ : Type} [Fintype ι] [Fintype κ]
    (V : EmbeddedBundle M ι) (V' : EmbeddedBundle M κ) :
    (twist (V.sum V')).Homotopic ((loopMul spectrum).comp ((twist V).prodMk (twist V')))
  /-- `π₀ Pic^g K ≅ ℤ/2`. -/
  pi0 : Nonempty (ZerothHomotopy (zeroSpace spectrum).right ≃ ZMod 2)
  /-- `π₁ Pic^g K ≅ ℤ/2`. -/
  pi1 : Nonempty (π_ 1 (zeroSpace spectrum).right (zeroSpace spectrum).pt ≃*
    Multiplicative (ZMod 2))
  /-- `π₂ Pic^g K = 0`. -/
  pi2 : Subsingleton (π_ 2 (zeroSpace spectrum).right (zeroSpace spectrum).pt)
  /-- `π₃ Pic^g K ≅ ℤ`. -/
  pi3 : Nonempty (π_ 3 (zeroSpace spectrum).right (zeroSpace spectrum).pt ≃* Multiplicative ℤ)
  /-- `π_n Pic^g K = 0` for `n ≥ 4`. -/
  pi_ge_four : ∀ n, 4 ≤ n → Subsingleton (π_ n (zeroSpace spectrum).right (zeroSpace spectrum).pt)
  /-- `η : π₀ → π₁` is not zero: some `η · [a]` is not null. -/
  eta_ne_zero : ∃ a : (zeroSpace spectrum).right,
    ¬ (eta spectrum a).Homotopic (.const _ (spectrum.obj ⟨2, le_top⟩).pt)

/-- The order `m` with `KO^{-k}(pt) ≅ ℤ/m` (`m = 0` for `ℤ`, `m = 1` for `0`): the groups
`ℤ, ℤ/2, ℤ/2, 0, ℤ, 0, 0, 0`, 8-periodic in `k` (Bott periodicity).
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.12).
Catalogue: qt-def-the-spectrum-picg-k-the-connective-spectrum-ko-and-the-twist. -/
def koCoeffOrder (k : ℕ) : ℕ :=
  match k % 8 with
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 4 => 0
  | _ => 1

/-- Connective `ko` and `τ : ko → picg K` (2.12): `ko` is connective with `π_k ko₀ ≅ KO^{-k}(pt)`,
`ko₀` classifies real bundles naturally and additively (`V` null iff `V = 0`); over compact
Hausdorff `M`, `classify` induces `KO⁰(M) ≅ [M, ko₀]` (equal classes iff stably isomorphic, every
map a difference of classes); `τ₀` sends the class of `V` to that of `τ_V`, and `τ₀` is the
truncation `ℤ → ℤ/2` on `π₀`, an isomorphism on `π₁`. Not claimed: `ko₀` as a group completion.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §2, unnumbered, eq. (2.12).
Catalogue: qt-def-the-spectrum-picg-k-the-connective-spectrum-ko-and-the-twist. -/
structure PicardModel.TwistingMap (Pic : PicardModel) where
  /-- The Ω-spectrum `ko`. -/
  ko : LoopSequence.{0} ⊤
  /-- The classifying map `M → ko₀` of a real bundle. -/
  classify {M : Type} [TopologicalSpace M] {ι : Type} [Fintype ι] :
    EmbeddedBundle M ι → C(M, (zeroSpace ko).right)
  /-- `classify` is natural under pullback, up to homotopy. -/
  classify_pullback {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {ι : Type}
    [Fintype ι] (V : EmbeddedBundle M ι) (f : C(M', M)) :
    (classify (V.pullback f)).Homotopic ((classify V).comp f)
  /-- Over compact Hausdorff `M`, `classify V` is null iff `V = 0`. -/
  classify_null_iff {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] {ι : Type}
    [Fintype ι] (V : EmbeddedBundle M ι) :
    (classify V).Homotopic (.const M (zeroSpace ko).pt) ↔ V.proj = 0
  /-- `classify` is additive: `classify (V ⊕ V') ≃ μ ∘ (classify V, classify V')`. -/
  classify_add {M : Type} [TopologicalSpace M] {ι κ : Type} [Fintype ι] [Fintype κ]
    (V : EmbeddedBundle M ι) (V' : EmbeddedBundle M κ) :
    (classify (V.sum V')).Homotopic ((loopMul ko).comp ((classify V).prodMk (classify V')))
  /-- Over compact Hausdorff `M`, `classify V ≃ classify V'` iff `V`, `V'` are stably isomorphic. -/
  classify_homotopic_iff {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {ι κ : Type} [Fintype ι] [Fintype κ] (V : EmbeddedBundle M ι) (V' : EmbeddedBundle M κ) :
    (classify V).Homotopic (classify V') ↔ V.StablyIsomorphic V'
  /-- Over compact Hausdorff `M`, every `f : M → ko₀` is a difference `classify V - classify V'`:
  `μ ∘ (f, classify V') ≃ classify V`. -/
  classify_surj {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (f : C(M, (zeroSpace ko).right)) : ∃ (n m : ℕ) (V : EmbeddedBundle M (Fin n))
      (V' : EmbeddedBundle M (Fin m)),
      ((loopMul ko).comp (f.prodMk (classify V'))).Homotopic (classify V)
  /-- `π₀ ko₀ ≅ KO⁰(pt) = ℤ`. -/
  pi0 : Nonempty (ZerothHomotopy (zeroSpace ko).right ≃ ℤ)
  /-- `π_k ko₀ ≅ KO^{-k}(pt)` for `k ≥ 1`. -/
  pi_succ : ∀ k : ℕ, Nonempty (π_ (k + 1) (zeroSpace ko).right (zeroSpace ko).pt ≃*
    Multiplicative (ZMod (koCoeffOrder (k + 1))))
  /-- `ko` is connective: `ko_n` is `(n - 1)`-connected, `π_k ko_n = 0` for `k < n`. -/
  connective : ∀ n k : ℕ, k < n →
    Subsingleton (π_ k (ko.obj ⟨n, le_top⟩).right (ko.obj ⟨n, le_top⟩).pt)
  /-- The map of Ω-spectra `τ : ko → picg K`. -/
  τ : ko ⟶ Pic.spectrum
  /-- `τ₀ ∘ classify V ≃ twist V`. -/
  comm {M : Type} [TopologicalSpace M] {ι : Type} [Fintype ι] (V : EmbeddedBundle M ι) :
    (((LoopSequence.forget ⊤).map τ).right.hom.comp (classify V)).Homotopic (Pic.twist V)
  /-- On `π₀`, `τ₀ : ℤ → ℤ/2` is onto (the truncation, rank mod 2). -/
  tau_pi0 : ∀ y : (zeroSpace Pic.spectrum).right, ∃ z : (zeroSpace ko).right,
    Joined (((LoopSequence.forget ⊤).map τ).right.hom z) y
  /-- On `π₁`, `τ₀ : ℤ/2 → ℤ/2` is onto. -/
  tau_pi1_surj : ∀ δ : Path (zeroSpace Pic.spectrum).pt (zeroSpace Pic.spectrum).pt,
    ∃ γ : Path (zeroSpace ko).pt (zeroSpace ko).pt,
      Path.Homotopic ((loop.map ((LoopSequence.forget ⊤).map τ)).right.hom γ) δ
  /-- On `π₁`, `τ₀ : ℤ/2 → ℤ/2` is injective (trivial kernel). -/
  tau_pi1_inj : ∀ γ : Path (zeroSpace ko).pt (zeroSpace ko).pt,
    Path.Homotopic ((loop.map ((LoopSequence.forget ⊤).map τ)).right.hom γ) (.refl _) →
      Path.Homotopic γ (.refl _)

end KTheory
