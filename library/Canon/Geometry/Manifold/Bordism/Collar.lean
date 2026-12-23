import Canon.Geometry.Manifold.Bordism.Surgery
import Canon.Geometry.Manifold.Bordism.TwoBordism
import Canon.Geometry.Manifold.Bordism.Collar.CompactManifold
import Mathlib.Topology.LocallyConstant.Basic

open Set Topology Manifold TopologicalSpace
open scoped ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

variable {I} in
/-- A collared manifold: a closed manifold `Y`, a manifold `Ŷ` on `𝓘(ℝ).prod I`, an embedding
`ι : Y → Ŷ`, a diffeomorphism `φ : (−ε, ε) × Y ≅ Ŷ` with `φ (0, y) = ι y`, and the arrow of time,
an orientation of the normal line bundle of `ι(Y)` in `Ŷ`.

See more: freed-remarks-chern-simons p.11
Convention: `φ` is part of the data and makes `ι` a smooth embedding (`isSmoothEmbedding_incl`); its `t`-velocity trivialises the normal line bundle of `ι(Y)`, so a normal orientation is a locally constant sign on `Y`: `1` where `∂φ/∂t` at `t = 0` is positive.
Catalogue: qt-def-collar-collared-manifold. -/
structure CollaredManifold (I : ModelWithCorners ℝ E H) where
  /-- The closed manifold `Y`: smooth on `I`, compact, Hausdorff, with empty boundary. -/
  Y : Type u
  [topologicalSpace : TopologicalSpace Y]
  [chartedSpace : ChartedSpace H Y]
  [isManifold : IsManifold I ∞ Y]
  [compactSpace : CompactSpace Y]
  [t2Space : T2Space Y]
  boundary_eq_empty : I.boundary Y = ∅
  /-- The collar manifold `Ŷ`, a smooth manifold on `𝓘(ℝ).prod I`. -/
  thickening : Type u
  [topologicalSpace' : TopologicalSpace thickening]
  [chartedSpace' : ChartedSpace (ModelProd ℝ H) thickening]
  [isManifold' : IsManifold (𝓘(ℝ).prod I) ∞ thickening]
  /-- The embedding `ι` of `Y` in `Ŷ`. -/
  embedding : Y → thickening
  /-- The half-width `ε` of the collar. -/
  ε : ℝ
  ε_pos : 0 < ε
  /-- The diffeomorphism `(−ε, ε) × Y ≅ Ŷ`. -/
  collar : Diffeomorph (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
    ((⟨Ioo (-ε) ε, isOpen_Ioo⟩ : Opens ℝ) × Y) thickening ∞
  /-- The collar sends the zero slice onto the embedded `Y`: `φ (0, y) = ι y`. -/
  collar_zero : ∀ y, collar (⟨0, ⟨neg_lt_zero.2 ε_pos, ε_pos⟩⟩, y) = embedding y
  /-- The arrow of time, a normal orientation of `ι(Y)` read in the trivialisation by `collar`. -/
  arrow : Y → ℤˣ
  isLocallyConstant_arrow : IsLocallyConstant arrow

attribute [instance] CollaredManifold.topologicalSpace CollaredManifold.chartedSpace
  CollaredManifold.isManifold CollaredManifold.compactSpace CollaredManifold.t2Space
  CollaredManifold.topologicalSpace' CollaredManifold.chartedSpace' CollaredManifold.isManifold'

namespace CollaredManifold

variable {I}

/-- The embedding `ι : Y ↪ Ŷ` of a collared manifold.

See more: freed-remarks-chern-simons p.11
Catalogue: qt-def-collar-collared-manifold. -/
def incl (C : CollaredManifold.{u} I) (y : C.Y) : C.thickening :=
  C.embedding y

/-- The future side of `Y` in `Ŷ`: the points `collar (t, y)` with `t` on the side of the arrow.

See more: freed-remarks-chern-simons p.11
Catalogue: qt-def-collar-collared-manifold. -/
def future (C : CollaredManifold.{u} I) : Set C.thickening :=
  C.collar '' {p | 0 < (p.1 : ℝ) * ((C.arrow p.2 : ℤ) : ℝ)}

/-- The opposite collared manifold `−Y`: the same collar with the arrow of time reversed.

See more: freed-remarks-chern-simons p.11
Catalogue: qt-def-orientation-reversal-of-a-collared-manifold. -/
def reverse (C : CollaredManifold.{u} I) : CollaredManifold.{u} I :=
  { C with
    arrow := fun y => -C.arrow y
    isLocallyConstant_arrow := C.isLocallyConstant_arrow.comp fun s => -s }

end CollaredManifold

variable {I M}

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {D : Type*} [TopologicalSpace D] [ChartedSpace H' D]

variable (I) in
/-- `D` is the double of `M` via `j`, `j'`: `D` is a manifold without boundary on its own model
`J` (for `M` on `𝓡∂ n`, `D` on `𝓡 n`), and `j`, `j'` are smooth embeddings covering `D`, agreeing
on `∂M` and meeting exactly in `j(∂M)` (for closed `M`, `D = M ⊔ M`).
May's double is rendered only for smooth M. Model J is free; no tie to I is imposed, and no
source prints a model.
See more: Atiyah, Topological quantum field theories, §2, p. 181, prose.
See more: Detcherry–Kalfagianni, Gromov norm and Turaev–Viro invariants of 3-manifolds, §3.2,
prose, before Theorem 3.7.
See more: Detcherry–Kalfagianni–Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §3.1, unnumbered.
See more: May, A concise course in algebraic topology, §4, unnumbered, within proof, p. 170.
Catalogue: qt-con-double-of-a-manifold-along-its-boundary. -/
def IsDouble (J : ModelWithCorners ℝ E' H') (j j' : M → D) : Prop :=
  J.boundary D = ∅ ∧ IsSmoothEmbedding I J ∞ j ∧ IsSmoothEmbedding I J ∞ j' ∧
    range j ∪ range j' = univ ∧ range j ∩ range j' = j '' I.boundary M ∧
    EqOn j j' (I.boundary M)

/-- The oriented double `M ∪_∂ M*`: a double in which `j : M → D` preserves and `j' : M* → D`
preserves from the reversed orientation (a basis `b` of `T_x M` is positive for `o`, resp. `-o`,
iff its image under the derivative is positive for `oD`); `m` is the dimension of `M`, so that
such bases exist.
Against May, only the smooth R = ℤ case is rendered.
See more: Atiyah, Topological quantum field theories, §2, p. 181, prose.
See more: Detcherry–Kalfagianni, Gromov norm and Turaev–Viro invariants of 3-manifolds, §3.2,
prose, before Theorem 3.7.
See more: Detcherry–Kalfagianni–Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §3.1, unnumbered.
See more: May, A concise course in algebraic topology, §4, unnumbered, within proof, p. 170.
Catalogue: qt-con-double-of-a-manifold-along-its-boundary. -/
def IsOrientedDouble [IsManifold I 1 M] {J : ModelWithCorners ℝ E' H'} [IsManifold J 1 D] {m : ℕ}
    (o : TangentOrientation I M m) (oD : TangentOrientation J D m) (j j' : M → D) : Prop :=
  Module.finrank ℝ E = m ∧ IsDouble I J j j' ∧
    (∀ x (b : Module.Basis (Fin m) ℝ (TangentSpace I x))
      (b' : Module.Basis (Fin m) ℝ (TangentSpace J (j x))), (∀ i, b' i = mfderiv I J j x (b i)) →
        (b.orientation = o.toFun x ↔ b'.orientation = oD.toFun (j x))) ∧
    ∀ x (b : Module.Basis (Fin m) ℝ (TangentSpace I x))
      (b' : Module.Basis (Fin m) ℝ (TangentSpace J (j' x))), (∀ i, b' i = mfderiv I J j' x (b i)) →
        (b.orientation = -o.toFun x ↔ b'.orientation = oD.toFun (j' x))

/-- The double `DS` of an oriented surface `S` (on the half-plane model): `S` and `S̄` glued along
`∂S` into a surface `DS` on `ℝ²`, `S ⊔ S̄` when `S` is closed (the oriented double in dimension
two).
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §7.12,
unnumbered, p. 112.
Catalogue: qt-con-double-of-a-surface. -/
def IsSurfaceDouble {S D : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) D]
    [IsManifold (𝓡 2) 1 D] (o : TangentOrientation (𝓡∂ 2) S 2)
    (oD : TangentOrientation (𝓡 2) D 2) (j j' : S → D) : Prop :=
  IsOrientedDouble o oD j j'

namespace ClosedOrientedManifold

variable {n : ℕ}

/-- `K` is a connected sum `M # N : Y₀ → Y₁` of `M : ∅ → Y₁` and `N : Y₀ → ∅`: ball charts `β`,
`β'` (open smooth embeddings of `ℝ^{n+1}`) and orientation-preserving `e`, `e'`, smooth embeddings
off the centres `β 0`, `β' 0`, covering `K`, meeting exactly in the punctured balls, glued by the
inversion `e (β x) = e' (β' (x / ‖x‖²))`, and restricting to the ends.
The source takes `M` and `N` connected; this definition has no connectedness condition on `M.W`
or `N.W`, so disconnected `M`, `N` are admitted. There the balls exist only inside the `∃`, and
which `K` qualify depends on the components that contain them.
Every rendering of Prop. 2.10, and any existence or diffeomorphism statement, must carry
`ConnectedSpace M.W`, `ConnectedSpace N.W`.
`IsPreservedBy` reads e at β 0, where e is unconstrained.
See more: Carqueville–Runkel, Introductory lectures on TQFT, §2.4, p. 15, prose preceding
Proposition 2.10.
Catalogue: qt-con-connected-sum. -/
def IsConnectedSum {Z Z' Y₀ Y₁ : ClosedOrientedManifold.{u} n} (M : Cobordism Z Y₁)
    (N : Cobordism Y₀ Z') (K : Cobordism Y₀ Y₁) : Prop :=
  IsEmpty Z ∧ IsEmpty Z' ∧ ∃ (β : EuclideanSpace ℝ (Fin (n + 1)) → M.W)
    (β' : EuclideanSpace ℝ (Fin (n + 1)) → N.W) (e : M.W → K.W) (e' : N.W → K.W),
    IsSmoothEmbedding (𝓡 (n + 1)) (𝓑 n) ∞ β ∧ IsOpen (range β) ∧
    IsSmoothEmbedding (𝓡 (n + 1)) (𝓑 n) ∞ β' ∧ IsOpen (range β') ∧
    IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞
      (fun x : (⟨{β 0}ᶜ, isOpen_compl_singleton⟩ : Opens M.W) => e x) ∧
    IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞
      (fun x : (⟨{β' 0}ᶜ, isOpen_compl_singleton⟩ : Opens N.W) => e' x) ∧
    e '' {β 0}ᶜ ∪ e' '' {β' 0}ᶜ = univ ∧ e '' {β 0}ᶜ ∩ e' '' {β' 0}ᶜ = e '' (β '' {0}ᶜ) ∧
    (∀ x ≠ 0, e (β x) = e' (β' ((‖x‖ ^ 2)⁻¹ • x))) ∧
    M.orientation.IsPreservedBy K.orientation e ∧
    N.orientation.IsPreservedBy K.orientation e' ∧
    e ∘ M.inclOut = K.inclOut ∧ e' ∘ N.inclIn = K.inclIn

end ClosedOrientedManifold
