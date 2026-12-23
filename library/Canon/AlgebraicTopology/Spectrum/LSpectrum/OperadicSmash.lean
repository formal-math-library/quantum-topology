import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Realization
import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.AlgebraicTopology.Spectrum.Tested
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic

universe u v

open CategoryTheory Limits unitInterval
noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

open IndexingSet (mapIsometry)

variable {𝕃 : LinearIsometriesMonad.{u, v} U}

/-- The action of `k ∈ ℒ(1)` on an `𝕃`-spectrum `(M, ξ)` at level `V`: `x ↦ ξ(ι_k x) ∈ M_{kV}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition I.5.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
3.1; §4, eq. (2); Rezk, Notes on the Hopkins–Miller theorem, Definition 6.2; May, Operadic tensor
products and smash products.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, equation (6.3), §6 (p. 19).
Catalogue: ht-def-operadic-smash-product-of-l-spectra. -/
def LSpectrum.act (M : LSpectrum 𝕃) (k : LinearIsometrySpace U U) (V : 𝕌) :
    C(M.A.obj.space V, M.A.obj.space (mapIsometry k.toLinearIsometry V)) :=
  (M.a.hom.map _).comp (((𝕃.ι M.A).hom k).map V)

variable (𝕃) in
/-- The *free sphere `𝕃`-spectrum* `𝕃Sⁿ = ℒ(1) ⋉ Sⁿ`, `n ∈ ℤ`: the free `𝕃`-spectrum (Mathlib's
`Monad.free`) on the sphere spectrum `Sⁿ`; `𝕃S⁰` is free on `S`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §3, after
Theorem 3.2; §1 (cells CSⁿ = Sⁿ ∧ I); Mandell, May, Equivariant orthogonal spectra and S-modules,
Definition 6.2.
Catalogue: ht-def-free-sphere-l-spectra. -/
abbrev LSpectrum.freeSphere {n : ℤ} (S : IntSphereSpectrum.{u, v} 𝕌 n) : LSpectrum 𝕃 :=
  𝕃.toMonad.free.obj S.spectrum

/-- The inclusion `E → CE = E ∧ I` (`I` based at `1`), `x ↦ [x, 0]`, of a spectrum into its cone.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §3, after
Theorem 3.2; §1 (cells CSⁿ = Sⁿ ∧ I); Mandell, May, Equivariant orthogonal spectra and S-modules,
Definition 6.2.
Catalogue: ht-def-cw-spectrum-2. -/
def SmashWithSpace.coneInclusion {E : Spectrum.{u, v} 𝕌} (C : SmashWithSpace.{u, 0, v} E (1 : I)) :
    E ⟶ C.spectrum :=
  ObjectProperty.homMk
    ⟨fun V => (C.unit.map V).comp ((ContinuousMap.id _).prodMk (.const _ 0)),
      fun V => C.unit.map_base_left V 0, fun V W h p => C.unit.map_structureMap V W h p 0⟩

variable (𝕃) in
/-- The *basic cells* `𝕃S^q → 𝕃CS^q`, `𝕃` of the cone inclusion `S^q → CS^q = S^q ∧ I` (`q ∈ ℤ`),
indexed by the sphere spectrum `S^q` and its cone; the cell `𝕃CS^q` has dimension `q + 1`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §3, after
Theorem 3.2; §1 (cells CSⁿ = Sⁿ ∧ I); Mandell, May, Equivariant orthogonal spectra and S-modules,
Definition 6.2.
Catalogue: ht-def-cw-spectrum-2. -/
def LSpectrum.basicCell (a : Σ q : ℤ, Σ S : IntSphereSpectrum.{u, v} 𝕌 q,
    SmashWithSpace.{u, 0, v} S.spectrum (1 : I)) :
    𝕃.toMonad.free.obj a.2.1.spectrum ⟶ 𝕃.toMonad.free.obj a.2.2.spectrum :=
  𝕃.toMonad.free.map a.2.2.coneInclusion

/-- `i : M → M'` *attaches cells* (Mathlib's `AttachCells` for the basic cells `𝕃S^q → 𝕃CS^q`):
cells `j ∈ J` (`J : Type v`, possibly empty) of dimension `q_j + 1`, the wedges `∨ⱼ 𝕃S^{q_j}` and
`∨ⱼ 𝕃CS^{q_j}` as colimit cofans, and `M'` the pushout of `M ← ∨ⱼ 𝕃S^{q_j} → ∨ⱼ 𝕃CS^{q_j}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §3, after
Theorem 3.2; §1 (cells CSⁿ = Sⁿ ∧ I); Mandell, May, Equivariant orthogonal spectra and S-modules,
Definition 6.2.
Catalogue: ht-def-cw-spectrum-2. -/
abbrev LSpectrum.CellAttachment {M M' : LSpectrum 𝕃} (i : M ⟶ M') : Type _ :=
  HomotopicalAlgebra.AttachCells.{v} (LSpectrum.basicCell 𝕃) i

/-- A *cell `𝕃`-spectrum* `M = colim Mₙ` (Mathlib's `RelativeCellComplex` indexed by `ℕ`, out of
an initial `X = *`): `M₀ ≅ *`, each `Mₙ → M_{n+1}` attaching cells `𝕃CS^q` along maps `𝕃S^q → Mₙ`,
and `M` the colimit of the sequence.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §3, after
Theorem 3.2; §1 (cells CSⁿ = Sⁿ ∧ I); Mandell, May, Equivariant orthogonal spectra and S-modules,
Definition 6.2.
Catalogue: ht-def-cw-spectrum-2. -/
abbrev CellLSpectrum {X : LSpectrum 𝕃} (hX : IsInitial X) (M : LSpectrum 𝕃) : Type _ :=
  HomotopicalAlgebra.RelativeCellComplex.{v} (fun _ : ℕ => LSpectrum.basicCell 𝕃) (hX.to M)

/-- A cell `𝕃`-spectrum is *CW* (LMS I§5): for
each cell `γ` (dimension `q_γ + 1`, attached at stage `n`) there are a cell `𝕃`-spectrum `K`, all of
whose cells have dimension `≤ q_γ`, and a map `κ : K → Mₙ` carrying each cell of `K` onto a cell of
`M` attached before stage `n`, such that the attaching map `𝕃S^{q_γ} → Mₙ` factors through `κ`.
Dimensions range over `ℤ` (no bound below).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §3, after
Theorem 3.2; §1 (cells CSⁿ = Sⁿ ∧ I).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §I.5 (by reference).
Catalogue: ht-def-cw-spectrum-2. -/
def CellLSpectrum.IsCW {X M : LSpectrum 𝕃} {hX : IsInitial X} (c : CellLSpectrum hX M) : Prop :=
  ∀ γ : c.Cells, ∃ (K : LSpectrum 𝕃) (cK : CellLSpectrum hX K) (κ : K ⟶ c.F.obj γ.j)
    (e : cK.Cells → c.Cells) (he : ∀ δ : cK.Cells, (e δ).i = δ.i),
    (∀ δ : cK.Cells, δ.i.1 < γ.i.1) ∧
    (∀ δ : cK.Cells, ∃ h : Order.succ (e δ).j ≤ γ.j, δ.ι ≫ κ =
      eqToHom (congrArg (fun a => 𝕃.toMonad.free.obj a.2.2.spectrum) (he δ).symm) ≫
        (c.attachCells (e δ).j (e δ).hj).cell (e δ).k ≫ c.F.map (homOfLE h)) ∧
    ∃ a : 𝕃.toMonad.free.obj γ.i.2.1.spectrum ⟶ K,
      a ≫ κ = (c.attachCells γ.j γ.hj).cofan₁.inj γ.k ≫ (c.attachCells γ.j γ.hj).g₁

end CoordinateFree
