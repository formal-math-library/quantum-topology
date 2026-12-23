import Canon.AlgebraicTopology.AdamsSpectralSequence.HInfinity
import Canon.AlgebraicTopology.AdamsSpectralSequence.Delayed
import Canon.AlgebraicTopology.AdamsSpectralSequence.Sphere
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.Sphere
import Canon.AlgebraicTopology.Spectrum.StableStem
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Functor.OfSequence

universe u v

open CategoryTheory Limits Opposite MonoidalCategory Pretriangulated

noncomputable section

namespace SmashProduct

variable {X : Type*} {Y : Type*}

/-- The swap `X ∧ Y → Y ∧ X`, `x ∧ y ↦ y ∧ x`; for `X = Y` the `Σ₂`-action on `X ∧ X`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 418, unnumbered (prose, in the
overview of the proof of Theorem 11.22).
Catalogue: ht-con-sigma-2-equivariant-filtration-2-1-0-of-d-n-d-n. -/
def swap (x₀ : X) (y₀ : Y) : SmashProduct x₀ y₀ → SmashProduct y₀ x₀ :=
  Quot.lift (fun p => mk y₀ x₀ p.2 p.1) fun _ _ h => Quot.sound ⟨h.1.symm, h.2.symm⟩

end SmashProduct

namespace EuclideanSpace

/-- The three subsets `Sⁿ⁻¹ × Sⁿ⁻¹ ⊂ (Sⁿ⁻¹ × Dⁿ) ∪ (Dⁿ × Sⁿ⁻¹) ⊂ Dⁿ × Dⁿ` of the product
(`Dⁿ` the closed unit ball, `Sⁿ⁻¹` the unit sphere of `ℝⁿ`), each `Prod.swap`-invariant. As a
filtration of `Dⁿ × Dⁿ` it is not the source's: its `Γ₁/Γ₂` is `S^{n-1}₊ ∧ Sⁿ ∨ Sⁿ ∧ S^{n-1}₊`,
not `S^{n-1} ∧ Sⁿ ∨ Sⁿ ∧ S^{n-1}`. The source's filtration is its image in `Dⁿ ∧ Dⁿ`
(`diskSquareFiltration`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 418, unnumbered (prose, in the
overview of the proof of Theorem 11.22).
Catalogue: ht-con-sigma-2-equivariant-filtration-2-1-0-of-d-n-d-n. -/
def diskSquareFiltrationProd (n : ℕ) :
    Fin 3 → Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ![Set.univ, {p | p.1.1 ∈ Metric.sphere 0 1 ∨ p.2.1 ∈ Metric.sphere 0 1},
    {p | p.1.1 ∈ Metric.sphere 0 1 ∧ p.2.1 ∈ Metric.sphere 0 1}]

/-- A point `x₀ ∈ Sⁿ⁻¹` as a point of `Dⁿ`, the basepoint of `(Dⁿ, x₀)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 418, unnumbered (prose, in the
overview of the proof of Theorem 11.22).
Catalogue: ht-con-sigma-2-equivariant-filtration-2-1-0-of-d-n-d-n. -/
def sphereToBall {n : ℕ} (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨x₀.1, Metric.sphere_subset_closedBall x₀.2⟩

/-- The `Σ₂`-equivariant filtration `Sⁿ⁻¹ ∧ Sⁿ⁻¹ = Γ₂ ⊂ Γ₁ ⊂ Γ₀ = Dⁿ ∧ Dⁿ` of the smash square
of `(Dⁿ, x₀)`, `x₀ ∈ Sⁿ⁻¹`, with `Γ₁ = (Sⁿ⁻¹ ∧ Dⁿ) ∪ (Dⁿ ∧ Sⁿ⁻¹)` and `Σ₂` acting by
`SmashProduct.swap`. Each `Γᵢ` is the image under `(a, b) ↦ a ∧ b` of the corresponding subset of
`Dⁿ × Dⁿ`. It is built from a representative `(Dⁿ, Sⁿ⁻¹) → (Y_s, Y_{s+r})` of
`x ∈ E_r^{s,s+n}(Y)`. Convention for `n = 0`: `S⁻¹ = ∅` has no basepoint, so no `x₀` exists and
the filtration is stated for `n ≥ 1` only.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 418, unnumbered (prose, in the
overview of the proof of Theorem 11.22).
Catalogue: ht-con-sigma-2-equivariant-filtration-2-1-0-of-d-n-d-n. -/
def diskSquareFiltration (n : ℕ) (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Fin 3 → Set (SmashProduct (sphereToBall x₀) (sphereToBall x₀)) :=
  fun i => (fun p => SmashProduct.mk _ _ p.1 p.2) '' diskSquareFiltrationProd n i

end EuclideanSpace

namespace ComplementaryLemmas

open CoordinateFree

/-- The map `P_n^a → P_n^b` of stunted projective spaces induced by `Pᵃ ⊆ Pᵇ`, `a ≤ b`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Theorem 11.13. -/
def stuntedInclusion (n : ℕ) {a b : ℕ∞} (h : a ≤ b) :
    C(StuntedProjectiveSpace n a, StuntedProjectiveSpace n b) where
  toFun := Quot.map (Sum.map (RealProjectiveSpace.inclusion h) id) (by
    rintro _ _ ⟨x, hx⟩
    exact .collapse ⟨x.1, x.2.1, fun i hi => x.2.2 i (h.trans_lt hi)⟩ hx)
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp ((RealProjectiveSpace.inclusion h).continuous.sumMap continuous_id))

/-- The dimension `m_k` of the `k`-th stage `ΣⁿP_n^{m_k}` of the tower
`P = (ΣⁿP_n^∞ ← ΣⁿP_n^{n+2s-1} ← ⋯ ← ΣⁿP_n^n ← *)`: `m₀ = ∞` and `m_k = n + 2s - k` for `k ≥ 1`.
For `k > 2s` and `n ≥ 1` this is less than `n`, so that `P_n^{m_k}` is a point.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Theorem 11.13. -/
def stuntedTowerDim (n s : ℕ) : ℕ → ℕ∞
  | 0 => ⊤
  | k + 1 => ((n + 2 * s - (k + 1) : ℕ) : ℕ∞)

theorem stuntedTowerDim_succ_le (n s k : ℕ) :
    stuntedTowerDim n s (k + 1) ≤ stuntedTowerDim n s k := by
  cases k <;> first | exact le_top | exact Nat.cast_le.2 (by omega)

/-- The map `Σ^∞X' → Σ^∞X` of suspension spectra induced by a based map `g : X' → X`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Theorem 11.13. -/
def suspensionSpectrumMap {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {A : IndexingSet U} {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {x₀ : X}
    {x₀' : X'} (E' : SuspensionSpectrum.{u, _, v} A x₀') (E : SuspensionSpectrum.{u, _, v} A x₀)
    (g : C(X', X)) (hg : g x₀' = x₀) : E'.spectrum ⟶ E.spectrum :=
  (E'.universal E.spectrum
    { map := fun V => (E.unit.map V).comp (.prodMap (.id _) g)
      map_infty := fun V x => E.unit.map_infty V (g x)
      map_base := fun V v => (congrArg (fun x => E.unit.map V (v, x)) hg).trans
        (E.unit.map_base V v)
      map_structureMap := fun V W h v a x => E.unit.map_structureMap V W h v a (g x) }).choose

/-- The tower `P = (ΣⁿP_n^∞ ← ΣⁿP_n^{n+2s-1} ← ⋯ ← ΣⁿP_n^n ← *)` of stunted projective
spectra in the homotopy category, with `ΣⁿP_n^∞` in filtration `0` and `ΣⁿP_n^{n+2s-k}` in
filtration `k ≥ 1`; `Σ^∞P_n^m` is a chosen suspension spectrum, unique up to isomorphism.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Theorem 11.13. -/
def stuntedTower {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {SH : Type*}
    [Category SH] [HasShift SH ℤ] (L : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U) ⥤ SH)
    (n s : ℕ) (E : ∀ k, SuspensionSpectrum.{u, 0, v} (IndexingSet.univ : IndexingSet U)
      (StuntedProjectiveSpace.basepoint n (stuntedTowerDim n s k))) : ℕᵒᵖ ⥤ SH :=
  Functor.ofOpSequence (X := fun k => (L.obj (E k).spectrum)⟦(n : ℤ)⟧) fun k =>
    (L.map (suspensionSpectrumMap (E (k + 1)) (E k)
      (stuntedInclusion n (stuntedTowerDim_succ_le n s k)) rfl))⟦(n : ℤ)⟧'

/-- The map `Z₀ ≅ S₀ ∧ Z₀ = (S ∧ Z)₀ ≅ Y₀` from the bottom of a tower `Z_•` to the bottom
of the tower of its delayed Adams spectral sequence (an isomorphism).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 11.10. -/
def delayedBottom {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    {V : Type*} [Category V] [MonoidalCategory V] [HasColimitsOfSize.{0, 0} V]
    [HomotopicalAlgebra.CategoryWithCofibrations V]
    [HomotopicalAlgebra.CategoryWithWeakEquivalences V] {γ : V ⥤ C} {p : ℕ} [Fact p.Prime] {H : C}
    {S Z : ℕᵒᵖ ⥤ V} (D : DelayedAdamsTower γ p H S Z) : γ.obj (Z.obj (op 0)) ⟶ D.Y 0 :=
  (λ_ _).inv ≫ (D.sphere.base.inv ≫ (D.sphereIso 0).hom) ▷ _ ≫ (D.tensorIso 0 0).inv ≫
    γ.map ((towerAdd.pointwiseLeftKanExtensionUnit (S.prod Z ⋙ tensor V)).app (op 0, op 0)) ≫
      (D.iso 0).inv

end ComplementaryLemmas

namespace CoordinateFree

open ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [IsUniverse U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {SH : Type*} [Category SH] [HasZeroObject SH] [HasShift SH ℤ] [Preadditive SH]
  [∀ n : ℤ, (shiftFunctor SH n).Additive] [Pretriangulated SH] [MonoidalCategory SH]
  {L : Spectrum.{u, v} 𝕌 ⥤ SH} {V : Type*} [Category V] [MonoidalCategory V]
  [HasColimitsOfSize.{0, 0} V] [HomotopicalAlgebra.CategoryWithCofibrations V]
  [HomotopicalAlgebra.CategoryWithWeakEquivalences V] {γ : V ⥤ SH} {H : SH}

set_option hygiene false in
/-- The exact couple of a tower under `π_* = [𝕊, -]` (`D^{0,m} = [𝕊, Y₀[m]] = π_{-m}(Y₀)`). -/
local notation "𝓗" T:max => TriangleTower.exactCouple T (preadditiveCoyoneda.obj (op (𝟙_ SH)))

end CoordinateFree
