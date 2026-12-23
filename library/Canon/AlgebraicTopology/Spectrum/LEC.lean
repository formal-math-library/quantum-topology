import Canon.AlgebraicTopology.Spectrum.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Equiv

universe u v

open CategoryTheory OnePoint unitInterval WithLp

/-- A space `X` is *locally equiconnected* (LEC) if the inclusion of the diagonal `ΔX ⊆ X × X` is
an unbased cofibration: every homotopy `H` of `ΔX` starting at the restriction of a map
`f : X × X → W` extends to a homotopy of `X × X` starting at `f`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, before
Definition 1.6; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. IX §1, unnumbered
(prose following Proposition 1.1).
Catalogue: ht-def-locally-equiconnected-space. -/
class LocallyEquiconnectedSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- The diagonal inclusion `ΔX → X × X` has the homotopy extension property. -/
  homotopyExtension_diagonal : ∀ (W : Type u) [TopologicalSpace W] (f : C(X × X, W))
    (H : C(Set.diagonal X × I, W)), (∀ a : Set.diagonal X, H (a, 0) = f a) →
      ∃ H' : C((X × X) × I, W), (∀ p, H' (p, 0) = f p) ∧
        ∀ (a : Set.diagonal X) t, H' (a.1, t) = H (a, t)

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

namespace Prespectrum

/-- A prespectrum `X` is *LEC* if it is Σ-cofibrant, every structure map
`i_{V,W} : X_V ∧ S^{W-V} → X_W` being a based cofibration, and every space `X_V` is LEC.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6.
Catalogue: ht-def-lec-prespectrum. -/
structure IsLEC (X : Prespectrum.{u, v} A) : Prop where
  /-- `i_{V,W}` has the based homotopy extension property: for a pointed space `(T, t₀)`, a based
  `f : X_W → T` and a based homotopy `H` of `X_V ∧ S^{W-V}` starting at `f ∘ i_{V,W}`, there is a
  based homotopy of `X_W` starting at `f` and extending `H`. -/
  sigmaCofibrant : ∀ (V W : A) (h : V.1 ≤ W.1) (T : Type v) [TopologicalSpace T] (t₀ : T)
    (f : C(X.space W, T)) (H : C((X.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ)) × I, T)),
    f (X.base W) = t₀ →
    (∀ p t, (p.1 = X.base V ∨ p.2 = ∞) → H (p, t) = t₀) →
    (∀ p, H (p, 0) = f (X.structureMap V W h p)) →
    ∃ H' : C(X.space W × I, T), (∀ y, H' (y, 0) = f y) ∧ (∀ t, H' (X.base W, t) = t₀) ∧
      ∀ p t, H' (X.structureMap V W h p, t) = H (p, t)
  /-- Every `X_V` is LEC. -/
  locallyEquiconnected : ∀ V, LocallyEquiconnectedSpace (X.space V)

/-- A prespectrum `X` is *CW* if it is LEC and every space `X_V` has the homotopy type of a CW
complex (not: `X_V` a CW complex with cellular structure maps). A CW complex is Hausdorff: the
witness `Y` carries Mathlib's classical `Topology.CWComplex`, which does not require this,
together with `T2Space Y`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6(ii).
Catalogue: ht-def-cw-prespectrum. -/
structure IsCW (X : Prespectrum.{u, v} A) : Prop where
  /-- `X` is LEC. -/
  isLEC : X.IsLEC
  /-- Every `X_V` is homotopy equivalent to a (Hausdorff) CW complex. -/
  homotopyEquiv_cwComplex : ∀ V, ∃ (Y : Type v) (_ : TopologicalSpace Y), T2Space Y ∧
    Nonempty (Topology.CWComplex (Set.univ : Set Y)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (X.space V) Y)

end Prespectrum

/-- A spectrum `E` is *LEC* if `E ≅ LD` for an LEC prespectrum `D`, `L` the spectrification: there
is a map `η : D → E` of prespectra through which every map from `D` to a spectrum factors uniquely.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6.
Catalogue: ht-def-lec-spectrum. -/
def Spectrum.IsLEC (E : Spectrum.{u, v} A) : Prop :=
  ∃ (D : Prespectrum.{u, v} A) (η : D ⟶ E.obj), D.IsLEC ∧
    ∀ E' : Spectrum.{u, v} A, Function.Bijective fun g : E ⟶ E' => η ≫ g.hom

variable (U) (U' : Type*) [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- The topology of a universe (or any inner-product space): the colimit of its
finite-dimensional subspaces, the finest making every inclusion `V → U` continuous.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §14, p. 14-51 (space of
linear isometries); §1, Example (finite topology); May, What precisely are E∞ ring spaces and E∞
ring spectra?, arXiv:0903.2813.
Catalogue: ht-con-space-of-linear-isometries. -/
@[instance_reducible]
def colimitTopology : TopologicalSpace U :=
  ⨆ V : {V : Submodule ℝ U // FiniteDimensional ℝ V},
    TopologicalSpace.coinduced ((↑) : V.1 → U) inferInstance

/-- The space `J(U, U')` of linear isometries `U → U'` (for `V, V'` finite-dimensional, `J(V, V')`
and `J(V, U')`), with the compact-open topology for the colimit topologies of `U` and `U'` (the
sources: its k-ification).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §14, p. 14-51 (space of
linear isometries); §1, Example (finite topology); May, What precisely are E∞ ring spaces and E∞
ring spectra?, arXiv:0903.2813.
Catalogue: ht-con-space-of-linear-isometries. -/
structure LinearIsometrySpace where
  /-- The underlying linear isometry. -/
  toLinearIsometry : U →ₗᵢ[ℝ] U'

namespace LinearIsometrySpace

variable {U U'}

/-- An element of `J(U, U')` as a function `U → U'`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §14, p. 14-51 (space of
linear isometries); §1, Example (finite topology); May, What precisely are E∞ ring spaces and E∞
ring spectra?, arXiv:0903.2813.
Catalogue: ht-con-space-of-linear-isometries. -/
instance : CoeFun (LinearIsometrySpace U U') fun _ => U → U' := ⟨fun f => f.toLinearIsometry⟩

/-- A linear isometry as a continuous map for the colimit topologies: it carries a
finite-dimensional `V` into the finite-dimensional `f(V)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §14, p. 14-51 (space of
linear isometries); §1, Example (finite topology); May, What precisely are E∞ ring spaces and E∞
ring spectra?, arXiv:0903.2813.
Catalogue: ht-con-space-of-linear-isometries. -/
def toContinuousMap (f : LinearIsometrySpace U U') :
    @ContinuousMap U U' (colimitTopology U) (colimitTopology U') :=
  @ContinuousMap.mk U U' (colimitTopology U) (colimitTopology U') f <| by
    refine continuous_iSup_dom.2 fun V => continuous_coinduced_dom.2 ?_
    have := V.2
    refine continuous_iSup_rng (i := ⟨V.1.map f.toLinearIsometry.toLinearMap, inferInstance⟩) ?_
    have hc : Continuous fun v : V.1 =>
        (⟨f v, Submodule.mem_map_of_mem v.2⟩ : V.1.map f.toLinearIsometry.toLinearMap) :=
      (f.toLinearIsometry.continuous.comp continuous_subtype_val).subtype_mk _
    exact continuous_iff_coinduced_le.2 fun s hs => hc.isOpen_preimage (Subtype.val ⁻¹' s) hs

/-- The compact-open topology on `J(U, U')`, induced from `C(U, U')` (colimit topologies); the
sources: its k-ification.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §14, p. 14-51 (space of
linear isometries); §1, Example (finite topology); May, What precisely are E∞ ring spaces and E∞
ring spectra?, arXiv:0903.2813.
Catalogue: ht-con-space-of-linear-isometries. -/
instance : TopologicalSpace (LinearIsometrySpace U U') :=
  .induced toContinuousMap
    (@ContinuousMap.compactOpen U U' (colimitTopology U) (colimitTopology U'))

/-- The projection `J(U, U') → J(V, U')`, `f ↦ f|_V`, for a subspace `V ⊆ U`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §14, p. 14-51 (space of
linear isometries); §1, Example (finite topology); May, What precisely are E∞ ring spaces and E∞
ring spectra?, arXiv:0903.2813.
Catalogue: ht-con-space-of-linear-isometries. -/
def restrict (V : Submodule ℝ U) (f : LinearIsometrySpace U U') : LinearIsometrySpace V U' :=
  ⟨f.toLinearIsometry.comp V.subtypeₗᵢ⟩

variable (U)

set_option hygiene false in
/-- `ℒ(j) = J(U^j, U)`, `U^j = PiLp 2 (Fin j → U)`. -/
local notation "ℒ(" j ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin j => U) U

/-- `ℒ⁰(j) ⊆ ℒ(j)`: the linear isometries `U^j → U` whose image has infinite-dimensional
orthogonal complement in `U`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: May, Operadic tensor products and smash products.
Catalogue: ht-def-the-subspace-j-j-and-the-balanced-product-j-for-general-j. -/
def infiniteCodim (j : ℕ) : Set ℒ(j) :=
  {f | ¬FiniteDimensional ℝ (LinearMap.range f.toLinearIsometry.toLinearMap)ᗮ}

/-- The balanced product `ℒ̂(j) = ℒ(2) ×_{ℒ(1) × ℒ(1)} (ℒ(0) × ℒ(j))`: the quotient of
`ℒ(2) × ℒ(0) × ℒ(j)` by `(g ∘ (h₁ ⊕ h₂), a, b) ∼ (g, h₁ ∘ a, h₂ ∘ b)` for `h₁, h₂ ∈ ℒ(1)` (right
action of `ℒ(1) × ℒ(1)` on `ℒ(2)`, left action on `ℒ(0) × ℒ(j)`), with the quotient topology of
the product topology (the sources: the quotient of its k-ification).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: May, Operadic tensor products and smash products.
Catalogue: ht-def-the-subspace-j-j-and-the-balanced-product-j-for-general-j. -/
def balancedProduct (j : ℕ) : Type u :=
  Quot fun p q : ℒ(2) × ℒ(0) × ℒ(j) => ∃ h₁ h₂ : ℒ(1),
    (∀ x, p.1 x = q.1 (toLp 2 ![h₁ (toLp 2 fun _ => x 0), h₂ (toLp 2 fun _ => x 1)])) ∧
    (∀ y, q.2.1 y = h₁ (toLp 2 fun _ => p.2.1 y)) ∧ ∀ y, q.2.2 y = h₂ (toLp 2 fun _ => p.2.2 y)

/-- The quotient topology on `ℒ̂(j)`, from the product topology on `ℒ(2) × ℒ(0) × ℒ(j)` (the
sources: its k-ification).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. XI.
See more: May, Operadic tensor products and smash products.
Catalogue: ht-def-the-subspace-j-j-and-the-balanced-product-j-for-general-j. -/
instance (j : ℕ) : TopologicalSpace (balancedProduct U j) :=
  inferInstanceAs (TopologicalSpace (Quot _))

end LinearIsometrySpace

end CoordinateFree

end
