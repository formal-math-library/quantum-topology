import Canon.AlgebraicGeometry.Perverse.LocalMonodromy
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.ContinuousRepresentation
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Kaehler.Basic

universe u

open CategoryTheory Module
noncomputable section

namespace IsDiscreteValuationRing
variable (R Kt : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field Kt]
  [Algebra R Kt]

/-- The order `v_t(ω)`: the largest `n` with `ω ∈ π^n R dπ`, `π` a uniformiser (junk `0` at `0`).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), display (3.1.5.1)-(3.1.5.2).
Catalogue: rt-def-local-conductor-triplet. -/
def differentialOrder (ω : Ω[Kt⁄ℤ]) : ℤ :=
  sSup {n : ℤ | ∃ π : R, Irreducible π ∧ ∃ u : R, ω =
    (algebraMap R Kt u * algebraMap R Kt π ^ n) • KaehlerDifferential.D ℤ Kt (algebraMap R Kt π)}

/-- The standard Haar measure `dx` on `K_t`, normalised by `∫_{O_t} dx = 1`. The topology is the
valuation topology: `O_t` is compact and every `π^n O_t` is open (`_ho`), which, `O_t` being
compact, pins the topology on `O_t` (a compact topology finer than a Hausdorff one equals it).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), Remarque (3.1.5.8).
Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
def standardHaarMeasure [TopologicalSpace Kt] [IsTopologicalAddGroup Kt] [MeasurableSpace Kt]
    [BorelSpace Kt] (hc : IsCompact (Set.range (algebraMap R Kt)))
    (hi : (interior (Set.range (algebraMap R Kt))).Nonempty)
    (_ho : ∀ n : ℕ,
      IsOpen (algebraMap R Kt '' ((IsLocalRing.maximalIdeal R ^ n : Ideal R) : Set R))) :
    MeasureTheory.Measure Kt :=
  MeasureTheory.Measure.addHaarMeasure ⟨⟨Set.range (algebraMap R Kt), hc⟩, hi⟩

end IsDiscreteValuationRing

namespace LocalGaloisGroup
/-- The inertia group `I` is normal in `G`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), p. 187, prose
(unnumbered, following Deligne, [De 1] §5).
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
instance inertia_normal (𝒢 : LocalGaloisGroup.{u}) : 𝒢.inertia.Normal := 𝒢.normal 0

variable {𝒢 : LocalGaloisGroup.{u}} {E : Type u} [Field E] [TopologicalSpace E]

namespace TraitSheaf
/-- The zero morphism of sheaves on the trait.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
in the paragraph that introduces the triples (T,K,ω).
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def Hom.zero (F F' : 𝒢.TraitSheaf E) : TraitSheaf.Hom F F' :=
  ⟨0, 0, LinearMap.ext fun _ => (map_zero F'.sp).trans rfl⟩

/-- `Hom.zero` is the zero morphism of the category of sheaves on the trait.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
the paragraph that introduces the triples `(T, K, ω)`.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance hasZeroMorphisms : Limits.HasZeroMorphisms (𝒢.TraitSheaf E) where
  zero F F' := ⟨Hom.zero F F'⟩
  comp_zero f _ := by
    change (⟨f.localMonodromy ≫ 0, f.special ≫ 0, _⟩ : Hom _ _) = ⟨0, 0, _⟩
    simp only [Limits.comp_zero]
  zero_comp _ {_ _} f := by
    change (⟨0 ≫ f.localMonodromy, 0 ≫ f.special, _⟩ : Hom _ _) = ⟨0, 0, _⟩
    simp only [Limits.zero_comp]

/-- `j_! V` for a `G`-module `V` (`j : η → T`): local monodromy `V`, stalk `0` at `t`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), p. 187, prose
(unnumbered, following Deligne, [De 1] §5).
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
def jShriek (V : FDRep E 𝒢.G) (hE : (𝒢.p : E) ≠ 0)
    (hV : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) V.ρ)
    (hc : Representation.IsContinuousLinear V.ρ) : 𝒢.TraitSheaf E where
  localMonodromy := V
  special := FDRep.of (Representation.trivial E 𝒢.G (Fin 0 → E))
  special_inertia _ _ := LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → E) _ _
  sp := 0
  sp_comm _ := by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  p_ne_zero := hE
  isSmooth := hV
  continuous_localMonodromy := hc
  continuous_special := ComplementaryLemmas.LocalTrait.isContinuousLinear_trivial _ _ _

/-- The zero sheaf `j_! 0` on the trait.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
in the paragraph that introduces triples of a trait `T`, a complex `K` and a differential `ω`.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def zero (hE : (𝒢.p : E) ≠ 0) : 𝒢.TraitSheaf E :=
  jShriek (FDRep.of (Representation.trivial E 𝒢.G (Fin 0 → E))) hE
    ⟨⊤, isOpen_univ, fun _ _ _ => LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → E) _ _⟩
    (ComplementaryLemmas.LocalTrait.isContinuousLinear_trivial _ _ _)

/-- `j_* V` (underived): local monodromy `V`, stalk `V^I`, `sp` the inclusion `V^I ⊆ V`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), p. 187, prose
(unnumbered, following Deligne, [De 1] §5).
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
def jStar (V : FDRep E 𝒢.G) (hE : (𝒢.p : E) ≠ 0)
    (hV : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) V.ρ)
    (hc : Representation.IsContinuousLinear V.ρ) : 𝒢.TraitSheaf E where
  localMonodromy := V
  special := FDRep.of (Representation.toInvariants V.ρ 𝒢.inertia)
  special_inertia g hg := LinearMap.ext fun x =>
    Subtype.ext ((Representation.mem_invariants _ _).1 x.2 ⟨g, hg⟩)
  sp := (Representation.invariants (V.ρ.comp 𝒢.inertia.subtype)).subtype
  sp_comm _ := LinearMap.ext fun _ => rfl
  p_ne_zero := hE
  isSmooth := hV
  continuous_localMonodromy := hc
  continuous_special := ComplementaryLemmas.LocalTrait.isContinuousLinear_of_injective
    (Representation.invariants (V.ρ.comp 𝒢.inertia.subtype)).subtype Subtype.val_injective
    (fun _ _ => rfl) hc

end TraitSheaf

variable (𝒢 E) in
/-- An object `K` of `D^b_c(T, E)`: a bounded cochain complex `d^i : K^i → K^{i+1}` of sheaves
on `T` (Mathlib's `CochainComplex`), with `K^i = 0` for `|i|` large.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
in the paragraph introducing triples of a trait `T`, a complex `K` and a differential `ω`.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
structure TraitComplex extends CochainComplex (𝒢.TraitSheaf E) ℤ where
  bounded : ∃ N : ℕ, ∀ i : ℤ, N < |i| → (X i).rank = 0 ∧ (X i).rankAt = 0

namespace TraitComplex
/-- `F[-n]`: the sheaf `F` placed in degree `n`, zero elsewhere. Built by hand rather than as
`HomologicalComplex.single`, which needs `HasZeroObject`: every sheaf on the trait carries
`(p : E) ≠ 0`, so the category is empty when `p = 0` in `E` and has no unconditional zero
object; the zero terms are `TraitSheaf.zero F.p_ne_zero`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
the paragraph that introduces triples of a trait, a complex on it and a differential.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def single (F : 𝒢.TraitSheaf E) (n : ℤ) : 𝒢.TraitComplex E where
  X i := if i = n then F else TraitSheaf.zero F.p_ne_zero
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp
  bounded := ⟨n.natAbs, fun i hi => by
    simp only [show i ≠ n by rintro rfl; exact (hi.trans_eq (Int.abs_eq_natAbs _)).false, if_false]
    exact ⟨finrank_fin_fun E, finrank_fin_fun E⟩⟩

/-- The generic rank `r(K_η̄) = ∑ (-1)^i r(K^i_η̄)`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), display (3.1.5.1)-(3.1.5.2).
Catalogue: rt-def-local-conductor-triplet. -/
def genericRank (K : 𝒢.TraitComplex E) : ℤ := ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (K.X i).rank

/-- `a(T, K) = r(K_η̄) + s(K_η̄) - r(K_t̄) = ∑ (-1)^i a_t(K^i)`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), display (3.1.5.1)-(3.1.5.2).
Catalogue: rt-def-local-conductor-triplet. -/
def conductor (K : 𝒢.TraitComplex E) : ℝ :=
  ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : ℝ) * (K.X i).totalDropInRank

end TraitComplex

variable (𝒢) in
/-- A triplet `(T, K, ω)`: `T = Spec R` a henselian trait of equal characteristic `p`, finite
residue field, fraction field `K_t`, Galois group `G`; `K ∈ D^b_c(T, E)`; `0 ≠ ω ∈ Ω¹_{K_t}`,
in the line `K_t · dπ` of a uniformiser `π` (all of `Ω¹_{K_t}` when `R` is excellent).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
in the paragraph where these data are introduced.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
structure Triplet (R Kt : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [Finite (IsLocalRing.ResidueField R)] [CharP R 𝒢.p] [Field Kt]
    [Algebra R Kt] [IsFractionRing R Kt] (E : Type u) [Field E] [TopologicalSpace E] where
  /-- The complex `K`. -/ complex : 𝒢.TraitComplex E
  /-- The differential `ω`. -/ form : Ω[Kt⁄ℤ]
  form_ne_zero : form ≠ 0
  form_mem : ∃ π : R, Irreducible π ∧
    form ∈ Submodule.span Kt {KaehlerDifferential.D ℤ Kt (algebraMap R Kt π)}

variable {R Kt : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [Finite (IsLocalRing.ResidueField R)] [CharP R 𝒢.p] [Field Kt]
  [Algebra R Kt] [IsFractionRing R Kt]

/-- The local conductor `a(T, K, ω) = a(T, K) + r(K_η̄) · v_t(ω)`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), display (3.1.5.1)-(3.1.5.2).
Catalogue: rt-def-local-conductor-triplet. -/
def Triplet.localConductor (τ : 𝒢.Triplet R Kt E) : ℝ :=
  τ.complex.conductor +
    ((τ.complex.genericRank * IsDiscreteValuationRing.differentialOrder R Kt τ.form : ℤ) : ℝ)

/-- `ε(T, V, ω) = ε(T, j_* V, ω)` for a `G`-module `V`, given the local constant `ε` on triplets
(a parameter: neither it nor its axioms are constructed here). For the local constant of Deligne and
Laumon it is `1` if `V` is unramified and `ω` has order `0`. The extensions `j_*` here and `j_!` for
`ε₀` are those of Deligne, Les constantes des équations fonctionnelles des fonctions `L`, §5.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), p. 187, prose
(unnumbered, following Deligne, [De 1] §5).
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
def localConstant (ε : 𝒢.Triplet R Kt E → Eˣ) (V : FDRep E 𝒢.G) (hE : (𝒢.p : E) ≠ 0)
    (hV : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) V.ρ)
    (hc : Representation.IsContinuousLinear V.ρ) (ω : Ω[Kt⁄ℤ]) (hω : ω ≠ 0)
    (hω' : ∃ π : R, Irreducible π ∧
      ω ∈ Submodule.span Kt {KaehlerDifferential.D ℤ Kt (algebraMap R Kt π)}) : Eˣ :=
  ε ⟨.single (TraitSheaf.jStar V hE hV hc) 0, ω, hω, hω'⟩

/-- Deligne's modified constant `ε₀(T, V, ω) = ε(T, j_! V, ω)` (see `localConstant` for the choice
of the extensions). For the local constant of Deligne and Laumon it is `ε(T, V, ω) · det(-F; V^I)`,
`F` the geometric Frobenius, so `-1` for the trivial line and `ω` of order `0`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), p. 187, prose
(unnumbered, following Deligne, [De 1] §5).
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
def localConstantZero (ε : 𝒢.Triplet R Kt E → Eˣ) (V : FDRep E 𝒢.G) (hE : (𝒢.p : E) ≠ 0)
    (hV : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) V.ρ)
    (hc : Representation.IsContinuousLinear V.ρ) (ω : Ω[Kt⁄ℤ]) (hω : ω ≠ 0)
    (hω' : ∃ π : R, Irreducible π ∧
      ω ∈ Submodule.span Kt {KaehlerDifferential.D ℤ Kt (algebraMap R Kt π)}) : Eˣ :=
  ε ⟨.single (TraitSheaf.jShriek V hE hV hc) 0, ω, hω, hω'⟩

variable (R Kt) in
/-- `a(T, V, ω) = a(T, j_* V, ω)` (see `localConstant` for the choice of the extensions): `0` for
`V` unramified and `ω` of order `0`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), p. 187, prose
(unnumbered, following Deligne, [De 1] §5).
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
def localConductor (V : FDRep E 𝒢.G) (hE : (𝒢.p : E) ≠ 0)
    (hV : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) V.ρ)
    (hc : Representation.IsContinuousLinear V.ρ) (ω : Ω[Kt⁄ℤ]) (hω : ω ≠ 0)
    (hω' : ∃ π : R, Irreducible π ∧
      ω ∈ Submodule.span Kt {KaehlerDifferential.D ℤ Kt (algebraMap R Kt π)}) : ℝ :=
  (⟨.single (TraitSheaf.jStar V hE hV hc) 0, ω, hω, hω'⟩ : 𝒢.Triplet R Kt E).localConductor

variable (R Kt) in
/-- `a₀(T, V, ω) = a(T, j_! V, ω)` (see `localConstant` for the choice of the extensions), the
conductor that goes with `ε₀`: `a(T, V, ω) + dim V^I`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), p. 187, prose
(unnumbered, following Deligne, [De 1] §5).
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
def localConductorZero (V : FDRep E 𝒢.G) (hE : (𝒢.p : E) ≠ 0)
    (hV : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) V.ρ)
    (hc : Representation.IsContinuousLinear V.ρ) (ω : Ω[Kt⁄ℤ]) (hω : ω ≠ 0)
    (hω' : ∃ π : R, Irreducible π ∧
      ω ∈ Submodule.span Kt {KaehlerDifferential.D ℤ Kt (algebraMap R Kt π)}) : ℝ :=
  (⟨.single (TraitSheaf.jShriek V hE hV hc) 0, ω, hω, hω'⟩ : 𝒢.Triplet R Kt E).localConductor

variable (𝒢) in
/-- The Frobenius `σ_r : G → G` at `r ∈ A' - {0'}`: a continuous homomorphism, trivial on `I`,
`≡ id` mod `I` (a continuous section lifting `G/I`, as the source's `σ_r` is).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), §3.4.1, notation (3.4.1.3).
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
structure FrobeniusSection where
  /-- The homomorphism `σ_r`. -/ toHom : 𝒢.G →* 𝒢.G
  continuous_toHom : Continuous toHom
  map_inertia : ∀ g ∈ 𝒢.inertia, toHom g = 1
  inv_mul_mem : ∀ g, g⁻¹ * toHom g ∈ 𝒢.inertia

/-- `det(V)_r`, the fibre at `r` of the tame prolongation of `det V`, for `det V` tame (`P` acts
trivially on it): the `G/I`-module `det V ∘ σ_r`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), §3.4.1, notation (3.4.1.3).
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
def FrobeniusSection.detFibre (σ : 𝒢.FrobeniusSection) (V : FDRep E 𝒢.G)
    (_hdet : ∀ g ∈ 𝒢.wildInertia, LinearMap.det (V.ρ g) = 1) : FDRep E 𝒢.G :=
  FDRep.of ((Algebra.lmul E E).toRingHom.toMonoidHom.comp (LinearMap.det.comp (V.ρ.comp σ.toHom)))

end LocalGaloisGroup
