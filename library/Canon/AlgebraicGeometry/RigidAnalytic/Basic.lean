import Canon.RingTheory.Valuation.AffinoidAlgebra
import Canon.Topology.Algebra.HuberRing
import Canon.Topology.Algebra.HuberRing.StronglyNoetherian
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.Topology.Algebra.UniformRing

open CategoryTheory Opposite Topology Pointwise

universe u

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- A `K`-affinoid algebra: a topological `K`-algebra `A` isomorphic, as a topological `K`-algebra,
to a quotient of a Tate algebra `K⟨T₁, …, Tₙ⟩`, i.e. the target of a `K`-algebra quotient map
`K⟨T₁, …, Tₙ⟩ → A` (surjective, and `A` carries the quotient topology).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-affinoid-algebra-2. -/
class IsAffinoidAlgebra (A : Type*) [CommRing A] [Algebra K A] [TopologicalSpace A] : Prop where
  exists_isQuotientMap :
    ∃ n, ∃ φ : MvPowerSeries.tateAlgebra K (Fin n) →ₐ[K] A, IsQuotientMap φ

namespace MaximalSpectrum
variable {A : Type u} [CommRing A] [Algebra K A]

/-- `|f(x)|` for `x ∈ MaxSpec A`: the spectral norm on the residue field `A/x` (the unique extension
of `|·|` to the finite extension `A/x` of `K`) of the image of `f`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rational-domain. -/
noncomputable def residueNorm (x : MaximalSpectrum A) (f : A) : ℝ :=
  letI := Ideal.Quotient.field x.asIdeal
  spectralNorm K (A ⧸ x.asIdeal) (Ideal.Quotient.mk x.asIdeal f)

/-- The set `U(f₁, …, fₙ/g) = {x ∈ MaxSpec A | |fᵢ(x)| ≤ |g(x)|, i = 1, …, n}`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rational-domain. -/
def rationalDomain {n : ℕ} (f : Fin n → A) (g : A) : Set (MaximalSpectrum A) :=
  {x | ∀ i, residueNorm K x (f i) ≤ residueNorm K x g}

/-- A rational domain of `MaxSpec A`: a set `U(f₁, …, fₙ/g)`, `f₁, …, fₙ, g` generating `A`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rational-domain. -/
def IsRationalDomain (U : Set (MaximalSpectrum A)) : Prop :=
  ∃ (n : ℕ) (f : Fin n → A) (g : A),
    Ideal.span (insert g (Set.range f)) = ⊤ ∧ U = rationalDomain K f g

variable {K} in
/-- The preimage `φ⁻¹(U) ⊆ MaxSpec B` of `U ⊆ MaxSpec A` under the map `MaxSpec B → MaxSpec A`
of a ring map `φ : A → B`: the maximal ideals of `B` whose contraction is a point of `U`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rigid-analytic-space. -/
def preimageComap {B : Type*} [CommRing B] (φ : A →+* B) (U : Set (MaximalSpectrum A)) :
    Set (MaximalSpectrum B) :=
  {y | ∃ x ∈ U, x.asIdeal = y.asIdeal.comap φ}

/-- `𝒰` covers `U`, and for every affinoid map `φ : Sp B → Sp A` with image in `U` (a `K`-algebra
map `A → B` to an affinoid `B`) the covering `{φ⁻¹(U') | U' ∈ 𝒰}` of `Sp B` is refined by a finite
covering of `Sp B` by rational domains (Bosch–Güntzer–Remmert 9.1.4/2; Bosch, *Lectures on formal
and rigid geometry*, Definition 5.1/4).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rigid-analytic-space. -/
def IsAffinoidRefinable (U : Set (MaximalSpectrum A)) (𝒰 : Set (Set (MaximalSpectrum A))) :
    Prop :=
  ⋃₀ 𝒰 = U ∧ ∀ (B : Type u) [CommRing B] [Algebra K B] [TopologicalSpace B]
    [IsAffinoidAlgebra K B] (φ : A →ₐ[K] B), preimageComap φ.toRingHom U = Set.univ →
      ∃ 𝒲 : Set (Set (MaximalSpectrum B)), 𝒲.Finite ∧ ⋃₀ 𝒲 = Set.univ ∧
        ∀ W ∈ 𝒲, IsRationalDomain K W ∧ ∃ U' ∈ 𝒰, W ⊆ preimageComap φ.toRingHom U'

/-- An admissible open of the strong G-topology of `Sp A` (Bosch–Güntzer–Remmert 9.1.4/2): a union
`U` of rational domains `Uᵢ` such that for every affinoid map `φ : Sp B → Sp A` with image in `U`
the covering `(φ⁻¹(Uᵢ))` of `Sp B` has a finite refinement by rational domains.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rigid-analytic-space. -/
def IsStronglyAdmissibleOpen (U : Set (MaximalSpectrum A)) : Prop :=
  ∃ 𝒰 : Set (Set (MaximalSpectrum A)), (∀ V ∈ 𝒰, IsRationalDomain K V) ∧
    IsAffinoidRefinable K U 𝒰

/-- An admissible covering of the strong G-topology of `Sp A` (Bosch–Güntzer–Remmert 9.1.4/2): a
covering `(Uᵢ)` of a strongly admissible open `U` by strongly admissible opens such that for every
affinoid map `φ : Sp B → Sp A` with image in `U` the covering `(φ⁻¹(Uᵢ))` of `Sp B` has a finite
refinement by rational domains.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rigid-analytic-space. -/
def IsStronglyAdmissibleCovering (U : Set (MaximalSpectrum A))
    (𝒰 : Set (Set (MaximalSpectrum A))) : Prop :=
  IsStronglyAdmissibleOpen K U ∧ (∀ V ∈ 𝒰, IsStronglyAdmissibleOpen K V) ∧
    IsAffinoidRefinable K U 𝒰

end MaximalSpectrum

/-- A G-topology on a set `X` (Bosch–Güntzer–Remmert 9.1.1): admissible opens, closed under `∩`, and
admissible coverings by them, stable under refinement and restriction, with `{U}` covering `U`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-affinoid-space. -/
structure GTopology (X : Type u) where
  IsAdmissibleOpen : Set X → Prop
  IsAdmissibleCovering : Set X → Set (Set X) → Prop
  isAdmissibleOpen_inter {U V} : IsAdmissibleOpen U → IsAdmissibleOpen V → IsAdmissibleOpen (U ∩ V)
  isAdmissibleOpen_of_isAdmissibleCovering {U : Set X} {𝒰 : Set (Set X)} :
    IsAdmissibleCovering U 𝒰 → IsAdmissibleOpen U ∧ ∀ V ∈ 𝒰, IsAdmissibleOpen V
  sUnion_eq {U : Set X} {𝒰 : Set (Set X)} : IsAdmissibleCovering U 𝒰 → ⋃₀ 𝒰 = U
  isAdmissibleCovering_singleton {U : Set X} : IsAdmissibleOpen U → IsAdmissibleCovering U {U}
  isAdmissibleCovering_trans {U : Set X} {𝒰 : Set (Set X)} (𝒱 : Set X → Set (Set X)) :
    IsAdmissibleCovering U 𝒰 → (∀ V ∈ 𝒰, IsAdmissibleCovering V (𝒱 V)) →
      IsAdmissibleCovering U (⋃ V ∈ 𝒰, 𝒱 V)
  isAdmissibleCovering_inter {U V : Set X} {𝒰 : Set (Set X)} : IsAdmissibleCovering U 𝒰 →
    IsAdmissibleOpen V → V ⊆ U → IsAdmissibleCovering V ((V ∩ ·) '' 𝒰)

/-- The completeness conditions (G0)–(G2) on a G-topology (Bosch–Güntzer–Remmert 9.1.2): (G0) `∅`
and `X` are admissible; (G1) a subset `V` of an admissible `U` is admissible once its intersections
with the members of an admissible covering of `U` are; (G2) a covering of an admissible `U` by
admissible opens is admissible once it has an admissible refinement.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rigid-analytic-space. -/
structure GTopology.IsSaturated {X : Type u} (T : GTopology X) : Prop where
  isAdmissibleOpen_empty : T.IsAdmissibleOpen ∅
  isAdmissibleOpen_univ : T.IsAdmissibleOpen Set.univ
  isAdmissibleOpen_of_inter {U V : Set X} {𝒰 : Set (Set X)} : T.IsAdmissibleCovering U 𝒰 →
    V ⊆ U → (∀ U' ∈ 𝒰, T.IsAdmissibleOpen (V ∩ U')) → T.IsAdmissibleOpen V
  isAdmissibleCovering_of_refinement {U : Set X} {𝒰 𝒱 : Set (Set X)} : T.IsAdmissibleOpen U →
    (∀ U' ∈ 𝒰, T.IsAdmissibleOpen U') → ⋃₀ 𝒰 = U → T.IsAdmissibleCovering U 𝒱 →
      (∀ V ∈ 𝒱, ∃ U' ∈ 𝒰, V ⊆ U') → T.IsAdmissibleCovering U 𝒰

/-- A G-ringed `K`-space: a set with a G-topology and a presheaf of commutative `K`-algebras on
its subsets which is a sheaf for every admissible covering of an admissible open.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rigid-analytic-space. -/
structure GRingedSpace where
  carrier : Type u
  gTopology : GTopology carrier
  presheaf : (Set carrier)ᵒᵖ ⥤ CommAlgCat.{u} K
  isSheafFor {U : Set carrier} {𝒰 : Set (Set carrier)} : gTopology.IsAdmissibleCovering U 𝒰 →
    Presieve.IsSheafFor (presheaf ⋙ forget _) fun V (_ : V ⟶ U) => V ∈ 𝒰

open MaximalSpectrum in
/-- The affinoid space `Sp A` of a `K`-affinoid algebra `A`: `MaxSpec A` with its strong G-topology
and a sheaf of `K`-algebras whose global sections are `A` and whose sections over a rational domain
`U` are an affinoid algebra that represents the affinoid maps into `U`. That the strong G-topology
satisfies (G0)–(G2) is a theorem (Bosch, *Lectures on formal and rigid geometry*, Proposition
5.1/5), recorded here as part of the data.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-affinoid-space. -/
structure AffinoidSpace (A : Type u) [CommRing A] [Algebra K A] where
  gTopology : GTopology (MaximalSpectrum A)
  isSaturated : gTopology.IsSaturated
  isAdmissibleOpen_iff (U) : gTopology.IsAdmissibleOpen U ↔ IsStronglyAdmissibleOpen K U
  isAdmissibleCovering_iff (U 𝒰) :
    gTopology.IsAdmissibleCovering U 𝒰 ↔ IsStronglyAdmissibleCovering K U 𝒰
  presheaf : (Set (MaximalSpectrum A))ᵒᵖ ⥤ CommAlgCat.{u} K
  isSheafFor {U 𝒰} : gTopology.IsAdmissibleCovering U 𝒰 →
    Presieve.IsSheafFor (presheaf ⋙ forget _) fun V (_ : V ⟶ U) => V ∈ 𝒰
  globalSections : A ≃ₐ[K] presheaf.obj (op Set.univ)
  isUniversal (U : Set (MaximalSpectrum A)) (hU : IsRationalDomain K U) :
    let ι := (presheaf.map (homOfLE (Set.subset_univ U)).op).hom.comp globalSections.toAlgHom
    (∃ _ : TopologicalSpace (presheaf.obj (op U)), IsAffinoidAlgebra K (presheaf.obj (op U))) ∧
    (∀ y : MaximalSpectrum (presheaf.obj (op U)), ∃ x ∈ U, x.asIdeal = y.asIdeal.comap ι) ∧
    ∀ (B : Type u) [CommRing B] [Algebra K B] [TopologicalSpace B] [IsAffinoidAlgebra K B]
      (φ : A →ₐ[K] B), (∀ y : MaximalSpectrum B, ∃ x ∈ U, x.asIdeal = y.asIdeal.comap φ) →
        ∃! ψ : presheaf.obj (op U) →ₐ[K] B, ψ.comp ι = φ

variable {K} in
/-- The affinoid space `Sp A` as a G-ringed `K`-space.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-affinoid-space. -/
def AffinoidSpace.toGRingedSpace {A : Type u} [CommRing A] [Algebra K A]
    (S : AffinoidSpace K A) : GRingedSpace K where
  carrier := MaximalSpectrum A
  gTopology := S.gTopology
  presheaf := S.presheaf
  isSheafFor := S.isSheafFor

open MaximalSpectrum in
variable {K} in
/-- A rigid-analytic space over `K` (Bosch–Güntzer–Remmert 9.3.1/4): a G-ringed `K`-space `X` whose
G-topology satisfies (G0)–(G2), with an admissible covering by opens `U` each isomorphic to an
affinoid space `Sp A` carrying its strong G-topology: an injection `f : MaxSpec A → X` onto `U`
under which the admissible opens and coverings of `X` inside `U` are exactly the images of the
strongly admissible opens and coverings of `Sp A`, and `𝒪_X → f_* 𝒪_{Sp A}` an isomorphism on
every rational domain of `Sp A` (which determines `𝒪_X` on `U` by the sheaf property).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-def-rigid-analytic-space. -/
def GRingedSpace.IsRigidAnalytic (X : GRingedSpace K) : Prop :=
  X.gTopology.IsSaturated ∧
  ∃ 𝒰 : Set (Set X.carrier), X.gTopology.IsAdmissibleCovering Set.univ 𝒰 ∧ ∀ U ∈ 𝒰,
    ∃ (A : CommAlgCat.{u} K) (_ : ∃ _ : TopologicalSpace A, IsAffinoidAlgebra K A)
      (S : AffinoidSpace K A) (f : MaximalSpectrum A → X.carrier),
      Function.Injective f ∧ Set.range f = U ∧
      (∀ V, IsStronglyAdmissibleOpen K V ↔ X.gTopology.IsAdmissibleOpen (f '' V)) ∧
      (∀ V 𝒱, IsStronglyAdmissibleCovering K V 𝒱 ↔
        X.gTopology.IsAdmissibleCovering (f '' V) (Set.image f '' 𝒱)) ∧
      ∃ α : X.presheaf ⟶ (Monotone.functor (f := Set.preimage f)
          fun _ _ h => Set.preimage_mono h).op ⋙ S.presheaf,
        ∀ V, IsRationalDomain K V → IsIso (α.app (op (f '' V)))

/-- A strongly noetherian Tate `k`-algebra over the nonarchimedean field `k`: a Tate `k`-algebra
`R` (a Tate ring with a continuous `k`-algebra structure `k → R`) whose completion `R̂` is a
strongly noetherian Tate ring, i.e. `R̂⟨T₁, …, Tₙ⟩ = {∑ xᵢ Tⁱ | xᵢ ∈ R̂, xᵢ → 0}` is a noetherian
ring for all `n ≥ 0`.
See more: Scholze, *Perfectoid spaces*, Definition 2.16.
Catalogue: nt-def-strongly-noetherian-ring. -/
class IsStronglyNoetherianTateAlgebra (k R : Type*) [Field k] [TopologicalSpace k]
    [IsNonarchimedeanField k] [CommRing R] [Algebra k R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] : Prop where
  isTateRing : IsTateRing R
  continuous_algebraMap : Continuous (algebraMap k R)
  isStronglyNoetherianTateRing_completion :
    IsStronglyNoetherianTateRing (UniformSpace.Completion R)

/-- A morphism `f : (R, R⁺) → (S, S⁺)` of affinoid `k`-algebras is finite étale: `f` is continuous,
`S` is a finite étale `R`-algebra carrying the topology induced from `R` (the quotient topology of
a surjection `Rⁿ → S`, `r ↦ ∑ f(rᵢ) sᵢ`), and `S⁺` is the integral closure of `R⁺` in `S`.
See more: Scholze, *Perfectoid spaces*, Definition 7.1 (i).
Catalogue: nt-def-finite-tale-morphism. -/
structure AffinoidAlgebra.IsFiniteEtale {k R S : Type*} [Field k] [TopologicalSpace k]
    [IsNonarchimedeanField k] [CommRing R] [TopologicalSpace R] [Algebra k R] [CommRing S]
    [TopologicalSpace S] [Algebra k S] (P : AffinoidAlgebra k R) (Q : AffinoidAlgebra k S)
    (f : R →ₐ[k] S) : Prop where
  continuous : Continuous f
  finite : f.toRingHom.Finite
  etale : f.toRingHom.Etale
  exists_isQuotientMap : ∃ (n : ℕ) (s : Fin n → S), IsQuotientMap fun r : Fin n → R =>
    ∑ i, f (r i) * s i
  mem_plus_iff (s : S) : s ∈ Q.plus ↔ (f.toRingHom.comp P.plus.subtype).IsIntegralElem s
