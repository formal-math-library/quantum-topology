import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Topology.FiberBundle.Trivialization

open Topology TopologicalSpace

noncomputable section

namespace Bundle

variable {X : Type*} [TopologicalSpace X]

/-- A *bundle of groups* with fibre `G`: a family of groups `E x` over `X` such that, `G` given
the discrete topology, every point has a local trivialisation `h_U : p⁻¹(U) ≅ U × G` restricting
on each fibre to a group homomorphism (hence an isomorphism). Fibres need not be abelian.
Original citation: Hatcher, Algebraic Topology, p. 330.
See more: Banyaga–Hurtubise–Spaeth, Twisted Morse complexes, arXiv:1911.07818, Definition 2.1; Sun, An
elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569, §2.1.
Catalogue: ht-def-bundle-of-groups. -/
structure IsBundleOfGroups (G : Type*) [Group G] (E : X → Type*)
    [∀ x, Group (E x)] [TopologicalSpace (TotalSpace G E)] : Prop where
  /-- Local trivialisations onto `U × G`, `G` discrete, that are group homomorphisms on fibres. -/
  exists_trivialization (x : X) :
    ∃ e : Trivialization (WithDiscreteTopology G) (π G E), x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, ∀ a b : E y,
        (e ⟨y, a * b⟩).2.ofTopology = (e ⟨y, a⟩).2.ofTopology * (e ⟨y, b⟩).2.ofTopology

/-- A *bundle of additive groups* with fibre `G`: the additive form of a bundle of groups (the
fibres of a bundle of rings, of `M_G`).
Original citation: Hatcher, Algebraic Topology, p. 330.
See more: Banyaga–Hurtubise–Spaeth, Twisted Morse complexes, arXiv:1911.07818, Definition 2.1; Sun, An
elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569, §2.1.
Catalogue: ht-def-bundle-of-groups. -/
structure IsBundleOfAddGroups (G : Type*) [AddGroup G] (E : X → Type*)
    [∀ x, AddGroup (E x)] [TopologicalSpace (TotalSpace G E)] : Prop where
  /-- Local trivialisations onto `U × G`, `G` discrete, that are additive on the fibres. -/
  exists_trivialization (x : X) :
    ∃ e : Trivialization (WithDiscreteTopology G) (π G E), x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, ∀ a b : E y,
        (e ⟨y, a + b⟩).2.ofTopology = (e ⟨y, a⟩).2.ofTopology + (e ⟨y, b⟩).2.ofTopology

/-- A *bundle of rings* with fibre `R`: a family of rings `E x` over `X` such that, `R` given the
discrete topology, every point has a local trivialisation `p⁻¹(U) ≅ U × R` restricting to a ring
isomorphism on each fibre. Its underlying family of additive groups is a bundle of groups.
Original citation: Hatcher, Algebraic Topology, p. 336.
See more: Sun, An elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569,
§2.1.
Catalogue: ht-def-bundle-of-rings. -/
structure IsBundleOfRings (R : Type*) [Ring R] (E : X → Type*)
    [∀ x, Ring (E x)] [TopologicalSpace (TotalSpace R E)] : Prop where
  /-- Local trivialisations onto `U × R`, `R` discrete, that are ring homomorphisms on fibres. -/
  exists_trivialization (x : X) :
    ∃ e : Trivialization (WithDiscreteTopology R) (π R E), x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, (e ⟨y, 1⟩).2.ofTopology = 1 ∧ ∀ a b : E y,
        (e ⟨y, a + b⟩).2.ofTopology = (e ⟨y, a⟩).2.ofTopology + (e ⟨y, b⟩).2.ofTopology ∧
        (e ⟨y, a * b⟩).2.ofTopology = (e ⟨y, a⟩).2.ofTopology * (e ⟨y, b⟩).2.ofTopology

/-- A *system of local coefficients* on `X` with fibre the abelian group `A`, given the discrete
topology, and structure group `G ≤ Aut A`: an atlas of local trivialisations of the family of
abelian groups `E`, additive on fibres, whose transition functions are locally constant with values
in `G`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §4.3.4.
See more: Miller, Lectures on Algebraic Topology; Ebert–Randal-Williams, Semi-simplicial spaces,
arXiv:1705.03774.
Catalogue: ht-def-local-coefficient-system. -/
structure LocalCoefficientSystem (A : Type*) [AddCommGroup A]
    (G : AddSubgroup (AddAut A)) (E : X → Type*) [∀ x, AddCommGroup (E x)]
    [TopologicalSpace (TotalSpace A E)] where
  /-- The atlas: charts onto `U × A`, `A` discrete. -/
  atlas : Set (Trivialization (WithDiscreteTopology A) (π A E))
  /-- The atlas covers `X`. -/
  exists_mem_atlas (x : X) : ∃ e ∈ atlas, x ∈ e.baseSet
  /-- The charts are additive on fibres. -/
  map_add (e) (he : e ∈ atlas) (y : X) (hy : y ∈ e.baseSet) (a b : E y) :
    (e ⟨y, a + b⟩).2.ofTopology = (e ⟨y, a⟩).2.ofTopology + (e ⟨y, b⟩).2.ofTopology
  /-- The transitions are locally constant with values in `G`. -/
  coordChange_mem (e e') (he : e ∈ atlas) (he' : e' ∈ atlas) (x : X)
    (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    ∃ g ∈ G, ∀ᶠ y in 𝓝 x, ∀ a : A, (e.coordChange e' y (.toTopology ⊥ a)).ofTopology = g a

/-- A *bundle map* of bundles of groups `E → X`, `E' → X'` covering `f : X → X'`: a continuous
map `f̃ : E → E'`, `⟨x, a⟩ ↦ ⟨f x, f̃_x a⟩`, restricting to a group isomorphism
`E_x ≅ E'_{f x}` on each fibre.
Original citation: Hatcher, Algebraic Topology, p. 332.
See more: Banyaga–Hurtubise–Spaeth, Twisted Morse complexes, arXiv:1911.07818, Definition 2.2.
Catalogue: ht-def-bundle-map-of-bundles-of-groups. -/
structure BundleOfGroupsMap {X' : Type*} (f : X → X') (G G' : Type*) (E : X → Type*)
    (E' : X' → Type*) [∀ x, Group (E x)] [∀ x, Group (E' x)] [TopologicalSpace (TotalSpace G E)]
    [TopologicalSpace (TotalSpace G' E')] where
  /-- The fibre maps `E_x → E'_{f x}`. -/
  toFun (x : X) : E x → E' (f x)
  /-- Each fibre map is a homomorphism. -/
  map_mul' (x : X) (a b : E x) : toFun x (a * b) = toFun x a * toFun x b
  /-- Each fibre map is bijective. -/
  bijective' (x : X) : Function.Bijective (toFun x)
  /-- The total map is continuous. -/
  continuous_totalMap :
    Continuous fun v : TotalSpace G E => (⟨f v.proj, toFun v.proj v.2⟩ : TotalSpace G' E')

end Bundle

namespace TopCat

variable (M : TopCat.{0}) (n : ℕ)

/-- The generators of `H_n(M, M - x; ℤ)`: the fibre over `x` of the `ℤ`-orientation cover.
Original citation: Hatcher, Algebraic Topology, p. 330.
See more: Banyaga–Hurtubise–Spaeth, Twisted Morse complexes, arXiv:1911.07818, Definition 2.1; Sun, An
elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569, §2.1.
Catalogue: ht-con-bundle-of-groups-m-g-associated-to-an-abelian-coefficient-gr. -/
abbrev OrientationGenerators (x : M) : Type :=
  {g : (relativeSingularHomologyFunctor ℤ n).obj (pair M {x}ᶜ) //
    Function.Bijective (LinearMap.toSpanSingleton ℤ _ g)}

/-- The topology on a family of functions on the orientation generators, generated by preimages
of open sets of `M` and the sheets `{⟨x, f⟩ | x ∈ B, f (μ_B|x) = a}`, `μ_B ∈ H_n(M, M - B; ℤ)`.
Original citation: Hatcher, Algebraic Topology, p. 330.
See more: Banyaga–Hurtubise–Spaeth, Twisted Morse complexes, arXiv:1911.07818, Definition 2.1; Sun, An
elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569, §2.1.
Catalogue: ht-con-bundle-of-groups-m-g-associated-to-an-abelian-coefficient-gr. -/
abbrev sheetTopology {A : Type*} (E : M → Type*) (ev : ∀ x, E x → OrientationGenerators M n x → A) :
    TopologicalSpace (Bundle.TotalSpace A E) :=
  generateFrom ({S | ∃ B : Opens M, S = Bundle.TotalSpace.proj ⁻¹' (B : Set M)} ∪
    {S | ∃ (B : Opens M) (μ : (relativeSingularHomologyFunctor ℤ n).obj (pair M (B : Set M)ᶜ))
      (a : A), S = {v : Bundle.TotalSpace A E | ∃ h : v.proj ∈ B,
        ∃ ν : OrientationGenerators M n v.proj,
        ν.1 = ((relativeSingularHomologyFunctor ℤ n).map (pairRestrict M
          (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 h)))).hom μ ∧ ev _ v.2 ν = a}})

/-- The fibre of `M_G` over `x`: functions `f` on the generators of `H_n(M, M - x; ℤ)` with
`f (u • μ) = u • f μ` for units `u = ±1` (the orientation character acting on `G`).
Original citation: Hatcher, Algebraic Topology, p. 330.
See more: Banyaga–Hurtubise–Spaeth, Twisted Morse complexes, arXiv:1911.07818, Definition 2.1; Sun, An
elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569, §2.1.
Catalogue: ht-con-bundle-of-groups-m-g-associated-to-an-abelian-coefficient-gr. -/
def twistedFiber (G : Type*) [AddCommGroup G] (x : M) :
    AddSubgroup (OrientationGenerators M n x → G) where
  carrier := {f | ∀ μ ν (u : ℤˣ), ν.1 = LinearMap.toSpanSingleton ℤ _ μ.1 u →
    f ν = (u : ℤ) • f μ}
  add_mem' ha hb μ ν u h := by simp only [Pi.add_apply, ha μ ν u h, hb μ ν u h, smul_add]
  zero_mem' _ _ _ _ := by simp only [Pi.zero_apply, smul_zero]
  neg_mem' ha μ ν u h := by simp only [Pi.neg_apply, ha μ ν u h, smul_neg]

/-- The bundle of groups `M_G → M` with fibre `G` (the family of its fibres).
Original citation: Hatcher, Algebraic Topology, p. 330.
See more: Banyaga–Hurtubise–Spaeth, Twisted Morse complexes, arXiv:1911.07818, Definition 2.1; Sun, An
elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569, §2.1.
Catalogue: ht-con-bundle-of-groups-m-g-associated-to-an-abelian-coefficient-gr. -/
abbrev TwistedCoefficients (G : Type*) [AddCommGroup G] (x : M) : Type _ := twistedFiber M n G x

/-- The topology of `M_G`, generated by the sheets over open sets.
Original citation: Hatcher, Algebraic Topology, p. 330.
See more: Banyaga–Hurtubise–Spaeth, Twisted Morse complexes, arXiv:1911.07818, Definition 2.1; Sun, An
elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569, §2.1.
Catalogue: ht-con-bundle-of-groups-m-g-associated-to-an-abelian-coefficient-gr. -/
instance (G : Type*) [AddCommGroup G] :
    TopologicalSpace (Bundle.TotalSpace G (TwistedCoefficients M n G)) :=
  sheetTopology M n _ fun _ f => f.1

/-- The fibre over `x` of the Gaussian bundle of rings: functions `f` on the generators of
`H_n(M, M - x; ℤ)` with values in `ℤ[i]` with `f (u • μ) = f μ` for `u = 1` and
`f (u • μ) = conj (f μ)` for `u = -1`, i.e. `γ(a + bi) = a + ω(γ) b i`.
Original citation: Hatcher, Algebraic Topology, p. 336.
See more: Sun, An elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569,
§2.1.
Catalogue: ht-con-bundle-of-rings-with-fiber-the-gaussian-integers-over-a-nono. -/
def gaussianTwistedFiber (x : M) : Subring (OrientationGenerators M n x → GaussianInt) where
  carrier := {f | ∀ μ ν (u : ℤˣ), ν.1 = LinearMap.toSpanSingleton ℤ _ μ.1 u →
    f ν = if u = 1 then f μ else star (f μ)}
  mul_mem' ha hb μ ν u h := by
    simp only [Pi.mul_apply, ha μ ν u h, hb μ ν u h]; split_ifs <;> simp only [star_mul']
  one_mem' _ _ _ _ := by simp only [Pi.one_apply, star_one, ite_self]
  add_mem' ha hb μ ν u h := by
    simp only [Pi.add_apply, ha μ ν u h, hb μ ν u h]; split_ifs <;> simp only [star_add]
  zero_mem' _ _ _ _ := by simp only [Pi.zero_apply, star_zero, ite_self]
  neg_mem' ha μ ν u h := by
    simp only [Pi.neg_apply, ha μ ν u h]; split_ifs <;> simp only [star_neg]

/-- The bundle of rings over `M` with fibre the Gaussian integers `ℤ[i]` (the family of fibres).
Original citation: Hatcher, Algebraic Topology, p. 336.
See more: Sun, An elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569,
§2.1.
Catalogue: ht-con-bundle-of-rings-with-fiber-the-gaussian-integers-over-a-nono. -/
abbrev GaussianTwistedCoefficients (x : M) : Type := gaussianTwistedFiber M n x

/-- The topology of the Gaussian bundle of rings, generated by the sheets over open sets.
Original citation: Hatcher, Algebraic Topology, p. 336.
See more: Sun, An elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569,
§2.1.
Catalogue: ht-con-bundle-of-rings-with-fiber-the-gaussian-integers-over-a-nono. -/
instance : TopologicalSpace (Bundle.TotalSpace GaussianInt (GaussianTwistedCoefficients M n)) :=
  sheetTopology M n _ fun _ f => f.1

end TopCat
