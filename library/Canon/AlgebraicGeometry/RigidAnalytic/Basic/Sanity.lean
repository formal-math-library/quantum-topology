import Canon.AlgebraicGeometry.RigidAnalytic.Basic
import Canon.AlgebraicGeometry.Adic.Spectrum.Sanity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.Ultra.Pi

open CategoryTheory Opposite Topology Filter Pointwise MvPowerSeries MaximalSpectrum

universe u

noncomputable section

namespace RigidAnalyticSanity

attribute [local instance] isNonarchimedeanField_padic

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

/-- The geometric series `∑ Tⁿ`. -/
def geomSeries : MvPowerSeries (Fin 1) K := fun _ => 1

/-- The series `∑ aⁿ Tⁿ`. -/
def powSeries (a : K) : MvPowerSeries (Fin 1) K := fun m => a ^ m 0

/-- The geometric series `∑ Tⁿ` (all coefficients `1`) is not in the Tate algebra `K⟨T⟩`: its
coefficients do not tend to `0`.
Catalogue: nt-def-tate-algebra-2. -/
theorem geometric_not_mem_tateAlgebra :
    (geomSeries : MvPowerSeries (Fin 1) K) ∉ tateAlgebra K (Fin 1) := by
  intro h
  change IsRestricted (1 : Fin 1 → ℝ) _ at h
  rw [IsRestricted] at h
  simp only [coeff_apply, geomSeries, norm_one, Pi.one_apply, one_pow, one_mul, Finsupp.prod,
    Finset.prod_const_one] at h
  exact one_ne_zero (tendsto_const_nhds_iff.1 h)

/-- For `|a| < 1` the series `∑ aⁿ Tⁿ` lies in `K⟨T⟩` (the unit disc, not a smaller one).
Catalogue: nt-def-tate-algebra-2. -/
theorem pow_mem_tateAlgebra {a : K} (ha : ‖a‖ < 1) :
    powSeries a ∈ tateAlgebra K (Fin 1) := by
  change IsRestricted (1 : Fin 1 → ℝ) _
  rw [IsRestricted]
  have hinj : Function.Injective fun m : Fin 1 →₀ ℕ => m 0 := by
    intro m m' h
    exact Finsupp.ext fun i => by rwa [Subsingleton.elim i 0]
  have h2 : Tendsto (fun m : Fin 1 →₀ ℕ => m 0) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha).comp h2).congr fun m => ?_
  simp [coeff_apply, powSeries, Finsupp.prod]

/-- The variable `T` as an element of `K⟨T⟩`. -/
def tateVar : tateAlgebra K (Fin 1) :=
  ⟨X 0, by change IsRestricted (1 : Fin 1 → ℝ) _; rw [X_def]; exact isRestricted_monomial 1 _ 1⟩

/-- In the Gauss-norm topology `Tⁿ` does not tend to `0` in `K⟨T⟩` (`‖Tⁿ‖ = 1`); it would in the
topology of coefficientwise convergence.
Catalogue: nt-def-tate-algebra-2. -/
theorem not_tendsto_tateVar_pow :
    ¬ Tendsto (fun n : ℕ => (tateVar : tateAlgebra K (Fin 1)) ^ n) atTop (𝓝 0) := by
  intro h
  have hc : Continuous fun f : tateAlgebra K (Fin 1) =>
      UniformFun.ofFun fun m => coeff m (f : MvPowerSeries (Fin 1) K) :=
    continuous_induced_dom
  have h1 := UniformFun.tendsto_iff_tendstoUniformly.1 ((hc.tendsto 0).comp h)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 h1 1 one_pos)
  have := hN N le_rfl (Finsupp.single 0 N)
  simp [tateVar, coeff_X_pow] at this

/-- The structure map `K → K⟨T_σ⟩` is continuous for the Gauss norm. -/
theorem continuous_algebraMap_tateAlgebra (σ : Type*) :
    Continuous (algebraMap K (tateAlgebra K σ)) := by
  classical
  refine continuous_induced_rng.2 (UniformContinuous.continuous ?_)
  rw [UniformContinuous, (UniformFun.hasBasis_uniformity _ _).tendsto_right_iff]
  intro V hV
  filter_upwards [hV] with x hx
  show ∀ m, (coeff m (algebraMap K (MvPowerSeries σ K) x.1),
    coeff m (algebraMap K (MvPowerSeries σ K) x.2)) ∈ V
  intro m
  rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply, coeff_C, coeff_C]
  split_ifs
  · exact hx
  · exact refl_mem_uniformity hV

/-- Every Tate algebra `K⟨T₁, …, Tₙ⟩` is a `K`-affinoid algebra (the quotient by `0`).
Catalogue: nt-def-affinoid-algebra-2. -/
theorem isAffinoidAlgebra_tateAlgebra (n : ℕ) :
    IsAffinoidAlgebra K (tateAlgebra K (Fin n)) :=
  ⟨⟨n, AlgHom.id K _, Topology.IsQuotientMap.id⟩⟩

/-- The structure map `K → A` of a `K`-affinoid algebra is continuous: `A` carries the quotient
topology of the Gauss norm, not an arbitrary topology.
Catalogue: nt-def-affinoid-algebra-2. -/
theorem continuous_algebraMap_of_isAffinoidAlgebra {A : Type*} [CommRing A] [Algebra K A]
    [TopologicalSpace A] [IsAffinoidAlgebra K A] : Continuous (algebraMap K A) := by
  obtain ⟨n, φ, hφ⟩ := IsAffinoidAlgebra.exists_isQuotientMap (K := K) (A := A)
  have : (algebraMap K A : K → A) = φ ∘ algebraMap K (tateAlgebra K (Fin n)) :=
    funext fun a => (φ.commutes a).symm
  rw [this]
  exact hφ.continuous.comp (continuous_algebraMap_tateAlgebra _)

/-- The unique point `(0)` of `MaxSpec K`. -/
def botPoint : MaximalSpectrum K :=
  ⟨⊥, Ideal.bot_isMaximal⟩

omit [IsUltrametricDist K] in
/-- On `MaxSpec K`, `|f(x)|` is the absolute value of `K`, and the point lies in `U(a/1)` iff
`|a| ≤ 1`.
Catalogue: nt-def-rational-domain. -/
theorem botPoint_mem_rationalDomain_iff (a : K) :
    botPoint ∈ rationalDomain K ![a] 1 ↔ ‖a‖ ≤ 1 := by
  have key : ∀ b : K, residueNorm K (botPoint : MaximalSpectrum K) b = ‖b‖ := by
    intro b
    let _ := Ideal.Quotient.field (⊥ : Ideal K)
    exact spectralNorm_extends (L := K ⧸ (⊥ : Ideal K)) b
  simp [rationalDomain, key]

omit [IsUltrametricDist K] in
/-- The empty set is a rational domain: `U(1/0) = ∅`, since `|1(x)| = 1 > 0 = |0(x)|`.
Catalogue: nt-def-rational-domain. -/
theorem isRationalDomain_empty (A : Type u) [CommRing A] [Algebra K A] :
    IsRationalDomain K (∅ : Set (MaximalSpectrum A)) := by
  refine ⟨1, ![1], 0, ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span (by simp)
  · ext x
    simp only [Set.mem_empty_iff_false, rationalDomain, Set.mem_ofPred_eq, false_iff, not_forall,
      not_le]
    refine ⟨0, ?_⟩
    let _ := Ideal.Quotient.field x.asIdeal
    have h1 : spectralNorm K (A ⧸ x.asIdeal) (Ideal.Quotient.mk x.asIdeal 1) = 1 := by
      rw [map_one]; exact spectralNorm_one
    have h0 : spectralNorm K (A ⧸ x.asIdeal) (Ideal.Quotient.mk x.asIdeal 0) = 0 := by
      rw [map_zero]; exact spectralNorm_zero
    show spectralNorm K (A ⧸ x.asIdeal) (Ideal.Quotient.mk x.asIdeal 0) <
      spectralNorm K (A ⧸ x.asIdeal) (Ideal.Quotient.mk x.asIdeal (![1] 0))
    rw [h0, Matrix.cons_val_zero, h1]
    exact one_pos

omit [IsUltrametricDist K] in
/-- The whole space is a rational domain: `U(∅/1) = MaxSpec A`. -/
theorem isRationalDomain_univ (A : Type u) [CommRing A] [Algebra K A] :
    IsRationalDomain K (Set.univ : Set (MaximalSpectrum A)) :=
  ⟨0, ![], 1, by rw [Ideal.eq_top_iff_one]; exact Ideal.subset_span (by simp),
    by ext x; simp [rationalDomain]⟩

section Strong

variable {A : Type u} [CommRing A] [Algebra K A]

omit [IsUltrametricDist K] in
/-- `φ⁻¹` is monotone. -/
theorem preimageComap_mono {B : Type*} [CommRing B] (φ : A →+* B) {U V : Set (MaximalSpectrum A)}
    (h : U ⊆ V) : preimageComap φ U ⊆ preimageComap φ V :=
  fun _ ⟨x, hx, e⟩ => ⟨x, h hx, e⟩

/-- `∅` is strongly admissible in `Sp A` (covered by no rational domain): only affinoid `B` with
`MaxSpec B = ∅` map into it, so the landing hypothesis on affinoid maps matters.
Catalogue: nt-def-rigid-analytic-space. -/
theorem isStronglyAdmissibleOpen_empty :
    IsStronglyAdmissibleOpen K (∅ : Set (MaximalSpectrum A)) := by
  refine ⟨∅, fun _ h => absurd h (Set.notMem_empty _), Set.sUnion_empty,
    fun B _ _ _ _ φ hφ => ⟨∅, Set.finite_empty, ?_, fun _ h => absurd h (Set.notMem_empty _)⟩⟩
  rw [Set.sUnion_empty, ← hφ]
  ext y
  simp [preimageComap]

/-- Every rational domain of `Sp A` is strongly admissible (the covering `{U}`, refined on `Sp B`
by `Sp B` itself): the strong G-topology is finer than the weak one.
Catalogue: nt-def-rigid-analytic-space. -/
theorem isStronglyAdmissibleOpen_of_isRationalDomain {U : Set (MaximalSpectrum A)}
    (hU : IsRationalDomain K U) : IsStronglyAdmissibleOpen K U :=
  ⟨{U}, fun V h => (Set.mem_singleton_iff.1 h) ▸ hU, Set.sUnion_singleton U,
    fun B _ _ _ _ φ hφ => ⟨{Set.univ}, Set.finite_singleton _, Set.sUnion_singleton _,
      fun W hW => by
        rw [Set.mem_singleton_iff] at hW
        subst hW
        exact ⟨isRationalDomain_univ B, U, rfl, hφ.symm.le⟩⟩⟩

/-- On a finite `MaxSpec A` whose points pull back to rational domains under every map,
every covering is refinable (refine by the fibres of the points). -/
theorem isAffinoidRefinable_of_finite [Finite (MaximalSpectrum A)] {V : Set (MaximalSpectrum A)}
    {𝒱 : Set (Set (MaximalSpectrum A))} (h : ⋃₀ 𝒱 = V)
    (hpt : ∀ (B : Type u) [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (x : MaximalSpectrum A),
      IsRationalDomain K (preimageComap φ.toRingHom {x})) :
    IsAffinoidRefinable K V 𝒱 := by
  refine ⟨h, fun B _ _ _ _ φ hφ => ⟨(fun x => preimageComap φ.toRingHom {x}) '' V,
    (Set.toFinite V).image _, ?_, ?_⟩⟩
  · refine Set.eq_univ_of_forall fun y => ?_
    have hy : y ∈ preimageComap φ.toRingHom V := by rw [hφ]; trivial
    obtain ⟨x, hx, e⟩ := hy
    exact ⟨_, ⟨x, hx, rfl⟩, x, Set.mem_singleton x, e⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ ⋃₀ 𝒱 := h.symm ▸ hx
    obtain ⟨U', hU', hxU'⟩ := hx'
    exact ⟨hpt B φ x, U', hU', preimageComap_mono _ (Set.singleton_subset_iff.2 hxU')⟩

/-- On a finite `MaxSpec A` all of whose subsets are rational domains, and whose points
pull back to rational domains, every subset is strongly admissible and every covering is. -/
theorem strong_of_finite [Finite (MaximalSpectrum A)]
    (hall : ∀ V : Set (MaximalSpectrum A), IsRationalDomain K V)
    (hpt : ∀ (B : Type u) [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (x : MaximalSpectrum A),
      IsRationalDomain K (preimageComap φ.toRingHom {x})) :
    (∀ V : Set (MaximalSpectrum A), IsStronglyAdmissibleOpen K V) ∧
      ∀ (V : Set (MaximalSpectrum A)) 𝒱, IsStronglyAdmissibleCovering K V 𝒱 ↔ ⋃₀ 𝒱 = V :=
  ⟨fun V => isStronglyAdmissibleOpen_of_isRationalDomain (hall V), fun _ _ =>
    ⟨fun h => h.2.2.1, fun h => ⟨isStronglyAdmissibleOpen_of_isRationalDomain (hall _),
      fun _ _ => isStronglyAdmissibleOpen_of_isRationalDomain (hall _),
      isAffinoidRefinable_of_finite h hpt⟩⟩⟩

end Strong

omit [IsUltrametricDist K] in
/-- The absolute value at a point is that at its image: for `φ : A → B` and `y ∈ MaxSpec B` over
`x ∈ MaxSpec A`, `|φ(f)(y)| = |f(x)|`. -/
theorem residueNorm_comap {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) {x : MaximalSpectrum A} {y : MaximalSpectrum B}
    (h : x.asIdeal = y.asIdeal.comap φ) (f : A) : residueNorm K y (φ f) = residueNorm K x f := by
  let _ := Ideal.Quotient.field x.asIdeal
  let _ := Ideal.Quotient.field y.asIdeal
  let ψ : A ⧸ x.asIdeal →ₐ[K] B ⧸ y.asIdeal := Ideal.quotientMapₐ y.asIdeal φ h.le
  change spectralNorm K _ (ψ (Ideal.Quotient.mk _ f)) = spectralNorm K _ _
  rw [spectralNorm, spectralNorm, minpoly.algHom_eq ψ ψ.toRingHom.injective]

/-- A finite covering of a rational domain by rational domains is admissible in an affinoid space.
Catalogue: nt-def-affinoid-space. -/
theorem AffinoidSpace.isAdmissibleCovering_of_finite {A : Type u} [CommRing A] [Algebra K A]
    (S : AffinoidSpace K A) {U : Set (MaximalSpectrum A)} {𝒰 : Set (Set (MaximalSpectrum A))}
    (hU : IsRationalDomain K U) (hfin : 𝒰.Finite) (h𝒰 : ∀ V ∈ 𝒰, IsRationalDomain K V)
    (h : ⋃₀ 𝒰 = U) : S.gTopology.IsAdmissibleCovering U 𝒰 := by
  refine (S.isAdmissibleCovering_iff U 𝒰).2 ⟨isStronglyAdmissibleOpen_of_isRationalDomain hU,
    fun V hV => isStronglyAdmissibleOpen_of_isRationalDomain (h𝒰 V hV), h, fun B _ _ _ _ φ hφ =>
      ⟨preimageComap φ.toRingHom '' 𝒰, hfin.image _, Set.eq_univ_of_forall fun y => ?_, ?_⟩⟩
  · obtain ⟨x, hx, e⟩ : y ∈ preimageComap φ.toRingHom U := hφ ▸ Set.mem_univ y
    obtain ⟨V, hV, hxV⟩ := h.symm ▸ hx
    exact ⟨_, ⟨V, hV, rfl⟩, x, hxV, e⟩
  · rintro _ ⟨V, hV, rfl⟩
    refine ⟨?_, V, hV, subset_rfl⟩
    obtain ⟨n, f, g, hfg, rfl⟩ := h𝒰 V hV
    refine ⟨n, φ ∘ f, φ g, ?_, Set.ext fun y => ?_⟩
    · rw [Set.range_comp, ← Set.image_insert_eq]
      exact (Ideal.map_span φ _).symm.trans ((congrArg _ hfg).trans (Ideal.map_top φ))
    · obtain ⟨x, -, e⟩ : y ∈ preimageComap φ.toRingHom U := hφ ▸ Set.mem_univ y
      have key : y ∈ rationalDomain K (φ ∘ f) (φ g) ↔ x ∈ rationalDomain K f g :=
        forall_congr' fun i => by
          rw [Function.comp_apply, residueNorm_comap φ e, residueNorm_comap φ e]
      rw [key]
      exact ⟨fun ⟨x', hx', e'⟩ => MaximalSpectrum.ext (e'.trans e.symm) ▸ hx',
        fun hx => ⟨x, hx, e⟩⟩

/-- The covering of an affinoid space by all its rational domains is admissible, although it is
infinite in general.
Catalogue: nt-def-affinoid-space. -/
theorem AffinoidSpace.isAdmissibleCovering_rationalDomains {A : Type u} [CommRing A] [Algebra K A]
    (S : AffinoidSpace K A) :
    S.toGRingedSpace.gTopology.IsAdmissibleCovering (Set.univ : Set (MaximalSpectrum A))
      {U | IsRationalDomain K U} :=
  S.isSaturated.isAdmissibleCovering_of_refinement S.isSaturated.isAdmissibleOpen_univ
    (fun _ hU => (S.isAdmissibleOpen_iff _).2 (isStronglyAdmissibleOpen_of_isRationalDomain hU))
    (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem (isRationalDomain_univ A)))
    (S.gTopology.isAdmissibleCovering_singleton S.isSaturated.isAdmissibleOpen_univ)
    fun _ hV => ⟨_, isRationalDomain_univ A, hV.le⟩

/-- In an affinoid space `∅` and `MaxSpec A` are admissible opens.
Catalogue: nt-def-affinoid-space. -/
theorem AffinoidSpace.isAdmissibleOpen_empty_univ {A : Type u} [CommRing A] [Algebra K A]
    (S : AffinoidSpace K A) :
    S.gTopology.IsAdmissibleOpen ∅ ∧ S.gTopology.IsAdmissibleOpen Set.univ :=
  ⟨S.isSaturated.isAdmissibleOpen_empty, S.isSaturated.isAdmissibleOpen_univ⟩

/-- The sections of an affinoid space over `∅` form the zero ring (the empty covering of `∅` is
admissible, and `𝒪` is a sheaf for it).
Catalogue: nt-def-affinoid-space. -/
theorem AffinoidSpace.subsingleton_sections_empty {A : Type u} [CommRing A] [Algebra K A]
    (S : AffinoidSpace K A) : Subsingleton (S.presheaf.obj (op ∅)) := by
  have hcov : S.gTopology.IsAdmissibleCovering ∅ ∅ :=
    AffinoidSpace.isAdmissibleCovering_of_finite S (isRationalDomain_empty A) Set.finite_empty
      (by simp) Set.sUnion_empty
  have h := S.isSheafFor hcov
  let x : Presieve.FamilyOfElements (S.presheaf ⋙ forget _)
      (fun V (_ : V ⟶ (∅ : Set (MaximalSpectrum A))) => V ∈ (∅ : Set (Set (MaximalSpectrum A)))) :=
    fun _ _ hV => by simp at hV
  have hx : x.Compatible := by
    intro _ _ _ _ _ _ _ h₁
    simp at h₁
  obtain ⟨u, -, hu⟩ := h x hx
  have hamalg : ∀ t, x.IsAmalgamation t := by
    intro _ _ _ hV
    simp at hV
  exact ⟨fun s t => (hu s (hamalg s)).trans (hu t (hamalg t)).symm⟩

/-- An affinoid space `Sp A`, `A` affinoid, is a rigid-analytic space: `{Sp A}` is an admissible
covering, with the identity as chart.
Catalogue: nt-def-rigid-analytic-space. -/
theorem AffinoidSpace.isRigidAnalytic {A : Type u} [CommRing A] [Algebra K A]
    (hA : ∃ _ : TopologicalSpace A, IsAffinoidAlgebra K A) (S : AffinoidSpace K A) :
    S.toGRingedSpace.IsRigidAnalytic := by
  refine ⟨S.isSaturated, {Set.univ},
    S.gTopology.isAdmissibleCovering_singleton S.isSaturated.isAdmissibleOpen_univ, ?_⟩
  rintro _ rfl
  refine ⟨CommAlgCat.of K A, hA, S, id, Function.injective_id, Set.range_id,
    fun V => (S.isAdmissibleOpen_iff V).symm.trans
      (iff_of_eq (congrArg _ (Set.image_id V).symm)), fun V 𝒱 => ?_,
    ⟨{ app := fun W => 𝟙 _
       naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm },
      fun W _ => IsIso.id _⟩⟩
  have h2 : Set.image id '' 𝒱 = 𝒱 := by ext W; simp only [id_eq, Set.image_id']
  exact (S.isAdmissibleCovering_iff V 𝒱).symm.trans
    (iff_of_eq (congrArg₂ S.gTopology.IsAdmissibleCovering (Set.image_id V).symm h2.symm))

/-- The underlying set of a rigid-analytic space is an admissible open ((G0)).
Catalogue: nt-def-rigid-analytic-space. -/
theorem GRingedSpace.IsRigidAnalytic.isAdmissibleOpen_univ {X : GRingedSpace K}
    (hX : X.IsRigidAnalytic) : X.gTopology.IsAdmissibleOpen Set.univ :=
  hX.1.isAdmissibleOpen_univ

/-- The chart domains of a rigid-analytic space form an admissible covering of it, not merely a
set-theoretic one; each is the injective image of `MaxSpec A` for an affinoid `A`.
Catalogue: nt-def-rigid-analytic-space. -/
theorem GRingedSpace.IsRigidAnalytic.exists_isAdmissibleCovering {X : GRingedSpace K}
    (hX : X.IsRigidAnalytic) : ∃ 𝒰 : Set (Set X.carrier),
      X.gTopology.IsAdmissibleCovering Set.univ 𝒰 ∧ ∀ U ∈ 𝒰, ∃ (A : CommAlgCat.{u} K)
        (f : MaximalSpectrum A → X.carrier), Function.Injective f ∧ Set.range f = U ∧
          ∃ _ : TopologicalSpace A, IsAffinoidAlgebra K A := by
  obtain ⟨-, 𝒰, h𝒰, hch⟩ := hX
  refine ⟨𝒰, h𝒰, fun U hU => ?_⟩
  obtain ⟨A, hA, -, f, hf, hr, -⟩ := hch U hU
  exact ⟨A, f, hf, hr, hA⟩

section StronglyNoetherian

variable {k R : Type*} [Field k] [TopologicalSpace k] [IsNonarchimedeanField k] [CommRing R]
  [Algebra k R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]

/-- A nonzero ring with the discrete topology is not a Tate `k`-algebra, hence not strongly
noetherian: a topologically nilpotent unit of it would be nilpotent.
Catalogue: nt-def-strongly-noetherian-ring. -/
theorem not_isStronglyNoetherianTateAlgebra_of_discrete [Nontrivial R] [DiscreteTopology R] :
    ¬ IsStronglyNoetherianTateAlgebra k R := by
  intro h
  obtain ⟨ϖ, hu, hϖ⟩ := h.isTateRing.exists_isPseudoUniformizer
  have hϖ' : Tendsto (fun n : ℕ => ϖ ^ n) atTop (𝓝 0) := hϖ
  rw [nhds_discrete] at hϖ'
  obtain ⟨n, hn⟩ := (tendsto_pure.1 hϖ').exists
  exact (hu.pow n).ne_zero hn

/-- The case `n = 0`: a strongly noetherian Tate `k`-algebra has noetherian completion `R̂` (the
noetherian clause is about `R̂⟨T⟩`, not `R⟨T⟩`).
Catalogue: nt-def-strongly-noetherian-ring. -/
theorem IsStronglyNoetherianTateAlgebra.isNoetherianRing_completion
    [h : IsStronglyNoetherianTateAlgebra k R] : IsNoetherianRing (UniformSpace.Completion R) := by
  obtain ⟨S, hS, hN⟩ :=
    h.isStronglyNoetherianTateRing_completion.exists_isNoetherianRing_restricted 0
  have hC : ∀ r, (C r : MvPowerSeries (Fin 0) (UniformSpace.Completion R)) ∈ S := by
    intro r
    have : (C r : MvPowerSeries (Fin 0) (UniformSpace.Completion R)) ∈ (S : Set _) := by
      rw [hS]
      show Tendsto _ cofinite _
      rw [Filter.cofinite_eq_bot]
      exact tendsto_bot
    exact this
  exact isNoetherianRing_of_surjective S _ (constantCoeff.comp S.subtype) fun r =>
    ⟨⟨C r, hC r⟩, by simp⟩

/-- A zero topological ring is a strongly noetherian Tate ring. -/
theorem isStronglyNoetherianTateRing_of_subsingleton {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [Subsingleton A] : IsStronglyNoetherianTateRing A where
  exists_isRingOfDefinition := ⟨⊤, isOpen_univ, ⊥, Submodule.fg_bot, Subsingleton.elim _ _⟩
  exists_isPseudoUniformizer := ⟨0, isUnit_of_subsingleton 0,
    tendsto_nhds_of_eventually_eq (Eventually.of_forall fun _ => Subsingleton.elim _ _)⟩
  exists_isNoetherianRing_restricted n := by
    have : Subsingleton (MvPowerSeries (Fin n) A) :=
      ⟨fun f g => MvPowerSeries.ext fun _ => Subsingleton.elim _ _⟩
    refine ⟨⊤, ?_, inferInstance⟩
    ext f
    simp only [Subring.coe_top, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun _ => Subsingleton.elim _ _)

/-- The zero ring is a strongly noetherian Tate `k`-algebra (the degenerate case).
Catalogue: nt-def-strongly-noetherian-ring. -/
theorem isStronglyNoetherianTateAlgebra_of_subsingleton [Subsingleton R] :
    IsStronglyNoetherianTateAlgebra k R := by
  have : Subsingleton (UniformSpace.Completion R) := ⟨fun x y => by
    have hz : ∀ z : UniformSpace.Completion R, z = ((0 : R) : UniformSpace.Completion R) :=
      fun z => UniformSpace.Completion.induction_on z (isClosed_eq continuous_id continuous_const)
        fun a => by rw [Subsingleton.elim a 0]
    rw [hz x, hz y]⟩
  exact ⟨(isStronglyNoetherianTateRing_of_subsingleton (A := R)).toIsTateRing,
    continuous_of_const fun _ _ => Subsingleton.elim _ _,
    isStronglyNoetherianTateRing_of_subsingleton⟩

end StronglyNoetherian

/-- The identity of an affinoid `k`-algebra `(R, R⁺)` is finite étale (uses that `R⁺` is
integrally closed in `R`).
Catalogue: nt-def-finite-tale-morphism. -/
theorem isFiniteEtale_id {k R : Type*} [Field k] [TopologicalSpace k] [IsNonarchimedeanField k]
    [CommRing R] [TopologicalSpace R] [Algebra k R] (P : AffinoidAlgebra k R) :
    P.IsFiniteEtale P (AlgHom.id k R) where
  continuous := continuous_id
  finite := RingHom.Finite.id R
  etale := (RingHom.etale_algebraMap (R := R) (S := R)).2 inferInstance
  exists_isQuotientMap := ⟨1, fun _ => 1, by
    have : (fun r : Fin 1 → R => ∑ i, (AlgHom.id k R) (r i) * (fun _ : Fin 1 => (1 : R)) i) =
        fun r => r 0 := by
      funext r; simp
    rw [this]
    exact Topology.IsQuotientMap.of_inverse (continuous_pi fun _ => continuous_id)
      (continuous_apply 0) fun _ => rfl⟩
  mem_plus_iff s := by
    have hg : (AlgHom.id k R).toRingHom.comp P.plus.subtype = algebraMap P.plus R :=
      RingHom.ext fun _ => rfl
    rw [hg]
    have := P.isRingOfIntegralElements.2.1
    constructor
    · intro hs
      exact isIntegral_algebraMap (x := (⟨s, hs⟩ : P.plus))
    · intro hs
      obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hs
      exact y.2

/-- A finite étale morphism `(R, R⁺) → (S, S⁺)` maps `R⁺` into `S⁺`.
Catalogue: nt-def-finite-tale-morphism. -/
theorem AffinoidAlgebra.IsFiniteEtale.map_mem_plus {k R S : Type*} [Field k] [TopologicalSpace k]
    [IsNonarchimedeanField k] [CommRing R] [TopologicalSpace R] [Algebra k R] [CommRing S]
    [TopologicalSpace S] [Algebra k S] {P : AffinoidAlgebra k R} {Q : AffinoidAlgebra k S}
    {f : R →ₐ[k] S} (hf : P.IsFiniteEtale Q f) {r : R}
    (hr : r ∈ P.plus) : f r ∈ Q.plus :=
  (hf.mem_plus_iff (f r)).2
    (RingHom.isIntegralElem_map (f.toRingHom.comp P.plus.subtype) (x := ⟨r, hr⟩))

/-- Refining each member `V` of a covering of `U` by a covering of `V` covers `U`. -/
theorem sUnion_biUnion_eq {X : Type*} {U : Set X} {𝒰 : Set (Set X)} (𝒱 : Set X → Set (Set X))
    (h : ⋃₀ 𝒰 = U) (h𝒱 : ∀ V ∈ 𝒰, ⋃₀ 𝒱 V = V) : ⋃₀ (⋃ V ∈ 𝒰, 𝒱 V) = U := by
  rw [← h]
  ext x
  simp only [Set.mem_sUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨W, ⟨V, hV, hW⟩, hx⟩
    refine ⟨V, hV, ?_⟩
    rw [← h𝒱 V hV]
    exact ⟨W, hW, hx⟩
  · rintro ⟨V, hV, hx⟩
    rw [← h𝒱 V hV] at hx
    obtain ⟨W, hW, hx⟩ := hx
    exact ⟨W, ⟨V, hV, hW⟩, hx⟩

/-- A covering of `U` restricts to a covering of `V ⊆ U`. -/
theorem sUnion_image_inter_eq {X : Type*} {U V : Set X} {𝒰 : Set (Set X)} (h : ⋃₀ 𝒰 = U)
    (hVU : V ⊆ U) : ⋃₀ ((V ∩ ·) '' 𝒰) = V := by
  rw [Set.sUnion_image, ← Set.inter_iUnion₂, ← Set.sUnion_eq_biUnion, h, Set.inter_eq_left.2 hVU]

/-- The canonical G-topology of a topological space `X` (Bosch–Güntzer–Remmert 9.1.1): the
admissible opens are the open sets, the admissible coverings all coverings of an open set by open
sets. -/
def gTopologyOfTopologicalSpace (X : Type u) [TopologicalSpace X] : GTopology X where
  IsAdmissibleOpen := IsOpen
  IsAdmissibleCovering U 𝒰 := IsOpen U ∧ (∀ V ∈ 𝒰, IsOpen V) ∧ ⋃₀ 𝒰 = U
  isAdmissibleOpen_inter := IsOpen.inter
  isAdmissibleOpen_of_isAdmissibleCovering h := ⟨h.1, h.2.1⟩
  sUnion_eq h := h.2.2
  isAdmissibleCovering_singleton h := ⟨h, fun _ hV => hV ▸ h, Set.sUnion_singleton _⟩
  isAdmissibleCovering_trans 𝒱 h h𝒱 := by
    refine ⟨h.1, fun W hW => ?_, sUnion_biUnion_eq 𝒱 h.2.2 fun V hV => (h𝒱 V hV).2.2⟩
    simp only [Set.mem_iUnion] at hW
    obtain ⟨V, hV, hW⟩ := hW
    exact (h𝒱 V hV).2.1 W hW
  isAdmissibleCovering_inter h hV hVU := by
    refine ⟨hV, ?_, sUnion_image_inter_eq h.2.2 hVU⟩
    rintro _ ⟨W, hW, rfl⟩
    exact hV.inter (h.2.1 W hW)

variable (K) in
/-- The presheaf `U ↦ C(U, K)` of continuous `K`-valued functions on the subsets of `X`, with
restriction the precomposition with the inclusions. -/
def continuousPresheaf (X : Type u) [TopologicalSpace X] : (Set X)ᵒᵖ ⥤ CommAlgCat.{u} K where
  obj U := CommAlgCat.of K C(U.unop, K)
  map i := CommAlgCat.ofHom
    (ContinuousMap.compRightAlgHom K K ⟨Set.inclusion i.unop.le, continuous_inclusion _⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

omit [IsUltrametricDist K] in
/-- Continuous functions glue: `U ↦ C(U, K)` is a sheaf for every covering of `U` by open sets. -/
theorem continuousPresheaf_isSheafFor {X : Type u} [TopologicalSpace X] {U : Set X}
    {𝒰 : Set (Set X)} (h𝒰 : ∀ V ∈ 𝒰, IsOpen V) (hU : ⋃₀ 𝒰 = U) :
    Presieve.IsSheafFor (continuousPresheaf K X ⋙ forget _) fun V (_ : V ⟶ U) => V ∈ 𝒰 := by
  intro x hx
  have hle : ∀ V ∈ 𝒰, V ≤ U := fun V hV => hU ▸ Set.subset_sUnion_of_mem hV
  let F : ∀ i : 𝒰, C(i.1, K) := fun i => x (homOfLE (hle i.1 i.2)) i.2
  let S : 𝒰 → Set U := fun i => Subtype.val ⁻¹' i.1
  let φ : ∀ i : 𝒰, C(S i, K) := fun i =>
    (F i).comp (ContinuousMap.mk (fun y : S i => (⟨y.1.1, y.2⟩ : i.1)) (by fun_prop))
  have hφ : ∀ (i j : 𝒰) (y : U) (hi : y ∈ S i) (hj : y ∈ S j), φ i ⟨y, hi⟩ = φ j ⟨y, hj⟩ := by
    intro i j y hi hj
    have h := hx (homOfLE (Set.singleton_subset_iff.2 hi)) (homOfLE (Set.singleton_subset_iff.2 hj))
      (f₁ := homOfLE (hle _ i.2)) (f₂ := homOfLE (hle _ j.2)) i.2 j.2 (Subsingleton.elim _ _)
    exact congrArg (fun g : C(({y.1} : Set X), K) => g ⟨y.1, rfl⟩) h
  have hS : ∀ y : U, ∃ i, S i ∈ 𝓝 y := by
    intro y
    have hy : y.1 ∈ ⋃₀ 𝒰 := hU.symm ▸ y.2
    obtain ⟨V, hV, hyV⟩ := hy
    exact ⟨⟨V, hV⟩, ((h𝒰 V hV).preimage continuous_subtype_val).mem_nhds hyV⟩
  have hval : ∀ (V : Set X) (hV : V ∈ 𝒰) (z : X) (hz : z ∈ V),
      ContinuousMap.liftCover S φ hφ hS ⟨z, hle V hV hz⟩ = F ⟨V, hV⟩ ⟨z, hz⟩ :=
    fun V hV z hz => ContinuousMap.liftCover_coe (i := (⟨V, hV⟩ : 𝒰))
      (⟨⟨z, hle V hV hz⟩, hz⟩ : S ⟨V, hV⟩)
  refine ⟨ContinuousMap.liftCover S φ hφ hS, fun V f hV => ?_, fun t ht => ?_⟩
  · rw [Subsingleton.elim f (homOfLE (hle V hV))]
    exact ContinuousMap.ext fun z => hval V hV z.1 z.2
  · refine ContinuousMap.ext fun y => ?_
    have hy : y.1 ∈ ⋃₀ 𝒰 := hU.symm ▸ y.2
    obtain ⟨V, hV, hyV⟩ := hy
    have h := congrArg (fun g : C(V, K) => g ⟨y.1, hyV⟩) (ht (homOfLE (hle V hV)) hV)
    exact h.trans (hval V hV y.1 hyV).symm

variable (K) in
/-- The G-ringed `K`-space of continuous `K`-valued functions on a topological space `X`, for its
canonical G-topology. -/
def continuousGRingedSpace (X : Type u) [TopologicalSpace X] : GRingedSpace K where
  carrier := X
  gTopology := gTopologyOfTopologicalSpace X
  presheaf := continuousPresheaf K X
  isSheafFor h := continuousPresheaf_isSheafFor h.2.1 h.2.2

/-- The canonical G-topology of a topological space satisfies (G0)–(G2).
Catalogue: nt-def-rigid-analytic-space. -/
theorem isSaturated_gTopologyOfTopologicalSpace (X : Type u) [TopologicalSpace X] :
    (gTopologyOfTopologicalSpace X).IsSaturated where
  isAdmissibleOpen_empty := isOpen_empty
  isAdmissibleOpen_univ := isOpen_univ
  isAdmissibleOpen_of_inter {U V 𝒰} h hVU hV := by
    have hV' : V = ⋃₀ ((V ∩ ·) '' 𝒰) := (sUnion_image_inter_eq h.2.2 hVU).symm
    rw [hV']
    exact isOpen_sUnion (by rintro _ ⟨W, hW, rfl⟩; exact hV W hW)
  isAdmissibleCovering_of_refinement hU h𝒰 hun _ _ := ⟨hU, h𝒰, hun⟩

/-- If every subset is open, every covering is admissible. -/
theorem isAdmissibleCovering_iff_of_isOpen {X : Type u} [TopologicalSpace X]
    (h : ∀ U : Set X, IsOpen U) (U : Set X) (𝒰 : Set (Set X)) :
    (gTopologyOfTopologicalSpace X).IsAdmissibleCovering U 𝒰 ↔ ⋃₀ 𝒰 = U :=
  ⟨fun hU => hU.2.2, fun hU => ⟨h _, fun _ _ => h _, hU⟩⟩

omit [IsUltrametricDist K] in
/-- Two proper ideals of a field coincide (both are `0`). -/
theorem ideal_eq_of_ne_top {I J : Ideal K} (hI : I ≠ ⊤) (hJ : J ≠ ⊤) : I = J :=
  ((Ideal.eq_bot_or_top I).resolve_right hI).trans ((Ideal.eq_bot_or_top J).resolve_right hJ).symm

omit [IsUltrametricDist K] in
/-- `MaxSpec K` is a point. -/
theorem subsingleton_maximalSpectrum_field : Subsingleton (MaximalSpectrum K) :=
  ⟨fun x y => MaximalSpectrum.ext (ideal_eq_of_ne_top x.isMaximal.ne_top y.isMaximal.ne_top)⟩

omit [IsUltrametricDist K] in
/-- A subset of `MaxSpec K` is `∅` or everything. -/
theorem eq_empty_or_univ_field (U : Set (MaximalSpectrum K)) : U = ∅ ∨ U = Set.univ := by
  have := subsingleton_maximalSpectrum_field (K := K)
  rcases U.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)

omit [IsUltrametricDist K] in
/-- Every subset of `MaxSpec K` is a rational domain. -/
theorem isRationalDomain_field (U : Set (MaximalSpectrum K)) : IsRationalDomain K U := by
  rcases eq_empty_or_univ_field U with rfl | rfl
  · exact isRationalDomain_empty K
  · exact isRationalDomain_univ K

omit [IsUltrametricDist K] in
/-- Every subset of `MaxSpec K` is open. -/
theorem isOpen_field (U : Set (MaximalSpectrum K)) : IsOpen U := by
  rcases eq_empty_or_univ_field U with rfl | rfl
  · exact isOpen_empty
  · exact isOpen_univ

omit [IsUltrametricDist K] in
/-- Every maximal ideal of `B` lies over the point of `MaxSpec K`. -/
theorem preimageComap_singleton_field {B : Type u} [CommRing B] [Algebra K B] (φ : K →ₐ[K] B)
    (x : MaximalSpectrum K) : preimageComap φ.toRingHom {x} = Set.univ :=
  Set.eq_univ_of_forall fun y => ⟨x, Set.mem_singleton x,
    ideal_eq_of_ne_top x.isMaximal.ne_top (Ideal.comap_ne_top _ y.isMaximal.ne_top)⟩

/-- Every subset of `MaxSpec K` is strongly admissible, and so is every covering. -/
theorem strong_field : (∀ V : Set (MaximalSpectrum K), IsStronglyAdmissibleOpen K V) ∧
    ∀ (V : Set (MaximalSpectrum K)) 𝒱, IsStronglyAdmissibleCovering K V 𝒱 ↔ ⋃₀ 𝒱 = V := by
  have := subsingleton_maximalSpectrum_field (K := K)
  exact strong_of_finite isRationalDomain_field fun B _ _ φ x => by
    rw [preimageComap_singleton_field]; exact isRationalDomain_univ B

omit [IsUltrametricDist K] in
/-- `K → C(U, K)` is onto for `U ⊆ MaxSpec K` (a function on at most a point). -/
theorem algebraMap_surjective_field (U : Set (MaximalSpectrum K)) :
    Function.Surjective (algebraMap K C(U, K)) := by
  have := subsingleton_maximalSpectrum_field (K := K)
  intro f
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, ContinuousMap.ext fun y => y.2.elim⟩
  · exact ⟨f ⟨x, hx⟩, ContinuousMap.ext fun y => by rw [Subsingleton.elim y ⟨x, hx⟩]; rfl⟩

omit [IsUltrametricDist K] in
/-- `K → C(U, K)` is injective for `U ⊆ MaxSpec K` nonempty. -/
theorem algebraMap_injective_field {U : Set (MaximalSpectrum K)} (hU : U.Nonempty) :
    Function.Injective (algebraMap K C(U, K)) := by
  have : Nonempty U := hU.to_subtype
  exact (algebraMap K C(U, K)).injective

variable (K) in
/-- The constant coefficient `K⟨T_σ⟩ → K`. -/
def tateConstantCoeff (σ : Type*) : tateAlgebra K σ →ₐ[K] K :=
  { (MvPowerSeries.constantCoeff (σ := σ) (R := K)).comp
      (tateAlgebra K σ).val.toRingHom with
    commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }

/-- For `σ` empty, `K⟨⟩ = K`: the constant coefficient `K⟨⟩ → K` is a bijection, continuous for
the Gauss norm, with continuous inverse the structure map `K → K⟨⟩`.
Catalogue: nt-def-tate-algebra-2. -/
theorem tateConstantCoeff_bijective_of_isEmpty (σ : Type*) [IsEmpty σ] :
    Function.Bijective (tateConstantCoeff K σ) ∧ Continuous (tateConstantCoeff K σ) ∧
      Continuous (algebraMap K (tateAlgebra K σ)) := by
  have hm : ∀ m : σ →₀ ℕ, m = 0 := fun m => Subsingleton.elim m 0
  refine ⟨⟨fun f g h => Subtype.ext (MvPowerSeries.ext fun m => ?_),
    fun r => ⟨algebraMap K _ r, (tateConstantCoeff K σ).commutes r⟩⟩, ?_,
    continuous_algebraMap_tateAlgebra σ⟩
  · rw [hm m, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    exact h
  · have : (tateConstantCoeff K σ : tateAlgebra K σ → K) = (Function.eval 0 ∘ UniformFun.toFun) ∘
        fun f : tateAlgebra K σ => UniformFun.ofFun fun m => coeff m (f : MvPowerSeries σ K) := by
      funext f
      exact (coeff_zero_eq_constantCoeff_apply _).symm
    rw [this]
    exact (UniformFun.uniformContinuous_eval _ 0).continuous.comp continuous_induced_dom

/-- `K` with its norm topology is `K`-affinoid (`n = 0`, `K⟨⟩ = K`).
Catalogue: nt-def-affinoid-algebra-2. -/
theorem isAffinoidAlgebra_self : IsAffinoidAlgebra K K :=
  ⟨⟨0, tateConstantCoeff K (Fin 0), Topology.IsQuotientMap.of_inverse
    (continuous_algebraMap_tateAlgebra _) (tateConstantCoeff_bijective_of_isEmpty (Fin 0)).2.1
    fun r => (tateConstantCoeff K (Fin 0)).commutes r⟩⟩

/-- A `K`-algebra hom to the zero ring. -/
def algHomToSubsingleton (A B : Type*) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Subsingleton B] : A →ₐ[K] B where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _
  commutes' _ := Subsingleton.elim _ _

/-- The zero ring is `K`-affinoid: the quotient of `K⟨T₁, …, T₀⟩ = K` by the unit ideal (`n = 0`).
Catalogue: nt-def-affinoid-algebra-2. -/
theorem isAffinoidAlgebra_punit : IsAffinoidAlgebra K PUnit.{u + 1} :=
  ⟨⟨0, algHomToSubsingleton _ _, IsOpenMap.isQuotientMap (fun _ _ => isOpen_discrete _)
    continuous_const fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

omit [IsUltrametricDist K] in
/-- A ring without maximal ideals is the zero ring. -/
theorem subsingleton_of_isEmpty_maximalSpectrum (B : Type*) [CommRing B]
    (h : IsEmpty (MaximalSpectrum B)) : Subsingleton B := by
  by_contra hB
  rw [not_subsingleton_iff_nontrivial] at hB
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  exact h.false ⟨M, hM⟩

/-- The universal property of `Sp K` on `U ⊆ MaxSpec K`, for `𝒪(U) = C(U, K)`. -/
theorem point_isUniversal (U : Set (MaximalSpectrum K)) (ι : K →ₐ[K] C(U, K)) :
    (∃ t : TopologicalSpace C(U, K), @IsAffinoidAlgebra K _ _ C(U, K) _ _ t) ∧
    (∀ y : MaximalSpectrum C(U, K), ∃ x ∈ U, x.asIdeal = y.asIdeal.comap ι) ∧
    ∀ (B : Type u) [CommRing B] [Algebra K B] [TopologicalSpace B] [IsAffinoidAlgebra K B]
      (φ : K →ₐ[K] B), (∀ y : MaximalSpectrum B, ∃ x ∈ U, x.asIdeal = y.asIdeal.comap φ) →
        ∃! ψ : C(U, K) →ₐ[K] B, ψ.comp ι = φ := by
  have hι : ∀ r, ι r = algebraMap K C(U, K) r := fun r => ι.commutes r
  have hsurj : Function.Surjective ι := fun f => by
    obtain ⟨r, hr⟩ := algebraMap_surjective_field U f
    exact ⟨r, (hι r).trans hr⟩
  refine ⟨?_, fun y => ?_, fun B _ _ _ _ φ hφ => ?_⟩
  · let φ₀ := (Algebra.ofId K C(U, K)).comp (tateConstantCoeff K (Fin 0))
    have h₀ : Function.Surjective φ₀ := fun f => by
      obtain ⟨r, rfl⟩ := algebraMap_surjective_field U f
      exact ⟨algebraMap K _ r, by simp [φ₀]⟩
    let t : TopologicalSpace C(U, K) := TopologicalSpace.coinduced φ₀ inferInstance
    exact ⟨t, @IsAffinoidAlgebra.mk K _ _ C(U, K) _ _ t
      ⟨0, φ₀, @Topology.IsQuotientMap.mk _ _ _ t φ₀ (@Topology.IsCoinducing.mk _ _ _ t φ₀ rfl) h₀⟩⟩
  · have hU : U.Nonempty := by
      by_contra hU
      rw [Set.not_nonempty_iff_eq_empty] at hU
      subst hU
      apply y.isMaximal.ne_top
      rw [Ideal.eq_top_iff_one, Subsingleton.elim (1 : C((∅ : Set (MaximalSpectrum K)), K)) 0]
      exact y.asIdeal.zero_mem
    obtain ⟨x, hx⟩ := hU
    exact ⟨x, hx, ideal_eq_of_ne_top x.isMaximal.ne_top (Ideal.comap_ne_top _ y.isMaximal.ne_top)⟩
  · have huniq : ∀ ψ₁ ψ₂ : C(U, K) →ₐ[K] B, ψ₁.comp ι = φ → ψ₂.comp ι = φ → ψ₁ = ψ₂ :=
      fun ψ₁ ψ₂ h₁ h₂ => AlgHom.ext fun z => by
        obtain ⟨r, rfl⟩ := hsurj z
        exact (AlgHom.congr_fun h₁ r).trans (AlgHom.congr_fun h₂ r).symm
    rcases U.eq_empty_or_nonempty with rfl | hU
    · have : IsEmpty (MaximalSpectrum B) := ⟨fun y => by obtain ⟨_, h, -⟩ := hφ y; exact h⟩
      have := subsingleton_of_isEmpty_maximalSpectrum B inferInstance
      exact ⟨algHomToSubsingleton _ _, AlgHom.ext fun _ => Subsingleton.elim _ _,
        fun ψ hψ => huniq _ _ hψ (AlgHom.ext fun _ => Subsingleton.elim _ _)⟩
    · have hinj : Function.Injective ι := fun r s h => by
        rw [hι, hι] at h
        exact algebraMap_injective_field hU h
      let e := AlgEquiv.ofBijective ι ⟨hinj, hsurj⟩
      have he : (φ.comp e.symm.toAlgHom).comp ι = φ := AlgHom.ext fun r => by
        simp only [AlgHom.comp_apply]
        exact congrArg φ (e.symm_apply_apply r)
      exact ⟨φ.comp e.symm.toAlgHom, he, fun ψ hψ => huniq _ _ hψ he⟩

variable (K) in
/-- The global sections `K ≅ C(MaxSpec K, K)` of `Sp K`. -/
def pointGlobalSections : K ≃ₐ[K] C((Set.univ : Set (MaximalSpectrum K)), K) :=
  AlgEquiv.ofBijective (Algebra.ofId K _)
    ⟨algebraMap_injective_field ⟨botPoint, trivial⟩, algebraMap_surjective_field _⟩

variable (K) in
/-- The affinoid point `Sp K`: `MaxSpec K` with its two subsets `∅` and the point, and
`𝒪(U) = C(U, K)` (`𝒪(∅) = 0`, `𝒪(Sp K) = K`). -/
def pointAffinoidSpace : AffinoidSpace K K where
  gTopology := gTopologyOfTopologicalSpace (MaximalSpectrum K)
  isSaturated := isSaturated_gTopologyOfTopologicalSpace _
  isAdmissibleOpen_iff U := iff_of_true (isOpen_field U) (strong_field.1 U)
  isAdmissibleCovering_iff U 𝒰 :=
    (isAdmissibleCovering_iff_of_isOpen isOpen_field U 𝒰).trans (strong_field.2 U 𝒰).symm
  presheaf := continuousPresheaf K (MaximalSpectrum K)
  isSheafFor h := continuousPresheaf_isSheafFor (fun V _ => isOpen_field V) h.2.2
  globalSections := pointGlobalSections K
  isUniversal U _ := point_isUniversal U _

/-- The affinoid point `Sp K` (`K` with its norm topology) is a rigid-analytic space.
Catalogue: nt-def-rigid-analytic-space. -/
theorem pointAffinoidSpace_isRigidAnalytic :
    (pointAffinoidSpace K).toGRingedSpace.IsRigidAnalytic :=
  AffinoidSpace.isRigidAnalytic ⟨inferInstance, isAffinoidAlgebra_self⟩ _

section Normed

variable {A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

omit [NormOneClass A] [IsUltrametricDist A] in
/-- In a seminormed ring, a set of elements of norm `≤ 1` is bounded. -/
theorem isBounded_of_norm_le_one_normed {S : Set A} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) :
    TopologicalRing.IsBounded S := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun v hv s hs => hball ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  calc ‖v * s‖ ≤ ‖v‖ * ‖s‖ := norm_mul_le v s
    _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hS s hs) (norm_nonneg v)
    _ < ε := by rwa [mul_one]

variable (A) in
/-- The closed unit ball `{‖x‖ ≤ 1}` as a subring. -/
def unitBall : Subring A where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := (norm_mul_le a b).trans (mul_le_one₀ ha (norm_nonneg _) hb)
  one_mem' := norm_one.le
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

/-- The unit ball is open. -/
theorem isOpen_unitBall : IsOpen (unitBall A : Set A) := by
  show IsOpen {x : A | ‖x‖ ≤ 1}
  simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
    IsUltrametricDist.isOpen_closedBall (0 : A) one_ne_zero

/-- Elements of the unit ball are power-bounded. -/
theorem unitBall_subset_powerBounded : (unitBall A : Set A) ⊆ powerBounded A := by
  intro x hx
  apply isBounded_of_norm_le_one_normed
  rintro _ ⟨n, rfl⟩
  exact (norm_pow_le x n).trans (pow_le_one₀ (norm_nonneg x) hx)

omit [NormOneClass A] [IsUltrametricDist A] in
/-- `‖ϖⁿ x‖ = rⁿ ‖x‖`. -/
theorem norm_pow_mul_of_scale {ϖ : A} {r : ℝ} (hϖ : ∀ x, ‖ϖ * x‖ = r * ‖x‖) (n : ℕ) (x : A) :
    ‖ϖ ^ n * x‖ = r ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, hϖ, ih, pow_succ', mul_assoc]

/-- `(ϖ)ⁿ` in the unit ball is the closed ball of radius `rⁿ`. -/
theorem mem_span_pow_iff {ϖ u : A} (hu : ϖ * u = 1) {r : ℝ} (hr : 0 < r)
    (hϖ : ∀ x, ‖ϖ * x‖ = r * ‖x‖) (hϖ1 : ϖ ∈ unitBall A) (n : ℕ) (x : unitBall A) :
    x ∈ Ideal.span {(⟨ϖ, hϖ1⟩ : unitBall A)} ^ n ↔ ‖(x : A)‖ ≤ r ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subring.coe_mul, Subring.coe_pow, mul_comm, norm_pow_mul_of_scale hϖ]
    exact mul_le_of_le_one_right (pow_nonneg hr.le n) a.2
  · intro hx
    have hx' : (x : A) = ϖ ^ n * (u ^ n * x) := by
      rw [← mul_assoc, ← mul_pow, hu, one_pow, one_mul]
    have hb : ‖u ^ n * (x : A)‖ ≤ 1 := by
      have h := norm_pow_mul_of_scale hϖ n (u ^ n * x)
      rw [← hx'] at h
      rw [h] at hx
      exact (mul_le_iff_le_one_right (pow_pos hr n)).1 hx
    refine ⟨⟨u ^ n * x, hb⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_pow, mul_comm]
    exact hx'.symm

/-- The unit ball is a ring of definition, with ideal of definition `(ϖ)`. -/
theorem unitBall_isRingOfDefinition {ϖ u : A} (hu : ϖ * u = 1) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (hϖ : ∀ x, ‖ϖ * x‖ = r * ‖x‖) : (unitBall A).IsRingOfDefinition := by
  have hϖ1 : ϖ ∈ unitBall A := by
    have h := hϖ 1
    rw [mul_one, norm_one, mul_one] at h
    exact h.trans_le hr1.le
  refine ⟨isOpen_unitBall, Ideal.span {⟨ϖ, hϖ1⟩}, Submodule.fg_span_singleton _,
    isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩⟩
  · have hset : ((Ideal.span {(⟨ϖ, hϖ1⟩ : unitBall A)} ^ n : Ideal (unitBall A)) :
        Set (unitBall A)) = Subtype.val ⁻¹' Metric.closedBall (0 : A) (r ^ n) := by
      ext x
      rw [SetLike.mem_coe, mem_span_pow_iff hu hr hϖ hϖ1, Set.mem_preimage,
        mem_closedBall_zero_iff]
    rw [hset]
    exact (IsUltrametricDist.isOpen_closedBall _ (pow_ne_zero n hr.ne')).preimage
      continuous_subtype_val
  · obtain ⟨t, ht, hts⟩ := (mem_nhds_induced Subtype.val _ s).mp hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr1
    refine ⟨n, fun x hx => hts (hball ?_)⟩
    show dist (x : A) 0 < ε
    rw [dist_zero_right]
    exact ((mem_span_pow_iff hu hr hϖ hϖ1 n x).mp hx).trans_lt hn

/-- The Huber pair `(A, A_{≤1})` when the unit ball is integrally closed in `A`. -/
def unitBallHuberPair {ϖ u : A} (hu : ϖ * u = 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hϖ : ∀ x, ‖ϖ * x‖ = r * ‖x‖) (hint : IsIntegrallyClosedIn (unitBall A) A) : HuberPair A where
  isHuberRing :=
    { toIsTopologicalRing := inferInstance
      exists_isRingOfDefinition := ⟨_, unitBall_isRingOfDefinition hu hr hr1 hϖ⟩ }
  plus := unitBall A
  isRingOfIntegralElements := ⟨isOpen_unitBall, hint, unitBall_subset_powerBounded⟩

end Normed

section Padic

variable (p : ℕ) [hp : Fact p.Prime]

/-- An element of `ℚ_p` integral over `ℤ_p` lies in `ℤ_p`. -/
theorem norm_le_one_of_isIntegral_padicInt {y : ℚ_[p]} (hy : IsIntegral ℤ_[p] y) : ‖y‖ ≤ 1 := by
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  exact z.2

/-- `ℤ_p ⊆ ℚ_p` as a ring hom from the unit ball. -/
def unitBallToPadicInt : unitBall ℚ_[p] →+* ℤ_[p] :=
  (unitBall ℚ_[p]).subtype.codRestrict (PadicInt.subring p) fun a => a.2

/-- `p` scales norms by `‖p‖ = p⁻¹`. -/
theorem norm_p_mul (x : ℚ_[p]) : ‖(p : ℚ_[p]) * x‖ = ‖(p : ℚ_[p])‖ * ‖x‖ :=
  norm_mul _ _

/-- `p` scales norms of `ℚ_p²` by `‖p‖`. -/
theorem norm_p_mul_pi (x : Fin 2 → ℚ_[p]) :
    ‖(fun _ => (p : ℚ_[p])) * x‖ = ‖(p : ℚ_[p])‖ * ‖x‖ := by
  rw [show (fun _ => (p : ℚ_[p])) * x = (p : ℚ_[p]) • x from funext fun _ => rfl, norm_smul]

theorem padic_p_ne_zero : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

theorem norm_p_pos : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr (padic_p_ne_zero p)

/-- `ℤ_p` is integrally closed in `ℚ_p`. -/
theorem isIntegrallyClosedIn_unitBall_padic : IsIntegrallyClosedIn (unitBall ℚ_[p]) ℚ_[p] where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    refine ⟨fun h => ⟨⟨x, ?_⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact isIntegral_algebraMap⟩
    exact norm_le_one_of_isIntegral_padicInt p
      (IsIntegral.map_of_comp_eq (unitBallToPadicInt p) (RingHom.id ℚ_[p]) rfl h)

/-- `ℤ_p²` is integrally closed in `ℚ_p²`. -/
theorem isIntegrallyClosedIn_unitBall_padic_pi :
    IsIntegrallyClosedIn (unitBall (Fin 2 → ℚ_[p])) (Fin 2 → ℚ_[p]) where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    refine ⟨fun h => ⟨⟨x, ?_⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact isIntegral_algebraMap⟩
    show ‖x‖ ≤ 1
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    let φ : unitBall (Fin 2 → ℚ_[p]) →+* ℤ_[p] :=
      ((Pi.evalRingHom _ i).comp (unitBall (Fin 2 → ℚ_[p])).subtype).codRestrict
        (PadicInt.subring p) fun a => (norm_le_pi_norm (a : Fin 2 → ℚ_[p]) i).trans a.2
    exact norm_le_one_of_isIntegral_padicInt p
      (IsIntegral.map_of_comp_eq φ (Pi.evalRingHom _ i) rfl h)

/-- The Huber pair `(ℚ_p, ℤ_p)`. -/
def huberPair_padic : HuberPair ℚ_[p] :=
  unitBallHuberPair (ϖ := (p : ℚ_[p])) (u := (p : ℚ_[p])⁻¹) (mul_inv_cancel₀ (padic_p_ne_zero p))
    (norm_p_pos p) Padic.norm_p_lt_one (norm_p_mul p) (isIntegrallyClosedIn_unitBall_padic p)

/-- The Huber pair `(ℚ_p², ℤ_p²)`. -/
def huberPair_padic_pi : HuberPair (Fin 2 → ℚ_[p]) :=
  unitBallHuberPair (ϖ := fun _ => (p : ℚ_[p])) (u := fun _ => (p : ℚ_[p])⁻¹)
    (funext fun _ => mul_inv_cancel₀ (padic_p_ne_zero p)) (norm_p_pos p) Padic.norm_p_lt_one
    (norm_p_mul_pi p) (isIntegrallyClosedIn_unitBall_padic_pi p)

/-- The affinoid `ℚ_p`-algebra `(ℚ_p, ℤ_p)`. -/
def affinoid_padic : AffinoidAlgebra ℚ_[p] ℚ_[p] :=
  { huberPair_padic p with continuous_algebraMap := continuous_algebraMap ℚ_[p] ℚ_[p] }

/-- The affinoid `ℚ_p`-algebra `(ℚ_p², ℤ_p²)`. -/
def affinoid_padic_pi : AffinoidAlgebra ℚ_[p] (Fin 2 → ℚ_[p]) :=
  { huberPair_padic_pi p with continuous_algebraMap := continuous_algebraMap ℚ_[p] _ }

/-- The split degree-2 cover `(ℚ_p, ℤ_p) → (ℚ_p², ℤ_p²)`, `a ↦ (a, a)`, of affinoid
`ℚ_p`-algebras is finite étale. -/
theorem isFiniteEtale_diag :
    (affinoid_padic p).IsFiniteEtale (affinoid_padic_pi p)
      (Algebra.ofId ℚ_[p] (Fin 2 → ℚ_[p])) where
  continuous := continuous_pi fun _ => continuous_id
  finite := RingHom.finite_algebraMap.2 inferInstance
  etale := (RingHom.etale_algebraMap (R := ℚ_[p]) (S := Fin 2 → ℚ_[p])).2 inferInstance
  exists_isQuotientMap := ⟨2, fun i => Pi.single i 1, by
    have : (fun r : Fin 2 → ℚ_[p] =>
        ∑ i, Algebra.ofId ℚ_[p] (Fin 2 → ℚ_[p]) (r i) * Pi.single i 1) = id := by
      funext r j
      fin_cases j <;> simp [Pi.single_apply]
    rw [this]
    exact Topology.IsQuotientMap.id⟩
  mem_plus_iff s := by
    constructor
    · intro hs
      have hs' : ∀ i, ‖s i‖ ≤ 1 := fun i => (norm_le_pi_norm s i).trans hs
      refine ⟨(Polynomial.X - Polynomial.C ⟨s 0, hs' 0⟩) *
        (Polynomial.X - Polynomial.C ⟨s 1, hs' 1⟩),
        (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _), ?_⟩
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      funext j
      fin_cases j <;> simp
    · intro h
      show ‖s‖ ≤ 1
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      let _ := ((Algebra.ofId ℚ_[p] (Fin 2 → ℚ_[p])).toRingHom.comp
        (huberPair_padic p).plus.subtype).toAlgebra
      have h' : IsIntegral (huberPair_padic p).plus s := h
      exact norm_le_one_of_isIntegral_padicInt p
        (IsIntegral.map_of_comp_eq (unitBallToPadicInt p) (Pi.evalRingHom _ i) rfl h')

end Padic

/-- The split degree-2 finite étale cover `(ℚ₂, ℤ₂) → (ℚ₂², ℤ₂²)`, `a ↦ (a, a)`, of Scholze's
Definition 7.1 (i). -/
theorem isFinEtale_diag_padic :
    (affinoid_padic 2).IsFiniteEtale (affinoid_padic_pi 2)
      (Algebra.ofId ℚ_[2] (Fin 2 → ℚ_[2])) :=
  isFiniteEtale_diag 2

section TwoPointAffinoid

variable [CompleteSpace K]

/-- The coefficients of an element of `K⟨T_σ⟩` are summable (they tend to `0`, `K` complete). -/
theorem summable_coeff {σ : Type*} (f : tateAlgebra K σ) :
    Summable fun m => coeff m (f : MvPowerSeries σ K) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : IsRestricted (1 : σ → ℝ) (f : MvPowerSeries σ K) := f.2
  simpa [IsRestricted, Finsupp.prod] using h

omit [IsUltrametricDist K] [CompleteSpace K] in
open Classical in
/-- `coeff m (algebraMap r)` is `r` at `m = 0` and `0` elsewhere. -/
theorem coeff_algebraMap_tate {σ : Type*} (r : K) (m : σ →₀ ℕ) :
    coeff m (algebraMap K (MvPowerSeries σ K) r) = if m = 0 then r else 0 := by
  classical
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_C]

variable (K) in
/-- Evaluation at `T = 1`: `f ↦ ∑ₘ aₘ(f)`, a `K`-algebra map `K⟨T_σ⟩ → K`. -/
def evalOne (σ : Type*) : tateAlgebra K σ →ₐ[K] K where
  toFun f := ∑' m, coeff m (f : MvPowerSeries σ K)
  map_one' := by
    classical
    have : ∀ m, coeff m ((1 : tateAlgebra K σ) : MvPowerSeries σ K) =
        if m = 0 then 1 else 0 := fun m => by
      rw [OneMemClass.coe_one, coeff_one]
    simp_rw [this]
    exact tsum_ite_eq 0 fun _ => 1
  map_mul' f g := by
    classical
    have hfg : Summable fun x : (σ →₀ ℕ) × (σ →₀ ℕ) =>
        coeff x.1 (f : MvPowerSeries σ K) * coeff x.2 (g : MvPowerSeries σ K) :=
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
        (tendsto_mul_cofinite_nhds_zero (summable_coeff f).tendsto_cofinite_zero
          (summable_coeff g).tendsto_cofinite_zero)
    rw [(summable_coeff f).tsum_mul_tsum_eq_tsum_sum_antidiagonal (summable_coeff g) hfg]
    simp_rw [MulMemClass.coe_mul, coeff_mul]
  map_zero' := by simp
  map_add' f g := by
    simp_rw [AddMemClass.coe_add, map_add]
    exact (summable_coeff f).tsum_add (summable_coeff g)
  commutes' r := by
    classical
    show ∑' m, coeff m (algebraMap K (MvPowerSeries σ K) r) = algebraMap K K r
    simp_rw [coeff_algebraMap_tate]
    exact (tsum_ite_eq 0 fun _ => r).trans (Algebra.algebraMap_self_apply r).symm

theorem evalOne_tateVar : evalOne K (Fin 1) tateVar = 1 := by
  classical
  show ∑' m, coeff m (X 0 : MvPowerSeries (Fin 1) K) = 1
  simp_rw [coeff_X]
  exact tsum_ite_eq _ fun _ => 1

omit [CompleteSpace K] in
theorem tateConstantCoeff_tateVar : tateConstantCoeff K (Fin 1) tateVar = 0 :=
  MvPowerSeries.constantCoeff_X 0

variable (K) in
/-- `f ↦ (f(0), f(1))`, `K⟨T⟩ → K × K`; its kernel is `(T² - T)`. -/
def evalZeroOne : tateAlgebra K (Fin 1) →ₐ[K] K × K :=
  (tateConstantCoeff K (Fin 1)).prod (evalOne K (Fin 1))

theorem evalZeroOne_surjective : Function.Surjective (evalZeroOne K) := by
  rintro ⟨a, b⟩
  refine ⟨algebraMap K _ a + algebraMap K _ (b - a) * tateVar, ?_⟩
  simp only [map_add, map_mul, AlgHom.commutes, evalZeroOne, AlgHom.prod_apply,
    tateConstantCoeff_tateVar, evalOne_tateVar]
  ext <;> simp

section TwoPoints

variable (K' : Type u) [Field K']

/-- The point `x₁ = ker pr₁` of `MaxSpec (K × K)`. -/
def pt₁ : MaximalSpectrum (K' × K') :=
  ⟨RingHom.ker (RingHom.fst K' K'), RingHom.ker_isMaximal_of_surjective _ Prod.fst_surjective⟩

/-- The point `x₂ = ker pr₂` of `MaxSpec (K × K)`. -/
def pt₂ : MaximalSpectrum (K' × K') :=
  ⟨RingHom.ker (RingHom.snd K' K'), RingHom.ker_isMaximal_of_surjective _ Prod.snd_surjective⟩

theorem mem_pt₁ (a : K' × K') : a ∈ (pt₁ K').asIdeal ↔ a.1 = 0 := RingHom.mem_ker

theorem mem_pt₂ (a : K' × K') : a ∈ (pt₂ K').asIdeal ↔ a.2 = 0 := RingHom.mem_ker

theorem pt₁_ne_pt₂ : pt₁ K' ≠ pt₂ K' := by
  intro h
  have h1 : ((0 : K'), (1 : K')) ∈ (pt₁ K').asIdeal := (mem_pt₁ K' _).2 rfl
  rw [h, mem_pt₂] at h1
  exact one_ne_zero h1

/-- Every maximal ideal of `K × K` is `ker pr₁` or `ker pr₂`. -/
theorem eq_pt₁_or_eq_pt₂ (x : MaximalSpectrum (K' × K')) : x = pt₁ K' ∨ x = pt₂ K' := by
  have h0 : ((1 : K'), (0 : K')) * ((0 : K'), (1 : K')) ∈ x.asIdeal := by
    convert x.asIdeal.zero_mem using 1
    ext <;> simp
  rcases x.isMaximal.isPrime.mem_or_mem h0 with h | h
  · right
    refine MaximalSpectrum.ext ((pt₂ K').isMaximal.eq_of_le x.isMaximal.ne_top ?_).symm
    intro a ha
    rw [mem_pt₂] at ha
    have : a = ((a.1, 0) : K' × K') * ((1, 0) : K' × K') := by ext <;> simp [ha]
    rw [this]
    exact x.asIdeal.mul_mem_left _ h
  · left
    refine MaximalSpectrum.ext ((pt₁ K').isMaximal.eq_of_le x.isMaximal.ne_top ?_).symm
    intro a ha
    rw [mem_pt₁] at ha
    have : a = ((0, a.2) : K' × K') * ((0, 1) : K' × K') := by ext <;> simp [ha]
    rw [this]
    exact x.asIdeal.mul_mem_left _ h

instance : Finite (MaximalSpectrum (K' × K')) :=
  Finite.of_surjective (fun b : Bool => if b then pt₁ K' else pt₂ K') fun x => by
    rcases eq_pt₁_or_eq_pt₂ K' x with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

open Classical in
/-- The value `a(x) ∈ K` of `a ∈ K × K` at a point `x` of `MaxSpec (K × K)`. -/
def evalAt (x : MaximalSpectrum (K' × K')) : K' × K' →ₐ[K'] K' :=
  if x = pt₁ K' then AlgHom.fst K' K' K' else AlgHom.snd K' K' K'

theorem evalAt_pt₁ (a : K' × K') : evalAt K' (pt₁ K') a = a.1 := by
  simp [evalAt]

theorem evalAt_pt₂ (a : K' × K') : evalAt K' (pt₂ K') a = a.2 := by
  simp [evalAt, (pt₁_ne_pt₂ K').symm]

theorem mem_iff_evalAt (x : MaximalSpectrum (K' × K')) (a : K' × K') :
    a ∈ x.asIdeal ↔ evalAt K' x a = 0 := by
  rcases eq_pt₁_or_eq_pt₂ K' x with rfl | rfl
  · rw [mem_pt₁, evalAt_pt₁]
  · rw [mem_pt₂, evalAt_pt₂]

theorem ext_evalAt {a b : K' × K'} (h : ∀ x, evalAt K' x a = evalAt K' x b) : a = b := by
  have h1 := h (pt₁ K')
  have h2 := h (pt₂ K')
  rw [evalAt_pt₁, evalAt_pt₁] at h1
  rw [evalAt_pt₂, evalAt_pt₂] at h2
  exact Prod.ext h1 h2

open Classical in
/-- The idempotent `e_x` of `K × K` with `e_x(x) = 1` and `e_x(y) = 0` at the other point. -/
def ind (x : MaximalSpectrum (K' × K')) : K' × K' :=
  if x = pt₁ K' then (1, 0) else (0, 1)

open Classical in
theorem evalAt_ind (x y : MaximalSpectrum (K' × K')) :
    evalAt K' y (ind K' x) = if y = x then 1 else 0 := by
  rcases eq_pt₁_or_eq_pt₂ K' x with rfl | rfl <;> rcases eq_pt₁_or_eq_pt₂ K' y with rfl | rfl <;>
    simp [ind, evalAt_pt₁, evalAt_pt₂, pt₁_ne_pt₂, (pt₁_ne_pt₂ K').symm]

theorem ind_mul_self (x : MaximalSpectrum (K' × K')) : ind K' x * ind K' x = ind K' x :=
  ext_evalAt K' fun y => by
    classical
    rw [map_mul, evalAt_ind]
    split_ifs <;> simp

/-- `a = ∑ₓ a(x) e_x`. -/
theorem eq_sum_ind (a : K' × K') : a =
    algebraMap K' _ (evalAt K' (pt₁ K') a) * ind K' (pt₁ K') +
      algebraMap K' _ (evalAt K' (pt₂ K') a) * ind K' (pt₂ K') :=
  ext_evalAt K' fun y => by
    classical
    simp only [map_add, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply, evalAt_ind]
    rcases eq_pt₁_or_eq_pt₂ K' y with rfl | rfl <;> simp [pt₁_ne_pt₂, (pt₁_ne_pt₂ K').symm]

end TwoPoints

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- `|a(x)|` is the absolute value of `a(x) ∈ K`. -/
theorem residueNorm_eq (x : MaximalSpectrum (K × K)) (a : K × K) :
    residueNorm K x a = ‖evalAt K x a‖ := by
  let _ := Ideal.Quotient.field x.asIdeal
  have h : Ideal.Quotient.mk x.asIdeal a =
      algebraMap K ((K × K) ⧸ x.asIdeal) (evalAt K x a) := by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, mem_iff_evalAt, map_sub,
      AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  show spectralNorm K ((K × K) ⧸ x.asIdeal) (Ideal.Quotient.mk x.asIdeal a) = _
  rw [h]
  exact spectralNorm_extends _

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- A one-point set `{x} = U(e_y/e_x)` (`y` the other point) is a rational domain. -/
theorem isRationalDomain_singleton {x y : MaximalSpectrum (K × K)} (hxy : x ≠ y)
    (hall : ∀ z, z = x ∨ z = y) : IsRationalDomain K ({x} : Set (MaximalSpectrum (K × K))) := by
  classical
  refine ⟨1, ![ind K y], ind K x, ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have h1 : ind K x + ind K y = 1 := ext_evalAt K fun z => by
      rw [map_add, evalAt_ind, evalAt_ind, map_one]
      rcases hall z with rfl | rfl <;> simp [hxy, hxy.symm]
    rw [← h1]
    exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
  · ext z
    simp only [Set.mem_singleton_iff, rationalDomain, Set.mem_ofPred_eq, Fin.forall_fin_one,
      Matrix.cons_val_zero, residueNorm_eq, evalAt_ind]
    rcases hall z with rfl | rfl <;> simp [hxy, hxy.symm]

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Every subset of `MaxSpec (K × K)` is a rational domain. -/
theorem isRationalDomain_prod (U : Set (MaximalSpectrum (K × K))) : IsRationalDomain K U := by
  have hall₁ : ∀ z, z = pt₁ K ∨ z = pt₂ K := eq_pt₁_or_eq_pt₂ K
  have hall₂ : ∀ z, z = pt₂ K ∨ z = pt₁ K := fun z => (hall₁ z).symm
  by_cases h₁ : pt₁ K ∈ U <;> by_cases h₂ : pt₂ K ∈ U
  · convert isRationalDomain_univ (K := K) (K × K)
    exact Set.eq_univ_of_forall fun z => by rcases hall₁ z with rfl | rfl <;> assumption
  · convert isRationalDomain_singleton (pt₁_ne_pt₂ K) hall₁
    ext z; rcases hall₁ z with rfl | rfl <;> simp [*, (pt₁_ne_pt₂ K).symm]
  · convert isRationalDomain_singleton (pt₁_ne_pt₂ K).symm hall₂
    ext z; rcases hall₁ z with rfl | rfl <;> simp [*, pt₁_ne_pt₂ K]
  · convert isRationalDomain_empty (K := K) (K × K)
    ext z; rcases hall₁ z with rfl | rfl <;> simp [*]

variable (K) in
/-- Restriction `K × K → 𝒪(U) = C(U, K)`, `a ↦ (x ↦ a(x))` (`MaxSpec (K × K)` is discrete). -/
def toSections (U : Set (MaximalSpectrum (K × K))) : K × K →ₐ[K] C(U, K) where
  toFun a := ⟨fun u => evalAt K u.1 a, continuous_of_discreteTopology⟩
  map_one' := ContinuousMap.ext fun _ => by simp
  map_mul' _ _ := ContinuousMap.ext fun _ => by simp
  map_zero' := ContinuousMap.ext fun _ => by simp
  map_add' _ _ := ContinuousMap.ext fun _ => by simp
  commutes' r := ContinuousMap.ext fun u => by
    show evalAt K u.1 (algebraMap K _ r) = _
    rw [AlgHom.commutes]; rfl

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem toSections_surjective (U : Set (MaximalSpectrum (K × K))) :
    Function.Surjective (toSections K U) := by
  classical
  intro g
  let g' : MaximalSpectrum (K × K) → K := fun x => if h : x ∈ U then g ⟨x, h⟩ else 0
  refine ⟨(g' (pt₁ K), g' (pt₂ K)), ContinuousMap.ext fun u => ?_⟩
  show evalAt K u.1 _ = g u
  rcases eq_pt₁_or_eq_pt₂ K u.1 with h | h
  · rw [h, evalAt_pt₁]; simp only [g', dif_pos (h ▸ u.2)]; congr 1; exact Subtype.ext h.symm
  · rw [h, evalAt_pt₂]; simp only [g', dif_pos (h ▸ u.2)]; congr 1; exact Subtype.ext h.symm

variable (K) in
/-- The global sections `K × K ≅ C(MaxSpec (K × K), K)` of `Sp (K × K)`. -/
def prodGlobalSections : (K × K) ≃ₐ[K] C((Set.univ : Set (MaximalSpectrum (K × K))), K) :=
  AlgEquiv.ofBijective (toSections K Set.univ)
    ⟨fun _ _ h => ext_evalAt K fun x => congrArg (fun g => g ⟨x, trivial⟩) h,
      toSections_surjective _⟩

/-- The universal property of `Sp (K × K)` on `U`, for `𝒪(U) = C(U, K)`. -/
theorem prod_isUniversal (U : Set (MaximalSpectrum (K × K))) (ι : K × K →ₐ[K] C(U, K))
    (hι : ∀ a u, ι a u = evalAt K u.1 a) :
    (∃ t : TopologicalSpace C(U, K), @IsAffinoidAlgebra K _ _ C(U, K) _ _ t) ∧
    (∀ y : MaximalSpectrum C(U, K), ∃ x ∈ U, x.asIdeal = y.asIdeal.comap ι) ∧
    ∀ (B : Type u) [CommRing B] [Algebra K B] [TopologicalSpace B] [IsAffinoidAlgebra K B]
      (φ : K × K →ₐ[K] B), (∀ y : MaximalSpectrum B, ∃ x ∈ U, x.asIdeal = y.asIdeal.comap φ) →
        ∃! ψ : C(U, K) →ₐ[K] B, ψ.comp ι = φ := by
  classical
  have hιe : ι = toSections K U := AlgHom.ext fun a => ContinuousMap.ext fun u => hι a u
  have hsurj : Function.Surjective ι := hιe ▸ toSections_surjective U
  have hind : ∀ x ∉ U, ι (ind K x) = 0 := fun x hx => ContinuousMap.ext fun u => by
    rw [hι, evalAt_ind, if_neg fun h : (u : MaximalSpectrum (K × K)) = x => hx (h ▸ u.2)]; rfl
  refine ⟨?_, fun y => ?_, fun B _ _ _ _ φ hφ => ?_⟩
  · let φ₀ := ι.comp (evalZeroOne K)
    have h₀ : Function.Surjective φ₀ := hsurj.comp evalZeroOne_surjective
    let t : TopologicalSpace C(U, K) := TopologicalSpace.coinduced φ₀ inferInstance
    exact ⟨t, @IsAffinoidAlgebra.mk K _ _ C(U, K) _ _ t
      ⟨1, φ₀, @Topology.IsQuotientMap.mk _ _ _ t φ₀ (@Topology.IsCoinducing.mk _ _ _ t φ₀ rfl) h₀⟩⟩
  · let x : MaximalSpectrum (K × K) :=
      ⟨y.asIdeal.comap ι, Ideal.comap_isMaximal_of_surjective ι hsurj⟩
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    have hmem : ind K x ∈ x.asIdeal := by
      show ι (ind K x) ∈ y.asIdeal
      rw [hind x hx]
      exact y.asIdeal.zero_mem
    rw [mem_iff_evalAt, evalAt_ind, if_pos rfl] at hmem
    exact one_ne_zero hmem
  · have huniq : ∀ ψ₁ ψ₂ : C(U, K) →ₐ[K] B, ψ₁.comp ι = φ → ψ₂.comp ι = φ → ψ₁ = ψ₂ :=
      fun ψ₁ ψ₂ h₁ h₂ => AlgHom.ext fun z => by
        obtain ⟨r, rfl⟩ := hsurj z
        exact (AlgHom.congr_fun h₁ r).trans (AlgHom.congr_fun h₂ r).symm
    have hφind : ∀ x ∉ U, φ (ind K x) = 0 := by
      intro x hx
      by_contra he
      set e := φ (ind K x) with he_def
      have hee : e * e = e := by rw [he_def, ← map_mul, ind_mul_self]
      have hI : Ideal.span {1 - e} ≠ ⊤ := by
        intro htop
        rw [Ideal.span_singleton_eq_top] at htop
        apply he
        obtain ⟨v, hv⟩ := htop
        have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
        rw [← hv] at this
        exact (Units.mul_left_eq_zero v).1 this
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
      have heM : e ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one M).2 (by
        simpa using M.add_mem h (hle (Ideal.mem_span_singleton_self _))))
      obtain ⟨x', hx', hxM⟩ := hφ ⟨M, hM⟩
      have hnot : ind K x ∉ x'.asIdeal := by
        rw [hxM]
        exact heM
      rw [mem_iff_evalAt, evalAt_ind] at hnot
      split_ifs at hnot with h
      · exact hx (h ▸ hx')
      · exact hnot rfl
    have hker : RingHom.ker ι ≤ RingHom.ker φ := by
      intro a ha
      rw [RingHom.mem_ker] at ha ⊢
      have hterm : ∀ x, φ (algebraMap K _ (evalAt K x a) * ind K x) = 0 := by
        intro x
        by_cases hx : x ∈ U
        · have : evalAt K x a = 0 := by
            rw [← hι a ⟨x, hx⟩, ha]; rfl
          rw [this, map_zero, zero_mul, map_zero]
        · rw [map_mul, hφind x hx, mul_zero]
      rw [eq_sum_ind K a, map_add, hterm, hterm, add_zero]
    let ψ : C(U, K) →ₐ[K] B := (Ideal.Quotient.liftₐ (RingHom.ker ι) φ fun a ha => hker ha).comp
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom
    have hψ : ψ.comp ι = φ := AlgHom.ext fun a => by
      have key : (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (ι a) =
          Ideal.Quotient.mk (RingHom.ker ι) a := (AlgEquiv.symm_apply_eq _).2 rfl
      show Ideal.Quotient.liftₐ (RingHom.ker ι) φ (fun a ha => hker ha)
        ((Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (ι a)) = φ a
      rw [key]
      rfl
    exact ⟨ψ, hψ, fun ψ' hψ' => huniq _ _ hψ' hψ⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- `φ⁻¹{x} = {y | φ(e_x) ∉ y}` for `φ : K × K → B`. -/
theorem mem_preimageComap_singleton_prod_iff {B : Type u} [CommRing B] [Algebra K B]
    (φ : K × K →ₐ[K] B) (x : MaximalSpectrum (K × K)) (y : MaximalSpectrum B) :
    y ∈ preimageComap φ.toRingHom {x} ↔ φ (ind K x) ∉ y.asIdeal := by
  constructor
  · rintro ⟨x', hx', e⟩ hy
    rw [Set.mem_singleton_iff] at hx'
    subst hx'
    have : ind K x' ∈ x'.asIdeal := by rw [e]; exact hy
    rw [mem_iff_evalAt, evalAt_ind, if_pos rfl] at this
    exact one_ne_zero this
  · intro hy
    refine ⟨x, Set.mem_singleton x, x.isMaximal.eq_of_le (Ideal.comap_ne_top _ y.isMaximal.ne_top)
      fun a ha => ?_⟩
    have h1 : φ (1 - ind K x) ∈ y.asIdeal := by
      have h0 : φ (ind K x) * φ (1 - ind K x) ∈ y.asIdeal := by
        rw [← map_mul, mul_sub, mul_one, ind_mul_self, sub_self, map_zero]
        exact y.asIdeal.zero_mem
      exact (y.isMaximal.isPrime.mem_or_mem h0).resolve_left hy
    have ha' : a * (1 - ind K x) = a := ext_evalAt K fun z => by
      classical
      rw [map_mul, map_sub, map_one, evalAt_ind]
      split_ifs with hz
      · rw [hz, (mem_iff_evalAt K x a).1 ha, zero_mul]
      · rw [sub_zero, mul_one]
    have := y.asIdeal.mul_mem_left (φ a) h1
    rw [← map_mul, ha'] at this
    exact this

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- `φ⁻¹{x} = U(φ(1 - e_x)/φ(e_x))` is a rational domain of `MaxSpec B`. -/
theorem isRationalDomain_preimageComap_singleton_prod {B : Type u} [CommRing B] [Algebra K B]
    (φ : K × K →ₐ[K] B) (x : MaximalSpectrum (K × K)) :
    IsRationalDomain K (preimageComap φ.toRingHom {x}) := by
  refine ⟨1, ![φ (1 - ind K x)], φ (ind K x), ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have h : φ (ind K x) + φ (1 - ind K x) = 1 := by rw [← map_add, add_sub_cancel, map_one]
    rw [← h]
    exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
  · ext y
    rw [mem_preimageComap_singleton_prod_iff]
    simp only [rationalDomain, Set.mem_ofPred_eq, Fin.forall_fin_one, Matrix.cons_val_zero]
    let _ := Ideal.Quotient.field y.asIdeal
    have he : ∀ b : B, residueNorm K y b =
        spectralNorm K (B ⧸ y.asIdeal) (Ideal.Quotient.mk y.asIdeal b) := fun _ => rfl
    rw [he, he, map_sub, map_one, map_sub, map_one]
    have hee : IsIdempotentElem (Ideal.Quotient.mk y.asIdeal (φ (ind K x))) := by
      rw [IsIdempotentElem, ← map_mul, ← map_mul, ind_mul_self]
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hee with h | h
    · refine iff_of_false (not_not.2 (Ideal.Quotient.eq_zero_iff_mem.1 h)) ?_
      rw [h, sub_zero, spectralNorm_one, spectralNorm_zero]
      norm_num
    · refine iff_of_true (fun hm => one_ne_zero (h.symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.2 hm))) ?_
      rw [h, sub_self, spectralNorm_one, spectralNorm_zero]
      exact zero_le_one

omit [CompleteSpace K] in
/-- Every subset of `MaxSpec (K × K)` is strongly admissible, and so is every covering: on `Sp B` it
is refined by the rational domains `φ⁻¹{x} = U(φ(1 - e_x)/φ(e_x))`. -/
theorem strong_prod : (∀ V : Set (MaximalSpectrum (K × K)), IsStronglyAdmissibleOpen K V) ∧
    ∀ (V : Set (MaximalSpectrum (K × K))) 𝒱, IsStronglyAdmissibleCovering K V 𝒱 ↔ ⋃₀ 𝒱 = V :=
  strong_of_finite isRationalDomain_prod
    fun _ _ _ φ x => isRationalDomain_preimageComap_singleton_prod φ x

variable (K) in
/-- The affinoid space of two points `Sp (K × K)`, `K × K = K⟨T⟩/(T² - T)`: `MaxSpec (K × K)`
with all four subsets as admissible opens, and `𝒪(U) = C(U, K)` (`𝒪(Sp) = K × K`). -/
def prodAffinoidSpace : AffinoidSpace K (K × K) where
  gTopology := gTopologyOfTopologicalSpace (MaximalSpectrum (K × K))
  isSaturated := isSaturated_gTopologyOfTopologicalSpace _
  isAdmissibleOpen_iff U := iff_of_true (isOpen_discrete U) (strong_prod.1 U)
  isAdmissibleCovering_iff U 𝒰 :=
    (isAdmissibleCovering_iff_of_isOpen isOpen_discrete U 𝒰).trans (strong_prod.2 U 𝒰).symm
  presheaf := continuousPresheaf K (MaximalSpectrum (K × K))
  isSheafFor h := continuousPresheaf_isSheafFor (fun V _ => isOpen_discrete V) h.2.2
  globalSections := prodGlobalSections K
  isUniversal U _ := prod_isUniversal U _ fun _ _ => rfl

variable (K) in
/-- The affinoid topology on `K × K`: the quotient topology of `evalZeroOne : K⟨T⟩ → K × K`. -/
@[instance_reducible] def prodAffinoidTopology : TopologicalSpace (K × K) :=
  TopologicalSpace.coinduced (evalZeroOne K) inferInstance

/-- `K × K = K⟨T⟩/(T² - T)` with the quotient topology is `K`-affinoid.
Catalogue: nt-def-affinoid-algebra-2. -/
theorem isAffinoidAlgebra_prod : @IsAffinoidAlgebra K _ _ (K × K) _ _ (prodAffinoidTopology K) :=
  @IsAffinoidAlgebra.mk K _ _ (K × K) _ _ (prodAffinoidTopology K)
    ⟨1, evalZeroOne K, @Topology.IsQuotientMap.mk _ _ _ (prodAffinoidTopology K) _
      (@Topology.IsCoinducing.mk _ _ _ (prodAffinoidTopology K) _ rfl) evalZeroOne_surjective⟩

/-- The affinoid space of two points `Sp (K × K)` is a rigid-analytic space.
Catalogue: nt-def-rigid-analytic-space. -/
theorem prodAffinoidSpace_isRigidAnalytic :
    (prodAffinoidSpace K).toGRingedSpace.IsRigidAnalytic :=
  AffinoidSpace.isRigidAnalytic ⟨prodAffinoidTopology K, isAffinoidAlgebra_prod⟩ _

end TwoPointAffinoid

/-- The one-variable Tate algebra `ℚ₂⟨T⟩` is a `ℚ₂`-affinoid algebra (the quotient by `0`). -/
theorem affinoid_tateAlgebra_padic :
    IsAffinoidAlgebra ℚ_[2] (tateAlgebra ℚ_[2] (Fin 1)) :=
  isAffinoidAlgebra_tateAlgebra 1

/-- The canonical G-topology of the unit disc `ℤ₂ ⊆ ℚ₂`: open sets and their open coverings. -/
def gTopology_padicInt : GTopology ℤ_[2] :=
  gTopologyOfTopologicalSpace ℤ_[2]

/-- The G-ringed `ℚ₂`-space `(ℤ₂, U ↦ C(U, ℚ₂))` of continuous functions on the unit disc. -/
def gRingedSpace_padicInt : GRingedSpace ℚ_[2] :=
  continuousGRingedSpace ℚ_[2] ℤ_[2]

/-- Degenerate inhabitant: the affinoid point `Sp ℚ₂` (`MaxSpec ℚ₂` is a single point). -/
def affinoidSpace_point_padic : AffinoidSpace ℚ_[2] ℚ_[2] :=
  pointAffinoidSpace ℚ_[2]

/-- The canonical G-topology of the unit disc `ℤ₂` satisfies (G0)–(G2). -/
theorem isSaturated_padicInt : gTopology_padicInt.IsSaturated :=
  isSaturated_gTopologyOfTopologicalSpace ℤ_[2]

/-- Degenerate inhabitant: the zero ring is a `ℚ₂`-affinoid algebra. -/
theorem affinoid_punit_padic : IsAffinoidAlgebra ℚ_[2] PUnit.{1} :=
  isAffinoidAlgebra_punit

/-- The affinoid space of two points `Sp (ℚ₂ × ℚ₂)` is a rigid-analytic space. -/
theorem isRigidAnalytic_twoPoints_padic :
    (prodAffinoidSpace ℚ_[2]).toGRingedSpace.IsRigidAnalytic :=
  prodAffinoidSpace_isRigidAnalytic

/-- Degenerate: the affinoid point `Sp ℚ₂` is a rigid-analytic space. -/
theorem isRigidAnalytic_point_padic : (pointAffinoidSpace ℚ_[2]).toGRingedSpace.IsRigidAnalytic :=
  pointAffinoidSpace_isRigidAnalytic

/-- Degenerate inhabitant: the zero ring is a strongly noetherian Tate `ℚ₂`-algebra. -/
theorem stronglyNoeth_punit : IsStronglyNoetherianTateAlgebra ℚ_[2] PUnit.{1} :=
  isStronglyNoetherianTateAlgebra_of_subsingleton

/-- The affinoid space of two points `Sp (ℚ₂ × ℚ₂) = Sp ℚ₂⟨T⟩/(T² - T)`, the disjoint union of two
copies of the affinoid point `Sp ℚ₂`, with its rational covering by the two points. -/
def affinoidSpace_twoPoints_padic : AffinoidSpace ℚ_[2] (ℚ_[2] × ℚ_[2]) :=
  prodAffinoidSpace ℚ_[2]

end RigidAnalyticSanity
