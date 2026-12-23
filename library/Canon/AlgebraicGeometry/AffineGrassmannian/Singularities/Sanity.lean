import Canon.AlgebraicGeometry.AffineGrassmannian.Singularities
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

universe u

open CategoryTheory Topology

section Tate

variable {k : Type u} [Field k] [TopologicalSpace k] [DiscreteTopology k]

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- Commensurability two ways: `dim U / (U ∩ U') < ∞` iff `U ≤ U' + span S` for a finite `S`. -/
theorem Submodule.finiteDimensional_quotient_comap_subtype_iff {V : Type*} [AddCommGroup V]
    [Module k V] (U U' : Submodule k V) :
    FiniteDimensional k (U ⧸ U'.comap U.subtype) ↔
      ∃ S : Finset V, U ≤ U' ⊔ Submodule.span k S := by
  let φ : U →ₗ[k] V ⧸ U' := U'.mkQ ∘ₗ U.subtype
  have hker : LinearMap.ker φ = U'.comap U.subtype := by
    simp [φ, LinearMap.ker_comp]
  have hrange : LinearMap.range φ = U.map U'.mkQ := by
    simp [φ, LinearMap.range_comp]
  have e : (U ⧸ U'.comap U.subtype) ≃ₗ[k] U.map U'.mkQ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
  suffices h : FiniteDimensional k (U.map U'.mkQ) ↔
      ∃ S : Finset V, U ≤ U' ⊔ Submodule.span k S from
    ⟨fun _ => h.1 e.finiteDimensional, fun hS => haveI := h.2 hS; e.symm.finiteDimensional⟩
  rw [FiniteDimensional, Module.Finite.iff_fg]
  constructor
  · rintro ⟨T, hT⟩
    classical
    have hmem : ∀ t ∈ T, ∃ v ∈ U, U'.mkQ v = t := fun t ht => by
      have : t ∈ U.map U'.mkQ := hT ▸ Submodule.subset_span ht
      simpa using this
    choose f hfU hf using hmem
    refine ⟨T.attach.image fun t => f t.1 t.2, fun x hx => ?_⟩
    have hle : U.map U'.mkQ ≤ (Submodule.span k
        ((T.attach.image fun t => f t.1 t.2 : Finset V) : Set V)).map U'.mkQ := by
      rw [← hT, Submodule.span_le]
      intro t ht
      rw [← hf t ht]
      exact Submodule.mem_map_of_mem (Submodule.subset_span (by simp; exact ⟨t, ht, rfl⟩))
    have := hle (Submodule.mem_map_of_mem (f := U'.mkQ) hx)
    rw [← Submodule.mem_comap, Submodule.comap_map_mkQ] at this
    exact this
  · rintro ⟨S, hS⟩
    have hle : U.map U'.mkQ ≤ Submodule.span k (U'.mkQ '' (S : Set V)) := by
      rw [← Submodule.map_span]
      refine (Submodule.map_mono hS).trans ?_
      rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
    have : FiniteDimensional k (Submodule.span k (U'.mkQ '' (S : Set V))) :=
      FiniteDimensional.span_of_finite k (S.finite_toSet.image _)
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)

/-- `IsTateSpace` unfolded: Hausdorff, complete for the group uniformity, with a base of
neighbourhoods of `0` of subspaces `U, U'` with `dim U / (U ∩ U') < ∞` (the linear topology and
`IsTateVectorSpace`'s form `U ≤ U' + span S` of commensurability follow). -/
theorem isTateSpace_iff (V : TopModuleCat.{u} k) : IsTateSpace k V ↔
    T2Space V ∧ @CompleteSpace V (IsTopologicalAddGroup.rightUniformSpace V) ∧
    ∃ B : Set (Submodule k V), (𝓝 (0 : V)).HasBasis (· ∈ B) (fun U => (U : Set V)) ∧
      ∀ U ∈ B, ∀ U' ∈ B, FiniteDimensional k (U ⧸ U'.comap U.subtype) := by
  let := IsTopologicalAddGroup.rightUniformSpace V
  have := isUniformAddGroup_of_addCommGroup (G := V)
  simp only [Submodule.finiteDimensional_quotient_comap_subtype_iff]
  constructor
  · intro h
    exact ⟨h.toT2Space, h.toCompleteSpace, h.exists_hasBasis_commensurable⟩
  · rintro ⟨hT2, hc, B, hB, hBc⟩
    exact { toIsLinearTopology := IsLinearTopology.mk_of_hasBasis k hB
            toT2Space := hT2
            toCompleteSpace := hc
            exists_hasBasis_commensurable := ⟨B, hB, hBc⟩ }

/-- Agreement with the library's Tate vector spaces (rt-def-tate-vector-space): a uniform additive
group `V` with a continuous `k`-action is a Tate space iff it is an `IsTateVectorSpace` (its
uniformity is the group uniformity). -/
theorem isTateSpace_of_iff_isTateVectorSpace (V : Type u) [AddCommGroup V] [Module k V]
    [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul k V] :
    IsTateSpace k (TopModuleCat.of k V) ↔ IsTateVectorSpace k V := by
  have h := IsUniformAddGroup.rightUniformSpace_eq (G := V)
  unfold IsTateSpace
  convert Iff.rfl
  exact h.symm

/-- Every discrete topological `k`-vector space (finite- or infinite-dimensional) is a Tate
space. -/
theorem isTateSpace_of_discreteTopology (M : TopModuleCat.{u} k) [DiscreteTopology M] :
    IsTateSpace k M := by
  refine (isTateSpace_iff M).mpr ⟨inferInstance, ?_, {⊥}, ⟨fun t => ?_⟩, ?_⟩
  · let := IsTopologicalAddGroup.rightUniformSpace M
    have : DiscreteUniformity M := by
      rw [discreteUniformity_iff_setRelId_mem_uniformity, uniformity_eq_comap_nhds_zero',
        nhds_discrete]
      exact Filter.mem_comap.mpr
        ⟨{0}, Set.mem_singleton _, fun p hp => (add_neg_eq_zero.mp hp).symm⟩
    infer_instance
  · rw [nhds_discrete, Filter.mem_pure]
    constructor
    · intro h
      exact ⟨⊥, Set.mem_singleton _, by simpa using h⟩
    · rintro ⟨U, hU, hUt⟩
      rw [Set.mem_singleton_iff] at hU
      subst hU
      exact hUt (Submodule.zero_mem _)
  · intro U hU U' hU'
    rw [Set.mem_singleton_iff] at hU hU'
    subst hU hU'
    infer_instance

variable (k) in
/-- The line `k` with the indiscrete topology. -/
def IndiscreteLine : Type u := k

instance : AddCommGroup (IndiscreteLine k) := inferInstanceAs (AddCommGroup k)
instance : Module k (IndiscreteLine k) := inferInstanceAs (Module k k)
instance : TopologicalSpace (IndiscreteLine k) := ⊤
instance : ContinuousAdd (IndiscreteLine k) := ⟨continuous_top⟩
instance : ContinuousSMul k (IndiscreteLine k) := ⟨continuous_top⟩

/-- The line with the indiscrete topology is not a Tate space (it is not Hausdorff). -/
theorem not_isTateSpace_indiscreteLine :
    ¬ IsTateSpace k (TopModuleCat.of k (IndiscreteLine k)) := by
  intro h
  have : T2Space (IndiscreteLine k) := h.toT2Space
  obtain ⟨u, v, hu, hv, h0, h1, huv⟩ :=
    t2_separation (x := (0 : IndiscreteLine k)) (y := ((1 : k) : IndiscreteLine k))
      (zero_ne_one (α := k))
  rcases (TopologicalSpace.isOpen_top_iff u).mp hu with rfl | rfl
  · simp at h0
  rcases (TopologicalSpace.isOpen_top_iff v).mp hv with rfl | rfl
  · exact (Set.mem_empty_iff_false _).mp h1
  exact Set.disjoint_left.mp huv (Set.mem_univ (0 : IndiscreteLine k)) (Set.mem_univ _)

namespace TateSpace

/-- In a conflation `U ↣ V ↠ W` whose second map is zero, the first map is surjective (exactness
at `V`, not just `g ∘ f = 0`). -/
theorem surjective_of_isConflation_of_eq_zero {U V W : TateSpace k} {f : U ⟶ V} {g : V ⟶ W}
    (h : IsConflation f g) (hg : ∀ v, g.hom.hom v = 0) : Function.Surjective f.hom.hom :=
  fun v => (h.2.2 v).1 (hg v)

/-- An injective admissible epimorphism is a homeomorphism onto its image (an open embedding). -/
theorem isOpenEmbedding_of_isAdmissibleEpi {V W : TateSpace k} {g : V ⟶ W}
    (h : IsAdmissibleEpi g) (hinj : Function.Injective g.hom.hom) : IsOpenEmbedding g.hom.hom :=
  .of_continuous_injective_isOpenMap g.hom.hom.continuous hinj h.2

variable (k) in
/-- The subspace `{f | f i = 0 for i < n}` of `ℕ → E`. -/
def seqTail (E : Type u) [AddCommGroup E] [Module k E] (n : ℕ) : Submodule k (ℕ → E) :=
  Submodule.pi (Set.Iio n) fun _ => ⊥

variable {E : Type u} [AddCommGroup E] [Module k E] [TopologicalSpace E] [DiscreteTopology E]

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace E] [DiscreteTopology E] in
theorem mem_seqTail {n : ℕ} {f : ℕ → E} : f ∈ seqTail k E n ↔ ∀ i < n, f i = 0 := by
  simp [seqTail, Submodule.mem_pi]

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- The tails `seqTail k E n` form a base of neighbourhoods of `0` in `ℕ → E` (`E` discrete). -/
theorem hasBasis_seqTail :
    (𝓝 (0 : ℕ → E)).HasBasis (fun _ => True) fun n => (seqTail k E n : Set (ℕ → E)) := by
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨n, _, hn⟩ => Filter.mem_of_superset ?_ hn⟩⟩
  · rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, s, hs, hIs⟩ := ht
    obtain ⟨n, hn⟩ := hI.bddAbove
    refine ⟨n + 1, trivial, fun f hf => hIs fun i hi => ?_⟩
    have := mem_seqTail.mp hf i (Nat.lt_succ_of_le (hn hi))
    rw [this]
    exact mem_of_mem_nhds (hs i)
  · have : (seqTail k E n : Set (ℕ → E)) = (Set.Iio n).pi fun _ => {0} := by
      ext f; simp [mem_seqTail]
    rw [this]
    exact set_pi_mem_nhds (Set.finite_Iio n) fun _ _ => by simp

variable [IsTopologicalAddGroup E]

/-- `ℕ → E` with `E` discrete is complete for its group uniformity. -/
theorem completeSpace_pi_nat :
    @CompleteSpace (ℕ → E) (IsTopologicalAddGroup.rightUniformSpace (ℕ → E)) := by
  let uE : UniformSpace E := (⊥ : UniformSpace E).replaceTopology
    (DiscreteTopology.eq_bot.trans UniformSpace.toTopologicalSpace_bot.symm)
  have : DiscreteUniformity E := ⟨UniformSpace.replaceTopology_eq _ _⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- For `U ⊆ k^ℕ`, the tail `seqTail k k m` has finite codimension in `U`: it contains the kernel
of the restriction to the first `m` coordinates. -/
theorem finiteDimensional_quotient_seqTail (U : Submodule k (ℕ → k)) (m : ℕ) :
    FiniteDimensional k (U ⧸ (seqTail k k m).comap U.subtype) := by
  let φ : U →ₗ[k] (Fin m → k) := (LinearMap.pi fun i : Fin m => LinearMap.proj (i : ℕ)) ∘ₗ
    U.subtype
  have h : LinearMap.ker φ ≤ (seqTail k k m).comap U.subtype := fun f hf => by
    rw [Submodule.mem_comap, mem_seqTail]
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp hf) ⟨i, hi⟩
  have : FiniteDimensional k (U ⧸ LinearMap.ker φ) :=
    LinearEquiv.finiteDimensional φ.quotKerEquivRange.symm
  exact Module.Finite.of_surjective _ (Submodule.factor_surjective h)

/-- A non-discrete Tate space: `k^ℕ = ℕ → k` with the product of the discrete topologies (the
dual of the discrete space `k^(ℕ)`; a lattice in `k((t))`). -/
theorem isTateSpace_pi_nat : IsTateSpace k (TopModuleCat.of k (ℕ → k)) := by
  refine (isTateSpace_iff _).mpr
    ⟨inferInstance, completeSpace_pi_nat, Set.range (seqTail k k), ?_, ?_⟩
  · refine ⟨fun t => (hasBasis_seqTail (k := k) (E := k)).mem_iff.trans ⟨?_, ?_⟩⟩
    · rintro ⟨n, -, hn⟩
      exact ⟨_, ⟨n, rfl⟩, hn⟩
    · rintro ⟨_, ⟨n, rfl⟩, hn⟩
      exact ⟨n, trivial, hn⟩
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact finiteDimensional_quotient_seqTail (k := k) (seqTail k k n) m

variable (k) in
/-- The space `k^(ℕ) = ℕ →₀ k` with the discrete topology. -/
def DiscreteFinsupp : Type u := ℕ →₀ k

noncomputable instance : AddCommGroup (DiscreteFinsupp k) := inferInstanceAs (AddCommGroup (ℕ →₀ k))
noncomputable instance : Module k (DiscreteFinsupp k) := inferInstanceAs (Module k (ℕ →₀ k))
instance : TopologicalSpace (DiscreteFinsupp k) := ⊥
instance : DiscreteTopology (DiscreteFinsupp k) := ⟨rfl⟩
instance : ContinuousAdd (DiscreteFinsupp k) := ⟨continuous_of_discreteTopology⟩
instance : ContinuousSMul k (DiscreteFinsupp k) := ⟨continuous_of_discreteTopology⟩

example : IsTopologicalAddGroup (DiscreteFinsupp k) := inferInstance

/-- `ℕ → k^(ℕ)` (a product of discrete spaces) is Hausdorff, complete and linearly topologised,
with the tails as a base of open subspaces, but it is not a Tate space: no two open subspaces
are commensurable, since every open subspace contains a copy of `k^(ℕ)` in some coordinate. -/
theorem not_isTateSpace_pi_discreteFinsupp :
    ¬ IsTateSpace k (TopModuleCat.of k (ℕ → DiscreteFinsupp k)) := by
  rw [isTateSpace_iff]
  rintro ⟨-, -, B, hB, hBc⟩
  obtain ⟨U, hU⟩ := hB.ex_mem
  obtain ⟨n, -, hnU⟩ := (hasBasis_seqTail (k := k)).mem_iff.mp (hB.mem_of_mem hU)
  obtain ⟨U', hU', hU'n⟩ := hB.mem_iff.mp
    ((hasBasis_seqTail (k := k)).mem_of_mem (i := n + 1) trivial)
  have hc := hBc U hU U' hU'
  let φ : (ℕ →₀ k) →ₗ[k] U := LinearMap.codRestrict U
    (LinearMap.single k (fun _ : ℕ => DiscreteFinsupp k) n) fun g => hnU <|
      mem_seqTail.mpr fun i hi => Pi.single_eq_of_ne hi.ne _
  have hφ : Function.Injective ((U'.comap U.subtype).mkQ ∘ₗ φ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap] at hg
    have := mem_seqTail.mp (hU'n hg) n n.lt_succ_self
    change (Pi.single n g : ℕ → DiscreteFinsupp k) n = 0 at this
    exact (Pi.single_eq_same (M := fun _ => DiscreteFinsupp k) n g).symm.trans this
  have := Module.Finite.of_injective _ hφ
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

end TateSpace

end Tate

namespace Derivation

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- For an alternating `ω`, the Cartan `dω` vanishes when its first two arguments agree. -/
theorem cartanDifferential_self_left (ω : Derivation k K K →ₗ[K] Derivation k K K →ₗ[K] K)
    (hω : ∀ D, ω D D = 0) (D E : Derivation k K K) : cartanDifferential ω D D E = 0 := by
  simp [cartanDifferential, hω]

/-- For an alternating `ω`, the Cartan `dω` vanishes when its last two arguments agree. -/
theorem cartanDifferential_self_right (ω : Derivation k K K →ₗ[K] Derivation k K K →ₗ[K] K)
    (hω : ∀ D, ω D D = 0) (D E : Derivation k K K) : cartanDifferential ω D E E = 0 := by
  simp [cartanDifferential, hω]

/-- The zero form is symplectic on `O` only if no vector field moves `O`: the zero form is
degenerate wherever there is a tangent direction. -/
theorem eq_zero_of_isSymplecticTwoFormOn_zero {O : Subring K}
    (h : IsSymplecticTwoFormOn (0 : Derivation k K K →ₗ[K] Derivation k K K →ₗ[K] K) O)
    {a : K} (ha : a ∈ O) (D : Derivation k K K) : D a = 0 := by
  obtain ⟨H, -, hH⟩ := h.2 a ha
  simpa using (hH D).symm

/-- If no nonzero vector field preserves `O`, every rational `2`-form is regular on `O` (there is
nothing to pair it with). -/
theorem isRegularTwoFormOn_of_forall_eq_zero
    (ω : Derivation k K K →ₗ[K] Derivation k K K →ₗ[K] K) {O : Subring K}
    (hO : ∀ D : Derivation k K K, (∀ a ∈ O, D a ∈ O) → D = 0) : IsRegularTwoFormOn ω O := by
  intro D₁ D₂ h₁ _
  rw [hO D₁ h₁]
  simp

end Derivation

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k]

/-- A smooth integral `k`-scheme resolves itself by the identity (`k(X) = k(X)`). -/
noncomputable def Resolution.ofSmooth {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [Smooth f] : Resolution f where
  Y := X
  map := 𝟙 X
  isProper := inferInstance
  smooth := by rw [Category.id_comp]; infer_instance
  fieldEquiv := RingEquiv.refl _
  fieldEquiv_algebraMap y a := by
    simp only [Scheme.Hom.stalkMap_id]
    rfl

/-- Over the point `Spec k` the localisation map `k → O_x` onto every stalk is surjective. -/
theorem surjective_toStalk_field (x : PrimeSpectrum k) :
    Function.Surjective (StructureSheaf.toStalk k x).hom := by
  have := x.isPrime
  have e := IsLocalization.atUnits k x.asIdeal.primeCompl
    (S := (Spec.structureSheaf k).presheaf.stalk x) fun c (hc : c ∉ x.asIdeal) =>
      (Ne.isUnit fun h => hc (h ▸ x.asIdeal.zero_mem) : IsUnit c)
  intro z
  obtain ⟨c, rfl⟩ := e.surjective z
  exact ⟨c, (e.commutes c).symm⟩

variable (k) in
/-- Every rational vector field on the point `Spec k` vanishes: `k(Spec k) = k`. -/
theorem derivation_functionField_specField_eq_zero :
    letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
    ∀ D : Derivation k (Spec (.of k)).functionField (Spec (.of k)).functionField, D = 0 := by
  let := functionFieldAlgebra (𝟙 (Spec (.of k)))
  intro D
  ext z
  obtain ⟨c, rfl⟩ := surjective_toStalk_field (genericPoint (Spec (.of k))) z
  exact D.map_algebraMap c

/-- The stalks of the point `Spec k` are integrally closed (they are `k`). -/
theorem isIntegrallyClosed_stalk_specField (x : Spec (.of k)) :
    IsIntegrallyClosed ((Spec (.of k)).presheaf.stalk x) :=
  IsIntegrallyClosed.of_equiv (R := k) (S := (Spec (.of k)).presheaf.stalk x)
    (RingEquiv.ofBijective (StructureSheaf.toStalk k x).hom
      ⟨@RingHom.injective k ((Spec (.of k)).presheaf.stalk x) _ _ _ inferInstance
        (StructureSheaf.toStalk k x).hom, surjective_toStalk_field x⟩)

variable (k) in
/-- The degenerate instance: the point `Spec k` with the zero form (it has no vector fields). -/
noncomputable def symplecticSingularitiesSpecField [CharZero k] :
    SymplecticSingularities (𝟙 (Spec (.of k))) where
  isSeparated := inferInstance
  isIntegrallyClosed := isIntegrallyClosed_stalk_specField
  form := 0
  form_self _ := rfl
  form_closed _ _ _ := by simp [Derivation.cartanDifferential]
  isSymplectic _ _ :=
    ⟨fun _ _ _ _ => by simp, fun _ _ =>
      ⟨0, fun _ _ => by simp, fun D => by
        rw [derivation_functionField_specField_eq_zero k D]; simp⟩⟩
  isRegular_resolution _ _ _ _ _ _ := by simp

/-- The degenerate instance at `k = ℚ`: the point `Spec ℚ` with the zero form. -/
noncomputable def symplecticSingularitiesSpecRat : SymplecticSingularities (𝟙 (Spec (.of ℚ))) :=
  symplecticSingularitiesSpecField ℚ

variable (k) in
/-- The point `Spec k` (`k` of characteristic zero) has symplectic singularities, with `ω = 0`: the
degenerate case of dimension `0`. -/
theorem hasSymplecticSingularities_specField [CharZero k] :
    HasSymplecticSingularities (𝟙 (Spec (.of k))) :=
  ⟨symplecticSingularitiesSpecField k⟩

variable (k) in
/-- The coordinate ring `k[t², t³] ⊆ k[t]` of the cuspidal cubic `y² = x³`. -/
noncomputable def cuspRing : Subalgebra k (Polynomial k) :=
  Algebra.adjoin k {Polynomial.X ^ 2, Polynomial.X ^ 3}

variable (k) in
/-- The structure map of the cuspidal cubic `Spec k[t², t³] ⟶ Spec k`. -/
noncomputable def cuspStructure : Spec (.of (cuspRing k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (cuspRing k)))

variable (k) in
/-- `t ∉ k[t², t³]`: every element of `k[t², t³]` has no linear term. -/
theorem X_notMem_cuspRing : (Polynomial.X : Polynomial k) ∉ cuspRing k := fun h => by
  let S : Subalgebra k (Polynomial k) :=
    { carrier := {p | p.coeff 1 = 0}
      mul_mem' := fun {p q} (hp : p.coeff 1 = 0) (hq : q.coeff 1 = 0) => by
        simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, hp, hq]
      add_mem' := fun {p q} (hp : p.coeff 1 = 0) (hq : q.coeff 1 = 0) => by
        simp [hp, hq]
      algebraMap_mem' := fun c => by simp }
  have hS : cuspRing k ≤ S :=
    Algebra.adjoin_le (by simp [Set.insert_subset_iff, S, Polynomial.coeff_X_pow])
  simpa [S] using hS h

variable (k) in
/-- `k[t², t³]` is not integrally closed: `t = t³ / t²` is a root of `T² - t²`. -/
theorem not_isIntegrallyClosed_cuspRing : ¬ IsIntegrallyClosed (cuspRing k) := by
  intro _
  let K := FractionRing (cuspRing k)
  let t₂ : cuspRing k := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩
  let t₃ : cuspRing k := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩
  have hX2 : (Polynomial.X ^ 2 : Polynomial k) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have ht₂ : algebraMap (cuspRing k) K t₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (cuspRing k) K)).mpr
      fun h => hX2 (congrArg Subtype.val h)
  have h32 : t₃ * t₃ = t₂ * t₂ * t₂ := Subtype.ext (by simp only [t₂, t₃]; push_cast; ring)
  let x : K := algebraMap (cuspRing k) K t₃ / algebraMap (cuspRing k) K t₂
  have hx : x ^ 2 = algebraMap (cuspRing k) K t₂ := by
    simp only [x, div_pow]
    rw [div_eq_iff (pow_ne_zero 2 ht₂), pow_two, pow_two, ← map_mul, h32, map_mul, map_mul,
      mul_assoc]
  have hint : _root_.IsIntegral (cuspRing k) x :=
    ⟨Polynomial.X ^ 2 - Polynomial.C t₂, Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
      simp [hx]⟩
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hr₂ : r * t₂ = t₃ := IsFractionRing.injective (cuspRing k) K <| by
    rw [map_mul, hr, div_mul_cancel₀ _ ht₂]
  have hr₃ : (r : Polynomial k) * Polynomial.X ^ 2 = Polynomial.X * Polynomial.X ^ 2 := by
    rw [← pow_succ']
    exact congrArg Subtype.val hr₂
  exact X_notMem_cuspRing k (mul_right_cancel₀ hX2 hr₃ ▸ r.2)

/-- The cuspidal cubic over `ℚ` does not have symplectic singularities: it is not normal (some
stalk, the one at the origin, is not integrally closed). -/
theorem not_hasSymplecticSingularities_cuspStructure :
    ¬ HasSymplecticSingularities (cuspStructure ℚ) := by
  rintro ⟨S⟩
  refine not_isIntegrallyClosed_cuspRing ℚ (.of_localization_maximal fun p _ _ => ?_)
  let x : PrimeSpectrum (cuspRing ℚ) := ⟨p, inferInstance⟩
  have : IsIntegrallyClosed ((Spec.structureSheaf (cuspRing ℚ)).presheaf.stalk x) :=
    S.isIntegrallyClosed x
  have := StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (cuspRing ℚ)) x
  exact .of_equiv (IsLocalization.algEquiv x.asIdeal.primeCompl
    ((Spec.structureSheaf (cuspRing ℚ)).presheaf.stalk x) (Localization.AtPrime p)).toRingEquiv

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.PlaneRat

open CategoryTheory

noncomputable section

/-- The coordinate ring `ℚ[x, y]` of the affine plane. -/
abbrev S2 : Type := MvPolynomial (Fin 2) ℚ

/-- The function field `ℚ(x, y)` of the affine plane. -/
abbrev K2 : Type := (Spec (.of S2)).functionField

/-- The structure map `𝔸²_ℚ = Spec ℚ[x, y] ⟶ Spec ℚ`. -/
abbrev plane : Spec (.of S2) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ S2))

scoped instance : IsDomain (CommRingCat.of S2) := inferInstanceAs (IsDomain S2)

scoped instance algS2K2 : Algebra S2 K2 := instAlgebraCarrierFunctionFieldSpec (.of S2)

scoped instance : IsFractionRing S2 K2 := functionField_isFractionRing_of_affine (.of S2)

/-- The module's `ℚ`-structure on `ℚ(x, y)`. -/
scoped instance algK2 : Algebra ℚ K2 := Scheme.functionFieldAlgebra plane

scoped instance : IsScalarTower ℚ S2 K2 :=
  IsScalarTower.of_algebraMap_eq fun x =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ K2)
      ((algebraMap S2 K2).comp (algebraMap ℚ S2))) x

scoped instance : LocallyOfFinitePresentation plane :=
  (LocallyOfFinitePresentation.SpecMap_iff _).mpr (by
    rw [CommRingCat.hom_ofHom, RingHom.finitePresentation_algebraMap]
    infer_instance)

scoped instance (x : Spec (.of S2)) : x.asIdeal.IsPrime := x.isPrime

scoped instance stalkAlgebra (x : Spec (.of S2)) : Algebra S2 ((Spec (.of S2)).presheaf.stalk x) :=
  StructureSheaf.stalkAlgebra (R := S2) x

scoped instance (x : Spec (.of S2)) :
    IsLocalization.AtPrime ((Spec (.of S2)).presheaf.stalk x) x.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk (R := S2) x

/-- The stalk maps of `𝔸²_ℚ` into `ℚ(x, y)` restrict to the inclusion of `ℚ[x, y]`. -/
theorem algebraMap_toStalk (x : Spec (.of S2)) (p : S2) :
    algebraMap ((Spec (.of S2)).presheaf.stalk x) K2
      (algebraMap S2 ((Spec (.of S2)).presheaf.stalk x) p) = algebraMap S2 K2 p :=
  StructureSheaf.toStalk_stalkSpecializes_apply _ p

/-- The image in `ℚ(x, y)` of a fraction `p / q` of the stalk at `x`. -/
theorem algebraMap_mk' (x : Spec (.of S2)) (p : S2) (q : x.asIdeal.primeCompl) :
    algebraMap ((Spec (.of S2)).presheaf.stalk x) K2
      (IsLocalization.mk' ((Spec (.of S2)).presheaf.stalk x) p q) =
      algebraMap S2 K2 p / algebraMap S2 K2 q := by
  have hq : algebraMap S2 K2 q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (Ideal.primeCompl_le_nonZeroDivisors _ q.2)
  rw [eq_div_iff hq, ← algebraMap_toStalk x q, ← map_mul, IsLocalization.mk'_spec,
    algebraMap_toStalk]

/-- Polynomials lie in every local ring of `𝔸²_ℚ`. -/
theorem algebraMap_mem_localSubring (x : Spec (.of S2)) (p : S2) :
    algebraMap S2 K2 p ∈ localSubring x :=
  ⟨_, algebraMap_toStalk x p⟩

/-- `p / q` lies in the local ring at `x` when `q ∉ x`. -/
theorem div_mem_localSubring (x : Spec (.of S2)) (p q : S2) (hq : q ∈ x.asIdeal.primeCompl) :
    algebraMap S2 K2 p / algebraMap S2 K2 q ∈ localSubring x :=
  ⟨_, algebraMap_mk' x p ⟨q, hq⟩⟩

/-- A `K2`-basis `dx, dy` of `Ω[K2⁄ℚ]`, from Mathlib's basis of `Ω[ℚ[x, y]⁄ℚ]`. -/
def omegaBasis : Module.Basis (Fin 2) K2 Ω[K2⁄ℚ] :=
  (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)).ofIsLocalizedModule K2
    (nonZeroDivisors S2) (KaehlerDifferential.map ℚ ℚ S2 K2)

/-- The rational vector field `∂/∂xᵢ` on `k(𝔸²)`. -/
def partialDeriv (i : Fin 2) : Derivation ℚ K2 K2 :=
  KaehlerDifferential.linearMapEquivDerivation ℚ K2 (omegaBasis.coord i)

/-- The coordinate `xᵢ` as a rational function. -/
abbrev coord (i : Fin 2) : K2 := algebraMap S2 K2 (MvPolynomial.X i)

theorem omegaBasis_apply (i : Fin 2) : omegaBasis i = KaehlerDifferential.D ℚ K2 (coord i) := by
  rw [omegaBasis, Module.Basis.ofIsLocalizedModule_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]

theorem partialDeriv_apply (i : Fin 2) (a : K2) :
    partialDeriv i a = omegaBasis.coord i (KaehlerDifferential.D ℚ K2 a) := rfl

theorem repr_D_coord (j : Fin 2) :
    omegaBasis.repr (KaehlerDifferential.D ℚ K2 (coord j)) = Finsupp.single j 1 := by
  rw [← omegaBasis_apply, Module.Basis.repr_self]

/-- `∂ᵢ xⱼ = δᵢⱼ`. -/
theorem partialDeriv_coord (i j : Fin 2) :
    partialDeriv i (coord j) = if j = i then 1 else 0 := by
  rw [partialDeriv_apply, ← omegaBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- Every rational vector field is `D = D(x)·∂x + D(y)·∂y`. -/
theorem derivation_eq (D : Derivation ℚ K2 K2) (a : K2) :
    D a = D (coord 0) * partialDeriv 0 a + D (coord 1) * partialDeriv 1 a := by
  have h : D.liftKaehlerDifferential =
      D (coord 0) • omegaBasis.coord 0 + D (coord 1) • omegaBasis.coord 1 :=
    omegaBasis.ext fun i => by
      fin_cases i <;>
        simp [omegaBasis_apply, Derivation.liftKaehlerDifferential_comp_D, repr_D_coord]
  have := congr($h (KaehlerDifferential.D ℚ K2 a))
  simpa [Derivation.liftKaehlerDifferential_comp_D, partialDeriv_apply] using this

/-- On polynomials, `∂ᵢ` is `MvPolynomial.pderiv i`. -/
theorem partialDeriv_algebraMap (i : Fin 2) (p : S2) :
    partialDeriv i (algebraMap S2 K2 p) = algebraMap S2 K2 (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, partialDeriv_coord]
    simp [MvPolynomial.pderiv_X, Pi.single_apply, map_mul]
    split_ifs <;> simp

/-- `∂x` and `∂y` preserve every local ring of `𝔸²_ℚ` (the quotient rule). -/
theorem partialDeriv_mem (i : Fin 2) (x : Spec (.of S2)) {a : K2} (ha : a ∈ localSubring x) :
    partialDeriv i a ∈ localSubring x := by
  obtain ⟨z, rfl⟩ := ha
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective x.asIdeal.primeCompl z
  have hs : algebraMap S2 K2 s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (Ideal.primeCompl_le_nonZeroDivisors _ s.2)
  rw [algebraMap_mk', Derivation.leibniz_div, partialDeriv_algebraMap, partialDeriv_algebraMap]
  have : (algebraMap S2 K2 s)⁻¹ ^ 2 • (algebraMap S2 K2 s • algebraMap S2 K2
      (MvPolynomial.pderiv i r) - algebraMap S2 K2 r • algebraMap S2 K2
        (MvPolynomial.pderiv i (s : S2))) =
      algebraMap S2 K2 (s * MvPolynomial.pderiv i r - r * MvPolynomial.pderiv i (s : S2)) /
        algebraMap S2 K2 (s * s) := by
    simp only [smul_eq_mul, map_mul, map_sub]
    field_simp
  rw [this]
  exact div_mem_localSubring x _ _ (x.asIdeal.primeCompl.mul_mem s.2 s.2)

/-- The form `dx ∧ dy`: `ω D₁ D₂ = D₁x·D₂y − D₁y·D₂x`. -/
def form : Derivation ℚ K2 K2 →ₗ[K2] Derivation ℚ K2 K2 →ₗ[K2] K2 :=
  LinearMap.mk₂ K2 (fun D E => D (coord 0) * E (coord 1) - D (coord 1) * E (coord 0))
    (fun D D' E => by simp only [Derivation.add_apply]; ring)
    (fun c D E => by simp only [Derivation.smul_apply, smul_eq_mul]; ring)
    (fun D E E' => by simp only [Derivation.add_apply]; ring)
    (fun c D E => by simp only [Derivation.smul_apply, smul_eq_mul]; ring)

theorem form_apply (D E : Derivation ℚ K2 K2) :
    form D E = D (coord 0) * E (coord 1) - D (coord 1) * E (coord 0) := rfl

/-- `dx ∧ dy` is closed. -/
theorem form_closed (D₁ D₂ D₃ : Derivation ℚ K2 K2) :
    Derivation.cartanDifferential form D₁ D₂ D₃ = 0 := by
  simp only [Derivation.cartanDifferential, form_apply, Derivation.commutator_apply, map_sub,
    Derivation.leibniz, smul_eq_mul]
  ring

/-- `dx ∧ dy` is symplectic at every point of `𝔸²_ℚ`. -/
theorem isSymplecticTwoFormOn (x : Spec (.of S2)) :
    Derivation.IsSymplecticTwoFormOn form (localSubring x) := by
  have hc := algebraMap_mem_localSubring x
  refine ⟨fun D₁ D₂ h₁ h₂ => ?_, fun a ha => ?_⟩
  · rw [form_apply]
    exact sub_mem (mul_mem (h₁ _ (hc _)) (h₂ _ (hc _))) (mul_mem (h₁ _ (hc _)) (h₂ _ (hc _)))
  refine ⟨partialDeriv 1 a • partialDeriv 0 - partialDeriv 0 a • partialDeriv 1,
    fun b hb => ?_, fun D => ?_⟩
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    exact sub_mem (mul_mem (partialDeriv_mem 1 x ha) (partialDeriv_mem 0 x hb))
      (mul_mem (partialDeriv_mem 0 x ha) (partialDeriv_mem 1 x hb))
  · rw [form_apply, derivation_eq D a]
    simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, partialDeriv_coord]
    simp
    ring

/-- `dx ∧ dy` is regular on every resolution of `𝔸²_ℚ` (`x` and `y` are regular there). -/
theorem isRegularTwoFormOn_resolution (R : Resolution plane) (y : R.Y) :
    Derivation.IsRegularTwoFormOn form ((localSubring y).comap R.fieldEquiv.toRingHom) := by
  have hc (i : Fin 2) : coord i ∈ (localSubring y).comap R.fieldEquiv.toRingHom := by
    have := R.fieldEquiv_algebraMap y (algebraMap S2 _ (MvPolynomial.X i))
    rw [algebraMap_toStalk] at this
    exact ⟨_, this.symm⟩
  intro D₁ D₂ h₁ h₂
  rw [form_apply]
  exact sub_mem (mul_mem (h₁ _ (hc _)) (h₂ _ (hc _))) (mul_mem (h₁ _ (hc _)) (h₂ _ (hc _)))

/-- Beauville's smooth example: the affine plane `𝔸²_ℚ = Spec ℚ[x, y]` over `ℚ` with the form
`ω = dx ∧ dy`, `ω D₁ D₂ = D₁x·D₂y − D₁y·D₂x`. The Hamiltonian of `a` is `a_y ∂x − a_x ∂y`; on any
resolution `x` and `y` are regular, so `ω` is. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.symplecticSingularitiesPlaneRat :
    SymplecticSingularities plane where
  isSeparated := inferInstance
  isIntegrallyClosed x := isIntegrallyClosed_of_isLocalization (R := S2) _
    x.asIdeal.primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)
  form := form
  form_self D := by rw [form_apply]; ring
  form_closed := form_closed
  isSymplectic x _ := isSymplecticTwoFormOn x
  isRegular_resolution := isRegularTwoFormOn_resolution

/-- The affine plane over `ℚ` has symplectic singularities (with `ω = dx ∧ dy`). -/
theorem _root_.AlgebraicGeometry.Scheme.hasSymplecticSingularities_planeRat :
    HasSymplecticSingularities plane :=
  ⟨symplecticSingularitiesPlaneRat⟩

end

end AlgebraicGeometry.Scheme.PlaneRat

