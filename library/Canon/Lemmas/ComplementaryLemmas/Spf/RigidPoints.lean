import Canon.AlgebraicGeometry.RigidAnalytic.Basic
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Affinoid points

The affinoid space `Sp B` of a local algebra `B` with nilpotent maximal ideal is a point with ring
of functions `B`, and it is a rigid-analytic space. Examples are `Sp K` and the thickened point
`Sp K[ε]`, `ε² = 0`. The G-ringed space of continuous functions on a topological space is defined
on the way: over a discrete space it is a disjoint union of copies of `Sp K`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology MvPowerSeries MaximalSpectrum Filter

universe u

namespace ComplementaryLemmas.RigidPoints

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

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
/-- The unique point `(0)` of `MaxSpec K`. -/
def botPoint : MaximalSpectrum K :=
  ⟨⊥, Ideal.bot_isMaximal⟩

omit [IsUltrametricDist K] in
/-- On `MaxSpec K`, `|f(x)|` is the absolute value of `K`, and the point lies in `U(a/1)` iff
`|a| ≤ 1`.
-/
theorem botPoint_mem_rationalDomain_iff (a : K) :
    botPoint ∈ rationalDomain K ![a] 1 ↔ ‖a‖ ≤ 1 := by
  have key : ∀ b : K, residueNorm K (botPoint : MaximalSpectrum K) b = ‖b‖ := by
    intro b
    let _ := Ideal.Quotient.field (⊥ : Ideal K)
    exact spectralNorm_extends (L := K ⧸ (⊥ : Ideal K)) b
  simp only [rationalDomain, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_fin_one,
    forall_const, Set.mem_ofPred_eq, key, norm_one]

omit [IsUltrametricDist K] in
/-- The empty set is a rational domain: `U(1/0) = ∅`, since `|1(x)| = 1 > 0 = |0(x)|`.
-/
theorem isRationalDomain_empty (A : Type u) [CommRing A] [Algebra K A] :
    IsRationalDomain K (∅ : Set (MaximalSpectrum A)) := by
  refine ⟨1, ![1], 0, ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span (by simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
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
  ⟨0, ![], 1, by
    rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span
      (by simp only [Matrix.range_empty, insert_empty_eq, Set.mem_singleton_iff]),
    by ext x; simp only [Set.mem_univ, rationalDomain, IsEmpty.forall_iff, Set.ofPred_true]⟩

section Strong

variable {A : Type u} [CommRing A] [Algebra K A]

omit [IsUltrametricDist K] in
/-- `φ⁻¹` is monotone. -/
theorem preimageComap_mono {B : Type*} [CommRing B] (φ : A →+* B) {U V : Set (MaximalSpectrum A)}
    (h : U ⊆ V) : preimageComap φ U ⊆ preimageComap φ V :=
  fun _ ⟨x, hx, e⟩ => ⟨x, h hx, e⟩

/-- `∅` is strongly admissible in `Sp A` (covered by no rational domain): only affinoid `B` with
`MaxSpec B = ∅` map into it, so the landing hypothesis on affinoid maps matters.
-/
theorem isStronglyAdmissibleOpen_empty :
    IsStronglyAdmissibleOpen K (∅ : Set (MaximalSpectrum A)) := by
  refine ⟨∅, fun _ h => absurd h (Set.notMem_empty _), Set.sUnion_empty,
    fun B _ _ _ _ φ hφ => ⟨∅, Set.finite_empty, ?_, fun _ h => absurd h (Set.notMem_empty _)⟩⟩
  rw [Set.sUnion_empty, ← hφ]
  ext y
  simp only [Set.mem_empty_iff_false, preimageComap, AlgHom.toRingHom_eq_coe, false_and,
    exists_false, Set.ofPred_false]

/-- Every rational domain of `Sp A` is strongly admissible (the covering `{U}`, refined on `Sp B`
by `Sp B` itself): the strong G-topology is finer than the weak one.
-/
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

/-- An affinoid space `Sp A`, `A` affinoid, is a rigid-analytic space: `{Sp A}` is an admissible
covering, with the identity as chart.
-/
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
-/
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
    commutes' := fun r => by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
        MonoidHom.toOneHom_coe, MonoidHom.coe_coe, RingHom.coe_comp, RingHom.coe_coe,
        Subalgebra.coe_val, Function.comp_apply, SubalgebraClass.coe_algebraMap,
        MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        constantCoeff_C] }

/-- For `σ` empty, `K⟨⟩ = K`: the constant coefficient `K⟨⟩ → K` is a bijection, continuous for
the Gauss norm, with continuous inverse the structure map `K → K⟨⟩`.
-/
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
-/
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
-/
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
      exact ⟨algebraMap K _ r, by simp only [AlgHom.commutes, φ₀]⟩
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
-/
theorem pointAffinoidSpace_isRigidAnalytic :
    (pointAffinoidSpace K).toGRingedSpace.IsRigidAnalytic :=
  AffinoidSpace.isRigidAnalytic ⟨inferInstance, isAffinoidAlgebra_self⟩ _


section Discrete

variable {K : Type u} [NormedField K]

/-- The constant function `c` takes the value `c`. -/
theorem algebraMap_continuousMap_apply {T : Type u} [TopologicalSpace T] (c : K) (x : T) :
    algebraMap K C(T, K) c x = c := by
  rw [Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, mul_one]

variable [IsUltrametricDist K]

/-- An algebra that is a quotient of `K` carries an affinoid topology, for which `K` maps to it
continuously. -/
theorem exists_affinoid_of_surjective {B : Type u} [CommRing B] [Algebra K B]
    (h : Function.Surjective (algebraMap K B)) :
    ∃ _ : TopologicalSpace B, IsAffinoidAlgebra K B ∧ Continuous (algebraMap K B) := by
  let φ := (Algebra.ofId K B).comp (tateConstantCoeff K (Fin 0))
  have hφ : Function.Surjective φ := fun b => by
    obtain ⟨r, rfl⟩ := h b
    exact ⟨algebraMap K _ r, by simp only [AlgHom.commutes, φ]⟩
  let t : TopologicalSpace B := TopologicalSpace.coinduced φ inferInstance
  have hq : Topology.IsQuotientMap φ := ⟨⟨rfl⟩, hφ⟩
  refine ⟨t, ⟨0, φ, hq⟩, ?_⟩
  have : ⇑(algebraMap K B) = φ ∘ algebraMap K (MvPowerSeries.tateAlgebra K (Fin 0)) :=
    funext fun r => (φ.commutes r).symm
  rw [this]
  exact hq.continuous.comp (continuous_algebraMap_tateAlgebra _)

variable (K) in
/-- A disjoint union of copies of `Sp K` is rigid-analytic: the points are an admissible covering
by affinoid points. -/
theorem continuousGRingedSpace_isRigidAnalytic (T : Type u) [TopologicalSpace T]
    [DiscreteTopology T] : (continuousGRingedSpace K T).IsRigidAnalytic := by
  have := subsingleton_maximalSpectrum_field (K := K)
  obtain ⟨hso, hsc⟩ := strong_field (K := K)
  refine ⟨isSaturated_gTopologyOfTopologicalSpace T, Set.range fun b : T => ({b} : Set T),
    ⟨isOpen_univ, fun _ _ => isOpen_discrete _,
      Set.eq_univ_of_forall fun x => ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩, ?_⟩
  rintro _ ⟨b, rfl⟩
  let f : MaximalSpectrum K → T := fun _ => b
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨CommAlgCat.of K K, ⟨inferInstance, isAffinoidAlgebra_self⟩,
    pointAffinoidSpace K, f, hf, @Set.range_const _ _ ⟨botPoint⟩ b,
    fun V => iff_of_true (hso V) (isOpen_discrete _), fun V 𝒱 => (hsc V 𝒱).trans
      ⟨fun h => ⟨isOpen_discrete _, fun _ _ => isOpen_discrete _,
        (Set.image_sUnion (f := f)).symm.trans (congrArg (f '' ·) h)⟩,
        fun h => Set.image_injective.2 hf ((Set.image_sUnion (f := f)).trans h.2.2)⟩, ?_⟩
  let g : ∀ U : Set T, C((f ⁻¹' U : Set _), U) := fun U =>
    ⟨fun x => ⟨b, x.2⟩, continuous_of_const fun _ _ => rfl⟩
  let α : (continuousGRingedSpace K T).presheaf ⟶ (Monotone.functor (f := Set.preimage f)
      fun _ _ h => Set.preimage_mono h).op ⋙ (pointAffinoidSpace K).presheaf :=
    { app U := CommAlgCat.ofHom (ContinuousMap.compRightAlgHom K K (g U.unop))
      naturality _ _ _ := rfl }
  refine ⟨α, fun V _ => ?_⟩
  have hb : Function.Bijective ((forget (CommAlgCat.{u} K)).map (α.app (op (f '' V)))) := by
    refine ⟨fun g₁ g₂ h => ContinuousMap.ext fun y => ?_,
      fun (k : C((f ⁻¹' (f '' V) : Set _), K)) => ?_⟩
    · obtain ⟨x, hx, hxy⟩ := y.2
      have e : y = ⟨f x, x, hx, rfl⟩ := Subtype.ext hxy.symm
      rw [e]
      exact congrArg (fun g : C((f ⁻¹' (f '' V) : Set _), K) => g ⟨x, ⟨x, hx, rfl⟩⟩) h
    · refine ⟨⟨fun y => k ⟨Classical.choose y.2,
        Classical.choose y.2, (Classical.choose_spec y.2).1, rfl⟩,
        continuous_of_discreteTopology⟩, ?_⟩
      exact ContinuousMap.ext fun x => congrArg k (Subsingleton.elim _ _)
  have : IsIso ((forget (CommAlgCat.{u} K)).map (α.app (op (f '' V)))) :=
    (isIso_iff_bijective _).2 hb
  exact isIso_of_reflects_iso (α.app (op (f '' V))) (forget (CommAlgCat.{u} K))

end Discrete

section Thickened

variable {K : Type u} [NormedField K] {B : Type u} [CommRing B] [Algebra K B]

/-- The ring `B` has one prime ideal. -/
theorem subsingleton_maximalSpectrum_of_local [IsLocalRing B] : Subsingleton (MaximalSpectrum B) :=
  ⟨fun x y => MaximalSpectrum.ext ((IsLocalRing.eq_maximalIdeal x.isMaximal).trans
    (IsLocalRing.eq_maximalIdeal y.isMaximal).symm)⟩

/-- Every subset of the point `MaxSpec B` is a rational domain. -/
theorem isRationalDomain_of_local [IsLocalRing B] (U : Set (MaximalSpectrum B)) :
    IsRationalDomain K U := by
  have := subsingleton_maximalSpectrum_of_local (B := B)
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isRationalDomain_empty B
  · obtain rfl : U = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    exact isRationalDomain_univ B

/-- Every subset of the point `MaxSpec B` is open. -/
theorem isOpen_of_local [IsLocalRing B] (U : Set (MaximalSpectrum B)) : IsOpen U :=
  haveI := subsingleton_maximalSpectrum_of_local (B := B)
  isOpen_discrete U

variable (K B) in
/-- Restriction of functions with values in an algebra. -/
def restrictHom {T : Type u} {U V : Set T} (h : V ⊆ U) : (U → B) →ₐ[K] (V → B) where
  toFun f := f ∘ Set.inclusion h
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable (K) in
/-- The presheaf of all functions with values in an algebra. -/
def functionPresheaf (T : Type u) (B : Type u) [CommRing B] [Algebra K B] :
    (Set T)ᵒᵖ ⥤ CommAlgCat.{u} K where
  obj U := CommAlgCat.of K (U.unop → B)
  map i := CommAlgCat.ofHom (restrictHom K B i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functions glue. -/
theorem functionPresheaf_isSheafFor {T : Type u} {U : Set T} {𝒰 : Set (Set T)} (hU : ⋃₀ 𝒰 = U) :
    Presieve.IsSheafFor (functionPresheaf K T B ⋙ forget _) fun V (_ : V ⟶ U) => V ∈ 𝒰 := by
  intro x hx
  have hle : ∀ V ∈ 𝒰, V ≤ U := fun V hV => hU ▸ Set.subset_sUnion_of_mem hV
  have hc : ∀ u : U, ∃ V ∈ 𝒰, u.1 ∈ V := fun u => hU.ge u.2
  choose c hc hmem using hc
  have key : ∀ (V W : Set T) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰) (f : V ⟶ U) (g : W ⟶ U) (y : T)
      (hyV : y ∈ V) (hyW : y ∈ W),
      (x f hV : V → B) ⟨y, hyV⟩ = (x g hW : W → B) ⟨y, hyW⟩ := by
    intro V W hV hW f g y hyV hyW
    have h := hx (homOfLE (Set.singleton_subset_iff.2 hyV)) (homOfLE
      (Set.singleton_subset_iff.2 hyW)) (f₁ := f) (f₂ := g) hV hW (Subsingleton.elim _ _)
    exact congrFun (a := (⟨y, rfl⟩ : ({y} : Set T))) h
  refine ⟨fun u => (x (homOfLE (hle _ (hc u))) (hc u) : c u → B) ⟨u.1, hmem u⟩,
    fun V f hV => ?_, fun t ht => ?_⟩
  · exact funext fun v => key _ _ _ _ _ _ _ _ _
  · exact funext fun u => congrFun (a := (⟨u.1, hmem u⟩ : c u)) (ht _ (hc u))

variable [IsUltrametricDist K] [IsLocalRing B]

omit [IsUltrametricDist K] in
/-- The constant functions `B → (U → B)` on a subset of the point `MaxSpec B`: all functions. -/
theorem surjective_const (U : Set (MaximalSpectrum B)) (ι : B →ₐ[K] (U → B))
    (hι : ∀ b u, ι b u = b) : Function.Surjective ι := by
  have := subsingleton_maximalSpectrum_of_local (B := B)
  intro f
  rcases isEmpty_or_nonempty U with h | ⟨⟨u⟩⟩
  · exact ⟨0, funext fun u => (h.false u).elim⟩
  · exact ⟨f u, funext fun v => (hι _ _).trans (congrArg f (Subsingleton.elim _ _))⟩

/-- The universal property of `Sp B` on a subset `U` of its point. -/
theorem local_isUniversal {n : ℕ} (π : tateAlgebra K (Fin n) →ₐ[K] B) (hπ : Function.Surjective π)
    (U : Set (MaximalSpectrum B)) (ι : B →ₐ[K] (U → B)) (hι : ∀ b u, ι b u = b) :
    (∃ t : TopologicalSpace (U → B), @IsAffinoidAlgebra K _ _ (U → B) _ _ t) ∧
    (∀ y : MaximalSpectrum (U → B), ∃ x ∈ U, x.asIdeal = y.asIdeal.comap ι) ∧
    ∀ (C : Type u) [CommRing C] [Algebra K C] [TopologicalSpace C] [IsAffinoidAlgebra K C]
      (φ : B →ₐ[K] C), (∀ y : MaximalSpectrum C, ∃ x ∈ U, x.asIdeal = y.asIdeal.comap φ) →
        ∃! ψ : (U → B) →ₐ[K] C, ψ.comp ι = φ := by
  have := subsingleton_maximalSpectrum_of_local (B := B)
  have hs := surjective_const U ι hι
  refine ⟨?_, fun y => ?_, fun C _ _ _ _ φ hφ => ?_⟩
  · let t : TopologicalSpace (U → B) := TopologicalSpace.coinduced (ι.comp π) inferInstance
    exact ⟨t, @IsAffinoidAlgebra.mk K _ _ (U → B) _ _ t ⟨n, ι.comp π,
      @Topology.IsQuotientMap.mk _ _ _ t (ι.comp π) (@Topology.IsCoinducing.mk _ _ _ t _ rfl)
        (hs.comp hπ)⟩⟩
  · have hU : U.Nonempty := by
      by_contra hU
      rw [Set.not_nonempty_iff_eq_empty] at hU
      subst hU
      apply y.isMaximal.ne_top
      rw [Ideal.eq_top_iff_one, Subsingleton.elim (1 : (∅ : Set (MaximalSpectrum B)) → B) 0]
      exact y.asIdeal.zero_mem
    obtain ⟨x, hx⟩ := hU
    have := y.isMaximal
    have hm : (y.asIdeal.comap ι).IsMaximal := Ideal.comap_isMaximal_of_surjective ι hs
    exact ⟨x, hx, congrArg MaximalSpectrum.asIdeal (Subsingleton.elim x ⟨_, hm⟩)⟩
  · have huniq : ∀ ψ₁ ψ₂ : (U → B) →ₐ[K] C, ψ₁.comp ι = φ → ψ₂.comp ι = φ → ψ₁ = ψ₂ :=
      fun ψ₁ ψ₂ h₁ h₂ => AlgHom.ext fun z => by
        obtain ⟨r, rfl⟩ := hs z
        exact (AlgHom.congr_fun h₁ r).trans (AlgHom.congr_fun h₂ r).symm
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have : IsEmpty (MaximalSpectrum C) := ⟨fun y => by obtain ⟨_, h, -⟩ := hφ y; exact h⟩
      have := subsingleton_of_isEmpty_maximalSpectrum C inferInstance
      exact ⟨algHomToSubsingleton _ _, AlgHom.ext fun _ => Subsingleton.elim _ _,
        fun ψ hψ => huniq _ _ hψ (AlgHom.ext fun _ => Subsingleton.elim _ _)⟩
    · let e : (U → B) →ₐ[K] B := Pi.evalAlgHom K _ (⟨x, hx⟩ : U)
      have he : (φ.comp e).comp ι = φ := AlgHom.ext fun b => congrArg φ (hι b ⟨x, hx⟩)
      exact ⟨φ.comp e, he, fun ψ hψ => huniq _ _ hψ he⟩

/-- If the elements of the maximal ideal of `B` are nilpotent, every subset of `MaxSpec B` is
strongly admissible, and so is every covering. -/
theorem strong_of_local (hB : ∀ b : B, ¬ IsUnit b → IsNilpotent b) :
    (∀ V : Set (MaximalSpectrum B), IsStronglyAdmissibleOpen K V) ∧
      ∀ (V : Set (MaximalSpectrum B)) 𝒱, IsStronglyAdmissibleCovering K V 𝒱 ↔ ⋃₀ 𝒱 = V := by
  have := subsingleton_maximalSpectrum_of_local (B := B)
  refine strong_of_finite isRationalDomain_of_local fun C _ _ φ x => ?_
  have : preimageComap φ.toRingHom {x} = Set.univ := Set.eq_univ_of_forall fun y =>
    ⟨x, rfl, x.isMaximal.eq_of_le (Ideal.comap_ne_top _ y.isMaximal.ne_top) fun b hb => by
      have hn := hB b fun hu => x.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hb hu)
      obtain ⟨k, hk⟩ := hn
      have hy := y.isMaximal.isPrime
      refine hy.mem_of_pow_mem k ?_
      rw [← map_pow, hk, map_zero]
      exact y.asIdeal.zero_mem⟩
  rw [this]
  exact isRationalDomain_univ C

/-- The affinoid space `Sp B` of a local algebra `B`, a quotient of a Tate algebra whose maximal
ideal consists of nilpotent elements: a point with ring of functions `B`. -/
def localAffinoidSpace {n : ℕ} (π : tateAlgebra K (Fin n) →ₐ[K] B) (hπ : Function.Surjective π)
    (hB : ∀ b : B, ¬ IsUnit b → IsNilpotent b) : AffinoidSpace K B where
  gTopology := gTopologyOfTopologicalSpace (MaximalSpectrum B)
  isSaturated := isSaturated_gTopologyOfTopologicalSpace _
  isAdmissibleOpen_iff U := iff_of_true (isOpen_of_local U) ((strong_of_local hB).1 U)
  isAdmissibleCovering_iff U 𝒰 :=
    (isAdmissibleCovering_iff_of_isOpen isOpen_of_local U 𝒰).trans
      ((strong_of_local hB).2 U 𝒰).symm
  presheaf := functionPresheaf K (MaximalSpectrum B) B
  isSheafFor h := functionPresheaf_isSheafFor h.2.2
  globalSections :=
    haveI := subsingleton_maximalSpectrum_of_local (B := B)
    letI : Unique (Set.univ : Set (MaximalSpectrum B)) :=
      ⟨⟨⟨⟨IsLocalRing.maximalIdeal B, inferInstance⟩, trivial⟩⟩,
        fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    (AlgEquiv.funUnique K (Set.univ : Set (MaximalSpectrum B)) B).symm
  isUniversal U _ := local_isUniversal π hπ U _ fun _ _ => rfl

/-- The affinoid point `Sp B` is a rigid-analytic space. -/
theorem localAffinoidSpace_isRigidAnalytic {n : ℕ} (π : tateAlgebra K (Fin n) →ₐ[K] B)
    (hπ : Function.Surjective π) (hB : ∀ b : B, ¬ IsUnit b → IsNilpotent b) :
    (localAffinoidSpace π hπ hB).toGRingedSpace.IsRigidAnalytic :=
  let t : TopologicalSpace B := TopologicalSpace.coinduced π inferInstance
  AffinoidSpace.isRigidAnalytic ⟨t, ⟨n, π, ⟨⟨rfl⟩, hπ⟩⟩⟩ _

end Thickened

section DualNumbers

variable (K : Type u) [NormedField K]

/-- The value and the derivative of a power series at the origin, as a dual number. -/
def jet : MvPowerSeries (Fin 1) K →ₐ[K] DualNumber K where
  toFun f := TrivSqZeroExt.inl (constantCoeff f) + TrivSqZeroExt.inr (coeff (Finsupp.single 0 1) f)
  map_one' := by
    ext
    · simp
    · simp [coeff_one]
  map_mul' f g := by
    ext
    · simp
    · have h : Finset.antidiagonal (Finsupp.single (0 : Fin 1) 1) =
          {(0, Finsupp.single 0 1), (Finsupp.single 0 1, 0)} := by
        rw [Finsupp.antidiagonal_single,
          show Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} from rfl]
        simp
      simp [coeff_mul, h, mul_comm]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
  commutes' c := by
    ext
    · simp [MvPowerSeries.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [MvPowerSeries.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl, coeff_C]

variable [IsUltrametricDist K]

/-- The value and the derivative at the origin, from the Tate algebra onto the dual numbers. -/
def tateJet : tateAlgebra K (Fin 1) →ₐ[K] DualNumber K :=
  (jet K).comp (tateAlgebra K (Fin 1)).val

/-- Every dual number is the value and derivative at the origin of a polynomial. -/
theorem tateJet_surjective : Function.Surjective (tateJet K) := by
  intro z
  let T : tateAlgebra K (Fin 1) :=
    ⟨monomial (Finsupp.single 0 1) 1, isRestricted_monomial (1 : Fin 1 → ℝ) _ _⟩
  refine ⟨algebraMap K _ z.fst + z.snd • T, ?_⟩
  rw [map_add, map_smul, AlgHom.commutes]
  change _ + z.snd • jet K (monomial (Finsupp.single 0 1) 1) = z
  ext
  · have h : constantCoeff (monomial (Finsupp.single (0 : Fin 1) 1) (1 : K)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg]
      exact (Finsupp.single_ne_zero.2 one_ne_zero).symm
    simp [jet, TrivSqZeroExt.algebraMap_eq_inl, h]
  · simp [jet, TrivSqZeroExt.algebraMap_eq_inl]

/-- The thickened point `Sp K[ε]`, `ε² = 0`. -/
def thickenedPoint : GRingedSpace K :=
  (localAffinoidSpace (tateJet K) (tateJet_surjective K) fun b hb =>
    (TrivSqZeroExt.isUnit_or_isNilpotent b).resolve_left hb).toGRingedSpace

/-- The thickened point is a rigid-analytic space. -/
theorem thickenedPoint_isRigidAnalytic : (thickenedPoint K).IsRigidAnalytic :=
  localAffinoidSpace_isRigidAnalytic _ _ _

/-- Not every function on the thickened point is constant. -/
theorem not_surjective_algebraMap_thickenedPoint :
    ¬ Function.Surjective (algebraMap K ((thickenedPoint K).presheaf.obj (op Set.univ))) := by
  intro h
  obtain ⟨c, hc⟩ := h (fun _ => DualNumber.eps)
  have h1 : algebraMap K (DualNumber K) c = DualNumber.eps :=
    congrFun (a := ⟨⟨IsLocalRing.maximalIdeal (DualNumber K), inferInstance⟩, trivial⟩) hc
  have h2 := congrArg TrivSqZeroExt.snd h1
  rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, DualNumber.snd_eps] at h2
  exact zero_ne_one h2

end DualNumbers

end ComplementaryLemmas.RigidPoints
