/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.FHT.Twisting.Exists
import Canon.Lemmas.KTheory.Transgression.ClassExists
import Canon.Lemmas.KTheory.Transgression.GroupFilling
import Canon.Lemmas.KTheory.Transgression.LevelExists
import Canon.Lemmas.KTheory.Transgression.Onto
import Canon.Lemmas.KTheory.Transgression.SpecialUnitaryLevel
import Canon.Lemmas.Topology.GSpace.ExistsUniversalFree
import Canon.Lemmas.Verlinde.TypeA1
import Canon.Lie.CompactForm.Sanity
import Canon.FurtherNotions.LevelCoordinates

/-!
# Tests for the coordinates of a level

* Each class in `H⁴(BG; ℤ)` has exactly one family of coordinates, these are additive, and every
  family of integers occurs.
* They are the coordinates that the monodromies of the transgressed twisting on the maximal torus
  have.
* The level is a quadratic form: on the circle `exp (i t) ↦ exp (i m t θ_j^∨)` it is `m ^ 2 k j`
  times the square of the generator.
* `SU(2)` has a universal free space. On its orbit space minus the second Chern class of the standard
  representation has the coordinate `1`, and its multiple by `m` the coordinate `m` alone.
* On `U(2)`, for a family of factors with an empty one, and for a Cartan subalgebra whose highest
  coroots generate no circle in `G`, no class has coordinates.
-/

noncomputable section

open AlgebraicTopology CategoryTheory KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling
  QuantumGroup TopGSpace
open scoped Matrix.Norms.L2Operator

namespace Supplements.LevelCoordinatesSanity

section Circle

open CircleUniversalSphere CircleClassifying

/-- The generator pulls back to `m` times itself along `z ↦ z ^ m`. -/
theorem map_chern (m : ℤ) {f : C(space.obj.V, space.obj.V)}
    {g : C(Action.orbitSpace.obj space.obj, Action.orbitSpace.obj space.obj)}
    (hf : ∀ z x, f ((space.obj.ρ z).hom x) = (space.obj.ρ (z ^ m)).hom (f x))
    (hg : ∀ x, g (Action.orbitProjection space.obj x) = Action.orbitProjection space.obj (f x)) :
    singularCohomologyB.map ℤ ℤ 2 g chern = m • chern := by
  obtain ⟨i, hi⟩ := exists_eq_zsmul_chern (singularCohomologyB.map ℤ ℤ 2 g chern)
  have := isUniversalFree.2
  obtain ⟨e⟩ : Nonempty Point := inferInstance
  let A := transgression space isUniversalFree 1 chern
  let f' : C(Point, Point) := f
  have k₁ : ∀ x : Point, singularCohomologyOneCircle ℤ ℤ
      (singularCohomologyB.map ℤ ℤ 1 (fibreMap x) A) = 1 :=
    singularCohomologyOneCircle_transgression_chern
  let κ := conjugationMap (zpowGroupHom m) (continuous_zpow m) f hf
  have k₂ : singularCohomologyB.map ℤ ℤ 1 κ A = i • A := by
    have hi' : singularCohomologyB.map ℤ ℤ (1 + 1) g chern =
      i • (chern : singularCohomologyB ℤ (Action.orbitSpace.obj space.obj) ℤ (1 + 1)) := hi
    rw [map_transgression (zpowGroupHom m) (continuous_zpow m) f hf isUniversalFree
      isUniversalFree g hg 1 chern, hi', map_zsmul]
  have k₃ : singularCohomologyB.map ℤ ℤ 1 (fibreMap e) (singularCohomologyB.map ℤ ℤ 1 κ A) =
      singularCohomologyB.map ℤ ℤ 1 (Circle.zpowMap m)
        (singularCohomologyB.map ℤ ℤ 1 (fibreMap (f' e)) A) := by
    rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
    rfl
  have k₄ := congrArg (singularCohomologyOneCircle ℤ ℤ) k₃
  rw [singularCohomologyOneCircle_map_zpow, k₁, k₂, map_zsmul, map_zsmul, k₁, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one] at k₄
  rw [hi, k₄]

variable {G : Type} [Group G] [TopologicalSpace G] {EG : TopGSpace G} {σ : Circle →* G}
  {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4}

/-- A map of universal spaces over a homomorphism of the circle, with the map of the orbits. -/
theorem exists_map_circle [ContractibleSpace EG.obj.V] (hσ : Continuous σ) :
    ∃ (f : C(space.obj.V, EG.obj.V))
      (g : C(Action.orbitSpace.obj space.obj, Action.orbitSpace.obj EG.obj)),
      (∀ z x, f ((space.obj.ρ z).hom x) = (EG.obj.ρ (σ z)).hom (f x)) ∧
      ∀ x, g (Action.orbitProjection space.obj x) = Action.orbitProjection EG.obj (f x) := by
  have : ContractibleSpace (restrictAlong σ hσ EG).obj.V := ‹ContractibleSpace EG.obj.V›
  obtain ⟨F⟩ := isUniversalFree.1.nonempty_hom (restrictAlong σ hσ EG)
  have hf : ∀ z x, F.hom.hom.hom ((space.obj.ρ z).hom x) = (EG.obj.ρ (σ z)).hom (F.hom.hom.hom x) :=
    fun z x => Action.hom_apply_smul F z x
  exact ⟨F.hom.hom.hom, ⟨Quot.map F.hom.hom.hom fun x y ⟨z, hz⟩ => ⟨σ z, by
      rw [← hz]
      exact (hf z x).symm⟩,
    isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp F.hom.hom.hom.continuous)⟩,
    hf, fun _ => rfl⟩

/-- A circle has at most one level. -/
theorem isCircleLevel_unique [ContractibleSpace EG.obj.V] (hσ : Continuous σ) {m m' : ℤ}
    (h : IsCircleLevel σ EG lam m) (h' : IsCircleLevel σ EG lam m') : m = m' := by
  obtain ⟨f, g, hf, hg⟩ := exists_map_circle (EG := EG) hσ
  exact (existsUnique_zsmul_cup isUniversalFree exists_eq_zsmul_chern _).unique
    (h space isUniversalFree f g hf hg chern exists_eq_zsmul_chern)
    (h' space isUniversalFree f g hf hg chern exists_eq_zsmul_chern)

/-- On the `m`-th power of a circle the level is `m ^ 2` times as big. -/
theorem isCircleLevel_zpow [ContractibleSpace EG.obj.V] (hσ : Continuous σ) {k : ℤ}
    (h : IsCircleLevel σ EG lam k) (m : ℤ) :
    IsCircleLevel (σ.comp (zpowGroupHom m)) EG lam (m ^ 2 * k) := by
  have := isUniversalFree.2
  have hσ' : Continuous (σ.comp (zpowGroupHom m)) := hσ.comp (continuous_zpow m)
  obtain ⟨l, hl⟩ := exists_isCircleLevel (EG := EG) hσ' lam
  obtain ⟨f, g, hf, hg⟩ := exists_map_circle (EG := EG) hσ
  obtain ⟨f', g', hf', hg'⟩ := exists_map_circle (σ := zpowGroupHom m) (EG := space)
    (continuous_zpow m)
  have h₁ := hl space isUniversalFree (f.comp f') (g.comp g')
    (fun z x => (congrArg f (hf' z x)).trans (hf _ _)) (fun x => (congrArg g (hg' x)).trans (hg _))
    chern exists_eq_zsmul_chern
  rw [← singularCohomologyB.map_map, h space isUniversalFree f g hf hg chern exists_eq_zsmul_chern,
    map_zsmul] at h₁
  have h₂ : singularCohomologyB.map ℤ ℤ 4 g'
      (cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) chern chern) =
        (m * m) • cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) chern chern := by
    refine (singularCohomologyB.map_cupProductB g' chern chern).trans ?_
    rw [map_chern m hf' hg', zsmul_cup, map_zsmul, smul_smul]
  rw [h₂, smul_smul] at h₁
  rwa [pow_two, mul_comm, (existsUnique_zsmul_cup isUniversalFree exists_eq_zsmul_chern _).unique
    rfl h₁]

end Circle

section General

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} {I : J → Type}
  [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}
  {EG : TopGSpace G} {lam lam' : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4}
  {k k' : J → ℤ}

/-- A circle subgroup is determined by its generator. -/
theorem circle_unique {σ σ' : Circle →* G} {M : ℝ → Matrix n n ℂ}
    (h : ∀ t : ℝ, toMatrix G (σ (Circle.exp t)) = M t)
    (h' : ∀ t : ℝ, toMatrix G (σ' (Circle.exp t)) = M t) : σ = σ' :=
  MonoidHom.ext fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact toMatrix_injective ((h t).trans (h' t).symm)

/-- The coordinates of a level are unique. -/
theorem hasLevelCoordinates_unique (h : HasLevelCoordinates φ H C e EG lam k)
    (h' : HasLevelCoordinates φ H C e EG lam k') : k = k' := by
  funext j
  have := h.isUniversalFree.2
  obtain ⟨σ, hσ, hk⟩ := h.exists_circle j
  obtain ⟨σ', hσ', hk'⟩ := h'.exists_circle j
  obtain rfl := circle_unique hσ hσ'
  exact isCircleLevel_unique (continuous_of_toMatrix_exp hσ) hk hk'

/-- **Each level has exactly one family of coordinates.** -/
theorem existsUnique_hasLevelCoordinates [Fintype J]
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (hC : IsFactorDecomposition H b C e)
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    (hEG : IsUniversalFree G EG)
    (lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4) :
    ∃! k, HasLevelCoordinates φ H C e EG lam k :=
  let ⟨k, hk⟩ := exists_hasLevelCoordinates hG hC hT hEG lam
  ⟨k, hk, fun _ h => hasLevelCoordinates_unique h hk⟩

/-- **Every family of integers** is that of the coordinates of some level. -/
theorem exists_hasLevelCoordinates_eq [Fintype J]
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    (h : HasLevelCoordinates φ H C e EG lam k) (k' : J → ℤ) :
    ∃ lam', HasLevelCoordinates φ H C e EG lam' k' := by
  classical
  have hG := h.isCompactForm
  have hEG := h.isUniversalFree
  have : CompactSpace G := isCompact_iff_compactSpace.1 <|
    Topology.IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact
  obtain ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ, -, -, hτ⟩ :=
    exists_twisting_hasLevel ⟨h.isFactorDecomposition, hT⟩ hG k'
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨c, hc⟩ := exists_hasTwistingClass τ hEG
  obtain ⟨lam', rfl⟩ := exists_transgression_eq hEG
    (fun k hk => fillsBoundary_of_isSimplyConnectedCompactForm G φ hG k (Nat.le_of_lt_succ hk)) c
  obtain ⟨l, hl⟩ := exists_hasLevelCoordinates hG h.isFactorDecomposition hT hEG lam'
  exact ⟨lam', hasLevel_unique hτ (hasLevel_of_hasTwistingClass hT hEG hl hc) ▸ hl⟩

/-- **The coordinates on the maximal torus**: when the class of a twisting is the transgression of
the level, its monodromies on the maximal torus are those of the basic form with the coordinates. -/
theorem hasLevel_of_hasLevelCoordinates [Fintype J] [CompactSpace G] {K P : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) K P)
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    (h : HasLevelCoordinates φ H C e EG lam k)
    (hτ : HasTwistingClass τ EG (transgression EG h.isUniversalFree 3 lam)) :
    HasLevel φ H C e τ k := by
  classical
  exact hasLevel_of_hasTwistingClass hT h.isUniversalFree h hτ

open Classical in
/-- **The Cartan subalgebra is that of a maximal torus**: where the coroot of the highest root of a
factor, times `i`, is not in the Lie algebra of `G`, no class has coordinates. -/
theorem not_hasLevelCoordinates_of_notMem {j : J}
    (hj : Complex.I • φ (∑ i, ((C j).comark i : ℂ) • (rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H) ∉
      Gauge.lieAlgebra (matrixSubmonoid G)) : ¬ HasLevelCoordinates φ H C e EG lam k := fun h => by
  obtain ⟨σ, hσ, -⟩ := h.exists_circle j
  refine hj fun t => ?_
  rw [← Complex.coe_smul, smul_smul]
  exact hσ t ▸ ⟨_, (σ (Circle.exp t)).2, rfl⟩

/-- The coordinates of a sum of levels are the sums of the coordinates. -/
theorem hasLevelCoordinates_add (h : HasLevelCoordinates φ H C e EG lam k)
    (h' : HasLevelCoordinates φ H C e EG lam' k') :
    HasLevelCoordinates φ H C e EG (lam + lam') (k + k') := by
  refine ⟨h.isCompactForm, h.isFactorDecomposition, h.isUniversalFree, fun j => ?_⟩
  obtain ⟨σ, hσ, hk⟩ := h.exists_circle j
  obtain ⟨σ', hσ', hk'⟩ := h'.exists_circle j
  obtain rfl := circle_unique hσ hσ'
  refine ⟨σ, hσ, fun EU hEU f g hf hg c hc => ?_⟩
  rw [map_add, hk EU hEU f g hf hg c hc, hk' EU hEU f g hf hg c hc]
  exact (add_zsmul _ _ _).symm

open Classical in
/-- **The level is a quadratic form** on the coroots: on the `m`-th power of the circle of the
coroot of the highest root of a factor it is `m ^ 2` times the coordinate. -/
theorem quadratic (h : HasLevelCoordinates φ H C e EG lam k) (j : J) (m : ℤ) {σ : Circle →* G}
    (hσ : ∀ t : ℝ, toMatrix G (σ (Circle.exp t)) = NormedSpace.exp ((m * t * Complex.I : ℂ) •
      φ (∑ i, ((C j).comark i : ℂ) • (rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H))) :
    IsCircleLevel σ EG lam (m ^ 2 * k j) := by
  have := h.isUniversalFree.2
  obtain ⟨σ', hσ', hk⟩ := h.exists_circle j
  have e₁ : σ = σ'.comp (zpowGroupHom m) := circle_unique hσ fun t => by
    have e₂ : Circle.exp t ^ m = Circle.exp (m * t) := (Circle.exp_intCast_mul t m).symm
    change toMatrix G (σ' (Circle.exp t ^ m)) = _
    rw [e₂, hσ']
    push_cast
    rfl
  rw [e₁]
  exact isCircleLevel_zpow (continuous_of_toMatrix_exp hσ') hk m

end General

section SpecialUnitary

open KhovanovB LieAlgebra.Sl2Chevalley QuantumGroup.CartanDatum SU2Torus SpecialUnitaryLevel
  StableMappingClass.Recon

/-- The group `SU(2)` has one simple factor, of type `A₁`. -/
theorem isFactorDecomposition_su :
    IsFactorDecomposition (cartan ℂ) base (fun _ : Fin 1 => typeA 1) numbering where
  isFiniteType _ := typeA1_isFiniteType_and_isIndecomposable.1
  isIndecomposable _ := typeA1_isFiniteType_and_isIndecomposable.2
  pairing_eq j i i' := by
    rw [Subsingleton.elim i' i, RootPairing.pairing_same, Verlinde.TypeA1.cartan_apply]
    norm_num
  pairing_eq_zero j j' i i' hj := absurd (Subsingleton.elim j j') hj

/-- The comark of type `A₁` is `1`. -/
theorem sum_comark_smul {d : DecidableEq (Fin 1)} {M : Type} [AddCommGroup M] [Module ℂ M]
    (v : Fin 1 → M) : ∑ i, (@comark (Fin 1) _ d (typeA 1) i : ℂ) • v i = v 0 := by
  have h : (typeA 1).comark 0 = 1 := by
    rw [comark, Verlinde.TypeA1.corootPairing_highestRoot]
    simp
  have h' : @comark (Fin 1) _ d (typeA 1) 0 = 1 := by convert h
  rw [Fin.sum_univ_one, h', Nat.cast_one, one_smul]

/-- The class `lam` of `BSU(2)` is minus the second Chern class of the standard representation: the
pull-back along the map to `BU(2)` that an equivariant map `ESU(2) → EU(2)` to Milnor's join
induces. -/
def IsNegChernTwo (EG : TopGSpace su)
    (lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4) : Prop :=
  ∃ (f : C(EG.obj.V, MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ)))
    (g : C(Action.orbitSpace.obj EG.obj, MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)))
    (c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2)
    (c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4),
    (∀ u x, f ((EG.obj.ρ u).hom x) = (u : Matrix.unitaryGroup (Fin 2) ℂ) • f x) ∧
    (∀ x, g (Action.orbitProjection EG.obj x) = MilnorJoin.proj _ (f x)) ∧
    IsUnitaryChernClasses c₁ c₂ ∧ lam = singularCohomologyB.map ℤ ℤ 4 g (-c₂)

/-- **The level one of `SU(2)`** is minus the second Chern class of the standard representation: its
multiple by `m` has the coordinate `m`. -/
theorem hasLevelCoordinates_su {EG : TopGSpace su} (hEG : IsUniversalFree su EG) :
    (∃ lam, IsNegChernTwo EG lam) ∧ ∀ lam, IsNegChernTwo EG lam → ∀ m : ℤ, HasLevelCoordinates incl
      (cartan ℂ) (fun _ : Fin 1 => typeA 1) numbering EG (m • lam) fun _ => m := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, g, hf, hg⟩ := exists_map_milnorJoin su.subtype continuous_subtype_val hEG.1
    exact ⟨_, f, g, _, _, hf, hg, (isUnitaryChernClasses_iff _ _).2 ⟨rfl, rfl⟩, rfl⟩
  rintro _ ⟨f, g, c₁, c₂, hf, hg, h, rfl⟩ m
  refine ⟨?_, isFactorDecomposition_su, hEG, fun j => ⟨diagonal, fun t => ?_, ?_⟩⟩
  · rw [matrixSubmonoid_su]
    exact CompactFormSanity.isSimplyConnectedCompactForm_specialUnitaryGroup_two
  · exact (toMatrix_diagonal t ⟨j, 0⟩).trans (congrArg
      (fun v : cartan ℂ => NormedSpace.exp ((t * Complex.I : ℂ) • incl v))
      (sum_comark_smul fun i =>
        (rootSystem (cartan ℂ)).coroot (numbering ⟨j, i⟩ : (cartan ℂ).root)).symm)
  · intro EU hEU f' g' hf' hg' c hc
    rw [map_zsmul, map_neg_chernTwo hf hg h hEU hf' hg' hc]

/-- **Example**: a universal free space of `SU(2)` exists, and on its orbit space the level one has
the coordinate `1`. -/
theorem exists_levelOne_su : ∃ (EG : TopGSpace su)
    (lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4), IsNegChernTwo EG lam ∧
      HasLevelCoordinates incl (cartan ℂ) (fun _ : Fin 1 => typeA 1) numbering EG lam
        fun _ => 1 := by
  have h := CompactFormSanity.isSimplyConnectedCompactForm_specialUnitaryGroup_two.isCompact
  rw [← matrixSubmonoid_su] at h
  have : CompactSpace su :=
    isCompact_iff_compactSpace.1 (Topology.IsInducing.subtypeVal.isCompact_iff.2 h)
  obtain ⟨EG, hEG⟩ := exists_isUniversalFree su
  obtain ⟨⟨lam, hlam⟩, h₁⟩ := hasLevelCoordinates_su hEG
  exact ⟨EG, lam, hlam, one_zsmul lam ▸ h₁ lam hlam 1⟩

/-- **The multiples of the level one**: the multiple by `m` has the coordinate `m` and no other. -/
theorem hasLevelCoordinates_su_iff {EG : TopGSpace su} (hEG : IsUniversalFree su EG)
    {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4} (h : IsNegChernTwo EG lam)
    (m : ℤ) (k : Fin 1 → ℤ) : HasLevelCoordinates incl (cartan ℂ) (fun _ : Fin 1 => typeA 1)
      numbering EG (m • lam) k ↔ k = fun _ => m :=
  have hm := (hasLevelCoordinates_su hEG).2 lam h m
  ⟨fun hk => hasLevelCoordinates_unique hk hm, fun hk => hk ▸ hm⟩

/-- **The group must be simply connected**: on `U(2)` no class has coordinates. -/
theorem not_hasLevelCoordinates_unitary
    {EG : TopGSpace (⊤ : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ))}
    (lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4) (k : Fin 1 → ℤ) :
    ¬ HasLevelCoordinates incl (cartan ℂ) (fun _ : Fin 1 => typeA 1) numbering EG lam k := by
  intro h
  have h₁ : (Complex.I • 1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ LinearMap.range incl := by
    have h₂ : (Complex.I • 1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Gauge.lieAlgebra (Matrix.unitaryGroup (Fin 2) ℂ) :=
      (Gauge.mem_lieAlgebra_unitaryGroup_iff _).2 (by simp)
    rw [h.isCompactForm.range_eq]
    exact Submodule.subset_span fun t => ⟨⟨_, h₂ t⟩, trivial, rfl⟩
  obtain ⟨x, hx⟩ := h₁
  have h₂ : (incl x).trace = 0 := x.2
  simp [hx] at h₂

/-- An extra factor without simple roots is not allowed. -/
theorem not_hasLevelCoordinates_emptyFactor (C : ∀ j : Fin 2, CartanDatum (Fin (![1, 0] j)))
    (e : (Σ j : Fin 2, Fin (![1, 0] j)) ≃ ↥base.support) {EG : TopGSpace su}
    (lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4) (k : Fin 2 → ℤ) :
    ¬ HasLevelCoordinates incl (cartan ℂ) C e EG lam k := fun h =>
  let ⟨i⟩ := (h.isFactorDecomposition.isIndecomposable 1).1
  i.elim0

end SpecialUnitary

end Supplements.LevelCoordinatesSanity

end
