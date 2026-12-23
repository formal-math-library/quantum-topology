import Canon.AlgebraicTopology.Localization.NilpotentGroup

universe u

open CategoryTheory PointedTopCat

namespace NilpotentGroupSanity

/-- The group `ℚ/ℤ`. -/
abbrev RatModInt : Type := ℚ ⧸ (Int.castAddHom ℚ).range

/-- A based map carries the basepoint to the basepoint. -/
theorem mapsTo_pt {X Y : PointedTopCat.{u}} (φ : X ⟶ Y) : Set.MapsTo φ.right.hom {X.pt} {Y.pt} := by
  rintro x rfl
  exact ConcreteCategory.congr_hom (Under.w φ) PUnit.unit

/-- Any two maps into a one-point space are based homotopic. -/
theorem basedHomotopic_of_subsingleton {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton Y] (f g : C(X, Y)) (x₀ : X) (y₀ : Y) :
    ContinuousMap.BasedHomotopic f g x₀ y₀ := by
  obtain rfl : f = g := ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
  exact ContinuousMap.HomotopicWith.refl f fun _ _ ↦ Set.mem_singleton_iff.2 (Subsingleton.elim _ _)

/-- A one-point space is T-local for every `T`. -/
theorem isTLocalSpace_of_subsingleton (T : Set ℕ) {Z : Type u} [TopologicalSpace Z]
    [Subsingleton Z] (z₀ : Z) : IsTLocalSpace T z₀ := by
  intro X Y _ _ _ _ _ _ _ _ x₀ y₀ ξ _
  exact ⟨fun g ↦ ⟨⟨ContinuousMap.const Y z₀, rfl⟩, basedHomotopic_of_subsingleton _ _ _ _⟩,
    fun _ _ _ ↦ basedHomotopic_of_subsingleton _ _ _ _⟩

/-- For an additive group `B`, unique `q`-divisibility of `Multiplicative B` is bijectivity of
multiplication by `q` on `B`. -/
theorem isUniquelyDivisibleBy_multiplicative_iff (B : Type u) [AddCommGroup B] (q : ℕ) :
    Group.IsUniquelyDivisibleBy (Multiplicative B) q ↔ Function.Bijective fun b : B => q • b :=
  Iff.rfl

/-- `ℤ` is not uniquely `q`-divisible for any prime `q`: `1` has no `q`-th root. -/
theorem not_isUniquelyDivisibleBy_int {q : ℕ} (hq : q.Prime) :
    ¬ Group.IsUniquelyDivisibleBy (Multiplicative ℤ) q := by
  rw [isUniquelyDivisibleBy_multiplicative_iff]
  intro h
  obtain ⟨n, hn⟩ := h.2 1
  simp only [nsmul_eq_mul] at hn
  have h1 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ⟨n, hn.symm⟩
  have := hq.one_lt
  omega

/-- `ℚ` is uniquely `q`-divisible for every `q ≠ 0`, in particular for every prime. -/
theorem isUniquelyDivisibleBy_rat {q : ℕ} (hq : q ≠ 0) :
    Group.IsUniquelyDivisibleBy (Multiplicative ℚ) q := by
  rw [isUniquelyDivisibleBy_multiplicative_iff]
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  refine ⟨fun a b hab => ?_, fun b => ⟨b / q, ?_⟩⟩
  · simp only [nsmul_eq_mul] at hab
    exact mul_left_cancel₀ hq' hab
  · simp only [nsmul_eq_mul]
    field_simp

/-- Every element of `ℚ/ℤ` has a half, but `ℚ/ℤ` is not uniquely `2`-divisible: `1/2` and `0`
have the same double. -/
theorem surjective_and_not_isUniquelyDivisibleBy_ratModInt :
    Function.Surjective (fun x : RatModInt => 2 • x) ∧
      ¬ Group.IsUniquelyDivisibleBy (Multiplicative RatModInt) 2 := by
  rw [isUniquelyDivisibleBy_multiplicative_iff]
  refine ⟨fun y => ?_, fun h => ?_⟩
  · induction y using QuotientAddGroup.induction_on with
    | H r =>
      refine ⟨((r / 2 : ℚ) : RatModInt), ?_⟩
      simp only [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
  · have hmem : (1 : ℚ) ∈ (Int.castAddHom ℚ).range := ⟨1, by simp⟩
    have e : (2 • ((1 / 2 : ℚ) : RatModInt)) = 2 • (0 : RatModInt) := by
      rw [← QuotientAddGroup.mk_nsmul, smul_zero, QuotientAddGroup.eq_zero_iff,
        show (2 • (1 / 2 : ℚ)) = 1 by norm_num]
      exact hmem
    have h0 := h.1 e
    rw [QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    change (n : ℚ) = 1 / 2 at hn
    have h3 : ((2 * n : ℤ) : ℚ) = 1 := by
      push_cast
      rw [hn]
      norm_num
    have h4 : 2 * n = 1 := by exact_mod_cast h3
    omega

/-- The trivial group is T-local for every set of primes `T`. -/
theorem isLocalAt_unit (T : Set ℕ) : Group.IsLocalAt T Unit :=
  ⟨inferInstance, fun _ _ _ =>
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨b, Subsingleton.elim _ _⟩⟩⟩

/-- For `T` the set of all primes, a group is T-local exactly when it is nilpotent. -/
theorem isLocalAt_univ_iff (G : Type u) [Group G] :
    Group.IsLocalAt Set.univ G ↔ Group.IsNilpotent G :=
  ⟨And.left, fun h => ⟨h, fun q _ hq => absurd (Set.mem_univ q) hq⟩⟩

/-- `ℤ` is T-local exactly when `T` contains every prime. -/
theorem isLocalAt_multiplicativeInt_iff (T : Set ℕ) :
    Group.IsLocalAt T (Multiplicative ℤ) ↔ ∀ p : ℕ, p.Prime → p ∈ T := by
  constructor
  · rintro ⟨-, h⟩ p hp
    by_contra hpT
    exact not_isUniquelyDivisibleBy_int hp (h p hp hpT)
  · intro h
    exact ⟨inferInstance, fun q hq hqT => absurd (h q hq) hqT⟩

/-- An abelian group is T-local as a nilpotent group exactly when it is T-local as an abelian
group. -/
theorem isLocalAt_multiplicative_iff (T : Set ℕ) (B : Type u) [AddCommGroup B] :
    Group.IsLocalAt T (Multiplicative B) ↔ AddCommGroup.IsLocalAt T B :=
  ⟨fun h q hq hqT => (isUniquelyDivisibleBy_multiplicative_iff B q).1 (h.2 q hq hqT),
    fun h => ⟨inferInstance, fun q hq hqT => (isUniquelyDivisibleBy_multiplicative_iff B q).2
      (h q hq hqT)⟩⟩

/-- The identity of a T-local group is a localization at `T`. -/
theorem isLocalizationAt_id {T : Set ℕ} {G : Type u} [Group G] (h : Group.IsLocalAt T G) :
    (MonoidHom.id G).IsLocalizationAt T :=
  ⟨h, fun _ _ _ ψ => ⟨ψ, MonoidHom.comp_id ψ, fun χ hχ => (MonoidHom.comp_id χ).symm.trans hχ⟩⟩

/-- The identity of `ℤ` is not a localization at `∅`: `ℤ` is not ∅-local. -/
theorem not_isLocalizationAt_id_int :
    ¬ (MonoidHom.id (Multiplicative ℤ)).IsLocalizationAt ∅ := fun h =>
  not_isUniquelyDivisibleBy_int Nat.prime_two (h.1.2 2 Nat.prime_two (by simp))

/-- The trivial homomorphism `1 → ℤ` is not a localization at the set of all primes, although
every homomorphism from the trivial group factors through it: the factorisation is not unique. -/
theorem not_isLocalizationAt_one_unit :
    ¬ (1 : Unit →* Multiplicative ℤ).IsLocalizationAt Set.univ := by
  rintro ⟨hH, hu⟩
  obtain ⟨χ, -, huniq⟩ := hu (Multiplicative ℤ) hH 1
  have h1 : MonoidHom.id (Multiplicative ℤ) = χ := huniq _ (MonoidHom.comp_one _)
  have h2 : (1 : Multiplicative ℤ →* Multiplicative ℤ) = χ := huniq _ (MonoidHom.one_comp _)
  have h3 := congrArg (fun ψ : Multiplicative ℤ →* Multiplicative ℤ =>
    (ψ (Multiplicative.ofAdd 1)).toAdd) (h1.trans h2.symm)
  simp at h3

/-- The target of a rationalization is uniquely divisible by every prime. -/
theorem isUniquelyDivisibleBy_of_isRationalization {G H : Type u} [Group G] [Group H]
    {φ : G →* H} (hφ : φ.IsRationalization) {q : ℕ} (hq : q.Prime) :
    Group.IsUniquelyDivisibleBy H q :=
  hφ.1.2 q hq (by simp)

/-- The identity of `ℤ` is not a rationalization. -/
theorem not_isRationalization_id_int : ¬ (MonoidHom.id (Multiplicative ℤ)).IsRationalization :=
  fun h => not_isUniquelyDivisibleBy_int Nat.prime_two
    (isUniquelyDivisibleBy_of_isRationalization h Nat.prime_two)

/-- The identity of `ℚ` is a rationalization. -/
theorem isRationalization_id_rat : (MonoidHom.id (Multiplicative ℚ)).IsRationalization :=
  isLocalizationAt_id ⟨inferInstance, fun _ hq _ => isUniquelyDivisibleBy_rat hq.ne_zero⟩

/-- The identity of the one-point space is a rationalization. -/
theorem isRationalization_id_punit :
    ContinuousMap.IsRationalization
      (⟨ContinuousMap.id PUnit.{u + 1}, rfl⟩ : ContinuousMap.BasedMap PUnit.unit PUnit.unit) := by
  refine ⟨isTLocalSpace_of_subsingleton _ _, ?_⟩
  intro n
  simp only [TopCat.ofHom_id]
  infer_instance

/-- Rationalization is localization at any set containing no primes, e.g. the non-primes: only
the primes of `T` matter, and for `T = ∅` the coefficients are `ℤ_∅ = ℚ`. -/
theorem isRationalization_iff_nonprimes {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (φ : ContinuousMap.BasedMap x₀ y₀) :
    ContinuousMap.IsRationalization φ ↔ ContinuousMap.IsTLocalization {n : ℕ | ¬ n.Prime} φ := by
  have h : Int.primeToSubmonoid {n : ℕ | ¬ n.Prime} = Int.primeToSubmonoid ∅ := by
    ext n
    simp only [Int.mem_primeToSubmonoid, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    exact ⟨fun h => ⟨h.1, fun _ _ h' => h'.elim⟩, fun h => ⟨h.1, fun _ hp hp' => (hp' hp).elim⟩⟩
  unfold ContinuousMap.IsRationalization ContinuousMap.IsTLocalization IsTLocalSpace
    TopCat.IsTLocalEquiv
  rw [h]

variable {T : Set ℕ} {L : CircleLocalization.{u} T}

/-- The identity of `X_T` is a cellular localization of the identity of `X`. -/
theorem isCellularLocalizationMap_id {X Y : PointedTopCat.{u}} (K : TCWComplex L Y)
    (φ : X ⟶ Y) : K.IsCellularLocalizationMap K φ φ (𝟙 X) (𝟙 Y) := by
  refine ⟨?_, fun q x hx => by simpa using hx⟩
  rw [Category.comp_id, Category.id_comp]
  exact ContinuousMap.HomotopicWith.refl _ (mapsTo_pt φ)

/-- When `X` is already a T-CW complex and `φ` is the identity, a cellular localization of `f`
is based homotopic to `f`. -/
theorem homotopic_of_isCellularLocalizationMap_id {Y Y' : PointedTopCat.{u}}
    (K : TCWComplex L Y) (K' : TCWComplex L Y') {f g : Y ⟶ Y'}
    (h : K.IsCellularLocalizationMap K' (𝟙 Y) (𝟙 Y') f g) : homotopic g f := by
  have h1 := h.1
  rwa [Category.id_comp, Category.comp_id] at h1

/-- When `X` is already a T-CW complex and `φ` is the identity, a cellular map `f` is its own
cellular localization. -/
theorem isCellularLocalizationMap_self {Y Y' : PointedTopCat.{u}} (K : TCWComplex L Y)
    (K' : TCWComplex L Y') (f : Y ⟶ Y')
    (hf : ∀ q, Set.MapsTo f.right.hom (K.skeletonLT q) (K'.skeletonLT q)) :
    K.IsCellularLocalizationMap K' (𝟙 Y) (𝟙 Y') f f := by
  refine ⟨?_, hf⟩
  rw [Category.id_comp, Category.comp_id]
  exact ContinuousMap.HomotopicWith.refl _ (mapsTo_pt f)

/-- A cellular localization restricts to a map of skeleta `Y^{q-1} → Y'^{q-1}` for every `q`. -/
theorem exists_restrict_skeleton {X X' Y Y' : PointedTopCat.{u}} (K : TCWComplex L Y)
    (K' : TCWComplex L Y') {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : K.IsCellularLocalizationMap K' φ φ' f g) (q : ℕ) :
    ∃ r : C(K.skeletonLT q, K'.skeletonLT q), ∀ x, (r x : Y'.right) = g.right.hom x :=
  ⟨⟨fun x => ⟨g.right.hom x, h.2 q x.2⟩,
    (g.right.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl⟩

end NilpotentGroupSanity

