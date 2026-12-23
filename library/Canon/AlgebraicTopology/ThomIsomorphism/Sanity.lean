/-
Tests for the Thom isomorphism with coefficients `ℤ/2`.
-/
import Canon.AlgebraicTopology.ThomIsomorphism
import Canon.Lemmas.FoundationalLemmas.Thom.EuclideanPoint
import Canon.Lemmas.FoundationalLemmas.Thom.SphereBase
import Canon.Lemmas.FoundationalLemmas.Thom.SphereLine
import Canon.Lemmas.FoundationalLemmas.Thom.TrivialLine
import Canon.Lemmas.RelativeCohomology.BundleSection
import Canon.Lemmas.RelativeCohomology.RelativeCupProduct
import Canon.Lemmas.RelativeCohomology.ThomMap
import Canon.Lemmas.RelativeCohomology.TrivialLineCup

/-!
# Tests for `Bundle.IsModTwoThomMap`

* The deleted space is the complement of the zero section.
* At most one map is the Thom isomorphism of a bundle; when `u` is a fundamental cohomology
  class and the only one, the Thom isomorphism is the map given by the formula
  `φ x = π^* x ∪ u`; without a fundamental cohomology class, or with two of them, no map is the
  Thom isomorphism.
* Any rank, any base: the Thom isomorphism is injective in degree `0`; the projection induces a
  bijection `π^* : H^k(B) → H^k(E)`, so the Thom isomorphism is bijective exactly when the cup
  product with the fundamental cohomology class is; for a line bundle `φ 1` is the fundamental
  cohomology class.
* The trivial line bundle over a path-connected base: the map `x ↦ π^* x ∪ u`, for the step
  class `u` of the fibre coordinate, is the Thom isomorphism; `φ 1` is this class, `φ` is
  bijective in degree `0` and injective in every degree, and the zero map is not the Thom
  isomorphism.  Over every base this Thom isomorphism is bijective in every degree, and over the
  two-sphere it is not zero in degree `2`.
* The number `n` has to be the rank: the relation holds only when the model fibre has dimension
  `n`, over any base; for the trivial line bundle and `n ≠ 1`, and for a bundle of rank `0` and
  `n ≠ 0`, there is not even a fundamental cohomology class in degree `n`.  The trivial bundle
  of rank `0`.
* Two lines, a bundle over a base that is not connected: the map of the step class of the fibre
  coordinate is the Thom isomorphism and `φ 1` is not zero on either line, while the map of a
  class that is zero on one of the two lines is not the Thom isomorphism.
* Every rank over a point, and a plane bundle that is not trivial, the tautological bundle over
  the Riemann sphere: the Thom isomorphism exists in every degree and is bijective in degree `0`.
-/

namespace Bundle

universe u v

open AlgebraicTopology AlgebraicTopology.relativeCohomology

section Deleted

variable {B : Type u} (F : Type u) (E : B → Type u) [∀ b, Zero (E b)]

/-- The deleted space is the complement of the zero section. -/
theorem isModTwoThomMap_deletedSpace_eq_compl_range_zeroSection :
    deletedSpace F E = (Set.range (zeroSection F E))ᶜ := by
  ext p
  obtain ⟨b, v⟩ := p
  constructor
  · rintro hp ⟨b', hb'⟩
    have h1 : b' = b := congrArg TotalSpace.proj hb'
    subst h1
    exact hp (eq_of_heq (TotalSpace.mk.inj hb').2).symm
  · intro hp h0
    have h1 : v = 0 := h0
    subst h1
    exact hp ⟨b, rfl⟩

end Deleted

section General

variable {B : Type u} [TopologicalSpace B] (n : ℕ) (F : Type v) (E : B → Type u)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **At most one map.**  Two maps that are the Thom isomorphism of a bundle in degree `k` are
equal. -/
theorem isModTwoThomMap_unique (k : ℕ)
    {φ ψ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n)}
    (hφ : IsModTwoThomMap n F E k φ) (hψ : IsModTwoThomMap n F E k ψ) : φ = ψ := by
  obtain ⟨-, -, u, -, hu, rfl⟩ := hφ
  obtain ⟨-, -, v, hv, -, rfl⟩ := hψ
  rw [hu v hv]

/-- **The formula** `φ x = π^* x ∪ u`.  When the model fibre has dimension `n` and `u` is a
fundamental cohomology class of the bundle and the only one, a map `φ` is the Thom isomorphism
exactly when `φ x` is, for every `x`, the pull-back of `x` along the projection, then the
relative cup product with `u`, read in `H^(k+n)(E, E₀)`. -/
theorem isModTwoThomMap_iff_of_isModTwoFundamentalClass [FiniteDimensional ℝ F]
    (hn : Module.finrank ℝ F = n)
    {u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n}
    (hu : IsModTwoFundamentalClass n F E u)
    (huniq : ∀ v, IsModTwoFundamentalClass n F E v → v = u) (k : ℕ)
    (φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n)) :
    IsModTwoThomMap n F E k φ ↔
      ∀ x, φ x = map (ZMod 2) (ZMod 2) (k + n) (ContinuousMap.id _)
        (mapsTo_id_union_right ∅ (deletedSpace F E))
        (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
          (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
          (map (ZMod 2) (ZMod 2) k (projection F E) (Set.mapsTo_empty _ _) x) u) := by
  constructor
  · rintro ⟨-, -, v, hv, -, rfl⟩ x
    rw [huniq v hv]
    rfl
  · intro h
    exact ⟨inferInstance, hn, u, hu, huniq, LinearMap.ext h⟩

/-- **A fundamental cohomology class is needed.**  For a bundle without a fundamental cohomology
class no map is the Thom isomorphism. -/
theorem not_isModTwoThomMap_of_not_exists (h : ¬ ∃ u, IsModTwoFundamentalClass n F E u) (k : ℕ)
    (φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n)) :
    ¬ IsModTwoThomMap n F E k φ :=
  fun ⟨_, _, u, hu, _⟩ => h ⟨u, hu⟩

/-- **The fundamental cohomology class has to be the only one.**  For a bundle with two
different fundamental cohomology classes no map is the Thom isomorphism. -/
theorem not_isModTwoThomMap_of_ne
    {u v : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n}
    (hu : IsModTwoFundamentalClass n F E u) (hv : IsModTwoFundamentalClass n F E v)
    (huv : u ≠ v) (k : ℕ)
    (φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n)) :
    ¬ IsModTwoThomMap n F E k φ := by
  rintro ⟨-, -, w, -, hw, -⟩
  exact huv ((hw u hu).trans (hw v hv).symm)

/-- **Injectivity in degree `0`, any rank, any base.**  The Thom isomorphism of a bundle is
injective on `H^0(B)`: the restriction of `φ x` to the fibre pair over a point `b` is the
restriction of `u`, which is not zero, when `x` has the value `1` at `b`. -/
theorem isModTwoThomMap_injective_zero
    {φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ 0 →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (0 + n)}
    (h : IsModTwoThomMap n F E 0 φ) : Function.Injective φ := by
  obtain ⟨-, -, u, hu, -, rfl⟩ := h
  exact injective_modTwoCupMap_zero n F E hu

/-- **The projection induces an isomorphism** `π^* : H^k(B) → H^k(E)`, for every vector bundle:
the zero section embeds the base in the total space as a deformation retract, and the projection
is the retraction.  So the Thom isomorphism, the composite of `π^*` and the cup product with the
fundamental cohomology class `u`, is bijective exactly when the cup product
`y ↦ y ∪ u : H^k(E) → H^(k+n)(E, E₀)` is. -/
theorem isModTwoThomMap_bijective_iff (k : ℕ)
    {φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n)}
    (h : IsModTwoThomMap n F E k φ) :
    Function.Bijective (map (ZMod 2) (ZMod 2) k (projection F E)
      (Set.mapsTo_empty _ _ : Set.MapsTo (projection F E) ∅ ∅)) ∧
    ∃ u, IsModTwoFundamentalClass n F E u ∧ (Function.Bijective φ ↔
      Function.Bijective fun y : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) ∅ k =>
        map (ZMod 2) (ZMod 2) (k + n) (ContinuousMap.id _)
          (mapsTo_id_union_right ∅ (deletedSpace F E))
          (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
            (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
            y u)) := by
  obtain ⟨-, -, u, hu, -, rfl⟩ := h
  have hπ : Function.Bijective (map (ZMod 2) (ZMod 2) k (projection F E)
      (Set.mapsTo_empty _ _ : Set.MapsTo (projection F E) ∅ ∅)) :=
    ⟨Function.LeftInverse.injective (map_zeroSectionMap_map_projection F E (ZMod 2) k),
      Function.RightInverse.surjective (map_projection_map_zeroSectionMap F E (ZMod 2) k)⟩
  exact ⟨hπ, u, hu, Function.Bijective.of_comp_iff
    (fun y : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) ∅ k =>
      map (ZMod 2) (ZMod 2) (k + n) (ContinuousMap.id _)
        (mapsTo_id_union_right ∅ (deletedSpace F E))
        (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
          (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
          y u)) hπ⟩

/-- **The number `n` is the rank.**  If a map is the Thom isomorphism of a bundle for the number
`n`, the model fibre of the bundle is a real vector space of finite dimension `n`: the bundle is
an `n`-plane bundle. -/
theorem isModTwoThomMap_finrank_eq (k : ℕ)
    {φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n)}
    (h : IsModTwoThomMap n F E k φ) : FiniteDimensional ℝ F ∧ Module.finrank ℝ F = n :=
  ⟨h.1, h.2.1⟩

/-- **The number `n` has to be the rank, over any base**, the empty base included, where every
condition on cohomology classes is void: with a number `n` other than the dimension of the model
fibre, no map is the Thom isomorphism. -/
theorem not_isModTwoThomMap_of_finrank_ne (hn : Module.finrank ℝ F ≠ n) (k : ℕ)
    (φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n)) :
    ¬ IsModTwoThomMap n F E k φ :=
  fun h => hn h.2.1

/-- **In a wrong degree there is no fundamental cohomology class.**  For a bundle whose fibres
have one point, over a nonempty base, and a number `n ≠ 0`, there is no fundamental cohomology
class in degree `n`, and no map is the Thom isomorphism. -/
theorem not_isModTwoThomMap_of_subsingleton [∀ b, Subsingleton (E b)] [Nonempty B]
    (hn : n ≠ 0) (k : ℕ)
    (φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n)) :
    ¬ IsModTwoThomMap n F E k φ :=
  not_isModTwoThomMap_of_not_exists n F E
    (not_exists_isModTwoFundamentalClass_of_subsingleton F E hn) k φ

end General

section Line

variable {B : Type u} [TopologicalSpace B] (F : Type v) (E : B → Type u)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- For a line bundle, with any model fibre, the map `x ↦ π^* x ∪ u` sends the unit class of
`H^0(B)` to `u`. -/
theorem modTwoCupMap_one_unitClass
    (u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) 1) :
    modTwoCupMap F E u 0 (unitClass (ZMod 2) rfl) = u := by
  change map (ZMod 2) (ZMod 2) (0 + 1) (ContinuousMap.id _)
    (mapsTo_id_union_right ∅ (deletedSpace F E))
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
      (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) 0 (projection F E) (Set.mapsTo_empty _ _) (unitClass (ZMod 2) rfl))
      u) = u
  rw [map_unitClass (ZMod 2) _ _ rfl rfl, triadCupProduct_unitClass_left rfl]
  have h := map_map (ZMod 2) (ZMod 2) 1 (ContinuousMap.id (TotalSpace F E))
    (ContinuousMap.id (TotalSpace F E))
    (mapsTo_id_union_of_eq_empty_left rfl (deletedSpace F E))
    (mapsTo_id_union_right ∅ (deletedSpace F E)) u (fun _ hx => hx)
  exact h.trans (LinearMap.congr_fun (relativeCohomology.map_id (ZMod 2) (ZMod 2)
    (deletedSpace F E) 1 (fun _ hx => hx)) u)

/-- **The image of the unit.**  For a line bundle, with any model fibre, the Thom isomorphism
sends the unit class of `H^0(B)` to the fundamental cohomology class: `φ 1` is not zero on any
fibre pair, and it is the only class with this property. -/
theorem isModTwoThomMap_unitClass
    {φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ 0 →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (0 + 1)}
    (h : IsModTwoThomMap 1 F E 0 φ) :
    IsModTwoFundamentalClass 1 F E (φ (unitClass (ZMod 2) rfl)) ∧
      ∀ v, IsModTwoFundamentalClass 1 F E v → v = φ (unitClass (ZMod 2) rfl) := by
  obtain ⟨-, -, u, hu, huniq, rfl⟩ := h
  rw [modTwoCupMap_one_unitClass]
  exact ⟨hu, huniq⟩

end Line

section TrivialLine

variable (B : Type) [TopologicalSpace B]

/-- **Example.**  For the trivial line bundle over a path-connected base, the map
`x ↦ π^* x ∪ u`, where `u` is the step class of the fibre coordinate, is the Thom isomorphism in
every degree: `u` restricts on every fibre pair to the step class of `ℝ^1`, which is not zero,
and it is the only such class. -/
theorem isModTwoThomMap_trivialLine [PathConnectedSpace B] (k : ℕ) :
    IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) k
      (modTwoCupMap (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) (trivialLineClass B (ZMod 2)) k) :=
  ⟨inferInstance, Module.finrank_fin_fun ℝ, _, isModTwoFundamentalClass_trivialLineClass B,
    fun v hv => (isModTwoFundamentalClass_trivialLine_iff B v).1 hv, rfl⟩

/-- **The value.**  For the trivial line bundle over a path-connected base, the Thom isomorphism
sends the unit class of `H^0(B)` to the step class of the fibre coordinate. -/
theorem isModTwoThomMap_trivialLine_unitClass [PathConnectedSpace B]
    {φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ 0 →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (ZMod 2)
        (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (0 + 1)}
    (h : IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) 0 φ) :
    φ (unitClass (ZMod 2) rfl) = trivialLineClass B (ZMod 2) :=
  (isModTwoFundamentalClass_trivialLine_iff B _).1
    (isModTwoThomMap_unitClass (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) h).1

/-- **The Thom isomorphism of the trivial line bundle in degree `0`.**  Over a path-connected
base, the Thom isomorphism `H^0(B) → H^1(E, E₀)` is bijective. -/
theorem isModTwoThomMap_trivialLine_bijective [PathConnectedSpace B]
    {φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ 0 →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (ZMod 2)
        (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (0 + 1)}
    (h : IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) 0 φ) : Function.Bijective φ := by
  have h1 := isModTwoThomMap_trivialLine_unitClass B h
  constructor
  · intro x y hxy
    obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_unitClass (ZMod 2) rfl x
    obtain ⟨s, rfl, -⟩ := existsUnique_eq_smul_unitClass (ZMod 2) rfl y
    rw [map_smul, map_smul, h1] at hxy
    obtain ⟨t, -, ht⟩ := existsUnique_eq_smul_trivialLineClass B (ZMod 2)
      (r • trivialLineClass B (ZMod 2))
    rw [ht r rfl, ht s hxy]
  · intro c
    obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_trivialLineClass B (ZMod 2) c
    exact ⟨r • unitClass (ZMod 2) rfl, by rw [map_smul, h1]⟩

/-- **The Thom isomorphism of the trivial line bundle is injective in every degree.**  Over a
path-connected base, a circle or a torus as well as a point, a class `x` of `H^k(B)` with
`π^* x ∪ u = 0` is zero. -/
theorem isModTwoThomMap_trivialLine_injective [PathConnectedSpace B] {k : ℕ}
    {φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (ZMod 2)
        (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (k + 1)}
    (h : IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) k φ) : Function.Injective φ := by
  obtain ⟨-, -, u, hu, -, rfl⟩ := h
  rw [(isModTwoFundamentalClass_trivialLine_iff B u).1 hu]
  exact injective_modTwoCupMap_trivialLineClass B k

/-- **The Thom theorem for the trivial line bundle.**  Over every base and in every degree the
Thom isomorphism `H^k(B) → H^(k+1)(E, E₀)` of the trivial line bundle is bijective. -/
theorem isModTwoThomMap_trivialLine_bijective_allDegrees {k : ℕ}
    {φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (ZMod 2)
        (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (k + 1)}
    (h : IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) k φ) : Function.Bijective φ :=
  FoundationalLemmas.Thom.bijective_of_isModTwoThomMap_trivialLine B h

/-- The zero map is not the Thom isomorphism of the trivial line bundle over a path-connected
base. -/
theorem not_isModTwoThomMap_trivialLine_zero [PathConnectedSpace B] :
    ¬ IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) 0 0 := by
  intro h
  have h1 := isModTwoThomMap_trivialLine_unitClass B h
  rw [LinearMap.zero_apply] at h1
  have : Nonempty B := PathConnectedSpace.nonempty
  exact not_isModTwoFundamentalClass_zero 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
    (h1 ▸ isModTwoFundamentalClass_trivialLineClass B)

/-- **In a wrong degree there is no fundamental cohomology class, for a line.**  For the trivial
line bundle over a nonempty base and a number `n ≠ 1`, there is no fundamental cohomology class
in degree `n`: the cohomology of the fibre pair `(ℝ^1, ℝ^1 ∖ 0)` vanishes in that degree.  So no
map is the Thom isomorphism. -/
theorem not_isModTwoThomMap_trivialLine_of_ne_one [Nonempty B] {n : ℕ} (hn : n ≠ 1) (k : ℕ)
    (φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (ZMod 2)
        (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (k + n)) :
    ¬ IsModTwoThomMap n (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) k φ :=
  not_isModTwoThomMap_of_not_exists n _ _
    (not_exists_isModTwoFundamentalClass_trivialLine_of_ne B hn) k φ

/-- **A positive degree.**  Over the two-sphere the Thom isomorphism of the trivial line bundle is
not zero in degree `2`, where the base has a class other than zero. -/
theorem isModTwoThomMap_twoSphere_ne_zero
    {φ : relativeCohomology (ZMod 2) FoundationalLemmas.Thom.twoSphere.right (ZMod 2) ∅ 2 →ₗ[ZMod 2]
      relativeCohomology (ZMod 2)
        (TotalSpace (Fin 1 → ℝ) (Trivial FoundationalLemmas.Thom.twoSphere.right (Fin 1 → ℝ)))
        (ZMod 2)
        (deletedSpace (Fin 1 → ℝ) (Trivial FoundationalLemmas.Thom.twoSphere.right (Fin 1 → ℝ)))
        (2 + 1)}
    (h : IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial FoundationalLemmas.Thom.twoSphere.right (Fin 1 → ℝ))
      2 φ) : φ ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := FoundationalLemmas.Thom.exists_ne_zero_twoSphere
  exact hx ((isModTwoThomMap_trivialLine_bijective_allDegrees _ h).1 (map_zero _).symm)

end TrivialLine

section RankZero

variable (B : Type) [TopologicalSpace B]

/-- **Rank zero.**  The trivial bundle of rank `0` over a path-connected base has a Thom
isomorphism in degree `0`, and it is injective: the unit class is the only fundamental
cohomology class. -/
theorem isModTwoThomMap_trivial_fin_zero [PathConnectedSpace B] :
    ∃ φ, IsModTwoThomMap 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) 0 φ ∧ Function.Injective φ := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_isModTwoFundamentalClass_trivial_fin_zero B
  exact ⟨_, ⟨inferInstance, Module.finrank_fin_fun ℝ, u, hu, huniq, rfl⟩,
    injective_modTwoCupMap_zero 0 _ _ hu⟩

end RankZero

section TwoLines

/-- **Two lines.**  Over a base of two points, which is not connected, the map `x ↦ π^* x ∪ u`
of the step class `u` of the fibre coordinate is the Thom isomorphism of the trivial line bundle:
a class of `H^1(E, E₀)` is determined by its restrictions to the two lines, and a class of a line
that is not zero is the step class. -/
theorem isModTwoThomMap_twoLines (k : ℕ) :
    IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) k
      (modTwoCupMap (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) (trivialLineClass Bool (ZMod 2)) k) :=
  ⟨inferInstance, Module.finrank_fin_fun ℝ, _, isModTwoFundamentalClass_trivialLineClass Bool,
    fun v hv => (isModTwoFundamentalClass_twoLines_iff v).1 hv, rfl⟩

/-- **A class that is not fundamental.**  Over a base of two points, the step class of the
function that is the coordinate on one line and its exponential on the other restricts to zero on
the second line.  The map `x ↦ π^* x ∪ u` of this class `u` is not the Thom isomorphism: the
condition of a fundamental cohomology class is required on every fibre. -/
theorem not_isModTwoThomMap_twoLinesClass :
    ¬ IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) 0
      (modTwoCupMap (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) (twoLinesClass (ZMod 2)) 0) := by
  intro h
  have h1 := (isModTwoThomMap_unitClass (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) h).1
  rw [modTwoCupMap_one_unitClass] at h1
  exact h1 true (map_fiberInclusion_true_twoLinesClass (ZMod 2))

/-- **Two lines: the value.**  Over a base of two points the Thom isomorphism of the trivial
line bundle sends the unit class of `H^0(B)` to a class that is not zero on either line, and it
is injective on `H^0(B)`, a group with four elements. -/
theorem isModTwoThomMap_twoLines_unitClass
    {φ : relativeCohomology (ZMod 2) Bool (ZMod 2) ∅ 0 →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))) (ZMod 2)
        (deletedSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))) (0 + 1)}
    (h : IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) 0 φ) :
    φ (unitClass (ZMod 2) rfl) = trivialLineClass Bool (ZMod 2) ∧
      (∀ b : Bool, map (ZMod 2) (ZMod 2) 1
        (fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) b)
        (mapsTo_fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) b)
        (φ (unitClass (ZMod 2) rfl)) ≠ 0) ∧ Function.Injective φ :=
  ⟨(isModTwoFundamentalClass_twoLines_iff _).1
      (isModTwoThomMap_unitClass (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) h).1,
    (isModTwoThomMap_unitClass (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) h).1,
    isModTwoThomMap_injective_zero 1 _ _ h⟩

end TwoLines

section HigherRank

/-- **Every rank over a point.**  The bundle `ℝ^n` over a point has a Thom isomorphism in every
degree, and in degree `0` it is bijective: `H^n(ℝ^n, ℝ^n ∖ 0)` has the class of `1` as its only
class other than zero. -/
theorem isModTwoThomMap_point (n k : ℕ) :
    (∃ φ, IsModTwoThomMap n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) k φ) ∧
      ∀ φ, IsModTwoThomMap n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) 0 φ →
        Function.Bijective φ :=
  ⟨FoundationalLemmas.Thom.exists_isModTwoThomMap_point n k,
    fun _ h => FoundationalLemmas.Thom.bijective_of_isModTwoThomMap_point n h⟩

/-- **A bundle that is not trivial.**  The tautological bundle over the Riemann sphere, a real
plane bundle, has a Thom isomorphism in every degree, and it is bijective in degree `0`. -/
theorem isModTwoThomMap_sphereLine (k : ℕ) :
    (∃ φ, IsModTwoThomMap 2 ℂ sphereLine.Fiber k φ) ∧
      ∀ φ, IsModTwoThomMap 2 ℂ sphereLine.Fiber 0 φ → Function.Bijective φ :=
  ⟨FoundationalLemmas.Thom.exists_isModTwoThomMap_sphereLine k,
    fun _ h => FoundationalLemmas.Thom.bijective_of_isModTwoThomMap_sphereLine h⟩

end HigherRank

end Bundle
