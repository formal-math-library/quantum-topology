import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller
import Canon.Models.WirthmullerSpectra

open CategoryTheory OnePoint
open scoped Matrix

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

noncomputable section

namespace WirthmullerSanity

/-- The unit `2 ∈ ℝˣ`. -/
def two : ℝˣ := Units.mk0 2 two_ne_zero

theorem twoInv_smul_one : two⁻¹ • (1 : ℝ) = 2⁻¹ := by simp [two, Units.smul_def]

theorem topTwo_smul_one : (⟨two, Subgroup.mem_top _⟩ : (⊤ : Subgroup ℝˣ)) • (1 : ℝ) = 2 := by
  simp [two, Subgroup.smul_def, Units.smul_def]

theorem unitsSmulZero : ∀ g : ℝˣ, g • (0 : ℝ) = 0 := fun g => smul_zero g

theorem subgroupSmulZero (H : Subgroup ℝˣ) : ∀ h : H, h • (0 : ℝ) = 0 :=
  fun h => smul_zero (h : ℝˣ)

theorem inlInrBijective :
    Function.Bijective ((LinearMap.inl ℝ ℝ ℝ).coprod (LinearMap.inr ℝ ℝ ℝ)) := by
  rw [LinearMap.coprod_inl_inr]; exact Function.bijective_id

theorem coset_one_fixed {G : Type} [Group G] (H : Subgroup G) :
    ((1 : G) : G ⧸ H) ∈ MulAction.fixedPoints H (G ⧸ H) :=
  MulAction.mem_fixedPoints.2 fun h => by
    change (h : G) • ((1 : G) : G ⧸ H) = _
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]; simp

theorem smashAction_test :
    letI := Subgroup.smashAction (⊤ : Subgroup ℝˣ) (0 : ℝ) (0 : ℝ) unitsSmulZero
      (subgroupSmulZero ⊤)
    (⟨two, Subgroup.mem_top _⟩ : (⊤ : Subgroup ℝˣ)) •
      (Quotient.mk _ ((1 : ℝ), (1 : ℝ)) : Quotient (TopCat.kSmashSetoid (X := TopCat.of ℝ)
        (Y := TopCat.of ℝ) (0 : ℝ) (0 : ℝ))) = Quotient.mk _ ((2 : ℝ), (2 : ℝ)) := by
  show Quotient.mk _ (_, _) = _; rw [topTwo_smul_one]

theorem shear_test :
    Subgroup.shear (⊥ : Subgroup ℝˣ) (0 : ℝ) (0 : ℝ) unitsSmulZero (subgroupSmulZero ⊥)
      (Quotient.mk _ ((1 : ℝ),
        (Quot.mk _ (two, (1 : ℝ)) : (⊥ : Subgroup ℝˣ).BalancedProduct ℝ 0))) =
      Quot.mk _ (two, Quotient.mk _ ((2⁻¹ : ℝ), (1 : ℝ))) := by
  show Quot.mk _ (two, Quotient.mk _ (two⁻¹ • (1 : ℝ), (1 : ℝ))) = _; rw [twoInv_smul_one]

theorem shear_basepoint (b : ℝ) :
    Subgroup.shear (⊥ : Subgroup ℝˣ) (0 : ℝ) (0 : ℝ) unitsSmulZero (subgroupSmulZero ⊥)
      (Quotient.mk _ (b, (Quot.mk _ (1, (0 : ℝ)) : (⊥ : Subgroup ℝˣ).BalancedProduct ℝ 0))) =
      Quot.mk _ (1, Quotient.mk _ ((0 : ℝ), (0 : ℝ))) :=
  Quot.sound (Or.inl ⟨Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩), rfl⟩)

theorem comapMap_test :
    Subgroup.BalancedProduct.comapMap (⊥ : Subgroup ℝˣ) (0 : ℝ) (powMonoidHom 2)
      (Quot.mk _ (two, (1 : ℝ))) = Quot.mk _ (two ^ 2, (1 : ℝ)) := rfl

theorem comapMap_surjective {G K A : Type} [Group G] [TopologicalSpace G] [Group K]
    [TopologicalSpace A] (H : Subgroup G) [MulAction H A] (a₀ : A) (α : K →* G)
    (hα : Function.Surjective α) :
    Function.Surjective (Subgroup.BalancedProduct.comapMap H a₀ α) := by
  rintro ⟨g, a⟩
  obtain ⟨k, rfl⟩ := hα g
  exact ⟨Quot.mk _ (k, a), rfl⟩

theorem quotientComapMap_test :
    (powMonoidHom 2 : ℝˣ →* ℝˣ).quotientComapMap ⊥
      (two : ℝˣ ⧸ (⊥ : Subgroup ℝˣ).comap (powMonoidHom 2)) =
      ((two ^ 2 : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ)) := rfl

theorem quotientComapMap_eq_map' {K G : Type*} [Group K] [Group G] (α : K →* G) (H : Subgroup G) :
    α.quotientComapMap H = Quotient.map' α fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢; simpa using hab := rfl

theorem quotientComapMap_bijective {K G : Type*} [Group K] [Group G] (α : K →* G) (H : Subgroup G)
    (hα : Function.Surjective α) : Function.Bijective (α.quotientComapMap H) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    have : (α a)⁻¹ * α b ∈ H := QuotientGroup.eq.1 hxy
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_comap] using this)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨k, rfl⟩ := hα g
    exact ⟨k, rfl⟩

theorem quotientComapMap_sq_not_surjective :
    ¬ Function.Surjective ((powMonoidHom 2 : ℝˣ →* ℝˣ).quotientComapMap ⊥) := by
  intro hs
  obtain ⟨x, hx⟩ := hs ((-1 : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ))
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
  have h : (k ^ 2)⁻¹ * (-1) ∈ (⊥ : Subgroup ℝˣ) := QuotientGroup.eq.1 hx
  rw [Subgroup.mem_bot, inv_mul_eq_one] at h
  have h' := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h'
  nlinarith [sq_nonneg (k : ℝ)]

theorem tangentTransitivity_eq_ofBijective {L L' M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup L'] [NormedSpace ℝ L'] [NormedAddCommGroup M] [NormedSpace ℝ M]
    (σ : L →ₗ[ℝ] M) (ι : L' →ₗ[ℝ] M) (h : Function.Bijective (σ.coprod ι)) (x : L) (y : L') :
    LinearEquiv.tangentTransitivity σ ι h (x, y) = LinearEquiv.ofBijective (σ.coprod ι) h (x, y) ∧
      LinearEquiv.tangentTransitivity σ ι h (x, 0) = σ x := by
  refine ⟨rfl, ?_⟩
  show LinearEquiv.ofBijective (σ.coprod ι) h (x, 0) = σ x
  simp

theorem tangentTransitivity_test :
    LinearEquiv.tangentTransitivity (LinearMap.inl ℝ ℝ ℝ) (LinearMap.inr ℝ ℝ ℝ) inlInrBijective
      ((3 : ℝ), (5 : ℝ)) = ((3 : ℝ), (5 : ℝ)) := by
  show LinearEquiv.ofBijective _ _ _ = _
  simp

theorem tangentTransitivitySphere_test :
    Homeomorph.tangentTransitivity (LinearMap.inl ℝ ℝ ℝ) (LinearMap.inr ℝ ℝ ℝ) inlInrBijective
      (((3 : ℝ), (5 : ℝ)) : OnePoint (ℝ × ℝ)) = (((3 : ℝ), (5 : ℝ)) : OnePoint (ℝ × ℝ)) ∧
    Homeomorph.tangentTransitivity (LinearMap.inl ℝ ℝ ℝ) (LinearMap.inr ℝ ℝ ℝ) inlInrBijective ∞ =
      ∞ :=
  ⟨congrArg ((↑) : ℝ × ℝ → OnePoint (ℝ × ℝ)) tangentTransitivity_test, rfl⟩

section Spectra
open OrthogonalGSpectrum
variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G}

theorem induced_level_base {Y : OrthogonalGSpectrum.{0} H} (I : Induced H Y) (n : ℕ) :
    I.level n (I.spectrum.obj.V.base n) = Quot.mk _ (1, Y.obj.V.base n) := by
  obtain ⟨x, hx⟩ := (I.level n).surjective (Quot.mk _ (1, Y.obj.V.base n))
  have := I.level_σ n 0 n rfl x ∞ 1 (Y.obj.V.base n) hx
  rwa [I.spectrum.obj.V.σ_infty, Y.obj.V.σ_infty] at this

theorem induced_level_smul_smul {Y : OrthogonalGSpectrum.{0} H} (I : Induced H Y) (n : ℕ)
    (g₁ g₂ g' : G) (y : Y.obj.V.X n) (x : I.spectrum.obj.V.X n)
    (hx : I.level n x = Quot.mk _ (g', y)) :
    I.level n ((I.spectrum.obj.ρ g₁).f n ((I.spectrum.obj.ρ g₂).f n x)) =
      Quot.mk _ (g₁ * g₂ * g', y) := by
  rw [I.level_smul n g₁ _ (g₂ * g') y (I.level_smul n g₂ x g' y hx), mul_assoc]

theorem twistedSmash_wedge {K : Type} [Group K] [TopologicalSpace K] {w : ℕ}
    {ρW : K →* Matrix.orthogonalGroup (Fin w) ℝ} {A : Type} [TopologicalSpace A]
    [MulAction (G × K) A] {a₀ : A} {C : OrthogonalGSpectrum.{0} K}
    (T : TwistedSmash (G := G) ρW A a₀ C) (n : ℕ) (a : A) (y : C.obj.V.X (n + w)) :
    T.proj n (a₀, y) = T.proj n (a, C.obj.V.base (n + w)) :=
  (T.proj_eq_iff n _ _).2 (Relation.EqvGen.rel _ _ (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))

theorem twistedSmash_smul_smul {K : Type} [Group K] [TopologicalSpace K] {w : ℕ}
    {ρW : K →* Matrix.orthogonalGroup (Fin w) ℝ} {A : Type} [TopologicalSpace A]
    [MulAction (G × K) A] {a₀ : A} {C : OrthogonalGSpectrum.{0} K}
    (T : TwistedSmash (G := G) ρW A a₀ C) (n : ℕ) (g₁ g₂ : G) (p : A × C.obj.V.X (n + w)) :
    (T.spectrum.obj.ρ g₁).f n ((T.spectrum.obj.ρ g₂).f n (T.proj n p)) =
      T.proj n ((g₁ * g₂, (1 : K)) • p.1, p.2) := by
  rw [T.proj_smul, T.proj_smul, smul_smul, Prod.mk_mul_mk, mul_one]

/-- Degenerate case: if every level of `Y` is a point, so is every level of `G ⋉_H Y` (each
`[g, ∗]` is collapsed to `[1, ∗]`). -/
theorem induced_level_subsingleton {Y : OrthogonalGSpectrum.{0} H} (I : Induced H Y)
    (hY : ∀ n, Subsingleton (Y.obj.V.X n)) (n : ℕ) : Subsingleton (I.spectrum.obj.V.X n) := by
  have key : ∀ z : H.BalancedProduct (Y.obj.V.X n) (Y.obj.V.base n),
      z = Quot.mk _ (1, Y.obj.V.base n) :=
    Quot.ind fun p => Quot.sound (Or.inl ⟨(hY n).elim _ _, rfl⟩)
  exact ⟨fun x x' => (I.level n).injective ((key _).trans (key _).symm)⟩

/-- Degenerate case: if `A` is a point, every level of `A ▷_{K,W} C` is a point (every pair lies
in the wedge, and `proj n` is onto). -/
theorem twistedSmash_level_subsingleton {K : Type} [Group K] [TopologicalSpace K] {w : ℕ}
    {ρW : K →* Matrix.orthogonalGroup (Fin w) ℝ} {A : Type} [TopologicalSpace A]
    [MulAction (G × K) A] [Subsingleton A] {a₀ : A} {C : OrthogonalGSpectrum.{0} K}
    (T : TwistedSmash (G := G) ρW A a₀ C) (n : ℕ) : Subsingleton (T.spectrum.obj.V.X n) := by
  refine ⟨fun x x' => ?_⟩
  obtain ⟨p, rfl⟩ := (T.isQuotientMap_proj n).surjective x
  obtain ⟨q, rfl⟩ := (T.isQuotientMap_proj n).surjective x'
  exact (T.proj_eq_iff n p q).2 (Relation.EqvGen.rel _ _
    (Or.inl ⟨Or.inl (Subsingleton.elim _ _), Or.inl (Subsingleton.elim _ _)⟩))

/-- The basepoint of level `n` of `A ▷_{K,W} C` is the wedge class `[a₀, y]`, for every `y`
(the structure map at `v = ∞`). -/
theorem twistedSmash_base {K : Type} [Group K] [TopologicalSpace K] {w : ℕ}
    {ρW : K →* Matrix.orthogonalGroup (Fin w) ℝ} {A : Type} [TopologicalSpace A]
    [MulAction (G × K) A] {a₀ : A} {C : OrthogonalGSpectrum.{0} K}
    (T : TwistedSmash (G := G) ρW A a₀ C) (n : ℕ) (y : C.obj.V.X (n + w)) :
    T.spectrum.obj.V.base n = T.proj n (a₀, y) := by
  have h := T.proj_structureMap 0 n n (Nat.zero_add n) ∞ (a₀, y)
  rw [OrthogonalSpectrum.blockStructureMap, OrthogonalSpectrum.blockStructureMap, T.spectrum.obj.V.σ_infty,
    C.obj.V.σ_infty, T.spectrum.obj.V.act_base, C.obj.V.act_base] at h
  rw [h]
  exact (T.proj_eq_iff n _ _).2 (Relation.EqvGen.rel _ _ (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))

theorem tautologicalClass_test (S : SuspensionSpectrum.{0} (G := H) (G ⧸ H)) (U : Type)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : H →* (U ≃ₗᵢ[ℝ] U)) :
    (∀ hx, S.tautologicalClass U ρU = Quot.mk _ ⟨Frame.zero U ρU,
      GMap.ofFixed S.spectrum (S.unit ((1 : G) : G ⧸ H)) hx⟩) ∧
    S.unit ((1 : G) : G ⧸ H) ≠ S.spectrum.obj.V.base 0 :=
  ⟨fun _ => rfl, fun h => Option.some_ne_none (((1 : G) : G ⧸ H), (0 : Fin 0 → ℝ))
    ((S.level_bijective 0).1 (a₁ := Option.some (((1 : G) : G ⧸ H), (0 : Fin 0 → ℝ))) (a₂ := none)
      ((S.spectrum.obj.V.σ_zero 0 _).trans h))⟩

/-- `e_⊤` for `H = ⊤`: `G/⊤` is a point, so `e_⊤` is `σ_⊤` of every `⊤`-fixed point. -/
theorem tautologicalClass_top
    (S : SuspensionSpectrum.{0} (G := (⊤ : Subgroup G)) (G ⧸ (⊤ : Subgroup G))) (U : Type)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : (⊤ : Subgroup G) →* (U ≃ₗᵢ[ℝ] U))
    (x : MulAction.fixedPoints (⊤ : Subgroup G) (G ⧸ (⊤ : Subgroup G))) :
    S.tautologicalClass U ρU = S.stabilizationMap U ρU (ZerothHomotopy.mk x) :=
  congrArg _ (congrArg _ (Subtype.ext (QuotientGroup.subsingleton_quotient_top.elim _ _)))

/-- `e_H` does not depend on the `H`-fixed point chosen in the path component of `eH` in
`(G/H)^H`: it is `σ_H[x]` for every such `x`. -/
theorem tautologicalClass_eq_of_mem_pathComponent (S : SuspensionSpectrum.{0} (G := H) (G ⧸ H))
    (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : H →* (U ≃ₗᵢ[ℝ] U))
    (x : MulAction.fixedPoints H (G ⧸ H)) (hx : x ∈ pathComponent ⟨_, coset_one_fixed H⟩) :
    S.tautologicalClass U ρU = S.stabilizationMap U ρU (ZerothHomotopy.mk x) :=
  congrArg _ (Quotient.sound hx)

end Spectra

end WirthmullerSanity

namespace WirthmullerSanity

/-- `G ⋉_H Y` as an `Induced`: each level is the balanced product `G ⋉_H Yₙ` itself, `G` acting
by left translation on the external factor. -/
def induced {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {H : Subgroup G} (Y : OrthogonalGSpectrum.{0} H) :
    OrthogonalGSpectrum.Induced H Y where
  spectrum := induce Y
  level n := Homeomorph.refl _
  level_smul n g x g' y hx := by
    change (indTranslate Y g).f n x = _
    rw [show x = indMk g' y from hx]; rfl
  level_act n B x g y hx := by
    change (indSpectrum Y).act n B x = _
    rw [show x = indMk g y from hx]; rfl
  level_σ n m k h x v g y hx := by
    change (indSpectrum Y).σ n m k h x v = _
    rw [show x = indMk g y from hx]; rfl

/-- Every spectrum with an action of a subgroup induces a spectrum with an action of the group, be
it commutative or not. -/
theorem nonempty_induced {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {H : Subgroup G} (Y : OrthogonalGSpectrum.{0} H) :
    Nonempty (OrthogonalGSpectrum.Induced H Y) :=
  ⟨induced Y⟩

/-- The induced spectrum `(C₂ × C₂) ⋉_{C₂ × 1} S` of the sphere spectrum with trivial action,
`C₂ = ℤˣ`: level `n` is the balanced product `(C₂ × C₂) ⋉_{C₂ × 1} Sⁿ`, whose finite points are
`G/H × ℝⁿ` (`inducedSphere_mk_eq_iff`, on points only); no homeomorphism with `(G/H)₊ ∧ Sⁿ` and
no identification with `Σ^∞_+ G/H` is proved here. Schwede, Global homotopy theory,
Construction 3.2.4, printed p. 264, pdf p. 281, builds `G ⋉_H Y` levelwise as such a balanced
product. `C₂ × 1` acts trivially on `S`: the balancing `[g h, y] = [g, h y]` is not exercised,
and is seen here only as `[g h, y] = [g, y]`. -/
def inducedSphere : OrthogonalGSpectrum.Induced leftFactor sphereLeft := induced sphereLeft

/-- The coset and the vector of a point `[g, v]` of `(C₂ × C₂) ⋉_{C₂ × 1} Sⁿ`, `none` at the
basepoint. -/
def inducedSphereCoset (n : ℕ) :
    IndLevel sphereLeft n → Option (((ℤˣ × ℤˣ) ⧸ leftFactor) × (Fin n → ℝ)) :=
  indLift (fun g y => Option.map (fun v => ((g : (ℤˣ × ℤˣ) ⧸ leftFactor), v))
      (y : OnePoint (Fin n → ℝ)))
    (fun _ _ => rfl) (fun g h a => by simp only [QuotientGroup.mk_mul_of_mem g h.2]; rfl)

/-- Identification of `inducedSphere` on points: its level `n` is the balanced product itself,
and for finite `v, v'` the classes `[g, v]`, `[g', v']` agree exactly when `gH = g'H` and
`v = v'`; so the finite points of level `n` are `G/H × ℝⁿ` (on points only). -/
theorem inducedSphere_mk_eq_iff (n : ℕ) (g g' : ℤˣ × ℤˣ) (v v' : Fin n → ℝ) :
    (∀ x, inducedSphere.level n x = x) ∧
    (indMk (Y := sphereLeft) g (v : OnePoint (Fin n → ℝ)) =
        indMk g' (v' : OnePoint (Fin n → ℝ)) ↔
      (g : (ℤˣ × ℤˣ) ⧸ leftFactor) = g' ∧ v = v') := by
  refine ⟨fun _ => rfl, fun e => ?_, ?_⟩
  · have := congrArg (inducedSphereCoset n) e
    change Option.some ((g : (ℤˣ × ℤˣ) ⧸ leftFactor), v) =
      Option.some ((g' : (ℤˣ × ℤˣ) ⧸ leftFactor), v') at this
    simpa using this
  · rintro ⟨hg, rfl⟩
    obtain ⟨h, rfl⟩ : ∃ h : leftFactor, g' = g * h :=
      ⟨⟨g⁻¹ * g', QuotientGroup.eq.1 hg⟩, by simp⟩
    exact (indMk_mul g h _).symm

/-- The field `level_smul` read at `inducedSphere` (`level` is the identity; proof `rfl`; it
holds of every `Induced`): the value carries the `G`-action through the external factor,
`g [g', y] = [g g', y]`. This is the external half of the source's diagonal action; the half
through `V` is not stated here (cf. Schwede, Global homotopy theory, Construction 3.2.4,
printed p. 264, pdf p. 281, where the full diagonal action is defined). -/
theorem inducedSphere_smul (n : ℕ) (g g' : ℤˣ × ℤˣ) (y : OnePoint (Fin n → ℝ)) :
    (inducedSphere.spectrum.obj.ρ g).f n (indMk (Y := sphereLeft) g' y) = indMk (g * g') y :=
  rfl

/-- Separation from the degenerate case on record (`induced_level_subsingleton`, levels of `Y`
points): every level of `inducedSphere` has two distinct classes `[1, 0]`, `[(1, -1), 0]`, one
for each coset of the index-two subgroup, so no level is a point. -/
theorem inducedSphere_level_nontrivial (n : ℕ) :
    indMk (Y := sphereLeft) (1 : ℤˣ × ℤˣ) ((0 : Fin n → ℝ) : OnePoint (Fin n → ℝ)) ≠
        indMk ((1, -1) : ℤˣ × ℤˣ) ((0 : Fin n → ℝ) : OnePoint (Fin n → ℝ)) ∧
      ¬ Subsingleton (inducedSphere.spectrum.obj.V.X n) := by
  have hne : indMk (Y := sphereLeft) (1 : ℤˣ × ℤˣ) ((0 : Fin n → ℝ) : OnePoint (Fin n → ℝ)) ≠
      indMk ((1, -1) : ℤˣ × ℤˣ) ((0 : Fin n → ℝ) : OnePoint (Fin n → ℝ)) := by
    rw [Ne, (inducedSphere_mk_eq_iff n _ _ _ _).2]
    rintro ⟨h, -⟩
    have h' := QuotientGroup.eq.1 h
    rw [MonoidHom.mem_ker] at h'
    exact absurd h' (by decide)
  exact ⟨hne, fun hs => hne (@Subsingleton.elim _ hs _ _)⟩

/-- The sphere spectrum with trivial action of the trivial subgroup `⊥ ≤ C₂ × 1`. -/
abbrev sphereBot : OrthogonalGSpectrum.{0} (⊥ : Subgroup leftFactor) :=
  (OrthogonalSpectrum.trivialAction (⊥ : Subgroup leftFactor)).obj sphereSpectrum

/-- `(C₂ × 1) ⋉_⊥ S`, an orthogonal `C₂ × 1`-spectrum on which `C₂ × 1` acts by left
translation, freely off the basepoint. -/
def freeLeft : OrthogonalGSpectrum.{0} leftFactor := induce sphereBot

/-- The element `(-1, 1)` of `C₂ × 1`. -/
def negLeft : leftFactor := ⟨((-1 : ℤˣ), (1 : ℤˣ)), MonoidHom.mem_ker.2 rfl⟩

/-- The induced spectrum `(C₂ × C₂) ⋉_{C₂ × 1} Y` at `Y = (C₂ × 1) ⋉_⊥ S`, on which `H = C₂ × 1`
acts non-trivially, so that the balancing `[g h, y] = [g, h y]` is exercised
(`inducedFree_balance`). -/
def inducedFree : OrthogonalGSpectrum.Induced leftFactor freeLeft := induced freeLeft

/-- The point `(g h', v)` of `(C₂ × C₂) × ℝⁿ` of a class `[g, [h', v]]` of level `n` of
`inducedFree`, `none` at the basepoint. -/
def inducedFreePoint (n : ℕ) : IndLevel freeLeft n → Option ((ℤˣ × ℤˣ) × (Fin n → ℝ)) :=
  indLift
    (fun g y => indLift (Y := sphereBot)
      (fun h' (v : OnePoint (Fin n → ℝ)) =>
        Option.map (fun v => (g * (h' : ℤˣ × ℤˣ), v)) v)
      (fun _ _ => rfl) (fun h' b a => by rw [Subgroup.mem_bot.1 b.2, mul_one]; rfl) y)
    (fun _ _ => rfl)
    (fun g h a => by
      revert a
      refine indLevel_ind fun h' v => ?_
      show Option.map _ v = Option.map _ v
      rw [Subgroup.coe_mul, mul_assoc])

/-- The balancing `[g h, y] = [g, h y]` of `G ⋉_H Y` at `inducedFree`, with `h = (-1, 1)` acting
non-trivially: for `y = [1, v]` (`v` finite), `[g, h y] ≠ [g, y]`. First clause is `indMk_mul`
(any `Y`); the statement is on `Y = freeLeft`, not on the term. The balancing relation is the
one defining the balanced product in Schwede, Global homotopy theory, Construction 3.2.4,
printed p. 264, pdf p. 281. -/
theorem inducedFree_balance (n : ℕ) (g : ℤˣ × ℤˣ) (v : Fin n → ℝ) :
    indMk (Y := freeLeft) (g * negLeft)
        (indMk (Y := sphereBot) (1 : leftFactor) (v : OnePoint (Fin n → ℝ))) =
      indMk g ((freeLeft.obj.ρ negLeft).f n
        (indMk (Y := sphereBot) (1 : leftFactor) (v : OnePoint (Fin n → ℝ)))) ∧
    indMk (Y := freeLeft) g ((freeLeft.obj.ρ negLeft).f n
        (indMk (Y := sphereBot) (1 : leftFactor) (v : OnePoint (Fin n → ℝ)))) ≠
      indMk g (indMk (Y := sphereBot) (1 : leftFactor) (v : OnePoint (Fin n → ℝ))) := by
  refine ⟨indMk_mul g negLeft _, fun e => ?_⟩
  have := congrArg (inducedFreePoint n) e
  change Option.some (g * ((negLeft * 1 : leftFactor) : ℤˣ × ℤˣ), v) =
    Option.some (g * ((1 : leftFactor) : ℤˣ × ℤˣ), v) at this
  rw [mul_one, OneMemClass.coe_one, mul_one, Option.some.injEq, Prod.mk.injEq] at this
  have h1 := congrArg Prod.fst (mul_left_cancel (a := g) (this.1.trans (mul_one g).symm))
  exact absurd h1 (by decide)

/-- `A ▷_{K,W} S = A ∧_K sh^W S` as a `TwistedSmash`, for discrete `G`, a discrete based
`(G × K)`-set `A` and the sphere spectrum `S` with trivial `K`-action: level `n` is the quotient
`A ∧_K S^{n+w}` of `A × S^{n+w}`. -/
def twistedSmash {G K : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group K]
    [TopologicalSpace K] {w : ℕ} {ρW : K →* O(w)} {A : Type} [TopologicalSpace A]
    [DiscreteTopology A] [MulAction (G × K) A] {a₀ : A} (ha₀ : ∀ x : G × K, x • a₀ = a₀) :
    OrthogonalGSpectrum.TwistedSmash (G := G) ρW A a₀ (sphereK K) where
  spectrum := tsGSpectrum ha₀
  proj n p := Quot.mk (tsRel G K ρW A a₀ n) p
  isQuotientMap_proj n := isQuotientMap_quot_mk
  proj_eq_iff n p q := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩
  proj_smul n g p := rfl
  proj_act n B D hD p := by
    obtain rfl : D = blk B 1 := Subtype.ext hD
    rfl
  proj_structureMap m n k h v p := by
    change Quot.mk _ (p.1, sphereSpectrum.act (k + w)
        (blk (OrthogonalSpectrum.blockSwap m n k h) 1) (shσ (by omega) p.2 v)) =
      Quot.mk _ (p.1, sphereSpectrum.act (k + w)
        (OrthogonalSpectrum.blockSwap m (n + w) (k + w) (by omega))
        (sphereσ (n + w) m (k + w) (by omega) p.2 v))
    congr 2
    exact shσ_structureMap _ _ _ _ p.2 v

/-- `ℤ ▷_{C₂,σ} S = ℤ ∧_{C₂} sh^σ S` for `G = K = C₂ = ℤˣ`, `W = σ` the sign representation and
`A = ℤ` based at `0` with `(g, k) · a = g k a`: the `K`-action on `ℤ ∖ 0` is free. Level `n` is
the quotient of `ℤ × S^{n+1}` by the wedge and `(a, x ⊕ z) ∼ (k a, x ⊕ k z)`. This follows the
construction in Schwede, Global homotopy theory, §3.5, Step 1 of the proof of Theorem 3.5.10,
printed p. 338, pdf p. 355. `S` carries the trivial action, so the factor `C.obj.ρ k` of the
twist (the factor `k y` of the relation) is the identity here, and the `C`-half of the diagonal
`G`-action is not exercised. The type uses the scoped instance `signProdAction`
(open `WirthmullerSanity`). -/
def twistedSmashSign :
    OrthogonalGSpectrum.TwistedSmash (G := ℤˣ) signHom ℤ 0 (sphereK ℤˣ) :=
  twistedSmash signProd_smul_zero

/-- Whether a point `[a, y]` of `ℤ ∧_{C₂} S^{n+1}` lies off the wedge (`a ≠ 0` and `y ≠ ∞`). -/
def signSmashSupport (n : ℕ) : TsLevel ℤˣ ℤˣ signHom ℤ 0 n → Bool :=
  Quot.lift (fun p => (p.1 != 0) && Option.isSome (p.2 : OnePoint (Fin (n + 1) → ℝ))) (by
    rintro ⟨a, y⟩ ⟨a', y'⟩ r
    rcases tsRel_cases r with ⟨hp, hq⟩ | ⟨k, e⟩
    · simp only at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [OnePoint.infty]
    · simp only at e
      obtain ⟨rfl, rfl⟩ := e
      induction y using OnePoint.rec with
      | infty =>
        show (a != 0 && false) = ((((1 : ℤˣ), k) • a) != 0 && false)
        simp
      | coe x =>
        show (a != 0 && true) = ((((1 : ℤˣ), k) • a) != 0 && true)
        rw [signProd_smul]
        by_cases ha : a = 0
        · simp [ha]
        · have hk : ((1 * k : ℤˣ) : ℤ) * a ≠ 0 := mul_ne_zero (Units.ne_zero _) ha
          simp only [Bool.and_true]
          rw [bne_iff_ne.2 ha, bne_iff_ne.2 hk])

/-- The twist by the sign representation at `ℤ ▷_{C₂,σ} S`, in level `0`: `[a, z] = [-a, -z]`
(`k = -1` acts on `A` by `-1` and on `W = ℝ` by `-1`). -/
theorem twistedSmashSign_twist (a : ℤ) (z : Fin (0 + 1) → ℝ) :
    twistedSmashSign.proj 0 (a, (z : OnePoint (Fin (0 + 1) → ℝ))) =
      twistedSmashSign.proj 0 (-a, ((-z : Fin (0 + 1) → ℝ) : OnePoint (Fin (0 + 1) → ℝ))) := by
  refine (Quot.sound (tsRel_of (G := ℤˣ) (ρW := signHom) (a₀ := (0 : ℤ)) a
    (z : OnePoint (Fin (0 + 1) → ℝ)) (-1))).trans (congrArg (Quot.mk _) (Prod.ext ?_ ?_))
  · simp [signProd_smul]
  · refine congrArg OnePoint.some ?_
    rw [blk_val, fromBlocks_mulVec']
    funext i
    fin_cases i
    show Fin.append _ _ (Fin.natAdd 0 (0 : Fin 1)) = (-z) (Fin.natAdd 0 (0 : Fin 1))
    rw [Fin.append_right]
    simp [signHom, Matrix.mulVec_diagonal]

/-- The field `proj_smul` read at `ℤ ▷_{C₂,σ} S` (it holds of every `TwistedSmash`): `G` acts
through `A` only. The source's action is diagonal through `A` and `C` (Schwede, Global homotopy
theory, §3.5, printed p. 338, pdf p. 355); here `g [a, y] = [g a, y]`, `S` carrying the trivial
action, so the half through `C` is not seen. -/
theorem twistedSmashSign_smul (n : ℕ) (g : ℤˣ) (a : ℤ) (y : OnePoint (Fin (n + 1) → ℝ)) :
    (twistedSmashSign.spectrum.obj.ρ g).f n (twistedSmashSign.proj n (a, y)) =
      twistedSmashSign.proj n ((g : ℤ) * a, y) := by
  rw [twistedSmashSign.proj_smul, signProd_smul, mul_one]

/-- `G` acts on `ℤ ▷_{C₂,σ} S` through `α^*W = σ`: `(-1) · [a, z] = [a, -z]` in level `0`, the
rewriting at `Γ` the graph of `α = id` (from `twistedSmashSign_smul` and `twistedSmashSign_twist`).
This is the source's description of the `G`-action via `α^*W` in this case (Schwede, Global
homotopy theory, §3.5, printed p. 339, pdf p. 356). -/
theorem twistedSmashSign_smul_twist (a : ℤ) (z : Fin (0 + 1) → ℝ) :
    (twistedSmashSign.spectrum.obj.ρ (-1)).f 0
        (twistedSmashSign.proj 0 (a, (z : OnePoint (Fin (0 + 1) → ℝ)))) =
      twistedSmashSign.proj 0 (a, ((-z : Fin (0 + 1) → ℝ) : OnePoint (Fin (0 + 1) → ℝ))) := by
  rw [twistedSmashSign_smul, twistedSmashSign_twist]
  congr 2
  rw [Units.val_neg, Units.val_one, neg_mul, one_mul, neg_neg]

/-- `1 ⊕ σ(-1)` acts on `S^{0+1}` by `z ↦ -z`. -/
theorem sphere_act_signHom_neg (z : Fin (0 + 1) → ℝ) :
    sphereSpectrum.act (0 + 1) (blk 1 (signHom (-1))) (z : OnePoint (Fin (0 + 1) → ℝ)) =
      ((-z : Fin (0 + 1) → ℝ) : OnePoint (Fin (0 + 1) → ℝ)) := by
  refine congrArg OnePoint.some ?_
  rw [blk_val, fromBlocks_mulVec']
  funext i
  fin_cases i
  show Fin.append _ _ (Fin.natAdd 0 (0 : Fin 1)) = (-z) (Fin.natAdd 0 (0 : Fin 1))
  rw [Fin.append_right]
  simp only [signHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_neg, Units.val_one,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Fin.natAdd_zero, Nat.reduceAdd, Fin.cast_eq_self,
    Fin.isValue, Matrix.mulVec_diagonal, neg_mul, one_mul, Pi.neg_apply]

/-- The product `a · z` of a point `[a, z]` of level `0` of `ℤ ▷_{C₂,σ} S`, `0` on the wedge:
it is invariant under the twist `(a, z) ∼ (k a, k z)`. -/
def signProduct : TsLevel ℤˣ ℤˣ signHom ℤ 0 0 → ℝ :=
  Quot.lift (fun p => (p.2 : OnePoint (Fin (0 + 1) → ℝ)).elim 0 fun v => (p.1 : ℝ) * v 0) (by
    have key : ∀ p : ℤ × OnePoint (Fin (0 + 1) → ℝ), (p.1 = 0 ∨ p.2 = ∞) →
        p.2.elim 0 (fun v => (p.1 : ℝ) * v 0) = 0 := by
      rintro ⟨a, y⟩ (h | h) <;> dsimp only at h <;> subst h
      · induction y using OnePoint.rec with
        | infty => rfl
        | coe v => show ((0 : ℤ) : ℝ) * v 0 = 0; rw [Int.cast_zero, zero_mul]
      · rfl
    rintro ⟨a, y⟩ ⟨a', y'⟩ r
    rcases tsRel_cases r with ⟨hp, hq⟩ | ⟨k, e⟩
    · exact (key _ hp).trans (key _ hq).symm
    · simp only at e
      obtain ⟨rfl, rfl⟩ := e
      rw [signProd_smul]
      rcases Int.units_eq_one_or k with rfl | rfl
      · induction y using OnePoint.rec with
        | infty => rfl
        | coe z =>
          have h1 : sphereSpectrum.act (0 + 1) (blk 1 (signHom 1))
              (z : OnePoint (Fin (0 + 1) → ℝ)) = (z : OnePoint (Fin (0 + 1) → ℝ)) := by
            rw [map_one, blk_one, sph_act_one]
          rw [h1]
          show (a : ℝ) * z 0 = (((1 * 1 : ℤˣ) : ℤ) * a : ℤ) * z 0
          push_cast
          ring
      · induction y using OnePoint.rec with
        | infty => rfl
        | coe z =>
          rw [sphere_act_signHom_neg]
          show (a : ℝ) * z 0 = (((1 * -1 : ℤˣ) : ℤ) * a : ℤ) * (-z) 0
          push_cast
          rw [Pi.neg_apply]
          ring)

/-- The twist by `σ` is seen: `[1, z] ≠ [-1, z]` at `z = 1` in level `0` of `ℤ ▷_{C₂,σ} S`
(the invariant `[a, z] ↦ a z` takes the values `1` and `-1`); without the twist (`ρW = 1`) the
two classes would agree. -/
theorem twistedSmashSign_twist_ne :
    twistedSmashSign.proj 0 (1, ((1 : Fin (0 + 1) → ℝ) : OnePoint (Fin (0 + 1) → ℝ))) ≠
      twistedSmashSign.proj 0 (-1, ((1 : Fin (0 + 1) → ℝ) : OnePoint (Fin (0 + 1) → ℝ))) :=
  fun e => by
    have := congrArg signProduct e
    change ((1 : ℤ) : ℝ) * (1 : Fin (0 + 1) → ℝ) 0 = ((-1 : ℤ) : ℝ) * (1 : Fin (0 + 1) → ℝ) 0
      at this
    norm_num at this

/-- Separation from the degenerate case on record (`twistedSmash_level_subsingleton`, `A` a
point): the class `[1, 0]` is not the basepoint, so no level of `ℤ ▷_{C₂,σ} S` is a point. -/
theorem twistedSmashSign_level_nontrivial (n : ℕ) :
    twistedSmashSign.proj n (1, ((0 : Fin (n + 1) → ℝ) : OnePoint (Fin (n + 1) → ℝ))) ≠
        twistedSmashSign.spectrum.obj.V.base n ∧
      ¬ Subsingleton (twistedSmashSign.spectrum.obj.V.X n) := by
  have h1 : signSmashSupport n
      (twistedSmashSign.proj n (1, ((0 : Fin (n + 1) → ℝ) : OnePoint (Fin (n + 1) → ℝ)))) =
      true := rfl
  have h2 : signSmashSupport n (twistedSmashSign.spectrum.obj.V.base n) = false := rfl
  have hne : twistedSmashSign.proj n (1, ((0 : Fin (n + 1) → ℝ) : OnePoint (Fin (n + 1) → ℝ))) ≠
      twistedSmashSign.spectrum.obj.V.base n := fun e => by
    have := congrArg (signSmashSupport n) e
    rw [h1, h2] at this
    exact Bool.noConfusion this
  exact ⟨hne, fun hs => hne (@Subsingleton.elim _ hs _ _)⟩

end WirthmullerSanity

