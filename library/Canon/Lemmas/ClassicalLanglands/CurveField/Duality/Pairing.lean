import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical

/-!
# Families paired into the differentials

If a pairing of two spaces into the differentials is perfect and one lattice family is the dual of
another under it, the sum of the residues pairs the sections of the one perfectly with the first
cohomology of the other.  For the family of a line that the differentials identify with the regular
forms this is the isomorphism of the first cohomology with the constants.

## Main definitions

* `CurveField.sectionsPairing`, `CurveField.residueTrace`.

## Main results

* `CurveField.isPerfPair_sectionsPairing`, `CurveField.sectionsPairing_mk`,
  `CurveField.residueTrace_mk`.
-/

open AlgebraicSet KaehlerDifferential Module

noncomputable section

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {V' : Type*} [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V']
  {L : Place k K → Submodule k V} {L' : Place k K → Submodule k V'}

/-- The sections of the dual family, through a pairing under which it is a family. -/
def sectionsToDualForms (β : V' →ₗ[K] V →ₗ[K] Ω[K⁄k])
    (h : ∀ x v, v ∈ L' x ↔ ∀ u ∈ L x, β v u ∈ regularForms x) : H0 L' →ₗ[k] dualForms L :=
  LinearMap.codRestrict _ ((β.restrictScalars k).comp (H0 L').subtype) fun v ↦
    mem_dualForms.mpr fun x ↦ (h x v.1).mp ((Submodule.mem_iInf _).mp v.2 x)

omit [CharZero k] [IsScalarTower k K V] in
/-- A perfect pairing gives every section of the dual family. -/
theorem bijective_sectionsToDualForms {β : V' →ₗ[K] V →ₗ[K] Ω[K⁄k]} (hβ : Function.Bijective β)
    (h : ∀ x v, v ∈ L' x ↔ ∀ u ∈ L x, β v u ∈ regularForms x) :
    Function.Bijective (sectionsToDualForms β h) := by
  refine ⟨fun v w hvw ↦ Subtype.ext (hβ.1 (congrArg Subtype.val hvw)), fun φ ↦ ?_⟩
  obtain ⟨v, hv⟩ := hβ.2 φ.1
  exact ⟨⟨v, (Submodule.mem_iInf _).mpr fun x ↦ (h x v).mpr (hv ▸ mem_dualForms.mp φ.2 x)⟩,
    Subtype.ext hv⟩

/-- The sum of the residues, on the sections of one family and the first cohomology of the other. -/
def sectionsPairing (hL : IsLatticeFamily L) (β : V' →ₗ[K] V →ₗ[K] Ω[K⁄k])
    (h : ∀ x v, v ∈ L' x ↔ ∀ u ∈ L x, β v u ∈ regularForms x) : H0 L' →ₗ[k] H1 L →ₗ[k] k :=
  (dualityPairing hL).comp (sectionsToDualForms β h)

/-- The pairing at the class of an adele. -/
theorem sectionsPairing_mk (hL : IsLatticeFamily L) (β : V' →ₗ[K] V →ₗ[K] Ω[K⁄k])
    (h : ∀ x v, v ∈ L' x ↔ ∀ u ∈ L x, β v u ∈ regularForms x) (v : H0 L') (a : adeles L) :
    sectionsPairing hL β h v (Submodule.Quotient.mk a) =
      ∑ᶠ x, placeResidue x (β v.1 (a.1 x)) :=
  rfl

/-- **Residues pair the sections and the first cohomology perfectly.** -/
theorem isPerfPair_sectionsPairing (hL : IsLatticeFamily L) {β : V' →ₗ[K] V →ₗ[K] Ω[K⁄k]}
    (hβ : Function.Bijective β) (h : ∀ x v, v ∈ L' x ↔ ∀ u ∈ L x, β v u ∈ regularForms x) :
    (sectionsPairing hL β h).IsPerfPair :=
  have := isPerfPair_dualityPairing hL
  LinearMap.IsPerfPair.compl₁₂ (dualityPairing hL)
    (LinearEquiv.ofBijective _ (bijective_sectionsToDualForms hβ h)) (LinearEquiv.refl k (H1 L))

/-- A linear isomorphism with the differentials, as a pairing with the field. -/
def scalarPairing (φ : V ≃ₗ[K] Ω[K⁄k]) : K →ₗ[K] V →ₗ[K] Ω[K⁄k] :=
  LinearMap.toSpanSingleton K _ φ.toLinearMap

variable [Nontrivial V]

omit [IsAlgClosed k] [Module k V] [IsScalarTower k K V] in
/-- The pairing with the field is perfect. -/
theorem bijective_scalarPairing (φ : V ≃ₗ[K] Ω[K⁄k]) : Function.Bijective (scalarPairing φ) := by
  obtain ⟨η, hη⟩ : ∃ η : Ω[K⁄k], η ≠ 0 :=
    let ⟨v, hv⟩ := exists_ne (0 : V)
    ⟨φ v, φ.map_ne_zero_iff.mpr hv⟩
  refine ⟨fun a b h ↦ smul_left_injective K hη ?_, fun ψ ↦ ?_⟩
  · simpa [scalarPairing] using LinearMap.congr_fun h (φ.symm η)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_ne_zero hη (ψ (φ.symm η))
  refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_smul_eq_of_ne_zero hη (φ v)
  have hv : v = d • φ.symm η := φ.injective (by rw [map_smul, φ.apply_symm_apply, hd])
  rw [hv, map_smul ψ, ← hc]
  simp [scalarPairing, smul_comm d c]

omit [IsScalarTower k K V] in
/-- The multipliers of the family of the regular forms are the rings. -/
theorem mem_ring_iff_scalarPairing (φ : V ≃ₗ[K] Ω[K⁄k])
    (h : ∀ x v, v ∈ L x ↔ φ v ∈ regularForms x) (x : Place k K) (c : K) :
    c ∈ regular x ↔ ∀ v ∈ L x, scalarPairing φ c v ∈ regularForms x := by
  refine ⟨fun hc v hv ↦ smul_mem_regularForms hc ((h x v).mp hv), fun hc ↦ ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : Ω[K⁄k], η ≠ 0 :=
    let ⟨v, hv⟩ := exists_ne (0 : V)
    ⟨φ v, φ.map_ne_zero_iff.mpr hv⟩
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  set g := π ^ (-formOrder x η) with hg
  have hordg : ord x g = -formOrder x η := by rw [hg, ord_zpow, hπ, mul_one]
  have hg0 : g ≠ 0 := zpow_ne_zero _ hπ0
  have hmem : φ.symm (g • η) ∈ L x := (h x _).mpr (by
    rw [φ.apply_symm_apply, smul_mem_regularForms_iff x hη]
    exact Or.inr hordg.ge)
  have h' := hc _ hmem
  simp only [scalarPairing, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
    LinearEquiv.coe_coe, φ.apply_symm_apply, smul_smul, smul_mem_regularForms_iff x hη] at h'
  rcases eq_or_ne c 0 with rfl | hc0
  · exact zero_mem _
  have h2 := h'.resolve_left (mul_ne_zero hc0 hg0)
  rw [ord_mul x hc0 hg0, hordg] at h2
  rw [← ordGE_zero]
  exact Or.inr (by omega)

/-- **The first cohomology of the regular forms is the line of constants.** -/
theorem bijective_residueTrace (hL : IsLatticeFamily L) (φ : V ≃ₗ[K] Ω[K⁄k])
    (h : ∀ x v, v ∈ L x ↔ φ v ∈ regularForms x) :
    Function.Bijective (sectionsPairing hL (scalarPairing φ) (mem_ring_iff_scalarPairing φ h)
      ⟨1, (Submodule.mem_iInf _).mpr fun x ↦ one_mem x.ring⟩) := by
  let p := sectionsPairing hL (scalarPairing φ) (mem_ring_iff_scalarPairing φ h)
  let one : H0 (regular : Place k K → Submodule k K) :=
    ⟨1, (Submodule.mem_iInf _).mpr fun x ↦ one_mem x.ring⟩
  have hp : p.IsPerfPair :=
    isPerfPair_sectionsPairing hL (bijective_scalarPairing φ) (mem_ring_iff_scalarPairing φ h)
  have hspan : ∀ v : H0 (regular : Place k K → Submodule k K), ∃ c : k, c • one = v := fun v ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((congrArg (v.1 ∈ ·) (H0_regular (k := k) (K := K))).mp v.2)
    exact ⟨c, Subtype.ext hc⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_, fun c ↦ ?_⟩
  · refine (LinearMap.IsPerfPair.bijective_right p).1 (LinearMap.ext fun v ↦ ?_)
    obtain ⟨d, rfl⟩ := hspan v
    change p (d • one) a = p (d • one) 0
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_zero, smul_zero,
      show p one a = 0 from ha, smul_zero]
  · have hne : p one ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (congrArg Subtype.val
      ((LinearMap.IsPerfPair.bijective_left p).1 (h0.trans (map_zero p).symm)))
    exact LinearMap.surjective_of_ne_zero hne c

/-- The sum of the residues on the first cohomology of the regular forms. -/
def residueTrace (hL : IsLatticeFamily L) (φ : V ≃ₗ[K] Ω[K⁄k])
    (h : ∀ x v, v ∈ L x ↔ φ v ∈ regularForms x) : H1 L ≃ₗ[k] k :=
  LinearEquiv.ofBijective _ (bijective_residueTrace hL φ h)

/-- The trace of the class of an adele. -/
theorem residueTrace_mk (hL : IsLatticeFamily L) (φ : V ≃ₗ[K] Ω[K⁄k])
    (h : ∀ x v, v ∈ L x ↔ φ v ∈ regularForms x) (a : adeles L) :
    residueTrace hL φ h (Submodule.Quotient.mk a) = ∑ᶠ x, placeResidue x (φ (a.1 x)) := by
  refine (sectionsPairing_mk hL _ _ _ a).trans (finsum_congr fun x ↦ congrArg _ ?_)
  simp [scalarPairing]

end CurveField

end
