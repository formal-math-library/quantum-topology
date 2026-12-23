/-
The residue of a differential at a place of a curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Differential
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Local
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Form

/-!
# The residue at a place

The ring of a place is nearly stable under the field, so differentials have residues there.  A form
is regular at the place when all its multiples by elements of the ring have residue zero; this
says that its coefficient against the differential of a uniformiser is regular.

## Main definitions

* `CurveField.placeResidue`, `CurveField.regularForms`.

## Main results

* `CurveField.placeResidue_inv_smul_D`: the residue of `dπ/π` is one.
* `CurveField.D_ne_zero_of_ord_eq_one`, `CurveField.smul_D_mem_regularForms_iff`,
  `CurveField.D_mem_regularForms`, `CurveField.exists_smul_mem_regularForms_iff`.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

/-- A subspace of finite codimension in a nearly stable one is nearly stable. -/
theorem IsNearlyStable.of_le {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
    {V : Type*} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    {A B : Submodule k V} (hAB : A ≤ B) [FiniteDimensional k (B ⧸ A.comap B.subtype)]
    (hB : IsNearlyStable R B) : IsNearlyStable R A := fun r => by
  set φ := A.mkQ ∘ₗ mulOp V r ∘ₗ A.subtype
  let q : V ⧸ A →ₗ[k] V ⧸ B := Submodule.factor hAB
  refine Submodule.fg_of_fg_map_of_fg_inf_ker q ?_ ?_
  · have h : q ∘ₗ φ = (B.mkQ ∘ₗ mulOp V r ∘ₗ B.subtype) ∘ₗ Submodule.inclusion hAB := rfl
    rw [← LinearMap.range_comp, h]
    exact (hB r).comp_right _
  · have hle : LinearMap.ker q ≤
        (Submodule.mapQ (A.comap B.subtype) A B.subtype le_rfl).range := fun z hz => by
      obtain ⟨v, rfl⟩ := A.mkQ_surjective z
      exact ⟨Submodule.Quotient.mk ⟨v, (Submodule.Quotient.mk_eq_zero B).1 hz⟩, rfl⟩
    have := Submodule.finiteDimensional_of_le (le_trans inf_le_right hle : φ.range ⊓ q.ker ≤ _)
    exact Submodule.FG.of_finite

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- **The ring of a place is nearly stable under the field.** -/
theorem isNearlyStable_regular (x : Place k K) : IsNearlyStable K (regular x) := fun r => by
  set φ := (regular x).mkQ ∘ₗ mulOp K r ∘ₗ (regular x).subtype
  set M := ordGE x (min 0 (ord x r))
  let ψ : M ⧸ (regular x).comap M.subtype →ₗ[k] K ⧸ regular x :=
    Submodule.mapQ _ _ M.subtype le_rfl
  have hM := (relIndex_ordGE x (min 0 (ord x r))).1.1
  have : FiniteDimensional k (M ⧸ (regular x).comap M.subtype) := hM
  have hle : φ.range ≤ ψ.range := by
    rintro _ ⟨a, rfl⟩
    have hra : r * (a : K) ∈ M := by
      have := mul_mem_ordGE (f := r) (n := min 0 (ord x r))
        (Or.inr (min_le_right _ _)) ((ordGE_zero x).symm ▸ a.2 : (a : K) ∈ ordGE x 0)
      rwa [add_zero] at this
    exact ⟨Submodule.Quotient.mk ⟨r * a, hra⟩, rfl⟩
  have := Submodule.finiteDimensional_of_le hle
  exact Submodule.FG.of_finite

/-- The residue of a differential at a place. -/
noncomputable def placeResidue (x : Place k K) : Ω[K⁄k] →ₗ[k] k :=
  residueForm (isNearlyStable_regular x)

/-- The residue of `f • D g` at a place. -/
@[simp]
theorem placeResidue_smul_D (x : Place k K) (f g : K) :
    placeResidue x (f • D k K g) = residue (regular x) f g :=
  residueForm_smul_D _ f g

/-- The residue of an exact differential is zero. -/
theorem placeResidue_D (x : Place k K) (g : K) : placeResidue x (D k K g) = 0 :=
  residueForm_D _ g

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The residue of regular elements is zero. -/
theorem residue_regular_eq_zero {x : Place k K} {f g : K} (hf : f ∈ x.ring) (hg : g ∈ x.ring) :
    residue (regular x) f g = 0 :=
  residue_eq_zero_of_stable (fun _ hv => mem_regular.2 (mul_mem hf (mem_regular.1 hv)))
    fun _ hv => mem_regular.2 (mul_mem hg (mem_regular.1 hv))

/-- **The residue of `dπ/π` at a place is one.** -/
theorem placeResidue_inv_smul_D (x : Place k K) {π : K} (hπ : ord x π = 1) :
    placeResidue x (π⁻¹ • D k K π) = 1 := by
  have hπ0 : π ≠ 0 := fun h => by simp [h] at hπ
  have hmem : π ∈ x.ring := mem_ring_of_ord_nonneg x (by omega)
  let P : k → regular x → Prop := fun c a => π⁻¹ * ((a : K) - algebraMap k K c) ∈ x.ring
  have hex : ∀ a, ∃ c, P c a := fun a => by
    obtain ⟨c, hc | hc⟩ := exists_sub_algebraMap_ord_pos x a.2
    · exact ⟨c, by simp [P, hc]⟩
    · refine ⟨c, mem_ring_of_ord_nonneg x ?_⟩
      rw [ord_mul x (inv_ne_zero hπ0) (fun h => by simp [h] at hc), ord_inv, hπ]
      omega
  have huniq : ∀ {a c c'}, P c a → P c' a → c = c' := fun {a c c'} h h' => by
    by_contra hne
    have h1 : π⁻¹ * algebraMap k K (c' - c) ∈ x.ring := by
      rw [show π⁻¹ * algebraMap k K (c' - c) =
        π⁻¹ * ((a : K) - algebraMap k K c) - π⁻¹ * ((a : K) - algebraMap k K c') by
        rw [map_sub]; ring]
      exact sub_mem h h'
    have hne' : algebraMap k K (c' - c) ≠ 0 :=
      (_root_.map_ne_zero _).2 (sub_ne_zero.2 (Ne.symm hne))
    rw [mem_ring_iff x (mul_ne_zero (inv_ne_zero hπ0) hne'),
      ord_mul x (inv_ne_zero hπ0) hne', ord_inv, hπ, ord_algebraMap] at h1
    omega
  choose v hv using hex
  let l : regular x →ₗ[k] k :=
    { toFun := v
      map_add' := fun a b => huniq (hv _) (by
        simp only [P, Submodule.coe_add, map_add]
        convert add_mem (hv a) (hv b) using 1
        ring)
      map_smul' := fun c a => huniq (hv _) (by
        simp only [P, RingHom.id_apply, Submodule.coe_smul, smul_eq_mul, Algebra.smul_def, map_mul]
        convert mul_mem (x.algebraMap_mem c) (hv a) using 1
        ring) }
  rw [placeResidue_smul_D]
  refine residue_inv_self (inv_mul_cancel₀ hπ0) (fun _ ha => mem_regular.2 (mul_mem hmem (mem_regular.1 ha)))
    (e := ⟨1, one_mem x.ring⟩) l (huniq (hv _) (by simp [P])) fun a => ⟨fun h => ?_, ?_⟩
  · have h' := hv a
    change v a = 0 at h
    simp only [P, h, map_zero, sub_zero] at h'
    exact ⟨_, h', by simp [hπ0]⟩
  · rintro ⟨b, hb, hab⟩
    refine huniq (hv a) ?_
    simp only [P, hab, map_zero, sub_zero, smul_eq_mul]
    rwa [inv_mul_cancel_left₀ hπ0]

/-- The differential of a uniformiser is not zero. -/
theorem D_ne_zero_of_ord_eq_one (x : Place k K) {π : K} (hπ : ord x π = 1) : D k K π ≠ 0 :=
  fun h => zero_ne_one (α := k) <| by rw [← placeResidue_inv_smul_D x hπ, h, smul_zero, map_zero]

/-- The forms regular at a place: every multiple by a regular element has residue zero. -/
def regularForms (x : Place k K) : Submodule k Ω[K⁄k] where
  carrier := {ω | ∀ h ∈ x.ring, placeResidue x (h • ω) = 0}
  add_mem' ha hb h hh := by rw [smul_add, map_add, ha h hh, hb h hh, add_zero]
  zero_mem' h _ := by rw [smul_zero, map_zero]
  smul_mem' c ω hω h hh := by rw [smul_comm, map_smul, hω h hh, smul_zero]

/-- Membership in the regular forms. -/
theorem mem_regularForms {x : Place k K} {ω : Ω[K⁄k]} :
    ω ∈ regularForms x ↔ ∀ h ∈ x.ring, placeResidue x (h • ω) = 0 :=
  Iff.rfl

/-- Regular forms are stable under regular elements. -/
theorem smul_mem_regularForms {x : Place k K} {f : K} (hf : f ∈ x.ring) {ω : Ω[K⁄k]}
    (hω : ω ∈ regularForms x) : f • ω ∈ regularForms x := fun h hh => by
  rw [smul_smul]
  exact hω _ (mul_mem hh hf)

/-- The differential of a regular element is regular. -/
theorem D_mem_regularForms {x : Place k K} {g : K} (hg : g ∈ x.ring) :
    D k K g ∈ regularForms x := fun h hh => by
  rw [placeResidue_smul_D, residue_regular_eq_zero hh hg]

/-- The residue of a regular form is zero. -/
theorem placeResidue_eq_zero {x : Place k K} {ω : Ω[K⁄k]} (hω : ω ∈ regularForms x) :
    placeResidue x ω = 0 := by
  simpa using hω 1 (one_mem x.ring)

/-- **A form is regular exactly when its coefficient at the differential of a uniformiser is.** -/
theorem smul_D_mem_regularForms_iff (x : Place k K) {π : K} (hπ : ord x π = 1) (f : K) :
    f • D k K π ∈ regularForms x ↔ f ∈ x.ring := by
  refine ⟨fun h => by_contra fun hf => ?_, fun hf => smul_mem_regularForms hf
    (D_mem_regularForms (mem_ring_of_ord_nonneg x (by omega)))⟩
  have hf0 : f ≠ 0 := fun h0 => hf (h0 ▸ zero_mem x.ring)
  have hπ0 : π ≠ 0 := fun h => by simp [h] at hπ
  have hlt := ord_neg_of_notMem x hf
  have h1 := h (π⁻¹ * f⁻¹) (mem_ring_of_ord_nonneg x (by
    rw [ord_mul x (inv_ne_zero hπ0) (inv_ne_zero hf0), ord_inv, ord_inv, hπ]; omega))
  rw [smul_smul, inv_mul_cancel_right₀ hf0, placeResidue_inv_smul_D x hπ] at h1
  exact one_ne_zero h1

variable [CharZero k]

/-- **The regular multiples of a nonzero form are those of order above a bound.** -/
theorem exists_smul_mem_regularForms_iff (x : Place k K) {η : Ω[K⁄k]} (hη : η ≠ 0) :
    ∃ n : ℤ, ∀ h : K, h • η ∈ regularForms x ↔ h ∈ ordGE x n := by
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one x hπ) η
  have hf : f ≠ 0 := fun h => hη (by rw [h, zero_smul])
  refine ⟨-ord x f, fun h => ?_⟩
  rw [smul_smul, smul_D_mem_regularForms_iff x hπ, mem_ordGE]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  rw [mem_ring_iff x (mul_ne_zero hh hf), ord_mul x hh hf, or_iff_right hh]
  omega

end CurveField
