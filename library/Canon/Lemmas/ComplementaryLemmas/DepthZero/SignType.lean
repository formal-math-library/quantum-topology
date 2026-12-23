/-
The sign character of GL(2) over the field with two elements is a cuspidal type.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.CuspidalType
import Canon.Lemmas.ComplementaryLemmas.DepthZero.IntegralMatrices
import Canon.Lemmas.ComplementaryLemmas.DepthZero.SignCharacter
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# A cuspidal type of depth zero

Let `F` be a local field whose residue field has two elements. The sign character of `GL(2)` over
the residue field, on the group `F^× GL(2, 𝒪_F)`, is a cuspidal type.

## Main definitions

* `ComplementaryLemmas.DepthZero.signType`
-/

noncomputable section

open Matrix ValuativeRel GeneralLinearGroup Topology

namespace ComplementaryLemmas.DepthZero

theorem diag_mul_upperRightHom {F : Type*} [Field F] (t : Fˣ) (x : F) :
    diag t * upperRightHom x * (diag t)⁻¹ = upperRightHom (x * (t : F)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_diag, mul_apply]

theorem continuous_diag {F : Type*} [Field F] [TopologicalSpace F] :
    Continuous (diag : Fˣ → GL (Fin 2) F) := by
  refine Continuous.units_map _ (Continuous.matrix_diagonal (continuous_pi fun i => ?_))
  fin_cases i
  exacts [continuous_const, continuous_id]

section Valuation

variable (F : Type*) [Field F] [ValuativeRel F]

theorem incl_upperRightHom (x : 𝒪[F]) : incl (upperRightHom x) = upperRightHom (x : F) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem incl_mem (k : GL (Fin 2) 𝒪[F]) : incl k ∈ latticeGroup F :=
  ⟨(k, 1), by rw [prodHom_apply, map_one, mul_one]⟩

theorem scalar_mem (a : Fˣ) : GeneralLinearGroup.scalar (Fin 2) a ∈ latticeGroup F :=
  ⟨(1, a), by rw [prodHom_apply, map_one, one_mul]⟩

theorem range_incl_le : (incl (F := F)).range ≤ latticeGroup F := by
  rintro _ ⟨k, rfl⟩
  exact incl_mem F k

theorem center_le : Subgroup.center (GL (Fin 2) F) ≤ latticeGroup F := by
  rw [center_eq_range_scalar]
  rintro _ ⟨a, rfl⟩
  exact scalar_mem F a

theorem residue_eq_zero_iff {x : 𝒪[F]} : IsLocalRing.residue 𝒪[F] x = 0 ↔ valuation F x < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right x.2)).symm

variable {F}

/-- If the elementary divisors of a matrix are not associated, it conjugates an integral matrix that
is congruent to the identity to one that is not. -/
theorem cartan_conj {g : GL (Fin 2) F} {a t : Fˣ} {k₁ k₂ : GL (Fin 2) 𝒪[F]} (ht : (t : F) ∈ 𝒪[F])
    (hg : g = GeneralLinearGroup.scalar (Fin 2) a * (incl k₁ * diag t * incl k₂)) :
    g * incl (k₂⁻¹ * upperRightHom ⟨t, ht⟩ * k₂) * g⁻¹ = incl (k₁ * upperRightHom 1 * k₁⁻¹) := by
  have h := diag_mul_upperRightHom t (t : F)
  rw [mul_inv_cancel₀ t.ne_zero] at h
  have hc := commute_scalar F (incl k₁ * upperRightHom 1 * (incl k₁)⁻¹) a
  have e : g * incl (k₂⁻¹ * upperRightHom ⟨t, ht⟩ * k₂) * g⁻¹ =
      GeneralLinearGroup.scalar (Fin 2) a * (incl k₁ * (diag t * upperRightHom (t : F) *
        (diag t)⁻¹) * (incl k₁)⁻¹) * (GeneralLinearGroup.scalar (Fin 2) a)⁻¹ := by
    rw [hg, map_mul, map_mul, map_inv, incl_upperRightHom]
    group
  rw [e, h, ← hc.eq, mul_inv_cancel_right, map_mul, map_mul, map_inv, incl_upperRightHom]
  rfl

theorem valuation_lt_one {g : GL (Fin 2) F} {a t : Fˣ} {k₁ k₂ : GL (Fin 2) 𝒪[F]}
    (ht : (t : F) ∈ 𝒪[F])
    (hg : g = GeneralLinearGroup.scalar (Fin 2) a * (incl k₁ * diag t * incl k₂))
    (h : g ∉ latticeGroup F) : valuation F t < 1 := by
  refine lt_of_le_of_ne ht fun h1 => h ?_
  obtain ⟨k, hk⟩ := exists_incl_eq (g := diag t) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [val_diag, one_mem, zero_mem, ht]) (by
    simpa [val_diag] using h1)
  rw [hg, ← hk]
  exact mul_mem (scalar_mem F a) (mul_mem (mul_mem (incl_mem F _) (incl_mem F _)) (incl_mem F _))

variable [Finite 𝓀[F]]

theorem sgnChar_incl (k : GL (Fin 2) 𝒪[F]) {g : latticeGroup F}
    (hg : (g : GL (Fin 2) F) = incl k) : sgnChar F g = sgn 𝓀[F] (red F k) :=
  sgnChar_mk F k 1 (by rw [hg, map_one, mul_one])

theorem sgn_conj (hk : Nat.card 𝓀[F] = 2) (k : GL (Fin 2) 𝒪[F]) :
    sgn 𝓀[F] (red F (k * upperRightHom 1 * k⁻¹)) = -1 := by
  have h : red F (upperRightHom 1) = upperRightHom 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, mul_inv_cancel_comm, h,
    sgn_upperRightHom_one hk]

theorem sgn_conj_of_lt {x : 𝒪[F]} (hx : valuation F x < 1) (k : GL (Fin 2) 𝒪[F]) :
    sgn 𝓀[F] (red F (k⁻¹ * upperRightHom x * k)) = 1 := by
  have h : red F (upperRightHom x) = 1 := by
    have := (residue_eq_zero_iff F).2 hx
    ext i j
    fin_cases i <;> fin_cases j <;> simp [this]
  have h' : red F (k⁻¹ * upperRightHom x * k) = 1 := by
    rw [map_mul, map_mul, map_inv, h, mul_one, inv_mul_cancel]
  rw [h', map_one]

end Valuation

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The integral matrices that reduce to the identity are an open subgroup. -/
theorem isOpen_ker_red :
    IsOpen (((red F).ker.map incl : Subgroup (GL (Fin 2) F)) : Set (GL (Fin 2) F)) := by
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  have h (i j : Fin 2) : ∀ᶠ g : GL (Fin 2) F in 𝓝 1,
      valuation F (g i j - (1 : Matrix (Fin 2) (Fin 2) F) i j) < 1 := by
    have hc : Filter.Tendsto (fun g : GL (Fin 2) F => g i j - (1 : Matrix (Fin 2) (Fin 2) F) i j)
        (𝓝 1) (𝓝 0) := by
      rw [← sub_self ((1 : Matrix (Fin 2) (Fin 2) F) i j)]
      exact ((Units.continuous_val.matrix_elem i j).sub continuous_const).tendsto 1
    exact hc ((IsValuativeTopology.hasBasis_nhds_zero' F).mem_of_mem one_ne_zero)
  filter_upwards [(isOpen_range_incl F).mem_nhds (one_mem _), h 0 0, h 0 1, h 1 0, h 1 1] with g hg
    h₀₀ h₀₁ h₁₀ h₁₁
  obtain ⟨k, rfl⟩ := hg
  refine ⟨k, ?_, rfl⟩
  have hk (i j : Fin 2) (hij : valuation F (incl k i j - (1 : Matrix (Fin 2) (Fin 2) F) i j) < 1) :
      red F k i j = (1 : Matrix (Fin 2) (Fin 2) 𝓀[F]) i j := by
    have h₁ (R S : Type _) [CommRing R] [CommRing S] (f : R →+* S) :
        (1 : Matrix (Fin 2) (Fin 2) S) i j = f ((1 : Matrix (Fin 2) (Fin 2) R) i j) := by
      rw [one_apply, one_apply, apply_ite f, map_one, map_zero]
    rw [h₁ _ _ (𝒪[F]).subtype] at hij
    rw [h₁ _ _ (IsLocalRing.residue 𝒪[F]), ← sub_eq_zero]
    exact (map_sub (IsLocalRing.residue 𝒪[F]) _ _).symm.trans ((residue_eq_zero_iff F).2 hij)
  change red F k = 1
  ext i j
  fin_cases i <;> fin_cases j
  exacts [hk 0 0 h₀₀, hk 0 1 h₀₁, hk 1 0 h₁₀, hk 1 1 h₁₁]

variable {F}

theorem isCompact_units {V : Set F} (hV : IsOpen V) (h0 : 0 ∈ V) :
    IsCompact (Units.val ⁻¹' (𝒪[F] \ V) : Set Fˣ) := by
  rw [Units.isEmbedding_val₀.isCompact_iff, Set.image_preimage_eq_of_subset]
  · exact (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace 𝒪[F]))).diff hV
  · exact fun x hx => ⟨Units.mk0 x fun h => hx.2 (h ▸ h0), rfl⟩

/-- The conjugates of small unipotent matrices lie in a given open subgroup. -/
theorem exists_isCompact {N : Subgroup (GL (Fin 2) F)} (hN : IsOpen (N : Set (GL (Fin 2) F))) :
    ∃ C : Set (GL (Fin 2) F), IsCompact C ∧ ∀ (t : Fˣ) (ht : (t : F) ∈ 𝒪[F])
      (k : GL (Fin 2) 𝒪[F]), diag t * incl k ∉ C → incl (k⁻¹ * upperRightHom ⟨t, ht⟩ * k) ∈ N := by
  have h : ∀ᶠ x : F in 𝓝 0, ∀ k ∈ ((incl (F := F)).range : Set (GL (Fin 2) F)),
      k⁻¹ * upperRightHom x * k ∈ N := by
    refine (isCompact_range_incl F).eventually_forall_of_forall_eventually fun k _ => ?_
    have hc : Continuous fun p : F × GL (Fin 2) F => p.2⁻¹ * upperRightHom p.1 * p.2 :=
      (continuous_snd.inv.mul (continuous_upperRightHom.comp continuous_fst)).mul continuous_snd
    exact hc.tendsto _ (hN.mem_nhds (by simp [one_mem]))
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 h
  refine ⟨(fun p : Fˣ × GL (Fin 2) F => diag p.1 * p.2) ''
    ((Units.val ⁻¹' (𝒪[F] \ V)) ×ˢ (incl (F := F)).range), ?_, fun t ht k hC => ?_⟩
  · exact ((isCompact_units hVo hV0).prod (isCompact_range_incl F)).image
      ((continuous_diag.comp continuous_fst).mul continuous_snd)
  · have htV : (t : F) ∈ V := by
      by_contra htV
      exact hC ⟨(t, incl k), ⟨⟨ht, htV⟩, k, rfl⟩, rfl⟩
    rw [map_mul, map_mul, map_inv, incl_upperRightHom]
    exact hV _ htV _ ⟨k, rfl⟩

theorem neg_one_ne_one : (-1 : ℂˣ) ≠ 1 := fun h => by
  have := congrArg Units.val h
  norm_num at this

variable (F) in
/-- The sign character of `GL(2)` over the field with two elements, on the group
`F^× GL(2, 𝒪_F)`. -/
def signType (hk : Nat.card 𝓀[F] = 2) : CuspidalType (GL (Fin 2) F) where
  J := latticeGroup F
  K := (incl (F := F)).range
  χ := sgnChar F
  isOpen_J := Subgroup.isOpen_mono (range_incl_le F) (isOpen_range_incl F)
  isCompact_K := isCompact_range_incl F
  le := range_incl_le F
  center_le := center_le F
  smooth := by
    refine ⟨_, isOpen_ker_red F, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨incl_mem F k, (sgnChar_incl k rfl).trans (by rw [show red F k = 1 from hk, map_one])⟩
  unitary j := by
    obtain ⟨⟨k, a⟩, hj⟩ := j.2
    rw [sgnChar_mk F k a hj.symm]
    rcases sgn_eq_one_or (red F k) with h | h <;> simp [h]
  intertwine g hg := by
    obtain ⟨a, t, k₁, k₂, ht, h⟩ := exists_cartan g
    have hc := cartan_conj ht h
    refine ⟨⟨_, incl_mem F _⟩, ⟨_, rfl⟩, hc ▸ incl_mem F _, ?_⟩
    rw [sgnChar_incl _ hc, sgnChar_incl _ rfl, sgn_conj hk,
      sgn_conj_of_lt (valuation_lt_one ht h hg)]
    exact neg_one_ne_one
  finite N hN := by
    obtain ⟨C, hC, h⟩ := exists_isCompact hN
    refine ⟨C, hC, fun g hg => ?_⟩
    obtain ⟨a, t, k₁, k₂, ht, h'⟩ := exists_cartan g
    have hc := cartan_conj ht h'
    refine ⟨_, h t ht k₂ fun h'' => ?_, hc ▸ incl_mem F _, ?_⟩
    · refine hg _ (mul_mem (scalar_mem F a) (incl_mem F k₁)) _ h'' ?_
      rw [h']
      group
    · rw [sgnChar_incl _ hc, sgn_conj hk]
      exact neg_one_ne_one

end ComplementaryLemmas.DepthZero
