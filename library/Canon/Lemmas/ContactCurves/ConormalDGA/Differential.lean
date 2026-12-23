/-
Consequences of the definition of the conormal differential.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Action
import Canon.Lemmas.ContactCurves.ConormalDGA.Weight
import Canon.Lemmas.KnotContact.OfficialDifferential
import Mathlib.Data.ZMod.Basic

/-!
# The conormal differential: action and dependence on choices

* `ContactCurves.ConormalDGA.apply_mem_span_short_words`: the words of the differential of a
  chord lower the degree by one and do not raise the action.
* `ContactCurves.ConormalDGA.map_apply_eq`: reduced mod two with every monomial of the
  coefficients sent to one, the differential does not depend on the framing, capping operators and
  capping paths.
* `ContactCurves.ConormalDGA.ne_zero_of_odd`: with an odd number of classes of rigid discs at a
  chord its differential does not vanish.
-/

open ComplementaryLemmas Supplements

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d d' : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- Discs that are the same have the same word. -/
private theorem boundaryWord_eq {D E : ConeDisc K J} (h : D.IsSame E) :
    boundaryWord E = boundaryWord D := by
  simp only [← backwards_lineWord (RingHom.id Coefficient), lineWord_eq_of_isSame h]

/-- The differential of a chord is a combination of words that lower the degree by one and whose
chords are no longer, in total, than the chord. -/
theorem apply_mem_span_short_words (h : IsConormalDifferential K J d) (c : ReebChord K) :
    d c ∈ Submodule.span Coefficient
      {w | ∃ l : List (ReebChord K), (l.map ReebChord.degree).sum + 1 = c.degree ∧
        (l.map ReebChord.length).sum ≤ c.length ∧
        w = (l.map (FreeAlgebra.ι Coefficient)).prod} := by
  obtain ⟨-, _, _, _, _, _, _, _, hd⟩ := isConormalDifferential_iff.1 h
  obtain ⟨n, D, σ, m, hD, -, -, e⟩ := hd c
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨_, ?_, ?_, rfl⟩
  · rw [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn, ← (hD i).1.1, (hD i).1.2]
    rfl
  · rw [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn, ← (hD i).1.1]
    exact sum_length_le (D i)

section ModTwo

variable {A : Type*} [Ring A] (φ : FreeAlgebra Coefficient (ReebChord K) →+* A)

/-- The coefficient of a disc disappears on reduction mod two at `λ = μ = U = 1`. -/
theorem map_single_smul (h2 : (2 : A) = 0)
    (hφ : ∀ v, φ (algebraMap Coefficient _ (AddMonoidAlgebra.single v 1)) = 1)
    (v : Fin 3 →₀ ℤ) (σ : ℤˣ) (x : FreeAlgebra Coefficient (ReebChord K)) :
    φ ((AddMonoidAlgebra.single v (σ : ℤ) : Coefficient) • x) = φ x := by
  rw [Algebra.smul_def, map_mul]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp [hφ v]
  · have e : (-1 : A) = 1 := neg_eq_of_add_eq_zero_left (by rw [one_add_one_eq_two, h2])
    rw [Units.val_neg, Units.val_one, AddMonoidAlgebra.single_neg, map_neg, map_neg, hφ v, e,
      one_mul]

/-- Reduced mod two a sum over discs is the sum of the words of any complete list without
repetition of the rigid discs. -/
private theorem map_apply_eq_sum (h2 : (2 : A) = 0)
    (hφ : ∀ v, φ (algebraMap Coefficient _ (AddMonoidAlgebra.single v 1)) = 1)
    (h : IsConormalDifferential K J d) {c : ReebChord K} {n : ℕ} (E : Fin n → ConeDisc K J)
    (hE : ∀ i, (E i).positive = c ∧ (E i).IsRigid) (hinj : ∀ i j, (E i).IsSame (E j) → i = j)
    (hall : ∀ F : ConeDisc K J, F.positive = c → F.IsRigid → ∃ i, (E i).IsSame F) :
    φ (d c) = ∑ i, φ (boundaryWord (E i)) := by
  obtain ⟨-, _, _, _, _, _, _, _, hd⟩ := isConormalDifferential_iff.1 h
  obtain ⟨k, D, σ, m, hD, hDinj, hDall, e⟩ := hd c
  rw [e, map_sum]
  simp only [map_single_smul φ h2 hφ]
  choose f hf using fun i => hall (D i) (hD i).1.1 (hD i).1.2
  refine Fintype.sum_bijective f ⟨fun i j hij => ?_, fun j => ?_⟩ _ _ fun i => ?_
  · exact hDinj i j (isSame_trans (isSame_symm (hf i)) (hij ▸ hf j))
  · obtain ⟨i, hi, -⟩ := hDall (E j) (hE j)
    exact ⟨i, hinj _ _ (isSame_trans (hf i) hi)⟩
  · rw [boundaryWord_eq (hf i)]

/-- Two differentials for the same data, with whatever choices, agree after reduction mod two at
`λ = μ = U = 1`. -/
theorem map_apply_eq (h2 : (2 : A) = 0)
    (hφ : ∀ v, φ (algebraMap Coefficient _ (AddMonoidAlgebra.single v 1)) = 1)
    (h : IsConormalDifferential K J d) (h' : IsConormalDifferential K J d') (c : ReebChord K) :
    φ (d c) = φ (d' c) := by
  obtain ⟨-, _, _, _, _, _, _, _, hd'⟩ := isConormalDifferential_iff.1 h'
  obtain ⟨k, D, σ, m, hD, hDinj, hDall, -⟩ := hd' c
  have hall (F : ConeDisc K J) (hF : F.positive = c) (hF' : F.IsRigid) : ∃ i, (D i).IsSame F :=
    (hDall F ⟨hF, hF'⟩).imp fun _ h => h.1
  rw [map_apply_eq_sum φ h2 hφ h D (fun i => (hD i).1) hDinj hall,
    map_apply_eq_sum φ h2 hφ h' D (fun i => (hD i).1) hDinj hall]

end ModTwo

/-- Reduction mod two at `λ = μ = U = 1`, with every chord sent to one. -/
theorem exists_evaluation (X : Type*) :
    ∃ φ : FreeAlgebra Coefficient X →+* ZMod 2,
      (∀ v, φ (algebraMap Coefficient _ (AddMonoidAlgebra.single v 1)) = 1) ∧
        ∀ x, φ (FreeAlgebra.ι Coefficient x) = 1 := by
  let ε : Coefficient →+* ZMod 2 := (AddMonoidAlgebra.lift ℤ (ZMod 2) (Fin 3 →₀ ℤ) 1).toRingHom
  let : Algebra Coefficient (ZMod 2) := ε.toAlgebra
  refine ⟨(FreeAlgebra.lift Coefficient fun _ : X => (1 : ZMod 2)).toRingHom, fun v => ?_,
    fun x => ?_⟩
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    simp [ε, AddMonoidAlgebra.lift_single]
  · simp

/-- With an odd number of classes of rigid discs at a chord, its differential is not zero. -/
theorem ne_zero_of_odd (h : IsConormalDifferential K J d) {c : ReebChord K} {n : ℕ} (hn : Odd n)
    (E : Fin n → ConeDisc K J) (hE : ∀ i, (E i).positive = c ∧ (E i).IsRigid)
    (hinj : ∀ i j, (E i).IsSame (E j) → i = j)
    (hall : ∀ F : ConeDisc K J, F.positive = c → F.IsRigid → ∃ i, (E i).IsSame F) :
    d c ≠ 0 := by
  obtain ⟨φ, hφ, hι⟩ := exists_evaluation (ReebChord K)
  intro h0
  have key := map_apply_eq_sum φ (by decide) hφ h E hE hinj hall
  have hw (i) : φ (boundaryWord (E i)) = 1 := by
    rw [boundaryWord, map_list_prod, List.map_map]
    exact List.prod_eq_one fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact hι y
  simp only [h0, map_zero, hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at key
  exact absurd key.symm (by rw [ZMod.natCast_eq_one_iff_odd.2 hn]; decide)

end ContactCurves.ConormalDGA

end
