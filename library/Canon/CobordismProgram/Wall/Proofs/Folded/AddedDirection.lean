import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic

/-!
# Critical data with one positive direction more

When the Hessian of data in dimension `n + 1` is that of data in dimension `n` on the first
coordinates plus a positive square of the last one, the cubic terms agree on the hyperplane and
the labels restrict, the two data are Morse, or births, of the same indices: a splitting kills
the last vector, so it is one of the hyperplane padded by zero.

## Main definitions

* `CobordismProgram.Folded.IsAddedDirection J J'`: `J` is `J'` with one positive direction more.

## Main results

* `CobordismProgram.Folded.IsAddedDirection.isInFiltration_iff`: the same conditions of the
  filtration.
-/

open Canon Module Matrix
open CobordismGeneral (CriticalData)
open CobordismGeneral.Generation (Coord)

noncomputable section

namespace CobordismProgram.Folded

variable {n : ℕ}

variable (n) in
/-- A coordinate vector of the hyperplane, padded by zero. -/
def padLast : Coord n →ₗ[ℝ] Coord (n + 1) where
  toFun a := Fin.snoc a 0
  map_add' a b := funext (Fin.lastCases (by simp) fun i ↦ by simp)
  map_smul' c a := funext (Fin.lastCases (by simp) fun i ↦ by simp)

variable (n) in
/-- The first coordinates. -/
def dropLast : Coord (n + 1) →ₗ[ℝ] Coord n :=
  LinearMap.funLeft ℝ ℝ Fin.castSucc

/-- Padding and then dropping gives back the vector. -/
theorem dropLast_padLast (a : Coord n) : dropLast n (padLast n a) = a :=
  funext fun i ↦ by simp [dropLast, padLast]

/-- Padding is injective. -/
theorem padLast_injective : Function.Injective (padLast n) :=
  Function.LeftInverse.injective (g := dropLast n) dropLast_padLast

/-- A padded vector has last coordinate zero. -/
theorem padLast_last (a : Coord n) : padLast n a (Fin.last n) = 0 := by
  simp [padLast]

/-- A vector with last coordinate zero is padded. -/
theorem padLast_dropLast {u : Coord (n + 1)} (h : u (Fin.last n) = 0) :
    padLast n (dropLast n u) = u :=
  funext (Fin.lastCases (by simp [padLast, h]) fun i ↦ by simp [dropLast, padLast])

/-- Dropping kills the last unit vector. -/
theorem dropLast_single_last : dropLast n (Pi.single (Fin.last n) 1) = 0 :=
  funext fun i ↦ by simp [dropLast, (Fin.castSucc_lt_last i).ne]

/-- Dropping the last coordinate is adjoint to padding. -/
theorem padLast_dotProduct (a : Coord n) (u : Coord (n + 1)) :
    padLast n a ⬝ᵥ u = a ⬝ᵥ dropLast n u := by
  simp [dotProduct, Fin.sum_univ_castSucc, padLast, dropLast]

/-- The same with the factors exchanged. -/
theorem dotProduct_padLast (u : Coord (n + 1)) (a : Coord n) :
    u ⬝ᵥ padLast n a = dropLast n u ⬝ᵥ a := by
  rw [dotProduct_comm, padLast_dotProduct, dotProduct_comm]

/-- The data `J` are the data `J'` with one positive direction more. -/
structure IsAddedDirection (J : CriticalData (n + 1)) (J' : CriticalData n) : Prop where
  /-- The Hessian is a bilinear form in the hyperplane plus a positive square. -/
  hessian : ∃ c > 0, ∃ B : Coord n →ₗ[ℝ] Coord n →ₗ[ℝ] ℝ,
    (∀ v w, J'.hessian v w = B v w) ∧ ∀ v w, J.hessian v w =
      B (dropLast n v) (dropLast n w) + c * (v (Fin.last n) * w (Fin.last n))
  /-- The cubic terms agree on the hyperplane. -/
  cubic : ∀ a, J.cubic (padLast n a) = J'.cubic a
  /-- The labels restrict. -/
  label : ∀ i, J'.label i = dropLast n (J.label i.castSucc)

variable {J : CriticalData (n + 1)} {J' : CriticalData n} {k : ℕ}

/-- A splitting of the larger data is one of the hyperplane, padded by zero. -/
theorem IsAddedDirection.exists_isSplitting (h : IsAddedDirection J J')
    {P : Coord (n + 1) →ₗ[ℝ] Coord (n + 1)} (hP : J.IsSplitting k P) :
    ∃ P' : Coord n →ₗ[ℝ] Coord n, J'.IsSplitting k P' ∧
      ∀ u, P u = padLast n (P' (dropLast n u)) := by
  obtain ⟨c, hc, B, hB, hH⟩ := h.hessian
  set e : Coord (n + 1) := Pi.single (Fin.last n) 1 with he
  have hlast : ∀ u : Coord (n + 1), u ⬝ᵥ e = u (Fin.last n) := fun u ↦ by simp [he]
  have hPe : P e = 0 := by
    by_contra hne
    have hnn : 0 ≤ P e (Fin.last n) := by
      rw [← hlast (P e), show P e ⬝ᵥ e = P e ⬝ᵥ P e by rw [← hP.symm, hP.idempotent]]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have ho := (hP.orth e e).1
    have hw := hP.neg e hne
    rw [hH] at ho hw
    simp only [map_sub, he, dropLast_single_last, zero_sub, map_neg, Pi.sub_apply,
      Pi.single_eq_same] at ho hw hnn
    nlinarith [mul_nonneg hc.le hnn]
  have hout : ∀ u, P u (Fin.last n) = 0 := fun u ↦ by
    rw [← hlast (P u), hP.symm, hPe, dotProduct_zero]
  let P' : Coord n →ₗ[ℝ] Coord n := (dropLast n).comp (P.comp (padLast n))
  have hpad : ∀ a, padLast n (P' a) = P (padLast n a) := fun a ↦ padLast_dropLast (hout _)
  have hPP' : ∀ u, P u = padLast n (P' (dropLast n u)) := fun u ↦ by
    have hu : u = padLast n (dropLast n u) + u (Fin.last n) • e :=
      funext (Fin.lastCases (by simp [padLast, he]) fun i ↦ by
        simp [dropLast, padLast, he, (Fin.castSucc_lt_last i).ne])
    rw [hpad]
    conv_lhs => rw [hu, map_add, map_smul, hPe, smul_zero, add_zero]
  have hH' : ∀ a b, J'.hessian a b = J.hessian (padLast n a) (padLast n b) := fun a b ↦ by
    simp [hB, hH, dropLast_padLast, padLast_last]
  refine ⟨P', ⟨fun a ↦ padLast_injective ?_, fun a b ↦ ?_, ?_, fun a b ↦ ?_, fun a ha ↦ ?_⟩,
    hPP'⟩
  · rw [hpad, hpad, hP.idempotent]
  · show dropLast n (P (padLast n a)) ⬝ᵥ b = a ⬝ᵥ dropLast n (P (padLast n b))
    rw [← padLast_dotProduct, ← dotProduct_padLast, hP.symm]
  · rw [← hP.finrank_range, show LinearMap.range P = (LinearMap.range P').map (padLast n) from
      le_antisymm (by rintro _ ⟨u, rfl⟩; exact ⟨_, ⟨_, rfl⟩, (hPP' u).symm⟩) (by
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨padLast n a, (hpad a).symm⟩)]
    exact (Submodule.equivMapOfInjective _ padLast_injective _).finrank_eq
  · rw [hH', hH', map_sub, hpad, hpad]
    exact hP.orth _ _
  · rw [hH', hpad]
    exact hP.neg _ fun hz ↦ ha (padLast_injective (by rw [hpad, hz, map_zero]))

/-- A splitting of the hyperplane, padded by zero, is one of the larger data. -/
theorem IsAddedDirection.isSplitting_pad (h : IsAddedDirection J J')
    {P : Coord n →ₗ[ℝ] Coord n} (hP : J'.IsSplitting k P) :
    J.IsSplitting k ((padLast n).comp (P.comp (dropLast n))) := by
  obtain ⟨c, -, B, hB, hH⟩ := h.hessian
  refine ⟨fun u ↦ ?_, fun u w ↦ ?_, ?_, fun u w ↦ ⟨?_, ?_⟩, fun u hu ↦ ?_⟩
  · simp only [LinearMap.comp_apply, dropLast_padLast, hP.idempotent]
  · simp only [LinearMap.comp_apply, padLast_dotProduct, dotProduct_padLast, hP.symm]
  · rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 fun a ↦ ⟨padLast n a, dropLast_padLast a⟩), ← hP.finrank_range]
    exact (Submodule.equivMapOfInjective _ padLast_injective _).finrank_eq.symm
  · simp only [LinearMap.comp_apply]
    rw [hH, map_sub, dropLast_padLast, ← hB]
    simp [padLast_last, dropLast_padLast, (hP.orth (dropLast n u) (dropLast n w)).1]
  · simp only [LinearMap.comp_apply]
    rw [hH, map_sub, dropLast_padLast, ← hB]
    simp [padLast_last, dropLast_padLast, (hP.orth (dropLast n u) (dropLast n w)).2]
  · simp only [LinearMap.comp_apply] at hu ⊢
    rw [hH, dropLast_padLast, ← hB]
    simpa [padLast_last] using hP.neg _ fun hz ↦ hu (by rw [hz, map_zero])

/-- Off the hyperplane the Hessian is positive where it is on it. -/
theorem IsAddedDirection.hessian_pos (h : IsAddedDirection J J') {u : Coord (n + 1)} (hu : u ≠ 0)
    (hpos : dropLast n u ≠ 0 → 0 < J'.hessian (dropLast n u) (dropLast n u)) :
    0 < J.hessian u u := by
  obtain ⟨c, hc, B, hB, hH⟩ := h.hessian
  rw [hH, ← hB]
  rcases eq_or_ne (dropLast n u) 0 with hz | hz
  · rw [hz, hB, map_zero, zero_add]
    exact mul_pos hc (mul_self_pos.2 fun hl ↦ hu (by rw [← padLast_dropLast hl, hz, map_zero]))
  · exact add_pos_of_pos_of_nonneg (hpos hz) (mul_nonneg hc.le (mul_self_nonneg _))

/-- Both are Morse of the same indices. -/
theorem IsAddedDirection.isMorse_iff (h : IsAddedDirection J J') :
    J.IsMorse k ↔ J'.IsMorse k := by
  obtain ⟨c, -, B, hB, hH⟩ := h.hessian
  constructor
  · rintro ⟨hk', P, hP, hpos, hli⟩
    obtain ⟨P', hP', hPP'⟩ := h.exists_isSplitting hP
    have hk : k ≤ n := by
      simpa [← hP'.finrank_range] using Submodule.finrank_le (LinearMap.range P')
    refine ⟨hk, P', hP', fun a ha hne ↦ ?_, ?_⟩
    · have := hpos (padLast n a) (by rw [hPP', dropLast_padLast, ha, map_zero])
        fun hz ↦ hne (padLast_injective (hz.trans (map_zero _).symm))
      simpa [hH, hB, dropLast_padLast, padLast_last] using this
    · refine LinearIndependent.of_comp (padLast n) ?_
      convert hli using 1
      funext i
      simp [hPP', h.label]
  · rintro ⟨hk, P, hP, hpos, hli⟩
    refine ⟨hk.trans n.le_succ, _, h.isSplitting_pad hP, fun u hu hne ↦ h.hessian_pos hne
      (hpos _ (padLast_injective (hu.trans (map_zero _).symm))), ?_⟩
    have hli' := hli.map' (padLast n) (LinearMap.ker_eq_bot.2 padLast_injective)
    convert hli' using 1 <;> first | rfl | (funext i; simp [h.label])

/-- Both are births of the same indices. -/
theorem IsAddedDirection.isBirth_iff (h : IsAddedDirection J J') :
    J.IsBirth k ↔ J'.IsBirth k := by
  obtain ⟨c, hc, B, hB, hH⟩ := h.hessian
  constructor
  · rintro ⟨hk', P, v, z, hP, hv, hv0, hker, hpos, hli, ⟨t, ht⟩, hz, hzk, hsign⟩
    obtain ⟨P', hP', hPP'⟩ := h.exists_isSplitting hP
    have hvl : v (Fin.last n) = 0 := by
      have := hker (Pi.single (Fin.last n) 1)
      rw [hH, dropLast_single_last, map_zero, zero_add] at this
      simpa [hc.ne'] using this
    have hzl : z (Fin.last n) = 0 := by
      simpa [hPP', padLast_last, hvl] using congrFun ht (Fin.last n)
    have hv' : P' (dropLast n v) = 0 :=
      padLast_injective ((hPP' v).symm.trans (hv.trans (map_zero _).symm))
    have hv0' : dropLast n v ≠ 0 := fun hz ↦ hv0 (by rw [← padLast_dropLast hvl, hz, map_zero])
    have hk : k < n := by
      refine lt_of_eq_of_lt hP'.finrank_range.symm ?_
      refine lt_of_lt_of_eq (Submodule.finrank_lt fun htop ↦ hv0' ?_) (by simp)
      obtain ⟨a, ha⟩ := htop.ge (Submodule.mem_top (x := dropLast n v))
      rw [← ha, ← hP'.idempotent, ha, hv']
    refine ⟨hk, P', dropLast n v, dropLast n z, hP', hv', hv0', fun a ↦ ?_, fun a ha hav hne ↦ ?_,
      ?_, ⟨t, ?_⟩, fun i ↦ ?_, ?_, ?_⟩
    · simpa [hH, hB, dropLast_padLast, padLast_last] using hker (padLast n a)
    · have := hpos (padLast n a) (by rw [hPP', dropLast_padLast, ha, map_zero])
        (by rw [padLast_dotProduct]; exact hav)
        fun hz ↦ hne (padLast_injective (hz.trans (map_zero _).symm))
      simpa [hH, hB, dropLast_padLast, padLast_last] using this
    · refine LinearIndependent.of_comp (padLast n) ?_
      convert hli using 1
      funext i
      simp [hPP', h.label]
    · simpa [hPP', dropLast_padLast] using congrArg (dropLast n) ht
    · rw [h.label, ← dotProduct_padLast, padLast_dropLast hzl]
      exact hz i
    · rw [h.label, ← dotProduct_padLast, padLast_dropLast hzl]
      exact hzk
    · rw [← h.cubic, padLast_dropLast hvl, ← dotProduct_padLast, padLast_dropLast hvl]
      exact hsign
  · rintro ⟨hk, P, v, z, hP, hv, hv0, hker, hpos, hli, ⟨t, ht⟩, hz, hzk, hsign⟩
    refine ⟨hk.trans n.lt_succ_self, _, padLast n v, padLast n z, h.isSplitting_pad hP, ?_,
      fun hz ↦ hv0 (padLast_injective (hz.trans (map_zero _).symm)), fun w ↦ ?_,
      fun u hu huv hne ↦ ?_, ?_, ⟨t, ?_⟩, fun i ↦ ?_, ?_, ?_⟩
    · simp [dropLast_padLast, hv]
    · rw [hH, dropLast_padLast, ← hB, hker]
      simp [padLast_last]
    · refine h.hessian_pos hne (hpos _ (padLast_injective (hu.trans (map_zero _).symm)) ?_)
      rw [← dotProduct_padLast]
      exact huv
    · have hli' := hli.map' (padLast n) (LinearMap.ker_eq_bot.2 padLast_injective)
      convert hli' using 1 <;> first | rfl | (funext i; simp [h.label])
    · simp [dropLast_padLast, ← ht, map_sub, ← map_smul]
    · rw [dotProduct_padLast]
      exact (congrArg (· ⬝ᵥ z) (h.label _)).symm.trans (hz i)
    · rw [dotProduct_padLast]
      exact (congrArg (· ⬝ᵥ z) (h.label _)).symm.trans hzk
    · rw [h.cubic, dotProduct_padLast, dropLast_padLast]
      exact hsign

/-- **The same conditions of the filtration.** -/
theorem IsAddedDirection.isInFiltration_iff (h : IsAddedDirection J J') :
    CriticalData.IsInFiltration k J ↔ CriticalData.IsInFiltration k J' := by
  simp only [CriticalData.IsInFiltration, CriticalData.IsAllowed, h.isMorse_iff, h.isBirth_iff]

end CobordismProgram.Folded
