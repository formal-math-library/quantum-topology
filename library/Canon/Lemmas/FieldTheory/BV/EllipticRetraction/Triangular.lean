/-
Induction on the polynomial degree for the observables with smooth first derivative.
-/
import Canon.Lemmas.FieldTheory.BV.HamiltonianDifferential.Basic

/-!
# Smoothing observables degree by degree

As there is no bracket without arguments, the differential does not lower the polynomial degree.
If in each degree its part of the same degree can smooth a coefficient whose image is smooth, then
an observable with smooth differential differs from one with smooth first derivative by a
differential, and the smooth observables are quasi-isomorphic to all.

## Main results

* `BVTheory.IsHamiltonianDifferential.exists_sub_mem_smoothObservables`
* `BVTheory.IsHamiltonianDifferential.isQuasiIsoOn_smoothObservables`
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] {U : Opens M} {q : ℤ}

namespace LInfinityTheory

variable (T : LInfinityTheory n M)

/-- The coefficients with smooth first derivative on `U`. -/
def smoothPiece [BorelSpace M] (U : Opens M) (m : ℕ) (q : ℤ) :
    Submodule ℝ (Functional T.bundle m) :=
  smoothTerms T.bundle m T.isSmoothPositiveDensity (U : Set M) q

/-- A single coefficient is an observable. -/
theorem single_mem_observables {m : ℕ} {F : Functional T.bundle m}
    (hF : F ∈ observableTerms T.bundle m (U : Set M) q) :
    Pi.single m F ∈ T.observables U q :=
  T.mem_observables_iff.2 fun k => by
    rcases eq_or_ne k m with rfl | hk
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hk]
      exact Submodule.zero_mem _

end LInfinityTheory

namespace IsHamiltonianDifferential

variable [BorelSpace M] {T : LInfinityTheory n M} {d : Jet T.bundle → Jet T.bundle}
  (hd : IsHamiltonianDifferential T d)
include hd

/-- It commutes with differences. -/
theorem map_sub {A B : Jet T.bundle} (hA : A ∈ T.observables U q) (hB : B ∈ T.observables U q) :
    d (A - B) = d A - d B := by
  have h := hd.isCommDGAlgebraOn U
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ B, ← neg_one_smul ℝ (d B),
    h.d_add q A hA _ (h.smul_mem q _ B hB), h.d_smul q _ B hB]

omit [BorelSpace M] in
/-- The part of the same degree is the derivation of the linear bracket. -/
theorem single {m : ℕ} {F : Functional T.bundle m}
    (hF : F ∈ observableTerms T.bundle m (U : Set M) q) :
    d (Pi.single m F) m = opDerivationSmooth (T.bracket 1).toFieldOp F := by
  rw [hd.leading (T.single_mem_observables hF) fun j hj => Pi.single_eq_of_ne hj.ne F,
    Pi.single_eq_same]

/-- The lower part of the differential of an observable with smooth lower coefficients. -/
theorem sub_single_mem {O : Jet T.bundle} (hO : O ∈ T.observables U q) {m : ℕ}
    (hlow : ∀ j < m, O j ∈ T.smoothPiece U j q) :
    d O m - d (Pi.single m (O m)) m ∈ T.smoothPiece U m (q + 1) := by
  let O' : Jet T.bundle := fun j => if j < m then O j else 0
  have hO' : O' ∈ T.smoothObservables U q := T.mem_smoothObservables_iff.2 fun j => by
    simp only [O']
    split_ifs with hj
    · exact hlow j hj
    · exact Submodule.zero_mem _
  have hA := hd.isCommDGAlgebraOn U
  have hs := T.single_mem_observables (T.mem_observables_iff.1 hO m)
  have e : d O m = d (O' + Pi.single m (O m)) m :=
    hd.congr_le hO (hA.add_mem q _ hO'.1 _ hs) fun j hj => by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · simp [O']
      · simp [O', hlt, Pi.single_eq_of_ne hlt.ne]
  rw [e, hA.d_add q _ hO'.1 _ hs, Pi.add_apply, add_sub_cancel_right]
  exact T.mem_smoothObservables_iff.1 (hd.mem_smoothObservables hO') m

variable (hdiag : ∀ (U : Opens M) (m : ℕ) q, ∀ F ∈ observableTerms T.bundle m (U : Set M) q,
    opDerivationSmooth (T.bracket 1).toFieldOp F ∈ T.smoothPiece U m (q + 1) →
      ∃ P ∈ observableTerms T.bundle m (U : Set M) (q - 1),
        F - opDerivationSmooth (T.bracket 1).toFieldOp P ∈ T.smoothPiece U m q)
include hdiag

/-- **An observable with smooth differential differs from a smooth one by a differential.** -/
theorem exists_sub_mem_smoothObservables {x : Jet T.bundle} (hx : x ∈ T.observables U q)
    (hdx : d x ∈ T.smoothObservables U (q + 1)) :
    ∃ y ∈ T.observables U (q - 1), x - d y ∈ T.smoothObservables U q := by
  have hA := hd.isCommDGAlgebraOn U
  have hdP : ∀ {y}, y ∈ T.observables U (q - 1) → d y ∈ T.observables U q :=
    fun hy => by simpa using hA.d_mem _ _ hy
  have hsub : ∀ {y}, y ∈ T.observables U q → x - y ∈ T.observables U q := fun {y} hy => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ y]
    exact hA.add_mem q _ hx _ (hA.smul_mem q _ _ hy)
  -- the correction, one degree at a time
  have step : ∀ (m : ℕ) (Y : {Y : Jet T.bundle // Y ∈ T.observables U (q - 1) ∧
      (∀ j, m ≤ j → Y j = 0) ∧ ∀ j < m, (x - d Y) j ∈ T.smoothPiece U j q}),
      ∃ Z : {Y : Jet T.bundle // Y ∈ T.observables U (q - 1) ∧
        (∀ j, m + 1 ≤ j → Y j = 0) ∧ ∀ j < m + 1, (x - d Y) j ∈ T.smoothPiece U j q},
        ∀ j < m, Z.1 j = Y.1 j := by
    rintro m ⟨Y, hY, hY0, hYs⟩
    set x' := x - d Y
    have hx' : x' ∈ T.observables U q := hsub (hdP hY)
    have hdx' : d x' = d x := by rw [hd.map_sub hx (hdP hY), hA.d_d _ _ hY, sub_zero]
    obtain ⟨P, hP, hPs⟩ := hdiag U m q (x' m) (T.mem_observables_iff.1 hx' m) (by
      have h := hd.sub_single_mem hx' hYs
      have h' := Submodule.sub_mem _ (T.mem_smoothObservables_iff.1 (hdx' ▸ hdx) m) h
      rw [← hd.single (T.mem_observables_iff.1 hx' m)]
      simpa [LInfinityTheory.smoothPiece] using h')
    have hs := T.single_mem_observables hP
    rw [← hd.single hP] at hPs
    have h0 : d 0 = 0 := by simpa using hA.d_smul (q - 1) 0 0 (hA.zero_mem _)
    have hlow : ∀ j < m, d (Pi.single m P) j = 0 := fun j hj => by
      rw [hd.congr_le hs (hA.zero_mem (q - 1)) fun i hi => Pi.single_eq_of_ne (by omega) P, h0]
      rfl
    refine ⟨⟨Y + Pi.single m P, hA.add_mem _ _ hY _ hs, fun j hj => ?_, fun j hj => ?_⟩,
      fun j hj => ?_⟩
    · simp [hY0 j (by omega), Pi.single_eq_of_ne (show j ≠ m by omega)]
    · rw [hA.d_add _ _ hY _ hs, ← sub_sub, Pi.sub_apply]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hj) with rfl | hlt
      · exact hPs
      · rw [hlow j hlt, sub_zero]
        exact hYs j hlt
    · simp [Pi.single_eq_of_ne hj.ne]
  choose next hnext using step
  let Y : ∀ m, {Y : Jet T.bundle // Y ∈ T.observables U (q - 1) ∧ (∀ j, m ≤ j → Y j = 0) ∧
      ∀ j < m, (x - d Y) j ∈ T.smoothPiece U j q} :=
    fun m => Nat.rec ⟨0, hA.zero_mem _, fun j _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      (fun k Yk => next k Yk) m
  have hstable : ∀ j m, j < m → (Y m).1 j = (Y (j + 1)).1 j := fun j m hm => by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hjm ih => rw [← ih]; exact hnext m (Y m) j hjm
  let y : Jet T.bundle := fun j => (Y (j + 1)).1 j
  have hy : y ∈ T.observables U (q - 1) :=
    T.mem_observables_iff.2 fun j => T.mem_observables_iff.1 (Y (j + 1)).2.1 j
  refine ⟨y, hy, T.mem_smoothObservables_iff.2 fun j => ?_⟩
  have e : d y j = d (Y (j + 1)).1 j :=
    hd.congr_le hy (Y (j + 1)).2.1 fun i hi => (hstable i (j + 1) (by omega)).symm
  rw [Pi.sub_apply, e, ← Pi.sub_apply]
  exact (Y (j + 1)).2.2.2 j (Nat.lt_succ_self j)

/-- **The observables with smooth first derivative are quasi-isomorphic to all observables.** -/
theorem isQuasiIsoOn_smoothObservables :
    IsQuasiIsoOn (T.smoothObservables U) (fun _ => d) (T.observables U) (fun _ => d) id := by
  have hA := hd.isCommDGAlgebraOn U
  have hmem : ∀ {p : ℤ} {O : Jet T.bundle}, O ∈ T.smoothObservables U p ↔
      ∀ m, O m ∈ T.smoothPiece U m p := fun {p O} => T.mem_smoothObservables_iff
  have hneg : ∀ {p : ℤ} {y : Jet T.bundle}, y ∈ T.observables U p → -y ∈ T.observables U p :=
    fun hy => T.mem_observables_iff.2 fun m => neg_mem (T.mem_observables_iff.1 hy m)
  have hd0 : ∀ {p : ℤ} {y : Jet T.bundle}, y ∈ T.observables U (p - 1) →
      d y ∈ T.observables U p := fun hy => by simpa using hA.d_mem _ _ hy
  refine ⟨⟨fun p => hmem.2 fun m => zero_mem _,
      fun p a ha b hb => hmem.2 fun m => sub_mem (hmem.1 ha m) (hmem.1 hb m),
      fun p a ha => hd.mem_smoothObservables ha, fun p a ha b hb => hd.map_sub ha.1 hb.1,
      fun p a ha => hA.d_d p a ha.1⟩,
    ⟨hA.zero_mem, fun p a ha b hb => T.mem_observables_iff.2 fun m =>
      sub_mem (T.mem_observables_iff.1 ha m) (T.mem_observables_iff.1 hb m),
      hA.d_mem, fun p a ha b hb => hd.map_sub ha hb, hA.d_d⟩,
    fun p c hc => hc.1, fun p a _ b _ => rfl, fun p c _ => rfl, fun p x hx hdx => ?_,
    fun p c hc _ y hy hcy => ?_⟩
  · obtain ⟨y, hy, hs⟩ := hd.exists_sub_mem_smoothObservables hdiag hx (by
      rw [hdx]
      exact hmem.2 fun m => zero_mem _)
    refine ⟨_, hs, ?_, -y, hneg hy, ?_⟩
    · rw [hd.map_sub hx (hd0 hy), hA.d_d _ _ hy, hdx, sub_zero]
    · rw [id_eq, sub_sub_cancel_left, ← neg_one_smul ℝ y, hA.d_smul _ _ _ hy, neg_one_smul]
  · obtain ⟨z, hz, hs⟩ := hd.exists_sub_mem_smoothObservables hdiag hy (by
      rw [← hcy, id_eq, sub_add_cancel]
      exact hc)
    exact ⟨_, hs, by rw [hd.map_sub hy (hd0 hz), hA.d_d _ _ hz, sub_zero, ← hcy, id_eq]⟩

end IsHamiltonianDifferential

namespace LInfinityTheory

variable (T : LInfinityTheory n M)

/-- The differential commutes with differences. -/
theorem ceDifferential_sub (A B : Jet T.bundle) :
    T.ceDifferential (A - B) = T.ceDifferential A - T.ceDifferential B :=
  eq_sub_of_add_eq (by rw [← T.ceDifferential_add, sub_add_cancel])

/-- On a functional of one degree the differential begins with the linear bracket. -/
theorem ceDifferential_single {m : ℕ} {F : Functional T.bundle m}
    (hF : F ∈ observableTerms T.bundle m (U : Set M) q) :
    T.ceDifferential (Pi.single m F) m = opDerivationSmooth (T.bracket 1).toFieldOp F := by
  rw [T.ceDifferential_leading (T.single_mem_observables hF) fun j hj =>
    Pi.single_eq_of_ne hj.ne F, Pi.single_eq_same]

end LInfinityTheory

end BVTheory
