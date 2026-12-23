import Canon.Algebra.Vertex.Conformal.RadialQuantization
import Canon.Lemmas.Vertex.TwoLevelSystem

/-!
# Tests for radial quantization
-/

namespace CFT.RadialQuantizationOfSanity

open Complex

section General

variable {Φ : Type*} {corr : List (Φ × ℂ) → ℂ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The order of radial quantization: later times, that is larger `|z|`, come first. -/
noncomputable def later (p q : Φ × ℂ) : Bool := decide (radialTime q.2 ≤ radialTime p.2)

/-- The radial order is transitive. -/
theorem later_trans (a b c : Φ × ℂ) (hab : later a b = true) (hbc : later b c = true) :
    later a c = true := by
  simp only [later, decide_eq_true_eq] at *
  exact hbc.trans hab

/-- The radial order is total. -/
theorem later_total (a b : Φ × ℂ) : (later a b || later b a) = true := by
  simp only [later, Bool.or_eq_true, decide_eq_true_eq]
  exact le_total _ _

/-- Two lists of insertions at points of pairwise different radial times that differ by a
permutation have the same radial order. -/
theorem mergeSort_later_eq_of_perm {l l' : List (Φ × ℂ)} (h : l.Perm l')
    (hl : l.Pairwise fun p q => radialTime p.2 ≠ radialTime q.2) :
    l.mergeSort later = l'.mergeSort later := by
  refine List.Perm.eq_of_pairwise (le := fun p q => later p q = true) ?_
    (List.pairwise_mergeSort later_trans later_total l)
    (List.pairwise_mergeSort later_trans later_total l')
    ((List.mergeSort_perm l later).trans (h.trans (List.mergeSort_perm l' later).symm))
  intro a b ha hb hab hba
  by_contra hne
  have ha' : a ∈ l := List.mem_mergeSort.1 ha
  have hb' : b ∈ l := h.mem_iff.2 (List.mem_mergeSort.1 hb)
  simp only [later, decide_eq_true_eq] at hab hba
  have : Std.Symm fun p q : Φ × ℂ => radialTime p.2 ≠ radialTime q.2 := ⟨fun _ _ hxy => hxy.symm⟩
  exact hl.forall ha' hb' hne (le_antisymm hba hab)

/-- The correlation functions that a radial quantization quantizes. -/
def corrOf (_ : RadialQuantizationOf corr H) : List (Φ × ℂ) → ℂ := corr

/-- The empty correlation function is `1`: the vacuum is a unit vector. -/
theorem corr_nil (Q : RadialQuantizationOf corr H) : corr [] = 1 := by
  rw [Q.corr_eq [] (fun _ hp => absurd hp List.not_mem_nil) List.Pairwise.nil]
  simp [inner_self_eq_norm_sq_to_K, Q.norm_vacuum]

/-- A one-point function is the vacuum expectation value of the operator of the field. -/
theorem corr_singleton (Q : RadialQuantizationOf corr H) (a : Φ) {z : ℂ} (hz : z ≠ 0) :
    corr [(a, z)] = inner ℂ Q.vacuum (Q.op a z Q.vacuum) := by
  rw [Q.corr_eq [(a, z)] (by simpa using hz) (List.pairwise_singleton _ _)]
  simp

/-- A two-point function is radially ordered: the operator at the larger `|z|` stands to the
left. -/
theorem corr_pair (Q : RadialQuantizationOf corr H) (a b : Φ) {z w : ℂ} (hz : z ≠ 0)
    (hw : w ≠ 0) (h : ‖w‖ < ‖z‖) :
    corr [(a, z), (b, w)] = inner ℂ Q.vacuum (Q.op a z (Q.op b w Q.vacuum)) := by
  have hlt : radialTime w < radialTime z := Real.log_lt_log (norm_pos_iff.2 hw) h
  rw [Q.corr_eq [(a, z), (b, w)] (by simp [hz, hw]) (List.pairwise_pair.2 hlt.ne'),
    List.mergeSort_of_pairwise (List.pairwise_pair.2 (by simpa using hlt.le))]
  simp

/-- Correlation functions do not depend on the order in which the insertions are listed. -/
theorem corr_perm (Q : RadialQuantizationOf corr H) {l l' : List (Φ × ℂ)} (h : l.Perm l')
    (h0 : ∀ p ∈ l, p.2 ≠ 0) (hl : l.Pairwise fun p q => radialTime p.2 ≠ radialTime q.2) :
    corr l = corr l' := by
  rw [Q.corr_eq l h0 hl, Q.corr_eq l' (fun p hp => h0 p (h.mem_iff.2 hp))
    ((h.pairwise_iff fun hxy => hxy.symm).1 hl)]
  exact congrArg (fun s : List (Φ × ℂ) =>
    inner ℂ Q.vacuum ((s.map fun p => Q.op p.1 p.2).prod Q.vacuum))
    (mergeSort_later_eq_of_perm h hl)

/-- The two-point function with the insertions listed in the other order is the same radially
ordered vacuum expectation value. -/
theorem corr_pair_swap (Q : RadialQuantizationOf corr H) (a b : Φ) {z w : ℂ} (hz : z ≠ 0)
    (hw : w ≠ 0) (h : ‖w‖ < ‖z‖) :
    corr [(b, w), (a, z)] = inner ℂ Q.vacuum (Q.op a z (Q.op b w Q.vacuum)) := by
  have hlt : radialTime w < radialTime z := Real.log_lt_log (norm_pos_iff.2 hw) h
  rw [corr_perm Q (List.Perm.swap (a, z) (b, w) []) (by simp [hz, hw])
    (List.pairwise_pair.2 hlt.ne)]
  exact corr_pair Q a b hz hw h

/-- The time of the point `e^{-iw}` of the plane is the time `τ = Im w` of the cylinder. -/
theorem radialTime_cylinderToPlane (w : ℂ) : radialTime (cylinderToPlane w) = w.im := by
  simp [radialTime, cylinderToPlane, Complex.norm_exp]

/-- Time ordering on the cylinder: for insertions at points `wᵢ = σᵢ + iτᵢ` of the cylinder with
pairwise different times, the correlation function at the points `e^{-iwᵢ}` of the plane is the
vacuum expectation value of the product of the operators ordered by decreasing time `τ`. -/
theorem corr_map_cylinderToPlane (Q : RadialQuantizationOf corr H) (l : List (Φ × ℂ))
    (hl : l.Pairwise fun p q => p.2.im ≠ q.2.im) :
    corr (l.map fun p => (p.1, cylinderToPlane p.2)) =
      inner ℂ Q.vacuum (((l.mergeSort fun p q => decide (q.2.im ≤ p.2.im)).map
        fun p => Q.op p.1 (cylinderToPlane p.2)).prod Q.vacuum) := by
  rw [Q.corr_eq _ (fun p hp => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      exact Complex.exp_ne_zero _)
    (List.pairwise_map.2 (by simpa [radialTime_cylinderToPlane] using hl)),
    ← List.map_mergeSort (r := fun p q => decide (q.2.im ≤ p.2.im))
      (fun a _ b _ => by simp [radialTime_cylinderToPlane]), List.map_map]
  rfl

end General

section Scalar

variable {Φ : Type*}

/-- Scalar operators on `ℂ` multiply: the product of the operators `f φ z • 1` sends `1` to the
product of the numbers `f φ z`. -/
theorem prod_smul_one_apply (f : Φ → ℂ → ℂ) (s : List (Φ × ℂ)) :
    (s.map fun p => f p.1 p.2 • (1 : Module.End ℂ ℂ)).prod 1 = (s.map fun p => f p.1 p.2).prod := by
  induction s with
  | nil => simp
  | cons p s ih => simp [ih]

/-- A one-dimensional radial quantization: on `H = ℂ` with vacuum `1` the field `φ` at `z` acts
by the number `f φ z`, and the correlation functions are the products
`⟨φ₁(z₁) ⋯ φₙ(zₙ)⟩ = f φ₁ z₁ ⋯ f φₙ zₙ` of the one-point functions. -/
noncomputable def scalar (f : Φ → ℂ → ℂ) :
    RadialQuantizationOf (fun l : List (Φ × ℂ) => (l.map fun p => f p.1 p.2).prod) ℂ where
  vacuum := 1
  norm_vacuum := norm_one
  op a z := f a z • 1
  corr_eq l _ _ := by
    rw [prod_smul_one_apply f]
    simpa using ((List.mergeSort_perm l _).map fun p : Φ × ℂ => f p.1 p.2).prod_eq.symm

/-- The theory of the powers `zᵠ`, `⟨V_{q₁}(z₁) ⋯ V_{qₙ}(zₙ)⟩ = z₁^{q₁} ⋯ zₙ^{qₙ}`, has a radial
quantization on the one-dimensional Hilbert space `ℂ`. -/
theorem nonempty_radialQuantizationOf_zpow :
    Nonempty (RadialQuantizationOf (fun l : List (ℤ × ℂ) => (l.map fun p => p.2 ^ p.1).prod) ℂ) :=
  ⟨scalar fun q z => z ^ q⟩

end Scalar

section TwoLevel

open TwoLevelSystem

/-- The fields of the two-level system: `ψ(z) = z a` for `false`, `ψ†(z) = z⁻¹ a†` for `true`. -/
noncomputable def twoLevelOp (b : Bool) (z : ℂ) : Module.End ℂ Space :=
  bif b then z⁻¹ • raise else z • lower

/-- The correlation functions of the two-level system: the radially ordered vacuum expectation
values of the fields `ψ`, `ψ†`. -/
noncomputable def twoLevelCorr (l : List (Bool × ℂ)) : ℂ :=
  inner ℂ ground (((l.mergeSort later).map fun p => twoLevelOp p.1 p.2).prod ground)

/-- The two-level system `ℂ²` with vacuum `e₀` and fields `ψ(z) = z a`, `ψ†(z) = z⁻¹ a†` is a
radial quantization of its correlation functions. -/
noncomputable def twoLevel : RadialQuantizationOf twoLevelCorr Space where
  vacuum := ground
  norm_vacuum := norm_ground
  op := twoLevelOp
  corr_eq _ _ _ := rfl

/-- The data of the two-level system: the Hilbert space is `ℂ²`, the vacuum is `e₀`, and the
fields are `ψ(z) = z a` and `ψ†(z) = z⁻¹ a†` with the lowering and raising operators `a`, `a†`. -/
theorem twoLevel_vacuum_op (z : ℂ) :
    twoLevel.vacuum = ground ∧ twoLevel.op false z = z • lower ∧
      twoLevel.op true z = z⁻¹ • raise :=
  ⟨rfl, rfl, rfl⟩

/-- The one-point functions of the two-level system vanish. -/
theorem corrOf_twoLevel_singleton (b : Bool) {z : ℂ} (hz : z ≠ 0) :
    corrOf twoLevel [(b, z)] = 0 := by
  rw [corrOf, corr_singleton twoLevel b hz]
  cases b <;> simp [twoLevel, twoLevelOp, inner_smul_right]

/-- The two-point function `⟨ψ(z) ψ†(w)⟩` of the two-level system is `z / w` for `|w| < |z|`:
`ψ†(w)` acts first. -/
theorem corrOf_twoLevel_pair {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : ‖w‖ < ‖z‖) :
    corrOf twoLevel [(false, z), (true, w)] = z / w := by
  rw [corrOf, corr_pair twoLevel false true hz hw h]
  simp [twoLevel, twoLevelOp, div_eq_mul_inv, inner_smul_right, mul_comm]

/-- The two-point function `⟨ψ(z) ψ†(w)⟩` of the two-level system vanishes for `|z| < |w|`:
now `ψ(z)` acts first, and it kills the vacuum. -/
theorem corrOf_twoLevel_pair_of_lt {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : ‖z‖ < ‖w‖) :
    corrOf twoLevel [(false, z), (true, w)] = 0 := by
  rw [corrOf, corr_pair_swap twoLevel true false hw hz h]
  simp [twoLevel, twoLevelOp]

/-- The four-point function `⟨ψ(4) ψ†(3) ψ(2) ψ†(1)⟩` of the two-level system, listed out of
order, is `4/3 · 2/1`. -/
theorem corrOf_twoLevel_four :
    corrOf twoLevel [(true, 1), (false, 4), (false, 2), (true, 3)] = 8 / 3 := by
  have hperm : [((false, (4 : ℂ)) : Bool × ℂ), (true, 3), (false, 2), (true, 1)].Perm
      [(true, 1), (false, 4), (false, 2), (true, 3)] :=
    (List.perm_append_comm (l₁ := [(false, 4), (true, 3), (false, 2)])
      (l₂ := [(true, 1)])).trans (((List.Perm.swap _ _ []).cons _).cons _)
  have h12 : Real.log 1 < Real.log 2 := Real.log_lt_log one_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log two_pos (by norm_num)
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log three_pos (by norm_num)
  have hsorted : [((false, (4 : ℂ)) : Bool × ℂ), (true, 3), (false, 2), (true, 1)].Pairwise
      fun p q => later p q = true := by
    simp only [later, radialTime, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, decide_eq_true_eq, List.Pairwise.nil, and_true,
      Complex.norm_ofNat, norm_one, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨h34.le, (h23.trans h34).le, (h12.trans (h23.trans h34)).le⟩,
      ⟨h23.le, (h12.trans h23).le⟩, h12.le⟩
  have hne : [((false, (4 : ℂ)) : Bool × ℂ), (true, 3), (false, 2), (true, 1)].Pairwise
      fun p q => radialTime p.2 ≠ radialTime q.2 := by
    simp only [radialTime, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, Complex.norm_ofNat, norm_one,
      IsEmpty.forall_iff, implies_true]
    exact ⟨⟨h34.ne', (h23.trans h34).ne', (h12.trans (h23.trans h34)).ne'⟩,
      ⟨h23.ne', (h12.trans h23).ne'⟩, h12.ne'⟩
  rw [corrOf, ← corr_perm twoLevel hperm (by simp) hne,
    twoLevel.corr_eq _ (by simp) hne]
  change inner ℂ ground ((([((false, (4 : ℂ)) : Bool × ℂ), (true, 3), (false, 2),
    (true, 1)].mergeSort later).map fun p => twoLevelOp p.1 p.2).prod ground) = 8 / 3
  rw [List.mergeSort_of_pairwise hsorted]
  simp [twoLevelOp, inner_smul_right]
  norm_num

end TwoLevel

section NonExamples

variable {Φ : Type*} {corr : List (Φ × ℂ) → ℂ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A theory whose empty correlation function is not `1` has no radial quantization. -/
theorem isEmpty_of_corr_nil_ne_one (h : corr [] ≠ 1) : IsEmpty (RadialQuantizationOf corr H) :=
  ⟨fun Q => h (corr_nil Q)⟩

/-- The zero correlation functions have no radial quantization. -/
theorem isEmpty_radialQuantizationOf_zero :
    IsEmpty (RadialQuantizationOf (fun _ : List (Φ × ℂ) => (0 : ℂ)) H) :=
  isEmpty_of_corr_nil_ne_one zero_ne_one

/-- Correlation functions that depend on the order of the insertions have no radial
quantization: here the value is the position of the first insertion. -/
theorem isEmpty_radialQuantizationOf_head :
    IsEmpty (RadialQuantizationOf (fun l : List (Unit × ℂ) => (l.headD ((), 1)).2) H) :=
  ⟨fun Q => by
    have h := corr_perm Q (List.Perm.swap ((), (2 : ℂ)) ((), (1 : ℂ)) []) (by simp)
      (List.pairwise_pair.2 (by
        simpa [radialTime] using (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne))
    norm_num at h⟩

end NonExamples

section Link

variable {Φ : Type*} {corr : List (Φ × ℂ) → ℂ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a Hilbert space, the radial quantizations of `corr` are the terms of the listed structure
`CFT.RadialQuantization` whose correlation functions are `corr`. -/
theorem nonempty_iff_exists_radialQuantization :
    Nonempty (RadialQuantizationOf corr H) ↔ ∃ R : RadialQuantization Φ H, R.corr = corr :=
  ⟨fun ⟨Q⟩ => ⟨⟨Q.vacuum, Q.norm_vacuum, Q.op, corr, Q.corr_eq⟩, rfl⟩,
    fun ⟨R, hR⟩ => hR ▸ ⟨⟨R.vacuum, R.norm_vacuum, R.op, R.corr_eq⟩⟩⟩

end Link

end CFT.RadialQuantizationOfSanity
