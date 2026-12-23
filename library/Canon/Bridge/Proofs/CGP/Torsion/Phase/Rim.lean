/-
Classes of families of vectors on the rim of a chain which run between constant ends.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.HasDegree

/-!
# Families on the rim

Two families over a cycle which run from one field of vectors to the other and back, through
values constant in a frame at the middle, add up to the turn between these values when the
segments between the one and the other reversed keep off zero.  No frame is needed for the middle field.

## Main results

* `Canon.FieldDegree.cylinderClass_eq_zero_of_constant`: families constant in time.
* `Canon.FieldDegree.cylinderClass_add_eq_arcClass`: families there and back.
-/

noncomputable section

open Set

namespace Canon.FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type} [TopologicalSpace X] {T : C(X × E3, E3)} {z : singularChains X 1}
  {A B : C(X × ℝ, E3)} {v : E3}

/-- A family constant in time, whose value is deformed to one constant in a frame, gives zero. -/
theorem cylinderClass_eq_zero_of_constant (hT : IsFrame T) (hA : ∀ p, A p ≠ 0) (hv : v ≠ 0)
    (h0 : ∀ x, A (x, 0) = T (x, v)) {K : C(X × ℝ, E3)} (hK : ∀ x t, K (x, t) = A (x, 1))
    (hz : singularBoundary X 0 z = 0) : cylinderClass K z = 0 := by
  let H : C((X × ℝ) × ℝ, E3) := ⟨fun r => A (r.1.1, r.2), by fun_prop⟩
  have h := cylinderClass_square (H := H) (fun r => hA _) hz
  rw [cylinderClass_congr_univ (G := sideTop H) (G' := K) fun x t _ => (hK x t).symm,
    cylinderClass_const hT (G := sideBottom H) hv (fun x _ => h0 x) hz,
    cylinderClass_congr_univ (G := sideRight H) (G' := sideLeft H) fun x t _ => rfl] at h
  simpa using h

/-- A family run backwards gives the negative class. -/
theorem cylinderClass_reverse (hT : IsFrame T) (hA : ∀ p, A p ≠ 0) (hv : v ≠ 0)
    (h0 : ∀ x, A (x, 0) = T (x, v)) {K : C(X × ℝ, E3)}
    (hK : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, K (x, t) = A (x, 1 - t))
    (hz : singularBoundary X 0 z = 0) : cylinderClass K z = -cylinderClass A z := by
  let c : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have e : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  let H : C((X × ℝ) × ℝ, E3) :=
    ⟨fun r => A (r.1.1, max (1 - c r.1.2) (c r.2)), by fun_prop⟩
  have h := cylinderClass_square (H := H) (fun r => hA _) hz
  have h1 : ∀ x t, t ∈ Icc (0 : ℝ) 1 → sideTop H (x, t) = A (x, 1) := fun x t ht =>
    congrArg A (Prod.ext rfl (by
      show max (1 - c t) (c 1) = 1
      rw [e t ht, e 1 ⟨zero_le_one, le_rfl⟩, max_eq_right (by linarith [ht.1])]))
  have h2 : ∀ x t, t ∈ Icc (0 : ℝ) 1 → sideLeft H (x, t) = A (x, 1) := fun x t ht =>
    congrArg A (Prod.ext rfl (by
      show max (1 - c 0) (c t) = 1
      rw [e t ht, e 0 ⟨le_rfl, zero_le_one⟩, sub_zero, max_eq_left ht.2]))
  let W : C(X × ℝ, E3) := ⟨fun p => A (p.1, 1), by fun_prop⟩
  have hW : cylinderClass W z = 0 :=
    cylinderClass_eq_zero_of_constant hT hA hv h0 (fun _ _ => rfl) hz
  rw [cylinderClass_congr_univ (G := sideTop H) (G' := W) h1,
    cylinderClass_congr_univ (G := sideLeft H) (G' := W) h2, hW,
    cylinderClass_congr_univ (G := sideBottom H) (G' := K) fun x t ht => by
      rw [hK x t ht]
      show A (x, max (1 - c t) (c 0)) = _
      rw [e t ht, e 0 ⟨le_rfl, zero_le_one⟩, max_eq_left (by linarith [ht.2])],
    cylinderClass_congr_univ (G := sideRight H) (G' := A) fun x t ht => by
      show A (x, max (1 - c 1) (c t)) = _
      rw [e t ht, e 1 ⟨zero_le_one, le_rfl⟩, sub_self, max_eq_right ht.1]] at h
  simp only [zero_sub, sub_zero] at h
  exact neg_eq_iff_eq_neg.1 h

/-- **There and back.**  A family to a constant value of the frame and a family from one back to
where the first began add up to the turn between the constants, when the segments between them
keep off zero. -/
theorem cylinderClass_add_eq_arcClass [Nonempty X] (hT : IsFrame T) (hA : ∀ p, A p ≠ 0) (hB : ∀ p, B p ≠ 0)
    {w : E3} (hv : v ≠ 0) (hw : w ≠ 0) (hA1 : ∀ x, A (x, 1) = T (x, v))
    (hB0 : ∀ x, B (x, 0) = T (x, w)) (hend : ∀ x, A (x, 0) = B (x, 1))
    (hlin : ∀ x (t : ℝ), (1 - t) • T (x, v) + t • T (x, w) = T (x, (1 - t) • v + t • w))
    (hseg : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • A (x, t) + s • B (x, 1 - t) ≠ 0)
    (hz : singularBoundary X 0 z = 0) :
    cylinderClass A z + cylinderClass B z = arcClass T w v z := by
  let c : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hc' : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have e : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  let H : C((X × ℝ) × ℝ, E3) := ⟨fun r => (1 - c r.2) • A (r.1.1, c r.1.2) +
    c r.2 • B (r.1.1, 1 - c r.1.2), by fun_prop⟩
  have h := cylinderClass_square (H := H) (fun r => hseg _ _ (hc' _) _ (hc' _)) hz
  let K : C(X × ℝ, E3) := ⟨fun p => B (p.1, 1 - p.2), by fun_prop⟩
  let A' : C(X × ℝ, E3) := ⟨fun p => A (p.1, 1 - p.2), by fun_prop⟩
  let W : C(X × ℝ, E3) := ⟨fun p => A (p.1, 0), by fun_prop⟩
  have hW : cylinderClass W z = 0 :=
    cylinderClass_eq_zero_of_constant (A := A') hT (fun p => hA _) hv
      (fun x => by simp [A', hA1]) (fun x t => by simp [A', W]) hz
  rw [cylinderClass_congr_univ (G := sideTop H) (G' := K) fun x t ht => by
      show (1 - c 1) • A (x, c t) + c 1 • B (x, 1 - c t) = B (x, 1 - t)
      simp [e t ht, e 1 ⟨zero_le_one, le_rfl⟩],
    cylinderClass_congr_univ (G := sideBottom H) (G' := A) fun x t ht => by
      show (1 - c 0) • A (x, c t) + c 0 • B (x, 1 - c t) = A (x, t)
      simp [e t ht, e 0 ⟨le_rfl, zero_le_one⟩],
    cylinderClass_congr_univ (G := sideLeft H) (G' := W) fun x t ht => by
      show (1 - c t) • A (x, c 0) + c t • B (x, 1 - c 0) = A (x, 0)
      simp [e 0 ⟨le_rfl, zero_le_one⟩, ← hend, ← add_smul],
    hW, sub_zero, cylinderClass_reverse hT hB hw hB0 (fun _ _ _ => rfl) hz] at h
  have hR : cylinderClass (sideRight H) z = arcClass T v w z := by
    refine cylinderClass_eq_arcClass hT ⟨fun t => (1 - c t) • v + c t • w, by fun_prop⟩
      (fun x t ht => ?_) (fun t ht h0 => ?_) (by simp [e 0 ⟨le_rfl, zero_le_one⟩])
      (by simp [e 1 ⟨zero_le_one, le_rfl⟩]) hz
    · show (1 - c t) • A (x, c 1) + c t • B (x, 1 - c 1) = T (x, (1 - c t) • v + c t • w)
      rw [e 1 ⟨zero_le_one, le_rfl⟩, sub_self, hA1, hB0, hlin]
    · obtain ⟨x⟩ := ‹Nonempty X›
      refine hseg x 1 ⟨zero_le_one, le_rfl⟩ (c t) (hc' t) ?_
      have hzero : T (x, (0 : E3)) = 0 := by
        have h1 := hT.map_neg x 0
        rwa [neg_zero, eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero]
          at h1
      rw [sub_self, hA1, hB0, hlin]
      exact (congrArg (fun u => T (x, u)) h0).trans hzero
  rw [hR, arcClass_symm hT hw hv hz] at h
  linear_combination (norm := abel) -h

end Canon.FieldDegree
