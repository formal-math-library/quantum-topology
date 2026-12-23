/-
The space less infinitely many bodies.
-/
import Canon.Lemmas.SingularHomology.ConvexUnionFinite
import Canon.Lemmas.SingularHomology.FiniteIntersection

/-!
# The space less infinitely many bodies

The union of the regions `0 < y`, `0 < z` and `y + z < sin x` of the space is the space less one
closed body for every negative arch of the sine. The regions and the intersections of two of them
are copies of the space, but the intersection of all three has infinitely many components. So the
homology of the union is not finitely generated, and the union has no finite good cover.

## Main results

* `FactorizationHomology.bodyCompl`: the union of the three regions.
* `FactorizationHomology.not_isHomologyFinite_bodyCompl`: its homology is not of finite type.
* `FactorizationHomology.not_exists_contractible_cover_bodyCompl`: it has no finite cover by open
  sets of which any number have an empty or contractible intersection.
-/

namespace FactorizationHomology

open AlgebraicTopology Set TopologicalSpace

/-- The union of the regions `0 < y`, `0 < z` and `y + z < sin x` of the space. -/
abbrev bodyCompl : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.1 ∨ 0 < p.2.2 ∨ p.2.1 + p.2.2 < Real.sin p.1}

/-- If the union of two open subsets of a space and the two subsets have homology of finite type,
then so has their intersection. -/
theorem isHomologyFinite_inter_of_isOpen {Y : Type} [TopologicalSpace Y] {A B : Set Y} {N : ℕ}
    (hA : IsOpen A) (hB : IsOpen B) (h : IsHomologyFinite ↥(A ∪ B) N) (fA : IsHomologyFinite A N)
    (fB : IsHomologyFinite B N) : IsHomologyFinite ↥(A ∩ B) N := by
  let eA : ↥(Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ≃ₜ ↥A :=
    SingularHomology.subspaceHomeomorph _ subset_union_left fun _ => Iff.rfl
  let eB : ↥(Subtype.val ⁻¹' B : Set ↥(A ∪ B)) ≃ₜ ↥B :=
    SingularHomology.subspaceHomeomorph _ subset_union_right fun _ => Iff.rfl
  exact (IsHomologyFinite.inter_of_cover
    (SingularHomology.interior_preimage_union_eq_univ A B hA hB) h (fA.of_homeomorph eA.symm)
    (fB.of_homeomorph eB.symm)).of_homeomorph (SingularHomology.subspaceHomeomorph _
      (inter_subset_left.trans subset_union_left) fun _ => Iff.rfl)

/-- The homology of the union is not of finite type. -/
theorem not_isHomologyFinite_bodyCompl (N : ℕ) : ¬ IsHomologyFinite bodyCompl N := by
  intro hN
  replace hN := hN.mono (Nat.le_add_right N 2)
  let A : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1}
  let B : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.2}
  let C : Set (ℝ × ℝ × ℝ) := {p | p.2.1 + p.2.2 < Real.sin p.1}
  have hA : IsOpen A := isOpen_lt continuous_const (by fun_prop)
  have hB : IsOpen B := isOpen_lt continuous_const (by fun_prop)
  have hC : IsOpen C := isOpen_lt (by fun_prop) (by fun_prop)
  -- a set that becomes convex by a change of coordinates
  have hconv : ∀ {S : Set (ℝ × ℝ × ℝ)} (T : Set (ℝ × ℝ × ℝ)) (e : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ),
      Convex ℝ T → S = e ⁻¹' T → ∀ N, IsHomologyFinite S (N + 1) := by
    rintro _ T e hT rfl N
    exact ((isHomologyFinite_of_convex hT).mono (by omega)).of_homeomorph (e.sets rfl).symm
  have cA : Convex ℝ A := convex_halfSpace_gt (f := fun p : ℝ × ℝ × ℝ => p.2.1)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have cB : Convex ℝ B := convex_halfSpace_gt (f := fun p : ℝ × ℝ × ℝ => p.2.2)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have cH : Convex ℝ {p : ℝ × ℝ × ℝ | p.2.1 + p.2.2 < 0} :=
    convex_halfSpace_lt (f := fun p : ℝ × ℝ × ℝ => p.2.1 + p.2.2)
      ⟨fun _ _ => add_add_add_comm _ _ _ _, fun _ _ => (mul_add _ _ _).symm⟩ 0
  let e₁ : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
    { toFun := fun p => (p.1, p.2.1, p.2.2 - Real.sin p.1)
      invFun := fun p => (p.1, p.2.1, p.2.2 + Real.sin p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₂ : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
    { toFun := fun p => (p.1, p.2.1 - Real.sin p.1, p.2.2)
      invFun := fun p => (p.1, p.2.1 + Real.sin p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h₁ : C = e₁ ⁻¹' {p | p.2.1 + p.2.2 < 0} := by
    ext p
    simp [C, e₁, ← add_sub_assoc]
  have h₂ : C = e₂ ⁻¹' {p | p.2.1 + p.2.2 < 0} := by
    ext p
    simp [C, e₂, sub_add_eq_add_sub]
  have fA := hconv A (Homeomorph.refl _) cA rfl
  have fB := hconv B (Homeomorph.refl _) cB rfl
  have fAB := hconv (A ∩ B) (Homeomorph.refl _) (cA.inter cB) rfl
  have fC := hconv _ e₁ cH h₁
  have fAC := hconv (S := A ∩ C) _ e₁ (cA.inter cH) (by rw [h₁]; rfl)
  have fBC := hconv (S := B ∩ C) _ e₂ (cB.inter cH) (by rw [h₂]; rfl)
  have h1 : IsHomologyFinite ↥(A ∪ B) (N + 2) :=
    ((fA N).union_of_isOpen hA hB (fB N) (fAB N)).1
  have h2 : IsHomologyFinite ↥((A ∪ B) ∩ C) (N + 2) :=
    isHomologyFinite_inter_of_isOpen (hA.union hB) hC
      (hN.of_homeomorph (Homeomorph.setCongr (by
        ext p
        simp [A, B, C, or_assoc]))) h1 (fC (N + 1))
  rw [union_inter_distrib_right] at h2
  have h3 := isHomologyFinite_inter_of_isOpen (hA.inter hC) (hB.inter hC) h2 (fAC _) (fBC _)
  have := h3.1 0
  have : Module.Finite ℤ (ZerothHomotopy ↥(A ∩ C ∩ (B ∩ C)) →₀ ℤ) := Module.Finite.equiv
    ((singularHomologyZeroLinearEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) _).trans
      (Finsupp.mapRange.linearEquiv ULift.moduleEquiv))
  have : Finite (ZerothHomotopy ↥(A ∩ C ∩ (B ∩ C))) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ))
  let s : ℕ → ↥(A ∩ C ∩ (B ∩ C)) := fun n => ⟨(Real.pi / 2 + n * (2 * Real.pi), 1 / 4, 1 / 4), by
    simp [A, B, C, Real.sin_add_nat_mul_two_pi]
    norm_num⟩
  have hlt : ∀ m n : ℕ, m < n → ¬ Joined (s m) (s n) := by
    rintro m n hmn ⟨γ⟩
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := n * (2 * Real.pi))
      (f := fun t => (γ t).1.1) (by fun_prop)
      ⟨0, by simp [s]; nlinarith [Real.pi_pos]⟩ ⟨1, by simp [s]; positivity⟩
    obtain ⟨⟨hy, hyz⟩, hz, -⟩ := (γ t).2
    have hsin : Real.sin (γ t).1.1 = 0 := by
      rw [show (γ t).1.1 = 0 + n * (2 * Real.pi) by rw [← ht, zero_add],
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    simp only [A, B, C, mem_ofPred_eq, hsin] at hy hyz hz
    linarith
  obtain ⟨m, n, hmn, hs⟩ := Finite.exists_ne_map_eq_of_infinite fun n => ZerothHomotopy.mk (s n)
  rcases hmn.lt_or_gt with h' | h'
  exacts [hlt m n h' (Quotient.exact hs), hlt n m h' (Quotient.exact hs.symm)]

/-- The union has no finite cover by open sets of which any number have an empty or contractible
intersection. -/
theorem not_exists_contractible_cover_bodyCompl :
    ¬ ∃ (m : ℕ) (U : Fin m → Opens bodyCompl), (⨆ i, U i) = ⊤ ∧
      ∀ s : Finset (Fin m), s.Nonempty → (⋂ i ∈ s, (U i : Set bodyCompl)).Nonempty →
        ContractibleSpace (⋂ i ∈ s, (U i : Set bodyCompl) : Set bodyCompl) := by
  classical
  rintro ⟨m, U, hU, hint⟩
  have hfin := isHomologyFinite_biUnion_of_inter
    (P := fun S : Set bodyCompl => ∃ t : Finset (Fin m), t.Nonempty ∧
      S = ⋂ i ∈ t, (U i : Set bodyCompl))
    (by
      rintro _ _ ⟨t, ht, rfl⟩ ⟨t', -, rfl⟩
      exact ⟨t ∪ t', ht.mono Finset.subset_union_left, Finset.iInf_union.symm⟩)
    (by
      rintro _ ⟨t, -, rfl⟩
      exact isOpen_biInter_finset fun i _ => (U i).isOpen)
    (by
      rintro _ ⟨t, ht, rfl⟩
      rcases (⋂ i ∈ t, (U i : Set bodyCompl)).eq_empty_or_nonempty with he | hne
      · have : IsEmpty (⋂ i ∈ t, (U i : Set bodyCompl)) := isEmpty_coe_sort.2 he
        exact isHomologyFinite_of_isEmpty.mono zero_le_one
      · have := hint t ht hne
        exact isHomologyFinite_of_contractibleSpace)
    Finset.univ (fun i => (U i : Set bodyCompl))
    (fun i _ => ⟨{i}, Finset.singleton_nonempty i, by simp⟩)
  have huniv : ⋃ i ∈ (Finset.univ : Finset (Fin m)), (U i : Set bodyCompl) = univ :=
    eq_univ_of_forall fun x => by
      simpa using Opens.mem_iSup.1 (hU ▸ Opens.mem_top x : x ∈ ⨆ i, U i)
  exact not_isHomologyFinite_bodyCompl _ (hfin.of_homeomorph
    ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _)))

end FactorizationHomology
