/-
The Euler characteristic of a surface from its complexity and its discs.
-/
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.Surface.DiscClassification
import Canon.Surface.ChiMinus

/-!
# The Euler characteristic from the complexity and the discs

Only the spheres and the discs among the components of a surface contribute to its Euler
characteristic and not to its complexity.  So with `d` discs the Euler characteristic is at least
`-c + d`, and it is equal to that without spheres.

## Main definitions

* `Surface.discComponents S`: the components that are closed discs.

## Main results

* `Surface.HasChiMinus.exists_hasEulerChar_discs`
-/

open Set Metric

noncomputable section

namespace Surface

/-- The components of `S` that are closed discs. -/
def discComponents (S : Type*) [TopologicalSpace S] : Set (Set S) :=
  {Z | ∃ x, connectedComponent x = Z ∧ Nonempty (Z ≃ₜ closedBall (0 : ℂ) 1)}

variable {S : Type} [TopologicalSpace S]

/-- A space cut into pieces of finite type has as Euler characteristic the sum of theirs. -/
theorem hasEulerChar_of_pieces {k : ℕ} (C : Fin k → Set S) (g n : Fin k → ℕ)
    (hopen : ∀ j, IsOpen (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = univ) (htype : ∀ j, IsOfType (C j) (g j) (n j) 0) :
    Canon.HasEulerChar S (∑ j, (2 - 2 * (g j : ℤ) - n j)) := by
  induction k generalizing S with
  | zero =>
    have : IsEmpty S := ⟨fun x => by simpa using hcover.symm.subset (mem_univ x)⟩
    simpa using Canon.hasEulerChar_of_isEmpty (X := S)
  | succ k ih =>
    let V : Set S := ⋃ j : Fin k, C j.castSucc
    have hV : IsOpen V := isOpen_iUnion fun j => hopen _
    have h := ih (S := V) (fun j => Subtype.val ⁻¹' C j.castSucc)
      (fun j => g j.castSucc) (fun j => n j.castSucc)
      (fun j => (hopen _).preimage continuous_subtype_val)
      (fun i j hij => (hdisj fun e => hij (Fin.castSucc_injective _ e)).preimage _)
      (eq_univ_of_forall fun x => mem_iUnion.2
        ((mem_iUnion (s := fun j : Fin k => C j.castSucc)).1 x.2))
      (fun j => (htype _).of_homeomorph
        { toFun := fun x => ⟨⟨x.1, mem_iUnion.2 ⟨j, x.2⟩⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop })
    rw [Fin.sum_univ_castSucc, add_comm]
    refine (htype (Fin.last k)).hasEulerChar.of_disjoint (hopen _) hV ?_ ?_ h
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ x))
      cases j using Fin.lastCases with
      | last => exact .inl hj
      | cast j => exact .inr (mem_iUnion.2 ⟨j, hj⟩)
    · exact disjoint_iUnion_right.2 fun j => hdisj (Fin.castSucc_lt_last j).ne'

/-- A surface of genus zero with one boundary circle is a closed disc of the complex plane, and
one without boundary is a sphere. -/
theorem IsOfType.nonempty_homeomorph_of_zero {C : Type*} [TopologicalSpace C] {n : ℕ}
    (h : IsOfType C 0 n 0) :
    (n = 1 → Nonempty (C ≃ₜ closedBall (0 : ℂ) 1)) ∧
      (n = 0 → Nonempty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  refine ⟨fun hn => ?_, fun hn => ?_⟩ <;> subst hn
  · obtain ⟨e⟩ := h.nonempty_homeomorph_closedBall
    exact ⟨e.trans closedBallComplexHomeomorphEuclidean.symm⟩
  · obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
    obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
    refine ⟨e.trans ((Homeomorph.setCongr ?_).trans
      ((Homeomorph.Set.univ _).trans (Homeomorph.setCongr standard_zero_eq_sphere)))⟩
    simp

/-- With `d` discs among its components a surface of complexity `c` has an Euler characteristic
of at least `-c + d`, and exactly that when no component is a sphere. -/
theorem HasChiMinus.exists_hasEulerChar_discs {c : ℕ} (h : HasChiMinus S c) :
    (discComponents S).Finite ∧ ∃ χ : ℤ, Canon.HasEulerChar S χ ∧
      -(c : ℤ) + (discComponents S).ncard ≤ χ ∧
      ((∀ x : S, IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
        χ = -(c : ℤ) + (discComponents S).ncard) := by
  classical
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := h
  have hcomp : ∀ j, ∀ x ∈ C j, connectedComponent x = C j := fun j x hx => by
    have := (htype j).connectedSpace
    refine subset_antisymm (fun y hy => ?_)
      ((isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponent hx)
    have hclosed : IsClosed (C j) := by
      rw [← isOpen_compl_iff, show (C j)ᶜ = ⋃ i ∈ {i | i ≠ j}, C i from ?_]
      · exact isOpen_biUnion fun i _ => hopen i
      ext z
      simp only [mem_compl_iff, mem_iUnion]
      refine ⟨fun hz => ?_, fun ⟨i, hi, hz⟩ hz' => disjoint_left.1 (hdisj hi) hz hz'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ z))
      exact ⟨i, fun e : i = j => hz (e ▸ hi), hi⟩
    exact IsClopen.connectedComponent_subset ⟨hclosed, hopen j⟩ hx hy
  have hinj : Function.Injective C := fun i j hij => by
    by_contra hne
    obtain ⟨x⟩ := (htype i).nonempty
    exact disjoint_left.1 (hdisj hne) x.2 (hij ▸ x.2)
  have hχ : ∀ j, Nonempty (C j ≃ₜ closedBall (0 : ℂ) 1) ↔ g j = 0 ∧ n j = 1 := fun j => by
    refine ⟨fun ⟨e⟩ => ?_, fun ⟨hg, hn⟩ => ?_⟩
    · have h1 := (htype j).hasEulerChar.unique
        ((isOfType_closedBall_complex.of_homeomorph e.symm).hasEulerChar)
      omega
    · have h := htype j
      rw [hg] at h
      exact h.nonempty_homeomorph_of_zero.1 hn
  let D : Finset (Fin k) := Finset.univ.filter fun j => g j = 0 ∧ n j = 1
  have hD : discComponents S = C '' D := by
    ext Z
    refine ⟨fun ⟨x, hxZ, hZ⟩ => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ x))
      rw [hcomp j x hj] at hxZ
      subst hxZ
      exact ⟨j, by simpa [D] using (hχ j).1 hZ, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨x⟩ := (htype j).nonempty
      exact ⟨x, hcomp j x x.2, (hχ j).2 (by simpa [D] using hj)⟩
  have hcard : ((discComponents S).ncard : ℤ) = ∑ j, if g j = 0 ∧ n j = 1 then (1 : ℤ) else 0 := by
    rw [hD, ncard_image_of_injective _ hinj, ncard_coe_finset, Finset.sum_boole]
  refine ⟨hD ▸ D.finite_toSet.image C, _, hasEulerChar_of_pieces C g n hopen hdisj hcover htype,
    ?_, fun hns => ?_⟩
  · rw [hcard, Nat.cast_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [chiMinusOfType]
    split_ifs <;> omega
  · rw [hcard, Nat.cast_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hns' : ¬(g j = 0 ∧ n j = 0) := fun ⟨hg, hn⟩ => by
      have h := htype j
      rw [hg] at h
      obtain ⟨e⟩ := h.nonempty_homeomorph_of_zero.2 hn
      obtain ⟨x⟩ := (htype j).nonempty
      exact (hns x).false ((Homeomorph.setCongr (hcomp j x x.2)).trans e)
    simp only [chiMinusOfType]
    split_ifs <;> omega

end Surface
