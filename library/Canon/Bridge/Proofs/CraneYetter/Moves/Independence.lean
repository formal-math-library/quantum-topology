import Canon.Bridge.Proofs.CraneYetter.Moves.Closed
import Canon.Bridge.Proofs.CraneYetter.Moves.SumOn
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterBasis

/-!
# The sum of a closed family does not depend on the frames

The network of a simplex is linear in the map of each of its tetrahedra. A tetrahedron of a
closed family carries a vector in one of its two simplices and the dual vector in the other, so
the sum over its index is a contraction, which does not depend on the frame.

## Main results

* `CraneYetter.Bridge.term_congr`: the factor of a simplex sees only its faces.
* `CraneYetter.Bridge.facetSumWith_eq_facetSum`: independence of the frames.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C} {M : ℕ} {V : Type t}

/-- A tuple composed with a triangle. -/
theorem comp_vec₃ {α β : Type*} (g : α → β) (a b c : α) : g ∘ ![a, b, c] = ![g a, g b, g c] := by
  funext l; fin_cases l <;> rfl

variable (J) in
/-- The maps of an increasing tetrahedron `abcd` from `acd ⊗ abc` to `bcd ⊗ abd`. -/
abbrev UpHom (f : (Fin 3 → V) → ι) (q : Fin 4 → V) : Type v :=
  J (f ![q 0, q 2, q 3]) ⊗ J (f ![q 0, q 1, q 2]) ⟶ J (f ![q 1, q 2, q 3]) ⊗ J (f ![q 0, q 1, q 3])

variable (J) in
/-- The maps of an increasing tetrahedron `abcd` from `bcd ⊗ abd` to `acd ⊗ abc`. -/
abbrev DownHom (f : (Fin 3 → V) → ι) (q : Fin 4 → V) : Type v :=
  J (f ![q 1, q 2, q 3]) ⊗ J (f ![q 0, q 1, q 3]) ⟶ J (f ![q 0, q 2, q 3]) ⊗ J (f ![q 0, q 1, q 2])

/-- The vector of a tetrahedron. -/
def vecOf (E : (Fin 4 → V) → FrameFamily k J M) (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin M)
    (q : Fin 4 → V) : UpHom J f q :=
  (E q _ _ _ _).vec (j q)

/-- The dual vector of a tetrahedron. -/
def dualOf (E : (Fin 4 → V) → FrameFamily k J M) (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin M)
    (q : Fin 4 → V) : DownHom J f q :=
  (E q _ _ _ _).dual (j q)

variable {E E' : (Fin 4 → V) → FrameFamily k J M} {f f' : (Fin 3 → V) → ι}
  {j j' : (Fin 4 → V) → Fin M} {t : Fin 5 → V}

/-- The factor of a simplex sees only the labels and indices of its faces. -/
theorem term_congr {pos : Bool}
    (hf : ∀ u : Fin 3 → Fin 5, StrictMono u → f (t ∘ u) = f' (t ∘ u))
    (hj : ∀ l : Fin 5, E (t ∘ l.succAbove) = E' (t ∘ l.succAbove) ∧
      j (t ∘ l.succAbove) = j' (t ∘ l.succAbove)) :
    term pos E f j t = term pos E' f' j' t := by
  have hv : ∀ a b c : Fin 5, a < b → b < c → f ![t a, t b, t c] = f' ![t a, t b, t c] :=
    fun a b c hab hbc => by
      rw [← comp_vec₃]
      refine hf _ (Fin.strictMono_iff_lt_succ.2 fun l => ?_)
      fin_cases l <;> assumption
  have hE : (fun l : Fin 5 => E (t ∘ l.succAbove)) = fun l => E' (t ∘ l.succAbove) :=
    funext fun l => (hj l).1
  have hJ : (fun l : Fin 5 => j (t ∘ l.succAbove)) = fun l => j' (t ∘ l.succAbove) :=
    funext fun l => (hj l).2
  simp only [term, hE, hJ]
  rw [hv 0 1 2 (by decide) (by decide), hv 0 1 3 (by decide) (by decide),
    hv 0 1 4 (by decide) (by decide), hv 0 2 3 (by decide) (by decide),
    hv 0 2 4 (by decide) (by decide), hv 0 3 4 (by decide) (by decide),
    hv 1 2 3 (by decide) (by decide), hv 1 2 4 (by decide) (by decide),
    hv 1 3 4 (by decide) (by decide), hv 2 3 4 (by decide) (by decide)]

variable (E f j t) in
/-- The factor of a simplex is linear in the vector of a tetrahedron that is up in it. -/
theorem exists_term_eq_vec (pos : Bool) (i : Fin 5) (h : pos = true ↔ Even (i : ℕ)) :
    ∃ L : UpHom J f (t ∘ i.succAbove) →ₗ[k] k, ∀ E' j', (∀ l, l ≠ i →
      E' (t ∘ l.succAbove) = E (t ∘ l.succAbove) ∧ j' (t ∘ l.succAbove) = j (t ∘ l.succAbove)) →
      term pos E' f j' t = L (vecOf E' f j' (t ∘ i.succAbove)) := by
  cases pos <;> fin_cases i <;> simp [Nat.even_iff] at h
  · exact ⟨(fifteenJNeg_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 1))
      (vecOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 2)) (dualOf E f j (t ∘ Fin.succAbove 4))).1.mk' _,
      fun E' j' h => by
        simp only [term, negTerm, cond_false]
        rw [(h 3 (by decide)).1, (h 3 (by decide)).2, (h 0 (by decide)).1, (h 0 (by decide)).2,
          (h 2 (by decide)).1, (h 2 (by decide)).2, (h 4 (by decide)).1, (h 4 (by decide)).2]
        rfl⟩
  · exact ⟨(fifteenJNeg_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 1))
      (vecOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 2)) (dualOf E f j (t ∘ Fin.succAbove 4))).2.1.mk' _,
      fun E' j' h => by
        simp only [term, negTerm, cond_false]
        rw [(h 1 (by decide)).1, (h 1 (by decide)).2, (h 0 (by decide)).1, (h 0 (by decide)).2,
          (h 2 (by decide)).1, (h 2 (by decide)).2, (h 4 (by decide)).1, (h 4 (by decide)).2]
        rfl⟩
  · exact ⟨(fifteenJPos_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 4))
      (vecOf E f j (t ∘ Fin.succAbove 2)) (vecOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 1))).2.2.1.mk' _,
      fun E' j' h => by
        simp only [term, posTerm, cond_true]
        rw [(h 4 (by decide)).1, (h 4 (by decide)).2, (h 2 (by decide)).1, (h 2 (by decide)).2,
          (h 3 (by decide)).1, (h 3 (by decide)).2, (h 1 (by decide)).1, (h 1 (by decide)).2]
        rfl⟩
  · exact ⟨(fifteenJPos_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 4))
      (vecOf E f j (t ∘ Fin.succAbove 2)) (vecOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 1))).2.1.mk' _,
      fun E' j' h => by
        simp only [term, posTerm, cond_true]
        rw [(h 4 (by decide)).1, (h 4 (by decide)).2, (h 0 (by decide)).1, (h 0 (by decide)).2,
          (h 3 (by decide)).1, (h 3 (by decide)).2, (h 1 (by decide)).1, (h 1 (by decide)).2]
        rfl⟩
  · exact ⟨(fifteenJPos_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 4))
      (vecOf E f j (t ∘ Fin.succAbove 2)) (vecOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 1))).1.mk' _,
      fun E' j' h => by
        simp only [term, posTerm, cond_true]
        rw [(h 2 (by decide)).1, (h 2 (by decide)).2, (h 0 (by decide)).1, (h 0 (by decide)).2,
          (h 3 (by decide)).1, (h 3 (by decide)).2, (h 1 (by decide)).1, (h 1 (by decide)).2]
        rfl⟩

variable (E f j t) in
/-- The factor of a simplex is linear in the dual vector of a tetrahedron that is down in it. -/
theorem exists_term_eq_dual (pos : Bool) (i : Fin 5) (h : ¬ (pos = true ↔ Even (i : ℕ))) :
    ∃ L : DownHom J f (t ∘ i.succAbove) →ₗ[k] k, ∀ E' j', (∀ l, l ≠ i →
      E' (t ∘ l.succAbove) = E (t ∘ l.succAbove) ∧ j' (t ∘ l.succAbove) = j (t ∘ l.succAbove)) →
      term pos E' f j' t = L (dualOf E' f j' (t ∘ i.succAbove)) := by
  cases pos <;> fin_cases i <;> simp [Nat.even_iff] at h
  · exact ⟨(fifteenJNeg_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 1))
      (vecOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 2)) (dualOf E f j (t ∘ Fin.succAbove 4))).2.2.1.mk' _,
      fun E' j' h => by
        simp only [term, negTerm, cond_false]
        rw [(h 1 (by decide)).1, (h 1 (by decide)).2, (h 3 (by decide)).1, (h 3 (by decide)).2,
          (h 2 (by decide)).1, (h 2 (by decide)).2, (h 4 (by decide)).1, (h 4 (by decide)).2]
        rfl⟩
  · exact ⟨(fifteenJNeg_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 1))
      (vecOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 2)) (dualOf E f j (t ∘ Fin.succAbove 4))).2.2.2.1.mk' _,
      fun E' j' h => by
        simp only [term, negTerm, cond_false]
        rw [(h 1 (by decide)).1, (h 1 (by decide)).2, (h 3 (by decide)).1, (h 3 (by decide)).2,
          (h 0 (by decide)).1, (h 0 (by decide)).2, (h 4 (by decide)).1, (h 4 (by decide)).2]
        rfl⟩
  · exact ⟨(fifteenJNeg_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 1))
      (vecOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 2)) (dualOf E f j (t ∘ Fin.succAbove 4))).2.2.2.2.mk' _,
      fun E' j' h => by
        simp only [term, negTerm, cond_false]
        rw [(h 1 (by decide)).1, (h 1 (by decide)).2, (h 3 (by decide)).1, (h 3 (by decide)).2,
          (h 0 (by decide)).1, (h 0 (by decide)).2, (h 2 (by decide)).1, (h 2 (by decide)).2]
        rfl⟩
  · exact ⟨(fifteenJPos_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 4))
      (vecOf E f j (t ∘ Fin.succAbove 2)) (vecOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 1))).2.2.2.2.mk' _,
      fun E' j' h => by
        simp only [term, posTerm, cond_true]
        rw [(h 4 (by decide)).1, (h 4 (by decide)).2, (h 2 (by decide)).1, (h 2 (by decide)).2,
          (h 0 (by decide)).1, (h 0 (by decide)).2, (h 3 (by decide)).1, (h 3 (by decide)).2]
        rfl⟩
  · exact ⟨(fifteenJPos_linear (k := k) (vecOf E f j (t ∘ Fin.succAbove 4))
      (vecOf E f j (t ∘ Fin.succAbove 2)) (vecOf E f j (t ∘ Fin.succAbove 0))
      (dualOf E f j (t ∘ Fin.succAbove 3)) (dualOf E f j (t ∘ Fin.succAbove 1))).2.2.2.1.mk' _,
      fun E' j' h => by
        simp only [term, posTerm, cond_true]
        rw [(h 4 (by decide)).1, (h 4 (by decide)).2, (h 2 (by decide)).1, (h 2 (by decide)).2,
          (h 0 (by decide)).1, (h 0 (by decide)).2, (h 1 (by decide)).1, (h 1 (by decide)).2]
        rfl⟩

variable [LinearOrder V] {P : Finset (Fin 5 → V)}

/-- The product of the factors, summed over the index of one tetrahedron, does not depend on the
frame of that tetrahedron. -/
theorem sum_prod_term_update [DecidableEq (Fin 4 → V)] (hP : Facets.IsClosed P) {q : Fin 4 → V}
    (hq : q ∈ Facets.faces P 4) (e : FrameFamily k J M) :
    ∑ b, ∏ s ∈ Facets.faces P 5, term (decide (s ∈ P)) (Function.update E q e) f
        (Function.update j q b) s =
      ∑ b, ∏ s ∈ Facets.faces P 5, term (decide (s ∈ P)) E f (Function.update j q b) s := by
  obtain ⟨t₁, t₂, i₁, i₂, h₁, h₂, hne, hq₁, hq₂, hup, hdown, huniq⟩ := hP.exists_cofaces hq
  obtain ⟨L₁, hL₁⟩ := exists_term_eq_vec E f j t₁ (decide (t₁ ∈ P)) i₁
    (by simpa [Facets.IsUp] using hup)
  obtain ⟨L₂, hL₂⟩ := exists_term_eq_dual E f j t₂ (decide (t₂ ∈ P)) i₂
    (by simpa [Facets.IsUp] using hdown)
  have hfac : ∀ e' b, ∏ s ∈ Facets.faces P 5, term (decide (s ∈ P)) (Function.update E q e') f
        (Function.update j q b) s =
      L₁ (vecOf (Function.update E q e') f (Function.update j q b) (t₁ ∘ i₁.succAbove)) *
        (L₂ (dualOf (Function.update E q e') f (Function.update j q b) (t₂ ∘ i₂.succAbove)) *
          ∏ s ∈ ((Facets.faces P 5).erase t₁).erase t₂, term (decide (s ∈ P)) E f j s) := by
    intro e' b
    rw [← Finset.mul_prod_erase _ _ h₁,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, h₂⟩)]
    congr 1
    · refine hL₁ _ _ fun l hl => ?_
      have : t₁ ∘ l.succAbove ≠ q := fun he =>
        ((huniq t₁ h₁ l he).elim (fun h => hl h.2) fun h => hne h.1).elim
      simp [Function.update_of_ne this]
    congr 1
    · refine hL₂ _ _ fun l hl => ?_
      have : t₂ ∘ l.succAbove ≠ q := fun he =>
        ((huniq t₂ h₂ l he).elim (fun h => hne h.1.symm) fun h => hl h.2).elim
      simp [Function.update_of_ne this]
    refine Finset.prod_congr rfl fun s hs => ?_
    simp only [Finset.mem_erase] at hs
    refine term_congr (fun _ _ => rfl) fun l => ?_
    have : s ∘ l.succAbove ≠ q := fun he =>
      (huniq s hs.2.2 l he).elim (fun h => hs.2.1 h.1) fun h => hs.1 h.1
    simp [Function.update_of_ne this]
  conv_rhs => rw [← Function.update_eq_self q E]
  simp only [hfac, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  suffices key : ∀ p p', p = q → p' = q → ∀ (A : UpHom J f p →ₗ[k] k) (B : DownHom J f p' →ₗ[k] k),
      ∀ e₁ e₂ : FrameFamily k J M,
        ∑ b, A (vecOf (Function.update E q e₁) f (Function.update j q b) p) *
            B (dualOf (Function.update E q e₁) f (Function.update j q b) p') =
          ∑ b, A (vecOf (Function.update E q e₂) f (Function.update j q b) p) *
            B (dualOf (Function.update E q e₂) f (Function.update j q b) p') from
    key _ _ hq₁ hq₂ L₁ L₂ e (E q)
  rintro p p' rfl rfl A B e₁ e₂
  simp only [vecOf, dualOf, Function.update_self]
  exact (e₁ _ _ _ _).contract_eq (e₂ _ _ _ _) ((LinearMap.mul k k).compl₁₂ A B)

/-- The sum of a closed family does not depend on the frames. -/
theorem facetSumWith_congr [Fintype ι] [Nonempty ι] [NeZero M] (hP : Facets.IsClosed P)
    (E E' : (Fin 4 → V) → FrameFamily k J M) : facetSumWith E P = facetSumWith E' P := by
  classical
  let mixed := fun (U : Finset (Fin 4 → V)) q => if q ∈ U then E' q else E q
  have h : ∀ U ⊆ Facets.faces P 4, facetSumWith E P = facetSumWith (mixed U) P := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp [mixed]
    | @insert q U hqU ih =>
      intro hU
      rw [ih ((Finset.subset_insert q U).trans hU)]
      have hm : mixed (insert q U) = Function.update (mixed U) q (E' q) := by
        funext p
        rcases eq_or_ne p q with rfl | hp
        · simp [mixed]
        · simp [mixed, hp]
      have hq := hU (Finset.mem_insert_self q U)
      simp only [facetSumWith, hm]
      refine congrArg _ (sumOn_congr fun f _ => congrArg _ ?_)
      rw [sumOn_erase hq, sumOn_erase hq]
      exact sumOn_congr fun j _ => (sum_prod_term_update hP hq (E' q)).symm
  rw [h _ subset_rfl]
  refine congrArg _ (sumOn_congr fun f _ => congrArg _ (sumOn_congr fun j _ => ?_))
  refine Finset.prod_congr rfl fun s hs => term_congr (fun _ _ => rfl) fun l => ⟨?_, rfl⟩
  simp [mixed, Facets.comp_mem_faces hs (Fin.strictMono_succAbove l)]

/-- The sum of a closed family in any frames of the canonical size is the canonical one. -/
theorem facetSumWith_eq_facetSum [Fintype ι] [Nonempty ι] (hP : Facets.IsClosed P)
    (E : (Fin 4 → V) → FrameFamily k J (frameSize k J)) : facetSumWith E P = facetSum k J P :=
  facetSumWith_congr hP E _

end CraneYetter.Bridge
