import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.Collage
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveChains

/-!
# Chains of the collage of words

Faces, insertions and uniqueness statements for chains of arrows, used for pairing the chains of
`HigherFusion.WordCollage`.
-/

universe v w

namespace HigherFusion

open CategoryTheory Simplicial Canon.NerveChain

variable {C : Type w} [Category.{v} C] {k : ℕ}

theorem step_face_middle (y : ComposableArrows C (k + 1)) (q : Fin k) :
    step ((nerve C).δ q.succ.castSucc y) q =
      Arrow.mk (y.map (homOfLE (Fin.castSucc_le_succ q.castSucc)) ≫
        y.map (homOfLE (show q.castSucc.succ ≤ q.succ.succ by simp [Fin.le_def]))) :=
  step_δ_eq y q

theorem step_after (y : ComposableArrows C (k + 1)) (q : Fin k) :
    step y q.succ = Arrow.mk (y.map (homOfLE (show q.castSucc.succ ≤ q.succ.succ by
      simp [Fin.le_def]))) :=
  map_arrow y rfl rfl _ _

/-- A chain is determined by a face and the steps at the vertex which it omits. -/
theorem ext_face {y y' : ComposableArrows C (k + 1)} (i : Fin (k + 2))
    (h : (nerve C).δ i y = (nerve C).δ i y')
    (hs : ∀ j : Fin (k + 1), j.succ = i ∨ j.castSucc = i → step y j = step y' j) : y = y' := by
  refine ext_step (fun l ↦ ?_) fun j ↦ ?_
  · obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove i l
    · cases l using Fin.cases with
      | zero => exact congrArg (·.left) (hs 0 (Or.inr rfl))
      | succ m => exact congrArg (·.right) (hs m (Or.inl rfl))
    · exact congrArg (fun z : ComposableArrows C k ↦ z.obj m) h
  · by_cases hi : j.succ = i ∨ j.castSucc = i
    · exact hs j hi
    · rw [not_or] at hi
      have h₁ : (j : ℕ) + 1 ≠ i := fun e ↦ hi.1 (Fin.ext e)
      have h₂ : (j : ℕ) ≠ i := fun e ↦ hi.2 (Fin.ext e)
      rcases lt_or_gt_of_ne h₂ with hj | hj
      · obtain ⟨m, rfl⟩ : ∃ m : Fin k, j = m.castSucc :=
          ⟨⟨j, by have := i.isLt; omega⟩, rfl⟩
        have hm : (m : ℕ) + 1 < i := by simp at hj h₁; omega
        rw [← step_δ_lt y hm, ← step_δ_lt y' hm, h]
      · obtain ⟨m, rfl⟩ : ∃ m : Fin k, j = m.succ :=
          ⟨⟨j - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        have hm : (i : ℕ) ≤ m := by simp at hj; omega
        rw [← step_δ_ge y hm, ← step_δ_ge y' hm, h]

/-- A chain is nondegenerate when a face of it is and the steps at the omitted vertex are not
identities. -/
theorem mem_nonDegenerate_of_face {y : ComposableArrows C (k + 1)} (i : Fin (k + 2))
    (h : ((nerve C).δ i y : (nerve C) _⦋k⦌) ∈ (nerve C).nonDegenerate k)
    (hs : ∀ j : Fin (k + 1), j.succ = i ∨ j.castSucc = i →
      step y j ≠ Arrow.mk (𝟙 (y.obj j.castSucc))) :
    (y : (nerve C) _⦋k + 1⦌) ∈ (nerve C).nonDegenerate (k + 1) := by
  replace h := mem_nonDegenerate_iff.1 h
  refine mem_nonDegenerate_iff.2 fun j ↦ ?_
  by_cases hi : j.succ = i ∨ j.castSucc = i
  · exact hs j hi
  · rw [not_or] at hi
    have h₁ : (j : ℕ) + 1 ≠ i := fun e ↦ hi.1 (Fin.ext e)
    have h₂ : (j : ℕ) ≠ i := fun e ↦ hi.2 (Fin.ext e)
    rcases lt_or_gt_of_ne h₂ with hj | hj
    · obtain ⟨m, rfl⟩ : ∃ m : Fin k, j = m.castSucc := ⟨⟨j, by have := i.isLt; omega⟩, rfl⟩
      rw [← step_δ_lt y (p := i) (by simp at hj h₁; omega)]
      exact fun e ↦ h m (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c)) (congrArg y.obj
        (Fin.succAbove_of_castSucc_lt i m.castSucc hj).symm)))
    · obtain ⟨m, rfl⟩ : ∃ m : Fin k, j = m.succ :=
        ⟨⟨j - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hm : (i : ℕ) ≤ m := by simp at hj; omega
      rw [← step_δ_ge y hm]
      exact fun e ↦ h m (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c)) (congrArg y.obj
        ((Fin.succAbove_of_le_castSucc i m.castSucc (by simpa [Fin.le_def] using hm)).trans
          (Fin.succ_castSucc m)).symm)))

/-- A face is nondegenerate when the chain is and, for an inner vertex, the two steps at it do
not compose to an identity. -/
theorem face_mem_nonDegenerate {y : ComposableArrows C (k + 1)} (i : Fin (k + 2))
    (h : (y : (nerve C) _⦋k + 1⦌) ∈ (nerve C).nonDegenerate (k + 1))
    (hs : ∀ q : Fin k, q.succ.castSucc = i →
      ((nerve C).δ i y : ComposableArrows C k).obj q.castSucc ≠
        ((nerve C).δ i y : ComposableArrows C k).obj q.succ) :
    ((nerve C).δ i y : (nerve C) _⦋k⦌) ∈ (nerve C).nonDegenerate k := by
  replace h := mem_nonDegenerate_iff.1 h
  refine mem_nonDegenerate_iff.2 fun m ↦ ?_
  rcases lt_trichotomy ((m : ℕ) + 1) i with hm | hm | hm
  · rw [step_δ_lt y hm]
    exact fun e ↦ h _ (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c)) (congrArg y.obj
      (Fin.succAbove_of_castSucc_lt i m.castSucc (by simp [Fin.lt_def]; omega)))))
  · exact fun e ↦ hs m (Fin.ext (by simpa using hm)) (congrArg (·.right) e).symm
  · rw [step_δ_ge y (by omega : (i : ℕ) ≤ m)]
    exact fun e ↦ h _ (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c)) (congrArg y.obj
      ((Fin.succAbove_of_le_castSucc i m.castSucc (by simp [Fin.le_def]; omega)).trans
        (Fin.succ_castSucc m)))))

/-- An arrow can be appended to a chain. -/
theorem exists_append (x : ComposableArrows C k) {c : C} (f : x.right ⟶ c) :
    ∃ y : ComposableArrows C (k + 1), (nerve C).δ (Fin.last (k + 1)) y = x ∧
      step y (Fin.last k) = Arrow.mk f := by
  induction k with
  | zero =>
    refine ⟨ComposableArrows.mk₁ f, ?_, rfl⟩
    refine ext_step (fun i ↦ ?_) fun i ↦ i.elim0
    obtain rfl : i = 0 := Fin.eq_zero i
    rfl
  | succ k ih =>
    obtain ⟨x₀, d, g, rfl⟩ := ComposableArrows.precomp_surjective x
    obtain ⟨y, hy, hyf⟩ := ih x₀ f
    have hl : x₀.left = y.left := (congrArg (fun z : ComposableArrows C k ↦ z.left) hy.symm :)
    refine ⟨y.precomp (g ≫ eqToHom hl), ?_, hyf⟩
    refine (δ_precomp y _ (Fin.last k)).trans ?_
    refine ext_step (fun i ↦ ?_) fun i ↦ ?_
    · cases i using Fin.cases with
      | zero => rfl
      | succ j => exact congrArg (fun z : ComposableArrows C k ↦ z.obj j) hy
    · cases i using Fin.cases with
      | zero =>
        refine (Arrow.mk_eq_mk_iff _ _).2 ⟨rfl, hl.symm, ?_⟩
        show g ≫ eqToHom hl = 𝟙 d ≫ g ≫ eqToHom hl
        exact (Category.id_comp _).symm
      | succ j => exact congrArg (fun z : ComposableArrows C k ↦ step z j) hy

/-- An arrow can be prepended to a chain. -/
theorem δ_zero_precomp (x : ComposableArrows C k) {c : C} (f : c ⟶ x.left) :
    ((nerve C).δ 0 (x.precomp f) : ComposableArrows C k) = x :=
  ext_step (fun _ ↦ rfl) fun _ ↦ rfl

end HigherFusion
