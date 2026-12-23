import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Bicategory


namespace GenericMap

namespace OrientedFoldsSheetData

def Printed {n : ℕ} (F : FoldsSheetData n) : Type :=
  {q : (Set F.S × Set F.S) × (∀ k, F.T k × F.T k) // IsCompl q.1.1 q.1.2 ∧
    ∀ k, ({(q.2 k).1, (q.2 k).2} : Set (F.T k)) = Set.univ ∧ (q.2 k).1 ≠ (q.2 k).2}

open Classical in
noncomputable def pairSign {T : Type} (tp tm : T) (h : ∀ t, t = tp ∨ t = tm) (hne : tp ≠ tm) :
    T ≃ ℤˣ where
  toFun t := if t = tp then 1 else -1
  invFun u := if u = 1 then tp else tm
  left_inv t := by
    rcases h t with rfl | rfl
    · simp
    · simp [Ne.symm hne]
  right_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp [Ne.symm hne]

theorem isCompl_sign_fibres {S : Type} (sign : S → ℤˣ) :
    IsCompl (sign ⁻¹' {1}) (sign ⁻¹' {-1}) := by
  refine ⟨Set.disjoint_left.2 fun s h₁ h₂ => ?_, codisjoint_iff.2 (Set.eq_univ_of_forall
    fun s => ?_)⟩
  · rw [Set.mem_preimage, Set.mem_singleton_iff] at h₁ h₂
    exact absurd (h₁.symm.trans h₂) (by decide)
  · rcases Int.units_eq_one_or (sign s) with h | h
    · exact Or.inl h
    · exact Or.inr h

open Classical in
noncomputable def equivalencePrinted (n : ℕ) :
    OrientedFoldsSheetData n ≃ Σ F : FoldsSheetData n, Printed F where
  toFun F := ⟨F.toFoldsSheetData, ⟨((F.sign ⁻¹' {1}, F.sign ⁻¹' {-1}),
      fun k => ((F.signT k).symm 1, (F.signT k).symm (-1))),
    isCompl_sign_fibres F.sign, fun k => ⟨Set.eq_univ_of_forall fun t => by
      rcases Int.units_eq_one_or (F.signT k t) with h | h
      · exact Or.inl ((Equiv.symm_apply_eq _).2 h.symm).symm
      · exact Or.inr ((Equiv.symm_apply_eq _).2 h.symm).symm,
      (F.signT k).symm.injective.ne (by decide)⟩⟩⟩
  invFun p :=
    { toFoldsSheetData := p.1
      sign := fun s => if s ∈ p.2.1.1.1 then 1 else -1
      signT := fun k => pairSign (p.2.1.2 k).1 (p.2.1.2 k).2
        (fun t => by
          have ht : t ∈ ({(p.2.1.2 k).1, (p.2.1.2 k).2} : Set _) := by
            rw [(p.2.2.2 k).1]; trivial
          simpa using ht)
        (p.2.2.2 k).2 }
  left_inv F := by
    obtain ⟨F₀, sign, signT⟩ := F
    simp only [OrientedFoldsSheetData.mk.injEq, true_and, heq_eq_eq]
    refine ⟨funext fun s => ?_, funext fun k => Equiv.ext fun t => ?_⟩
    · rcases Int.units_eq_one_or (sign s) with h | h
      · simp [h]
      · simp [h]
    · rcases Int.units_eq_one_or (signT k t) with h | h
      · have : t = (signT k).symm 1 := (Equiv.eq_symm_apply _).2 h
        simp [pairSign, this]
      · have : t ≠ (signT k).symm 1 := fun e => by
          rw [e, Equiv.apply_symm_apply] at h
          exact absurd h (by decide)
        simp [pairSign, this, h]
  right_inv p := by
    obtain ⟨F₀, ⟨⟨P, M⟩, t⟩, hc, ht⟩ := p
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    simp only
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun k => Prod.ext ?_ ?_)
    · ext s
      by_cases hs : s ∈ P <;> simp [hs]
    · ext s
      by_cases hs : s ∈ P
      · simp only [Set.mem_preimage, hs, if_true, Set.mem_singleton_iff]
        exact ⟨fun e => absurd e (by decide), fun hM => absurd (Set.disjoint_left.1 hc.1 hs hM)
          id⟩
      · simp only [Set.mem_preimage, hs, if_false, Set.mem_singleton_iff, true_iff]
        exact Or.resolve_left (hc.codisjoint.top_le (Set.mem_univ s)) hs
    · simp [pairSign]
    · simp [pairSign]

theorem equivalencePrinted_t {n : ℕ} (F : OrientedFoldsSheetData n) (k : Fin n) :
    ((equivalencePrinted n F).2.1.2 k) = ((F.signT k).symm 1, (F.signT k).symm (-1)) :=
  rfl

theorem equivalencePrinted_S {n : ℕ} (F : OrientedFoldsSheetData n) :
    (equivalencePrinted n F).2.1.1 = (F.sign ⁻¹' {1}, F.sign ⁻¹' {-1}) :=
  rfl

open Classical in
theorem equivalencePrinted_symm_signT_eq_one {n : ℕ} (p : Σ F : FoldsSheetData n, Printed F)
    (k : Fin n) (t : p.1.T k) :
    ((equivalencePrinted n).symm p).signT k t = 1 ↔ t = (p.2.1.2 k).1 := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  show (if t = (p.2.1.2 k).1 then (1 : ℤˣ) else -1) = 1 ↔ t = (p.2.1.2 k).1
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false hne h

theorem equivalencePrinted_symm_sign_eq_one {n : ℕ} (p : Σ F : FoldsSheetData n, Printed F)
    (s : p.1.S) : ((equivalencePrinted n).symm p).sign s = 1 ↔ s ∈ p.2.1.1.1 := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [equivalencePrinted, Equiv.coe_fn_symm_mk]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false hne h

end OrientedFoldsSheetData

end GenericMap
