import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Bicategory


noncomputable section

namespace GenericMap

theorem OrientedFoldsSheetData.exists_equiv_sum_fibres {n : ℕ} (F : OrientedFoldsSheetData n) :
    ∃ e : F.S ≃ {s // F.sign s = 1} ⊕ {s // F.sign s = -1},
      ∀ s, F.sign s = Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1) (e s) := by
  classical
  refine ⟨(Equiv.sumCompl (fun s => F.sign s = 1)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun s =>
      ⟨(Int.units_eq_one_or _).resolve_left,
        fun h h' => (by decide : (-1 : ℤˣ) ≠ 1) (h.symm.trans h')⟩)), fun s => ?_⟩
  by_cases h : F.sign s = 1
  · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos (p := fun s => F.sign s = 1) h]
    exact h
  · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg (p := fun s => F.sign s = 1) h]
    exact (Int.units_eq_one_or _).resolve_left h

theorem OrientedFoldsSheetData.exists_signT_pair {n : ℕ} (F : OrientedFoldsSheetData n)
    (k : Fin n) :
    ∃ tp tm : F.T k, tp ≠ tm ∧ (∀ t, t = tp ∨ t = tm) ∧ F.signT k tp = 1 ∧
      F.signT k tm = -1 ∧ ∀ t, F.signT k t = 1 ↔ t = tp := by
  refine ⟨(F.signT k).symm 1, (F.signT k).symm (-1), fun h => ?_, fun t => ?_, by simp, by simp,
    fun t => (F.signT k).eq_symm_apply.symm⟩
  · exact absurd ((F.signT k).symm.injective h) (by decide)
  · rcases Int.units_eq_one_or (F.signT k t) with h | h
    · exact Or.inl ((F.signT k).eq_symm_apply.2 h)
    · exact Or.inr ((F.signT k).eq_symm_apply.2 h)

theorem OrientedFoldsSheetData.exists_of_fibres (n : ℕ) (Sp Sm : Type) [Finite Sp] [Finite Sm] :
    ∃ (F : OrientedFoldsSheetData n) (e : F.S ≃ Sp ⊕ Sm),
      ∀ s, F.sign s = Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1) (e s) := by
  have hT : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  exact ⟨⟨⟨Sp ⊕ Sm, fun _ => ℤˣ, fun _ => hT⟩, Sum.elim (fun _ => 1) (fun _ => -1),
    fun _ => Equiv.refl _⟩, Equiv.refl _, fun _ => rfl⟩

theorem OrientedCuspSheetData.exists_equiv_fibre_maps {S S'' : Type} (sign : S → ℤˣ)
    (sign'' : S'' → ℤˣ) :
    ∃ e : {f : S → S'' // ∀ s, sign'' (f s) = sign s} ≃
        ∀ u : ℤˣ, {s // sign s = u} → {s'' // sign'' s'' = u},
      ∀ f u x, (e f u x).1 = f.1 x.1 :=
  ⟨{ toFun := fun f u x => ⟨f.1 x.1, (f.2 x.1).trans x.2⟩
     invFun := fun g => ⟨fun s => (g (sign s) ⟨s, rfl⟩).1, fun s => (g (sign s) ⟨s, rfl⟩).2⟩
     left_inv := fun _ => rfl
     right_inv := fun g => by
       funext u x
       obtain ⟨x, rfl⟩ := x
       rfl },
   fun _ _ _ => rfl⟩

theorem OrientedCuspSheetData.exists_iff_fibre_maps {S S'' : Type} (c₀ : CuspSheetData S S'')
    (sign : S → ℤˣ) (sign'' : S'' → ℤˣ) :
    (∃ c : OrientedCuspSheetData S S'',
        c.toCuspSheetData = c₀ ∧ c.sign = sign ∧ c.sign'' = sign'') ↔
      Set.InjOn sign'' (Set.range c₀.i₀)ᶜ ∧
        ∃ g₀ g₁ : ∀ u : ℤˣ, {s // sign s = u} → {s'' // sign'' s'' = u},
          ∀ u x, (g₀ u x).1 = c₀.i₀ x.1 ∧ (g₁ u x).1 = c₀.i₁ x.1 := by
  constructor
  · rintro ⟨c, rfl, rfl, rfl⟩
    exact ⟨c.injOn_sign'', fun _ x => ⟨c.i₀ x.1, (c.sign_i₀ x.1).trans x.2⟩,
      fun _ x => ⟨c.i₁ x.1, (c.sign_i₁ x.1).trans x.2⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  · rintro ⟨hT, g₀, g₁, h⟩
    have h₀ : ∀ s, sign'' (c₀.i₀ s) = sign s := fun s => by
      rw [← (h _ ⟨s, rfl⟩).1]
      exact (g₀ _ ⟨s, rfl⟩).2
    have h₁ : ∀ s, sign'' (c₀.i₁ s) = sign s := fun s => by
      rw [← (h _ ⟨s, rfl⟩).2]
      exact (g₁ _ ⟨s, rfl⟩).2
    exact ⟨⟨c₀, sign, sign'', h₀, h₁, hT⟩, rfl, rfl, rfl⟩

end GenericMap
