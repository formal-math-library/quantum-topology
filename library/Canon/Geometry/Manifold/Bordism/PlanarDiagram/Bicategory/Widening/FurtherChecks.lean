import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Bicategory.Widening.Agreement2


namespace GenericMap

namespace OrientedFoldsSheetData

theorem finite_S {n : ℕ} (F : OrientedFoldsSheetData n) : Finite F.S :=
  F.toFoldsSheetData.finite

noncomputable def equivalenceQuadruple :
    OrientedFoldsSheetData 1 ≃ Σ F : FoldsSheetData 1,
      {q : (Set F.S × Set F.S) × (F.T 0 × F.T 0) //
        IsCompl q.1.1 q.1.2 ∧ ({q.2.1, q.2.2} : Set (F.T 0)) = Set.univ ∧ q.2.1 ≠ q.2.2} :=
  (equivalencePrinted 1).trans (Equiv.sigmaCongrRight fun _ =>
    Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl _) (Equiv.piUnique _))
      fun _ => and_congr_right fun _ => Fin.forall_fin_one)

theorem equivalenceQuadruple_apply (F : OrientedFoldsSheetData 1) :
    (equivalenceQuadruple F).1 = F.toFoldsSheetData ∧
      (equivalenceQuadruple F).2.1 = ((F.sign ⁻¹' {1}, F.sign ⁻¹' {-1}),
        ((F.signT 0).symm 1, (F.signT 0).symm (-1))) :=
  ⟨rfl, rfl⟩

theorem equivalenceQuadruple_symm_sign (p : Σ F : FoldsSheetData 1,
      {q : (Set F.S × Set F.S) × (F.T 0 × F.T 0) //
        IsCompl q.1.1 q.1.2 ∧ ({q.2.1, q.2.2} : Set (F.T 0)) = Set.univ ∧ q.2.1 ≠ q.2.2}) :
    (∀ s, (equivalenceQuadruple.symm p).sign s = 1 ↔ s ∈ p.2.1.1.1) ∧
      ∀ t, (equivalenceQuadruple.symm p).signT 0 t = 1 ↔ t = p.2.1.2.1 :=
  ⟨fun s => equivalencePrinted_symm_sign_eq_one _ s,
    fun t => equivalencePrinted_symm_signT_eq_one _ 0 t⟩

theorem finite_quadruple (p : Σ F : FoldsSheetData 1,
      {q : (Set F.S × Set F.S) × (F.T 0 × F.T 0) //
        IsCompl q.1.1 q.1.2 ∧ ({q.2.1, q.2.2} : Set (F.T 0)) = Set.univ ∧ q.2.1 ≠ q.2.2}) :
    Finite (p.2.1.1.1 ⊕ p.2.1.1.2) := by
  have := p.1.finite
  infer_instance

theorem exists_of_quadruple (Sp Sm : Type) [Finite (Sp ⊕ Sm)] (T : Type) (tp tm : T)
    (hT : ∀ t, t = tp ∨ t = tm) (hne : tp ≠ tm) :
    ∃ (F : OrientedFoldsSheetData 1) (e : F.S ≃ Sp ⊕ Sm) (eT : F.T 0 ≃ T),
      (∀ s, F.sign s = Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1) (e s)) ∧
        F.signT 0 (eT.symm tp) = 1 ∧ F.signT 0 (eT.symm tm) = -1 := by
  have hcard : Nat.card T = 2 := by
    rw [Nat.card_congr (pairSign tp tm hT hne), Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  refine ⟨⟨⟨Sp ⊕ Sm, fun _ => T, fun _ => hcard⟩, Sum.elim (fun _ => 1) (fun _ => -1),
    fun _ => pairSign tp tm hT hne⟩, Equiv.refl _, Equiv.refl _, fun _ => rfl, ?_, ?_⟩
  · simp [pairSign]
  · simp [pairSign, Ne.symm hne]

end OrientedFoldsSheetData

end GenericMap
