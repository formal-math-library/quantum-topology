import Canon.AlgebraicTopology.FactorizationHomology.Basic


open CategoryTheory MonoidalCategory

namespace OrientedMfld

variable {n : ℕ}

noncomputable def fromUnit (Y : OrientedMfld n) : 𝟙_ (OrientedMfld n) ⟶ Y :=
  have : IsEmpty (𝟙_ (OrientedMfld n)).carrier := inferInstanceAs (IsEmpty Empty)
  ⟨SmoothMfld.homMk (fun x => Empty.elim x) (.of_isEmpty _) fun x => Empty.elim x,
    fun x => Empty.elim x⟩

theorem isDiscUnion_tensor {X Y : OrientedMfld n} (hX : IsDiscUnion X) (hY : IsDiscUnion Y) :
    IsDiscUnion (X ⊗ Y) := by
  obtain ⟨k, ιX, hXd, hXc⟩ := hX
  obtain ⟨l, ιY, hYd, hYc⟩ := hY
  let jl : X ⟶ X ⊗ Y := (ρ_ X).inv ≫ (X ◁ fromUnit Y)
  let jr : Y ⟶ X ⊗ Y := (λ_ Y).inv ≫ (fromUnit X ▷ Y)
  have hl : ∀ (f : euclidean n ⟶ X) y, (f ≫ jl).1 y = Sum.inl (f.1 y) := fun _ _ => rfl
  have hr : ∀ (f : euclidean n ⟶ Y) y, (f ≫ jr).1 y = Sum.inr (f.1 y) := fun _ _ => rfl
  let ι : Fin (k + l) → (euclidean n ⟶ X ⊗ Y) :=
    Fin.addCases (fun i => ιX i ≫ jl) (fun j => ιY j ≫ jr)
  refine ⟨k + l, ι, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left i' =>
        have hii : i ≠ i' := fun h => hab (h ▸ rfl)
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
        simp only [ι, Fin.addCases_left, hl] at hz ⊢
        exact Set.disjoint_left.1 (hXd hii) ⟨y, rfl⟩ ⟨z, (Sum.inl_injective hz).symm ▸ rfl⟩
      | right j' =>
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
        simp only [ι, Fin.addCases_left, Fin.addCases_right, hl, hr] at hz
        exact Sum.inr_ne_inl hz
    | right j =>
      induction b using Fin.addCases with
      | left i' =>
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
        simp only [ι, Fin.addCases_left, Fin.addCases_right, hl, hr] at hz
        exact Sum.inl_ne_inr hz
      | right j' =>
        have hjj : j ≠ j' := fun h => hab (h ▸ rfl)
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
        simp only [ι, Fin.addCases_right, hr] at hz ⊢
        exact Set.disjoint_left.1 (hYd hjj) ⟨y, rfl⟩ ⟨z, (Sum.inr_injective hz).symm ▸ rfl⟩
  · refine Set.eq_univ_of_forall ?_
    rintro (x | x)
    · obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (hXc.symm ▸ Set.mem_univ x : x ∈ ⋃ i, _)
      refine Set.mem_iUnion.2 ⟨Fin.castAdd l i, y, ?_⟩
      simp only [ι, Fin.addCases_left, hl, hy]
      rfl
    · obtain ⟨j, y, hy⟩ := Set.mem_iUnion.1 (hYc.symm ▸ Set.mem_univ x : x ∈ ⋃ j, _)
      refine Set.mem_iUnion.2 ⟨Fin.natAdd k j, y, ?_⟩
      simp only [ι, Fin.addCases_right, hr, hy]
      rfl

end OrientedMfld
