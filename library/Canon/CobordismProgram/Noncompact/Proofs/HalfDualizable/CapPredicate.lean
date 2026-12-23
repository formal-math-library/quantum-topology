import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.AdjointClasses

/-!
# Objects with a cap, in the homotopy category of the truncation

An object has a cap when it is the first part of an object over two labels carrying a universal
arrow out of its fold, to the unit, and an arrow into its fold along which endomorphisms of the
first part bend bijectively, the first being right adjoint to the second.

## Main definitions and results

* `CobordismProgram.Noncompact.IsBendingArrow`, with `of_iso` and `exists_iso`
* `CobordismProgram.Noncompact.HasCap`, with `congr`
* `CobordismProgram.Noncompact.HasCap.exists_adjHom`: the cap on any other such data.
-/

open CategoryTheory Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace CobordismProgram.Noncompact

section Bending

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)

/-- The fold of objects over two labels. -/
abbrev foldFunctor : hoCat (A.obj (2 : ℕ)) ⥤ hoCat (A.obj (1 : ℕ)) :=
  hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))

/-- A part of objects over two labels. -/
abbrev partFunctor (i : Fin 2) : hoCat (A.obj (2 : ℕ)) ⥤ hoCat (A.obj (1 : ℕ)) :=
  hoCat.map (A.map (SegalGamma.segalMorphism 2 i))

/-- An arrow into the fold of an object over two labels is bending when every parallel arrow is
its composite with exactly one endomorphism of the object which fixes the second part. -/
def IsBendingArrow {T : hoCat (A.obj (2 : ℕ))} {U : hoCat (A.obj (1 : ℕ))}
    (c : U ⟶ (foldFunctor A).obj T) : Prop :=
  ∀ g : U ⟶ (foldFunctor A).obj T,
    ∃! Φ : T ⟶ T, (partFunctor A 1).map Φ = 𝟙 _ ∧ c ≫ (foldFunctor A).map Φ = g

variable {A} {T T' : hoCat (A.obj (2 : ℕ))} {U U' : hoCat (A.obj (1 : ℕ))}

/-- Bending is invariant under isomorphisms. -/
theorem IsBendingArrow.of_iso {c : U ⟶ (foldFunctor A).obj T} (hc : IsBendingArrow A c)
    (Ψ : T ≅ T') (u : U' ≅ U) {c' : U' ⟶ (foldFunctor A).obj T'}
    (h : u.hom ≫ c ≫ (foldFunctor A).map Ψ.hom = c') : IsBendingArrow A c' := by
  intro g
  subst h
  obtain ⟨Φ, ⟨h₁, hΦ⟩, hu⟩ := hc (u.inv ≫ g ≫ (foldFunctor A).map Ψ.inv)
  refine ⟨Ψ.inv ≫ Φ ≫ Ψ.hom, ⟨?_, ?_⟩, fun Φ' ⟨h₁', hΦ'⟩ ↦ ?_⟩
  · rw [Functor.map_comp, Functor.map_comp, h₁, Category.id_comp, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  · simp only [Functor.map_comp, Category.assoc]
    rw [← (foldFunctor A).map_comp_assoc Ψ.hom, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, reassoc_of% hΦ]
    simp [← Functor.map_comp]
  · have e := hu (Ψ.hom ≫ Φ' ≫ Ψ.inv) ⟨by rw [Functor.map_comp, Functor.map_comp, h₁',
      Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id],
      by simp [← hΦ']⟩
    simp [← e]

/-- Two bending arrows differ by an automorphism. -/
theorem IsBendingArrow.exists_iso {c c' : U ⟶ (foldFunctor A).obj T} (hc : IsBendingArrow A c)
    (hc' : IsBendingArrow A c') : ∃ Φ : T ≅ T, c ≫ (foldFunctor A).map Φ.hom = c' := by
  obtain ⟨Φ, ⟨h₁, hΦ⟩, -⟩ := hc c'
  obtain ⟨Ψ, ⟨h₁', hΨ⟩, -⟩ := hc' c
  refine ⟨⟨Φ, Ψ, (hc c).unique ⟨by simp [h₁, h₁'], ?_⟩ ⟨by simp, by simp⟩,
    (hc' c').unique ⟨by simp [h₁, h₁'], ?_⟩ ⟨by simp, by simp⟩⟩, hΦ⟩
  · rw [Functor.map_comp, reassoc_of% hΦ, hΨ]
  · rw [Functor.map_comp, reassoc_of% hΨ, hΦ]

/-- Universal arrows on objects with isomorphic first parts and targets are isomorphic. -/
theorem exists_iso_of_isUniversalArrow {e : (foldFunctor A).obj T ⟶ U}
    {e' : (foldFunctor A).obj T' ⟶ U'} (he : IsUniversalArrow A e) (he' : IsUniversalArrow A e')
    (j : (partFunctor A 0).obj T ≅ (partFunctor A 0).obj T') (u : U ≅ U') :
    ∃ Ψ : T ≅ T', (foldFunctor A).map Ψ.hom ≫ e' = e ≫ u.hom := by
  obtain ⟨a, ⟨ha₀, ha⟩, -⟩ := he' T j (e ≫ u.hom)
  obtain ⟨b, ⟨hb₀, hb⟩, -⟩ := he T' j.symm (e' ≫ u.inv)
  refine ⟨⟨a, b, (he T (Iso.refl _) e).unique ⟨?_, ?_⟩ ⟨by simp, by simp⟩,
    (he' T' (Iso.refl _) e').unique ⟨?_, ?_⟩ ⟨by simp, by simp⟩⟩, ha⟩
  · simp [ha₀, hb₀]
  · rw [Functor.map_comp, Category.assoc, hb, reassoc_of% ha]
    simp
  · simp [ha₀, hb₀]
  · rw [Functor.map_comp, Category.assoc, ha, reassoc_of% hb]
    simp

end Bending

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)

/-- The object has a cap: a universal arrow out of a fold with it as first part, to the unit,
which is right adjoint to a bending arrow. -/
def HasCap (x : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) : Prop :=
  ∃ (T : hoCat ((C ⋙ truncation 1 1).obj (2 : ℕ)))
    (U : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))
    (c : U ⟶ (foldFunctor (C ⋙ truncation 1 1)).obj T)
    (e : (foldFunctor (C ⋙ truncation 1 1)).obj T ⟶ U),
    Nonempty ((partFunctor (C ⋙ truncation 1 1) 0).obj T ≅ x) ∧
      (∃ u : hoCat ((C ⋙ truncation 1 1).obj (0 : ℕ)), Nonempty
        (U ≅ (hoCat.map ((C ⋙ truncation 1 1).map (SegalGamma.ofFun (m' := 1) ![]))).obj u)) ∧
      IsUniversalArrow (C ⋙ truncation 1 1) e ∧ IsBendingArrow (C ⋙ truncation 1 1) c ∧
      AdjHom (hasCompleteCells hC (1 : ℕ)) c e

variable {hC}

/-- Having a cap only depends on the isomorphism class. -/
theorem HasCap.congr {x x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (i : x ≅ x')
    (h : HasCap hC x) : HasCap hC x' := by
  obtain ⟨T, U, c, e, ⟨j⟩, h⟩ := h
  exact ⟨T, U, c, e, ⟨j ≪≫ i⟩, h⟩

/-- **The cap on any other data**: an object with a cap has one on any universal and any bending
arrow over it, with another universal arrow as the right adjoint. -/
theorem HasCap.exists_adjHom {x : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (h : HasCap hC x)
    {T₀ : hoCat ((C ⋙ truncation 1 1).obj (2 : ℕ))}
    {U₀ : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))}
    (j₀ : (partFunctor (C ⋙ truncation 1 1) 0).obj T₀ ≅ x)
    {e₀ : (foldFunctor (C ⋙ truncation 1 1)).obj T₀ ⟶ U₀}
    (he₀ : IsUniversalArrow (C ⋙ truncation 1 1) e₀)
    {c₀ : U₀ ⟶ (foldFunctor (C ⋙ truncation 1 1)).obj T₀}
    (hc₀ : IsBendingArrow (C ⋙ truncation 1 1) c₀)
    (hU : ∀ U : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)),
      (∃ u : hoCat ((C ⋙ truncation 1 1).obj (0 : ℕ)), Nonempty
        (U ≅ (hoCat.map ((C ⋙ truncation 1 1).map (SegalGamma.ofFun (m' := 1) ![]))).obj u)) →
      Nonempty (U₀ ≅ U)) :
    ∃ e, IsUniversalArrow (C ⋙ truncation 1 1) e ∧ AdjHom (hasCompleteCells hC (1 : ℕ)) c₀ e := by
  let A := C ⋙ truncation 1 1
  let H := hasCompleteCells hC (1 : ℕ)
  obtain ⟨T, U, c, e, ⟨j⟩, hu, he, hc, hadj⟩ := h
  obtain ⟨u⟩ := hU U hu
  obtain ⟨Ψ, -⟩ := exists_iso_of_isUniversalArrow (A := A) he he₀ (j ≪≫ j₀.symm) u.symm
  obtain ⟨Φ, hΦ⟩ := (hc.of_iso Ψ u rfl).exists_iso hc₀
  let F : (foldFunctor A).obj T ≅ (foldFunctor A).obj T₀ := (foldFunctor A).mapIso (Ψ ≪≫ Φ)
  have hF : u.hom ≫ c ≫ F.hom = c₀ := by simpa [F, A] using hΦ
  refine ⟨F.inv ≫ e ≫ u.inv, he.of_iso (Ψ ≪≫ Φ).symm u.symm rfl, ?_⟩
  have h' := ((adjHom_inv H u.hom).comp hadj).comp (adjHom_inv H F.hom)
  rw [Category.assoc, hF] at h'
  simpa [Category.assoc] using h'

end CobordismProgram.Noncompact
