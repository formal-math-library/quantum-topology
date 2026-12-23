import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.CobordismProgram.HalfDualizable
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CapPredicate
import Canon.Lemmas.CobordismProgram.HalfDualizable.Endomorphism

/-!
# Exact pairings and caps in the homotopy category of the truncation

Read on tensor products, a universal arrow out of a fold to the unit is an evaluation and a bending
arrow into it is a coevaluation, once the first part has a dual.  So the adjunctions between an
evaluation and a coevaluation of an object are those between a universal and a bending arrow over
it.

## Main results

* `CobordismProgram.Noncompact.isBendingArrow_iff_exists_exactPairing`
* `CobordismProgram.Noncompact.exists_exactPairing_adjHom_iff`
* `CobordismProgram.Noncompact.isHalfDualizable_iff_exactPairing`: any evaluation and coevaluation.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionOne (IsUniversalArrow isUniversalArrow_of_exactPairing)

noncomputable section

namespace CobordismProgram.Noncompact

section Algebra
universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {x y : D}

/-- Composition with a coevaluation identifies the arrows out of the first object with those into
the tensor product. -/
theorem bijective_coevaluation_comp_whiskerRight (q : ExactPairing x y) (z : D) :
    Function.Bijective fun v : x ⟶ z => q.coevaluation' ≫ v ▷ y := by
  have e : (fun v : x ⟶ z => q.coevaluation' ≫ v ▷ y) =
      tensorRightHomEquiv (𝟙_ D) x y z ∘ fun v => (λ_ x).hom ≫ v := by
    funext v
    simp [tensorRightHomEquiv, ExactPairing.coevaluation, unitors_equal]
  rw [e]
  exact (Equiv.bijective _).comp (Iso.homFromEquiv (λ_ x).symm).bijective

/-- A coevaluation followed by an automorphism of the first object is one. -/
theorem exists_exactPairing_coevaluation (p : ExactPairing x y) (i : x ≅ x) :
    ∃ q : ExactPairing x y, q.coevaluation' = p.coevaluation' ≫ i.hom ▷ y :=
  ⟨@exactPairingCongrLeft _ _ _ x x y p i.symm, rfl⟩

/-- An arrow along which the endomorphisms of the first object bend bijectively is a coevaluation,
when some coevaluation has the same ends. -/
theorem exists_exactPairing_coevaluation_of_bijective (p : ExactPairing x y) (η : 𝟙_ D ⟶ x ⊗ y)
    (h : Function.Bijective fun v : x ⟶ x => η ≫ v ▷ y) :
    ∃ q : ExactPairing x y, q.coevaluation' = η := by
  obtain ⟨v, hv⟩ := h.2 p.coevaluation'
  obtain ⟨s, hs⟩ := (bijective_coevaluation_comp_whiskerRight p x).2 η
  simp only at hv hs
  have h₁ : s ≫ v = 𝟙 x := (bijective_coevaluation_comp_whiskerRight p x).1 (by
    simp only [comp_whiskerRight, reassoc_of% hs, hv, id_whiskerRight, Category.comp_id])
  have h₂ : v ≫ s = 𝟙 x := h.1 (by
    simp only [comp_whiskerRight, reassoc_of% hv, hs, id_whiskerRight, Category.comp_id])
  obtain ⟨q, hq⟩ := exists_exactPairing_coevaluation p ⟨s, v, h₁, h₂⟩
  exact ⟨q, hq.trans hs⟩

end Algebra

section Levels

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (h : InducedComparisons A) {T : hoCat (A.obj (2 : ℕ))} {U : hoCat (A.obj (1 : ℕ))}
  (υ : U ≅ 𝟙_ (hoCat (A.obj (1 : ℕ))))

/-- **Bending arrows are coevaluations**, when some coevaluation has the same ends. -/
theorem isBendingArrow_iff_exists_exactPairing (hA : IsSymmetricMonoidal A)
    (p : ExactPairing ((partFunctor A 0).obj T) ((partFunctor A 1).obj T))
    (c : U ⟶ (foldFunctor A).obj T) :
    IsBendingArrow A c ↔ ∃ q : ExactPairing ((partFunctor A 0).obj T) ((partFunctor A 1).obj T),
      q.coevaluation' = υ.inv ≫ c ≫ h.tensorIso.inv.app T := by
  have : ((partFunctor A 0).prod' (partFunctor A 1)).IsEquivalence :=
    HigherCat.Bridge.isEquivalence_segalPair hA
  let τ := h.tensorIso.app T
  let c' : 𝟙_ _ ⟶ (partFunctor A 0).obj T ⊗ (partFunctor A 1).obj T := υ.inv ≫ c ≫ τ.inv
  have hc' : ∀ (Φ : T ⟶ T), (partFunctor A 1).map Φ = 𝟙 _ →
      υ.hom ≫ (c' ≫ (partFunctor A 0).map Φ ▷ (partFunctor A 1).obj T) ≫ τ.hom =
        c ≫ (foldFunctor A).map Φ := fun Φ hΦ ↦ by
    have n : ((partFunctor A 0).map Φ ⊗ₘ (partFunctor A 1).map Φ) ≫ τ.hom =
        τ.hom ≫ (foldFunctor A).map Φ := h.tensorIso.hom.naturality Φ
    rw [hΦ, tensorHom_id] at n
    simp only [c', Category.assoc, n, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  refine ⟨fun hc ↦ exists_exactPairing_coevaluation_of_bijective p c'
    ((Function.bijective_iff_existsUnique _).2 fun g ↦ ?_), fun ⟨q, hq⟩ g ↦ ?_⟩
  · obtain ⟨Φ, ⟨h₁, hΦ⟩, huniq⟩ := hc (υ.hom ≫ g ≫ τ.hom)
    refine ⟨(partFunctor A 0).map Φ, ?_, fun v hv ↦ ?_⟩
    · rwa [← hc' Φ h₁, cancel_epi, cancel_mono] at hΦ
    · have hmap := ((partFunctor A 0).prod' (partFunctor A 1)).map_preimage (X := T) (Y := T)
        (Prod.mkHom v (𝟙 _))
      have h₀ := congrArg Prod.fst hmap
      have h₁' := congrArg Prod.snd hmap
      refine h₀.symm.trans (congrArg (partFunctor A 0).map (huniq _ ⟨h₁', ?_⟩))
      rw [← hc' _ h₁']
      exact congrArg (fun w ↦ υ.hom ≫ w ≫ τ.hom)
        ((congrArg (fun t ↦ c' ≫ t ▷ _) h₀).trans hv)
  · obtain ⟨v, hv, huniq⟩ := (Function.bijective_iff_existsUnique _).1
      (bijective_coevaluation_comp_whiskerRight q _) (υ.inv ≫ g ≫ τ.inv)
    have hv' : c' ≫ v ▷ (partFunctor A 1).obj T = υ.inv ≫ g ≫ τ.inv := by
      simp only [hq] at hv
      exact hv
    have hmap := ((partFunctor A 0).prod' (partFunctor A 1)).map_preimage (X := T) (Y := T)
      (Prod.mkHom v (𝟙 _))
    have h₀ := congrArg Prod.fst hmap
    have h₁ := congrArg Prod.snd hmap
    refine ⟨_, ⟨h₁, ?_⟩, fun Φ ⟨hΦ₁, hΦ⟩ ↦ ?_⟩
    · refine (hc' _ h₁).symm.trans ((congrArg (fun w ↦ υ.hom ≫ w ≫ τ.hom)
        ((congrArg (fun t ↦ c' ≫ t ▷ _) h₀).trans hv')).trans ?_)
      simp
    · refine ((partFunctor A 0).prod' (partFunctor A 1)).map_injective
        ((Prod.ext ?_ hΦ₁).trans hmap.symm)
      refine huniq _ ?_
      simp only [hq]
      rw [← hΦ, ← hc' Φ hΦ₁]
      simp [c', τ]

end Levels

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}

/-- Adjoint morphisms between isomorphic objects. -/
theorem AdjHom.of_iso {A B A' B' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} {f : A ⟶ B}
    {g : B ⟶ A} (h : AdjHom (hasCompleteCells hC (1 : ℕ)) f g) (a : A' ≅ A) (b : B ≅ B')
    {f' : A' ⟶ B'} {g' : B' ⟶ A'} (hf : a.hom ≫ f ≫ b.hom = f')
    (hg : b.inv ≫ g ≫ a.inv = g') : AdjHom (hasCompleteCells hC (1 : ℕ)) f' g' := by
  subst hf hg
  simpa using ((adjHom_inv _ a.hom).comp h).comp (adjHom_inv _ b.hom)

variable (hC)

/-- **Pairings and caps.**  An object has an evaluation with a coevaluation as right adjoint
exactly when it has a dual and is the first part of a universal arrow with a bending one as right
adjoint. -/
theorem exists_exactPairing_adjHom_iff [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : InducedComparisons (C ⋙ truncation 1 1))
    (x : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) :
    (∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing y x)
        (q : ExactPairing x y),
      AdjHom (hasCompleteCells hC (1 : ℕ)) p.evaluation' q.coevaluation') ↔
    Nonempty (HasRightDual x) ∧ ∃ (T : hoCat ((C ⋙ truncation 1 1).obj (2 : ℕ)))
      (U : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))
      (e : (foldFunctor (C ⋙ truncation 1 1)).obj T ⟶ U)
      (c : U ⟶ (foldFunctor (C ⋙ truncation 1 1)).obj T),
      Nonempty ((partFunctor (C ⋙ truncation 1 1) 0).obj T ≅ x) ∧ Nonempty (U ≅ 𝟙_ _) ∧
        IsUniversalArrow (C ⋙ truncation 1 1) e ∧ IsBendingArrow (C ⋙ truncation 1 1) c ∧
        AdjHom (hasCompleteCells hC (1 : ℕ)) e c := by
  let A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) := C ⋙ truncation 1 1
  have hA : IsSymmetricMonoidal A := h.isSymmetricMonoidal
  constructor
  · rintro ⟨y, p, q, hadj⟩
    refine ⟨⟨{ rightDual := y, exact := q }⟩, ?_⟩
    have : ((partFunctor A 0).prod' (partFunctor A 1)).IsEquivalence :=
      HigherCat.Bridge.isEquivalence_segalPair hA
    obtain ⟨T, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
      (F := (partFunctor A 0).prod' (partFunctor A 1)) (x, y)
    let i₀ : (partFunctor A 0).obj T ≅ x := (CategoryTheory.Prod.fst _ _).mapIso i
    let i₁ : (partFunctor A 1).obj T ≅ y := (CategoryTheory.Prod.snd _ _).mapIso i
    let τ := h.tensorIso.app T
    obtain ⟨p', hp'⟩ := CobordismLow.DimensionOne.exists_exactPairing_congr p i₀ i₁
    let q' : ExactPairing ((partFunctor A 0).obj T) ((partFunctor A 1).obj T) :=
      @exactPairingCongr _ _ _ _ _ _ _ q i₀ i₁
    have hq' : q'.coevaluation' = q.coevaluation' ≫ (i₀.inv ⊗ₘ i₁.inv) := by
      rw [tensorHom_def']
      exact Category.assoc _ _ _
    refine ⟨T, 𝟙_ _, τ.inv ≫ p'.evaluation', q'.coevaluation' ≫ τ.hom, ⟨i₀⟩, ⟨Iso.refl _⟩,
      isUniversalArrow_of_exactPairing h (Iso.refl _) hA p' (by simp [τ]),
      (isBendingArrow_iff_exists_exactPairing h (Iso.refl _) hA q' _).2
        ⟨q', by simp [τ]; exact (Category.comp_id _).symm⟩, ?_⟩
    refine AdjHom.of_iso (hC := hC) hadj (τ.symm ≪≫ (i₀ ⊗ᵢ i₁)) (Iso.refl _) ?_ ?_
    · simp [hp', τ]
    · simp [hq', τ]
  · rintro ⟨⟨d⟩, T, U, e, c, ⟨j⟩, ⟨υ⟩, he, hc, hadj⟩
    have hd₀ : Nonempty (HasRightDual ((partFunctor A 0).obj T)) :=
      ⟨{ rightDual := d.rightDual, exact := @exactPairingCongrLeft _ _ _ _ _ _ d.exact j }⟩
    obtain ⟨p, hp⟩ := he.exists_exactPairing h υ hA hd₀
    obtain ⟨q, hq⟩ := (isBendingArrow_iff_exists_exactPairing h υ hA
      (@BraidedCategory.exactPairing_swap _ _ _ _ _ _ p) c).1 hc
    let τ := h.tensorIso.app T
    obtain ⟨p', hp'⟩ := CobordismLow.DimensionOne.exists_exactPairing_congr p j.symm (Iso.refl _)
    let q' : ExactPairing x ((partFunctor A 1).obj T) := @exactPairingCongrLeft _ _ _ _ _ _ q j.symm
    have hq' : q'.coevaluation' = q.coevaluation' ≫ j.hom ▷ (partFunctor A 1).obj T := rfl
    refine ⟨_, p', q', AdjHom.of_iso (hC := hC) hadj (whiskerRightIso j.symm _ ≪≫ τ) υ ?_ ?_⟩
    · simp [hp', hp, τ]
    · simp [hq', hq, τ]
      rfl

/-- **Half dualizability through exact pairings**: an evaluation has a coevaluation as right
adjoint. -/
theorem isHalfDualizable_iff_exactPairing (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))
        (p : ExactPairing y
          (hoCat.mk (X := (C ⋙ truncation 1 1).obj (1 : ℕ)) (toTruncObj (C.obj (1 : ℕ)) x)))
        (q : ExactPairing
          (hoCat.mk (X := (C ⋙ truncation 1 1).obj (1 : ℕ)) (toTruncObj (C.obj (1 : ℕ)) x)) y),
        IsRightAdjointHom (C.obj (1 : ℕ)) p.evaluation' q.coevaluation' := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  refine (isHalfDualizable_iff_coevaluation hC x).trans ⟨?_, ?_⟩
  · rintro ⟨y, p, q, hf⟩
    exact ⟨y, @BraidedCategory.exactPairing_swap _ _ _ _ _ _ p, q, hf⟩
  · rintro ⟨y, p, q, hf⟩
    refine ⟨y, @BraidedCategory.exactPairing_swap _ _ _ _ _ _ p, q, ?_⟩
    refine Eq.mp (congrArg (fun t => IsRightAdjointHom (C.obj (1 : ℕ)) t q.coevaluation') ?_) hf
    show p.evaluation' = (β_ _ _).hom ≫ (β_ _ _).hom ≫ p.evaluation'
    rw [SymmetricCategory.symmetry_assoc]

end CobordismProgram.Noncompact
