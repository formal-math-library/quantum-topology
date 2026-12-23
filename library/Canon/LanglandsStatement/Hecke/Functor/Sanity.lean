import Canon.LanglandsStatement.Hecke.Functor

/-!
# Tests of Hecke functors

The transformation of a Hecke functor starts at the pair `(h^*F, r^*M)` and ends at the pullback of
the value along `h'`; so sheaves with a different pullback are not the values with the same
transformation, and a transformation out of another tuple is not that of a Hecke functor.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite ClassicalLanglands DerivedGeometry SSet InfinityCat

namespace LanglandsStatement.HeckeFunctorSanity

section Prism

variable {K E : SSet.{u}} {a b c : K ⊗ Δ[1] ⟶ E}

/-- The first and the second face of a prism start at the same vertex. -/
theorem ι₀_δ : ι₀ ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) = ι₀ ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, SSet.const_comp]
    congr 1

/-- The zeroth and the first face of a prism end at the same vertex. -/
theorem ι₁_δ : ι₁ ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) = ι₁ ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, SSet.const_comp]
    congr 1

/-- A composite goes from the start of the first to the end of the second. -/
theorem composite_ι (h : IsCompositeTransformation a b c) :
    ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := h
  exact ⟨by rw [← Category.assoc, ι₀_δ, Category.assoc],
    by rw [← Category.assoc, ι₁_δ, Category.assoc]⟩

end Prism

variable {k : CommRingCat.{u}} [Algebra ℚ k] {X G : Over (Spec k)} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] {L : StackLine (bunStack X G)}
  {H : ClassicalPrestack k} {ρ : StackLine H}
  {r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory} {T : ClassicalPrestack k}
  {g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory}
  {φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι))}
  {K : SSet.{u + 1}} {M : K ⟶ halfTwisted ρ} {F N : K ⟶ halfTwistedProd L T}
  {x : K ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})}
  {pr : Fin 2 → (K ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1}))}
  {u : K ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})}

/-- The transformation starts at the pair of `h^*F` and `r^*M`. -/
theorem ι₀_transform (h : IsHeckeTransform L ρ r g φ M F N x pr u) : ι₀ ≫ u = x := by
  obtain ⟨_, _, _, _, P, t, γ, η, ht, -, -, -, -, hu⟩ := h
  exact (composite_ι hu).1.trans ht.2.1.ι₀_eq

/-- It ends at the pullback of the value along `h'`. -/
theorem ι₁_transform (h : IsHeckeTransform L ρ r g φ M F N x pr u) :
    ι₁ ≫ u = (N ≫ heckePullback L ρ r g φ) ≫ (heckeTwisted L ρ r g).ι ≫
      (Prestack.QCoh (heckeGerbe L ρ r g).deRham).ι := by
  obtain ⟨_, _, _, _, P, t, γ, η, -, -, hγ, -, hη, hu⟩ := h
  have h₁ := (composite_ι hη).2
  rw [← Category.assoc ι₁ γ, hγ] at h₁
  rw [(composite_ι hu).2, ← Category.assoc, h₁]

/-- With the same transformation no sheaves with another pullback are the values. -/
theorem not_isHeckeTransform_of_ne (h : IsHeckeTransform L ρ r g φ M F N x pr u)
    (N' : K ⟶ halfTwistedProd L T)
    (hne : N' ≫ heckePullback L ρ r g φ ≠ N ≫ heckePullback L ρ r g φ) :
    ¬ IsHeckeTransform L ρ r g φ M F N' x pr u := fun h' => by
  refine hne ?_
  have e := (ι₁_transform h').symm.trans (ι₁_transform h)
  exact (cancel_mono (heckeTwisted L ρ r g).ι).1 ((cancel_mono
    (Prestack.QCoh (heckeGerbe L ρ r g).deRham).ι).1 (by simpa only [Category.assoc] using e))

/-- The projections of the pair end at `h^*F` and at `r^*M`. -/
theorem projections (h : IsHeckeTransform L ρ r g φ M F N x pr u) :
    ι₁ ≫ pr 0 = (F ≫ (halfTwistedProd L T).ι ≫
        ClassicalPrestack.dmodPullback (heckeGerbeSource L ρ r g)) ≫
          (Prestack.QCoh (heckeGerbe L ρ r g).deRham).ι ∧
      ι₁ ≫ pr 1 = (M ≫ (halfTwisted ρ).ι ≫
        ClassicalPrestack.dmodPullback (heckeGerbeLocal L ρ r g)) ≫
          (Prestack.QCoh (heckeGerbe L ρ r g).deRham).ι := by
  obtain ⟨_, _, _, _, P, t, γ, η, ht, -⟩ := h
  exact ⟨ht.1.ι₁_proj 0, ht.1.ι₁_proj 1⟩

/-- The transformation starts over two points, one for the sheaf and one for the kernel. -/
theorem tuple_over_two (h : IsHeckeTransform L ρ r g φ M F N x pr u) :
    x ≫ Prestack.qcohProj (heckeGerbe L ρ r g).deRham = SSet.const (NFin.pt 2) := by
  obtain ⟨_, _, _, _, P, t, γ, η, ht, -⟩ := h
  exact ht.1.over

end LanglandsStatement.HeckeFunctorSanity

end
