import Canon.Lemmas.CategoryTheory.Abelian.NoetherianSigma
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.StatementNotions.EtaleCohomology.DirectImageExt

/-!
# Objects without higher direct images

Let `L ⊣ F` be an adjunction of abelian categories, such as inverse and direct image. The objects
without higher direct images are stable under quotients by each other, so that they can be used to
compute the derived direct image.
-/

universe w

open CategoryTheory Limits Abelian

namespace StatementNotions.EtaleCohomology

variable {C D : Type*} [Category* C] [Category* D] [Abelian D] {L : C ⥤ D} {F : D ⥤ C} [HasExt D]
  {G : ObjectProperty C} {d : ℕ}

/-- A direct summand of an object without higher direct images has none. -/
theorem IsPushAcyclic.of_retract {M N : D} (h : IsPushAcyclic L G d M) (r : Retract N M) :
    IsPushAcyclic L G d N := fun T hT n x ↦ by
  obtain ⟨T', p, hT', hp, h⟩ := h T hT n (x.comp (Ext.mk₀ r.i) (add_zero _))
  refine ⟨T', p, hT', hp, ?_⟩
  have := congrArg (fun y ↦ Ext.comp y (Ext.mk₀ r.r) (add_zero _)) h
  simpa using this

/-- An extension of objects without higher direct images has none. -/
theorem IsPushAcyclic.of_exact {S : ShortComplex D} (hS : S.ShortExact)
    (h₁ : IsPushAcyclic L G d S.X₁) (h₃ : IsPushAcyclic L G d S.X₃) : IsPushAcyclic L G d S.X₂ :=
  fun T hT n x ↦ by
    obtain ⟨T', p, hT', hp, h⟩ := h₃ T hT n (x.comp (Ext.mk₀ S.g) (add_zero _))
    rw [← Ext.comp_assoc_of_third_deg_zero] at h
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₂ _ hS _ h
    obtain ⟨T'', q, hT'', hq, h'⟩ := h₁ T' hT' n y
    refine ⟨T'', q ≫ p, hT'', epi_comp _ _, ?_⟩
    rw [L.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, ← hy,
      ← Ext.comp_assoc_of_third_deg_zero, h', Ext.zero_comp]

/-- The quotient of an object without higher direct images by another one has none. -/
theorem IsPushAcyclic.quotient {S : ShortComplex D} (hS : S.ShortExact)
    (h₁ : IsPushAcyclic L G d S.X₁) (h₂ : IsPushAcyclic L G d S.X₂) : IsPushAcyclic L G d S.X₃ :=
  fun T hT n x ↦ by
    obtain ⟨T', p, hT', hp, h⟩ := h₁ T hT (n + 1) (x.comp hS.extClass (by lia))
    rw [← Ext.comp_assoc (a₁₂ := n + d + 1) _ _ _ (zero_add _) (by lia) (by lia)] at h
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS _ _ h
    obtain ⟨T'', q, hT'', hq, h'⟩ := h₂ T' hT' n y
    refine ⟨T'', q ≫ p, hT'', epi_comp _ _, ?_⟩
    rw [L.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, ← hy,
      ← Ext.comp_assoc_of_third_deg_zero, h', Ext.zero_comp]

/-- If the objects `L T` are noetherian, coproducts of objects without higher direct images have
none. -/
theorem IsPushAcyclic.sigma [IsGrothendieckAbelian.{w} D]
    (h : (isNoetherianObject (C := D)).IsSeparating) (hL : ∀ T, G T → IsNoetherianObject (L.obj T))
    {J : Type w} {Y : J → D} (hY : ∀ j, IsPushAcyclic L G d (Y j)) : IsPushAcyclic L G d (∐ Y) := by
  classical
  have key (s : Finset J) : ∀ T, G T → ∀ (n : ℕ) (x : Ext (L.obj T) (∐ Y) (n + d + 1)),
      ∃ (T' : C) (p : T' ⟶ T), G T' ∧ Epi p ∧ (Ext.mk₀ (L.map p)).comp
        (x.comp (Ext.mk₀ (∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i)) (add_zero _)) (zero_add _) = 0 := by
    induction s using Finset.induction with
    | empty => exact fun T hT n x ↦ ⟨T, 𝟙 T, hT, inferInstance, by simp⟩
    | insert i s hi ih =>
      intro T hT n x
      obtain ⟨T', p, hT', hp, h₁⟩ := hY i T hT n (x.comp (Ext.mk₀ (Sigma.π Y i)) (add_zero _))
      obtain ⟨T'', q, hT'', hq, h₂⟩ := ih T' hT' n ((Ext.mk₀ (L.map p)).comp x (zero_add _))
      refine ⟨T'', q ≫ p, hT'', epi_comp _ _, ?_⟩
      have h₃ := congrArg (fun y ↦ Ext.comp y (Ext.mk₀ (Sigma.ι Y i)) (add_zero _)) h₁
      rw [Ext.comp_assoc_of_third_deg_zero] at h₂
      simp only [Ext.zero_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀] at h₃
      rw [L.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, Finset.sum_insert hi,
        Ext.mk₀_add, Ext.comp_add, Ext.comp_add, h₃, zero_add, h₂]
  intro T hT n x
  have := hL T hT
  obtain ⟨s, hs⟩ := exists_finset_comp_sum_eq Y h x
  rw [← hs]
  exact key s T hT n x

/-- The objects without higher direct images compute the derived direct image. -/
theorem isAcyclicClass_isPushAcyclic (adj : L ⊣ F) (hG : G.IsSeparating) :
    F.IsAcyclicClass (IsPushAcyclic L G 0) where
  of_isZero h := have := h.injective; .of_injective _
  of_injective X _ := .of_injective X
  of_iso e h := h.of_iso e
  biprod h₁ h₂ := h₁.of_exact (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact h₂
  epi_map hS h := h.epi_map adj hG hS
  of_shortExact hS h₁ h₂ := h₁.quotient hS h₂

end StatementNotions.EtaleCohomology
