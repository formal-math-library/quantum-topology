import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarTransfer

/-!
# Scalars on conjugate 1-morphisms

Surjective action of scalars on a 1-morphism and detection of the identity on another pass to
their conjugates by equivalences: the scalars slide along the equivalence in the middle, the
two outer equivalences need not agree.

## Main results

* `CategoryTheory.Bicategory.exists_scalars_of_conj`
-/

universe t w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c a₀ b₀ c₀ : B} {M : Type t}

/-- Conjugation by equivalences keeps the surjective action of scalars on the one 1-morphism and
the detection of the identity on the other. -/
theorem exists_scalars_of_conj {p : a ⟶ a₀} {p' : a₀ ⟶ a} (i : 𝟙 a ≅ p ≫ p')
    (j : p' ≫ p ≅ 𝟙 a₀) {q : b ⟶ b₀} {q' : b₀ ⟶ b} (k : 𝟙 b ≅ q ≫ q') (l : q' ≫ q ≅ 𝟙 b₀)
    {o : c ⟶ c₀} {o' : c₀ ⟶ c} (i₂ : 𝟙 c ≅ o ≫ o') (j₂ : o' ≫ o ≅ 𝟙 c₀)
    {f₀ : a₀ ⟶ b₀} {g₀ : b₀ ⟶ c₀} {f : a ⟶ b} {g : b ⟶ c} (e : f ≅ p ≫ f₀ ≫ q')
    (e' : g ≅ q ≫ g₀ ≫ o') (r : M → (𝟙 b₀ ⟶ 𝟙 b₀))
    (hf : Function.Surjective fun m => idEndActRight (r m) (𝟙 f₀))
    (hg : ∀ m, idEndAct (r m) (𝟙 g₀) = 𝟙 g₀ → r m = 𝟙 _) :
    ∃ r' : M → (𝟙 b ⟶ 𝟙 b), (Function.Surjective fun m => idEndActRight (r' m) (𝟙 f)) ∧
      ∀ m, idEndAct (r' m) (𝟙 g) = 𝟙 g → r' m = 𝟙 _ := by
  have slide : ∀ s : 𝟙 b₀ ⟶ 𝟙 b₀, ∃ s' : 𝟙 b ⟶ 𝟙 b, Slides q s' s ∧ Slides q' s s' := by
    intro s
    obtain ⟨s', hs'⟩ := (idEndAct_bijective k l).2 (idEndActRight s (𝟙 q))
    obtain ⟨t, ht⟩ := (idEndActRight_bijective l.symm k.symm).2 (idEndAct s (𝟙 q'))
    have h := Slides.of_iso k.symm (Slides.comp (f := q) hs' (ht.symm : Slides q' s t))
    have e₁ : s' = t := (idEndAct_id_id s').symm.trans (h.trans (idEndActRight_id_id t))
    exact ⟨s', hs', e₁ ▸ ht.symm⟩
  choose σ hσ hσ' using slide
  refine ⟨fun m => σ (r m), fun χ => ?_, fun m hm => ?_⟩
  · obtain ⟨χ₁, hχ₁⟩ := (precompEquivalenceOfIso i j b).fullyFaithfulFunctor.homEquiv
      (X := f₀ ≫ q') (Y := f₀ ≫ q') |>.surjective (e.inv ≫ χ ≫ e.hom)
    obtain ⟨χ₀, hχ₀⟩ := (postcompEquivalenceOfIso l.symm k.symm a₀).fullyFaithfulFunctor.homEquiv
      (X := f₀) (Y := f₀) |>.surjective χ₁
    obtain ⟨m, rfl⟩ := hf χ₀
    refine ⟨m, ?_⟩
    change p ◁ χ₁ = e.inv ≫ χ ≫ e.hom at hχ₁
    change idEndActRight (r m) (𝟙 f₀) ▷ q' = _ at hχ₀
    rw [idEndActRight_whiskerRight, hσ' (r m), whiskerLeft_idEndActRight, whiskerLeft_id] at hχ₀
    rw [← hχ₀, whiskerLeft_idEndActRight, whiskerLeft_id] at hχ₁
    have hc := congrArg (fun z => e.hom ≫ z ≫ e.inv) hχ₁
    simp only [idEndActRight_comp, comp_idEndActRight, Category.id_comp, Iso.hom_inv_id] at hc
    exact hc.trans (by simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id])
  · have h₁ := congrArg (fun z => e'.inv ≫ z ≫ e'.hom) hm
    simp only [idEndAct_comp, comp_idEndAct, Category.id_comp, Iso.inv_hom_id] at h₁
    have h₂ : idEndAct (r m) (𝟙 (g₀ ≫ o')) = 𝟙 (g₀ ≫ o') := by
      refine ((precompEquivalenceOfIso k l c).fullyFaithfulFunctor.homEquiv
        (X := g₀ ≫ o') (Y := g₀ ≫ o')).injective ?_
      show q ◁ idEndAct (r m) (𝟙 (g₀ ≫ o')) = q ◁ 𝟙 (g₀ ≫ o')
      rw [← idEndActRight_whiskerRight, ← (hσ (r m) : idEndAct _ _ = _), idEndAct_whiskerRight,
        id_whiskerRight, whiskerLeft_id]
      exact h₁
    have h₃ : idEndAct (r m) (𝟙 g₀) = 𝟙 g₀ := by
      refine ((postcompEquivalenceOfIso j₂.symm i₂.symm b₀).fullyFaithfulFunctor.homEquiv
        (X := g₀) (Y := g₀)).injective ?_
      show idEndAct (r m) (𝟙 g₀) ▷ o' = 𝟙 g₀ ▷ o'
      rw [idEndAct_whiskerRight, id_whiskerRight]
      exact h₂
    refine (idEndAct_bijective k l).1 ?_
    show idEndAct (σ (r m)) (𝟙 q) = idEndAct (𝟙 _) (𝟙 q)
    rw [hσ (r m), hg m h₃, idEndActRight_id, idEndAct_id]

end CategoryTheory.Bicategory
