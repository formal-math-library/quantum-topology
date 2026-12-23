import Canon.Lemmas.ComplementaryLemmas.ProLeftAdjoint.CommaEquivalence

/-!
# Fully faithful functors and comma objects

Let `i : X ⟶ Y` be a functor of quasicategories that is fully faithful on the homotopy categories
of the maps from all simplicial sets.  For functors `p` and `q` to `X` the arrows from `p` to `q`
are the arrows from `p ≫ i` to `q ≫ i`.

## Main results

* `ComplementaryLemmas.exists_isEquivalenceOver_comma_comp`: the equivalence over the pairs.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open InfinityCat InfinityCat.MapEdge

namespace ComplementaryLemmas

/-- Homotopies of the same class restrict to homotopies of the same class. -/
theorem cls_restrict_eq {K L X : SSet.{u}} (φ : L ⟶ K) {f g : K ⟶ X} {a b : K ⊗ Δ[1] ⟶ X}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = f} {b₁ : ι₁ ≫ b = g}
    (h : cls a a₀ a₁ = cls b b₀ b₁) :
    cls (f := φ ≫ f) (g := φ ≫ g) ((φ ▷ Δ[1]) ≫ a) (by rw [ι₀_comp_assoc, a₀])
        (by rw [ι₁_comp_assoc, a₁]) =
      cls ((φ ▷ Δ[1]) ≫ b) (by rw [ι₀_comp_assoc, b₀]) (by rw [ι₁_comp_assoc, b₁]) :=
  congrArg (hoFunctor.map (eHomWhiskerRight SSet φ X)).toFunctor.map h

/-- Equality of the classes of two homotopies does not depend on how their ends are written. -/
theorem cls_eq_transport {K X : SSet.{u}} {f g f' g' : K ⟶ X} {a b a' b' : K ⊗ Δ[1] ⟶ X}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = f} {b₁ : ι₁ ≫ b = g}
    (h : cls a a₀ a₁ = cls b b₀ b₁) (ha : a = a') (hb : b = b') {a₀' : ι₀ ≫ a' = f'}
    {a₁' : ι₁ ≫ a' = g'} {b₀' : ι₀ ≫ b' = f'} {b₁' : ι₁ ≫ b' = g'} :
    cls a' a₀' a₁' = cls b' b₀' b₁' := by
  subst ha hb a₀ a₁ a₀' a₁'
  exact h

variable {X Y E F : SSet.{u}} [Quasicategory X] [Quasicategory Y] [Quasicategory E]
  [Quasicategory F] {i : X ⟶ Y}

omit [Quasicategory Y] [Quasicategory E] [Quasicategory F] in
/-- A transformation between composites with a fully faithful functor comes from a transformation,
up to homotopy. -/
theorem exists_cls_eq_of_full {K : SSet.{u}} (hi : (hoEHomMap K i).Full) {f g : K ⟶ X}
    (h : K ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f ≫ i) (h₁ : ι₁ ≫ h = g ≫ i) :
    ∃ (t : K ⊗ Δ[1] ⟶ X) (t₀ : ι₀ ≫ t = f) (t₁ : ι₁ ≫ t = g),
      cls (f := f ≫ i) (g := g ≫ i) (t ≫ i) (by rw [← Category.assoc, t₀])
        (by rw [← Category.assoc, t₁]) = cls h h₀ h₁ := by
  obtain ⟨m, hm⟩ := hi.map_surjective
    (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K X)) (mapVertex f))
    (Y := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K X)) (mapVertex g))
    (cls h h₀ h₁)
  obtain ⟨t, t₀, t₁, rfl⟩ := exists_cls_eq m
  exact ⟨t, t₀, t₁, hm⟩

/-- **Arrows and fully faithful functors**: the arrows from `p` to `q` are equivalent, over the
pairs, to the arrows between the composites `p'` and `q'` with a fully faithful functor. -/
theorem exists_isEquivalenceOver_comma_comp
    (hi : ∀ K : SSet.{u}, (hoEHomMap K i).Full ∧ (hoEHomMap K i).Faithful) {p : E ⟶ X}
    {q : F ⟶ X} {p' : E ⟶ Y} {q' : F ⟶ Y} (hp : p ≫ i = p') (hq : q ≫ i = q') :
    ∃ Φ : comma p q ⟶ comma p' q',
      IsEquivalenceOver (comma.toProd p q) (comma.toProd p' q') Φ := by
  subst hp hq
  let π := comma.toProd p q
  let π' := comma.toProd (p ≫ i) (q ≫ i)
  let τ := commaCylinder (𝟙 (comma p q))
  let τ' := commaCylinder (𝟙 (comma (p ≫ i) (q ≫ i)))
  have τ₀ : ι₀ ≫ τ = (π ≫ fst E F) ≫ p := by simp [τ, π, ι₀_commaCylinder]
  have τ₁ : ι₁ ≫ τ = (π ≫ snd E F) ≫ q := by simp [τ, π, ι₁_commaCylinder]
  have τ₀' : ι₀ ≫ τ' = ((π' ≫ fst E F) ≫ p) ≫ i := by simp [τ', π', ι₀_commaCylinder]
  have τ₁' : ι₁ ≫ τ' = ((π' ≫ snd E F) ≫ q) ≫ i := by simp [τ', π', ι₁_commaCylinder]
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_commaCylinder_eq (p := p ≫ i) (q := q ≫ i) π (τ ≫ i)
    (by rw [← Category.assoc, τ₀]; simp) (by rw [← Category.assoc, τ₁]; simp)
  obtain ⟨t, t₀, t₁, ht⟩ := exists_cls_eq_of_full (hi _).1 τ' τ₀' τ₁'
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_commaCylinder_eq (p := p) (q := q) π' t
    (by rw [t₀, Category.assoc]) (by rw [t₁, Category.assoc])
  have hΦτ : (Φ ▷ Δ[1]) ≫ τ' = τ ≫ i := by rw [← commaCylinder_comp, Category.comp_id, hΦc]
  have hΨτ : (Ψ ▷ Δ[1]) ≫ τ = t := by rw [← commaCylinder_comp, Category.comp_id, hΨc]
  have s₀ : ι₀ ≫ commaCylinder (Φ ≫ Ψ) = (π ≫ fst E F) ≫ p := by
    rw [ι₀_commaCylinder]
    simp [reassoc_of% hΨ, reassoc_of% hΦ, π, π']
  have s₁ : ι₁ ≫ commaCylinder (Φ ≫ Ψ) = (π ≫ snd E F) ≫ q := by
    rw [ι₁_commaCylinder]
    simp [reassoc_of% hΨ, reassoc_of% hΦ, π, π']
  refine ⟨Φ, hΦ, Ψ, hΨ, ?_, ?_⟩
  · refine areNaturallyEquivalentOver_comma _ _ (by simp [hΨ, hΦ, π, π']) (hs := τ₀) (ht := τ₁)
      (hs' := s₀) (ht' := s₁) ((hi _).2.map_injective ?_)
    have hs : (Φ ▷ Δ[1]) ≫ t ≫ i = commaCylinder (Φ ≫ Ψ) ≫ i := by
      rw [commaCylinder_comp, hΨc, Category.assoc]
    exact cls_eq_transport (cls_restrict_eq Φ ht.symm) hΦτ hs (a₀' := by rw [← Category.assoc, τ₀])
      (a₁' := by rw [← Category.assoc, τ₁]) (b₀' := by rw [← Category.assoc, s₀])
      (b₁' := by rw [← Category.assoc, s₁])
  · refine areNaturallyEquivalentOver_comma _ _ (by simp [hΨ, hΦ, π, π'])
      (hs' := τ₀') (ht' := τ₁') (hs := ?_) (ht := ?_) (cls_eq_transport ht ?_ rfl)
    · rw [ι₀_commaCylinder]
      simp [reassoc_of% hΨ, reassoc_of% hΦ, π, π']
    · rw [ι₁_commaCylinder]
      simp [reassoc_of% hΨ, reassoc_of% hΦ, π, π']
    · rw [commaCylinder_comp, hΦc, ← Category.assoc, hΨτ]

end ComplementaryLemmas
