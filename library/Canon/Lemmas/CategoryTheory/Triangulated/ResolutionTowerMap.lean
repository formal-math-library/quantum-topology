import Canon.Lemmas.CategoryTheory.Triangulated.ResolutionTower

/-!
# Maps of resolution towers

A map of complexes over a map of the resolved objects gives a map of resolution towers, when
maps out of translates of the terms of the source are detected on values and lift along maps
that split on values, as they do for free objects. The map is not unique.

## Main results

* `CategoryTheory.Pretriangulated.ResolutionTower.exists_map`
-/

universe w v v' u u'

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Pretriangulated.ResolutionTower

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  {J : Type w} {E : J → Type u'} [∀ j, Category.{v'} (E j)] [∀ j, Preadditive (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j, HasShift (E j) ℤ]
  [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive] [∀ j, Pretriangulated (E j)]
  {G : ∀ j, S ⥤ E j} [∀ j, (G j).CommShift ℤ] [∀ j, (G j).IsTriangulated]
  {x x' : S} {P P' : ℕ → S} {d : ∀ n, P (n + 1) ⟶ P n} {d' : ∀ n, P' (n + 1) ⟶ P' n}
  {e : P 0 ⟶ x} {e' : P' 0 ⟶ x'}
  (R : ResolutionTower G P x d e) (R' : ResolutionTower G P' x' d' e')

/-- On values a stage embeds into the product of the resolved object and the last term. -/
theorem eq_zero_of_comp_p_of_comp_γ {j : J} {Y : E j} {s : ℕ} (a : Y ⟶ (G j).obj (R.U s))
    (hp : a ≫ (G j).map (R.p s) = 0) (hγ : a ≫ (G j).map (R.γ s) = 0) : a = 0 := by
  rcases s with _ | s
  · have := R.isIso_p_zero
    exact (cancel_mono ((G j).map (R.p 0))).1 (hp.trans zero_comp.symm)
  · obtain ⟨b, rfl⟩ : ∃ b, a = b ≫ (G j).map (R.m s) :=
      Triangle.coyoneda_exact₂ _ ((G j).map_distinguished _ (R.triangle_mem s)) a hp
    obtain ⟨t, ht, hm⟩ := R.exists_section j
    have h : b ≫ (G j).map (R.γ s) = 0 := by
      rwa [Category.assoc, ← Functor.map_comp, R.m_γ] at hγ
    rw [hm, reassoc_of% h, zero_comp]

variable (hzero : ∀ n (k : ℤ) (M : S) (f : (P n)⟦k⟧ ⟶ M), (∀ j, (G j).map f = 0) → f = 0)
  (hlift : ∀ n (k : ℤ) {A B : S} (f : A ⟶ B), IsSplitEpiOnValues G f →
    ∀ b : (P n)⟦k⟧ ⟶ B, ∃ a, a ≫ f = b)
  (g : x ⟶ x') (φ : ∀ n, P n ⟶ P' n) (hd : ∀ n, d n ≫ φ n = φ (n + 1) ≫ d' n)
  (he : e ≫ g = φ 0 ≫ e')
include hzero hlift hd he

/-- **Maps of resolutions give maps of towers.** -/
theorem exists_map : ∃ f : ∀ s, R.U s ⟶ R'.U s,
    (∀ s, R.m s ≫ f (s + 1) = f s ≫ R'.m s) ∧
    (∀ s, f s ≫ R'.p s = R.p s ≫ (φ s)⟦(s : ℤ)⟧' ⟦(1 : ℤ)⟧' ) ∧
    (∀ s, R.q s ≫ (f s)⟦(1 : ℤ)⟧' =
      (φ (s + 1))⟦((s + 1 : ℕ) : ℤ)⟧' ⟦(1 : ℤ)⟧' ≫ R'.q s) ∧
    ∀ s, f s ≫ R'.γ s = R.γ s ≫ g⟦(1 : ℤ)⟧' := by
  let Φ : ∀ s : ℕ, (P s)⟦(s : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ (P' s)⟦(s : ℤ)⟧⟦(1 : ℤ)⟧ :=
    fun s => (φ s)⟦(s : ℤ)⟧' ⟦(1 : ℤ)⟧'
  let Stage (s : ℕ) := { f : R.U s ⟶ R'.U s //
    f ≫ R'.p s = R.p s ≫ Φ s ∧ f ≫ R'.γ s = R.γ s ≫ g⟦(1 : ℤ)⟧' }
  -- the connecting maps commute with any stage map
  have hq : ∀ s (f : Stage s), R.q s ≫ f.1⟦(1 : ℤ)⟧' = Φ (s + 1) ≫ R'.q s := by
    intro s f
    obtain ⟨D, hD⟩ := (shiftFunctor S (1 : ℤ)).map_surjective
      (R.q s ≫ f.1⟦(1 : ℤ)⟧' - Φ (s + 1) ≫ R'.q s)
    suffices h : D = 0 by rwa [h, Functor.map_zero, eq_comm, sub_eq_zero] at hD
    refine hzero _ _ _ _ fun j => R'.eq_zero_of_comp_p_of_comp_γ _ ?_ ?_
    · rw [← Functor.map_comp, show D ≫ R'.p s = 0 from ?_, Functor.map_zero]
      refine (shiftFunctor S (1 : ℤ)).map_injective ?_
      rw [Functor.map_comp, hD, Functor.map_zero, Preadditive.sub_comp, Category.assoc,
        Category.assoc, R'.q_p, ← Functor.map_comp, f.2.1, Functor.map_comp,
        reassoc_of% R.q_p s, sub_eq_zero, Preadditive.comp_neg, Preadditive.neg_comp,
        neg_inj, ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (fun t => t⟦(1 : ℤ)⟧' ) ?_
      rw [shiftedD, shiftedD, ← Functor.map_comp_assoc, ← hd, Functor.map_comp_assoc,
        Category.assoc]
      exact congrArg (_ ≫ ·) ((shiftFunctorAdd' S (s : ℤ) 1 ((s + 1 : ℕ) : ℤ)
        (Nat.cast_succ s).symm).hom.naturality (φ s)).symm
    · rw [← Functor.map_comp, show D ≫ R'.γ s = 0 from ?_, Functor.map_zero]
      refine (shiftFunctor S (1 : ℤ)).map_injective ?_
      have h₁ : ∀ {x : S} {P : ℕ → S} {d : ∀ n, P (n + 1) ⟶ P n} {e : P 0 ⟶ x}
          (T : ResolutionTower G P x d e), T.q s ≫ (T.γ s)⟦(1 : ℤ)⟧' = 0 := fun T => by
        have h₀ : T.q s ≫ (T.m s)⟦(1 : ℤ)⟧' = 0 :=
          comp_distTriang_mor_zero₃₁ _ (T.triangle_mem s)
        rw [← T.m_γ, Functor.map_comp, reassoc_of% h₀, zero_comp]
      rw [Functor.map_comp, hD, Functor.map_zero, Preadditive.sub_comp, Category.assoc,
        Category.assoc, h₁ R', ← Functor.map_comp, f.2.2, Functor.map_comp,
        reassoc_of% h₁ R, zero_comp, comp_zero, sub_zero]
  have hstep : ∀ s (f : Stage s), ∃ f' : Stage (s + 1), R.m s ≫ f'.1 = f.1 ≫ R'.m s := by
    intro s f
    obtain ⟨b, hm, hp⟩ : ∃ b : R.U (s + 1) ⟶ R'.U (s + 1),
        R.m s ≫ b = f.1 ≫ R'.m s ∧ R.p (s + 1) ≫ Φ (s + 1) = b ≫ R'.p (s + 1) :=
      complete_distinguished_triangle_morphism₂ _ _ (R.triangle_mem s) (R'.triangle_mem s)
        f.1 (Φ (s + 1)) (hq s f)
    obtain ⟨c, hc⟩ : ∃ c, b ≫ R'.γ (s + 1) - R.γ (s + 1) ≫ g⟦(1 : ℤ)⟧' = R.p (s + 1) ≫ c :=
      Triangle.yoneda_exact₂ _ (R.triangle_mem s) _ (by
        change R.m s ≫ _ = 0
        rw [Preadditive.comp_sub, reassoc_of% hm, R'.m_γ, reassoc_of% R.m_γ s, f.2.2, sub_self])
    obtain ⟨a, ha⟩ : ∃ a, a ≫ R'.γ s = c := by
      let i := (shiftFunctorAdd' S ((s + 1 : ℕ) : ℤ) 1 (((s + 1 : ℕ) : ℤ) + 1) rfl).app (P (s + 1))
      have hγ : IsSplitEpiOnValues G (R'.γ s) := fun j Y y => by
        obtain ⟨t, ht, -⟩ := R'.exists_section j
        exact ⟨y ≫ t s, by rw [Category.assoc, ht, Category.comp_id]⟩
      obtain ⟨a, ha⟩ := hlift _ _ _ hγ (i.hom ≫ c)
      exact ⟨i.inv ≫ a, by rw [Category.assoc, ha, Iso.inv_hom_id_assoc]⟩
    have h₁₂ : R.m s ≫ R.p (s + 1) = 0 := comp_distTriang_mor_zero₁₂ _ (R.triangle_mem s)
    have h₁₂' : R'.m s ≫ R'.p (s + 1) = 0 := comp_distTriang_mor_zero₁₂ _ (R'.triangle_mem s)
    refine ⟨⟨b - R.p (s + 1) ≫ a ≫ R'.m s, ?_, ?_⟩, ?_⟩
    · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, h₁₂', comp_zero, comp_zero,
        sub_zero, hp]
    · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, R'.m_γ, ha, ← hc, sub_sub_cancel]
    · rw [Preadditive.comp_sub, reassoc_of% h₁₂, zero_comp, sub_zero, hm]
  choose next hnext using hstep
  have h₀ : ∃ f : R.U 0 ⟶ R'.U 0, f ≫ R'.p 0 = R.p 0 ≫ Φ 0 ∧
      f ≫ R'.γ 0 = R.γ 0 ≫ g⟦(1 : ℤ)⟧' := by
    have := R'.isIso_p_zero
    refine ⟨R.p 0 ≫ Φ 0 ≫ inv (R'.p 0), by simp, ?_⟩
    rw [R'.γ_zero, R.γ_zero, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc,
      Category.assoc]
    refine congrArg (R.p 0 ≫ ·) ?_
    rw [Preadditive.comp_neg, Preadditive.neg_comp, ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun t => -(t⟦(1 : ℤ)⟧' )) ?_
    rw [Category.assoc, he, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ e')
      ((shiftFunctorZero' S ((0 : ℕ) : ℤ) Nat.cast_zero).hom.naturality (φ 0))
  let f : ∀ s, Stage s :=
    fun s => Nat.rec (motive := Stage) ⟨h₀.choose, h₀.choose_spec⟩ next s
  exact ⟨fun s => (f s).1, fun s => hnext s (f s), fun s => (f s).2.1, fun s => hq s (f s),
    fun s => (f s).2.2⟩

end CategoryTheory.Pretriangulated.ResolutionTower

end
