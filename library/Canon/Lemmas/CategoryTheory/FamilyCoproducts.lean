import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets

/-!
# Coproducts of tuples from coproducts with one member at a time

Let every object of a class `P` have a coproduct with each member of a family `a`, again in `P`,
the inclusion of the object being in a class of maps `W`.  Adjoining the members one at a time
gives coproducts of tuples of members, and of these with an object of `P`, again in `P`, and the
map between the coproducts induced by an injection of positions is in `W`.

## Main results

* `CategoryTheory.exists_coproduct_tuple`, `CategoryTheory.exists_coproduct_adjoin`;
* `CategoryTheory.property_of_injective`.
-/

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {Λ : Type w} (a : Λ → C) (P : ObjectProperty C)
  (W : MorphismProperty C)
  (hpair : ∀ i b, P b → ∃ (c : C) (m : a i ⟶ c) (n : b ⟶ c), P c ∧ W n ∧
    ∀ {y : C} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hpair in
/-- An object of the class has a coproduct with every tuple of members. -/
theorem exists_coproduct_object_tuple [W.IsMultiplicative] {x : C} (hx : P x) :
    ∀ {n : ℕ} (l : Fin n → Λ), ∃ (c : C) (m : x ⟶ c) (ι : ∀ p, a (l p) ⟶ c), P c ∧ W m ∧
      ∀ {y : C} (g : x ⟶ y) (f : ∀ p, a (l p) ⟶ y),
        ∃! t : c ⟶ y, m ≫ t = g ∧ ∀ p, ι p ≫ t = f p := by
  intro n
  induction n with
  | zero =>
    intro l
    exact ⟨x, 𝟙 x, fun p => p.elim0, hx, W.id_mem x, fun g _ =>
      ⟨g, ⟨Category.id_comp g, fun p => p.elim0⟩,
        fun t ht => (Category.id_comp t).symm.trans ht.1⟩⟩
  | succ n ih =>
    intro l
    obtain ⟨c, m, ι, hc, hm, huniv⟩ := ih fun p => l p.succ
    obtain ⟨c', m', n', hc', hn', huniv'⟩ := hpair (l 0) c hc
    refine ⟨c', m ≫ n', Fin.cases m' fun p => ι p ≫ n', hc', W.comp_mem _ _ hm hn',
      fun g f => ?_⟩
    obtain ⟨t, ⟨htg, htf⟩, htu⟩ := huniv g fun p => f p.succ
    obtain ⟨s, ⟨hs, hst⟩, hsu⟩ := huniv' (f 0) t
    refine ⟨s, ⟨by rw [Category.assoc, hst, htg], Fin.cases hs fun p => ?_⟩,
      fun s' hs' => hsu s' ⟨hs'.2 0, htu _ ⟨(Category.assoc _ _ _).symm.trans hs'.1,
        fun p => (Category.assoc _ _ _).symm.trans (hs'.2 p.succ)⟩⟩⟩
    simp only [Fin.cases_succ, Category.assoc, hst, htf]

include hpair in
/-- Tuples of members have coproducts in the class. -/
theorem exists_coproduct_tuple [W.IsMultiplicative] (hP : ∀ i, P (a i)) {n : ℕ}
    (l : Fin (n + 1) → Λ) : ∃ (b : C) (ι : ∀ p, a (l p) ⟶ b), P b ∧
      ∀ {y : C} (f : ∀ p, a (l p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p := by
  obtain ⟨c, m, ι, hc, -, huniv⟩ :=
    exists_coproduct_object_tuple a P W hpair (hP (l 0)) fun p => l p.succ
  refine ⟨c, Fin.cases m ι, hc, fun f => ?_⟩
  obtain ⟨t, ⟨ht₀, ht⟩, htu⟩ := huniv (f 0) fun p => f p.succ
  exact ⟨t, Fin.cases ht₀ ht, fun t' h => htu t' ⟨h 0, fun p => h p.succ⟩⟩

include hpair in
/-- An object of the class has a coproduct in the class with a coproduct of a tuple. -/
theorem exists_coproduct_adjoin [W.IsMultiplicative] {x : C} (hx : P x) {n : ℕ}
    {l : Fin (n + 1) → Λ} {b : C} {ι : ∀ p, a (l p) ⟶ b}
    (hι : ∀ {y : C} (f : ∀ p, a (l p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p) :
    ∃ (c : C) (m₀ : x ⟶ c) (m₁ : b ⟶ c), P c ∧
      ∀ {y : C} (f₀ : x ⟶ y) (f₁ : b ⟶ y), ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁ := by
  obtain ⟨c, m, κ, hc, -, huniv⟩ := exists_coproduct_object_tuple a P W hpair hx l
  obtain ⟨m₁, hm₁, -⟩ := hι κ
  refine ⟨c, m, m₁, hc, fun f₀ f₁ => ?_⟩
  obtain ⟨t, ⟨ht₀, ht⟩, htu⟩ := huniv f₀ fun p => ι p ≫ f₁
  refine ⟨t, ⟨ht₀, (hι fun p => ι p ≫ f₁).unique (fun p => ?_) fun _ => rfl⟩,
    fun t' h => htu t' ⟨h.1, fun p => ?_⟩⟩
  · rw [← Category.assoc, hm₁, ht]
  · rw [← hm₁, Category.assoc, h.2]

include hpair in
/-- The map of coproducts induced by an injection of positions is in the class of maps. -/
theorem property_of_injective [W.IsMultiplicative] [W.RespectsIso] {m n : ℕ}
    {l : Fin (n + 1) → Λ} {g : Fin (m + 1) → Fin (n + 1)} (hg : Function.Injective g) {b' : C}
    (hb' : P b') {ι' : ∀ p, a (l (g p)) ⟶ b'}
    (hι' : ∀ {y : C} (f : ∀ p, a (l (g p)) ⟶ y), ∃! t : b' ⟶ y, ∀ p, ι' p ≫ t = f p) {b : C}
    {ι : ∀ p, a (l p) ⟶ b}
    (hι : ∀ {y : C} (f : ∀ p, a (l p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p) {t : b' ⟶ b}
    (ht : ∀ p, ι' p ≫ t = ι (g p)) : W t := by
  classical
  -- adjoin the positions outside the image
  let e := Fintype.equivFin {q : Fin (n + 1) // q ∉ Set.range g}
  obtain ⟨c, j, κ, -, hj, huniv⟩ :=
    exists_coproduct_object_tuple a P W hpair hb' fun r => l (e.symm r).1
  obtain ⟨μ, hμ⟩ : ∃ μ : ∀ q, a (l q) ⟶ c,
      (∀ p, μ (g p) = ι' p ≫ j) ∧ ∀ r, μ (e.symm r).1 = κ r := by
    have key : ∀ q, (∃ p, g p = q) ∨ ∃ r, (e.symm r).1 = q := fun q => by
      by_cases hq : q ∈ Set.range g
      · exact .inl hq
      · exact .inr ⟨e ⟨q, hq⟩, by rw [e.symm_apply_apply]⟩
    refine ⟨fun q => if hq : ∃ p, g p = q
      then eqToHom (by rw [hq.choose_spec]) ≫ ι' hq.choose ≫ j
      else eqToHom (by rw [((key q).resolve_left hq).choose_spec]) ≫
        κ ((key q).resolve_left hq).choose, fun p => ?_, fun r => ?_⟩
    · have hp : ∃ p', g p' = g p := ⟨p, rfl⟩
      simp only [dif_pos hp]
      have h := hg hp.choose_spec
      generalize hp.choose = p', hp.choose_spec = hp' at h
      subst h
      simp
    · have hr : ¬∃ p, g p = (e.symm r).1 := (e.symm r).2
      simp only [dif_neg hr]
      have h := e.symm.injective (Subtype.ext ((key _).resolve_left hr).choose_spec)
      generalize ((key _).resolve_left hr).choose = r',
        ((key _).resolve_left hr).choose_spec = hr' at h
      subst h
      simp
  obtain ⟨u, hu, -⟩ := hι μ
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := huniv t fun r => ι (e.symm r).1
  have hus : u ≫ s = 𝟙 b := by
    refine (hι ι).unique (fun q => ?_) fun q => Category.comp_id _
    rw [reassoc_of% hu q]
    by_cases hq : q ∈ Set.range g
    · obtain ⟨p, rfl⟩ := hq
      rw [hμ.1, Category.assoc, hs₀, ht]
    · obtain ⟨r, rfl⟩ : ∃ r, (e.symm r).1 = q := ⟨e ⟨q, hq⟩, by rw [e.symm_apply_apply]⟩
      rw [hμ.2, hs]
  have hsu : s ≫ u = 𝟙 c := by
    have htu : t ≫ u = j := (hι' fun p => μ (g p)).unique
      (fun p => by rw [reassoc_of% ht p, hu]) fun p => (hμ.1 p).symm
    refine (huniv j κ).unique ⟨by rw [reassoc_of% hs₀, htu], fun r => ?_⟩
      ⟨Category.comp_id _, fun _ => Category.comp_id _⟩
    rw [reassoc_of% hs r, hu, hμ.2]
  have : IsIso s := ⟨u, hsu, hus⟩
  exact hs₀ ▸ (W.cancel_right_of_respectsIso j s).2 hj

end CategoryTheory
