/-
Sums of objects in the truth values with n compatible tensor products.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.TruthValues

/-!
# Sums of truth values

In the infinity-category of truth values with `n` compatible tensor products the disjunction of the
members of an object does not change under a coCartesian edge over an active one, and that of a sum
of two objects along an axis is the disjunction of those of the two.

## Main results

* `ComparisonTheorems.CompositeAlgebra.disjunction_of_isCoCartesianEdge`: coCartesian edges.
* `ComparisonTheorems.CompositeAlgebra.disjunction_iff_of_cut`: sums.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C D : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}}

/-- Along a coCartesian edge no new truth value appears. -/
theorem disjunction_of_isCoCartesianEdge (hΦ : IsTruthValued t p Φ) {e : C _⦋1⦌}
    (he : IsCoCartesianEdge p e) : disjunction t (C.δ 0 e) → disjunction t (C.δ 1 e) := by
  obtain ⟨b, b', f, q, q', h, rfl⟩ := PropFam.exists_eq_pullEdge (Φ := Φ) hΦ.isPullback e
  rw [disjunction_iff_of_eq hΦ (PropFam.δ_one_pullEdge (Φ := Φ) hΦ.isPullback f q q' h),
    disjunction_iff_of_eq hΦ (PropFam.δ_zero_pullEdge (Φ := Φ) hΦ.isPullback f q q' h)]
  rintro ⟨a', ha'⟩
  obtain ⟨a, -, ha⟩ :=
    ((PropFam.isCoCartesianEdge_pullEdge_iff (Φ := Φ) hΦ.isPullback f q q' h).1 he a').1 ha'
  exact ⟨a, ha⟩

/-- Active pushforward of a diagram does not change the truth values of its vertices. -/
theorem disjunction_iff_of_pushforward (hΦ : IsTruthValued t p Φ) {L : SSet.{u}} {F F' : L ⟶ C}
    {G : L ⊗ Δ[1] ⟶ C} (hG : IsActivePushforward p G) (h₀ : ι₀ ≫ G = F) (h₁ : ι₁ ≫ G = F')
    (l : L _⦋0⦌) : disjunction t (F.app _ l) ↔ disjunction t (F'.app _ l) := by
  rw [← h₀, ← h₁, ← δ_one_component G l, ← δ_zero_component G l]
  exact ⟨disjunction_of_isActiveEdge hΦ (hG l).2, disjunction_of_isCoCartesianEdge hΦ (hG l).1⟩

/-- Let two edges start at the same object `y`, over morphisms `f` and `f'`, such that each point of
`y` is kept by one of the two.  Then the value of `y` implies the value of one of the ends. -/
theorem disjunction_of_cover (hΦ : IsTruthValued t p Φ) {e e' : C _⦋1⦌}
    (hs : C.δ 1 e = C.δ 1 e') {b b₁ b₂ : (DeltaN.{u} n)ᵒᵖ} {f : b ⟶ b₁} {f' : b ⟶ b₂}
    (hf : p.app _ e = ComposableArrows.mk₁ f) (hf' : p.app _ e' = ComposableArrows.mk₁ f')
    (hcov : ∀ a, Φ.map f a ≠ none ∨ Φ.map f' a ≠ none) (h : disjunction t (C.δ 1 e)) :
    disjunction t (C.δ 0 e) ∨ disjunction t (C.δ 0 e') := by
  have key : ∀ {e : C _⦋1⦌} {b b₁ : (DeltaN.{u} n)ᵒᵖ} {f : b ⟶ b₁} (q : Fin (Φ.obj b).card → Prop),
      p.app _ e = ComposableArrows.mk₁ f →
      C.δ 1 e = PropFam.pullVertex (Φ := Φ) hΦ.isPullback b q →
      ∀ a, q a → Φ.map f a ≠ none → disjunction t (C.δ 0 e) := by
    intro e b b₁ f q hf hq a ha hn
    obtain ⟨c, c', g, q', q'', h, rfl⟩ := PropFam.exists_eq_pullEdge (Φ := Φ) hΦ.isPullback e
    obtain ⟨h₁, h₂, hg⟩ := (mk₁_eq_mk₁_iff _ _).1
      ((PropFam.snd_pullEdge (Φ := Φ) hΦ.isPullback g q' q'' h).symm.trans hf)
    subst h₁ h₂
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hg
    subst hg
    obtain rfl : q' = q := PropFam.pullVertex_injective (Φ := Φ) hΦ.isPullback _
      ((PropFam.δ_one_pullEdge (Φ := Φ) hΦ.isPullback g q' q'' h).symm.trans hq)
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 hn
    exact (disjunction_iff_of_eq hΦ
      (PropFam.δ_zero_pullEdge (Φ := Φ) hΦ.isPullback g q' q'' h)).2 ⟨a', h a a' ha' ha⟩
  obtain ⟨b', q, hq⟩ := PropFam.exists_eq_pullVertex (Φ := Φ) hΦ.isPullback (C.δ 1 e)
  obtain rfl : b' = b := congrArg (fun s : ComposableArrows (DeltaN.{u} n)ᵒᵖ 0 => s.obj 0)
    ((PropFam.snd_pullVertex (Φ := Φ) hΦ.isPullback b' q).symm.trans
      ((congrArg (p.app _) hq).symm.trans ((δ_naturality_apply p 1 e).trans
        (congrArg ((NDelta.{u} n).δ 1) hf))))
  obtain ⟨a, ha⟩ := (disjunction_iff_of_eq hΦ hq).1 h
  exact (hcov a).imp (key q hf hq a ha) (key q hf' (hs.symm.trans hq) a ha)

/-- An inert morphism covers the elementary intervals between its ends. -/
theorem exists_interval_of_isInertMap {a b : SimplexCategory} {φ : a ⟶ b} (hφ : IsInertMap φ)
    (i : Fin b.len) (h₁ : (φ.toOrderHom 0 : ℕ) ≤ i) (h₂ : (i : ℕ) < φ.toOrderHom (Fin.last _)) :
    ∃ d : Fin a.len, φ.toOrderHom d.castSucc ≤ i.castSucc ∧ i.succ ≤ φ.toOrderHom d.succ := by
  have hl := hφ (Fin.last _)
  rw [Fin.val_last] at hl
  refine ⟨⟨(i : ℕ) - φ.toOrderHom 0, by omega⟩, ?_, ?_⟩
  · rw [Fin.le_def, hφ, Fin.val_castSucc, Fin.val_castSucc]
    exact (Nat.add_sub_cancel' h₁).le
  · rw [Fin.le_def, hφ, Fin.val_succ, Fin.val_succ]
    change (i : ℕ) + 1 ≤ _ + ((i : ℕ) - _ + 1)
    omega

/-- In the truth values with `n` compatible tensor products, if two coCartesian edges along the
`k`-th axis start at the same object and cut its place in two, then the value of this object is the
disjunction of the values of the two ends. -/
theorem disjunction_iff_of_cut (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) {k : Fin n}
    {t' : D ⟶ C} {r : D ⟶ NDelta.{u} 1} (sq' : IsPullback t' r p (NDelta.incl k)) {e e' : D _⦋1⦌}
    (he : IsCoCartesianEdge r e) (he' : IsCoCartesianEdge r e') (hs : D.δ 1 e = D.δ 1 e')
    {b b₁ b₂ : (DeltaN.{u} 1)ᵒᵖ} {f : b ⟶ b₁} {f' : b ⟶ b₂}
    (hf : r.app _ e = ComposableArrows.mk₁ f) (hf' : r.app _ e' = ComposableArrows.mk₁ f')
    (h₁ : IsInertMap (f.unop 0)) (h₂ : IsInertMap (f'.unop 0)) (h0 : (f.unop 0).toOrderHom 0 = 0)
    (hm : ((f.unop 0).toOrderHom (Fin.last _) : ℕ) = (f'.unop 0).toOrderHom 0)
    (hl : (f'.unop 0).toOrderHom (Fin.last _) = Fin.last _) :
    disjunction (t' ≫ t) (D.δ 1 e) ↔
      disjunction (t' ≫ t) (D.δ 0 e) ∨ disjunction (t' ≫ t) (D.δ 0 e') := by
  have hΦ := IsTruthValued.of_incl sq sq'
  refine ⟨disjunction_of_cover hΦ hs hf hf' fun a => ?_, fun h => h.elim
    (disjunction_of_isCoCartesianEdge hΦ he)
    fun h => hs ▸ disjunction_of_isCoCartesianEdge hΦ he' h⟩
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv _).surjective a
  obtain ⟨i, rfl⟩ := DeltaN.inclCell_surjective k b.unop c
  have hsome : ∀ {b₁ : (DeltaN.{u} 1)ᵒᵖ} (f : b ⟶ b₁), IsInertMap (f.unop 0) →
      ((f.unop 0).toOrderHom 0 : ℕ) ≤ i → (i : ℕ) < (f.unop 0).toOrderHom (Fin.last _) →
      ((DeltaN.incl.{u} k).op ⋙ DeltaN.cut n).map f
        (DeltaN.cellEquiv _ (DeltaN.inclCell k b.unop i)) ≠ none := fun f hf h₁ h₂ =>
    Option.isSome_iff_ne_none.1 ((DeltaN.cut_map_incl_isSome_iff k f.unop i).2
      (exists_interval_of_isInertMap hf i h₁ h₂))
  by_cases hi : (i : ℕ) < (f.unop 0).toOrderHom (Fin.last _)
  · exact Or.inl (hsome f h₁ (by rw [h0]; exact Nat.zero_le _) hi)
  · exact Or.inr (hsome f' h₂ (by omega) (by rw [hl]; exact i.2))

/-- The value of a vertex of a sum of two diagrams along an axis is the disjunction of the values of
the summands. -/
theorem disjunction_iff_of_components
    (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) {k : Fin n}
    {t' : D ⟶ C} {r : D ⟶ NDelta.{u} 1} (sq' : IsPullback t' r p (NDelta.incl k)) {L : SSet.{u}}
    {F G H : L ⟶ D} {a b : L ⊗ Δ[1] ⟶ D} (a₀ : ι₀ ≫ a = H) (a₁ : ι₁ ≫ a = F) (b₀ : ι₀ ≫ b = H)
    (b₁ : ι₁ ≫ b = G) (l : L _⦋0⦌) {e e' : D _⦋1⦌}
    (he : e = yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ a))
    (he' : e' = yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ b))
    (ha : IsCoCartesianEdge r e) (hb : IsCoCartesianEdge r e')
    (h : IsInertMap ((ComposableArrows.hom (r.app _ e)).unop 0) ∧
      IsInertMap ((ComposableArrows.hom (r.app _ e')).unop 0) ∧
      ((ComposableArrows.hom (r.app _ e)).unop 0).toOrderHom 0 = 0 ∧
      (((ComposableArrows.hom (r.app _ e)).unop 0).toOrderHom (Fin.last _) : ℕ) =
        ((ComposableArrows.hom (r.app _ e')).unop 0).toOrderHom 0 ∧
      ((ComposableArrows.hom (r.app _ e')).unop 0).toOrderHom (Fin.last _) = Fin.last _) :
    disjunction (t' ≫ t) (H.app _ l) ↔
      disjunction (t' ≫ t) (F.app _ l) ∨ disjunction (t' ≫ t) (G.app _ l) := by
  have hs : D.δ 1 e = H.app _ l := by rw [he, δ_one_component, a₀]
  have hs' : D.δ 1 e' = H.app _ l := by rw [he', δ_one_component, b₀]
  have ht : D.δ 0 e = F.app _ l := by rw [he, δ_zero_component, a₁]
  have ht' : D.δ 0 e' = G.app _ l := by rw [he', δ_zero_component, b₁]
  have hx : (NDelta.{u} 1).δ 1 (r.app _ e) = (NDelta.{u} 1).δ 1 (r.app _ e') := by
    rw [← δ_naturality_apply, ← δ_naturality_apply, hs, hs']
  obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (r.app _ e)
  obtain ⟨x', y', f', hf'⟩ := ComposableArrows.mk₁_surjective (r.app _ e')
  rw [hf, hf'] at h hx
  obtain rfl : x = x' := congrArg (fun s : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 0 => s.obj 0) hx
  obtain ⟨h₁, h₂, h0, hm, hl⟩ := h
  rw [← hs, ← ht, ← ht']
  exact disjunction_iff_of_cut sq sq' ha hb (hs.trans hs'.symm) hf hf' h₁ h₂ h0 hm hl

/-- Let `H` be a cone whose values are the disjunctions of those of a pushforward of the cone `F`
with one truth value.  If the value of `F` at the cone point implies its value at an object of the
base, and the base is not empty, then `H` is a weak operadic colimit. -/
theorem isEquivalence_coneBase_of_sum
    (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) {k : Fin n}
    {t' : D ⟶ C} {r : D ⟶ NDelta.{u} 1} (sq' : IsPullback t' r p (NDelta.incl k)) {K : SSet.{u}}
    (k₀ : K _⦋0⦌) {F : cone K ⟶ C} {F' H : cone K ⟶ (activeMorphisms r : SSet.{u})}
    {G : cone K ⊗ Δ[1] ⟶ C} (hG : IsActivePushforward p G) (h₀ : ι₀ ≫ G = F)
    (h₁ : ι₁ ≫ G = F' ≫ (activeMorphisms r).ι ≫ t')
    (hF : disjunction t (F.app _ (coneVertex K)) →
      ∃ k, disjunction t (F.app _ ((coneBase K).app _ k)))
    {P : Prop} (hH : ∀ l, disjunction (t' ≫ t) (H.app _ l).1 ↔
      disjunction (t' ≫ t) (F'.app _ l).1 ∨ P)
    {R : (activeCocones r H : SSet.{u}) ⟶ activeCocones r (coneBase K ≫ H)}
    (hR : R ≫ (activeCocones r (coneBase K ≫ H)).ι =
      (activeCocones r H).ι ≫ altSlice.restrict (coneBase K) H) :
    IsEquivalence R := by
  have hF' : ∀ l, disjunction t (F.app _ l) ↔ disjunction (t' ≫ t) (F'.app _ l).1 := fun l =>
    disjunction_iff_of_pushforward (.of_cut sq) hG h₀ h₁ l
  refine (isEquivalence_coneBase_iff (.of_incl sq sq') H hR).2 fun h => ?_
  rcases (hH _).1 h with h | h
  · obtain ⟨k, hk⟩ := hF ((hF' _).2 h)
    exact ⟨k, (hH _).2 (Or.inl ((hF' _).1 hk))⟩
  · exact ⟨k₀, (hH _).2 (Or.inr h)⟩

end ComparisonTheorems.CompositeAlgebra
