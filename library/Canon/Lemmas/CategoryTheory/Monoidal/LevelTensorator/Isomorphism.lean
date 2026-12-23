import Canon.Lemmas.CategoryTheory.Monoidal.LevelTensorator.Semisimple
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal functors compared at levels

Let `F` and `G` be monoidal functors and `φ a b` isomorphisms of functors `F ≅ G`, one for each two
levels `a ≤ b`.  If for levels far apart `φ a c` is on a product `A ⊗ B` what `φ b c` is on `A` and
`φ a b` on `B`, then up to scalars the `φ a b` do not depend on the levels, and `F` and `G` are
isomorphic as monoidal functors.

## Main results

* `CategoryTheory.exists_isMonoidal_of_levels`
-/

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂

/-- A function of two levels that for levels far apart changes neither with the upper nor with the
lower one is constant there. -/
theorem exists_forall_eq_of_levels {X : Type*} {g : ℕ → ℕ → X} {n : ℕ}
    (h : ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c → g a c = g b c ∧ g a c = g a b) :
    ∃ x, ∀ a b, n ≤ a → a + n ≤ b → g a b = x := by
  have key : ∀ a b m, n ≤ a → a + n ≤ b → b + n ≤ m → g a b = g m (m + n) := fun a b m ha hb hm =>
    (h a b (m + n) ha hb (by omega)).2.symm.trans (h a m (m + n) ha (by omega) le_rfl).1
  exact ⟨g n (n + n), fun a b ha hb => (key a b (b + 3 * n) ha hb (by omega)).trans
    (key n (n + n) (b + 3 * n) le_rfl le_rfl (by omega)).symm⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] {k : Type w} [Field k]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- **Monoidal functors that are isomorphic at levels are isomorphic.** -/
theorem exists_isMonoidal_of_levels (φ : ℕ → ℕ → (F ≅ G))
    (h₁ : Function.Bijective (algebraMap k (End (F.obj (𝟙_ C)))))
    (h : ∀ A B : C, ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c →
      (φ a c).hom.app (A ⊗ B) ≫ δ G A B =
        δ F A B ≫ ((φ b c).hom.app A ⊗ₘ (φ a b).hom.app B)) :
    ∃ τ : F ≅ G, NatTrans.IsMonoidal τ.hom := by
  -- on the unit the isomorphisms are scalars
  have hu : ∀ a b, ∃ r : kˣ, (φ a b).hom.app (𝟙_ C) ≫ η G = (r : k) • η F := fun a b => by
    obtain ⟨r, hr⟩ := LevelTensorator.exists_units_smul h₁
      ((φ a b).app (𝟙_ C) ≪≫ (Functor.Monoidal.εIso G).symm ≪≫ Functor.Monoidal.εIso F)
    refine ⟨r, ?_⟩
    rw [← cancel_mono (ε F)]
    simpa using hr
  choose r hr using hu
  have right : ∀ A : C, ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c →
      (φ a c).hom.app A = (r a b : k) • (φ b c).hom.app A := fun A => by
    obtain ⟨n, hn⟩ := h A (𝟙_ C)
    refine ⟨n, fun a b c ha hb hc => ?_⟩
    have e := congrArg (fun t => t ≫ G.obj A ◁ η G ≫ (ρ_ _).hom) (hn a b c ha hb hc)
    simp only [Category.assoc, right_unitality_hom, ← NatTrans.naturality] at e
    rw [← cancel_epi (F.map (ρ_ A).hom), e, tensorHom_def', Category.assoc,
      ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hr,
      rightUnitor_naturality, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      right_unitality_hom_assoc, Linear.comp_smul]
  have left : ∀ A : C, ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c →
      (φ a c).hom.app A = (r b c : k) • (φ a b).hom.app A := fun A => by
    obtain ⟨n, hn⟩ := h (𝟙_ C) A
    refine ⟨n, fun a b c ha hb hc => ?_⟩
    have e := congrArg (fun t => t ≫ η G ▷ G.obj A ≫ (λ_ _).hom) (hn a b c ha hb hc)
    simp only [Category.assoc, left_unitality_hom, ← NatTrans.naturality] at e
    rw [← cancel_epi (F.map (λ_ A).hom), e, tensorHom_def, Category.assoc,
      whisker_exchange_assoc, ← comp_whiskerRight_assoc, hr,
      leftUnitor_naturality, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      left_unitality_hom_assoc, Linear.comp_smul]
  -- so the scalars are multiplicative
  obtain ⟨m, hm⟩ : ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c → r a c = r a b * r b c := by
    obtain ⟨n, hn⟩ := right (𝟙_ C)
    refine ⟨n, fun a b c ha hb hc => LevelTensorator.eq_of_smul_id h₁ ?_⟩
    have e : (r a c : k) • η F = ((r a b * r b c : kˣ) : k) • η F := by
      rw [← hr, hn a b c ha hb hc, Linear.smul_comp, hr, smul_smul, Units.val_mul]
    simpa using congrArg (fun t => t ≫ ε F) e
  -- and up to them the isomorphisms are constant
  have const : ∀ A : C, ∃ (t : F.obj A ≅ G.obj A) (n : ℕ), ∀ a b, n ≤ a → a + n ≤ b →
      (φ a b).app A ≪≫ LevelTensorator.smulIso (r a b)⁻¹ _ = t := fun A => by
    obtain ⟨n₁, h₁⟩ := right A
    obtain ⟨n₂, h₂⟩ := left A
    have key : ∀ a b c, m + n₁ + n₂ ≤ a → a + (m + n₁ + n₂) ≤ b → b + (m + n₁ + n₂) ≤ c →
        (φ a c).app A ≪≫ LevelTensorator.smulIso (r a c)⁻¹ (G.obj A) =
            (φ b c).app A ≪≫ LevelTensorator.smulIso (r b c)⁻¹ _ ∧
          (φ a c).app A ≪≫ LevelTensorator.smulIso (r a c)⁻¹ _ =
            (φ a b).app A ≪≫ LevelTensorator.smulIso (r a b)⁻¹ _ := fun a b c ha hb hc => by
      have e := hm a b c (by omega) (by omega) (by omega)
      constructor <;> ext
      · simp [h₁ a b c (by omega) (by omega) (by omega), e, smul_smul]
      · simp [h₂ a b c (by omega) (by omega) (by omega), e.trans (mul_comm _ _), smul_smul]
    obtain ⟨t, ht⟩ := exists_forall_eq_of_levels key
    exact ⟨t, _, ht⟩
  choose t n ht using const
  have nat {A B : C} (f : A ⟶ B) : F.map f ≫ (t B).hom = (t A).hom ≫ G.map f := by
    rw [← ht A (n A + n B) (2 * (n A + n B)) (by omega) (by omega),
      ← ht B (n A + n B) (2 * (n A + n B)) (by omega) (by omega)]
    simp
  have val (A : C) : ∃ n, ∀ a b, n ≤ a → a + n ≤ b →
      (φ a b).hom.app A = (r a b : k) • (t A).hom := ⟨n A, fun a b ha hb => by
    simp [← ht A a b ha hb, smul_smul]⟩
  refine ⟨NatIso.ofComponents t nat, ⟨?_, fun A B => ?_⟩⟩
  · obtain ⟨n, hn⟩ := val (𝟙_ C)
    have e := hr n (n + n)
    rw [hn n (n + n) le_rfl le_rfl, Linear.smul_comp] at e
    have e' := (r n (n + n)).isUnit.smul_left_cancel.1 e
    change ε F ≫ (t (𝟙_ C)).hom = ε G
    rw [← cancel_mono (η G), Category.assoc, e']
    simp
  · obtain ⟨n₁, h₁⟩ := val (A ⊗ B)
    obtain ⟨n₂, h₂⟩ := val A
    obtain ⟨n₃, h₃⟩ := val B
    obtain ⟨n₄, h₄⟩ := h A B
    let N := m + n₁ + n₂ + n₃ + n₄
    have e := h₄ N (2 * N) (3 * N) (by omega) (by omega) (by omega)
    rw [h₁ N (3 * N) (by omega) (by omega), h₂ (2 * N) (3 * N) (by omega) (by omega),
      h₃ N (2 * N) (by omega) (by omega),
      hm N (2 * N) (3 * N) (by omega) (by omega) (by omega)] at e
    have e' : (t (A ⊗ B)).hom ≫ δ G A B = δ F A B ≫ ((t A).hom ⊗ₘ (t B).hom) := by
      simpa [tensorHom_def, smul_smul] using e
    change μ F A B ≫ (t (A ⊗ B)).hom = ((t A).hom ⊗ₘ (t B).hom) ≫ μ G A B
    rw [← cancel_mono (δ G A B), Category.assoc, e']
    simp

end CategoryTheory
