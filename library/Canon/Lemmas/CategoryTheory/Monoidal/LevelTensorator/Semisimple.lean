import Canon.Lemmas.CategoryTheory.Monoidal.LevelTensorator.Twist
import Canon.Lemmas.CategoryTheory.MonoidalOfTensorator
import Canon.Lemmas.Semisimple.AdditiveExtension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tensorators that depend on levels on semisimple categories

A functor on a semisimple category with tensorators that depend on levels is monoidal: on simple
objects the products with the unit are scalars, and these are absorbed by scalars at two levels,
which are automorphisms of the functor.

## Main results

* `CategoryTheory.LevelTensorator.exists_monoidal_twist`,
  `CategoryTheory.LevelTensorator.nonempty_monoidal`
-/

namespace CategoryTheory.LevelTensorator

open MonoidalCategory

universe w w' v₁ v₂ u₁ u₂

/-- Families of scalars at three levels with the relations of the products with the unit are given
by scalars at two levels. -/
theorem exists_levelScalars {G ι : Type*} [AddCommGroup G] (l r : ι → ℕ → ℕ → ℕ → G)
    (s : ℕ → ℕ → ℕ → G)
    (hs : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
      s a c d + s a b c = s a b d + s b c d)
    (h : ∀ i, ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
      l i a c d + l i a b c = l i a b d + s b c d ∧
      r i a b d + r i b c d = r i a c d + s a b c ∧
      l i a c d + r i a b c = r i a b d + l i b c d) :
    ∃ (t : ι → ℕ → ℕ → G) (v : ℕ → ℕ → G), ∀ i, ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c →
      l i a b c + t i a b + v b c = t i a c ∧ r i a b c + t i b c + v a b = t i a c := by
  obtain ⟨n₀, hs⟩ := hs
  choose n h using h
  refine ⟨fun i a c => l i 0 (n₀ + n i) c - s 0 (n₀ + n i) c - r i 0 a c, fun b c => - s 0 b c,
    fun i => ⟨2 * (n₀ + n i), fun a b c ha hb hc => ?_⟩⟩
  dsimp only
  have h₁ := h i 0 (n₀ + n i) b c (by omega) (by omega) (by omega)
  have h₂ := h i 0 a b c (by omega) (by omega) (by omega)
  have h₃ := hs 0 (n₀ + n i) b c (by omega) (by omega) (by omega)
  constructor
  · linear_combination (norm := module) h₁.1 - h₂.2.2 - h₃
  · linear_combination (norm := module) h₂.2.1

section Scalars

variable {D : Type u₂} [Category.{v₂} D] {k : Type w} [Field k] [Preadditive D] [Linear k D]

/-- An automorphism of an object with scalar endomorphisms is a scalar. -/
theorem exists_units_smul {Z : D} (hZ : Function.Bijective (algebraMap k (End Z))) (e : Z ≅ Z) :
    ∃ r : kˣ, e.hom = (r : k) • 𝟙 Z := by
  obtain ⟨r, hr⟩ := hZ.2 e.hom
  obtain ⟨r', hr'⟩ := hZ.2 e.inv
  have h : r * r' = 1 := hZ.1 (by
    rw [map_mul, map_one, hr, hr']
    exact e.inv_hom_id)
  exact ⟨⟨r, r', h, (mul_comm _ _).trans h⟩, by rw [← hr, Algebra.algebraMap_eq_smul_one]; rfl⟩

theorem eq_of_smul_id {Z : D} (hZ : Function.Bijective (algebraMap k (End Z))) {r r' : kˣ}
    (h : (r : k) • 𝟙 Z = (r' : k) • 𝟙 Z) : r = r' := Units.ext (hZ.1 (by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; exact h))

/-- A scalar as an automorphism. -/
@[simps]
def smulIso (r : kˣ) (Z : D) : Z ≅ Z where
  hom := (r : k) • 𝟙 Z
  inv := ((r⁻¹ : kˣ) : k) • 𝟙 Z

end Scalars

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}
  [Preadditive C] [Preadditive D] [F.Additive] {ι : Type w'} {S : ι → C}

/-- Families of endomorphisms that are natural for levels far apart agree for such levels when they
do so on the objects of which all others are sums. -/
theorem exists_eq_of_decomposition (dS : ∀ A, Nonempty (Semisimple.Decomposition S A))
    {p q : ∀ (X : C) (_ _ _ : ℕ), F.obj X ⟶ F.obj X}
    (hp : ∀ X Y, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → ∀ f : X ⟶ Y,
      F.map f ≫ p Y a b c = p X a b c ≫ F.map f)
    (hq : ∀ X Y, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → ∀ f : X ⟶ Y,
      F.map f ≫ q Y a b c = q X a b c ≫ F.map f)
    (h : ∀ i, ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c → p (S i) a b c = q (S i) a b c) (X : C) :
    ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c → p X a b c = q X a b c := by
  obtain ⟨d⟩ := dS X
  choose n₁ hn₁ using fun j => hp (S (d.idx j)) X
  choose n₂ hn₂ using fun j => hq (S (d.idx j)) X
  choose n₃ hn₃ using fun j => h (d.idx j)
  refine ⟨Finset.univ.sup fun j => n₁ j + n₂ j + n₃ j,
    fun a b c ha hb hc => d.hom_ext_of_map_ι fun j => ?_⟩
  have hj : n₁ j + n₂ j + n₃ j ≤ Finset.univ.sup fun j => n₁ j + n₂ j + n₃ j :=
    Finset.le_sup (f := fun j => n₁ j + n₂ j + n₃ j) (Finset.mem_univ j)
  rw [hn₁ j a b c (by omega) (by omega), hn₂ j a b c (by omega) (by omega),
    hn₃ j a b c (by omega) (by omega) (by omega)]

variable [MonoidalCategory C] [MonoidalCategory D] (T : LevelTensorator F)
  (u : F.obj (𝟙_ C) ≅ 𝟙_ D) {k : Type w} [Field k] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] (oS : HomOrthogonal S)
  (hS : ∀ i, Function.Bijective (algebraMap k (End (F.obj (S i)))))
  (h₁ : Function.Bijective (algebraMap k (End (F.obj (𝟙_ C)))))
  (dS : ∀ A, Nonempty (Semisimple.Decomposition S A))

include oS hS h₁ dS in
/-- Automorphisms of the functor that absorb the products with the unit. -/
theorem exists_automorphisms : ∃ (θ : ℕ → ℕ → (F ≅ F)) (v : ℕ → ℕ → k),
    (∀ X : C, ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c →
      (θ a c).hom.app X = v b c • ((T.left u X a b c).hom ≫ (θ a b).hom.app X)) ∧
    ∀ X : C, ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c →
      (θ a c).hom.app X = v a b • ((T.right u X a b c).hom ≫ (θ b c).hom.app X) := by
  choose l hl using fun i a b c => exists_units_smul (hS i) (T.left u (S i) a b c)
  choose r hr using fun i a b c => exists_units_smul (hS i) (T.right u (S i) a b c)
  choose s hs using fun a b c => exists_units_smul h₁ (T.left u (𝟙_ C) a b c)
  have h₀ : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
      s a c d * s a b c = s a b d * s b c d := by
    obtain ⟨n, h⟩ := T.exists_left_left u hs (𝟙_ C)
    refine ⟨n, fun a b c d hb hc hd => eq_of_smul_id h₁ ?_⟩
    have e := h a b c d hb hc hd
    simp only [hs, Linear.comp_smul, Category.comp_id, smul_smul] at e
    rw [Units.val_mul, Units.val_mul, mul_comm (s a c d : k), e, mul_comm]
  have h₂ i : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
      l i a c d * l i a b c = l i a b d * s b c d ∧ r i a b d * r i b c d = r i a c d * s a b c ∧
        l i a c d * r i a b c = r i a b d * l i b c d := by
    obtain ⟨n₁, h₁⟩ := T.exists_left_left u hs (S i)
    obtain ⟨n₂, h₂⟩ := T.exists_right_right u hs (S i)
    obtain ⟨n₃, h₃⟩ := T.exists_left_right u (S i)
    refine ⟨n₁ + n₂ + n₃, fun a b c d hb hc hd => ?_⟩
    have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
    have e₂ := h₂ a b c d (by omega) (by omega) (by omega)
    have e₃ := h₃ a b c d (by omega) (by omega) (by omega)
    simp only [hl, hr, Linear.comp_smul, Category.comp_id, smul_smul] at e₁ e₂ e₃
    refine ⟨eq_of_smul_id (hS i) ?_, eq_of_smul_id (hS i) ?_, eq_of_smul_id (hS i) ?_⟩
    · rw [Units.val_mul, Units.val_mul, mul_comm (l i a c d : k), e₁, mul_comm]
    · rw [Units.val_mul, Units.val_mul, mul_comm (r i a b d : k), e₂, mul_comm]
    · rw [Units.val_mul, Units.val_mul, mul_comm (l i a c d : k), e₃, mul_comm]
  obtain ⟨t, v, h⟩ := exists_levelScalars (G := Additive kˣ) (fun i a b c => .ofMul (l i a b c))
    (fun i a b c => .ofMul (r i a b c)) (fun a b c => .ofMul (s a b c)) h₀ h₂
  have natS (a c : ℕ) {i j : ι} (f : S i ⟶ S j) :
      F.map f ≫ (smulIso (t j a c).toMul (F.obj (S j))).hom =
        (smulIso (t i a c).toMul (F.obj (S i))).hom ≫ F.map f := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [oS.eq_zero hij f]
  choose θ hθ using fun a c => Semisimple.exists_natIso_of_additive dS F F
    (fun i => smulIso (t i a c).toMul (F.obj (S i))) (natS a c)
  refine ⟨θ, fun a b => ((v a b).toMul : k),
    exists_eq_of_decomposition dS (p := fun X a b c => (θ a c).hom.app X)
      (q := fun X a b c => ((v b c).toMul : k) • ((T.left u X a b c).hom ≫ (θ a b).hom.app X))
      (fun X Y => ⟨0, fun a b c _ _ f => (θ a c).hom.naturality f⟩) (fun X Y => ?_) fun i => ?_,
    exists_eq_of_decomposition dS (p := fun X a b c => (θ a c).hom.app X)
      (q := fun X a b c => ((v a b).toMul : k) • ((T.right u X a b c).hom ≫ (θ b c).hom.app X))
      (fun X Y => ⟨0, fun a b c _ _ f => (θ a c).hom.naturality f⟩) (fun X Y => ?_) fun i => ?_⟩
  · obtain ⟨n, h⟩ := T.exists_left_natural u X Y
    refine ⟨n, fun a b c hb hc f => ?_⟩
    simp [reassoc_of% h a b c hb hc f]
  · obtain ⟨n, h⟩ := h i
    refine ⟨n, fun a b c ha hb hc => ?_⟩
    have e := congrArg (fun z : Additive kˣ => (z.toMul : k)) (h a b c ha hb hc).1
    simp only [toMul_add, toMul_ofMul, Units.val_mul] at e
    simp only [hθ, hl, smulIso_hom, Linear.comp_smul, Category.comp_id, smul_smul, ← e]
    congr 1
    ring
  · obtain ⟨n, h⟩ := T.exists_right_natural u X Y
    refine ⟨n, fun a b c hb hc f => ?_⟩
    simp [reassoc_of% h a b c hb hc f]
  · obtain ⟨n, h⟩ := h i
    refine ⟨n, fun a b c ha hb hc => ?_⟩
    have e := congrArg (fun z : Additive kˣ => (z.toMul : k)) (h a b c ha hb hc).2
    simp only [toMul_add, toMul_ofMul, Units.val_mul] at e
    simp only [hθ, hr, smulIso_hom, Linear.comp_smul, Category.comp_id, smul_smul, ← e]
    congr 1
    ring

include u oS hS h₁ dS in
/-- **A functor on a semisimple category with tensorators that depend on levels is monoidal**, with
these tensorators up to automorphisms of the functor. -/
theorem exists_monoidal_twist : ∃ (_ : F.Monoidal) (θ : ℕ → ℕ → (F ≅ F)), ∀ A B : C, ∃ n, ∀ a b c,
    n ≤ a → a + n ≤ b → b + n ≤ c →
      (T.twist θ A B a b c).hom = Functor.OplaxMonoidal.δ F A B := by
  obtain ⟨θ, v, hl, hr⟩ := T.exists_automorphisms u oS hS h₁ dS
  choose J n hJ using T.exists_twist_eq u hl hr
  have nat {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
      F.map (f ⊗ₘ g) ≫ (J A' B').hom = (J A B).hom ≫ (F.map f ⊗ₘ F.map g) := by
    obtain ⟨m, h⟩ := T.exists_twist_natural θ A A' B B'
    let N := m + n A B + n A' B'
    rw [← hJ A B N (2 * N) (3 * N) (by omega) (by omega) (by omega),
      ← hJ A' B' N (2 * N) (3 * N) (by omega) (by omega) (by omega)]
    exact h N (2 * N) (3 * N) (by omega) (by omega) f g
  have assoc (A B X : C) : F.map (α_ A B X).hom ≫ (J A (B ⊗ X)).hom ≫ F.obj A ◁ (J B X).hom =
      (J (A ⊗ B) X).hom ≫ (J A B).hom ▷ F.obj X ≫ (α_ _ _ _).hom := by
    obtain ⟨m, h⟩ := T.exists_twist_associator θ A B X
    let N := m + n A (B ⊗ X) + n B X + n (A ⊗ B) X + n A B
    rw [← hJ A (B ⊗ X) N (3 * N) (4 * N) (by omega) (by omega) (by omega),
      ← hJ B X N (2 * N) (3 * N) (by omega) (by omega) (by omega),
      ← hJ (A ⊗ B) X N (2 * N) (4 * N) (by omega) (by omega) (by omega),
      ← hJ A B (2 * N) (3 * N) (4 * N) (by omega) (by omega) (by omega)]
    exact h N (2 * N) (3 * N) (4 * N) (by omega) (by omega) (by omega)
  obtain ⟨d, hd⟩ := exists_units_smul h₁ (u ≪≫ (λ_ (𝟙_ D)).symm ≪≫ (u.symm ⊗ᵢ u.symm) ≪≫
    (J (𝟙_ C) (𝟙_ C)).symm ≪≫ F.mapIso (λ_ (𝟙_ C)))
  refine ⟨(Functor.coreMonoidalOfTensorator F (fun A B => (J A B).symm) (fun f B => ?_)
    (fun A B B' g => ?_) (fun A B X => ?_) (smulIso d⁻¹ _ ≪≫ u.symm) ?_).toMonoidal, θ,
      fun A B => ⟨n A B, fun a b c ha hb hc => congrArg Iso.hom (hJ A B a b c ha hb hc)⟩⟩
  · have h := nat f (𝟙 B)
    simp only [tensorHom_id, F.map_id] at h
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  · have h := nat (𝟙 A) g
    simp only [id_tensorHom, F.map_id] at h
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  · have h := assoc A B X
    simp only [Iso.symm_hom]
    rw [← cancel_epi ((J (A ⊗ B) X).hom ≫ (J A B).hom ▷ F.obj X),
      ← cancel_mono ((J A (B ⊗ X)).hom ≫ F.obj A ◁ (J B X).hom)]
    simpa using h
  · simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Functor.mapIso_hom] at hd
    simp only [Iso.trans_hom, Iso.symm_hom, smulIso_hom]
    have h : (u.inv ⊗ₘ u.inv) ≫ (J (𝟙_ C) (𝟙_ C)).inv ≫ F.map (λ_ (𝟙_ C)).hom =
        (d : k) • (λ_ (𝟙_ D)).hom ≫ u.inv := by
      rw [← cancel_epi (u.hom ≫ (λ_ (𝟙_ D)).inv), Category.assoc, hd]
      simp
    have h₂ : (((d⁻¹ : kˣ) : k) • u.inv ⊗ₘ ((d⁻¹ : kˣ) : k) • u.inv) =
        (((d⁻¹ : kˣ) : k) * ((d⁻¹ : kˣ) : k)) • (u.inv ⊗ₘ u.inv) := by
      simp [tensorHom_def, smul_smul]
    rw [Linear.smul_comp, Category.id_comp, h₂, Linear.smul_comp, h, smul_smul, mul_assoc,
      Units.inv_mul, mul_one, Linear.comp_smul]

include T u oS hS h₁ dS in
/-- **A functor on a semisimple category with tensorators that depend on levels is monoidal.** -/
theorem nonempty_monoidal : Nonempty F.Monoidal :=
  let ⟨m, _⟩ := T.exists_monoidal_twist u oS hS h₁ dS
  ⟨m⟩

end CategoryTheory.LevelTensorator
