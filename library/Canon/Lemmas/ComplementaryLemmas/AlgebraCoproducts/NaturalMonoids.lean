import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Coproducts in a category of commutative monoids

In a monoidal category in which all objects are monoids, naturally, the tensor product of two
objects is their coproduct (T. Fox, *Coalgebras and cartesian categories*, Comm. Algebra 4 (1976)).
Here it is put as a criterion for two maps `i : X ⟶ W` and `j : Y ⟶ W` to be a coproduct: the
product of `i` and `j` in the monoid `W` has to be an isomorphism.

If a monoidal functor to an additive tensor category reflects isomorphisms and sends `X`, `Y` and
`W` to finite powers of one monoid `A` with invertible multiplication, the criterion holds.

## Main definitions and results

* `ComplementaryLemmas.AlgebraCoproducts.NaturalMonoids`
* `ComplementaryLemmas.AlgebraCoproducts.NaturalMonoids.isColimit`
* `ComplementaryLemmas.AlgebraCoproducts.NaturalMonoids.isIso_pairing`
-/

open CategoryTheory MonoidalCategory Limits

namespace ComplementaryLemmas.AlgebraCoproducts

/-- Unital multiplications on the values of a functor `K` to a monoidal category for which the
values of morphisms are homomorphisms. -/
structure NaturalMonoids {B D : Type*} [Category* B] [Category* D] [MonoidalCategory D]
    (K : B ⥤ D) where
  /-- The multiplication. -/
  mul (Z : B) : K.obj Z ⊗ K.obj Z ⟶ K.obj Z
  /-- The unit. -/
  one (Z : B) : 𝟙_ D ⟶ K.obj Z
  mul_naturality {Z W : B} (f : Z ⟶ W) : mul Z ≫ K.map f = (K.map f ⊗ₘ K.map f) ≫ mul W
  one_naturality {Z W : B} (f : Z ⟶ W) : one Z ≫ K.map f = one W
  one_mul (Z : B) : one Z ▷ K.obj Z ≫ mul Z = (λ_ (K.obj Z)).hom
  mul_one (Z : B) : K.obj Z ◁ one Z ≫ mul Z = (ρ_ (K.obj Z)).hom

namespace NaturalMonoids

variable {B D : Type*} [Category* B] [Category* D] [MonoidalCategory D] {K : B ⥤ D}
  (m : NaturalMonoids K) {X Y Z W : B}

/-- The product of two maps to a monoid. -/
def pairing (i : X ⟶ W) (j : Y ⟶ W) : K.obj X ⊗ K.obj Y ⟶ K.obj W :=
  (K.map i ⊗ₘ K.map j) ≫ m.mul W

theorem pairing_comp (i : X ⟶ W) (j : Y ⟶ W) (f : W ⟶ Z) :
    m.pairing i j ≫ K.map f = m.pairing (i ≫ f) (j ≫ f) := by
  rw [pairing, Category.assoc, m.mul_naturality, tensorHom_comp_tensorHom_assoc, pairing,
    K.map_comp, K.map_comp]

/-- The product with the unit on the right. -/
theorem whiskerLeft_one_pairing (i : X ⟶ W) (j : Y ⟶ W) :
    (ρ_ (K.obj X)).inv ≫ K.obj X ◁ m.one Y ≫ m.pairing i j = K.map i := by
  rw [pairing, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, m.one_naturality, Category.id_comp,
    tensorHom_def, Category.assoc, m.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The product with the unit on the left. -/
theorem whiskerRight_one_pairing (i : X ⟶ W) (j : Y ⟶ W) :
    (λ_ (K.obj Y)).inv ≫ m.one X ▷ K.obj Y ≫ m.pairing i j = K.map j := by
  rw [pairing, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, m.one_naturality, Category.id_comp,
    tensorHom_def', Category.assoc, m.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]

variable [K.Full] [K.Faithful]

/-- **A criterion for coproducts of monoids.** -/
theorem nonempty_isColimit (i : X ⟶ W) (j : Y ⟶ W) [IsIso (m.pairing i j)] :
    Nonempty (IsColimit (BinaryCofan.mk i j)) := by
  have key {Z : B} (f : X ⟶ Z) (g : Y ⟶ Z) : ∃ h : W ⟶ Z, i ≫ h = f ∧ j ≫ h = g := by
    obtain ⟨h, hh⟩ := K.map_surjective (inv (m.pairing i j) ≫ m.pairing f g)
    refine ⟨h, K.map_injective ?_, K.map_injective ?_⟩
    · rw [K.map_comp, hh, ← m.whiskerLeft_one_pairing i j, Category.assoc, Category.assoc,
        IsIso.hom_inv_id_assoc, m.whiskerLeft_one_pairing]
    · rw [K.map_comp, hh, ← m.whiskerRight_one_pairing i j, Category.assoc, Category.assoc,
        IsIso.hom_inv_id_assoc, m.whiskerRight_one_pairing]
  have uniq {Z : B} {h h' : W ⟶ Z} (h₁ : i ≫ h = i ≫ h') (h₂ : j ≫ h = j ≫ h') : h = h' :=
    K.map_injective (by
      rw [← cancel_epi (m.pairing i j), pairing_comp, pairing_comp, h₁, h₂])
  choose d hd hd' using @key
  exact ⟨BinaryCofan.isColimitMk (fun s => d s.inl s.inr) (fun s => hd s.inl s.inr)
    (fun s => hd' s.inl s.inr) fun s h h₁ h₂ => uniq (h₁.trans (hd s.inl s.inr).symm)
      (h₂.trans (hd' s.inl s.inr).symm)⟩

end NaturalMonoids

section matrix

variable {V : Type*} [Category* V] [Preadditive V] {S T : Type*}

/-- A finite power in an additive category has inclusions. -/
theorem exists_inclusions [Fintype S] [DecidableEq S] {A M : V} {p : S → (M ⟶ A)}
    (hp : IsLimit (Fan.mk M p)) :
    ∃ ι : S → (A ⟶ M), (∀ s s', ι s ≫ p s' = if s = s' then 𝟙 A else 0) ∧
      ∑ s, p s ≫ ι s = 𝟙 M := by
  let ι (s : S) : A ⟶ M := Fan.IsLimit.lift hp fun s' => if s = s' then 𝟙 A else 0
  have hι (s s' : S) : ι s ≫ p s' = if s = s' then 𝟙 A else 0 := Fan.IsLimit.fac hp _ s'
  refine ⟨ι, hι, Fan.IsLimit.hom_ext hp _ _ fun s => ?_⟩
  change (∑ s', p s' ≫ ι s') ≫ p s = 𝟙 M ≫ p s
  simp only [Preadditive.sum_comp, Category.assoc, hι, comp_ite, comp_zero,
    Category.comp_id, Finset.sum_ite_eq', Finset.mem_univ, if_true, Category.id_comp]

variable [Finite S] [Finite T] [MonoidalCategory V] [MonoidalPreadditive V]

/-- A map out of the tensor product of two finite powers is an isomorphism if its components are
the tensor products of the projections. -/
theorem isIso_of_components {A B C M N L : V} {p : S → (M ⟶ A)} {q : T → (N ⟶ B)}
    {r : S × T → (L ⟶ C)} (hp : IsLimit (Fan.mk M p)) (hq : IsLimit (Fan.mk N q))
    (hr : IsLimit (Fan.mk L r)) (θ : A ⊗ B ⟶ C) [IsIso θ] (k : M ⊗ N ⟶ L)
    (hk : ∀ s t, k ≫ r (s, t) = (p s ⊗ₘ q t) ≫ θ) : IsIso k := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  obtain ⟨ι, hι, eM⟩ := exists_inclusions hp
  obtain ⟨κ, hκ, eN⟩ := exists_inclusions hq
  refine ⟨∑ s, ∑ t, r (s, t) ≫ inv θ ≫ (ι s ⊗ₘ κ t), ?_, Fan.IsLimit.hom_ext hr _ _ ?_⟩
  · simp only [Preadditive.comp_sum, reassoc_of% hk, IsIso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom, ← tensor_sum, eN, ← sum_tensor, eM, id_tensorHom_id]
  · rintro ⟨s, t⟩
    refine (Category.assoc _ _ _).trans ?_
    change (∑ s', ∑ t', r (s', t') ≫ inv θ ≫ (ι s' ⊗ₘ κ t')) ≫ k ≫ r (s, t) = 𝟙 L ≫ r (s, t)
    simp only [Preadditive.sum_comp, Category.assoc, hk, tensorHom_comp_tensorHom_assoc, hι, hκ]
    rw [Finset.sum_eq_single s (fun s' _ h => Finset.sum_eq_zero fun t' _ => by
        rw [if_neg h, MonoidalPreadditive.zero_tensor, zero_comp, comp_zero, comp_zero]) (by simp),
      Finset.sum_eq_single t (fun t' _ h => by
        rw [if_neg h, MonoidalPreadditive.tensor_zero, zero_comp, comp_zero, comp_zero]) (by simp)]
    simp

/-- **Finite powers of a monoid.** Let `A` be a monoid with invertible multiplication and `i` and
`j` maps from a power over `S` and a power over `T` to a power over `S × T` that copy the
components, the powers being taken in an additive tensor category to which a monoidal functor `G`
leads. Then the product of `i` and `j` is an isomorphism there. -/
theorem NaturalMonoids.isIso_pairing {B D : Type*} [Category* B] [Category* D]
    [MonoidalCategory D] {K : B ⥤ D} (m : NaturalMonoids K) (G : D ⥤ V) [G.Monoidal]
    {A X Y W : B} [IsIso (m.mul A)] {x : S → (X ⟶ A)} {y : T → (Y ⟶ A)} {w : S × T → (W ⟶ A)}
    (hx : IsLimit (Fan.mk (G.obj (K.obj X)) fun s => G.map (K.map (x s))))
    (hy : IsLimit (Fan.mk (G.obj (K.obj Y)) fun t => G.map (K.map (y t))))
    (hw : IsLimit (Fan.mk (G.obj (K.obj W)) fun z => G.map (K.map (w z))))
    (i : X ⟶ W) (j : Y ⟶ W) (hi : ∀ z, i ≫ w z = x z.1) (hj : ∀ z, j ≫ w z = y z.2) :
    IsIso (G.map (m.pairing i j)) := by
  let μ := Functor.LaxMonoidal.μ G (K.obj X) (K.obj Y)
  have : IsIso (μ ≫ G.map (m.pairing i j)) :=
    isIso_of_components hx hy hw (Functor.LaxMonoidal.μ G _ _ ≫ G.map (m.mul A)) _ fun s t => by
      rw [Category.assoc, ← G.map_comp, m.pairing_comp, hi, hj, NaturalMonoids.pairing, G.map_comp,
        Functor.LaxMonoidal.μ_natural_assoc]
  exact IsIso.of_isIso_comp_left μ _

end matrix

end ComplementaryLemmas.AlgebraCoproducts
