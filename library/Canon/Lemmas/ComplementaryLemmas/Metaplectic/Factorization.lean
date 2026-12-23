import Canon.AlgebraicGeometry.AffineGrassmannian.Metaplectic
import Canon.Lemmas.ComplementaryLemmas.Metaplectic.Order

/-!
# The scalars of the determinant line bundle of the multiplicative group

For every integer `r` the scalars by which automorphisms act on the fibres of the `r`-th power of
the determinant line bundle on the affine Grassmannian of `𝔾_m`.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra AlgebraicGeometry BeilinsonDrinfeld
  ComplementaryLemmas.BeilinsonDrinfeld
open scoped LaurentPolynomial

namespace ComplementaryLemmas.Metaplectic

variable {k : Type u} [Field k] {C : Type u}

section Scalar

variable {𝒳 𝒴 𝒵 : Type*} [Category 𝒳] [Category 𝒴] [Category 𝒵]

/-- Scalars for the morphisms of a category, multiplicative under composition. -/
structure Weight (k : Type u) [Field k] (𝒳 : Type*) [Category 𝒳] where
  /-- The scalar of a morphism. -/
  val {a b : 𝒳} (f : a ⟶ b) : kˣ
  val_id (a : 𝒳) : val (𝟙 a) = 1
  val_comp {a b c : 𝒳} (f : a ⟶ b) (g : b ⟶ c) : val (f ≫ g) = val f * val g

variable {𝒲 : Type*} [Category 𝒲]

end Scalar

/-- The product of a family over the image of an injective map, outside of which it is `1`. -/
lemma finprod_comp_injective {α β : Type*} {ι : α → β} (hι : ι.Injective) {f : β → kˣ}
    (hf : ∀ b ∉ Set.range ι, f b = 1) : ∏ᶠ a, f (ι a) = ∏ᶠ b, f b := by
  rw [← finprod_mem_range hι, ← finprod_mem_univ f]
  refine finprod_mem_inter_mulSupport_eq f _ _
    (Set.ext fun b => ⟨fun hb => ⟨trivial, hb.2⟩, fun hb => ⟨?_, hb.2⟩⟩)
  by_contra h
  exact hb.2 (hf b h)

/-- The scalars on the pairs `(y, y')` of points of `Gr` at the points `S`: a family `g` of loops
acts by the product over `s ∈ S` of the powers `r (deg y_s - deg y'_s)` of the leading coefficients
of the `g_s`. -/
def pairWeight (k : Type u) [Field k] (r : ℤ) (S : Set C) [Finite S] :
    Weight k (PairStack k k[T;T⁻¹] S) where
  val {a _} f := ∏ᶠ s : S, lead (f.1 s) ^ (r * (degree (a.back s).1 - degree (a.back s).2))
  val_id a := finprod_eq_one_of_forall_eq_one fun s => by
    rw [ActionCategory.id_val, Pi.one_apply, map_one, one_zpow]
  val_comp {a b c} f g := by
    rw [← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
    refine finprod_congr fun s => ?_
    have hb : degree (b.back s).1 - degree (b.back s).2 =
        degree (a.back s).1 - degree (a.back s).2 := by
      rw [← show (show S → LoopGroup k k[T;T⁻¹] k from f.1) • a.back = b.back from f.2]
      change degree (f.1 s • (a.back s).1) - degree (f.1 s • (a.back s).2) = _
      rw [degree_smul, degree_smul, add_sub_add_left_eq_sub]
    rw [ActionCategory.comp_val, Pi.mul_apply, map_mul, hb, mul_zpow, mul_comm]

/-- The scalars of the `r`-th power of the determinant line bundle on `Gr`: an arc acts at a point
of degree `n` by the power `r n` of its constant coefficient. -/
def arcWeight (k : Type u) [Field k] (r : ℤ) :
    Weight k (ActionCategory (ArcGroup k k[T;T⁻¹] k) (AffineGrassmannian k k[T;T⁻¹] k)) where
  val {a _} f := lead (ArcGroup.toLoopGroup k k[T;T⁻¹] k f.1) ^ (r * degree a.back)
  val_id a := by rw [ActionCategory.id_val, map_one, map_one, one_zpow]
  val_comp {a b c} f g := by
    have hb : degree b.back = degree a.back := by
      rw [← show (show ArcGroup k k[T;T⁻¹] k from f.1) • a.back = b.back from f.2]
      refine (degree_smul (ArcGroup.toLoopGroup k k[T;T⁻¹] k f.1) a.back).trans ?_
      rw [order_toLoopGroup, toAdd_one, zero_add]
    rw [ActionCategory.comp_val, map_mul, map_mul, hb, mul_zpow, mul_comm]

end ComplementaryLemmas.Metaplectic
