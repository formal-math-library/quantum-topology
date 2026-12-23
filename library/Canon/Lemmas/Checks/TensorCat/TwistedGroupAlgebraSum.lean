/-
The twisted group algebra of a subgroup as the sum of the lines of its elements.
-/
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.TensorCat.VecG.TwistedGroupAlgebra

/-!
# `A(L, ψ)` as an algebra on `⊕_{a ∈ L} δ_a`

The book of Etingof, Gelaki, Nikshych and Ostrik, Example 9.7.2, takes the sum of the simple
objects `δ_a`, `a ∈ L`, with the product `⊕ ψ a b • id`, from `δ_a ⊗ δ_b = δ_{ab}` to `δ_{ab}`.
Here `⊕` is any biproduct of the lines, and the identities are the isomorphisms `linesMul`.

* `Checks.TwistedAlgebraSum.incl_tensor_mul`: on the lines of two elements the product of the
  library's algebra is the one of the book.
* `Checks.TwistedAlgebraSum.nonempty_iso`: an algebra on any biproduct of the lines with this
  product is isomorphic to the library's algebra.
-/

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.VecG
open scoped MonObj

namespace Checks.TwistedAlgebraSum

variable {k : Type*} [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The product of two lines is the line of the product. -/
def linesMul (a b : G) : single k ω a ⊗ single k ω b ≅ single k ω (a * b) :=
  monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) 1

variable {ω}

/-- The isomorphism of lines has the entry `1`. -/
theorem mat_linesMul (a b : G) (p : PUnit × PUnit) (q : PUnit) :
    mat (linesMul (k := k) ω a b).hom p q = 1 :=
  (mat_mono_apply (X := single k ω a ⊗ single k ω b) (Y := single k ω (a * b))
    (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1) p q).trans (if_pos (Subsingleton.elim _ _))

/-- The unit of an algebra is determined by its product. -/
theorem one_eq_of_one_mul {C : Type*} [Category C] [MonoidalCategory C] {A : C} [MonObj A]
    {u : 𝟙_ C ⟶ A} (hu : u ▷ A ≫ μ = (λ_ A).hom) : u = η := by
  have h₁ : u ▷ 𝟙_ C ≫ A ◁ η ≫ μ = (ρ_ (𝟙_ C)).hom ≫ u := by
    rw [MonObj.mul_one, rightUnitor_naturality]
  have h₂ : 𝟙_ C ◁ η ≫ u ▷ A ≫ μ = (λ_ (𝟙_ C)).hom ≫ η := by
    rw [hu, leftUnitor_naturality]
  rw [← whisker_exchange_assoc, h₂, unitors_equal] at h₁
  exact (cancel_epi _).1 h₁.symm

/-- Morphisms out of the square of a biproduct agree when they do on the products of two
summands. -/
theorem hom_ext_tensor {C J : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Finite J] {F : J → C} {b : Bicone F} (hb : b.IsBilimit) {Z : C}
    {f g : b.pt ⊗ b.pt ⟶ Z} (h : ∀ x y, (b.ι x ⊗ₘ b.ι y) ≫ f = (b.ι x ⊗ₘ b.ι y) ≫ g) :
    f = g := by
  let _ := Fintype.ofFinite J
  have ht : ∑ x, ∑ y, (b.π x ⊗ₘ b.π y) ≫ (b.ι x ⊗ₘ b.ι y) = 𝟙 (b.pt ⊗ b.pt) := by
    simp_rw [tensorHom_comp_tensorHom, ← tensor_sum, ← sum_tensor, IsBilimit.total hb,
      id_tensorHom_id]
  rw [← Category.id_comp f, ← Category.id_comp g, ← ht]
  simp_rw [Preadditive.sum_comp, Category.assoc, h]

variable {L : Subgroup G} [Finite L] {ψ : L → L → kˣ} (hψ : IsTwistedCochain ω L ψ)

/-- On the lines of two elements `x` and `y` of the subgroup the product of `A(L, ψ)` is `ψ x y`
times the isomorphism onto the line of `x * y`. -/
theorem incl_tensor_mul (x y : L) :
    (incl (subgroupObj ω L) x ⊗ₘ incl (subgroupObj ω L) y) ≫
        (twistedGroupAlgebra ω L ψ hψ).mon.mul =
      (ψ x y : k) • (linesMul ω (x : G) (y : G)).hom ≫ incl (subgroupObj ω L) (x * y) := by
  classical
  let _ := Fintype.ofFinite L
  refine hom_ext fun (p : PUnit × PUnit) (c : L) => ?_
  have hl : mat ((incl (subgroupObj ω L) x ⊗ₘ incl (subgroupObj ω L) y) ≫ twistedMul ω L ψ) p c =
      mat (twistedMul ω L ψ) ((x, y) : L × L) c := by
    rw [mat_comp_apply]
    refine (Fintype.sum_eq_single (α := L × L) (x, y) fun q hq => ?_).trans ?_
    · rw [mat_tensorHom, mat_incl, mat_incl]
      by_cases h1 : x = q.1
      · have h2 : y ≠ q.2 := fun h2 => hq (Prod.ext h1.symm h2.symm)
        rw [if_neg h2, mul_zero, zero_mul]
      · rw [if_neg h1, zero_mul, zero_mul]
    · rw [mat_tensorHom, mat_incl, mat_incl, if_pos rfl, if_pos rfl, one_mul, one_mul]
  have hr : mat ((linesMul ω (x : G) (y : G)).hom ≫ incl (subgroupObj ω L) (x * y)) p c =
      if x * y = c then (1 : k) else 0 := by
    rw [mat_comp_apply]
    refine (Fintype.sum_unique (ι := PUnit) _).trans ?_
    rw [mat_linesMul, one_mul]
    exact mat_incl (subgroupObj ω L) (x * y) c _
  refine hl.trans ((mat_twistedMul ω L ψ (x, y) c).trans ?_)
  refine Eq.trans ?_ (congrArg (fun r => (ψ x y : k) * r) hr.symm)
  rw [mul_ite, mul_one, mul_zero]

/-- An algebra on a biproduct of the lines `δ_a`, `a ∈ L`, whose product sends the lines of `x`
and `y` to that of `x * y` by `ψ x y`, is isomorphic to `A(L, ψ)`. -/
theorem nonempty_iso (b : Bicone fun a : L => single k ω (a : G)) (hb : b.IsBilimit)
    [MonObj b.pt]
    (h : ∀ x y : L, (b.ι x ⊗ₘ b.ι y) ≫ μ =
      (ψ x y : k) • (linesMul ω (x : G) (y : G)).hom ≫ b.ι (x * y)) :
    Nonempty (Mon.mk b.pt ≅ twistedGroupAlgebra ω L ψ hψ) := by
  let A := twistedGroupAlgebra ω L ψ hψ
  let i : ∀ x : L, single k ω (x : G) ⟶ A.X := incl (subgroupObj ω L)
  let e : b.pt ≅ A.X :=
    hb.isColimit.coconePointUniqueUpToIso (decompIsBilimit (subgroupObj ω L)).isColimit
  have he : ∀ x : L, b.ι x ≫ e.hom = i x := fun x =>
    hb.isColimit.comp_coconePointUniqueUpToIso_hom _ ⟨x⟩
  have hi : ∀ x y : L, (i x ⊗ₘ i y) ≫ μ[A.X] =
      (ψ x y : k) • (linesMul ω (x : G) (y : G)).hom ≫ i (x * y) := incl_tensor_mul hψ
  have hmul : μ[b.pt] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[A.X] :=
    hom_ext_tensor hb fun x y => by
      rw [reassoc_of% (h x y), tensorHom_comp_tensorHom_assoc, he, he, hi, Linear.smul_comp,
        Category.assoc, he]
  have hone : η[b.pt] ≫ e.hom = η[A.X] := by
    refine one_eq_of_one_mul ?_
    rw [← cancel_epi (𝟙_ _ ◁ e.hom), whisker_exchange_assoc, leftUnitor_naturality,
      ← MonObj.one_mul, Category.assoc, hmul, MonoidalCategory.tensorHom_def]
    simp
  exact ⟨Mon.mkIso (M := Mon.mk b.pt) (N := A) e hone hmul⟩

end Checks.TwistedAlgebraSum
