import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct

/-!
# Products of fixed points of orthogonal spectra

A bimorphism of orthogonal `G`-spectra, for a finite group `G`, restricts to bimorphisms of the
fixed points and of the geometric fixed points.

## Main definitions

* `ComplementaryLemmas.GeometricProducts.GBimorphism`: the bimorphisms of orthogonal `G`-spectra.
* `ComplementaryLemmas.GeometricProducts.ProductFunctor`: the functors that take them to bimorphisms.
* `ComplementaryLemmas.GeometricProducts.fixedPointsProduct`: the products of fixed points.
* `ComplementaryLemmas.GeometricProducts.geometricProduct`: the products of geometric fixed points.
-/

namespace ComplementaryLemmas.GeometricProducts

universe u v

open CategoryTheory OrthogonalSpectrum OrthogonalSpectrum.RegularRep Topology
open scoped Matrix

noncomputable section

variable {G : Type v} [Group G]

/-- A bimorphism of orthogonal `G`-spectra: a bimorphism of the orthogonal spectra that commutes
with the actions of `G`. -/
structure GBimorphism (X Y Z : GSpectrum.{u} G) extends Bimorphism X.V Y.V Z.V where
  map_ρ (g : G) {n m k : ℕ} (h : n + m = k) (x : X.V.X n) (y : Y.V.X m) :
    (Z.ρ g).f k (map n m k h x y) = map n m k h ((X.ρ g).f n x) ((Y.ρ g).f m y)

/-- Products on a functor from orthogonal `G`-spectra to orthogonal spectra: it takes bimorphisms of
orthogonal `G`-spectra to bimorphisms, naturally. -/
structure ProductFunctor (F : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u}) where
  /-- The products. -/
  mul {X Y Z : GSpectrum.{u} G} (b : GBimorphism X Y Z) : Bimorphism (F.obj X) (F.obj Y) (F.obj Z)
  natural {X Y Z X' Y' Z' : GSpectrum.{u} G} {b : GBimorphism X Y Z} {b' : GBimorphism X' Y' Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {e : Z ⟶ Z'} (he : ∀ n m k h x y, e.hom.f k (b.map n m k h x y) =
      b'.map n m k h (f.hom.f n x) (g.hom.f m y)) {n m k : ℕ} (h : n + m = k) (x : (F.obj X).X n)
    (y : (F.obj Y).X m) : (F.map e).f k ((mul b).map n m k h x y) =
      (mul b').map n m k h ((F.map f).f n x) ((F.map g).f m y)

theorem kContinuous_codRestrict {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    (hf : KContinuous.{u} f) {s : B → Prop} (hs : ∀ a, s (f a)) :
    KContinuous.{u} fun a => (⟨f a, hs a⟩ : Subtype s) :=
  fun _ g => (hf g).subtype_mk _

theorem kContinuous_prodMap_val {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A × B → C} (hf : KContinuous.{u} f) (s : A → Prop) (t : B → Prop) :
    KContinuous.{u} fun p : Subtype s × Subtype t => f (p.1.1, p.2.1) :=
  hf.comp (continuous_subtype_val.prodMap continuous_subtype_val).continuousGeneratedBy

/-- The products of the fixed points under a subgroup. -/
def fixedPointsProduct (H : Subgroup G) : ProductFunctor.{u} (fixedPoints H) where
  mul b :=
    { map n m k h x y := ⟨b.map n m k h x.1 y.1, fun g hg => (b.map_ρ g h x.1 y.1).trans
        (congrArg₂ (b.map n m k h) (x.2 g hg) (y.2 g hg))⟩
      continuous_map n m k h :=
        kContinuous_codRestrict (kContinuous_prodMap_val (b.continuous_map n m k h) _ _) _
      map_base n m k h x y :=
        ⟨Subtype.ext (b.map_base n m k h x.1 y.1).1, Subtype.ext (b.map_base n m k h x.1 y.1).2⟩
      map_equivariant n m k h A B C hC x y :=
        Subtype.ext (b.map_equivariant n m k h A B C hC x.1 y.1)
      map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y u :=
        Subtype.ext (b.map_σ_right n m p q k l h₁ h₂ h₃ h₄ x.1 y.1 u)
      map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y u :=
        Subtype.ext (b.map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x.1 y.1 u) }
  natural he n m k h x y := Subtype.ext (he n m k h x.1 y.1)

theorem add_mul_eq {n m k : ℕ} (h : n + m = k) (N : ℕ) : n * N + m * N = k * N := by
  rw [← h, Nat.add_mul]

/-- The coordinates of a sum of tensor products with `ℝᴺ`. -/
theorem append_finProdFinEquiv {n m k N : ℕ} (h : n + m = k) (a : Fin (n * N) → ℝ)
    (b : Fin (m * N) → ℝ) (s : Fin N) :
    (fun i => (Fin.append a b ∘ Fin.cast (add_mul_eq h N).symm) (finProdFinEquiv (i, s))) =
      Fin.append (fun i => a (finProdFinEquiv (i, s))) (fun i => b (finProdFinEquiv (i, s))) ∘
        Fin.cast h.symm := by
  subst h
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have e : Fin.cast (add_mul_eq rfl N).symm (finProdFinEquiv (Fin.castAdd m i, s)) =
        Fin.castAdd (m * N) (finProdFinEquiv (i, s)) := Fin.ext rfl
    simp only [Function.comp_apply, e, Fin.append_left, Fin.cast_eq_self]
  · have e : Fin.cast (add_mul_eq rfl N).symm (finProdFinEquiv (Fin.natAdd n i, s)) =
        Fin.natAdd (n * N) (finProdFinEquiv (i, s)) := Fin.ext (by
      simp [Nat.add_mul, Nat.mul_comm N]
      omega)
    simp only [Function.comp_apply, e, Fin.append_right, Fin.cast_eq_self]

omit [Group G] in
theorem tensorOne_mulVec {l : ℕ} (C : Matrix.orthogonalGroup (Fin l) ℝ)
    (w : Fin (l * Nat.card G) → ℝ) (i : Fin l) (s : Fin (Nat.card G)) :
    ((tensorOne G l C).1 *ᵥ w) (finProdFinEquiv (i, s)) =
      (C.1 *ᵥ fun i => w (finProdFinEquiv (i, s))) i := by
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [tensorOne, Matrix.one_apply]

omit [Group G] in
theorem tensorOne_mulVec_append {n m p q k l : ℕ} (h₁ : n + p = q) (h₂ : q + m = l)
    (h₃ : n + m = k) (h₄ : k + p = l) (C : Matrix.orthogonalGroup (Fin l) ℝ)
    (hC : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ), C.1 *ᵥ
      (Fin.append (Fin.append a b ∘ Fin.cast h₃.symm) c ∘ Fin.cast h₄.symm) =
        Fin.append (Fin.append a c ∘ Fin.cast h₁.symm) b ∘ Fin.cast h₂.symm)
    (a : Fin (n * Nat.card G) → ℝ) (b : Fin (m * Nat.card G) → ℝ)
    (c : Fin (p * Nat.card G) → ℝ) : (tensorOne G l C).1 *ᵥ
      (Fin.append (Fin.append a b ∘ Fin.cast (add_mul_eq h₃ _).symm) c ∘
        Fin.cast (add_mul_eq h₄ _).symm) =
      Fin.append (Fin.append a c ∘ Fin.cast (add_mul_eq h₁ _).symm) b ∘
        Fin.cast (add_mul_eq h₂ _).symm := by
  funext j
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [tensorOne_mulVec, append_finProdFinEquiv h₄, append_finProdFinEquiv h₃, hC]
  refine (congrFun ?_ i).trans (congrFun (append_finProdFinEquiv h₂ _ b s).symm i)
  rw [append_finProdFinEquiv h₁]

variable [Finite G]

/-- The products of the geometric fixed points: the restriction of the products of the levels
`X(ℝⁿ ⊗ ρ)` and `Y(ℝᵐ ⊗ ρ)`. -/
def geometricProduct : ProductFunctor.{u} (fixedPointFunctor G) where
  mul b :=
    { map n m k h x y := ⟨b.map _ _ _ (add_mul_eq h _) x.1 y.1, fun g => by
        rw [b.map_ρ, ← b.map_equivariant _ _ _ _ (regularMatrix G n g) (regularMatrix G m g)
          (regularMatrix G k g) (regularMatrix_block G h _ g), x.2 g, y.2 g]⟩
      continuous_map n m k h :=
        kContinuous_codRestrict (kContinuous_prodMap_val (b.continuous_map _ _ _ _) _ _) _
      map_base n m k h x y :=
        ⟨Subtype.ext (b.map_base _ _ _ _ x.1 y.1).1, Subtype.ext (b.map_base _ _ _ _ x.1 y.1).2⟩
      map_equivariant n m k h A B C hC x y :=
        Subtype.ext (b.map_equivariant _ _ _ _ (tensorOne G n A) (tensorOne G m B)
          (tensorOne G k C) (tensorOne_block G h _ A B C hC) x.1 y.1)
      map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y u :=
        Subtype.ext (b.map_σ_right _ _ _ _ _ _ _ _ _ _ x.1 y.1 _)
      map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y u :=
        Subtype.ext (b.map_σ_left _ _ _ _ _ _ _ _ _ _ (tensorOne G l C)
          (tensorOne_mulVec_append h₁ h₂ h₃ h₄ C hC) x.1 y.1 _) }
  natural he n m k h x y := Subtype.ext (he _ _ _ _ x.1 y.1)

end

end ComplementaryLemmas.GeometricProducts
