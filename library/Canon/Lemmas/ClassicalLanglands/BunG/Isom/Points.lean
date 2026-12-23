/-
Pairs of points of algebras on two charts are represented by an affine scheme.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.TwistSections
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Pairs of points on two charts

Let `B₀`, `B₁` be algebras over `R ⊗ A₀`, `R ⊗ A₁` for the charts `A₀`, `A₁` of a two-chart curve,
with generators `x₀`, `x₁`.  The pairs of points with values in `S ⊗ A₀` and `S ⊗ A₁` whose values
at the generators differ by the `N`th power of the coordinate are the `S`-points of an `R`-algebra,
a quotient of the polynomials in the coordinates of the sections of the twist by `N`, so of finite
type over `R`.

## Main results

* `ClassicalLanglands.BunG.exists_pointsAlgebra`: the representing algebra.
-/

noncomputable section

universe u

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace ClassicalLanglands.BunG

variable {k : Type u} [Field k]

/-- Coordinates with respect to a basis commute with change of the coefficient ring. -/
theorem repr_map_apply {ι : Type*} {S T A : Type u} [CommRing S] [Algebra k S] [CommRing T]
    [Algebra k T] [CommRing A] [Algebra k A] (b : Module.Basis ι k A) (g : S →ₐ[k] T)
    (z : S ⊗[k] A) (i : ι) :
    (Algebra.TensorProduct.basis T b).repr (Algebra.TensorProduct.map g (AlgHom.id k A) z) i =
      g ((Algebra.TensorProduct.basis S b).repr z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s a => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

section Chart

variable {A P R B S : Type u} [CommRing A] [Algebra k A] [CommRing P] [Algebra k P] [CommRing R]
  [Algebra k R] [CommRing B] [Algebra (R ⊗[k] A) B] [CommRing S] [Algebra k S] {r : ℕ}

/-- Evaluation of polynomials over a chart at elements over the coefficient algebra. -/
def chartEval (c : R →ₐ[k] P) (z : Fin r → P ⊗[k] A) :
    MvPolynomial (Fin r) (R ⊗[k] A) →+* P ⊗[k] A :=
  MvPolynomial.eval₂Hom (Algebra.TensorProduct.map c (AlgHom.id k A)).toRingHom z

/-- If the coordinates of the relations between the generators vanish modulo an ideal, the
generators can be sent to the given elements modulo it. -/
theorem exists_point_of_coords_mem {ι : Type*} (b : Module.Basis ι k A) (c : R →ₐ[k] P)
    (z : Fin r → P ⊗[k] A) (x : Fin r → B)
    (hx : Algebra.adjoin (R ⊗[k] A) (Set.range x) = ⊤) (I : Ideal P)
    (hI : ∀ q, MvPolynomial.aeval x q = 0 →
      ∀ i, (Algebra.TensorProduct.basis P b).repr (chartEval c z q) i ∈ I) :
    ∃ e : B →+* (P ⧸ I) ⊗[k] A,
      (∀ a, e (algebraMap (R ⊗[k] A) B a) =
        Algebra.TensorProduct.map ((Ideal.Quotient.mkₐ k I).comp c) (AlgHom.id k A) a) ∧
      ∀ l, e (x l) = Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k A) (z l) := by
  let π := (MvPolynomial.aeval (R := R ⊗[k] A) x).toRingHom
  let m := (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k A)).toRingHom
  have hπ : Function.Surjective π := fun y ↦ by
    have hy : y ∈ (MvPolynomial.aeval (R := R ⊗[k] A) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hx]
      exact Algebra.mem_top
    exact hy
  have hk : RingHom.ker π ≤ RingHom.ker (m.comp (chartEval c z)) := fun q hq ↦ by
    refine (Algebra.TensorProduct.basis (P ⧸ I) b).repr.injective (Finsupp.ext fun i ↦ ?_)
    rw [map_zero, Finsupp.zero_apply]
    exact (repr_map_apply b _ (chartEval c z q) i).trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (hI q hq i))
  let e := π.liftOfSurjective hπ ⟨m.comp (chartEval c z), hk⟩
  have he : ∀ q, e (π q) = m (chartEval c z q) :=
    fun q ↦ RingHom.liftOfRightInverse_comp_apply _ _ _ _ q
  refine ⟨e, fun a ↦ ?_, fun l ↦ by simpa [π, m, chartEval] using he (MvPolynomial.X l)⟩
  have := he (MvPolynomial.C a)
  simp only [π, m, chartEval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
    MvPolynomial.eval₂Hom_C] at this
  rw [this, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

/-- A map of coefficients under which the elements become the values of a point at the generators
carries evaluation to the point, so it kills the coordinates of the relations. -/
theorem map_chartEval (c : R →ₐ[k] P) (z : Fin r → P ⊗[k] A) (x : Fin r → B) {f : R →ₐ[k] S}
    (g : P →ₐ[k] S) (hc : g.comp c = f) (φ : B →+* S ⊗[k] A)
    (hφ : ∀ a, φ (algebraMap _ B a) = Algebra.TensorProduct.map f (AlgHom.id k A) a)
    (hz : ∀ l, Algebra.TensorProduct.map g (AlgHom.id k A) (z l) = φ (x l))
    (q : MvPolynomial (Fin r) (R ⊗[k] A)) :
    Algebra.TensorProduct.map g (AlgHom.id k A) (chartEval c z q) =
      φ (MvPolynomial.aeval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, hφ, chartEval, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hc, AlgHom.comp_id]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X]
    rw [show chartEval c z (MvPolynomial.X i) = z i from MvPolynomial.eval₂Hom_X' _ _ _, hz]

end Chart

variable {C : TwoChartCurve k} {R B₀ B₁ : Type u} [CommRing R] [Algebra k R] [CommRing B₀]
  [Algebra (R ⊗[k] C.A₀) B₀] [CommRing B₁] [Algebra (R ⊗[k] C.A₁) B₁]

/-- The pairs of points of two algebras on two charts whose values at chosen generators differ by
a power of the coordinate on the overlap are represented by an algebra over the parameters. -/
theorem exists_pointsAlgebra (N : ℕ) {r : ℕ} (x₀ : Fin r → B₀)
    (hx₀ : Algebra.adjoin (R ⊗[k] C.A₀) (Set.range x₀) = ⊤)
    (x₁ : Fin r → B₁) (hx₁ : Algebra.adjoin (R ⊗[k] C.A₁) (Set.range x₁) = ⊤) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra k W) (ι : R →ₐ[k] W)
      (e₀ : B₀ →+* W ⊗[k] C.A₀) (e₁ : B₁ →+* W ⊗[k] C.A₁),
      ι.toRingHom.FiniteType ∧
      (∀ b, e₀ (algebraMap _ B₀ b) = Algebra.TensorProduct.map ι (AlgHom.id k C.A₀) b) ∧
      (∀ b, e₁ (algebraMap _ B₁ b) = Algebra.TensorProduct.map ι (AlgHom.id k C.A₁) b) ∧
      (∀ l, C.res₀ W (e₀ (x₀ l)) = (C.coord W : W ⊗[k] C.A) ^ N * C.res₁ W (e₁ (x₁ l))) ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (g₀ : B₀ →+* S ⊗[k] C.A₀)
        (g₁ : B₁ →+* S ⊗[k] C.A₁),
        (∀ b, g₀ (algebraMap _ B₀ b) = Algebra.TensorProduct.map f (AlgHom.id k C.A₀) b) →
        (∀ b, g₁ (algebraMap _ B₁ b) = Algebra.TensorProduct.map f (AlgHom.id k C.A₁) b) →
        (∀ l, C.res₀ S (g₀ (x₀ l)) = (C.coord S : S ⊗[k] C.A) ^ N * C.res₁ S (g₁ (x₁ l))) →
        ∃! g : W →ₐ[k] S, g.comp ι = f ∧
          (∀ b, Algebra.TensorProduct.map g (AlgHom.id k C.A₀) (e₀ b) = g₀ b) ∧
          ∀ b, Algebra.TensorProduct.map g (AlgHom.id k C.A₁) (e₁ b) = g₁ b := by
  have := C.finite_twistKer N
  let bV := Module.finBasis k (C.twistKer N)
  let b₀ := Module.Basis.ofVectorSpace k C.A₀
  let b₁ := Module.Basis.ofVectorSpace k C.A₁
  let P := MvPolynomial (Fin r × Fin (Module.finrank k (C.twistKer N))) R
  let c : R →ₐ[k] P := IsScalarTower.toAlgHom k R P
  let z₀ (l : Fin r) : P ⊗[k] C.A₀ :=
    ∑ a, MvPolynomial.X (l, a) ⊗ₜ[k] (bV a : C.A₀ × C.A₁).1
  let z₁ (l : Fin r) : P ⊗[k] C.A₁ :=
    ∑ a, MvPolynomial.X (l, a) ⊗ₜ[k] (bV a : C.A₀ × C.A₁).2
  let I : Ideal P := Ideal.span
    ({p | ∃ q, MvPolynomial.aeval x₀ q = 0 ∧
        ∃ i, (Algebra.TensorProduct.basis P b₀).repr (chartEval c z₀ q) i = p} ∪
      {p | ∃ q, MvPolynomial.aeval x₁ q = 0 ∧
        ∃ i, (Algebra.TensorProduct.basis P b₁).repr (chartEval c z₁ q) i = p})
  obtain ⟨e₀, hC₀, hX₀⟩ := exists_point_of_coords_mem b₀ c z₀ x₀ hx₀ I
    fun q hq i ↦ Ideal.subset_span (.inl ⟨q, hq, i, rfl⟩)
  obtain ⟨e₁, hC₁, hX₁⟩ := exists_point_of_coords_mem b₁ c z₁ x₁ hx₁ I
    fun q hq i ↦ Ideal.subset_span (.inr ⟨q, hq, i, rfl⟩)
  let mk : P →ₐ[k] P ⧸ I := Ideal.Quotient.mkₐ k I
  have hfin : (mk.comp c).toRingHom.FiniteType := RingHom.FiniteType.comp_surjective
    (f := c.toRingHom) (g := mk.toRingHom) (RingHom.finiteType_algebraMap.2 inferInstance)
    Ideal.Quotient.mk_surjective
  refine ⟨P ⧸ I, inferInstance, inferInstance, mk.comp c, e₀, e₁, hfin, hC₀, hC₁, fun l ↦ ?_,
    fun S _ _ f g₀ g₁ hg₀ hg₁ hglue ↦ ?_⟩
  · simp [hX₀, hX₁, z₀, z₁, fun a ↦ C.mem_twistKer.1 (bV a).2, Finset.mul_sum,
      TwoChartCurve.coord, Algebra.TensorProduct.tmul_pow]
  choose s hs huniq using fun l ↦
    C.existsUnique_twistCoeff bV (g₀ (x₀ l)) (g₁ (x₁ l)) (hglue l)
  let _ : Algebra R S := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let g' : P →ₐ[k] S := (MvPolynomial.aeval fun p ↦ s p.1 p.2).restrictScalars k
  have hg'C : g'.comp c = f := AlgHom.ext fun x ↦ MvPolynomial.aeval_C _ x
  have hg'X : ∀ l a, g' (MvPolynomial.X (l, a)) = s l a := fun l a ↦ MvPolynomial.aeval_X _ _
  have h₀ := map_chartEval c z₀ x₀ g' hg'C g₀ hg₀ fun l ↦ by simp [z₀, hg'X, (hs l).1]
  have h₁ := map_chartEval c z₁ x₁ g' hg'C g₁ hg₁ fun l ↦ by simp [z₁, hg'X, (hs l).2]
  have hI : I ≤ RingHom.ker g' := by
    refine Ideal.span_le.2 ?_
    rintro p (⟨q, hq, i, rfl⟩ | ⟨q, hq, i, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
    · simp [← repr_map_apply, h₀, hq]
    · simp [← repr_map_apply, h₁, hq]
  let g : P ⧸ I →ₐ[k] S := Ideal.Quotient.liftₐ I g' fun p hp ↦ hI hp
  have hgmk : g.comp mk = g' := AlgHom.ext fun _ ↦ rfl
  have hι : g.comp (mk.comp c) = f := by rw [← AlgHom.comp_assoc, hgmk, hg'C]
  refine ⟨g, ⟨hι, fun b ↦ ?_, fun b ↦ ?_⟩, fun h ⟨hhι, hh₀, hh₁⟩ ↦ ?_⟩
  · have hb : b ∈ Algebra.adjoin (R ⊗[k] C.A₀) (Set.range x₀) := hx₀ ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | algebraMap a =>
      rw [hC₀, hg₀, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hι]
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rw [hX₀, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hgmk]
      simp [z₀, hg'X, (hs l).1]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  · have hb : b ∈ Algebra.adjoin (R ⊗[k] C.A₁) (Set.range x₁) := hx₁ ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | algebraMap a =>
      rw [hC₁, hg₁, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hι]
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rw [hX₁, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hgmk]
      simp [z₁, hg'X, (hs l).2]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  refine Ideal.Quotient.algHom_ext k (AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext
    (fun x ↦ ?_) fun ⟨l, a⟩ ↦ ?_))
  · calc h (mk (MvPolynomial.C x)) = f x := DFunLike.congr_fun hhι x
      _ = g (mk (MvPolynomial.C x)) := (DFunLike.congr_fun hι x).symm
  · refine Eq.trans ?_ (hg'X l a).symm
    refine congrFun (huniq l (fun a ↦ h (mk (MvPolynomial.X (l, a)))) ⟨?_, ?_⟩) a
    · rw [← hh₀, hX₀]
      simp [z₀, mk]
    · rw [← hh₁, hX₁]
      simp [z₁, mk]

end ClassicalLanglands.BunG
