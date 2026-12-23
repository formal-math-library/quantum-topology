import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra
import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Global

/-!
# Values of horizontal sections at points of the line

Let `X` be the affine line over `k`.  The functions on the graph of a point `b` of `X` with values
in `B` are the elements of `B`, so that a horizontal section over a formal completion that contains
the graph has a value at `b`.

## Main results

* `ComplementaryLemmas.HorizontalSection.value_map`, `ComplementaryLemmas.HorizontalSection.value_add`
* `ComplementaryLemmas.HorizontalSection.existsUnique_value`
-/

universe u

open TensorProduct Polynomial AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.HorizontalSection

variable {k : Type u} [CommRing k] {B B' A : Type u} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] [CommRing A] [Algebra k[X] A] {nabla : Derivation k k[X] k[X] → A → A}
  {I : Ideal (k[X] ⊗[k] B)} {I' : Ideal (k[X] ⊗[k] B')}

variable (k) in
/-- The functions on the graph of a point of the line are functions on the base. -/
def evalGraph (b : B) : (k[X] ⊗[k] B) ⧸ Ideal.span {graphFun k b} →+* B :=
  Ideal.Quotient.lift _ (evalPoint k b).toRingHom fun y hy => by
    rw [← ker_evalPoint] at hy
    exact hy

/-- A function on the graph is the pullback of its value. -/
theorem eq_mk_evalGraph (b : B) (y : (k[X] ⊗[k] B) ⧸ Ideal.span {graphFun k b}) :
    y = Ideal.Quotient.mk _ (1 ⊗ₜ evalGraph k b y) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (graphFun_dvd_sub b y))

/-- On the graph of a point, the coordinate of the line is the coordinate of the point. -/
theorem mk_tmul_one (b : B) (p : k[X]) :
    Ideal.Quotient.mk (Ideal.span {graphFun k b}) (p ⊗ₜ 1) =
      Ideal.Quotient.mk _ (1 ⊗ₜ aeval b p) := by
  refine (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (graphFun_dvd_sub b _))).trans ?_
  rw [evalPoint, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]

/-- The value of a horizontal section at a point of the line. -/
def value (s : HorizontalSection nabla B I) (b : B)
    (h : I ≤ (Ideal.span {graphFun k b}).radical) : A →+* B :=
  (evalGraph k b).comp (s.toFun _ h).toRingHom

/-- The value is determined by the section over the graph. -/
theorem value_eq_iff (s : HorizontalSection nabla B I) {b : B}
    (h : I ≤ (Ideal.span {graphFun k b}).radical) {a : A} {v : B} :
    s.value b h a = v ↔ s.toFun _ h a = Ideal.Quotient.mk _ (1 ⊗ₜ v) :=
  (injective_mk_tmul b).eq_iff.symm.trans (Eq.congr_left (eq_mk_evalGraph b (s.toFun _ h a)).symm)

/-- The section over the graph is determined by the value. -/
theorem toFun_eq_value (s : HorizontalSection nabla B I) {b : B}
    (h : I ≤ (Ideal.span {graphFun k b}).radical) (a : A) :
    s.toFun _ h a = Ideal.Quotient.mk _ (1 ⊗ₜ s.value b h a) :=
  (s.value_eq_iff h).1 rfl

/-- The value of a section at a point lies over the point. -/
theorem value_algebraMap (s : HorizontalSection nabla B I) {b : B}
    (h : I ≤ (Ideal.span {graphFun k b}).radical) (p : k[X]) :
    s.value b h (algebraMap k[X] A p) = aeval b p :=
  (s.value_eq_iff h).2 (((s.toFun _ h).commutes p).trans (mk_tmul_one b p))

/-- Values are compatible with a change of the base. -/
theorem value_map (s : HorizontalSection nabla B I) (φ : B →ₐ[k] B')
    (hI : I ≤ I'.comap (baseChange (R := k[X]) φ)) {b : B}
    (h : I ≤ (Ideal.span {graphFun k b}).radical)
    (h' : I' ≤ (Ideal.span {graphFun k (φ b)}).radical) (a : A) :
    (s.map φ hI).value (φ b) h' a = φ (s.value b h a) := by
  rw [value_eq_iff]
  have hle : Ideal.span {graphFun k b} ≤
      (Ideal.span {graphFun k (φ b)}).comap (baseChange (R := k[X]) φ) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    refine Ideal.mem_span_singleton.2 (dvd_of_eq ?_)
    simp [graphFun]
  have hJ : I ≤ ((Ideal.span {graphFun k (φ b)}).comap (baseChange (R := k[X]) φ)).radical :=
    h.trans (Ideal.radical_mono hle)
  have e : s.toFun _ hJ a = Ideal.Quotient.mk _ (1 ⊗ₜ s.value b h a) := by
    rw [← s.compatible h hJ hle, toFun_eq_value s h]
    rfl
  refine (map_toFun_eq_mk s φ hI hJ h' le_rfl e).trans ?_
  simp

/-- Parallel transport to an infinitesimally near point. -/
theorem value_add [Algebra ℚ k] (s : HorizontalSection nabla B I) {b ε : B} (hε : ε ^ 2 = 0)
    (h : I ≤ (Ideal.span {graphFun k b}).radical)
    (h' : I ≤ (Ideal.span {graphFun k (b + ε)}).radical) (a : A) :
    s.value (b + ε) h' a = s.value b h a + ε * s.value b h (nabla derivative' a) :=
  (s.value_eq_iff h').2
    (s.toFun_graph_add hε h h' (s.toFun_eq_value h a) (s.toFun_eq_value h _))

/-- The values of a global horizontal section. -/
theorem ofHorizontal_value (f : A →ₐ[k[X]] k[X]) (hf : ∀ θ a, f (nabla θ a) = θ (f a)) {b : B}
    (h : I ≤ (Ideal.span {graphFun k b}).radical) (a : A) :
    (ofHorizontal I f hf).value b h a = aeval b (f a) :=
  (value_eq_iff _ h).2 (mk_tmul_one b (f a))

/-- A vector field on the line is a multiple of the derivative. -/
theorem derivation_apply (θ : Derivation k k[X] k[X]) (p : k[X]) : θ p = θ X * derivative p := by
  have h : θ = mkDerivation k (θ X) := derivation_ext (by simp)
  rw [h, mkDerivation_apply, mkDerivation_X, smul_eq_mul, mul_comm]

variable [Algebra k A] [IsScalarTower k k[X] A]

/-- A connection over the line is given by its value at the derivative. -/
theorem connection_apply (c : FlatConnection k k[X] A) (θ : Derivation k k[X] k[X]) (a : A) :
    c θ a = θ X • c derivative' a := by
  have e : θ = θ X • derivative' := derivation_ext (by simp)
  have e' := c.map_smul_apply (θ X) derivative'
  rw [← e] at e'
  rw [e']
  exact (Algebra.smul_def (θ X) _).symm

/-- Every value over a point of the line belongs to a unique horizontal section along its graph. -/
theorem existsUnique_value [Algebra ℚ k] (c : FlatConnection k k[X] A) {b : B}
    (h : I ≤ (Ideal.span {graphFun k b}).radical) (h' : graphFun k b ∈ I.radical) (φ : A →+* B)
    (hφ : ∀ p, φ (algebraMap k[X] A p) = aeval b p) :
    ∃! s : HorizontalSection (fun θ => c θ) B I, s.value b h = φ := by
  let ψ : A →ₐ[k[X]] (k[X] ⊗[k] B) ⧸ Ideal.span {graphFun k b} :=
    { (Ideal.Quotient.mk (Ideal.span {graphFun k b})).comp
        (Algebra.TensorProduct.includeRight.toRingHom.comp φ) with
      commutes' p := by
        change Ideal.Quotient.mk _ (1 ⊗ₜ φ (algebraMap k[X] A p)) = _
        rw [hφ, ← mk_tmul_one]
        rfl }
  have hψ (s : HorizontalSection (fun θ => c θ) B I) : s.toFun _ h = ψ ↔ s.value b h = φ :=
    AlgHom.ext_iff.trans
      ((forall_congr' fun a => (s.value_eq_iff h).symm).trans RingHom.ext_iff.symm)
  simp only [← hψ]
  exact (bijective_toFun_graph (nabla := fun θ => c θ) h h' (fun a a' => map_add _ a a')
    (fun a a' => (c derivative').leibniz a a') (fun r => (c.apply_lie r derivative').symm)
    (connection_apply c)).existsUnique ψ

end ComplementaryLemmas.HorizontalSection
