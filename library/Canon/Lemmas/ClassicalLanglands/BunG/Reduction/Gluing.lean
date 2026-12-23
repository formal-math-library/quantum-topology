/-
Reductions of a bundle given on two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Transport
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.TwistedGenerators

/-!
# Reductions of a bundle on two charts

A bundle on two charts is given by idempotents `e₀`, `e₁` and, on the overlap, matrices `p`, `q`
with `p q = e₀` and `q p = e₁`.  A reduction is a pair of points of the two algebras of reductions
which transport carries to each other; there are generators of the two algebras for which this
says that the values differ by one power of the coordinate.

* `HopfAlgebra.FrameRing.exists_reductionGenerators`: the generators.
-/

noncomputable section

open TensorProduct Matrix RightComodule RightComodule.IsAlgebraCoaction

universe u

namespace Algebra.EntryAlgebra

variable {k R B : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
  {N : ℕ} (u : Fin N → Fin N → B)

/-- Equal matrices cut out the same algebra. -/
def congr {e e' : Matrix (Fin N) (Fin N) R} (h : e = e') :
    EntryAlgebra k u e ≃ₐ[R] EntryAlgebra k u e' :=
  h ▸ AlgEquiv.refl

/-- A point and its composite with `congr` are the same point. -/
theorem entryPointsEquiv_congr {e e' : Matrix (Fin N) (Fin N) R} (h : e = e') {S : Type u}
    [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (f : EntryAlgebra k u e' →ₐ[R] S) :
    (entryPointsEquiv k u e S (f.comp (congr u h).toAlgHom)).1 =
      (entryPointsEquiv k u e' S f).1 := by
  subst h
  rfl

variable {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- A point of an algebra over the new base, restricted to the old one. -/
theorem entryPointsEquiv_comp_baseChange (e : Matrix (Fin N) (Fin N) R) {T S : Type u}
    [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T] [CommRing S]
    [Algebra k S] [Algebra R S] [Algebra R' S] [IsScalarTower k R S] [IsScalarTower k R' S]
    [IsScalarTower R R' S] (f : T →ₐ[R'] S)
    (a : EntryAlgebra k u (e.map (algebraMap R R')) →ₐ[R'] T) :
    (entryPointsEquiv k u e S
      ((f.restrictScalars R).comp ((a.restrictScalars R).comp (baseChange u e)))).1 =
      (entryPointsEquiv k u (e.map (algebraMap R R')) S (f.comp a)).1 :=
  AlgHom.ext fun b ↦ by
    rw [entryPointsEquiv_apply, entryPointsEquiv_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      baseChange_mk, AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, AlgHom.comp_apply]

end Algebra.EntryAlgebra

namespace HopfAlgebra.FrameRing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {N N' n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
  (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  {C₀ C₁ C : Type u} [CommRing C₀] [Algebra k C₀] [CommRing C₁] [Algebra k C₁] [CommRing C]
  [Algebra k C] [Algebra C₀ C] [Algebra C₁ C] [IsScalarTower k C₀ C] [IsScalarTower k C₁ C]
  {e₀ : Matrix (Fin N) (Fin N) C₀} {e₁ : Matrix (Fin N') (Fin N') C₁}
  {p : Matrix (Fin N) (Fin N') C} {q : Matrix (Fin N') (Fin N) C}

omit [Algebra k C] [IsScalarTower k C₀ C] in
/-- The point of a reduction over a chart, seen over the overlap. -/
theorem entryPointsEquiv_invariantProjection (hpq : p * q = e₀.map (algebraMap C₀ C)) {S : Type u} [CommRing S]
    [Algebra k S] [Algebra C₀ S] [Algebra C S] [IsScalarTower k C₀ S] [IsScalarTower C₀ C S]
    (f₀ : ReductionAlgebra (N := N) hc e₀ →ₐ[C₀] S) (r s : Fin N) :
    (Algebra.entryPointsEquiv k (invariantProjection hc) e₀ S f₀).1 (invariantProjection hc r s) =
      (p.map (algebraMap C S) * q.map (algebraMap C S)) r s := by
  rw [(Algebra.entryPointsEquiv k (invariantProjection hc) e₀ S f₀).2 r s, ← Matrix.map_mul, hpq,
    Matrix.map_apply, Matrix.map_apply, ← IsScalarTower.algebraMap_apply]

include hμ htop in
/-- Generators of the algebras of reductions on two charts, such that two points agree on the
overlap exactly when their values on the generators differ by a power of the coordinate. -/
theorem exists_reductionGenerators [Algebra.FiniteType k H] (he₀ : e₀ * e₀ = e₀)
    (he₁ : e₁ * e₁ = e₁) (hpq : p * q = e₀.map (algebraMap C₀ C))
    (hqp : q * p = e₁.map (algebraMap C₁ C)) {t : C₀} {s : C₁}
    (hts : algebraMap C₀ C t * algebraMap C₁ C s = 1)
    (ht : ∀ c : C, ∃ m : ℕ, ∃ c₀, algebraMap C₀ C c₀ = algebraMap C₀ C t ^ m * c)
    (hs : ∀ c : C, ∃ m : ℕ, ∃ c₁, algebraMap C₁ C c₁ = algebraMap C₁ C s ^ m * c) :
    ∃ (r M : ℕ) (x₀ : Fin r → ReductionAlgebra (N := N) hc e₀)
      (x₁ : Fin r → ReductionAlgebra (N := N') hc e₁),
      Algebra.adjoin C₀ (Set.range x₀) = ⊤ ∧ Algebra.adjoin C₁ (Set.range x₁) = ⊤ ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra C₀ S] [Algebra C₁ S] [Algebra C S]
        [IsScalarTower k C₀ S] [IsScalarTower k C₁ S] [IsScalarTower k C S]
        [IsScalarTower C₀ C S] [IsScalarTower C₁ C S]
        (f₀ : ReductionAlgebra (N := N) hc e₀ →ₐ[C₀] S)
        (f₁ : ReductionAlgebra (N := N') hc e₁ →ₐ[C₁] S),
        transportPoint hc hμ htop _ _ (Algebra.entryPointsEquiv k (invariantProjection hc) e₀ S f₀).1
            (entryPointsEquiv_invariantProjection hc hpq f₀) =
          (Algebra.entryPointsEquiv k (invariantProjection hc) e₁ S f₁).1 ↔
        ∀ l, f₀ (x₀ l) = algebraMap C₀ S t ^ M * f₁ (x₁ l) := by
  have he : p * q * (p * q) = p * q := by rw [hpq, ← Matrix.map_mul, he₀]
  have he' : q * p * (q * p) = q * p := by rw [hqp, ← Matrix.map_mul, he₁]
  let u := invariantProjection (N := N) hc
  let u' := invariantProjection (N := N') hc
  let a₀ : Algebra.EntryAlgebra k u (e₀.map (algebraMap C₀ C)) ≃ₐ[C] ReductionAlgebra hc (p * q) :=
    Algebra.EntryAlgebra.congr u hpq.symm
  let a₁ : Algebra.EntryAlgebra k u' (e₁.map (algebraMap C₁ C)) ≃ₐ[C] ReductionAlgebra hc (p * q) :=
    (Algebra.EntryAlgebra.congr u' hqp.symm).trans (transportEquiv hc hμ htop p q he he')
  let j₀ : ReductionAlgebra (N := N) hc e₀ →ₐ[C₀] ReductionAlgebra hc (p * q) :=
    (a₀.toAlgHom.restrictScalars C₀).comp (Algebra.EntryAlgebra.baseChange u e₀)
  let j₁ : ReductionAlgebra (N := N') hc e₁ →ₐ[C₁] ReductionAlgebra hc (p * q) :=
    (a₁.toAlgHom.restrictScalars C₁).comp (Algebra.EntryAlgebra.baseChange u' e₁)
  have hj₀ : Algebra.adjoin C (Set.range j₀) = ⊤ := by
    rw [show Set.range j₀ = a₀.toAlgHom '' Set.range
        (Algebra.EntryAlgebra.baseChange (k := k) (R' := C) u e₀) from by
          rw [← Set.range_comp]; rfl,
      ← AlgHom.map_adjoin, Algebra.EntryAlgebra.adjoin_range_baseChange, Algebra.map_top,
      AlgHom.range_eq_top]
    exact a₀.surjective
  have hj₁ : Algebra.adjoin C (Set.range j₁) = ⊤ := by
    rw [show Set.range j₁ = a₁.toAlgHom '' Set.range
        (Algebra.EntryAlgebra.baseChange (k := k) (R' := C) u' e₁) from by
          rw [← Set.range_comp]; rfl,
      ← AlgHom.map_adjoin, Algebra.EntryAlgebra.adjoin_range_baseChange, Algebra.map_top,
      AlgHom.range_eq_top]
    exact a₁.surjective
  have := finitePresentation_reductionAlgebra (N := N) hc e₀ hμ
  have := finitePresentation_reductionAlgebra (N := N') hc e₁ hμ
  obtain ⟨r, M, x₀, x₁, hx₀, hx₁, hx⟩ := Algebra.exists_twistedGenerators hts j₀ j₁ ht hs hj₀ hj₁
  refine ⟨r, M, x₀, x₁, hx₀, hx₁, fun S _ _ _ _ _ _ _ _ _ _ f₀ f₁ ↦ ?_⟩
  have hext : ∀ g₀ : ReductionAlgebra (N := N) hc e₀ →ₐ[C₀] S,
      ∃ f : ReductionAlgebra hc (p * q) →ₐ[C] S, ∀ b, f (j₀ b) = g₀ b := fun g₀ ↦ by
    obtain ⟨g, hg⟩ := Algebra.EntryAlgebra.exists_comp_baseChange (R' := C) u e₀ g₀
    refine ⟨g.comp a₀.symm.toAlgHom, fun b ↦ ?_⟩
    exact (congrArg g (a₀.symm_apply_apply _)).trans (hg b)
  rw [← Algebra.exists_glue_iff hts j₀ j₁ hx₁ hx hext f₀ f₁]
  -- the points of a map out of the overlap
  have hP₀ : ∀ f : ReductionAlgebra hc (p * q) →ₐ[C] S,
      (Algebra.entryPointsEquiv k u e₀ S ((f.restrictScalars C₀).comp j₀)).1 =
        (Algebra.entryPointsEquiv k u (p * q) S f).1 := fun f ↦
    (Algebra.EntryAlgebra.entryPointsEquiv_comp_baseChange u e₀ f a₀.toAlgHom).trans
      (Algebra.EntryAlgebra.entryPointsEquiv_congr u hpq.symm f)
  have hP₁ : ∀ f : ReductionAlgebra hc (p * q) →ₐ[C] S,
      (Algebra.entryPointsEquiv k u' e₁ S ((f.restrictScalars C₁).comp j₁)).1 =
        (transportPointsEquiv hc hμ htop p q he he' S
          (Algebra.entryPointsEquiv k u (p * q) S f)).1 := fun f ↦ by
    refine (Algebra.EntryAlgebra.entryPointsEquiv_comp_baseChange u' e₁ f a₁.toAlgHom).trans ?_
    rw [← transportEquiv_spec, ← Algebra.EntryAlgebra.entryPointsEquiv_congr u' hqp.symm]
    exact congrArg (fun g ↦ (Algebra.entryPointsEquiv k u' _ S g).1) (AlgHom.ext fun _ ↦ rfl)
  constructor
  · intro hT
    obtain ⟨f, hf⟩ := hext f₀
    refine ⟨f, hf, fun b ↦ DFunLike.congr_fun ((Algebra.entryPointsEquiv k u' e₁ S).injective
      (Subtype.ext ?_) : (f.restrictScalars C₁).comp j₁ = f₁) b⟩
    rw [hP₁]
    refine Eq.trans ?_ hT
    exact transportPoint_congr hc hμ htop (p.map (algebraMap C S)) (q.map (algebraMap C S))
      (Algebra.entryPointsEquiv k u (p * q) S f).1
      (fun r s ↦ ((Algebra.entryPointsEquiv k u (p * q) S f).2 r s).trans (map_mul_apply _ p q r s))
      rfl rfl (by rw [← hP₀, show (f.restrictScalars C₀).comp j₀ = f₀ from AlgHom.ext hf])
  · rintro ⟨f, hf₀, hf₁⟩
    have h₁ := hP₁ f
    rw [show (f.restrictScalars C₁).comp j₁ = f₁ from AlgHom.ext hf₁] at h₁
    rw [h₁]
    exact transportPoint_congr hc hμ htop (p.map (algebraMap C S)) (q.map (algebraMap C S))
      (Algebra.entryPointsEquiv k u e₀ S f₀).1 (entryPointsEquiv_invariantProjection hc hpq f₀)
      rfl rfl (by rw [← hP₀, show (f.restrictScalars C₀).comp j₀ = f₀ from AlgHom.ext hf₀])
      (hφ' := fun r s ↦
        ((Algebra.entryPointsEquiv k u (p * q) S f).2 r s).trans (map_mul_apply _ p q r s))

end HopfAlgebra.FrameRing
