import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.LowGenus
import Canon.Lemmas.SharedLemmasB.ToricConifold
import Canon.Lemmas.GopakumarVafa.ConifoldInvariants
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finset.Insert
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The resolved conifold: its curve, cohomology, homology, effective classes and charts
-/

namespace GromovWitten.ResolvedConifoldSanity

open ToricTriangulation

/-- The normal bundle of the zero section is `O(-1) ⊕ O(-1)`. -/
theorem conifold_normalDegree : conifoldCurve.normalDegree = (-1, -1) := by decide

/-- The zero section is the diagonal between `(1, 0)` and `(0, 1)`, between the triangles with the
opposite corners `(0, 0)` and `(1, 1)`; the orientation plays no part. -/
theorem conifoldCurve_ends :
    ({conifoldCurve.start, conifoldCurve.finish} : Finset (ℤ × ℤ)) = {(1, 0), (0, 1)} ∧
      ({resolvedConifold.apex conifoldCurve.source, resolvedConifold.apex conifoldCurve.target} :
        Finset (ℤ × ℤ)) = {(0, 0), (1, 1)} := by
  decide

/-- The zero section meets the four divisors in `1, 1, -1, -1` points. -/
theorem conifoldClass_apply (d : ℕ) :
    conifoldClass d (0, 0) = d ∧ conifoldClass d (1, 1) = d ∧
      conifoldClass d (1, 0) = -d ∧ conifoldClass d (0, 1) = -d := by
  simp [conifoldClass, curveClass, conifoldCurve, resolvedConifold, conifoldVertex,
    InteriorSide.source, InteriorSide.target, InteriorSide.start, InteriorSide.finish,
    InteriorSide.normalDegree, InteriorSide.framing, apex, planeDet]

/-- Different degrees are different classes. -/
theorem conifoldClass_injective : Function.Injective conifoldClass := fun a b h => by
  have := (conifoldClass_apply a).1
  rw [h, (conifoldClass_apply b).1] at this
  exact_mod_cast this.symm

/-- The zero section, up to orientation, is the only compact invariant curve. -/
theorem interiorSide_eq (e : resolvedConifold.InteriorSide) :
    e = conifoldCurve ∨ e = conifoldCurve.swap := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h⟩ := e
  have key : ∀ (σ τ : Fin 2) (i j : Fin 3), conifoldVertex σ i = conifoldVertex τ (j + 1) →
      conifoldVertex σ (i + 1) = conifoldVertex τ j →
      (σ = 0 ∧ i = 1 ∧ τ = 1 ∧ j = 1) ∨ (σ = 1 ∧ i = 1 ∧ τ = 0 ∧ j = 1) := by decide
  rcases key σ τ i j h.1 h.2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The other diagonal and the four edges of the square carry no compact curve. -/
theorem interiorSide_ends (e : resolvedConifold.InteriorSide) :
    ({e.start, e.finish} : Finset (ℤ × ℤ)) = {(1, 0), (0, 1)} ∧
      ({e.start, e.finish} : Finset (ℤ × ℤ)) ≠ {(0, 0), (1, 1)} ∧
      ({e.start, e.finish} : Finset (ℤ × ℤ)) ≠ {(0, 0), (1, 0)} := by
  rcases interiorSide_eq e with rfl | rfl <;> decide

/-- The choice of an orientation is harmless: the reversed side has the same normal bundle, framing
and class. -/
theorem conifoldCurve_swap :
    conifoldCurve.swap.normalDegree = conifoldCurve.normalDegree ∧
      conifoldCurve.swap.framing = conifoldCurve.framing ∧
      curveClass conifoldCurve.swap = curveClass conifoldCurve := by
  refine ⟨by decide, by decide, ?_⟩
  simp [curveClass, conifoldCurve, resolvedConifold, conifoldVertex, InteriorSide.swap,
    InteriorSide.source, InteriorSide.target, InteriorSide.start, InteriorSide.finish,
    InteriorSide.normalDegree, InteriorSide.framing, apex, planeDet]
  abel

/-- The divisors at the ends of the diagonal meet the zero section negatively, those at the other
two corners positively, as on `O(-1) ⊕ O(-1)` over `ℙ¹`. -/
theorem curveClass_signs :
    curveClass conifoldCurve (1, 0) = -1 ∧ curveClass conifoldCurve (0, 1) = -1 ∧
      curveClass conifoldCurve (0, 0) = 1 ∧ curveClass conifoldCurve (1, 1) = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := conifoldClass_apply 1
  simp only [conifoldClass, one_smul, Nat.cast_one] at h0 h1 h2 h3
  exact ⟨h2, h3, h0, h1⟩

/-- Both orientations have the same class, so the effective classes are the `d [ℙ¹]`. -/
theorem invariantCurveMonoid_eq :
    (resolvedConifold.invariantCurveMonoid : Set (ℤ × ℤ →₀ ℤ)) = Set.range conifoldClass := by
  have hswap : curveClass conifoldCurve.swap = curveClass conifoldCurve := by
    simp [curveClass, conifoldCurve, resolvedConifold, conifoldVertex, InteriorSide.swap,
      InteriorSide.source, InteriorSide.target, InteriorSide.start, InteriorSide.finish,
      InteriorSide.normalDegree, InteriorSide.framing, apex, planeDet]
    abel
  have hrange : Set.range (curveClass (X := resolvedConifold)) = {curveClass conifoldCurve} := by
    ext c
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl⟩
      rcases interiorSide_eq e with rfl | rfl
      · rfl
      · exact hswap
    · rintro rfl
      exact ⟨conifoldCurve, rfl⟩
  ext c
  rw [invariantCurveMonoid, hrange, SetLike.mem_coe, AddSubmonoid.mem_closure_singleton]
  simp [conifoldClass]

/-- The second homology is infinite cyclic on the zero section. -/
theorem mem_secondHomology_iff (c : ℤ × ℤ →₀ ℤ) :
    c ∈ resolvedConifold.secondHomology ↔ ∃ k : ℤ, c = k • curveClass conifoldCurve := by
  have hmem : curveClass conifoldCurve ∈ resolvedConifold.secondHomology := by
    refine ⟨fun p hp => ?_, ?_⟩
    · have hp' : ∀ (σ : Fin 2) (i : Fin 3), conifoldVertex σ i ≠ p := hp
      have h00 : p ≠ (0, 0) := fun h => hp' 0 0 h.symm
      have h11 : p ≠ (1, 1) := fun h => hp' 1 0 h.symm
      have h10 : p ≠ (1, 0) := fun h => hp' 0 1 h.symm
      have h01 : p ≠ (0, 1) := fun h => hp' 0 2 h.symm
      simp [curveClass, conifoldCurve, resolvedConifold, conifoldVertex, InteriorSide.source,
        InteriorSide.target, InteriorSide.start, InteriorSide.finish, apex, h00.symm, h11.symm,
        h10.symm, h01.symm]
    · simp [curveClass, conifoldCurve, resolvedConifold, conifoldVertex, InteriorSide.source,
        InteriorSide.target, InteriorSide.start, InteriorSide.finish, InteriorSide.normalDegree,
        InteriorSide.framing, apex, planeDet, Finsupp.linearCombination_single]
  refine ⟨fun hc => ?_, fun ⟨k, hk⟩ => hk ▸ Submodule.smul_mem _ k hmem⟩
  obtain ⟨hsupp, hrel⟩ := hc
  have hsub : c.support ⊆ {(0, 0), (1, 1), (1, 0), (0, 1)} := by
    intro p hp
    by_contra hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    refine Finsupp.mem_support_iff.1 hp (hsupp p fun σ i h => ?_)
    revert σ i
    change ∀ (σ : Fin 2) (i : Fin 3), conifoldVertex σ i = p → False
    intro σ i h
    fin_cases σ <;> fin_cases i <;> simp [conifoldVertex] at h <;> simp [← h] at hne
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset c hsub _ (by simp)] at hrel
  simp [Prod.ext_iff] at hrel
  obtain ⟨⟨e1, e2⟩, e3⟩ := hrel
  obtain ⟨v0, v1, v2, v3⟩ := conifoldClass_apply 1
  simp only [conifoldClass, one_smul, Nat.cast_one] at v0 v1 v2 v3
  refine ⟨c (0, 0), Finsupp.ext fun p => ?_⟩
  by_cases hp : p ∈ ({(0, 0), (1, 1), (1, 0), (0, 1)} : Finset (ℤ × ℤ))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp [v0, v1, v2, v3] <;> linarith
  · rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 fun h => hp (hsub h)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rw [hmem.1 p fun σ i h => ?_, smul_zero]
    revert σ i
    change ∀ (σ : Fin 2) (i : Fin 3), conifoldVertex σ i = p → False
    intro σ i h
    fin_cases σ <;> fin_cases i <;> simp [conifoldVertex] at h <;> simp [← h] at hp

/-- The four rays are the exponents of the mirror curve `1 + e^x + e^p + Q e^(x + p) = 0`. -/
theorem exists_vertex_iff (p : ℤ × ℤ) :
    (∃ σ i, resolvedConifold.vertex σ i = p) ↔
      p ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) := by
  constructor
  · rintro ⟨σ, i, rfl⟩
    have key : ∀ (σ : Fin 2) (i : Fin 3),
        conifoldVertex σ i ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) := by decide
    exact key σ i
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [⟨(0 : Fin 2), 0, rfl⟩, ⟨(0 : Fin 2), 1, rfl⟩, ⟨(0 : Fin 2), 2, rfl⟩,
      ⟨(1 : Fin 2), 0, rfl⟩]

/-- The tangent weights at the two fixed points; for `s₁ = P v` and `s₂ = Q v` they are `P v`,
`Q v` and `-(P + Q) v` at one of them, and the opposite weights at the other. -/
theorem tangentWeight_eq :
    resolvedConifold.tangentWeight (0 : Fin 2) =
        ![equivariantParameter 1, -(equivariantParameter 0 + equivariantParameter 1),
          equivariantParameter 0] ∧
      resolvedConifold.tangentWeight (1 : Fin 2) =
        -resolvedConifold.tangentWeight (0 : Fin 2) := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [tangentWeight, resolvedConifold, conifoldVertex] <;> ring

open Polynomial in
/-- The **equivariant cohomology ring** is `R[H] / ⟨H (H - (s₁ + s₂))⟩`. By localisation a class is
its two restrictions to the fixed points, which agree modulo the weight of each compact invariant
curve; `H` restricts to `0` and to `s₁ + s₂`. For the circle with `s₁ = P v` and `s₂ = Q v` it is
`ℂ[v, H] / ⟨H (H - (P + Q) v)⟩`. -/
theorem equivariantCohomology {R : Type*} [CommRing R] [IsDomain R] (s₁ s₂ : R)
    (hs : s₁ + s₂ ≠ 0) :
    ∃ φ : R[X] →ₐ[R] (Fin 2 → R),
      φ X = ![0, s₁ + s₂] ∧ RingHom.ker φ = Ideal.span {X * (X - C (s₁ + s₂))} ∧
        ∀ h, h ∈ φ.range ↔ ∀ e : resolvedConifold.InteriorSide,
          (e.finish - e.start).1 • s₂ - (e.finish - e.start).2 • s₁ ∣
            h e.target.1 - h e.source.1 := by
  have heval (f : R[X]) : aeval (![0, s₁ + s₂] : Fin 2 → R) f = ![f.eval 0, f.eval (s₁ + s₂)] := by
    funext σ
    have h := aeval_algHom_apply (Pi.evalAlgHom R (fun _ : Fin 2 => R) σ) ![0, s₁ + s₂] f
    rw [Pi.evalAlgHom_apply, Pi.evalAlgHom_apply] at h
    rw [← h, coe_aeval_eq_eval]
    fin_cases σ <;> rfl
  refine ⟨aeval ![0, s₁ + s₂], aeval_X _, ?_, fun h => ?_⟩
  · ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    refine ⟨fun hf => ?_, fun ⟨g, hg⟩ => ?_⟩
    · have h0 : f.eval 0 = 0 := congrFun ((heval f).symm.trans hf) 0
      have h1 : f.eval (s₁ + s₂) = 0 := congrFun ((heval f).symm.trans hf) 1
      obtain ⟨g, rfl⟩ := X_dvd_iff.2 ((coeff_zero_eq_eval_zero f).trans h0)
      rw [eval_mul, eval_X] at h1
      exact mul_dvd_mul_left _ (dvd_iff_isRoot.2 ((mul_eq_zero.1 h1).resolve_left hs))
    · exact (heval f).trans (by simp [hg])
  · have hside (e : resolvedConifold.InteriorSide) :
        ((e.finish - e.start).1 • s₂ - (e.finish - e.start).2 • s₁ ∣
          h e.target.1 - h e.source.1) ↔ s₁ + s₂ ∣ h 1 - h 0 := by
      rcases interiorSide_eq e with rfl | rfl
      · change ((-1 : ℤ) • s₂ - (1 : ℤ) • s₁ ∣ h 1 - h 0) ↔ _
        rw [← neg_dvd (a := s₁ + s₂)]
        simp only [neg_smul, one_smul]
        rw [neg_add_rev, sub_eq_add_neg]
      · change ((1 : ℤ) • s₂ - (-1 : ℤ) • s₁ ∣ h 0 - h 1) ↔ _
        rw [← dvd_neg, neg_sub]
        simp only [neg_smul, one_smul, sub_neg_eq_add, add_comm s₂]
    simp only [hside]
    refine ⟨?_, fun hd => ?_⟩
    · rintro ⟨f, rfl⟩ -
      have h1 := f.sub_dvd_eval_sub (s₁ + s₂) 0
      rw [sub_zero] at h1
      change _ ∣ (aeval (![0, s₁ + s₂] : Fin 2 → R) f) 1 - (aeval (![0, s₁ + s₂] : Fin 2 → R) f) 0
      rw [heval]
      exact h1
    · obtain ⟨k, hk⟩ := hd conifoldCurve
      refine ⟨C (h 0) + C k * X, (heval _).trans ?_⟩
      funext σ
      fin_cases σ
      · simp
      · simp only [eval_add, eval_mul, eval_C, eval_X]
        change h 0 + k * (s₁ + s₂) = h 1
        linear_combination -hk

/-- The zero section is counted once in genus zero and degree one. -/
theorem gwInvariant_degree_one : resolvedConifold.gwInvariant 0 (conifoldClass 1) = 1 := by
  rw [GopakumarVafa.gwInvariant_conifoldClass (hasHodgeNumbers_one.mono zero_le_one) one_pos,
    GopakumarVafa.conifoldNumber_zero]
  simp

/-- The resolved conifold in coordinates, `ConifoldTransition.resolvedConifold`, is the toric
threefold of these two triangles. It is covered by two holomorphic charts `ℂ³`, one for each
triangle, with one coordinate for each vertex; they are glued by the monomials that express the
rays of one triangle by those of the other; and the zero section is the locus on which the
coordinates of both ends of the diagonal vanish. -/
theorem exists_toricCharts :
    ∃ c : Fin resolvedConifold.numTriangles → (Fin 3 → ℂ) → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
      ⋃ σ, Set.range (c σ) = ConifoldTransition.resolvedConifold ∧
      (∀ σ x, Set.range (fderiv ℝ (c σ) x) = ConifoldTransition.resolvedConifoldTangent (c σ x) ∧
        ∀ v, fderiv ℝ (c σ) x (Complex.I • v) =
          ConifoldTransition.complexStructure (c σ x) (fderiv ℝ (c σ) x v)) ∧
      (∀ σ τ, ∃ e : Fin 3 → Fin 3 → ℤ,
        (∀ i, (resolvedConifold.vertex σ i, (1 : ℤ)) =
          ∑ j, e j i • (resolvedConifold.vertex τ j, (1 : ℤ))) ∧
        ∀ x y, c σ x = c τ y ↔
          (∀ i, resolvedConifold.vertex σ i ∉ Set.range (resolvedConifold.vertex τ) → x i ≠ 0) ∧
            ∀ j, y j = ∏ i, x i ^ e j i) ∧
      ∀ σ x, c σ x ∈ ConifoldTransition.zeroSection ↔ ∀ i, resolvedConifold.vertex σ i ∈
        ({conifoldCurve.start, conifoldCurve.finish} : Set (ℤ × ℤ)) → x i = 0 :=
  exists_toricCharts_resolvedConifold

end GromovWitten.ResolvedConifoldSanity
