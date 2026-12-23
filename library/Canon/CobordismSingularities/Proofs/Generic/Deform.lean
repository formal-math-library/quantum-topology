import Canon.CobordismLow.Structured.Proofs.Generic.Thinning

/-!
# Deformations by a natural family of moves with generic parameters

A family over a simplex with a natural family of moved families over parameters in a cube is
deformed, constantly over the boundary, to one with an open property at every parameter, as soon
as the apices of the cones of parameters all of whose points give members with the property are
dense.  All stages of the deformation are members of the family of moves at small parameters, so
whatever such moves keep, be it open or not, is kept all the time.

## Main results

* `CobordismSingularities.Generic.exists_deformation_of_moves`: the deformation.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open CobordismLow
open CobordismLow.Generic (atParam isOpen_smallParameters)
open CobordismLow.DimensionOne (pullField)
open scoped Topology ContDiff unitInterval

noncomputable section

namespace CobordismSingularities.Generic

variable {n m K : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}

/-- **Deformation by moves with generic parameters.** Let moved families be natural in maps into
the parameters of a simplex times those of the moves, and unmoved at the parameter zero.  If an
open property `Q` holds over the boundary, and at each parameter the apices of cones of small
moves with `Q` are dense, then there is a deformation by small moves, constant over the boundary,
with `Q` at the end. -/
theorem exists_deformation_of_moves (x : StructuredFamily (fieldStructure D) m k b)
    (fam : ∀ a : SimplexCategory, C(TopologicalSimplex a.len,
      TopologicalSimplex b.len × (Fin K → ℝ)) → StructuredFamily (fieldStructure D) m k a)
    (hnat : ∀ {a c : SimplexCategory}
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ)))
      (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
        pullField v (fam a w) = fam c (w.comp v))
    (hzero : ∀ (a : SimplexCategory)
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ))),
        (∀ t, (w t).2 = 0) →
          fam a w = pullField ((⟨Prod.fst, continuous_fst⟩ :
            C(TopologicalSimplex b.len × (Fin K → ℝ), TopologicalSimplex b.len)).comp w) x)
    {ε : ℝ} (hε : 0 < ε) (Q : StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)
    (hopen : ∀ {a : SimplexCategory} (y : StructuredFamily (fieldStructure D) m k a),
      IsOpen {t | Q (atParam y t)})
    (hgen : ∀ (s : TopologicalSimplex b.len) (J : Type) [Fintype J], Fintype.card J ≤ b.len →
      ∀ g : (J → ℝ) → Fin K → ℝ, ContDiff ℝ 1 g →
        Dense {p | ∀ (w : J → ℝ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 → ‖θ • p + (1 - θ) • g w‖ < ε →
          Q (fam ⦋0⦌ (ContinuousMap.const _ (s, θ • p + (1 - θ) • g w)))})
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → Q (atParam x s)) :
    ∃ G : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
        C(TopologicalSimplex a.len, unitInterval) → StructuredFamily (fieldStructure D) m k a,
      (∀ {a c : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval))
        (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
          pullField v (G a u r) = G c (u.comp v) (r.comp v)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          (∀ t, r t = 0 ∨ ∃ i, u t i = 0) → G a u r = pullField u x) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)), ∃ w,
          (∀ t, ‖(w t).2‖ < ε) ∧ (⟨Prod.fst, continuous_fst⟩ :
            C(TopologicalSimplex b.len × (Fin K → ℝ), TopologicalSimplex b.len)).comp w = u ∧
          G a u r = fam a w) ∧
      ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, unitInterval)),
          (∀ t, r t = 1) → ∀ t, Q (atParam (G a u r) t) := by
  let pt : TopologicalSimplex b.len × (Fin K → ℝ) →
      C(TopologicalSimplex (⦋0⦌ : SimplexCategory).len, TopologicalSimplex b.len × (Fin K → ℝ)) :=
    fun p => ContinuousMap.const _ p
  let Good : Set (TopologicalSimplex b.len × (Fin K → ℝ)) :=
    {p | ‖p.2‖ < ε ∧ Q (fam ⦋0⦌ (pt p))}
  have hGood : IsOpen Good := isOpen_smallParameters fam hnat Q (fun y => hopen y) hε
  have hcube : ∀ (s : TopologicalSimplex b.len) (J : Type) [Fintype J],
      Fintype.card J ≤ b.len → CubeExtends Good (ContinuousMap.const (I^J) s) := fun s J _ hJ =>
    cubeExtends_const_of_dense hGood hε (fun c hc => hc.1)
      (T := {c | ‖c‖ < ε → Q (fam ⦋0⦌ (pt (s, c)))}) (fun c hc hcε => ⟨hcε, hc hcε⟩) J
      fun g hg => hgen s J hJ g hg
  have h0 : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → (s, 0) ∈ Good := fun s hs =>
    ⟨by simpa using hε, by rw [hzero _ _ fun _ => rfl]; exact hbd s hs⟩
  obtain ⟨c, hc0, hc⟩ := exists_extension_stdSimplex hGood hcube h0
  let w : ∀ (a : SimplexCategory), C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
      C(TopologicalSimplex a.len, unitInterval) →
      C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ)) := fun a u r =>
    ⟨fun t => (u t, (r t : ℝ) • c (u t)), by fun_prop⟩
  refine ⟨fun a u r => fam a (w a u r), fun u r v => hnat _ v, fun {a} u r hr => ?_,
    fun {a} u r => ⟨w a u r, fun t => ?_, rfl, rfl⟩, fun {a} u r hr t => ?_⟩
  · refine hzero a _ fun t => ?_
    show (r t : ℝ) • c (u t) = 0
    rcases hr t with h | h
    · rw [h]; exact zero_smul ℝ _
    · rw [hc0 _ h]; exact smul_zero _
  · show ‖(r t : ℝ) • c (u t)‖ < ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (r t).2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (r t).2.2).trans_lt (hc (u t)).1
  · show Q (pullField _ (fam a (w a u r)))
    rw [hnat]
    have e : (w a u r).comp (ContinuousMap.const _ t) = pt (u t, c (u t)) :=
      ContinuousMap.ext fun _ => Prod.ext rfl (by
        show (r t : ℝ) • c (u t) = c (u t)
        rw [hr t]
        exact one_smul ℝ _)
    rw [e]
    exact (hc (u t)).2

end CobordismSingularities.Generic
