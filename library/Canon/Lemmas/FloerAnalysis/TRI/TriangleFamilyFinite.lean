/-
Finiteness of the rigid triangles of a compact family of families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassFinite
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergyFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliFinite

/-!
# Rigid triangles in families

Along a compact family of families over the triangle with fixed paths the triangles of `w`-free
classes have one energy bound, so a sequence of them has a subsequence with one class.  When no
member has a triangle of an index below `μ` and the pairs of a parameter and a triangle of index
`μ` are isolated, there are finitely many of them.  With a point as parameter these are the
triangles counted by the triangle map, with a line those counted by the homotopy (Ozsváth and
Szabó, Theorem 8.12 and Proposition 8.13).

## Main results

* `FloerAnalysis.MultiAnalyticData.finite_familyClasses`: finitely many classes.
* `FloerAnalysis.MultiAnalyticData.finite_familyPoints`: finitely many pairs.
* `FloerAnalysis.MultiAnalyticData.finite_trianglePoints_of_regular`: one family.
* `FloerAnalysis.MultiAnalyticData.finite_pathPoints`: a path that is rigid outside an interval.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open FamilySpace (Family)

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {ι : Type} [TopologicalSpace ι] [CompactSpace ι] [FirstCountableTopology ι]
  {K : ι → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include Δ in
/-- **Finitely many classes** have triangles of some member of a compact family of families. -/
theorem finite_familyClasses (hadm : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hK : Continuous K)
    (hfam : ∀ o, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (K o))
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    {ψ : D.TriClass x y v | IsWFreeTriangle D.w ψ ∧
      ∃ o, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ).Nonempty}.Finite := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_triangles G hadm hij hjl hil hab hbc hac hK hfam x y v
  by_contra hinf
  have ψ := Set.Infinite.natEmbedding _ hinf
  choose hfree o u hu using fun m => (ψ m).2
  obtain ⟨o', k, hk, ho⟩ := CompactSpace.tendsto_subseq o
  obtain ⟨φ, x', y', v', c₀, U, hφ, -, hR⟩ := Δ.exists_subseq_triangle_breaking G hij hjl hil
    (fun m => hfam (o (k m))) (hfam o') ((hK.tendsto o').comp ho) hab hbc hac
    (fun m => hfree (k m)) (fun m => hu (k m))
    fun m => hA (o (k m)) _ (hfree (k m)) _ (hu (k m))
  obtain ⟨-, c, -, hev, -⟩ := hR (fun _ _ _ _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ((hk.comp hφ) (Nat.lt_succ_self N)).ne
    (ψ.injective (Subtype.ext ((hN N le_rfl).trans (hN (N + 1) N.le_succ).symm)))

variable {μ : ℤ} {S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop}

include Δ in
/-- **Finitely many pairs** of a parameter and a triangle of index `μ`. -/
theorem finite_familyPoints (hadm : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hK : Continuous K)
    (hfam : ∀ o, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (K o))
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hdab : D.HasPositiveDiscs i j Jab) (hdbc : D.HasPositiveDiscs j l Jbc)
    (hdac : D.HasPositiveDiscs i l Jac)
    (hlow : ∀ o x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v) (μ' : ℤ),
      IsWFreeTriangle D.w k → μ' < μ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ' →
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) k = ∅)
    (hiso : ∀ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v),
      IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ →
        DiscreteTopology ↥{p : ι × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
          p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K p.1) k})
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    Finite (D.TrianglePoints S μ (fun _ _ _ ψ =>
      ↥{p : ι × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
        p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K p.1) ψ}) x y v) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_triangles G hadm hij hjl hil hab hbc hac hK hfam x y v
  have hcls := Δ.finite_familyClasses hadm hij hjl hil hK hfam hab hbc hac x y v
  have hone : ∀ k : D.TriClass x y v, IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ →
      {p : ι × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
        p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K p.1) k}.Finite := fun k hfree hμ => by
    have := hiso x y v k hfree hμ
    by_contra hinf
    set f := Set.Infinite.natEmbedding _ hinf
    obtain ⟨o', a, ha, ho⟩ := CompactSpace.tendsto_subseq fun m => (f m).1.1
    rcases Δ.exists_subseq_tendsto_or_index_lt G hij hjl hil (fun m => hfam (f (a m)).1.1)
        (hfam o') ((hK.tendsto o').comp ho) hab hbc hac hdab hdbc hdac hfree hμ
        (u := fun m => (f (a m)).1.2) (fun m => (f (a m)).2)
        (fun m => hA (f (a m)).1.1 k hfree _ (f (a m)).2)
      with ⟨φ, hφ, U, hU, hlim⟩ | ⟨_, _, _, k', μ', hlt, hf, hi, hne⟩
    · have h : Tendsto (fun m => f (a (φ m))) atTop (𝓝 ⟨(o', U), hU⟩) :=
        tendsto_subtype_rng.2 ((ho.comp hφ.tendsto_atTop).prodMk_nhds hlim)
      rw [nhds_discrete] at h
      obtain ⟨m, hm⟩ := eventually_atTop.1 (tendsto_pure.1 h)
      exact absurd (f.injective ((hm m le_rfl).trans (hm (m + 1) m.le_succ).symm))
        ((ha.comp hφ) m.lt_succ_self).ne
    · exact hne.ne_empty (hlow _ _ _ _ k' μ' hf hlt hi)
  let C := {ψ : D.TriClass x y v | IsWFreeTriangle D.w ψ ∧
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      ∃ o, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ).Nonempty}
  have : Finite C := (hcls.subset fun ψ hψ => ⟨hψ.1, hψ.2.2⟩).to_subtype
  have : ∀ ψ : C, Finite ↥{p : ι × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
      p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K p.1) ψ.1} :=
    fun ψ => (hone ψ.1 ψ.2.1 ψ.2.2.1).to_subtype
  refine Finite.of_injective (β := Σ ψ : C,
      ↥{p : ι × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
        p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K p.1) ψ.1})
    (fun t => ⟨⟨t.1.1, t.1.2.1, t.1.2.2.1, t.2.1.1, t.2.1.2, t.2.2⟩, t.2⟩) ?_
  rintro ⟨⟨ψ, hψ⟩, u⟩ ⟨⟨ψ', hψ'⟩, u'⟩ h
  cases h
  rfl

omit [TopologicalSpace ι] [CompactSpace ι] [FirstCountableTopology ι] in
include Δ in
/-- **The triangles that are counted for one family** are finitely many, when there are none of
negative index and those of index zero are isolated. -/
theorem finite_trianglePoints_of_regular (hadm : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hdab : D.HasPositiveDiscs i j Jab) (hdbc : D.HasPositiveDiscs j l Jbc)
    (hdac : D.HasPositiveDiscs i l Jac)
    (hneg : ∀ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v) (μ : ℤ),
      IsWFreeTriangle D.w k → μ < 0 →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ →
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k = ∅)
    (hiso : ∀ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v),
      IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0 →
        DiscreteTopology (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k))
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    Finite (D.TrianglePoints S 0 (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ)) x y v) := by
  have hcls := Δ.finite_familyClasses (ι := Unit) hadm hij hjl hil (continuous_const (y := J))
    (fun _ => hfam) hab hbc hac x y v
  let C := {ψ : D.TriClass x y v | IsWFreeTriangle D.w ψ ∧
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty}
  have : Finite C := (hcls.subset fun ψ hψ => ⟨hψ.1, (), hψ.2.2⟩).to_subtype
  have : ∀ ψ : C, Finite ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ.1) := fun ψ =>
    (Δ.finite_triangleModuli hij hjl hil hfam hab hbc hac hdab hdbc hdac hneg ψ.2.1 le_rfl
      ψ.2.2.1 (hiso x y v ψ.1 ψ.2.1 ψ.2.2.1)).to_subtype
  refine Finite.of_injective (β := Σ ψ : C, ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ.1))
    (fun t => ⟨⟨t.1.1, t.1.2.1, t.1.2.2.1, t.2.1, t.2.2⟩, t.2⟩) ?_
  rintro ⟨⟨ψ, hψ⟩, u⟩ ⟨⟨ψ', hψ'⟩, u'⟩ h
  cases h
  rfl

include Δ in
/-- **The triangles that are counted for a path of families**, none of whose members outside an
interval has a triangle of index at most `μ`, are finitely many. -/
theorem finite_pathPoints (hadm : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {H : ℝ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} (hH : Continuous H)
    (hfam : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (H τ))
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hdab : D.HasPositiveDiscs i j Jab) (hdbc : D.HasPositiveDiscs j l Jbc)
    (hdac : D.HasPositiveDiscs i l Jac) (a b : ℝ)
    (hlow : ∀ τ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v) (μ' : ℤ),
      IsWFreeTriangle D.w k → (μ' < μ ∨ μ' = μ ∧ τ ∉ Icc a b) →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ' →
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ) k = ∅)
    (hiso : ∀ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v),
      IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k μ →
        DiscreteTopology ↥{p : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
          p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H p.1) k})
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    Finite (D.TrianglePoints S μ (fun _ _ _ ψ =>
      ↥{p : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
        p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H p.1) ψ}) x y v) := by
  have := Δ.finite_familyPoints (K := fun o : Icc a b => H o) (μ := μ) (S := S) hadm hij hjl hil
    (hH.comp continuous_subtype_val) (fun o => hfam o) hab hbc hac hdab hdbc hdac
    (fun o x y v k μ' hf hlt hi => hlow o x y v k μ' hf (Or.inl hlt) hi)
    (fun x y v k hf hi => by
      have := hiso x y v k hf hi
      exact DiscreteTopology.of_continuous_injective
        (f := fun p : ↥{p : Icc a b × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
            p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H p.1) k} =>
          (⟨((p.1.1 : ℝ), p.1.2), p.2⟩ :
            ↥{p : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
              p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H p.1) k}))
        (by fun_prop) fun p q h => Subtype.ext (Prod.ext (Subtype.ext (congrArg (·.1.1) h))
          (congrArg (·.1.2) h))) x y v
  refine Finite.of_injective (fun t => ⟨t.1, ⟨(⟨t.2.1.1, not_not.1 fun h => ?_⟩, t.2.1.2), t.2.2⟩⟩ :
    D.TrianglePoints S μ (fun _ _ _ ψ =>
        ↥{p : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
          p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H p.1) ψ}) x y v →
      D.TrianglePoints S μ (fun _ _ _ ψ =>
        ↥{p : Icc a b × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
          p.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H p.1) ψ}) x y v) ?_
  · exact (hlow _ x y v t.1.1 μ t.1.2.1 (Or.inr ⟨rfl, h⟩) t.1.2.2.1).subset t.2.2
  rintro ⟨ψ, ⟨⟨τ, u⟩, hu⟩⟩ ⟨ψ', ⟨⟨τ', u'⟩, hu'⟩⟩ h
  cases h
  rfl

end FloerAnalysis.MultiAnalyticData
