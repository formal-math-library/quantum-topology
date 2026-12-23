/-
The leaves of a null clasper in the first singular homology of the complement of the knot.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Skein.LoopClass
import Canon.Lemmas.StatementNotions.NullType.LeafLoop

/-!
# Null claspers and singular homology

A clasper in the complement of a knot is null when its leaves are null-homologous there. The
definition in the library reads this in the abelianised fundamental group; here it is the vanishing
of the class of each leaf in the first singular homology of the complement.

## Main results

* `Checks.isNullClasper_iff_loopClass_eq_zero`.
-/

open scoped Manifold ContDiff
open Clasper StatementNotions.NullType

noncomputable section

namespace Checks

/-- The class of a loop in the first homology vanishes exactly when its class in the abelianised
fundamental group is trivial. -/
theorem loopClass_eq_zero_iff_of_path {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (γ : C(Circle, X)) {b : X} (p : Path b b)
    (hp : ∀ s : unitInterval, p s = γ (Circle.exp (2 * Real.pi * s))) :
    loopClass ℤ γ = 0 ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by
  have hb : b = γ (Circle.exp 0) := by simpa using hp 0
  subst hb
  have : p = (Circle.loop 0 1).map γ.continuous := by
    ext s
    refine (hp s).trans (congrArg (fun t => γ (Circle.exp t)) ?_)
    push_cast
    ring
  rw [this, loopClass_int_eq_hurewicz, Hurewicz.loopClass_eq_zero_iff]
  exact (QuotientGroup.eq_one_iff _).symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A component of a link is null-homologous in the complement of another one exactly when its class
in the first homology of this complement vanishes. -/
theorem loopClass_eq_zero_iff_linkingHomology (L : Knot.Link (𝓡 3) M 2) {S : Set M}
    (hS : S = (Set.range (L 0))ᶜ) [PathConnectedSpace S] (γ : C(Circle, S))
    (hγ : ∀ t : ℝ, (γ (Circle.exp t) : M) = L 1 t) :
    loopClass ℤ γ = 0 ↔ Manifold3.linkingHomology L (show (0 : Fin 2) ≠ 1 by decide) = 1 := by
  subst hS
  exact loopClass_eq_zero_iff_of_path γ (Manifold3.componentLoop L _) fun s =>
    Subtype.ext (hγ _).symm

/-- **The leaves of a null clasper are null-homologous in the complement of the knot**: an allowable
clasper with a node is null for `K` exactly when the class in `H₁(M ∖ K; ℤ)` of the core of each of
its leaves is zero. -/
theorem isNullClasper_iff_loopClass_eq_zero [PathConnectedSpace K.complement]
    (G : GraphClasper o K.carrier) :
    G.IsNullClasper K ↔ G.IsAllowable ∧ 0 < G.numNodes ∧
      ∀ ends twist χ,
        IsAtlas o K.carrier G.leaf G.diskLeaf G.node G.edge ends twist χ →
        ∀ (l : Fin G.numLeaves) (γ : C(Circle, K.complement)),
          (∀ t : ℝ, (γ (Circle.exp t) : M) = χ (Sum.inl l) (leafCircle t)) →
          loopClass ℤ γ = 0 := by
  refine and_congr_right' (and_congr_right' ?_)
  have hset (L : Knot.Link (𝓡 3) M 2) (h0 : ∀ t, L 0 t = K 0 t) :
      (K.complement : Set M) = (Set.range (L 0))ᶜ := by
    ext x
    rw [SetLike.mem_coe, Knot.Link.mem_complement]
    simp [h0, Fin.forall_fin_one]
  constructor
  · intro h ends twist χ hA l γ hγ
    obtain ⟨L, h0, h1⟩ := exists_link_leafCircle hA l
    exact (loopClass_eq_zero_iff_linkingHomology L (hset L h0) γ fun t =>
      (hγ t).trans (h1 t).symm).2 (h ends twist χ hA l L h0 h1)
  · intro h ends twist χ hA l L h0 h1
    obtain ⟨γ, hγ⟩ : ∃ γ : C(Circle, K.complement), ∀ t : ℝ, (γ (Circle.exp t) : M) = L 1 t := by
      have hd := Manifold.circleDescent_exp (L.periodic 1)
      refine ⟨⟨fun z => ⟨Manifold.circleDescent (L 1) z, ?_⟩, ?_⟩, hd⟩
      · rw [← SetLike.mem_coe, hset L h0]
        exact Manifold3.apply_notMem_range_of_ne L (show (0 : Fin 2) ≠ 1 by decide) _
      · refine Continuous.subtype_mk ((Circle.isCoveringMap_exp.isQuotientMap
          Circle.exp_surjective).continuous_iff.2 ?_) _
        exact (L.contMDiff 1).continuous.congr fun t => (hd t).symm
    exact (loopClass_eq_zero_iff_linkingHomology L (hset L h0) γ hγ).1
      (h ends twist χ hA l γ fun t => (hγ t).trans (h1 t))

end Checks
