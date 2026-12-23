import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.StructuredBoxBordism
import Canon.Lemmas.FactorizationHomology.FramedManifold

/-!
# The framed manifold of a framed bordism

A framed bordism without parameters is an `n`-dimensional submanifold of some `ℝ^r × ℝ^n` with
a continuous family of linear isomorphisms from its tangent spaces onto `ℝ^n`.  So its graph, with
the parameter forgotten, is the framing graph of a framed manifold.

## Main results

* `HigherBord.StrSimplex.isFramingGraph_graphInf`: the graph of a framed bordism embedded in
  `ℝ^r × ℝ^n` is a framing graph.
-/

open Bundle Topology FactorizationHomology

noncomputable section

namespace HigherBord

variable {r n : ℕ} {k : Fin n → ℕ}

/-- The graph of a framed bordism embedded in `ℝ^r × ℝ^n`, with the parameter forgotten, is the
framing graph of the bordism as a framed manifold. -/
theorem StrSimplex.isFramingGraph_graphInf
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n k 0) :
    IsFramingGraph {g : Inf n × Inf n × (Fin n → ℝ) | ∃ z ∈ σ.graphInf,
      g = ((z.1.1.1, z.1.1.2.1), z.1.2,
        WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from z.2.2))} := by
  let M : Set ((Fin r → ℝ) × (Fin n → ℝ)) := {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M}
  have hM : σ.M = {x | (x.1, x.2.1) ∈ M} := by
    ext x
    change x ∈ σ.M ↔ (x.1, x.2.1, ExtSimplex.vertex 0) ∈ σ.M
    rw [← ExtSimplex.eq_vertex_zero x.2.2]
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  obtain ⟨hbase, hh⟩ := σ.isHomeomorph_tangentTriv hM
  let φ : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
    fun y => (σ.tangentTriv hM y).trans L
  refine ⟨r, M, φ, σ.toPBordSimplex.isSubmanifold_base, ?_, ?_⟩
  · let P := TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Pullback (σ.tangentBase hM) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
    have hind := inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (σ.tangentBase hM)
    let toProd : P → M × (Fin n → ℝ) := fun z =>
      (z.proj, L (show EuclideanSpace ℝ (Fin n) from z.2))
    let ofProd : M × (Fin n → ℝ) → P := fun z => TotalSpace.mk' _ z.1 (L.symm z.2)
    have h1 : Continuous toProd := by
      refine (continuous_fst.comp hind.continuous).prodMk ?_
      exact (PiLp.continuous_ofLp 2 fun _ : Fin n => ℝ).comp (continuous_snd.comp
        ((Bundle.Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin n))).continuous.comp
          (continuous_snd.comp hind.continuous)))
    have h2 : Continuous ofProd := by
      refine hind.continuous_iff.2 (continuous_fst.prodMk ?_)
      exact (Bundle.Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hbase.comp continuous_fst).prodMk
          ((PiLp.continuous_toLp 2 fun _ : Fin n => ℝ).comp continuous_snd))
    exact ((Homeomorph.mk ⟨toProd, ofProd, fun z => rfl, fun z => rfl⟩ h1 h2).isHomeomorph).comp hh
  · ext g
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      have hq : q.1.1 = (q.1.1.1, q.1.1.2.1, ExtSimplex.vertex 0) :=
        Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero _))
      have hy : (q.1.1.1, q.1.1.2.1) ∈ M := σ.toPBordSimplex.mem_base hM q.2.1
      have hv : q.1.2 ∈ tangentSpace M (q.1.1.1, q.1.1.2.1) :=
        (σ.toPBordSimplex.verticalSpace_eq_tangentSpace hM q.2.1) ▸ q.2.2
      refine ⟨⟨_, hy⟩, ⟨_, hv⟩, Prod.ext rfl (Prod.ext rfl ?_)⟩
      have h : σ.total q = TotalSpace.mk' _ (σ.tangentBase hM ⟨_, hy⟩)
          (σ.tangentTriv hM ⟨_, hy⟩ ⟨q.1.2, hv⟩) := by
        rw [σ.tangentTriv_apply hM ⟨_, hy⟩ ⟨q.1.2, hv⟩]
        exact σ.total_congr (Prod.ext hq rfl)
      exact congrArg (fun t : TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) =>
          L (show EuclideanSpace ℝ (Fin n) from t.2)) h
    · rintro ⟨y, u, rfl⟩
      refine ⟨_, ⟨⟨((y.1.1, y.1.2, ExtSimplex.vertex 0), u.1), y.2, ?_⟩, rfl⟩, ?_⟩
      · rw [σ.toPBordSimplex.verticalSpace_eq_tangentSpace hM y.2]
        exact u.2
      · exact Prod.ext rfl (Prod.ext rfl rfl)

end HigherBord
