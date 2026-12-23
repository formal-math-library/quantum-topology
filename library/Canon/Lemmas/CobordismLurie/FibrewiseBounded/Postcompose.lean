import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Structured
import Canon.Bordism.Higher.Postcompose

/-!
# Following the structures of fibrewise bounded families with maps of bundles

A continuous family of fibrewise linear isomorphisms of bundles, parametrised by the extended
simplex, turns a fibrewise bounded structured family into one with the same intervals and the
same manifold, whose graph is the image of the graph.

## Main results

* `CobordismLurie.FibStrSimplex.exists_postcomp`: this family.
-/

open Bundle HigherBord

namespace CobordismLurie

variable {r n d l : ℕ} {k : Fin d → ℕ}
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {E : X → Type} {E' : X' → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- Following the structure of a fibrewise bounded structured family with a family of fibrewise
linear isomorphisms gives one with the same intervals and the same manifold, whose graph is the
image of the graph. -/
theorem FibStrSimplex.exists_postcomp {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (σ : FibStrSimplex F E r n d k l) :
    ∃ τ : FibStrSimplex F' E' r n d k l, τ.I = σ.I ∧ τ.M = σ.M ∧
      τ.graphInf = GraphInf.post Φ '' σ.graphInf := by
  obtain ⟨hc, ψ, Ψ, hψ, h⟩ := hΦ
  have hpar : Continuous fun x : σ.M => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hcont : Continuous fun q : verticalBundle σ.M =>
      TotalSpace.mk' F' (ψ q.1.1.2.2 (σ.base ⟨q.1.1, q.2.1⟩))
        ((σ.triv ⟨q.1.1, q.2.1⟩).trans (Ψ q.1.1.2.2 (σ.base ⟨q.1.1, q.2.1⟩))
          ⟨q.1.2, q.2.2⟩) :=
    (hc.comp (((continuous_snd.comp continuous_snd).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk σ.continuous_total)).congr
      fun q => h (q.1.1.2.2, σ.total q)
  refine ⟨{ toFibPBordSimplex := σ.toFibPBordSimplex
            base := fun x => ψ x.1.2.2 (σ.base x)
            continuous_base := hψ.comp (hpar.prodMk σ.continuous_base)
            triv := fun x => (σ.triv x).trans (Ψ x.1.2.2 (σ.base x))
            isHomeomorph_triv := isHomeomorph_verticalBundle (E := E') σ.submersion
              (fun x : σ.M => ψ x.1.2.2 (σ.base x))
              (fun x => (σ.triv x).trans (Ψ x.1.2.2 (σ.base x))) hcont },
    rfl, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, Prod.ext rfl (h (q.1.1.2.2, σ.total q))⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, Prod.ext rfl (h (q.1.1.2.2, σ.total q)).symm⟩

end CobordismLurie
