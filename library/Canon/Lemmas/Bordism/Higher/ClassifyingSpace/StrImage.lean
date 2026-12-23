/-
The image of a family of bordisms with a tangential structure under a reembedding.
-/
import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.ImageInverse

/-!
# The image of a family of structured bordisms

A reembedding carries the tangential structure of a family of bordisms to the image of the family.

## Main definitions

* `HigherBord.StrSimplex.image`: the image with its structure.

## Main results

* `HigherBord.StrSimplex.exists_graphInf_image`: its graph in `ℝ^∞`.
-/

open Bundle Set

namespace HigherBord

variable {r n d l N R : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Truncated points of `ℝ^∞ × ℝ^d`, extended by zero. -/
theorem PointInf.extend_truncate {p : PointInf d} (hp : ∀ i, R ≤ i → p.1 i = 0) :
    PointInf.extend R d (p.truncate R) = p := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i < R
  · exact dif_pos hi
  · exact (dif_neg hi).trans (hp i (not_lt.1 hi)).symm

namespace StrSimplex

variable (σ : StrSimplex F E r n d k l) {φ : Total r d l → PointInf d}
  {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}

/-- The image of a family of structured bordisms under a reembedding, with the structure. -/
noncomputable def image (h : IsReembedding σ.toPBordSimplex φ φ')
    (hN : ∀ i, N ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).1 i = 0)
    (hR : R = N + (r + d + 1 - n)) : StrSimplex F E R n d k l :=
  StrSimplex.ofContinuous (h.image hN hR) (fun z => σ.base (h.point hN hR z))
    (σ.continuous_base.comp (h.continuous_point hN hR))
    (fun z => (h.pullEquiv hN hR z).trans (σ.triv (h.point hN hR z)))
    (σ.continuous_triv.comp (h.continuous_preimage hN hR))

/-- **The image of a family of structured bordisms** under a reembedding is a family of structured
bordisms, with the graph of the structure moved by the reembedding. -/
theorem exists_graphInf_image (h : IsReembedding σ.toPBordSimplex φ φ') :
    ∃ (R : ℕ) (τ : StrSimplex F E R n d k l), τ.I = σ.I ∧ τ.graphInf =
      range fun q : verticalBundle σ.M =>
        ((((φ q.1.1).1, (φ q.1.1).2, q.1.1.2.2), φ' q.1.1 q.1.2), σ.total q) := by
  obtain ⟨N, hN⟩ := h.finite
  obtain ⟨R, hR⟩ : ∃ R, R = N + (r + d + 1 - n) := ⟨_, rfl⟩
  have hR' : ∀ i, R ≤ i → N ≤ i := fun i hi => by omega
  have key : ∀ p : verticalBundle σ.M, (PointInf.extend R d ((imageMap R φ p.1.1).1,
        (imageMap R φ p.1.1).2.1) = φ p.1.1) ∧
      PointInf.extend R d ((φ' p.1.1 p.1.2).truncate R) = φ' p.1.1 p.1.2 := fun p =>
    ⟨PointInf.extend_truncate fun i hi => (hN i (hR' i hi) _ p.2.1).1,
      PointInf.extend_truncate fun i hi => (hN i (hR' i hi) _ p.2.1).2 _ p.2.2⟩
  have hgraph : ∀ q : verticalBundle (h.image hN hR).M, ((q.1.1.toInf,
      (extendZero R q.1.2.1, q.1.2.2)), (σ.image h hN hR).total q) =
        (((((φ (h.preimage hN hR q).1.1).1, (φ (h.preimage hN hR q).1.1).2,
          (h.preimage hN hR q).1.1.2.2), φ' (h.preimage hN hR q).1.1 (h.preimage hN hR q).1.2),
            σ.total (h.preimage hN hR q)) : GraphInf F E d l) := fun q => by
    have h₀ := h.imageMap_point hN hR ⟨q.1.1, q.2.1⟩
    have h₁ := h.truncate_pullEquiv hN hR ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩
    have k₀ := (key (h.preimage hN hR q)).1.symm.trans
      (congrArg (fun z : Total R d l => PointInf.extend R d (z.1, z.2.1)) h₀)
    have k₁ := (key (h.preimage hN hR q)).2.symm.trans (congrArg (PointInf.extend R d) h₁)
    exact Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst k₀.symm :) (Prod.ext
      (congrArg Prod.snd k₀.symm :) (congrArg (fun z => z.2.2) h₀.symm :))) k₁.symm) rfl
  refine ⟨R, σ.image h hN hR, rfl, Set.ext fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    exact ⟨h.preimage hN hR q, (hgraph q).symm⟩
  · rintro ⟨p, rfl⟩
    let q : verticalBundle (h.image hN hR).M := ⟨(imageMap R φ p.1.1, (φ' p.1.1 p.1.2).truncate R),
      ⟨p.1.1, p.2.1, rfl⟩, (h.mem_verticalSpace_image hN hR p.2.1 _).2 ⟨_, p.2.2, rfl⟩⟩
    have e₀ : (h.point hN hR ⟨q.1.1, q.2.1⟩).1 = p.1.1 :=
      h.injOn_imageMap (fun i hi y hy => (hN i (hR' i hi) y hy).1)
        (h.point hN hR ⟨q.1.1, q.2.1⟩).2 p.2.1 (h.imageMap_point hN hR ⟨q.1.1, q.2.1⟩)
    have hp : h.preimage hN hR q = p := Subtype.ext (Prod.ext e₀
      (h.injOn_truncate hN hR p.2.1 (e₀ ▸ (h.preimage hN hR q).2.2) p.2.2
        ((congrArg (fun x => (φ' x (h.preimage hN hR q).1.2).truncate R) e₀.symm).trans
          (h.truncate_pullEquiv hN hR ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩))))
    exact ⟨q, hp ▸ hgraph q⟩

end StrSimplex

end HigherBord
