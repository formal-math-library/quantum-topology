import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Union
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FrameSlice

/-!
# Evaluation of families of bordisms at the points of a simplex

A chain of smooth families of bordisms over an extended simplex gives a string of embedded bordisms
at each point of the topological simplex.  The family extends to one of long manifolds that are
products near the cuts and beyond the outer ones, and pulling it back along a map with relatively
compact image that fixes the topological simplex brings it into one euclidean space.

## Main definitions

* `CobordismProgram.Topological.chainGraph x s`: the times and the union of the chain `x` at `s`.

## Main results

* `CobordismProgram.Topological.isMember_straight_comp_stdToExt`
* `CobordismProgram.Topological.cutGraph_eq_chainGraph`
-/

open CategoryTheory Limits Opposite Set TopCat HigherBord CobordismProgram.Submanifolds
open CobordismProgram.CutsResolution CobordismProgram.LongManifold CobordismProgram.Stages
open CobordismProgram.Smoothing
open Canon (TopologicalSimplex)
open scoped Topology

noncomputable section

namespace CobordismProgram.Topological

variable {d l p N : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}

/-- Squashing does not change the family over the topological simplex. -/
theorem mem_graph_squashed (τ : Fin (l + 1) → ℝ)
    (A : LongCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d p l) {s : TopologicalSimplex l}
    {z : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l}
    (hz : graphParam z = stdToExt s) : z ∈ (A.squashed τ).graph ↔ z ∈ A.graph := by
  have h : squash τ (graphParam z) = graphParam z := by
    rw [hz]
    exact squash_eq_self τ s.2.1
  exact Iff.of_eq (congrArg (· ∈ A.graph)
    (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl h)) rfl) rfl))

/-- The part of a member between two times depends only on the graph there. -/
theorem restrict_frameSlice_congr
    {G G' : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l)} {s : ExtSimplex l}
    {a b : ℝ} (h : ∀ z, graphParam z = s → graphTime z ∈ Icc a b → (z ∈ G ↔ z ∈ G')) :
    GMTW.restrict (frameSlice G s) a b = GMTW.restrict (frameSlice G' s) a b :=
  Set.ext fun _ ↦ and_congr_left fun hz ↦ forall_congr' fun _ ↦ h _ rfl hz

/-- The times of the objects of a chain of families of bordisms at a parameter and the union of its
morphisms there. -/
def chainGraph (x : ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d l) p)
    (s : ExtSimplex l) : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ) :=
  (fun i ↦ (x.obj i).time s, GMTW.restrict (frameSlice (extendChain x).graph s) ((x.obj 0).time s)
    ((x.obj (Fin.last p)).time s))

section

variable {x : ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d l) p}
  {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (N + 1))}
  {hv : IsSmoothCuts (kind θ (N + 1)) d p v}
  (h : toLongCuts θ hv = (extendChain x).squashed fun _ ↦ 1)

include h

/-- The cuts of the family of a chain are the times of its objects. -/
theorem cuts_eq_time (s : TopologicalSimplex l) (i : Fin (p + 1)) :
    (v (stdToExt s)).1 i = (x.obj i).time (stdToExt s) :=
  (congrFun (congrFun (congrArg LongCuts.cuts h) i) (stdToExt s)).trans
    (congrArg (x.obj i).time (squash_eq_self _ s.2.1))

/-- The graph of the family of a chain is the extension of the chain. -/
theorem mem_valueGraph_iff_mem_extendChain {s : TopologicalSimplex l}
    {z : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l}
    (hz : graphParam z = stdToExt s) :
    z ∈ valueGraph (fun s ↦ (v s).2) ↔ z ∈ (extendChain x).graph :=
  (Iff.of_eq (congrArg (fun A : LongCuts _ _ _ _ _ ↦ z ∈ A.graph) h)).trans
    (mem_graph_squashed _ _ hz)

/-- Where the extension of a chain is a product, so are the members of its family. -/
theorem member_add_single_eq {s : TopologicalSimplex l} {I : Set ℝ}
    {B : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d l}
    (hI : ∀ z, graphParam z = stdToExt s → graphTime z ∈ I →
      (z ∈ (extendChain x).graph ↔ z ∈ B.cylinder)) {e : EuclideanSpace ℝ (Fin (N + 1))}
    {c : ℝ} (he : e 0 ∈ I) (hec : e 0 + c ∈ I) :
    (v (stdToExt s)).2 (e + EuclideanSpace.single 0 c) = (v (stdToExt s)).2 e :=
  apply_add_single_eq (v := fun s ↦ (v s).2) hv.1.2.2.2.1 B.translate_mem (fun z hz ht ↦
    (mem_valueGraph_iff_mem_extendChain h hz).trans (hI z hz ht)) he hec

/-- The family of a chain over the topological simplex is collared and straight. -/
theorem isMember_straight_comp_stdToExt :
    (straightClass (kind θ (N + 1)) d p).IsMember (v ∘ stdToExt) := by
  have hcol : ∀ i, ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
      ∀ z : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l,
        |graphTime z - (x.obj i).time (graphParam z)| < ε (graphParam z) →
          (z ∈ (extendChain x).graph ↔ z ∈ (x.obj i).cylinder) := fun i ↦ by
    have := exists_collar_longGraph_comp (x.map (homOfLE (Fin.zero_le i)))
      (x.map (homOfLE (Fin.le_last i)))
    rwa [← Functor.map_comp, homOfLE_comp] at this
  choose ε hε hpos hcol using hcol
  refine ⟨⟨(cutsClass _ _ p).comp hv.1 ⟨_, continuous_stdToExt⟩, fun s₀ ↦ ?_⟩, fun s e c hec ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Finite.exists_min fun i ↦ ε i (stdToExt s₀)
    refine ⟨ε k (stdToExt s₀) / 2, half_pos (hpos _ _), ?_⟩
    have hev : ∀ i, ∀ᶠ s in 𝓝 s₀, ε k (stdToExt s₀) / 2 < ε i (stdToExt s) := fun i ↦
      ((hε i).comp continuous_stdToExt).continuousAt.eventually_const_lt
        ((half_lt_self (hpos _ _)).trans_le (hk i))
    refine (Filter.eventually_all.2 hev).mono fun s hs i e c h₁ h₂ ↦ ?_
    refine member_add_single_eq h (I := Metric.ball ((v (stdToExt s)).1 i) (ε i (stdToExt s)))
      (B := x.obj i) (fun z hz ht ↦ hcol i z ?_) (h₁.trans (hs i)) (h₂.trans (hs i))
    rw [hz, ← cuts_eq_time h]
    exact ht
  · obtain ⟨δ, -, hδpos, hδ⟩ := exists_collar_longGraph_left
      (x.map (homOfLE (Fin.zero_le (Fin.last p))))
    obtain ⟨δ', -, hδpos', hδ'⟩ := exists_collar_longGraph_right
      (x.map (homOfLE (Fin.zero_le (Fin.last p))))
    rcases hec with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine member_add_single_eq h (I := Iic ((v (stdToExt s)).1 0)) (B := x.obj 0)
        (fun z hz ht ↦ hδ z ?_) h₁ h₂
      rw [hz, ← cuts_eq_time h]
      exact (mem_Iic.1 ht).trans_lt (lt_add_of_pos_right _ (hδpos _))
    · refine member_add_single_eq h (I := Ici ((v (stdToExt s)).1 (Fin.last p)))
        (B := x.obj (Fin.last p)) (fun z hz ht ↦ hδ' z ?_) h₁ h₂
      rw [hz, ← cuts_eq_time h]
      exact (sub_lt_self _ (hδpos' _)).trans_le (mem_Ici.1 ht)

/-- The part of a member between the outer cuts is the graph of the chain. -/
theorem cutGraph_eq_chainGraph (s : TopologicalSimplex l) :
    cutGraph θ (v (stdToExt s)) = chainGraph x (stdToExt s) := by
  rw [cutGraph, chainGraph, ← frameSlice_valueGraph (v := fun s ↦ (v s).2) hv.1.2.2.2.1,
    funext (cuts_eq_time h s)]
  exact congrArg (Prod.mk _) (restrict_frameSlice_congr fun z hz _ ↦
    mem_valueGraph_iff_mem_extendChain h hz)

end

variable (x : ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d l) p)

/-- The graph of a chain over a face or a degeneracy of the extended simplex. -/
theorem chainGraph_pullback {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    chainGraph (x ⋙ pullbackFunctor f) s = chainGraph x (ExtSimplex.map f s) := by
  rw [chainGraph, ← extendChain_pullback]
  rfl

/-- The graph of a chain with objects left out or repeated. -/
theorem chainGraph_whiskerLeft {q : ℕ} (f : Fin (q + 1) →o Fin (p + 1)) (s : ExtSimplex l) :
    chainGraph (x.whiskerLeft f.monotone.functor) s = ((chainGraph x s).1 ∘ f,
      GMTW.restrict (chainGraph x s).2 ((chainGraph x s).1 (f 0))
        ((chainGraph x s).1 (f (Fin.last q)))) := by
  have hf : f 0 ≤ f (Fin.last q) := f.monotone (Fin.zero_le _)
  refine Prod.ext rfl (Eq.trans ?_ (GMTW.restrict_restrict _
    (CobHom.time_le (x.map (homOfLE (Fin.zero_le (f 0)))) s)
    (CobHom.time_le (x.map (homOfLE (Fin.le_last (f (Fin.last q))))) s)).symm)
  refine restrict_frameSlice_congr fun z hz ht ↦ ?_
  subst hz
  show z ∈ longGraph (x.map (homOfLE hf)) ↔ z ∈ longGraph (x.map (homOfLE _))
  rw [show x.map (homOfLE (Fin.zero_le (Fin.last p))) = x.map (homOfLE (Fin.zero_le (f 0))) ≫
      x.map (homOfLE hf) ≫ x.map (homOfLE (Fin.le_last (f (Fin.last q)))) by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl]
  exact ((mem_longGraph_comp_of_ge _ _ ht.1).trans (mem_longGraph_comp_of_le _ _ ht.2)).symm

end CobordismProgram.Topological
