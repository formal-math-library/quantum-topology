/-
Stages of gluing decompositions and the blobs in them.
-/
import Canon.BlobComplex.Configuration
import Canon.BlobComplex.LocalRelations
import Canon.Lemmas.BlobComplex.Interior
import Mathlib.Analysis.Convex.Topology

/-!
# Stages of gluing decompositions

Two stages of a gluing decomposition are connected by a decomposition, gluing identifies only
boundary points, and so a blob inside another comes from a component inside its component.
-/

open Set Topology

noncomputable section

namespace BlobComplex

variable {k : ℕ}

/-- A ball has interior points. -/
theorem Manifold.IsBall.exists_notMem_boundary {P : Manifold (k + 1)} (hP : P.IsBall) :
    ∃ p : P, p ∉ TopManifold.boundary (k + 1) P := by
  obtain ⟨e⟩ := hP
  refine ⟨e.symm ⟨0, by simp⟩, fun h => ?_⟩
  have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding _).2 h
  rw [e.apply_symm_apply, TopManifold.boundary_closedBall] at this
  simp at this

/-- A ball is connected. -/
theorem Manifold.IsBall.preconnectedSpace {P : Manifold k} (hP : P.IsBall) :
    PreconnectedSpace P := by
  obtain ⟨e⟩ := hP
  have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields n)

/-- Gluing after the identity changes nothing. -/
theorem glueAlong_refl {X : Manifold k} (x : S.Field X) :
    S.glueAlong (.homeo (Homeomorph.refl X)) x = some x :=
  congrArg some (S.map_refl X x)

end SystemOfFields

/-- The decompositions before and after a stage compose to the whole one. -/
theorem GluingSequence.IsStage.proj_proj {k : ℕ} {X W Z : Manifold k} {h : GluingSequence X W}
    {d₁ : GluingSequence X Z} {d₂ : GluingSequence Z W} (H : h.IsStage d₁ d₂) :
    ∀ x, d₂.proj (d₁.proj x) = h.proj x := by
  induction H with
  | here h => exact fun _ => rfl
  | later g _ ih => exact fun x => ih (g.proj x)

/-- Two stages are joined by a decomposition, in one order or the other. -/
theorem GluingSequence.IsStage.comparable {N : ℕ} (S : SystemOfFields N) :
    ∀ {k : ℕ} {X W Z Z' : Manifold k} {h : GluingSequence X W} {d₁ : GluingSequence X Z}
      {d₂ : GluingSequence Z W} {d₁' : GluingSequence X Z'} {d₂' : GluingSequence Z' W},
      h.IsStage d₁ d₂ → h.IsStage d₁' d₂' →
      (∃ d : GluingSequence Z Z', (∀ x, d₂.proj x = d₂'.proj (d.proj x)) ∧
        ∀ a, S.glueAlong d₁' a = (S.glueAlong d₁ a).bind (S.glueAlong d)) ∨
      ∃ d : GluingSequence Z' Z, (∀ x, d₂'.proj x = d₂.proj (d.proj x)) ∧
        ∀ a, S.glueAlong d₁ a = (S.glueAlong d₁' a).bind (S.glueAlong d) := by
  intro k X W Z Z' h d₁ d₂ d₁' d₂' H H'
  induction H with
  | here h =>
    exact Or.inl ⟨d₁', fun x => (H'.proj_proj x).symm, fun a => by rw [S.glueAlong_refl]; rfl⟩
  | @later k X Y Z W g h d₁ d₂ H ih =>
    cases H' with
    | here =>
      exact Or.inr ⟨.glue g d₁, fun x => (H.proj_proj (g.proj x)).symm,
        fun a => by rw [S.glueAlong_refl]; rfl⟩
    | later _ H' =>
      rcases ih H' with ⟨d, hd, hd'⟩ | ⟨d, hd, hd'⟩
      · exact Or.inl ⟨d, hd, fun a => by
          show (S.glue g a).bind _ = ((S.glue g a).bind _).bind _
          rw [Option.bind_assoc]
          exact Option.bind_congr fun b _ => hd' b⟩
      · exact Or.inr ⟨d, hd, fun a => by
          show (S.glue g a).bind _ = ((S.glue g a).bind _).bind _
          rw [Option.bind_assoc]
          exact Option.bind_congr fun b _ => hd' b⟩

variable {n : ℕ} {M P R Q R' Z Z' : Manifold (n + 1)}

/-- A component whose image lies in the image of a component of a later stage is mapped into
that component. -/
theorem proj_mem_component (hP : P.IsBall) (d : GluingSequence Z Z') (d₂' : GluingSequence Z' M)
    (e : P.sum R ≃ₜ Z) (e' : Q.sum R' ≃ₜ Z')
    (hsub : ∀ p, ∃ q, d₂'.proj (d.proj (e (Sum.inl p))) = d₂'.proj (e' (Sum.inl q))) (p : P) :
    d.proj (e (Sum.inl p)) ∈ range fun q => e' (Sum.inl q) := by
  have := hP.preconnectedSpace
  obtain ⟨p₀, hp₀⟩ := hP.exists_notMem_boundary
  have hopen : IsOpen (range fun q => e' (Sum.inl q)) :=
    (e'.isOpenEmbedding.comp IsOpenEmbedding.inl).isOpen_range
  have hclosed : IsClosed (range fun q => e' (Sum.inl q)) :=
    (isCompact_range (e'.continuous.comp continuous_inl)).isClosed
  have hcont : Continuous fun p => d.proj (e (Sum.inl p)) :=
    d.proj.continuous.comp (e.continuous.comp continuous_inl)
  have hint : d.proj (e (Sum.inl p₀)) ∈ range fun q => e' (Sum.inl q) := by
    obtain ⟨q, hq⟩ := hsub p₀
    refine ⟨q, (d₂'.eq_of_proj_eq (d.proj_notMem_boundary ?_) hq).symm⟩
    exact fun h => hp₀ ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p₀).1 h)
  have hall := IsClopen.eq_univ ⟨hclosed.preimage hcont, hopen.preimage hcont⟩ ⟨p₀, hint⟩
  exact hall.symm.subset (mem_univ p)

end BlobComplex

end
