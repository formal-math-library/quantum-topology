/-
Gluing decompositions followed by further decompositions, and images of blobs.
-/
import Canon.BlobComplex.BlobComplex
import Canon.Lemmas.BlobComplex.SkeinRelations
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Blobs under further gluing

A gluing decomposition of `W` followed by one from `W` to `W'` has the stages of the first, and
a component of a stage is the closure of its interior points, on which no gluing is felt. So
containment of blobs can be read off their images in `W'`.

## Main results

* `BlobComplex.GluingSequence.IsStage.append`: stages survive further gluing.
* `BlobComplex.SystemOfFields.glueAlong_append`: gluing fields along a composite decomposition.
* `BlobComplex.subset_of_proj_image_subset`: images under gluing reflect containment of blobs.
* `BlobComplex.eq_of_proj_comp_eq`: further gluing does not confuse parametrised blobs.
-/

open Set Topology

universe w

noncomputable section

namespace BlobComplex

/-- The map of a composite decomposition is the composite of the maps. -/
theorem GluingSequence.proj_append : ∀ {k : ℕ} {X Z W : Manifold k}
    (d : GluingSequence X Z) (d' : GluingSequence Z W) (x : X),
    (d.append d').proj x = d'.proj (d.proj x)
  | _, _, _, _, .homeo e, d', x => GluingSequence.proj_homeo_append e d' x
  | _, _, _, _, .glue g h, d', x => GluingSequence.proj_append h d' (g.proj x)

/-- A stage of a decomposition is a stage of every decomposition continuing it. -/
theorem GluingSequence.IsStage.append {k : ℕ} {X W W' Z : Manifold k} {h : GluingSequence X W}
    {d₁ : GluingSequence X Z} {d₂ : GluingSequence Z W} (H : h.IsStage d₁ d₂)
    (d : GluingSequence W W') : (h.append d).IsStage d₁ (d₂.append d) := by
  induction H with
  | here h => exact .here _
  | later g _ ih => exact .later g (ih d)

/-- Gluing along a composite decomposition is gluing along one and then along the other. -/
theorem SystemOfFields.glueAlong_append {N : ℕ} (S : SystemOfFields N) :
    ∀ {k : ℕ} {X Z W : Manifold k} (d : GluingSequence X Z) (d' : GluingSequence Z W)
      (x : S.Field X), S.glueAlong (d.append d') x = (S.glueAlong d x).bind (S.glueAlong d')
  | _, _, _, _, .homeo e, d', x => S.glueAlong_homeo_append e d' x
  | _, _, _, _, .glue g h, d', x => by
    show (S.glue g x).bind _ = ((S.glue g x).bind _).bind _
    rw [Option.bind_assoc]
    exact Option.bind_congr fun b _ => glueAlong_append S h d' b

/-- The field glued along a decomposition determines the field on the pieces. -/
theorem SystemOfFields.eq_of_glueAlong_eq_some {N : ℕ} (S : SystemOfFields N) :
    ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W) {x y : S.Field X} {w : S.Field W},
      S.glueAlong h x = some w → S.glueAlong h y = some w → x = y
  | _, _, _, .homeo e, _, _, _, hx, hy =>
    (S.map e).injective (Option.some.inj (hx.trans hy.symm))
  | _, _, _, .glue g h, x, y, w, hx, hy => by
    obtain ⟨a, ha, hax⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨b, hb, hby⟩ := Option.bind_eq_some_iff.1 hy
    obtain rfl := eq_of_glueAlong_eq_some S h hax hby
    exact S.glue_injective g x y (Option.isSome_iff_exists.2 ⟨a, ha⟩) (ha.trans hb.symm)

/-- If every term of a combination glues, the coefficient of a glued term is that of the term. -/
theorem SystemOfFields.glueLinear_apply_of_eq_some {N k : ℕ} (S : SystemOfFields N)
    {K : Type w} [CommRing K] {X W : Manifold k} (h : GluingSequence X W)
    (y : S.LinearFields K X) {a : S.Field X} {v : S.Field W}
    (ha : S.glueAlong h a = some v) : S.glueLinear K h y v = y a := by
  classical
  simp only [glueLinear, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · intro b _ hba
    cases hb : S.glueAlong h b with
    | none => simp
    | some v' =>
      have hne : v' ≠ v := fun e => hba (S.eq_of_glueAlong_eq_some h (e ▸ hb) ha)
      simp [Finsupp.single_eq_of_ne' hne]
  · intro h'
    simp [Finsupp.notMem_support_iff.1 h']

/-- The interior points of a ball are dense. -/
theorem Manifold.IsBall.dense_compl_boundarySet {k : ℕ} {P : Manifold (k + 1)} (hP : P.IsBall) :
    Dense (P.boundarySet)ᶜ := by
  obtain ⟨e⟩ := hP
  have hball : Dense {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
      ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1} := by
    refine Subtype.dense_iff.2 fun x hx => ?_
    rw [show Subtype.val '' {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
        ‖(x : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1} =
        Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, mem_ball_zero_iff]
      exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz,
        fun hy => ⟨⟨y, mem_closedBall_zero_iff.2 hy.le⟩, hy, rfl⟩⟩,
      closure_ball _ one_ne_zero]
    exact hx
  refine (e.symm.surjective.denseRange.dense_image e.symm.continuous hball).mono ?_
  rintro _ ⟨x, hx, rfl⟩ hmem
  have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding (e.symm x)).2 hmem
  rw [e.apply_symm_apply, TopManifold.boundary_closedBall] at h
  simp only [Set.mem_ofPred_eq] at hx h
  linarith

/-- If the image of a component ball of a stage lies in the image of a closed set under further
gluing, the ball lies in the closed set. -/
theorem subset_of_proj_image_subset {n : ℕ} {M W Z P R : Manifold (n + 1)}
    (d : GluingSequence M W) (d₂ : GluingSequence Z M) (e : P.sum R ≃ₜ Z) (hP : P.IsBall)
    {C : Set M} (hC : IsClosed C)
    (hsub : d.proj '' range (fun p => d₂.proj (e (Sum.inl p))) ⊆ d.proj '' C) :
    range (fun p => d₂.proj (e (Sum.inl p))) ⊆ C := by
  have hcont : Continuous fun p => d₂.proj (e (Sum.inl p)) :=
    d₂.proj.continuous.comp (e.continuous.comp continuous_inl)
  have hint : ∀ p ∉ P.boundarySet, d₂.proj (e (Sum.inl p)) ∈ C := fun p hp => by
    obtain ⟨c, hc, hcp⟩ := hsub ⟨_, mem_range_self p, rfl⟩
    have hne : d₂.proj (e (Sum.inl p)) ∉ TopManifold.boundary (n + 1) M :=
      d₂.proj_notMem_boundary fun h => hp
        ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
          (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p).1 h)
    exact (d.eq_of_proj_eq hne hcp.symm).symm ▸ hc
  rintro _ ⟨p, rfl⟩
  exact closure_minimal hint (hC.preimage hcont) (hP.dense_compl_boundarySet p)

/-- A parametrisation of a component ball of a stage is determined by its composite with further
gluing: it is determined on interior points, which are dense. -/
theorem eq_of_proj_comp_eq {n : ℕ} {M W Z P R : Manifold (n + 1)} (d : GluingSequence M W)
    (d₂ : GluingSequence Z M) (e : P.sum R ≃ₜ Z) (hP : P.IsBall) (b : C(P, M))
    (h : ∀ p, d.proj (d₂.proj (e (Sum.inl p))) = d.proj (b p)) (p : P) :
    d₂.proj (e (Sum.inl p)) = b p := by
  have hcont : Continuous fun p => d₂.proj (e (Sum.inl p)) :=
    d₂.proj.continuous.comp (e.continuous.comp continuous_inl)
  refine closure_minimal (fun q hq => ?_) (isClosed_eq hcont b.continuous)
    (hP.dense_compl_boundarySet p)
  exact d.eq_of_proj_eq (d₂.proj_notMem_boundary fun h' => hq
    ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (e.isOpenEmbedding.comp IsOpenEmbedding.inl) q).1 h')) (h q)

end BlobComplex

end
