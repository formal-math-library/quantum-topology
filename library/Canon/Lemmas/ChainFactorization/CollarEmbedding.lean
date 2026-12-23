/-
Laws of the embeddings that cubes induce on collars of a linear subspace.
-/
import Canon.ChainFactorization.Collar

/-!
# Embeddings of collars around `ℝ^d` in `ℝ^n`

The passage from an embedding of unions of `(d + 1)`-cubes to one of the collars keeps
identities, composition and disjointness of images, and is continuous.

## Main results

* `ChainFactorization.Collar.emb_id`, `emb_comp`, `disjoint_range_emb`, `continuous_emb`.
-/

open Topology FactorizationHomology
open scoped unitInterval ContDiff

noncomputable section

namespace ChainFactorization.Collar

variable {d n : ℕ} {h : d ≤ n} {k l : ℕ}

theorem emb_id (k : ℕ) :
    collarEmbedding h (Emb1.id (Sum.inl k : Piece (d + 1))) = Emb1.id _ := by
  refine Emb1.ext (ContinuousMap.ext fun p => mk_cubePoint p) (ContinuousMap.ext fun q => ?_)
  obtain ⟨p, t⟩ := q
  change path (ContinuousMap.id _) 1 (p, t) = 1
  rw [path_apply, show map (ContinuousMap.id _) p = p from mk_cubePoint p, ContinuousMap.one_apply,
    map_one, mul_one, mul_inv_cancel]

theorem emb_comp {m : ℕ} (e' : Emb1 (Sum.inl l : Piece (d + 1)) (Sum.inl m))
    (e : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l)) :
    collarEmbedding h (e'.comp e) = (collarEmbedding h e').comp (collarEmbedding h e) := by
  have h₁ : ∀ p, map (h := h) (e'.comp e).map p = map e'.map (map e.map p) := fun p => by
    rw [map_apply, map_apply, map_apply, cubePoint_mk, mk_mk]
    rfl
  refine Emb1.ext (ContinuousMap.ext h₁) (ContinuousMap.ext fun q => ?_)
  obtain ⟨p, t⟩ := q
  change path (e'.comp e).map (e'.comp e).path (p, t) =
    path e'.map e'.path (map e.map p, t) * path e.map e.path (p, t)
  rw [path_apply, path_apply, path_apply, h₁, cubePoint_map, map_apply e.map p, radialAt_mk,
    Emb1.comp_path_apply, map_mul]
  group

theorem disjoint_range_emb {k' : ℕ} {e : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l)}
    {e' : Emb1 (Sum.inl k' : Piece (d + 1)) (Sum.inl l)}
    (he : Disjoint (Set.range e.map) (Set.range e'.map)) :
    Disjoint (Set.range (collarEmbedding h e).map) (Set.range (collarEmbedding h e').map) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  refine Set.disjoint_left.1 he ⟨cubePoint h k p, rfl⟩ ⟨cubePoint h k' q, ?_⟩
  have h₁ := congrArg (cubePoint h l) hq
  change cubePoint h l (map e'.map q) = cubePoint h l (map e.map p) at h₁
  rwa [cubePoint_map, cubePoint_map] at h₁

variable (h) in
theorem continuous_emb :
    Continuous (collarEmbedding h : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l) →
      Emb1 (Sum.inr (collar h k) : Piece n) (Sum.inr (collar h l))) := by
  have hev : Continuous fun q : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l) ×
      (collar h k).support => q.1.map (cubePoint h k q.2) :=
    continuous_eval.comp (((Emb1.continuous_map _ _).comp continuous_fst).prodMk
      (continuous_cubePoint.comp continuous_snd))
  have hmap : Continuous fun q : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l) ×
      (collar h k).support => map (h := h) q.1.map q.2 :=
    continuous_mk_comp hev continuous_snd
  refine Continuous.subtype_mk (Continuous.prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ hmap)
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
  have ht : Continuous fun q : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l) ×
      ((collar h k).support × I) => (q.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hp : Continuous fun q : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l) ×
      ((collar h k).support × I) => q.2.1 := continuous_fst.comp continuous_snd
  have hγ : Continuous fun q : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l) ×
      ((collar h k).support × I) => q.1.path (cubePoint h k q.2.1, q.2.2) :=
    continuous_eval.comp (((Emb1.continuous_path _ _).comp continuous_fst).prodMk
      ((continuous_cubePoint.comp hp).prodMk (continuous_snd.comp continuous_snd)))
  have h₁ := Continuous.comp continuous_radialAt (hp.prodMk hγ)
  have h₂ := Continuous.comp continuous_logRadius_val (hmap.comp (continuous_fst.prodMk hp))
  have h₃ := Continuous.comp continuous_logRadius_val hp
  have h₄ := Continuous.comp (continuous_scaleGL (d := d) (n := n)) (ht.mul h₂)
  have h₅ := Continuous.comp (continuous_scaleGL (d := d) (n := n)) (ht.mul h₃)
  exact (h₄.mul h₁).mul h₅.inv

end ChainFactorization.Collar
