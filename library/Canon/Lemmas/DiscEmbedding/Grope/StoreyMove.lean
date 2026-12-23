/-
Storeys and null caps carried by diffeomorphisms.
-/
import Canon.Lemmas.DiscEmbedding.Tower.NullCaps

/-!
# Storeys carried by a diffeomorphism

A diffeomorphism keeps the interior, so it carries plumbed discs and tubed discs to such families
with the same pairs, signs, radii and heights. Hence it carries storeys to storeys, their bodies to
their bodies and null double point loops to null double point loops.

## Main definitions and results

* `DiscEmbedding.PlumbedDiscs.map`, `DiscEmbedding.TubedDiscs.map`: the carried discs.
* `DiscEmbedding.IsStorey.map`: storeys carried by a diffeomorphism.
* `DiscEmbedding.HasNullCaps.map`: the state with null caps carried by a diffeomorphism.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J' : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {ι : Type*}

/-- A tube followed by a diffeomorphism is a tube. -/
theorem IsTube.map {Λ : AddSubgroup ℂ} {R : ℂ × ℂ → M} (hR : IsTube J Λ R)
    (h : M ≃ₘ⟮J, J'⟯ N) : IsTube J' Λ (h ∘ R) where
  contMDiff := h.contMDiff.comp hR.contMDiff
  bijective_mfderiv p := by
    rw [mfderiv_comp p (h.contMDiff.mdifferentiableAt (by simp))
      (hR.contMDiff.mdifferentiableAt (by simp))]
    exact ((h.mfderivToContinuousLinearEquiv (by simp) (R p)).bijective).comp
      (hR.bijective_mfderiv p)
  mem_interior p := (h.image_interior (by simp)).subset (mem_image_of_mem h (hR.mem_interior p))
  eq_iff p q := h.injective.eq_iff.trans (hR.eq_iff p q)

namespace PlumbedDiscs

/-- The plumbed discs followed by a diffeomorphism. -/
def map (D : PlumbedDiscs J M ι) (h : M ≃ₘ⟮J, J'⟯ N) : PlumbedDiscs J' N ι where
  toFun i := h ∘ D.toFun i
  radius := D.radius
  pairs := D.pairs
  sign := D.sign
  radius_pos := D.radius_pos
  contMDiffOn i := h.contMDiff.comp_contMDiffOn (D.contMDiffOn i)
  bijective_mfderiv i p hp := by
    rw [mfderiv_comp p (h.contMDiff.mdifferentiableAt (by simp)) (((D.contMDiffOn i).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hp)).mdifferentiableAt (by simp))]
    exact ((h.mfderivToContinuousLinearEquiv (by simp) _).bijective).comp
      (D.bijective_mfderiv i p hp)
  mem_interior i p hp :=
    (h.image_interior (by simp)).subset (mem_image_of_mem h (D.mem_interior i p hp))
  norm_pairs := D.norm_pairs
  separated := D.separated
  plumbed pq hpq a b ha hb := congrArg h (D.plumbed pq hpq a b ha hb)
  eq_imp i j x hx y hy v w hv hw he := D.eq_imp i j x hx y hy v w hv hw (h.injective he)

variable (D : PlumbedDiscs J M ι) (h : M ≃ₘ⟮J, J'⟯ N)

/-- The carried discs are the images of the discs. -/
theorem support_map : (D.map h).support = h '' D.support := by
  simp only [support, disc, image_iUnion, image_image]
  rfl

variable {D}

/-- Attached discs are carried to attached discs. -/
theorem AttachedTo.map {X : Set M} (hD : D.AttachedTo X) :
    (D.map h).AttachedTo (h '' X) :=
  fun i x hx => h.injective.mem_set_image.trans (hD i x hx)

/-- Collars are carried to collars. -/
theorem HasCollar.map {i : ι} {C : ℂ × ℂ → M} (hD : D.HasCollar i C) :
    (D.map h).HasCollar i (h ∘ C) := by
  obtain ⟨δ, hδ, hc⟩ := hD
  exact ⟨δ, hδ, fun s ρ v hρ hv => congrArg h (hc s ρ v hρ hv)⟩

/-- Null double point loops are carried to null double point loops. -/
theorem HasNullDoubleLoops.map {W : Set M} (hD : D.HasNullDoubleLoops W) :
    (D.map h).HasNullDoubleLoops (h '' W) := by
  intro pq hpq hself x γ hγ
  let g : ↥W ≃ₜ ↥(h '' W) := h.toHomeomorph.image W
  obtain ⟨y, rfl⟩ := g.surjective x
  let γ₀ : Path y y := (γ.map g.symm.continuous).cast (g.symm_apply_apply y).symm
    (g.symm_apply_apply y).symm
  have hγ₀ : γ₀.Homotopic (Path.refl y) := hD pq hpq hself y γ₀ fun t => h.injective <| by
    refine Eq.trans ?_ (hγ t)
    exact congrArg Subtype.val (g.apply_symm_apply (γ t))
  have := hγ₀.map (⟨g, g.continuous⟩ : C(↥W, ↥(h '' W)))
  rwa [show γ₀.map g.continuous = γ from Path.ext (funext fun t => g.apply_symm_apply (γ t)),
    show (Path.refl y).map g.continuous = Path.refl (g y) from Path.ext rfl] at this

end PlumbedDiscs

namespace TubedDiscs

/-- The tubed discs followed by a diffeomorphism. -/
def map (T : TubedDiscs J M ι) (h : M ≃ₘ⟮J, J'⟯ N) : TubedDiscs J' N ι where
  toPlumbedDiscs := T.toPlumbedDiscs.map h
  torus pq := h ∘ T.torus pq
  height := T.height
  tubeRadius := T.tubeRadius
  height_pos := T.height_pos
  tubeRadius_pos := T.tubeRadius_pos
  isTube_torus pq hpq := (T.isTube_torus pq hpq).map h
  torus_eq pq hpq a b ha hb := congrArg h (T.torus_eq pq hpq a b ha hb)
  torus_mem pq hpq z hz := T.torus_mem pq hpq z <| by
    rw [T.toPlumbedDiscs.support_map h] at hz
    exact h.injective.mem_set_image.1 hz
  torus_mem_tube pq hpq pq' hpq' z a t ht ha he :=
    T.torus_mem_tube pq hpq pq' hpq' z a t ht ha (h.injective he)
  torus_disjoint pq hpq pq' hpq' hne z z' he :=
    T.torus_disjoint pq hpq pq' hpq' hne z z' (h.injective he)

variable (T : TubedDiscs J M ι) (h : M ≃ₘ⟮J, J'⟯ N)

variable {T} in
/-- Attached stages are carried to attached stages. -/
theorem StagesAttachedTo.map {X : Set M} (hT : T.StagesAttachedTo X) :
    (T.map h).StagesAttachedTo (h '' X) :=
  fun i x hx => h.injective.mem_set_image.trans (hT i x hx)

/-- A carried tube with its punctured torus is the image of the tube with its torus. -/
theorem tube_union_punctured_map (pq : (ι × ℂ) × (ι × ℂ)) :
    (T.map h).tube pq ∪ (T.map h).punctured pq = h '' (T.tube pq ∪ T.punctured pq) := by
  simp only [tube, punctured, image_union, image_image]
  rfl

/-- A carried stage is the image of the stage. -/
theorem stage_map (i : ι) : (T.map h).stage i = h '' T.stage i := by
  simp only [stage, image_union, image_iUnion, image_image, tube, punctured]
  rfl

end TubedDiscs

/-- **Storeys carried by a diffeomorphism.** The caps of the new storey are the carried caps. -/
theorem IsStorey.map (h : M ≃ₘ⟮J, J'⟯ N) {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (hS : IsStorey J X C n P S) :
    IsStorey J' (h '' X) (fun k => h ∘ C k) n ((fun d => ⟨d.1, d.2.map h⟩) '' P) (h '' S) := by
  induction hS with
  | caps D hX hC hD =>
    rw [image_singleton, ← D.support_map h]
    exact IsStorey.caps (D.map h) (hX.map h) (fun k => (hC k).map h) hD
  | @stage X κ _ C n A B PA PB T hX hC hoff hself hA hB ihA ihB =>
    simp only [image_union, image_iUnion, ← T.stage_map h] at ihA ihB ⊢
    refine IsStorey.stage (T.map h) (hX.map h)
      (fun k => (hC k).map h) (fun pq hpq => ?_) hself ihA ihB
    have hi : Injective h := h.injective
    rw [T.tube_union_punctured_map h, disjoint_image_iff hi]
    exact hoff pq hpq

/-- The body of a carried storey is the image of the body. -/
theorem storeyBody_map (h : M ≃ₘ⟮J, J'⟯ N) (P : Set (Σ ι : Type u, PlumbedDiscs J M ι))
    (S : Set M) :
    storeyBody ((fun d => ⟨d.1, d.2.map h⟩) '' P) (h '' S) = h '' storeyBody P S := by
  have hi : Injective h := h.injective
  simp only [storeyBody, biUnion_image, image_sdiff hi, image_iUnion, image_image]
  rfl

/-- **Null caps carried by a diffeomorphism.** -/
theorem HasNullCaps.map {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} (hC : HasNullCaps J X C)
    (h : M ≃ₘ⟮J, J'⟯ N) : HasNullCaps J' (h '' X) fun k => h ∘ C k := by
  obtain ⟨n, P, S, hn, hS, hP⟩ := hC
  refine ⟨n, _, _, hn, hS.map h, forall_mem_image.2 fun d hd => ?_⟩
  have hi : Injective h := h.injective
  rw [storeyBody_map h, ← h.image_interior (by simp), ← image_sdiff hi, ← image_sdiff hi]
  exact (hP d hd).map h

end DiscEmbedding
