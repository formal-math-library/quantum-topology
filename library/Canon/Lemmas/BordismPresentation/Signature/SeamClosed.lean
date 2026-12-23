/-
The closed manifold made of two bounding manifolds of one boundary.
-/
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.Bordism.BoundingPrecomp
import Canon.Lemmas.Bordism.FaceCollar
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.SeamGluing

/-!
# Two bounding manifolds glued along their boundaries

A bounding manifold `W` of `P` and a bounding manifold `W'` of `P'` with the opposite orientation
glue, through an orientation-preserving diffeomorphism `φ : P → P'`, to a closed oriented
manifold: the manifold on which `BordismB.Bounding.IsCobordant` asks for a bounding manifold.

## Main results

* `BordismB.Bounding.exists_isSeamGluing`: the closed manifold exists.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}

/-- A bounding manifold glued to another one with the opposite orientation along their boundaries,
through an orientation-preserving diffeomorphism of the boundaries, is a closed oriented
manifold. -/
theorem exists_isSeamGluing [BoundarylessManifold I P] (W : Bounding I P o)
    (W' : Bounding I P' o') (φ : P ≃ₘ^∞⟮I, I⟯ P') (hφ : o.Preserves o' φ) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : CompactSpace V)
      (_ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V)
      (_ : IsManifold ((𝓡∂ 1).prod I) ∞ V) (_ : BoundarylessManifold ((𝓡∂ 1).prod I) V)
      (oV : Manifold.Orientation ((𝓡∂ 1).prod I) V)
      (k : W.carrier → V) (k' : W'.carrier → V),
      IsSeamGluing ((𝓡∂ 1).prod I) I W.collar (W'.collar ∘ Prod.map id φ) W.orientation
        (-W'.orientation) oV k k' := by
  have : CompactSpace P := W.compactSpace_boundary
  set c₂ : EuclideanHalfSpace 1 × P → W'.carrier := W'.collar ∘ Prod.map id φ with hc₂def
  have hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ c₂ :=
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr
      φ).isLocalDiffeomorph_comp_diffeomorph_iff.2 W'.isLocalDiffeomorph_collar
  have hi₂ : Injective c₂ := W'.injective_collar.comp (injective_id.prodMap φ.injective)
  have hc₂o : (BordismB.halfLine.prod o).Preserves (-W'.orientation) c₂ := fun x =>
    Manifold.Orientation.PreservesAt.comp
      (W'.reverses_collar (Prod.map id φ x))
      (Manifold.Orientation.Preserves.prodMap (fun t => BordismB.halfLine.preservesAt_id t) hφ
        mdifferentiable_id (φ.mdifferentiable (by simp)) x)
      ((W'.isLocalDiffeomorph_collar.contMDiff.mdifferentiable (by simp)) _)
      ((mdifferentiable_id.prodMap (φ.mdifferentiable (by simp))) x)
  have hcl₁ : IsClosedEmbedding fun y : P => W.collar (Manifold.halfLineMk 0, y) :=
    Manifold.isClosedEmbedding_of_collar W.isLocalDiffeomorph_collar.contMDiff.continuous
      W.injective_collar fun _ => rfl
  have hcl₂ : IsClosedEmbedding fun y : P => c₂ (Manifold.halfLineMk 0, y) :=
    Manifold.isClosedEmbedding_of_collar hc₂.contMDiff.continuous hi₂ fun _ => rfl
  set a : P → W.carrier := fun y => W.collar (Manifold.halfLineMk 0, y) with ha
  set b : P → W'.carrier := fun y => c₂ (Manifold.halfLineMk 0, y) with hb₀
  have hT2 : T2Space (GluedSpace a b) := GluedSpace.t2Space hcl₁ hcl₂
  have hK : CompactSpace (GluedSpace a b) := Quot.compactSpace
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) (GluedSpace a b) :=
    Manifold.gluedChartedSpace W.isLocalDiffeomorph_collar W.injective_collar hc₂ hi₂
      (fun _ => rfl) (fun _ => rfl)
  have hM : IsManifold ((𝓡∂ 1).prod I) ∞ (GluedSpace a b) :=
    Manifold.isManifold_gluedChartedSpace W.isLocalDiffeomorph_collar W.injective_collar hc₂ hi₂
      (fun _ => rfl) (fun _ => rfl)
  let k : W.carrier → (GluedSpace a b) := GluedSpace.inl _ _
  let k' : W'.carrier → (GluedSpace a b) := GluedSpace.inr _ _
  have hki : Injective k := GluedSpace.inl_injective hcl₁.injective hcl₂.injective
  have hki' : Injective k' := GluedSpace.inr_injective hcl₁.injective hcl₂.injective
  have hcov : range k ∪ range k' = univ := eq_univ_of_forall fun x => by
    rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  have heq : ∀ a b, k a = k' b ↔ ∃ y : P,
      a = W.collar (Manifold.halfLineMk 0, y) ∧ b = c₂ (Manifold.halfLineMk 0, y) := fun _ _ =>
    GluedSpace.inl_eq_inr_iff hcl₁.injective hcl₂.injective
  have hoff : ∀ {α : Type} (c : EuclideanHalfSpace 1 × P → α) (a : α),
      a ∉ c '' {p | p.1.1 0 = 0} → a ∉ range fun y : P => c (Manifold.halfLineMk 0, y) := by
    rintro α c a ha ⟨y, rfl⟩
    exact ha ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
  have hl : ∀ a, a ∉ W.collar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k a := fun a ha =>
    Manifold.isLocalDiffeomorphAt_glue_inl W.isLocalDiffeomorph_collar W.injective_collar hc₂ hi₂
      (fun _ => rfl) (fun _ => rfl) (hoff _ a ha)
  have hl' : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k' b := fun b hb =>
    Manifold.isLocalDiffeomorphAt_glue_inr W.isLocalDiffeomorph_collar W.injective_collar hc₂ hi₂
      (fun _ => rfl) (fun _ => rfl) (hoff _ b hb)
  have hb : ∀ y : P, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞
      (seamBicollar W.collar c₂ k k') (0, y) := fun y =>
    Manifold.isLocalDiffeomorphAt_glueBicollar W.isLocalDiffeomorph_collar W.injective_collar
      hc₂ hi₂ (fun _ => rfl) (fun _ => rfl) (0, y)
  obtain ⟨oV, ⟨ho, ho'⟩, -⟩ := Manifold.Orientation.existsUnique_of_seamGluing
    W.orientation (-W'.orientation) o W.isLocalDiffeomorph_collar W.injective_collar
    W.reverses_collar hc₂ hi₂ hc₂o hki hki' hcov heq hl hl' hb
  have himage : c₂ '' {p | p.1.1 0 = 0} = W'.collar '' {p | p.1.1 0 = 0} := by
    rw [hc₂def, image_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · exact fun hp => ⟨(p.1, φ.symm p.2), hp, Prod.ext rfl (φ.apply_symm_apply p.2)⟩
  have hbl : BoundarylessManifold ((𝓡∂ 1).prod I) (GluedSpace a b) := by
    refine ⟨fun x => ?_⟩
    have hseam : ∀ y : P,
        ((𝓡∂ 1).prod I).IsInteriorPoint (k (W.collar (Manifold.halfLineMk 0, y))) := fun y => by
      have h0 : k (W.collar (Manifold.halfLineMk 0, y)) = seamBicollar W.collar c₂ k k' (0, y) := by
        simp [seamBicollar]
      rw [h0]
      exact ((hb y).isInteriorPoint_iff (by simp)).1
        (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod I))
    rcases hcov.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W.collar '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
        obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 ht
        exact hseam y
      · refine ((hl w hw).isInteriorPoint_iff (by simp)).1 ?_
        refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hwb => hw ?_
        exact W.boundary_eq ▸ hwb
    · by_cases hw : w ∈ c₂ '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
        obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 ht
        rw [← (heq _ _).2 ⟨y, rfl, rfl⟩]
        exact hseam y
      · refine ((hl' w hw).isInteriorPoint_iff (by simp)).1 ?_
        refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hwb => hw ?_
        rw [himage]
        exact W'.boundary_eq ▸ hwb
  exact ⟨GluedSpace a b, inferInstance, hT2, hK, inferInstance, hM, hbl, oV, k, k',
    ⟨GluedSpace.continuous_inl, GluedSpace.continuous_inr⟩, ⟨hki, hki'⟩, ⟨hcov, heq⟩,
    fun a ha => ⟨hl a ha, ho a ha⟩, fun b hb' => ⟨hl' b hb', ho' b hb'⟩, hb,
    ⟨hcl₁, univ, isOpen_univ, fun _ => mem_univ _, W.injective_collar.injOn,
      fun x => W.isLocalDiffeomorph_collar x.1⟩,
    ⟨hcl₂, univ, isOpen_univ, fun _ => mem_univ _, hi₂.injOn, fun x => hc₂ x.1⟩⟩

end BordismB.Bounding

end
