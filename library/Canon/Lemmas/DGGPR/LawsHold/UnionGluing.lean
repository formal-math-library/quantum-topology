/-
Gluings of disjoint unions of decorated cobordisms coloured by a category.
-/
import Canon.Lemmas.Bordism.CupPairingSum
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.CGP.GluingTarget
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Gluings side by side

Two gluings side by side are a gluing of the disjoint unions: the Maslov index is additive on
orthogonal sums, so the weights add.

## Main results

* `DGGPR.DecoratedCobordism.support_eq_of_disjointUnion`.
* `DGGPR.DecoratedCobordism.IsGluing.disjointUnion`.
* `DGGPR.DecoratedCobordism.IsGluing.isDiffeomorphic_union`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

namespace DecoratedSurface

variable (S S' : DecoratedSurface C)

/-- The marked positions of the first summand in a disjoint union. -/
theorem inl_mem_pt_sum (a : S.surface.carrier) :
    (Sum.inl a : (S.sum S').surface.carrier) ∈ MarkedPoint.pt '' (S.sum S').marks ↔
      a ∈ MarkedPoint.pt '' S.marks := by
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, he⟩
    · exact ⟨q, hq, Sum.inl_injective he⟩
    · exact (Sum.inr_ne_inl he).elim
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.inl, Or.inl ⟨q, hq, rfl⟩, rfl⟩

/-- The marked positions of the second summand in a disjoint union. -/
theorem inr_mem_pt_sum (a : S'.surface.carrier) :
    (Sum.inr a : (S.sum S').surface.carrier) ∈ MarkedPoint.pt '' (S.sum S').marks ↔
      a ∈ MarkedPoint.pt '' S'.marks := by
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, he⟩
    · exact (Sum.inl_ne_inr he).elim
    · exact ⟨q, hq, Sum.inr_injective he⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, rfl⟩

end DecoratedSurface

namespace DecoratedCobordism

open DecoratedSurface

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S₁ S₁' S₂ S₂' : DecoratedSurface C}

/-- The points of the graph of a disjoint union are those of the two graphs. -/
theorem support_eq_of_disjointUnion {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    {ψ : (M₁.toBordismB.sum M₂.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      X.toBordismB.carrier}
    (hψ : CGP.IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB) X.toBordismB ψ)
    (hf₁ : X.graph.figure.1 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).1 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).1)
    (hf₂ : X.graph.figure.2 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).2 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).2) :
    X.graph.support = (ψ ∘ Sum.inl) '' M₁.graph.support ∪ (ψ ∘ Sum.inr) '' M₂.graph.support := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro x ((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · rw [X.graph.iUnion_chart_image_support_eq, hf₁, hf₂] at hx
      rcases hx with ⟨_, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩, rfl⟩ | hx
      · refine Or.inl ⟨z.1, Or.inl (Or.inl ?_), rfl⟩
        rw [M₁.graph.iUnion_chart_image_support_eq]
        exact Or.inl ⟨z, hz, rfl⟩
      · refine Or.inr ⟨z.1, Or.inl (Or.inl ?_), rfl⟩
        rw [M₂.graph.iUnion_chart_image_support_eq]
        exact Or.inl ⟨z, hz, rfl⟩
      · obtain ⟨_, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hx
        · refine Or.inl ⟨_, Or.inl (Or.inl ?_), rfl⟩
          rw [M₁.graph.iUnion_chart_image_support_eq]
          exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)
        · refine Or.inr ⟨_, Or.inl (Or.inl ?_), rfl⟩
          rw [M₂.graph.iUnion_chart_image_support_eq]
          exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)
    · rcases y with y | y
      · exact Or.inl ⟨_, Or.inl (Or.inr ⟨y, (inl_mem_pt_sum S₁ S₂ y).1 hy, rfl⟩),
          hψ.apply_inEnd (Sum.inl y)⟩
      · exact Or.inr ⟨_, Or.inl (Or.inr ⟨y, (inr_mem_pt_sum S₁ S₂ y).1 hy, rfl⟩),
          hψ.apply_inEnd (Sum.inr y)⟩
    · rcases y with y | y
      · exact Or.inl ⟨_, Or.inr ⟨y, (inl_mem_pt_sum S₁' S₂' y).1 hy, rfl⟩,
          hψ.apply_outEnd (Sum.inl y)⟩
      · exact Or.inr ⟨_, Or.inr ⟨y, (inr_mem_pt_sum S₁' S₂' y).1 hy, rfl⟩,
          hψ.apply_outEnd (Sum.inr y)⟩
  · rintro _ ⟨x, (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩, rfl⟩
    · refine Or.inl (Or.inl ?_)
      rw [X.graph.iUnion_chart_image_support_eq, hf₁, hf₂]
      rw [M₁.graph.iUnion_chart_image_support_eq] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · exact Or.inl ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
        exact Or.inr (mem_iUnion₂.2 ⟨_, Or.inl ⟨w, hw, rfl⟩, q, rfl⟩)
    · exact Or.inl (Or.inr ⟨Sum.inl y, (inl_mem_pt_sum S₁ S₂ y).2 hy,
        (hψ.apply_inEnd (Sum.inl y)).symm⟩)
    · exact Or.inr ⟨Sum.inl y, (inl_mem_pt_sum S₁' S₂' y).2 hy,
        (hψ.apply_outEnd (Sum.inl y)).symm⟩
  · rintro _ ⟨x, (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩, rfl⟩
    · refine Or.inl (Or.inl ?_)
      rw [X.graph.iUnion_chart_image_support_eq, hf₁, hf₂]
      rw [M₂.graph.iUnion_chart_image_support_eq] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · exact Or.inl ⟨_, Or.inr ⟨z, hz, rfl⟩, rfl⟩
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
        exact Or.inr (mem_iUnion₂.2 ⟨_, Or.inr ⟨w, hw, rfl⟩, q, rfl⟩)
    · exact Or.inl (Or.inr ⟨Sum.inr y, (inr_mem_pt_sum S₁ S₂ y).2 hy,
        (hψ.apply_inEnd (Sum.inr y)).symm⟩)
    · exact Or.inr ⟨Sum.inr y, (inr_mem_pt_sum S₁' S₂' y).2 hy,
        (hψ.apply_outEnd (Sum.inr y)).symm⟩

/-- **Gluings side by side**: disjoint unions of the pieces glue to the disjoint union of the
gluings. -/
theorem IsGluing.disjointUnion {R₁ R₂ T₁ T₂ : DecoratedSurface C}
    {M₁ : DecoratedCobordism R₁ S₁} {N₁ : DecoratedCobordism S₁ T₁}
    {X₁ : DecoratedCobordism R₁ T₁} {M₂ : DecoratedCobordism R₂ S₂}
    {N₂ : DecoratedCobordism S₂ T₂} {X₂ : DecoratedCobordism R₂ T₂}
    (h₁ : M₁.IsGluing N₁ X₁) (h₂ : M₂.IsGluing N₂ X₂)
    {Y : DecoratedCobordism (R₁.sum R₂) (S₁.sum S₂)}
    {Y' : DecoratedCobordism (S₁.sum S₂) (T₁.sum T₂)}
    {Z : DecoratedCobordism (R₁.sum R₂) (T₁.sum T₂)} (hY : M₁.IsDisjointUnion M₂ Y)
    (hY' : N₁.IsDisjointUnion N₂ Y') (hZ : X₁.IsDisjointUnion X₂ Z) : Y.IsGluing Y' Z := by
  obtain ⟨i₁, i₂, hi, hs₁, hfa₁, hfb₁, β₁, hβ₁, hw₁⟩ := h₁
  obtain ⟨k₁, k₂, hk, hs₂, hfa₂, hfb₂, β₂, hβ₂, hw₂⟩ := h₂
  obtain ⟨ψ, hψ, hp₁, hp₂, hwY⟩ := hY
  obtain ⟨φ, hφ, hq₁, hq₂, hwY'⟩ := hY'
  obtain ⟨χ, hχ, hr₁, hr₂, hwZ⟩ := hZ
  have hJ := (((hi.sum hk).congr_target hχ).congr_left hψ.symm).congr_right hφ.symm
  let J₁ : Y.toBordismB.carrier → Z.toBordismB.carrier := (χ ∘ Sum.map i₁ k₁) ∘ ψ.symm
  let J₂ : Y'.toBordismB.carrier → Z.toBordismB.carrier := (χ ∘ Sum.map i₂ k₂) ∘ φ.symm
  have el₁ : ∀ x, J₁ (ψ (Sum.inl x)) = χ (Sum.inl (i₁ x)) := fun x =>
    congrArg (χ ∘ Sum.map i₁ k₁) (ψ.symm_apply_apply _)
  have er₁ : ∀ x, J₁ (ψ (Sum.inr x)) = χ (Sum.inr (k₁ x)) := fun x =>
    congrArg (χ ∘ Sum.map i₁ k₁) (ψ.symm_apply_apply _)
  have el₂ : ∀ x, J₂ (φ (Sum.inl x)) = χ (Sum.inl (i₂ x)) := fun x =>
    congrArg (χ ∘ Sum.map i₂ k₂) (φ.symm_apply_apply _)
  have er₂ : ∀ x, J₂ (φ (Sum.inr x)) = χ (Sum.inr (k₂ x)) := fun x =>
    congrArg (χ ∘ Sum.map i₂ k₂) (φ.symm_apply_apply _)
  have hout : ∀ y, J₁ (Y.toBordismB.outEnd (Sum.inl y)) =
      χ (Sum.inl (i₁ (M₁.toBordismB.outEnd y))) := fun y =>
    (congrArg J₁ (hψ.apply_outEnd (Sum.inl y)).symm).trans (el₁ _)
  have hout' : ∀ y, J₁ (Y.toBordismB.outEnd (Sum.inr y)) =
      χ (Sum.inr (k₁ (M₂.toBordismB.outEnd y))) := fun y =>
    (congrArg J₁ (hψ.apply_outEnd (Sum.inr y)).symm).trans (er₁ _)
  -- the figures of the two pieces in the glued bordism
  have hseam : ∀ w, χ (Sum.inl w) ∈ range (J₁ ∘ Y.toBordismB.outEnd) ↔
      w ∈ range (i₁ ∘ M₁.toBordismB.outEnd) := by
    intro w
    constructor
    · rintro ⟨y | y, he⟩
      · exact ⟨y, Sum.inl_injective (χ.injective ((hout y).symm.trans he))⟩
      · exact (Sum.inr_ne_inl (χ.injective ((hout' y).symm.trans he))).elim
    · rintro ⟨y, rfl⟩
      exact ⟨Sum.inl y, hout y⟩
  have hseam' : ∀ w, χ (Sum.inr w) ∈ range (J₁ ∘ Y.toBordismB.outEnd) ↔
      w ∈ range (k₁ ∘ M₂.toBordismB.outEnd) := by
    intro w
    constructor
    · rintro ⟨y | y, he⟩
      · exact (Sum.inl_ne_inr (χ.injective ((hout y).symm.trans he))).elim
      · exact ⟨y, Sum.inr_injective (χ.injective ((hout' y).symm.trans he))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨Sum.inr y, hout' y⟩
  have hχl : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (χ ∘ Sum.inl) w := fun w =>
    (Manifold.mdifferentiableAt_comp_inl χ _).2 (χ.mdifferentiable (by simp) _)
  have hχr : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (χ ∘ Sum.inr) w := fun w =>
    (Manifold.mdifferentiableAt_comp_inr χ _).2 (χ.mdifferentiable (by simp) _)
  have hJl : ∀ z : Σ x : Y.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × C, z ∈ Y.graph.figure.1 →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) J₁ z.1 := fun z hz =>
    (hJ.isLocalDiffeomorphAt_left _
      (Y.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp)
  have hJr : ∀ z : Σ x : Y'.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × C, z ∈ Y'.graph.figure.1 →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) J₂ z.1 := fun z hz =>
    (hJ.isLocalDiffeomorphAt_right _
      (Y'.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp)
  have e₁ : (M₁.graph.figure.map (ψ ∘ Sum.inl)).map J₁ =
      (M₁.graph.figure.map i₁).map (χ ∘ Sum.inl) :=
    (BordismFigure.map_map_of_mem (ψ ∘ Sum.inl) J₁ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _))
      fun z hz => hJl _ (hp₁.superset (Or.inl ⟨z, hz, rfl⟩))).trans
      ((congrArg (fun j => M₁.graph.figure.map j) (funext el₁)).trans
        (BordismFigure.map_map_of_mem i₁ (χ ∘ Sum.inl) _ (fun z hz =>
            (hi.isLocalDiffeomorphAt_left _
          (M₁.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp))
          fun z _ => hχl _).symm)
  have e₂ : (M₂.graph.figure.map (ψ ∘ Sum.inr)).map J₁ =
      (M₂.graph.figure.map k₁).map (χ ∘ Sum.inr) :=
    (BordismFigure.map_map_of_mem (ψ ∘ Sum.inr) J₁ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _))
      fun z hz => hJl _ (hp₁.superset (Or.inr ⟨z, hz, rfl⟩))).trans
      ((congrArg (fun j => M₂.graph.figure.map j) (funext er₁)).trans
        (BordismFigure.map_map_of_mem k₁ (χ ∘ Sum.inr) _ (fun z hz =>
            (hk.isLocalDiffeomorphAt_left _
          (M₂.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp))
          fun z _ => hχr _).symm)
  have e₃ : (N₁.graph.figure.map (φ ∘ Sum.inl)).map J₂ =
      (N₁.graph.figure.map i₂).map (χ ∘ Sum.inl) :=
    (BordismFigure.map_map_of_mem (φ ∘ Sum.inl) J₂ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inl φ _).2 (φ.mdifferentiable (by simp) _))
      fun z hz => hJr _ (hq₁.superset (Or.inl ⟨z, hz, rfl⟩))).trans
      ((congrArg (fun j => N₁.graph.figure.map j) (funext el₂)).trans
        (BordismFigure.map_map_of_mem i₂ (χ ∘ Sum.inl) _ (fun z hz =>
            (hi.isLocalDiffeomorphAt_right _
          (N₁.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp))
          fun z _ => hχl _).symm)
  have e₄ : (N₂.graph.figure.map (φ ∘ Sum.inr)).map J₂ =
      (N₂.graph.figure.map k₂).map (χ ∘ Sum.inr) :=
    (BordismFigure.map_map_of_mem (φ ∘ Sum.inr) J₂ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inr φ _).2 (φ.mdifferentiable (by simp) _))
      fun z hz => hJr _ (hq₁.superset (Or.inr ⟨z, hz, rfl⟩))).trans
      ((congrArg (fun j => N₂.graph.figure.map j) (funext er₂)).trans
        (BordismFigure.map_map_of_mem k₂ (χ ∘ Sum.inr) _ (fun z hz =>
            (hk.isLocalDiffeomorphAt_right _
          (N₂.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp))
          fun z _ => hχr _).symm)
  have hsY := support_eq_of_disjointUnion hψ hp₁ hp₂
  have hsY' := support_eq_of_disjointUnion hφ hq₁ hq₂
  have hsZ := support_eq_of_disjointUnion hχ hr₁ hr₂
  have := singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S₁.surface.carrier
  have := singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S₂.surface.carrier
  refine ⟨J₁, J₂, hJ, ?_, ?_, ?_, _, hβ₁.sumForm hβ₂, ?_⟩
  · rw [hsY, hsY', hsZ, hs₁, hs₂, image_union, image_union, image_union, image_union]
    simp only [image_image]
    refine Eq.trans ?_ (union_union_union_comm _ _ _ _)
    exact congrArg₂ (· ∪ ·)
      (congrArg₂ (· ∪ ·) (image_congr fun x _ => (el₁ x).symm) (image_congr fun x _ =>
          (el₂ x).symm))
      (congrArg₂ (· ∪ ·) (image_congr fun x _ => (er₁ x).symm) (image_congr fun x _ =>
          (er₂ x).symm))
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (show ((M₁.graph.figure.map i₁).map (χ ∘ Sum.inl)).1 ∪
          ((M₂.graph.figure.map k₁).map (χ ∘ Sum.inr)).1 = (Y.graph.figure.map J₁).1 by
        rw [← e₁, ← e₂]
        exact ((congrArg (image _) hp₁).trans (image_union _ _ _)).symm)
      (show ((N₁.graph.figure.map i₂).map (χ ∘ Sum.inl)).1 ∪
          ((N₂.graph.figure.map k₂).map (χ ∘ Sum.inr)).1 = (Y'.graph.figure.map J₂).1 by
        rw [← e₃, ← e₄]
        exact ((congrArg (image _) hq₁).trans (image_union _ _ _)).symm))
    refine Eq.trans ?_ (union_union_union_comm _ _ _ _)
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
      ((congrArg (image _) hfa₁).trans (image_union _ _ _))
      ((congrArg (image _) hfa₂).trans (image_union _ _ _)))
    rw [hr₁]
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, hz⟩
      · exact Or.inl ⟨w, ⟨hw, fun h => hz ((hseam _).2 h)⟩, rfl⟩
      · exact Or.inr ⟨w, ⟨hw, fun h => hz ((hseam' _).2 h)⟩, rfl⟩
    · rintro (⟨w, ⟨hw, hz⟩, rfl⟩ | ⟨w, ⟨hw, hz⟩, rfl⟩)
      · exact ⟨Or.inl ⟨w, hw, rfl⟩, fun h => hz ((hseam _).1 h)⟩
      · exact ⟨Or.inr ⟨w, hw, rfl⟩, fun h => hz ((hseam' _).1 h)⟩
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (show ((M₁.graph.figure.map i₁).map (χ ∘ Sum.inl)).2 ∪
          ((M₂.graph.figure.map k₁).map (χ ∘ Sum.inr)).2 = (Y.graph.figure.map J₁).2 by
        rw [← e₁, ← e₂]
        exact ((congrArg (image _) hp₂).trans (image_union _ _ _)).symm)
      (show ((N₁.graph.figure.map i₂).map (χ ∘ Sum.inl)).2 ∪
          ((N₂.graph.figure.map k₂).map (χ ∘ Sum.inr)).2 = (Y'.graph.figure.map J₂).2 by
        rw [← e₃, ← e₄]
        exact ((congrArg (image _) hq₂).trans (image_union _ _ _)).symm))
    refine Eq.trans ?_ (union_union_union_comm _ _ _ _)
    rw [hr₂]
    exact congrArg₂ (· ∪ ·) ((congrArg (image _) hfb₁).trans (image_union _ _ _))
      ((congrArg (image _) hfb₂).trans (image_union _ _ _))
  · have hp : Y.toBordismB.pushLagrangian (R₁.sum R₂).lagrangian =
        sumLagrangian (M₁.toBordismB.pushLagrangian R₁.lagrangian)
          (M₂.toBordismB.pushLagrangian R₂.lagrangian) :=
      (hψ.pushLagrangian_eq _).symm.trans (map_comap_map_inEnd_sum _ _ _ _)
    have hq : Y'.toBordismB.pullLagrangian (T₁.sum T₂).lagrangian =
        sumLagrangian (N₁.toBordismB.pullLagrangian T₁.lagrangian)
          (N₂.toBordismB.pullLagrangian T₂.lagrangian) :=
      (hφ.pullLagrangian_eq _).symm.trans (map_comap_map_outEnd_sum _ _ _ _)
    rw [hp, hq]
    refine Eq.trans ?_ (congrArg _ (maslovIndex_sumForm_sumLagrangian β₁ β₂ _ _ _ _ _ _).symm)
    rw [hwZ, hw₁, hw₂, hwY, hwY']
    ring

/-- **Disjoint union respects gluing.** -/
theorem IsGluing.isDiffeomorphic_union {R₁ R₂ T₁ T₂ : DecoratedSurface C}
    {M₁ : DecoratedCobordism R₁ S₁} {N₁ : DecoratedCobordism S₁ T₁}
    {X₁ : DecoratedCobordism R₁ T₁} {M₂ : DecoratedCobordism R₂ S₂}
    {N₂ : DecoratedCobordism S₂ T₂} {X₂ : DecoratedCobordism R₂ T₂}
    {P : DecoratedCobordism (R₁.sum R₂) (S₁.sum S₂)}
    {Q : DecoratedCobordism (S₁.sum S₂) (T₁.sum T₂)}
    {Y Z : DecoratedCobordism (R₁.sum R₂) (T₁.sum T₂)} (h₁ : M₁.IsGluing N₁ X₁)
    (h₂ : M₂.IsGluing N₂ X₂) (hP : M₁.IsDisjointUnion M₂ P) (hQ : N₁.IsDisjointUnion N₂ Q)
    (hY : P.IsGluing Q Y) (hZ : X₁.IsDisjointUnion X₂ Z) : Y.IsDiffeomorphic Z :=
  hY.isDiffeomorphic (h₁.disjointUnion h₂ hP hQ hZ)

end DecoratedCobordism

end DGGPR

end
