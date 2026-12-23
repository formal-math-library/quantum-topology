import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Bridge.Proofs.InfinityCat.ClassificationComparison
import Canon.Bridge.Proofs.InfinityCat.ClassifyingFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance

/-!
# Equivalences of quasicategories on cores

An invertible transformation of maps of quasicategories restricts to a homotopy of the maps of
cores.  So an equivalence of quasicategories gives a weak equivalence of cores.

## Main results

* `InfinityCat.isWeakEquivalence_coreMap_of_isEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- An invertible transformation sends an edge of the core beside any edge of the interval to an
invertible edge. -/
theorem isInvertibleEdge_app_core_pair [Quasicategory Y] {H : X ⊗ Δ[1] ⟶ Y}
    (hH : IsInvertibleTransformation H) (a : (core X : SSet.{u}) _⦋1⦌)
    (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsInvertibleEdge (Edge.mk' (H.app (op ⦋1⦌) (a.1, t))) := by
  have ha : IsInvertibleEdge (Edge.mk' a.1) := by
    have h := a.2 (𝟙 _)
    rwa [show X.map (𝟙 ⦋1⦌).op a.1 = a.1 from X.map_id_apply _ a.1] at h
  obtain ⟨i, rfl⟩ := (stdSimplex.objMk₁_bijective (n := 1)).2 t
  have hval : ∀ z z' : (X ⊗ Δ[1] : SSet.{u}) _⦋1⦌, z.1 = z'.1 →
      (SSet.stdSimplex.objEquiv z.2 = SSet.stdSimplex.objEquiv z'.2) →
      H.app _ z = H.app _ z' := fun z z' e e' ↦
    congrArg (H.app _) (Prod.ext e (SSet.stdSimplex.objEquiv.injective e'))
  have h₀ : IsInvertibleEdge (Edge.mk' ((ι₀ ≫ H).app (op ⦋1⦌) a.1)) :=
    isInvertibleEdge_of_edge_eq (f := (Edge.mk' a.1).map (ι₀ ≫ H)) rfl (ha.map _)
  have h₁ : IsInvertibleEdge (Edge.mk' ((ι₁ ≫ H).app (op ⦋1⦌) a.1)) :=
    isInvertibleEdge_of_edge_eq (f := (Edge.mk' a.1).map (ι₁ ≫ H)) rfl (ha.map _)
  fin_cases i
  · refine isInvertibleEdge_of_edge_eq (hval _ _ rfl ?_) h₁
    ext j : 3
    fin_cases j <;> rfl
  rotate_left
  · refine isInvertibleEdge_of_edge_eq
      (f := Edge.mk' ((ι₀ ≫ H).app (op ⦋1⦌) a.1))
      (hval (ι₀.app (op ⦋1⦌) a.1) (a.1, stdSimplex.objMk₁ 2) rfl ?_) h₀
    ext j : 3
    fin_cases j <;> rfl
  rw [isInvertibleEdge_iff_isEquivalenceEdge] at h₀ ⊢
  have hc := (isInvertibleTransformation_iff_edges H).1 hH (X.δ 0 a.1)
  let T : (X ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
    (X.σ 1 a.1, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.objMk₁ 1))
  have hT₂ : Y.δ 2 (H.app _ T) = (ι₀ ≫ H).app (op ⦋1⦌) a.1 := by
    refine (δ_naturality_apply H 2 T).symm.trans ?_
    exact congrArg (H.app _) (Prod.ext (SSet.δ_comp_σ_succ_apply (S := X) (i := 1) _)
      (SSet.stdSimplex.objEquiv.injective (by ext j : 3; fin_cases j <;> rfl)))
  have hT₀ : Y.δ 0 (H.app _ T) =
      H.app _ (X.σ 0 (X.δ 0 a.1), stdSimplex.objMk₁ 1) := by
    refine (δ_naturality_apply H 0 T).symm.trans ?_
    exact congrArg (H.app _) (Prod.ext
      (SSet.δ_comp_σ_of_le_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _)
      (SSet.δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (i := 0) _))
  have hT₁ : Y.δ 1 (H.app _ T) = H.app (op ⦋1⦌) (a.1, stdSimplex.objMk₁ 1) := by
    refine (δ_naturality_apply H 1 T).symm.trans ?_
    exact congrArg (H.app _) (Prod.ext (SSet.δ_comp_σ_self_apply (S := X) (i := 1) _)
      (SSet.δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (i := 0) _))
  exact hT₁ ▸ (Canon.isEquivalenceEdge_triangle (H.app _ T) (hT₀ ▸ hc)).1 (hT₂ ▸ h₀)

/-- The restriction of an invertible transformation to cores lands in the core. -/
theorem range_coreHomotopy_le [Quasicategory Y] {H : X ⊗ Δ[1] ⟶ Y}
    (hH : IsInvertibleTransformation H) :
    Subcomplex.range ((core X).ι ▷ Δ[1] ≫ H) ≤ core Y := by
  rintro l _ ⟨p, rfl⟩ e
  refine isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (H.app (op ⦋1⦌) (((core X : SSet.{u}).map e.op p.1).1,
      (Δ[1] : SSet.{u}).map e.op p.2))) ?_
    (isInvertibleEdge_app_core_pair hH _ _)
  exact NatTrans.naturality_apply ((core X).ι ▷ Δ[1] ≫ H) e.op p

/-- Naturally equivalent maps give homotopic maps of cores. -/
theorem isHomotopic_coreMap [Quasicategory Y] {f g : X ⟶ Y} (h : AreNaturallyEquivalent f g) :
    Canon.IsHomotopic (coreMap f) (coreMap g) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine .of_homotopy (Subcomplex.lift _ (range_coreHomotopy_le hH)) ?_ ?_ <;>
    refine (cancel_mono (core Y).ι).1 ?_
  · rw [Category.assoc, Subcomplex.lift_ι, coreMap_ι, ι₀_comp_assoc, h₀]
  · rw [Category.assoc, Subcomplex.lift_ι, coreMap_ι, ι₁_comp_assoc, h₁]

/-- An equivalence of quasicategories gives a weak equivalence of cores. -/
theorem isWeakEquivalence_coreMap_of_isEquivalence {f : X ⟶ Y} (hf : IsEquivalence f) :
    Canon.IsWeakEquivalence (coreMap f) := by
  obtain ⟨hX, hY, g, h₁, h₂⟩ := hf
  have := hX
  have := hY
  refine Canon.IsWeakEquivalence.of_isHomotopic (g := coreMap g) ?_ ?_
  · rw [← coreMap_comp, ← coreMap_id X]
    exact (isHomotopic_coreMap h₁).symm
  · rw [← coreMap_comp, ← coreMap_id Y]
    exact isHomotopic_coreMap h₂

end InfinityCat
