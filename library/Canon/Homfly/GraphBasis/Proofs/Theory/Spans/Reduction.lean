/-
Spanning of all surfaces for the graph invariant from the relation of cuts along spheres.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeGlued
import Canon.DGGPR.Proofs.Spanning.Compression.Bridge
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Complexity
import Canon.DGGPR.Proofs.Spanning.Compression.Step
import Canon.DGGPR.Proofs.Spanning.Finger.Factor
import Canon.DGGPR.Proofs.Spanning.FingerStep
import Canon.DGGPR.Proofs.Spanning.Insertion
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.Saturation
import Canon.Homfly.GraphBasis.Proofs.Trade.Law

/-!
# Spanning from the cuts along spheres

Among admissible cobordisms every surface is spanned by one with a point of the unit colour in
each component, a surface with first cohomology by a compressed one through the trade of a
surgery for a coupon, and a sphere with a row decomposes through the unit when the closed value
is a combination of those of its cuts along a sphere.  So that relation gives every surface
finitely many fillings that span beside every surface.

## Main results

* `SkeinStructure.GraphBasis.exists_compressionStep`: the compression step.
* `SkeinStructure.GraphBasis.exists_spansBeside_of_cutRelation`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning DGGPR.Universal RibbonGraphB TensorCat Set
open Canon.SpinTQFT

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hmod : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = premodularDim k θ)

include hmod hS hD

/-- **The compression step.** A surface with first cohomology and a marked point in each
component is spanned among admissible cobordisms by one of lower complexity. -/
theorem exists_compressionStep
    (hcongr : ∀ X X' : Closed C, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' →
      closedValue k θ D X = closedValue k θ D X')
    (S : DecoratedSurface C) (hP : HasProjectivePoints S) (hb : betti S ≠ 0) :
    ∃ (n : ℕ) (R : Fin n → DecoratedSurface C)
      (g : ∀ a, (⟨R a⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩),
      SpansBeside (value hcongr) g ∧ ∀ a, complexity (R a) < complexity S := by
  obtain ⟨B, γ, c, hc, -, ⟨K⟩, hcard, hrank, -⟩ := exists_compression hP hb
  obtain ⟨G, f, hfac⟩ := exists_trade_factor hmod hS hD (B.mark.colour, B.mark.positive)
  obtain ⟨lower, upper, V, W, τ, σ, ψ, χ, U, graph, rest, hl, hu, hgl, hW, hcyl, htr, hleft⟩ :=
    K.exists_compressionTrade hc G f
  have hV := hgl.isAdmissible hl hu
  refine ⟨1, fun _ => K.middle hc G,
    fun _ => Cob.homMk (S := ⟨K.middle hc G⟩) (T := ⟨S⟩) upper hu,
    ?_, fun _ => complexity_lt_of_surface_eq rfl hcard hrank⟩
  refine (spansBeside_of_factor (Cob.homMk (S := ⟨S⟩) (T := ⟨K.middle hc G⟩) lower hl)
    (Cob.homMk (S := ⟨K.middle hc G⟩) (T := ⟨S⟩) upper hu) fun B' x => ?_).reindex
      (Equiv.ofUnique (Fin 1) Unit)
  obtain ⟨M, hM, rfl⟩ := Cob.exists_homMk x
  let I := Cob.cylinder (cobordismLaws C) (SurfaceIso.refl B'.surface)
  let V₁ := Cob.union (cobordismLaws C) ⟨V, hV⟩ I
  let W₁ := Cob.union (cobordismLaws C) ⟨W, hW⟩ I
  obtain ⟨j, σ₁, ψ₁, graph₁, rest₁, hj, h₁⟩ := htr.exists_union
    (Cob.isDisjointUnion_union ⟨V, hV⟩ I) (Cob.isDisjointUnion_union ⟨W, hW⟩ I)
  let V₂ := Cob.glue ⟨M, hM⟩ V₁
  let W₂ := Cob.glue ⟨M, hM⟩ W₁
  obtain ⟨j₂, σ₂, ψ₂, graph₂, rest₂, hj₂, h₂⟩ := h₁.exists_glue_left
    (Cob.isGluing_glue ⟨M, hM⟩ V₁) (Cob.isGluing_glue ⟨M, hM⟩ W₁)
  obtain ⟨a, ha⟩ := hfac h₂ ((hleft_map (hj₂.comp hj) (fun _ => rfl) fun _ _ => rfl).1 hleft)
  refine ⟨a, fun y => ?_⟩
  obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk y
  have hWid : Cob.homMk (L := cobordismLaws C) (S := ⟨S⟩) (T := ⟨S⟩) W hW = 𝟙 _ :=
    (Cob.ofIso_eq_homMk (SurfaceIso.refl S) hW hcyl).symm.trans (Cob.ofIso_refl _)
  rw [Cob.homMk_comp hl hu hV hgl]
  conv_lhs => rw [← Category.id_comp (Cob.homMk N hN), ← id_whiskerRight, ← hWid]
  rw [← Category.assoc, ← Category.assoc]
  exact ha N _ _ (Cob.isGluing_glue V₂ ⟨N, hN⟩) (Cob.isGluing_glue W₂ ⟨N, hN⟩)

/-- **Spanning from the cuts along spheres.** When for every row the closed value is `D` times
the sum over some pairs of coupons of the values of the cuts along a sphere, every surface has
finitely many fillings that span beside every surface. -/
theorem exists_spansBeside_of_cutRelation (huniq : HasUniqueInvariant k θ D)
    (hrel : ∀ (row : List (C × Bool)) (hrow : row ≠ []),
      ∃ (n : ℕ) (x : Fin n → (𝟙_ C ⟶ rowObj row)) (y : Fin n → (rowObj row ⟶ 𝟙_ C)),
        IsCutRelation (closedValue k θ D)
          (fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow q.1)
          (fun q => cupFigure row hrow q.2) (fun j => (y j, x j)) fun _ => D)
    (S : GraphCob C) :
    ∃ (n : ℕ) (g : Fin n → (𝟙_ (GraphCob C) ⟶ S)), SpansBeside (classValue k θ D) g := by
  have hproj := projective_of_isModular hmod
  have hδ := anomaly_ne_zero hmod hS hD
  have hcongr : ∀ X X' : Closed C, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' →
      closedValue k θ D X = closedValue k θ D X' := fun _ _ _ _ h => closedValue_congr h
  have hclosed : ∀ (A : C), Projective A → ∀ (E : Fin 2 → RibbonDiagramB C (.of (A, true))
      (.of (A, true))), RibbonDiagramB.eval θ (E 0) = RibbonDiagramB.eval θ (E 1) →
      ∀ V : Fin 2 → Closed C, IsCubeFamily V E → (∀ i, (V i).IsAdmissible) →
        closedValue k θ D (V 0) = closedValue k θ D (V 1) := by
    intro A _ E hE V hV _
    choose F hF using fun i => RibbonDiagramB.isDrawn (E i)
    have h0 := sum_mul_closedValue_eq_zero hmod hS hD huniq hδ
      (fun i => ⟨F i, RibbonGraphB.Diagram.IsDeformableTo.refl _, hF i⟩)
      (IsDiagramFamily.of_isCubeFamily hF hV) ![1, -1] (by
        refine (Fin.sum_univ_two _).trans ?_
        show (1 : k) • RibbonDiagramB.eval θ (E 0) + (-1 : k) • RibbonDiagramB.eval θ (E 1) = 0
        rw [hE, one_smul, neg_smul, one_smul, add_neg_cancel])
    simpa [Fin.sum_univ_two, add_neg_eq_zero] using h0
  have finger : ∀ T : DecoratedSurface C, ∃ (R : DecoratedSurface C)
      (g : (⟨R⟩ : Cob (cobordismLaws C)) ⟶ ⟨T⟩), HasProjectivePoints R ∧
        complexity R = complexity T ∧ SpansBeside (value hcongr) fun _ : Unit => g :=
    exists_finger_of_insertion (hproj (𝟙_ C))
      (exists_vector_eq_hasStrandAt θ hcongr
        (fun A _ => ⟨(ρ_ A).inv, (ρ_ A).hom, (ρ_ A).inv_hom_id⟩) hclosed)
      fun T σ W hW hs => Finger.exists_factor W hW σ hs
  have neck : ∀ T : DecoratedSurface C, HasProjectivePoints T → betti T = 0 →
      Nonempty T.surface.carrier →
      ∃ (n : ℕ) (R : Fin n → DecoratedSurface C)
        (g : ∀ a, (⟨R a⟩ : Cob (cobordismLaws C)) ⟶ ⟨T⟩),
        SpansBeside (value hcongr) g ∧ ∀ a, complexity (R a) < complexity T :=
    fun T hT hb hne => neck_of_rowSphere (fun row h => by
      have hrow : row ≠ [] := by
        rintro rfl
        simp at h
      obtain ⟨n, x, y, hxy⟩ := hrel row hrow
      obtain ⟨f, G, hfG⟩ := exists_rowSphere_decomposition (L := cobordismLaws C)
        (hcongr := hcongr) hrow (isCutThroughUnit_rowSphere row hrow h) x y hxy
      exact ⟨n, f, G, fun _ => D, hfG⟩) T hT hb hne
  obtain ⟨n, g, hg⟩ := exists_spansBeside_unit_of_steps finger
    (exists_compressionStep hmod hS hD hcongr) neck (⟨S.surface⟩ : Cob (cobordismLaws C))
  exact ⟨n, fun a => toGraphHom (g a),
    spansBeside_toGraphCob (S := ⟨S.surface⟩) hmod hS hD huniq hδ hcongr hg⟩

end SkeinStructure.GraphBasis

end
