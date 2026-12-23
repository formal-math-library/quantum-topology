/-
Closed cobordisms of spheres, each with one drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingSubstitution
import Canon.DefectTQFT.Proofs.FRS.DrawnSphere
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBallVector

/-!
# Spheres with one drawing each

A drawing between empty rows in the three-sphere counts its value times the number of the sphere
without ribbons.  A closed cobordism cut by a clopen set, each side of which one map carries onto
the three-sphere, is the composite of two such spheres over the empty surface, so the numbers
multiply.  When a filling and a cofilling are read in the three-sphere side by side, side by side
they close to two spheres, so the number of the composite is the product of the two values times
the square of that of the sphere without ribbons.

## Main results

* `BordismB.IsGluing.exists_fold`: a map out of a gluing from maps of the pieces.
* `DefectTQFT.RTTheory.closedValue_of_drawing`: one sphere with one drawing.
* `DefectTQFT.RTTheory.value_eq_mul_of_spheres`: a gluing to two spheres.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
  DGGPR DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)
open DefectTQFT.HandlebodyModel (figure_eq_image presentedVal_of_empty)

noncomputable section

universe v u

namespace BordismB.IsGluing

variable {m : ℕ} {M N P M' P' : ClosedOrientedManifold m} {W₁ : BordismB M N}
  {W₂ : BordismB N P} {X : BordismB M P} {Y : BordismB M' P'} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {k₁ : W₁.carrier → Y.carrier} {k₂ : W₂.carrier → Y.carrier}

/-- **A map out of a gluing.**  Maps of the pieces which agree on the seam and are oriented local
diffeomorphisms there and elsewhere are one oriented local diffeomorphism of the gluing, injective
or not. -/
theorem exists_fold (h : IsGluing W₁ W₂ X j₁ j₂)
    (hk : ∀ y, k₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      k₂ (W₂.inCollar (Manifold.halfLineMk 0, y)))
    (hk₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k₁ w ∧
        W₁.orientation.PreservesAt Y.orientation k₁ w)
    (hk₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k₂ w ∧
        W₂.orientation.PreservesAt Y.orientation k₂ w)
    (hkb : ∀ y : N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (bicollar W₁ W₂ k₁ k₂) (0, y)) :
    ∃ φ : X.carrier → Y.carrier, (∀ w, φ (j₁ w) = k₁ w) ∧ (∀ w, φ (j₂ w) = k₂ w) ∧
      IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ ∧
      X.orientation.Preserves Y.orientation φ := by
  have hq : Surjective (Sum.elim j₁ j₂) := fun x => (h.exists_eq x).elim
    (fun ⟨w, e⟩ => ⟨Sum.inl w, e⟩) fun ⟨w, e⟩ => ⟨Sum.inr w, e⟩
  have key : ∀ a b, Sum.elim j₁ j₂ a = Sum.elim j₁ j₂ b →
      Sum.elim k₁ k₂ a = Sum.elim k₁ k₂ b := by
    rintro (a | a) (b | b) e
    · exact congrArg k₁ (h.injective_left e)
    · obtain ⟨y, rfl, rfl⟩ := (h.eq_iff a b).1 e
      exact hk y
    · obtain ⟨y, rfl, rfl⟩ := (h.eq_iff b a).1 e.symm
      exact (hk y).symm
    · exact congrArg k₂ (h.injective_right e)
  set φ : X.carrier → Y.carrier := fun x => Sum.elim k₁ k₂ (surjInv hq x)
  have hφ₁ : φ ∘ j₁ = k₁ := funext fun w => key _ (Sum.inl w) (surjInv_eq hq (j₁ w))
  have hφ₂ : φ ∘ j₂ = k₂ := funext fun w => key _ (Sum.inr w) (surjInv_eq hq (j₂ w))
  have hseam : ∀ y, j₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) =
      j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) := fun y =>
    ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm
  have hs : ∀ y, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ
      (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) := fun y => by
    rw [← h.bicollar_zero y]
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt_bicollar y) ?_
    rw [show φ ∘ bicollar W₁ W₂ j₁ j₂ = bicollar W₁ W₂ k₁ k₂ from funext fun p => by
      simp only [comp_apply, bicollar]
      split_ifs
      · exact congrFun hφ₁ _
      · exact congrFun hφ₂ _]
    exact hkb y
  have hl : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ := fun x => by
    rcases h.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hw
        exact hs y
      · exact Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt_left w hw)
          (hφ₁ ▸ (hk₁ w hw).1)
    · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
        exact hseam y ▸ hs y
      · exact Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt_right w hw)
          (hφ₂ ▸ (hk₂ w hw).1)
  have hp₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      X.orientation.PreservesAt Y.orientation φ (j₂ w) := fun w hw =>
    Manifold.Orientation.PreservesAt.of_comp_right (h.preservesAt_right w hw)
      (hφ₂ ▸ (hk₂ w hw).2) ((hl _).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp))
  have hps : ∀ y, X.orientation.PreservesAt Y.orientation φ
      (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) := fun y => by
    refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) (hl _) (closure_mono ?_ (h.seam_mem_closure y))
    rintro _ ⟨w, hw, rfl⟩
    exact hp₂ w hw
  refine ⟨φ, congrFun hφ₁, congrFun hφ₂, hl, fun x => ?_⟩
  rcases h.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hw
      exact hps y
    · exact Manifold.Orientation.PreservesAt.of_comp_right (h.preservesAt_left w hw)
        (hφ₁ ▸ (hk₁ w hw).2) ((hl _).mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))
  · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
      exact hseam y ▸ hps y
    · exact hp₂ w hw

end BordismB.IsGluing

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} (hX : X.pts = ∅) (hY : Y.pts = ∅)

include hX hY in
/-- Between empty rows a drawing is its own column. -/
theorem drawingColumn_eq_self (d : Diagram X Y) : drawingColumn X Y d.figure = d.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ⟨Or.inl (Or.inr hz), ?_⟩⟩) rfl
  · rintro ⟨(⟨w, ⟨x, hx, -⟩, -⟩ | hz) | ⟨w, ⟨x, hx, -⟩, -⟩, -⟩
    · rw [hX] at hx
      exact False.elim hx
    · exact hz
    · rw [hY] at hx
      exact False.elim hx
  · have h : z.1 ∈ openCube := support_subset_openCube_of_pts_eq_empty d hX hY
      (by rw [d.support_eq_figure]; exact Or.inl ⟨z, hz, rfl⟩)
    simp only [openCube, openSquare, mem_prod, mem_Ioo, mem_ofPred_eq] at h
    exact ⟨⟨⟨h.1.1.1.le, h.1.1.2.le⟩, h.1.2.1.le, h.1.2.2.le⟩,
      by linarith [h.2.1], by linarith [h.2.2]⟩

variable (V : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
  DecoratedSurface.empty)

/-- **A clopen set carried onto the three-sphere is a sphere.** -/
theorem exists_spherePart {φ : V.toBordismB.carrier → (BordismB.sphere 2).carrier}
    (hl : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ φ)
    (hp : V.toBordismB.orientation.Preserves (BordismB.sphere 2).orientation φ)
    {K : Set V.toBordismB.carrier} (hK : IsClopen K) (hb : BijOn φ K univ) (n : ℤ) :
    ∃ (P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (j : P.toBordismB.carrier → V.toBordismB.carrier)
      (ψ : P.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier),
      V.IsPart P j ∧ range j = K ∧ P.weight = n ∧
        CGP.IsBordismEquiv P.toBordismB (BordismB.sphere 2) ψ ∧
        P.graph.figure.map ψ = (V.graph.figure.part K).map φ := by
  obtain ⟨P, j, hj, hr, hw⟩ := V.exists_isPart ⟨K, hK.isOpen⟩ hK.isClosed n
  replace hr : range j = K := hr
  have hbij : Bijective (φ ∘ j) := by
    refine ⟨fun a b e => hj.injective
      (hb.injOn (hr ▸ mem_range_self a) (hr ▸ mem_range_self b) e), fun y => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hb.surjOn (mem_univ y)
    obtain ⟨a, rfl⟩ := hr.ge hx
    exact ⟨a, rfl⟩
  have hmj : ∀ a, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j a := fun a =>
    hj.isLocalDiffeomorph.mdifferentiable (by simp) a
  have hloc : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (φ ∘ j) := fun a =>
    (hj.isLocalDiffeomorph a).comp _ _ (hl _)
  refine ⟨P, j, hloc.diffeomorphOfBijective hbij, hj, hr, hw,
    ⟨fun a => (hp _).comp (hj.preserves a) (hl.mdifferentiable (by simp) _) (hmj a),
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩, ?_⟩
  show P.graph.figure.map (φ ∘ j) = _
  rw [← hr, hj.figure, BordismFigure.map_map_of_mem j φ _ (fun z _ => hmj z.1)
    fun z _ => hl.mdifferentiable (by simp) _]

end DefectTQFT.RT

namespace DefectTQFT.RTTheory

open RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)

include hD in
/-- **One sphere with one drawing.** -/
theorem closedValue_of_drawing {X Y : Boundary C} (hX : X.pts = ∅) (hY : Y.pts = ∅)
    (hcX : X.IsCentred) (hcY : Y.IsCentred) (d : Diagram X Y)
    (hd : ∀ c, ∀ q ∈ unitSquare, (d.plaque c q).1 = 1 / 2 ∧
      ∃ t : ℝ, 0 < t ∧ fderiv ℝ (d.plaque c) q (0, 1) = (0, 0, t))
    {s : k} (eX : X.evalObj = Y.evalObj)
    (hs : d.presentedVal hθ.1.2 hcX hcY = s • eqToHom eX)
    {V : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {χ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier} {U : Set (ℝ × ℝ × ℝ)}
    (hχ : IsSpaceChart (BordismB.sphere 2).orientation χ U) (hU : column ⊆ U)
    (ψ : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier)
    (hψ : CGP.IsBordismEquiv V.toBordismB (BordismB.sphere 2) ψ)
    (hfig : V.graph.figure.map ψ = Figure.image (𝓡∂ (2 + 1)) χ d.figure) :
    closedValue Z.map Z.unit V = s * closedValue Z.map Z.unit (DecoratedCobordism.plain
      (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := DecoratedSurface.empty)
      rfl rfl (BordismB.sphere 2) V.weight) := by
  set V₁ := Diagram.void hX hY
  have hd' : ∀ i c, ∀ q ∈ unitSquare, ((![d, V₁] i).plaque c q).1 = 1 / 2 ∧
      ∃ t : ℝ, 0 < t ∧ fderiv ℝ ((![d, V₁] i).plaque c) q (0, 1) = (0, 0, t) :=
    Fin.forall_fin_two.2 ⟨hd, fun c => c.elim0⟩
  have key := Z.sum_mul_closedValue_drawings_eq_zero hcX hcY hθ hD ![d, V₁] hd' ![1, -s]
    (by simp [Fin.sum_univ_two, hs,
      presentedVal_of_empty hθ.1.2 hX hY hcX hcY V₁ (Diagram.void_figure hX hY) eX, V₁])
    (V := ![V, DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) V.weight])
    (B := BordismB.sphere 2) (rest := (∅, ∅)) (n := V.weight)
    hχ hU (fun z hz => hz.elim) (fun w hw => hw.elim)
    (by
      refine Fin.forall_fin_two.2 ⟨⟨ψ, hψ, rfl, ?_⟩,
        ⟨Diffeomorph.refl (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞,
          CGP.isBordismEquiv_refl _, rfl, ?_⟩⟩
      · simp only [Matrix.cons_val_zero]
        rw [drawingColumn_eq_self hX hY]
        exact hfig.trans (bot_sup_eq _).symm
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [drawingColumn_eq_self hX hY]
        refine (congrArg _ (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans ?_
        refine Eq.trans ?_ (bot_sup_eq _).symm
        refine Eq.trans ?_ (congrArg _ (Diagram.void_figure _ _)).symm
        simp [BordismFigure.map, Figure.image]
        exact image_empty _)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
    ← sub_eq_add_neg, sub_eq_zero] at key
  exact (_root_.one_mul _).symm.trans key

include hD in
/-- **A gluing to two spheres with one drawing each.**  A filling and a cofilling are read in the
three-sphere side by side; on each side the two graphs are one drawing there.  Then the number of
the composite is the product of the values times the square of the number of the sphere. -/
theorem value_eq_mul_of_spheres {S : DecoratedSurface C}
    (hS : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) S)
    (N : DecoratedCobordism S DecoratedSurface.empty) (hM : M.weight = 0) (hN : N.weight = 0)
    {a₁ : M.toBordismB.carrier → Bool} {a₂ : N.toBordismB.carrier → Bool}
    (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (ha : ∀ y, a₁ (M.toBordismB.outEnd y) = a₂ (N.toBordismB.inEnd y))
    {k₁ : M.toBordismB.carrier → (BordismB.sphere 2).carrier}
    {k₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}
    (hk : ∀ y, k₁ (M.toBordismB.outEnd y) = k₂ (N.toBordismB.inEnd y))
    (hk₁ : ∀ w, w ∉ M.toBordismB.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k₁ w ∧
        M.toBordismB.orientation.PreservesAt (BordismB.sphere 2).orientation k₁ w)
    (hk₂ : ∀ w, w ∉ N.toBordismB.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k₂ w ∧
        N.toBordismB.orientation.PreservesAt (BordismB.sphere 2).orientation k₂ w)
    (hkb : ∀ y : S.surface.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (bicollar M.toBordismB N.toBordismB k₁ k₂) (0, y))
    (hi₁ : ∀ b, InjOn k₁ (a₁ ⁻¹' {b})) (hi₂ : ∀ b, InjOn k₂ (a₂ ⁻¹' {b}))
    (hcover : ∀ b, k₁ '' (a₁ ⁻¹' {b}) ∪ k₂ '' (a₂ ⁻¹' {b}) = univ)
    (hmeet : ∀ x w, a₁ x = a₂ w → k₁ x = k₂ w →
      ∃ y, x = M.toBordismB.outEnd y ∧ w = N.toBordismB.inEnd y)
    {X Y : Bool → Boundary C} (hX : ∀ b, (X b).pts = ∅) (hY : ∀ b, (Y b).pts = ∅)
    (hcX : ∀ b, (X b).IsCentred) (hcY : ∀ b, (Y b).IsCentred) (d : ∀ b, Diagram (X b) (Y b))
    (hd : ∀ b c, ∀ q ∈ unitSquare, ((d b).plaque c q).1 = 1 / 2 ∧
      ∃ t : ℝ, 0 < t ∧ fderiv ℝ ((d b).plaque c) q (0, 1) = (0, 0, t))
    {s : Bool → k} (eX : ∀ b, (X b).evalObj = (Y b).evalObj)
    (hs : ∀ b, (d b).presentedVal hθ.1.2 (hcX b) (hcY b) = s b • eqToHom (eX b))
    {χ : Bool → ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier} {U : Bool → Set (ℝ × ℝ × ℝ)}
    (hχ : ∀ b, IsSpaceChart (BordismB.sphere 2).orientation (χ b) (U b))
    (hU : ∀ b, column ⊆ U b)
    (hfig₁ : ∀ b, {z ∈ (Figure.image (𝓡∂ (2 + 1)) (χ b) (d b).figure).1 | z.1 ∉
        (k₁ ∘ M.toBordismB.outEnd) '' (MarkedPoint.pt '' S.marks)} =
      {z ∈ ((M.graph.figure.part (a₁ ⁻¹' {b})).map k₁).1 ∪
        ((N.graph.figure.part (a₂ ⁻¹' {b})).map k₂).1 | z.1 ∉
          (k₁ ∘ M.toBordismB.outEnd) '' (MarkedPoint.pt '' S.marks)})
    (hfig₂ : ∀ b, (Figure.image (𝓡∂ (2 + 1)) (χ b) (d b).figure).2 =
      ((M.graph.figure.part (a₁ ⁻¹' {b})).map k₁).2 ∪
        ((N.graph.figure.part (a₂ ⁻¹' {b})).map k₂).2)
    (hsupp : ∀ b, Sigma.fst '' (Figure.image (𝓡∂ (2 + 1)) (χ b) (d b).figure).1 ∪
        ⋃ w ∈ (Figure.image (𝓡∂ (2 + 1)) (χ b) (d b).figure).2, range w.1 =
      k₁ '' (M.graph.support ∩ a₁ ⁻¹' {b}) ∪ k₂ '' (N.graph.support ∩ a₂ ⁻¹' {b})) :
    Z.unit.inv.hom ((Z.map N).hom (fillingVector Z.map Z.unit M)) =
      s true * s false * closedValue Z.map Z.unit (DecoratedCobordism.plain
        (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := DecoratedSurface.empty)
        rfl rfl (BordismB.sphere 2) 0) ^ 2 := by
  obtain ⟨V, hV⟩ := DecoratedCobordism.exists_isGluing M N
  obtain ⟨j₁, j₂, hg, hVs, hV₁, hV₂, β, -, hw⟩ := id hV
  have hw0 : V.weight = 0 := by
    rw [hw, hM, hN, LinearMap.BilinForm.maslovIndex_of_subsingleton]
    rfl
  obtain ⟨φ, hφ₁, hφ₂, hl, hp⟩ := hg.exists_fold hk hk₁ hk₂ hkb
  set K : Bool → Set V.toBordismB.carrier :=
    fun b => j₁ '' (a₁ ⁻¹' {b}) ∪ j₂ '' (a₂ ⁻¹' {b})
  have hK₁ : ∀ b x, j₁ x ∈ K b ↔ a₁ x = b := fun b x => by
    refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
    rintro (⟨x', hx', e⟩ | ⟨w, hw', e⟩)
    · exact hg.injective_left e ▸ hx'
    · obtain ⟨y, rfl, rfl⟩ := (hg.eq_iff x w).1 e.symm
      exact (ha y).trans hw'
  have hK₂ : ∀ b w, j₂ w ∈ K b ↔ a₂ w = b := fun b w => by
    refine ⟨?_, fun h => Or.inr ⟨w, h, rfl⟩⟩
    rintro (⟨x, hx, e⟩ | ⟨w', hw', e⟩)
    · obtain ⟨y, rfl, rfl⟩ := (hg.eq_iff x w).1 e
      exact (ha y).symm.trans hx
    · exact hg.injective_right e ▸ hw'
  have hKc : ∀ b, (K b)ᶜ = K (!b) := fun b => by
    ext x
    rcases hg.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [mem_compl_iff, hK₁, hK₁]
      cases b <;> simp
    · rw [mem_compl_iff, hK₂, hK₂]
      cases b <;> simp
  have hKclosed : ∀ b, IsClosed (K b) := fun b =>
    ((((isClosed_discrete {b}).preimage ha₁).isCompact.image hg.continuous_left).isClosed).union
      (((isClosed_discrete {b}).preimage ha₂).isCompact.image hg.continuous_right).isClosed
  have hKopen : ∀ b, IsClopen (K b) := fun b =>
    ⟨hKclosed b, by rw [← isClosed_compl_iff, hKc]; exact hKclosed _⟩
  have hbij : ∀ b, BijOn φ (K b) univ := fun b => by
    refine ⟨mapsTo_univ _ _, ?_, fun p _ => ?_⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ (⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩) e <;>
        simp only [hφ₁, hφ₂] at e
      · rw [hi₁ b hx hx' e]
      · obtain ⟨y, rfl, rfl⟩ := hmeet x x' (hx.trans hx'.symm) e
        exact (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
      · obtain ⟨y, rfl, rfl⟩ := hmeet x' x (hx'.trans hx.symm) e.symm
        exact ((hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm
      · rw [hi₂ b hx hx' e]
    · rcases (hcover b).ge (mem_univ p) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      exacts [⟨j₁ x, Or.inl ⟨x, hx, rfl⟩, hφ₁ x⟩, ⟨j₂ x, Or.inr ⟨x, hx, rfl⟩, hφ₂ x⟩]
  -- the two spheres
  have hd₁ : ∀ z ∈ M.graph.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 :=
    fun z hz => (hg.isLocalDiffeomorphAt_left _
      (M.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp)
  have hd₂ : ∀ z ∈ N.graph.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 :=
    fun z hz => (hg.isLocalDiffeomorphAt_right _
      (N.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp)
  set F := (k₁ ∘ M.toBordismB.outEnd) '' (MarkedPoint.pt '' S.marks)
  have hpart : ∀ b, ((M.graph.figure.map j₁).part (K b)).map φ ⊔
      ((N.graph.figure.map j₂).part (K b)).map φ =
      (M.graph.figure.part (a₁ ⁻¹' {b})).map k₁ ⊔ (N.graph.figure.part (a₂ ⁻¹' {b})).map k₂ :=
    fun b => by
      rw [BordismFigure.part_map, BordismFigure.part_map,
        show j₁ ⁻¹' K b = a₁ ⁻¹' {b} from Set.ext (hK₁ b),
        show j₂ ⁻¹' K b = a₂ ⁻¹' {b} from Set.ext (hK₂ b),
        BordismFigure.map_map_of_mem j₁ φ (M.graph.figure.part _) (fun z hz => hd₁ z hz.1)
          (fun z _ => hl.mdifferentiable (by simp) _),
        BordismFigure.map_map_of_mem j₂ φ (N.graph.figure.part _) (fun z hz => hd₂ z hz.1)
          (fun z _ => hl.mdifferentiable (by simp) _),
        show φ ∘ j₁ = k₁ from funext hφ₁, show φ ∘ j₂ = k₂ from funext hφ₂]
  have hone : ∀ (b : Bool) {P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
      {ψ : P.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier},
      CGP.IsBordismEquiv P.toBordismB (BordismB.sphere 2) ψ → P.weight = 0 →
      P.graph.figure.map ψ = (V.graph.figure.part (K b)).map φ →
      closedValue Z.map Z.unit P = s b * closedValue Z.map Z.unit (DecoratedCobordism.plain
        (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := DecoratedSurface.empty)
        rfl rfl (BordismB.sphere 2) 0) :=
    fun b P ψ hψ hPw hP => by
    set T := drawnSphere (hX b) (hY b) (d b) (hχ b) (hU b)
    have hT : T.graph.figure = Figure.image (𝓡∂ (2 + 1)) (χ b) (d b).figure :=
      figure_drawnSphere (hX b) (hY b) (d b) (hχ b) (hU b)
    rw [Z.closedValue_of_drawing hθ hD (hX b) (hY b) (hcX b) (hcY b) (d b) (hd b) (eX b) (hs b)
      (hχ b) (hU b) ψ hψ ?_, hPw]
    -- off the marks the figures agree
    have h2 : ((V.graph.figure.part (K b)).map φ).2 =
        (Figure.image (𝓡∂ (2 + 1)) (χ b) (d b).figure).2 := by
      refine Eq.trans ?_ ((congrArg Prod.snd (hpart b)).trans (hfig₂ b).symm)
      refine (congrArg (image _) (Set.ext fun w => ?_)).trans (image_union _ _ _)
      show w ∈ V.graph.figure.2 ∧ _ ↔ _
      rw [hV₂]
      exact or_and_right
    have h1 : {z ∈ ((V.graph.figure.part (K b)).map φ).1 | z.1 ∉ F} =
        {z ∈ (Figure.image (𝓡∂ (2 + 1)) (χ b) (d b).figure).1 | z.1 ∉ F} := by
      have e : {z ∈ (((M.graph.figure.map j₁).part (K b)).map φ ⊔
            ((N.graph.figure.map j₂).part (K b)).map φ).1 | z.1 ∉ F} =
          {z ∈ ((M.graph.figure.part (a₁ ⁻¹' {b})).map k₁ ⊔
            (N.graph.figure.part (a₂ ⁻¹' {b})).map k₂).1 | z.1 ∉ F} := by rw [hpart b]
      refine Eq.trans ?_ (e.trans (hfig₁ b).symm)
      ext z
      constructor
      · rintro ⟨⟨z₀, ⟨hz₀, hzK⟩, rfl⟩, hzF⟩
        refine ⟨?_, hzF⟩
        have hoff : z₀.1 ∉ range (j₁ ∘ M.toBordismB.outEnd) := fun hs' => by
          obtain ⟨y, hy, e'⟩ :=
            DecoratedCobordism.fst_mem_of_mem_range_seam hg V.graph hVs hz₀ hs'
          refine hzF ⟨y, hy, ?_⟩
          show k₁ (M.toBordismB.outEnd y) = φ z₀.1
          rw [← e', Function.comp_apply, hφ₁]
        rcases hV₁.subset ⟨hz₀, hoff⟩ with h | h
        exacts [Or.inl ⟨z₀, ⟨h, hzK⟩, rfl⟩, Or.inr ⟨z₀, ⟨h, hzK⟩, rfl⟩]
      · rintro ⟨⟨z₀, ⟨h, hzK⟩, rfl⟩ | ⟨z₀, ⟨h, hzK⟩, rfl⟩, hzF⟩
        exacts [⟨⟨z₀, ⟨(hV₁.ge (Or.inl h)).1, hzK⟩, rfl⟩, hzF⟩,
          ⟨⟨z₀, ⟨(hV₁.ge (Or.inr h)).1, hzK⟩, rfl⟩, hzF⟩]
    refine Prod.ext ?_ ((congrArg Prod.snd hP).trans h2)
    have hfin : F.Finite := ((S.finite_marks.image MarkedPoint.pt).image _)
    rw [← P.graph.figure_map ψ hψ]
    rw [← hT]
    refine CobordismGraph.figure_fst_eq_of_finite (P.graph.map ψ hψ) T.graph hfin ?_
      (by
        rw [P.graph.figure_map ψ hψ, hP]
        exact h1.trans (congrArg (fun f : BordismFigure C (BordismB.sphere 2).carrier =>
          {z ∈ f.1 | z.1 ∉ F}) hT.symm))
    -- the points of the two graphs
    have hempty : ∀ (G : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty), G.graph.support =
          Sigma.fst '' G.graph.figure.1 ∪ ⋃ w ∈ G.graph.figure.2, range w.1 := fun G => by
      rw [ArcBall.support_eq_figure, eq_empty_of_isEmpty (MarkedPoint.pt '' _)]
      simp only [image_empty, union_empty]
    rw [P.graph.support_map ψ hψ, hempty, ArcBall.image_points, hP, ← ArcBall.image_points]
    refine Eq.trans ?_ ((hempty T).trans
      ((congrArg (fun f : BordismFigure C (BordismB.sphere 2).carrier =>
        Sigma.fst '' f.1 ∪ ⋃ w ∈ f.2, range w.1) hT).trans (hsupp b))).symm
    have hpts : Sigma.fst '' (V.graph.figure.part (K b)).1 ∪
        ⋃ w ∈ (V.graph.figure.part (K b)).2, range w.1 = V.graph.support ∩ K b := by
      rw [hempty V]
      ext x
      constructor
      · rintro (⟨z, ⟨hz, hzK⟩, rfl⟩ | hx)
        · exact ⟨Or.inl ⟨z, hz, rfl⟩, hzK⟩
        · obtain ⟨w, ⟨hw', hwK⟩, q, rfl⟩ := mem_iUnion₂.1 hx
          exact ⟨Or.inr (mem_biUnion hw' ⟨q, rfl⟩), hwK q⟩
      · rintro ⟨⟨z, hz, rfl⟩ | hx, hxK⟩
        · exact Or.inl ⟨z, ⟨hz, hxK⟩, rfl⟩
        · obtain ⟨w, hw', q, rfl⟩ := mem_iUnion₂.1 hx
          exact Or.inr (mem_biUnion ⟨hw', fun q' =>
            (DecoratedCobordism.isPreconnected_range_of_mem_figure_snd hw').subset_isClopen
              (hKopen b) ⟨_, mem_range_self q, hxK⟩ (mem_range_self q')⟩ ⟨q, rfl⟩)
    rw [hpts, hVs, union_inter_distrib_right, image_union, ← image_inter_preimage,
      ← image_inter_preimage, show j₁ ⁻¹' K b = a₁ ⁻¹' {b} from Set.ext (hK₁ b),
      show j₂ ⁻¹' K b = a₂ ⁻¹' {b} from Set.ext (hK₂ b), image_image, image_image]
    simp only [hφ₁, hφ₂]
  obtain ⟨P, jP, ψP, hPp, hPr, hPw, hPψ, hPf⟩ :=
    exists_spherePart V hl hp (hKopen true) (hbij true) 0
  obtain ⟨Q, jQ, ψQ, hQp, hQr, hQw, hQψ, hQf⟩ :=
    exists_spherePart V hl hp (hKopen false) (hbij false) 0
  have hPQ := DecoratedCobordism.isGluing_of_isPart hPp hQp
    (by rw [hPr, hQr]; exact (hKc true).symm) (by rw [hw0, hPw, hQw]; rfl)
  have e : Z.unit.inv.hom ((Z.map N).hom (fillingVector Z.map Z.unit M)) =
      closedValue Z.map Z.unit V := by
    rw [closedValue, Z.vector_of_isGluing hV]
  rw [e, Z.closedValue_of_isGluing hPQ, hone true hPψ hPw hPf, hone false hQψ hQw hQf]
  ring

end DefectTQFT.RTTheory

end
