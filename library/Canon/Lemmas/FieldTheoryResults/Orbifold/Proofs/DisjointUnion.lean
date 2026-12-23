/-
State sums of disjoint unions and of the empty surface.
-/
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.GraphPart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.StateSum

/-!
# State sums of disjoint unions

When the value of a state sum is computed by every dual graph, and every triangulation with full
ends has a dual graph, the value of a disjoint union of bordisms is the product of the values,
and the value of the cylinder over the empty surface is the identity.

## Main results

* `FieldTheoryResults.Orbifold.exists_isDualGraph_union`: dual graphs of disjoint unions.
* `FieldTheoryResults.Orbifold.value_sum`: values of disjoint unions of bordisms.
* `FieldTheoryResults.Orbifold.value_cylinder_sum`: values of cylinders over disjoint unions.
* `FieldTheoryResults.Orbifold.value_cylinder_empty`: values of cylinders over the empty surface.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set Function DGGPR DefectTQFT

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A graph between decorated surfaces with one extended surface, seen between equal sets of
marked points. -/
def copyMarks {E E' : BordismB.ExtendedSurface}
    {W : BordismB E.surface E'.surface} {m : Set (MarkedPoint C E.surface)}
    {m' : Set (MarkedPoint C E'.surface)} {fm : m.Finite} {im : m.InjOn MarkedPoint.pt}
    {fm' : m'.Finite} {im' : m'.InjOn MarkedPoint.pt} {n : Set (MarkedPoint C E.surface)}
    {n' : Set (MarkedPoint C E'.surface)} {fn : n.Finite} {jn : n.InjOn MarkedPoint.pt}
    {fn' : n'.Finite} {jn' : n'.InjOn MarkedPoint.pt}
    (G : CobordismGraph (S := ⟨E, m, fm, im⟩) (S' := ⟨E', m', fm', im'⟩) W) (e : m = n)
    (e' : m' = n') : CobordismGraph (S := ⟨E, n, fn, jn⟩) (S' := ⟨E', n', fn', jn'⟩) W where
  bottom := G.bottom
  top := G.top
  diagram := G.diagram
  nhd := G.nhd
  chart := G.chart
  isOpen_nhd := G.isOpen_nhd
  support_subset_nhd := G.support_subset_nhd
  contMDiffOn_chart := G.contMDiffOn_chart
  injOn_chart := G.injOn_chart
  preservesAt_chart := G.preservesAt_chart
  bottom_end a ha := (G.bottom_end a ha).imp fun _ h => ⟨e ▸ h.1, h.2⟩
  marks_bottom p hp := G.marks_bottom p (e.symm ▸ hp)
  top_end a ha := (G.top_end a ha).imp fun _ h => ⟨e' ▸ h.1, h.2⟩
  marks_top p hp := G.marks_top p (e'.symm ▸ hp)

variable [BraidedCategory C] {k : Type v} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A theory gives a graph between equal sets of marked points the same map. -/
theorem map_copyMarks (Z : RTTheory k θ r) {E E' : BordismB.ExtendedSurface}
    {W : BordismB E.surface E'.surface} {m : Set (MarkedPoint C E.surface)}
    {m' : Set (MarkedPoint C E'.surface)} {fm : m.Finite} {im : m.InjOn MarkedPoint.pt}
    {fm' : m'.Finite} {im' : m'.InjOn MarkedPoint.pt} {n : Set (MarkedPoint C E.surface)}
    {n' : Set (MarkedPoint C E'.surface)} {fn : n.Finite} {jn : n.InjOn MarkedPoint.pt}
    {fn' : n'.Finite} {jn' : n'.InjOn MarkedPoint.pt}
    (G : CobordismGraph (S := ⟨E, m, fm, im⟩) (S' := ⟨E', m', fm', im'⟩) W) (e : m = n)
    (e' : m' = n') (h : (⟨E, m, fm, im⟩ : DecoratedSurface C) = ⟨E, n, fn, jn⟩)
    (h' : (⟨E', m', fm', im'⟩ : DecoratedSurface C) = ⟨E', n', fn', jn'⟩) (w : ℤ) :
    Z.map ⟨W, G, w⟩ ≫ eqToHom (congrArg Z.obj h') =
      eqToHom (congrArg Z.obj h) ≫
        Z.map ⟨W, copyMarks (fn := fn) (jn := jn) (fn' := fn') (jn' := jn') G e e', w⟩ := by
  subst e e'
  simp [copyMarks]

variable {D : SpecialOrbifoldDatum k θ}

/-- The dual marks of a union are those of the parts. -/
theorem marks_sum_dualSurface {S S' : BordismB.ExtendedSurface}
    {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    {τ'' : OrderedTriangulation (S.sum S').surface}
    (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'') :
    ((D.dualSurface S τ).sum (D.dualSurface S' τ')).marks =
      (D.dualSurface (S.sum S') τ'').marks := by
  simp only [DecoratedSurface.sum, SpecialOrbifoldDatum.dualSurface] at h ⊢
  injection h

section Union

variable {S₁ S₁' S₂ S₂' : BordismB.ExtendedSurface} {W₁ : BordismB S₁.surface S₁'.surface}
  {W₂ : BordismB S₂.surface S₂'.surface}
  {W : BordismB (S₁.sum S₂).surface (S₁'.sum S₂').surface}
  {τ₁ : OrderedTriangulation S₁.surface} {τ₁' : OrderedTriangulation S₁'.surface}
  {τ₂ : OrderedTriangulation S₂.surface} {τ₂' : OrderedTriangulation S₂'.surface}
  {τ : OrderedTriangulation (S₁.sum S₂).surface} {τ' : OrderedTriangulation (S₁'.sum S₂').surface}

/-- The juxtaposition of two dual graphs in an equivalent of the disjoint union, between the dual
surfaces of the union. -/
def unionGraph (G₁ : CobordismGraph (S := D.dualSurface S₁ τ₁) (S' := D.dualSurface S₁' τ₁') W₁)
    (G₂ : CobordismGraph (S := D.dualSurface S₂ τ₂) (S' := D.dualSurface S₂' τ₂') W₂)
    (ψ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : CGP.IsBordismEquiv (W₁.sum W₂) W ψ)
    (h : (D.dualSurface S₁ τ₁).sum (D.dualSurface S₂ τ₂) = D.dualSurface (S₁.sum S₂) τ)
    (h' : (D.dualSurface S₁' τ₁').sum (D.dualSurface S₂' τ₂') = D.dualSurface (S₁'.sum S₂') τ') :
    CobordismGraph (S := D.dualSurface (S₁.sum S₂) τ) (S' := D.dualSurface (S₁'.sum S₂') τ') W :=
  copyMarks ((G₁.juxtapose G₂ (δ := 1 / 8) ⟨by norm_num, le_rfl⟩).map ψ hψ)
    (marks_sum_dualSurface h) (marks_sum_dualSurface h')

variable {G₁ : CobordismGraph (S := D.dualSurface S₁ τ₁) (S' := D.dualSurface S₁' τ₁') W₁}
  {G₂ : CobordismGraph (S := D.dualSurface S₂ τ₂) (S' := D.dualSurface S₂' τ₂') W₂}
  (ψ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
  (hψ : CGP.IsBordismEquiv (W₁.sum W₂) W ψ)
  (h : (D.dualSurface S₁ τ₁).sum (D.dualSurface S₂ τ₂) = D.dualSurface (S₁.sum S₂) τ)
  (h' : (D.dualSurface S₁' τ₁').sum (D.dualSurface S₂' τ₂') = D.dualSurface (S₁'.sum S₂') τ')

/-- The first graph is a part of the juxtaposition. -/
theorem isGraphPart_unionGraph_left :
    IsGraphPart G₁ (unionGraph G₁ G₂ ψ hψ h h') (fun x => ψ (Sum.inl x))
      (Block.shrinkLow (1 / 8)) (Fin.castAdd G₂.diagram.graph.ribbons)
      (Fin.castAdd G₂.diagram.graph.coupons) where
  det_ne := (Block.det_shrinkLow_pos ⟨by norm_num, le_rfl⟩).ne'
  app_mem := Block.shrinkLow_mem_openSquare ⟨by norm_num, le_rfl⟩
  strand ρ := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy]
  framing ρ := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy]
  plaque c := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy]
  ribbon ρ := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy, RibbonGraphB.Colouring.sum]
  coupon c := RibbonGraphB.Colouring.sum_coupon_castAdd _ _ c
  dir ρ := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy]
  legs c top := RibbonGraphB.sum_legs_castAdd _ _ c top
  mem_range ρ e c top := by
    refine Fin.addCases (fun c _ => ⟨c, rfl⟩) (fun c hc => ?_) c
    rw [show (unionGraph G₁ G₂ ψ hψ h h').diagram.graph.legs (Fin.natAdd _ c) top = _ from
      RibbonGraphB.sum_legs_natAdd G₁.diagram.graph G₂.diagram.graph c top] at hc
    obtain ⟨b, -, hb⟩ := List.mem_map.1 hc
    have := congrArg Fin.val (Prod.mk.inj hb).1
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  chart w hw hsq := ⟨Or.inl (G₁.tube_mem_lowNhd ⟨by norm_num, le_rfl⟩ hw
      (CGP.CobordismGraph.mul_lt_of_mem_openSquare ⟨by norm_num, le_rfl⟩ hsq).1),
    fun hn h₁ => congrArg ψ (G₁.chart_juxtapose_tube_low G₂ ⟨by norm_num, le_rfl⟩ hn h₁ hw
      (CGP.CobordismGraph.mul_lt_of_mem_openSquare ⟨by norm_num, le_rfl⟩ hsq).1)⟩

/-- The second graph is a part of the juxtaposition. -/
theorem isGraphPart_unionGraph_right :
    IsGraphPart G₂ (unionGraph G₁ G₂ ψ hψ h h') (fun x => ψ (Sum.inr x))
      (Block.shrinkHigh (1 / 8)) (Fin.natAdd G₁.diagram.graph.ribbons)
      (Fin.natAdd G₁.diagram.graph.coupons) where
  det_ne := (Block.det_shrinkHigh_pos ⟨by norm_num, le_rfl⟩).ne'
  app_mem := Block.shrinkHigh_mem_openSquare ⟨by norm_num, le_rfl⟩
  strand ρ := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy]
  framing ρ := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy]
  plaque c := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy]
  ribbon ρ := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy, RibbonGraphB.Colouring.sum]
  coupon c := RibbonGraphB.Colouring.sum_coupon_natAdd _ _ c
  dir ρ := by
    simp [unionGraph, copyMarks, CobordismGraph.map, CobordismGraph.juxtapose, Diagram.union,
      Diagram.moveBy]
  legs c top := RibbonGraphB.sum_legs_natAdd _ _ c top
  mem_range ρ e c top := by
    refine Fin.addCases (fun c hc => ?_) (fun c _ => ⟨c, rfl⟩) c
    rw [show (unionGraph G₁ G₂ ψ hψ h h').diagram.graph.legs (Fin.castAdd _ c) top = _ from
      RibbonGraphB.sum_legs_castAdd G₁.diagram.graph G₂.diagram.graph c top] at hc
    obtain ⟨b, -, hb⟩ := List.mem_map.1 hc
    have := congrArg Fin.val (Prod.mk.inj hb).1
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  chart w hw hsq := ⟨Or.inr (G₂.tube_mem_highNhd ⟨by norm_num, le_rfl⟩ hw
      (CGP.CobordismGraph.mul_lt_of_mem_openSquare ⟨by norm_num, le_rfl⟩ hsq).2),
    fun hn h₂ => congrArg ψ (G₁.chart_juxtapose_tube_high G₂ ⟨by norm_num, le_rfl⟩ hn h₂ hw
      (CGP.CobordismGraph.mul_lt_of_mem_openSquare ⟨by norm_num, le_rfl⟩ hsq).2)⟩

/-- The product of the maps of two graphs is the map of their juxtaposition. -/
theorem tensor_map_unionGraph (Z : RTTheory k θ r) (n₁ n₂ : ℤ) :
    (Z.map (graphCobordism ⟨W₁, n₁⟩ G₁) ⊗ₘ Z.map (graphCobordism ⟨W₂, n₂⟩ G₂)) ≫
        (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj h') =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫
        Z.map (graphCobordism ⟨W, n₁ + n₂⟩ (unionGraph G₁ G₂ ψ hψ h h')) := by
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  let J := G₁.juxtapose G₂ hδ
  let J' : CobordismGraph (S := (D.dualSurface S₁ τ₁).sum (D.dualSurface S₂ τ₂))
      (S' := (D.dualSurface S₁' τ₁').sum (D.dualSurface S₂' τ₂')) W := J.map ψ hψ
  have hu : DecoratedCobordism.IsDisjointUnion
      (⟨W₁, G₁, n₁⟩ : DecoratedCobordism (D.dualSurface S₁ τ₁) (D.dualSurface S₁' τ₁'))
      (⟨W₂, G₂, n₂⟩ : DecoratedCobordism (D.dualSurface S₂ τ₂) (D.dualSurface S₂' τ₂'))
      ⟨W₁.sum W₂, J, n₁ + n₂⟩ :=
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, G₁.figure_juxtapose_fst G₂ hδ,
      G₁.figure_juxtapose_snd G₂ hδ, rfl⟩
  have hc : Z.map (⟨W₁.sum W₂, J, n₁ + n₂⟩ :
      DecoratedCobordism ((D.dualSurface S₁ τ₁).sum (D.dualSurface S₂ τ₂))
        ((D.dualSurface S₁' τ₁').sum (D.dualSurface S₂' τ₂'))) =
      Z.map ⟨W, J', n₁ + n₂⟩ :=
    Z.isGraphTQFT.1.map_congr _ _ ⟨ψ, hψ, (J.figure_map ψ hψ).symm, rfl⟩
  have hm := map_copyMarks Z (E := S₁.sum S₂) (E' := S₁'.sum S₂') J'
    (fn := (D.dualSurface (S₁.sum S₂) τ).finite_marks)
    (jn := (D.dualSurface (S₁.sum S₂) τ).injOn_pt)
    (fn' := (D.dualSurface (S₁'.sum S₂') τ').finite_marks)
    (jn' := (D.dualSurface (S₁'.sum S₂') τ').injOn_pt)
    (marks_sum_dualSurface h) (marks_sum_dualSurface h') h h' (n₁ + n₂)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => CategoryStruct.comp f _) (Z.isGraphTQFT.1.μ_natural _ _ _ hu)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp (Z.μ _ _).hom) ?_)
  exact (congrArg (fun f => CategoryStruct.comp f _) hc).trans hm

/-- The volume factor of a triangulation made of two is the product of theirs. -/
theorem volumeFactor_of_parts {t₁ : BordismTriangulation W₁ τ₁ τ₁'}
    {t₂ : BordismTriangulation W₂ τ₂ τ₂'} {t : BordismTriangulation W τ τ'}
    {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    {f₁ : W₁.carrier → W.carrier} {f₂ : W₂.carrier → W.carrier} (hP₁ : IsPart t₁ t α f₁)
    (hP₂ : IsPart t₂ t β f₂) (hv : Bijective (Sum.elim α β)) :
    D.volumeFactor t = D.volumeFactor t₁ * D.volumeFactor t₂ := by
  classical
  have hsum : (∑ v, SpecialOrbifoldDatum.dualWeight t {v}) =
      (∑ v, SpecialOrbifoldDatum.dualWeight t₁ {v}) +
        ∑ v, SpecialOrbifoldDatum.dualWeight t₂ {v} := by
    rw [← Equiv.sum_comp (Equiv.ofBijective _ hv), Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => ?_)
      (Finset.sum_congr rfl fun v _ => ?_)
    · rw [← hP₁.dualWeight_image]
      rfl
    · rw [← hP₂.dualWeight_image]
      rfl
  simp only [SpecialOrbifoldDatum.volumeFactor, hsum, pow_add, Units.val_mul]

variable {Z : RTTheory k θ r} (V : StateValues D Z)
  (hG : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface)
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W τ τ'), t.IsFull →
    ∃ G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W,
      D.IsDualGraph t G)
  (hV : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
    D.IsDualGraph t G → D.volumeFactor t • Z.map (graphCobordism W G) = V W τ τ')

include hG in
/-- **Dual graphs of disjoint unions.**  Two bordisms have dual graphs whose juxtaposition is
dual to a triangulation of their disjoint union. -/
theorem exists_isDualGraph_union
    (hτ : ∃ a b, OrderedTriangulation.IsSum (X := S₁.surface) (Y := S₂.surface) τ τ₁ τ₂ a b)
    (hτ' : ∃ a b,
      OrderedTriangulation.IsSum (X := S₁'.surface) (Y := S₂'.surface) τ' τ₁' τ₂' a b) :
    ∃ (t₁ : BordismTriangulation W₁ τ₁ τ₁')
      (G₁ : CobordismGraph (S := D.dualSurface S₁ τ₁) (S' := D.dualSurface S₁' τ₁') W₁)
      (t₂ : BordismTriangulation W₂ τ₂ τ₂')
      (G₂ : CobordismGraph (S := D.dualSurface S₂ τ₂) (S' := D.dualSurface S₂' τ₂') W₂)
      (t : BordismTriangulation W τ τ'),
      D.IsDualGraph t₁ G₁ ∧ D.IsDualGraph t₂ G₂ ∧
      D.IsDualGraph t (unionGraph G₁ G₂ ψ hψ h h') ∧
      D.volumeFactor t = D.volumeFactor t₁ * D.volumeFactor t₂ := by
  obtain ⟨t₁, t₂, t, α, β, hf₁, hf₂, -, hP₁, hP₂, hv⟩ :=
    exists_union_triangulation (W₁ := W₁) (W₂ := W₂) ψ hψ hτ hτ'
  obtain ⟨G₁, hG₁⟩ := hG W₁ τ₁ τ₁' t₁ hf₁
  obtain ⟨G₂, hG₂⟩ := hG W₂ τ₂ τ₂' t₂ hf₂
  exact ⟨t₁, G₁, t₂, G₂, t, hG₁, hG₂,
    isDualGraph_of_parts hP₁ hP₂ hv (isGraphPart_unionGraph_left ψ hψ h h')
      (isGraphPart_unionGraph_right ψ hψ h h')
      finSumFinEquiv.bijective finSumFinEquiv.bijective hG₁ hG₂,
    volumeFactor_of_parts hP₁ hP₂ hv⟩

end Union

variable {Z : RTTheory k θ r} (V : StateValues D Z)
  (hG : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface)
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W τ τ'), t.IsFull →
    ∃ G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W,
      D.IsDualGraph t G)
  (hV : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
    D.IsDualGraph t G → D.volumeFactor t • Z.map (graphCobordism W G) = V W τ τ')

include hG hV in
/-- **Values of disjoint unions of bordisms are the products of the values.** -/
theorem value_sum {S₁ S₁' S₂ S₂' : BordismB.ExtendedSurface}
    {W₁ : BordismB S₁.surface S₁'.surface} {W₂ : BordismB S₂.surface S₂'.surface}
    {W : BordismB (S₁.sum S₂).surface (S₁'.sum S₂').surface}
    (hW : (W₁.sum W₂).Equiv W) (n₁ n₂ : ℤ) (τ₁ : OrderedTriangulation S₁.surface)
    (τ₁' : OrderedTriangulation S₁'.surface) (τ₂ : OrderedTriangulation S₂.surface)
    (τ₂' : OrderedTriangulation S₂'.surface) (τ : OrderedTriangulation (S₁.sum S₂).surface)
    (τ' : OrderedTriangulation (S₁'.sum S₂').surface)
    (hτ : ∃ a b, OrderedTriangulation.IsSum (X := S₁.surface) (Y := S₂.surface) τ τ₁ τ₂ a b)
    (hτ' : ∃ a b,
      OrderedTriangulation.IsSum (X := S₁'.surface) (Y := S₂'.surface) τ' τ₁' τ₂' a b)
    (h : (D.dualSurface S₁ τ₁).sum (D.dualSurface S₂ τ₂) = D.dualSurface (S₁.sum S₂) τ)
    (h' : (D.dualSurface S₁' τ₁').sum (D.dualSurface S₂' τ₂') = D.dualSurface (S₁'.sum S₂') τ') :
    (V ⟨W₁, n₁⟩ τ₁ τ₁' ⊗ₘ V ⟨W₂, n₂⟩ τ₂ τ₂') ≫ (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj h') =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ V ⟨W, n₁ + n₂⟩ τ τ' := by
  obtain ⟨ψ, hψ⟩ := hW
  obtain ⟨t₁, G₁, t₂, G₂, t, h₁, h₂, ht, hvol⟩ :=
    exists_isDualGraph_union (W₁ := W₁) (W₂ := W₂) ψ hψ h h' hG hτ hτ'
  rw [← hV ⟨W₁, n₁⟩ τ₁ τ₁' t₁ G₁ h₁, ← hV ⟨W₂, n₂⟩ τ₂ τ₂' t₂ G₂ h₂,
    ← hV ⟨W, n₁ + n₂⟩ τ τ' t _ ht, hvol]
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [← tensor_map_unionGraph ψ hψ h h' Z n₁ n₂, ← MonoidalCategory.tensorHom_def, mul_comm]

include hG hV in
/-- **Cylinders over disjoint unions have the products of the values of the cylinders.** -/
theorem value_cylinder_sum {S S' : BordismB.ExtendedSurface}
    (τ σ : OrderedTriangulation S.surface) (τ' σ' : OrderedTriangulation S'.surface)
    (τ'' σ'' : OrderedTriangulation (S.sum S').surface)
    (hτ : ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b)
    (hσ : ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) σ'' σ σ' a b)
    (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'')
    (h' : (D.dualSurface S σ).sum (D.dualSurface S' σ') = D.dualSurface (S.sum S') σ'') :
    (V (trivialCylinder S) τ σ ⊗ₘ V (trivialCylinder S') τ' σ') ≫ (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj h') =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ V (trivialCylinder (S.sum S')) τ'' σ'' :=
  value_sum V hG hV (BordismB.cylinder_sum_equiv S.surface S'.surface) 0 0 τ σ τ' σ' τ'' σ''
    hτ hσ h h'

include hV in
/-- **The value of a cylinder over the empty surface is the identity.** -/
theorem value_cylinder_empty
    (τ σ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface)
    (h : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ)
    (h' : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty σ) :
    eqToHom (congrArg Z.obj h) ≫ V (trivialCylinder BordismB.ExtendedSurface.empty) τ σ =
      eqToHom (congrArg Z.obj h') := by
  let W := BordismB.cylinder BordismB.ExtendedSurface.empty.surface
  have hW : IsEmpty W.carrier := BordismB.isEmpty_cylinder_empty 2
  have hm : ∀ ρ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface,
      (∅ : Set (MarkedPoint C BordismB.ExtendedSurface.empty.surface)) =
        (D.dualSurface BordismB.ExtendedSurface.empty ρ).marks := fun ρ =>
    (Set.eq_empty_of_forall_notMem fun p _ =>
      isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.pt).symm
  obtain ⟨t, -⟩ := exists_bordismTriangulation W τ σ
  let G₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) W :=
    CobordismGraph.withoutRibbons (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty)
      rfl rfl W
  let G : CobordismGraph (S := D.dualSurface _ τ) (S' := D.dualSurface _ σ) W :=
    copyMarks (E := BordismB.ExtendedSurface.empty) (E' := BordismB.ExtendedSurface.empty) G₀
      (hm τ) (hm σ)
  have hG' : D.IsDualGraph t G := by
    have he : ∀ d, IsEmpty (t.toTriangulation.Simplex d) := fun d => ⟨fun s =>
      hW.false (s.toSingular ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩)⟩
    have := he 1
    have := he 2
    have := he 3
    have : IsEmpty (Fin G.diagram.graph.ribbons) := ⟨fun x => x.elim0⟩
    have : IsEmpty (Fin G.diagram.graph.coupons) := ⟨fun x => x.elim0⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun e => isEmptyElim e,
      fun e => isEmptyElim e, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun hn => absurd hn Set.not_nonempty_empty,
      fun hn => absurd hn Set.not_nonempty_empty, fun hn => absurd hn Set.not_nonempty_empty⟩
  have hvol : D.volumeFactor t = 1 := by
    have : IsEmpty (Fin t.toTriangulation.numVertices) :=
      isEmpty_fin_numVertices t.toTriangulation
    simp [SpecialOrbifoldDatum.volumeFactor]
  have hcyl : (⟨W, G₀, 0⟩ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty).IsMappingCylinder (Diffeomorph.refl _ _ _) := by
    refine ⟨BordismB.cylinderDiffeomorph _, CGP.isCylinderMap_cylinder _, ?_, rfl⟩
    rw [show (⟨W, G₀, 0⟩ : DecoratedCobordism DecoratedSurface.empty
      DecoratedSurface.empty).graph.figure = (∅, ∅) from
        CobordismGraph.figure_withoutRibbons (S := DecoratedSurface.empty)
          (S' := DecoratedSurface.empty) rfl rfl W]
    refine Prod.ext ?_ rfl
    refine (Set.eq_empty_of_forall_notMem fun z hz => ?_).symm
    obtain ⟨p, hp, -⟩ := hz
    exact hp
  rw [← hV (trivialCylinder BordismB.ExtendedSurface.empty) τ σ t G hG', hvol, one_smul]
  refine (map_copyMarks Z (E := BordismB.ExtendedSurface.empty)
    (E' := BordismB.ExtendedSurface.empty) G₀
    (fn := (D.dualSurface _ τ).finite_marks) (jn := (D.dualSurface _ τ).injOn_pt)
    (fn' := (D.dualSurface _ σ).finite_marks) (jn' := (D.dualSurface _ σ).injOn_pt)
    (hm τ) (hm σ) h h' 0).symm.trans ?_
  exact (congrArg (fun f => CategoryStruct.comp f _)
    (Z.isGraphTQFT.1.map_id DecoratedSurface.empty _ hcyl)).trans
    (Category.id_comp _)

end FieldTheoryResults.Orbifold

end
