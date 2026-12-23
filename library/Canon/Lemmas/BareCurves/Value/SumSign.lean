/-
The sign of a disjoint union of holomorphic curves.
-/
import Canon.Lemmas.BareCurves.Linear.Sign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderFraming
import Canon.Lemmas.FloerAnalysis.Orientation.ProductSign
import Canon.Lemmas.Manifold.FramingSum
import Canon.Lemmas.RiemannSurface.Bordered

/-!
# Signs of disjoint unions

The fields along a disjoint union of two curves are pairs of fields along the curves, so the normal
operator is a product.  Hence the sign of a disjoint union is the product of the signs.

## Main result

* `BareCurves.HasSignFor.sumElim`.
-/

open Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] (u : S → X) (v : T → X)

/-- The differential of a disjoint union of maps. -/
theorem curveDeriv_sumElim :
    (curveDeriv (Sum.elim u v) : S ⊕ T → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) =
      Sum.elim (curveDeriv u) (curveDeriv v) := by
  funext p
  rcases p with p | p
  · exact (mfderiv_comp_inl (Sum.elim u v) p).symm
  · exact (mfderiv_comp_inr (Sum.elim u v) p).symm

variable [IsManifold 𝓘(ℝ, E) ∞ X]
  (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)

/-- The derivative of a field along a disjoint union. -/
theorem alongDeriv_sumElim (w : S → E) (w' : T → E) :
    alongDeriv (Sum.elim u v) (Sum.elim w w') = Sum.elim (alongDeriv u w) (alongDeriv v w') := by
  funext p
  rcases p with p | p
  · exact (mfderiv_comp_inl _ p).symm
  · exact (mfderiv_comp_inr _ p).symm

/-- The linearised equation of a disjoint union. -/
theorem linearisedEquation_sumElim (w : S → E) (w' : T → E) :
    linearisedEquation J (Sum.elim u v) (Sum.elim w w') =
      Sum.elim (linearisedEquation J u w) (linearisedEquation J v w') := by
  funext p
  rcases p with p | p <;>
    simp only [linearisedEquation, alongDeriv_sumElim, curveDeriv_sumElim, Sum.elim_inl,
      Sum.elim_inr]

/-- The normal operator of a disjoint union. -/
theorem normalOperator_sumElim (I : S → E →L[ℝ] E) (I' : T → E →L[ℝ] E) (r : ℝ) (w : S → E)
    (w' : T → E) : normalOperator J (Sum.elim u v) (Sum.elim I I') r (Sum.elim w w') =
      Sum.elim (normalOperator J u I r w) (normalOperator J v I' r w') := by
  have h : (fun q : S ⊕ T => Sum.elim I I' q (Sum.elim w w' q)) =
      Sum.elim (fun q => I q (w q)) fun q => I' q (w' q) := by
    funext q
    rcases q with q | q <;> rfl
  funext p
  rcases p with p | p <;>
    simp only [normalOperator, linearisedEquation_sumElim, h, Sum.elim_inl, Sum.elim_inr]

/-- Smooth fields along a disjoint union. -/
theorem isSmoothAlong_sumElim_iff {w : S → E} {w' : T → E} :
    IsSmoothAlong (Sum.elim u v) (Sum.elim w w') ↔ IsSmoothAlong u w ∧ IsSmoothAlong v w' := by
  refine ⟨fun h => ⟨h.comp ContMDiff.inl, h.comp ContMDiff.inr⟩, fun h => ?_⟩
  refine (h.1.sumElim h.2).congr fun p => ?_
  rcases p with p | p <;> rfl

variable {u v} in
/-- The rotations of the normal planes of a disjoint union. -/
theorem isNormalRotation_sumElim {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {I : S → E →L[ℝ] E} {I' : T → E →L[ℝ] E} (h : IsNormalRotation J u I)
    (h' : IsNormalRotation J v I') : IsNormalRotation J (Sum.elim u v) (Sum.elim I I') := by
  refine ⟨fun w hw => ?_, fun p => ?_⟩
  · rw [← Sum.elim_comp_inl_inr w, isSmoothAlong_sumElim_iff] at hw
    refine ((isSmoothAlong_sumElim_iff u v).2 ⟨h.1 _ hw.1, h'.1 _ hw.2⟩).congr fun p => ?_
    rcases p with p | p <;> rfl
  · rw [curveDeriv_sumElim]
    rcases p with p | p
    · exact h.2 p
    · exact h'.2 p

/-- The boundary points of a disjoint union. -/
theorem inl_mem_boundary_iff {p : S} :
    (Sum.inl p : S ⊕ T) ∈ (𝓡∂ 2).boundary (S ⊕ T) ↔ p ∈ (𝓡∂ 2).boundary S := by
  simp [ModelWithCorners.boundary_disjointUnion]

/-- The boundary points of a disjoint union. -/
theorem inr_mem_boundary_iff {p : T} :
    (Sum.inr p : S ⊕ T) ∈ (𝓡∂ 2).boundary (S ⊕ T) ↔ p ∈ (𝓡∂ 2).boundary T := by
  simp [ModelWithCorners.boundary_disjointUnion]

section Fields

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}
  {I : S → E →L[ℝ] E} {I' : T → E →L[ℝ] E}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The normal fields with boundary condition along a disjoint union. -/
theorem sumElim_mem_normalSections_iff {w : S → E} {w' : T → E} :
    Sum.elim w w' ∈ normalSections (Sum.elim u v) i (Sum.elim I I') ↔
      w ∈ normalSections u i I ∧ w' ∈ normalSections v i I' := by
  simp only [normalSections, mem_ofPred_eq, isSmoothAlong_sumElim_iff, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, inl_mem_boundary_iff, inr_mem_boundary_iff]
  tauto

/-- Smooth forms on a disjoint union. -/
theorem contMDiff_form_sumElim [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ T]
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {f' : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} :
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun a : TangentBundle (𝓡∂ 2) (S ⊕ T) =>
        (⟨Sum.elim u v a.1, Sum.elim f f' a.1 a.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ↔
      ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun a : TangentBundle (𝓡∂ 2) S =>
        (⟨u a.1, f a.1 a.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
      ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun a : TangentBundle (𝓡∂ 2) T =>
        (⟨v a.1, f' a.1 a.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
  have hl : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Sum.inl : S → S ⊕ T) := ContMDiff.inl
  have hr : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Sum.inr : T → S ⊕ T) := ContMDiff.inr
  refine ⟨fun h => ⟨(h.comp (hl.contMDiff_tangentMap le_rfl)).congr fun a => ?_,
    (h.comp (hr.contMDiff_tangentMap le_rfl)).congr fun a => ?_⟩, fun h => ?_⟩
  · show _ = (⟨u a.1, f a.1 (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Sum.inl : S → S ⊕ T) a.1 a.2)⟩ :
      TangentBundle 𝓘(ℝ, E) X)
    rw [mfderiv_sumInl (p := (Sum.inl a.1 : S ⊕ T))]
    rfl
  · show _ = (⟨v a.1, f' a.1 (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Sum.inr : T → S ⊕ T) a.1 a.2)⟩ :
      TangentBundle 𝓘(ℝ, E) X)
    rw [mfderiv_sumInr]
    rfl
  · rintro ⟨p | p, a⟩
    · have h1 := h.1.comp ((contMDiff_id.sumElim (contMDiff_const (c := p)) :
        ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Sum.elim id fun _ : T => p)).contMDiff_tangentMap le_rfl)
      refine (h1 _).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_range_inl.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        ⟨p, rfl⟩] with b hb
      obtain ⟨_, b⟩ := b
      obtain ⟨q, rfl⟩ := hb
      rw [Function.comp_apply, tangentMap_sumElim_id_const_inl]
      rfl
    · have h1 := h.2.comp (((contMDiff_const (c := p)).sumElim contMDiff_id :
        ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Sum.elim (fun _ : S => p) id)).contMDiff_tangentMap le_rfl)
      refine (h1 _).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_range_inr.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        ⟨p, rfl⟩] with b hb
      obtain ⟨_, b⟩ := b
      obtain ⟨q, rfl⟩ := hb
      rw [Function.comp_apply, tangentMap_sumElim_const_id_inr]
      rfl

/-- The right-hand sides of the normal equation along a disjoint union. -/
theorem sumElim_mem_normalForms_iff [BorderedRiemannSurface S] [BorderedRiemannSurface T]
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {f' : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} :
    Sum.elim f f' ∈ normalForms J (Sum.elim u v) (Sum.elim I I') ↔
      f ∈ normalForms J u I ∧ f' ∈ normalForms J v I' := by
  simp only [normalForms, mem_ofPred_eq, contMDiff_form_sumElim, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, eventually_nhdsSet_iff_forall, inl_mem_boundary_iff, inr_mem_boundary_iff,
    nhds_inl, nhds_inr, Filter.eventually_map]
  tauto

open FarTopology.InstantonClosed (BorderEquiv)
open FloerAnalysis.Orientation

/-- Pairs of fields are fields along the disjoint union. -/
def sumEquiv (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (u : S → X)
    (v : T → X) (I : S → E →L[ℝ] E) (I' : T → E →L[ℝ] E) (i : M → X) [BorderedRiemannSurface S]
    [BorderedRiemannSurface T] :
    BorderEquiv (normalSections u i I ×ˢ normalSections v i I')
      (normalForms J u I ×ˢ normalForms J v I') (prodForms (pointForms S E) (pointForms T E))
      (normalSections (Sum.elim u v) i (Sum.elim I I'))
      (normalForms J (Sum.elim u v) (Sum.elim I I')) (pointForms (S ⊕ T) E) where
  unknown := (LinearEquiv.sumArrowLequivProdArrow S T ℝ E).symm
  rhs := (LinearEquiv.sumArrowLequivProdArrow S T ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] E)).symm
  mem_unknown w := sumElim_mem_normalSections_iff u v
  mem_rhs f := sumElim_mem_normalForms_iff u v J
  mem_form q := by
    constructor
    · rintro ⟨p | p, a, h⟩
      · exact .inl ⟨_, ⟨p, a, rfl⟩, funext fun w => (congrFun h (Sum.elim w.1 w.2)).symm⟩
      · exact .inr ⟨_, ⟨p, a, rfl⟩, funext fun w => (congrFun h (Sum.elim w.1 w.2)).symm⟩
    · rintro (⟨_, ⟨p, a, rfl⟩, rfl⟩ | ⟨_, ⟨p, a, rfl⟩, rfl⟩)
      · exact ⟨.inl p, a, rfl⟩
      · exact ⟨.inr p, a, rfl⟩

/-- Maps of the boundaries of two surfaces give a map of the boundary of the disjoint union, and a
loop in this boundary lies in one of the two parts. -/
theorem exists_boundary_sumElim {Y : Type*} [TopologicalSpace Y] (f : C((𝓡∂ 2).boundary S, Y))
    (f' : C((𝓡∂ 2).boundary T, Y)) : ∃ g : C((𝓡∂ 2).boundary (S ⊕ T), Y),
      (∀ p : (𝓡∂ 2).boundary S, g ⟨.inl p, inl_mem_boundary_iff.2 p.2⟩ = f p) ∧
      (∀ p : (𝓡∂ 2).boundary T, g ⟨.inr p, inr_mem_boundary_iff.2 p.2⟩ = f' p) ∧
      ∀ γ : C(Circle, (𝓡∂ 2).boundary (S ⊕ T)), (∃ γ', g.comp γ = f.comp γ') ∨
        ∃ γ', g.comp γ = f'.comp γ' := by
  let g : (𝓡∂ 2).boundary (S ⊕ T) → Y
    | ⟨.inl p, h⟩ => f ⟨p, inl_mem_boundary_iff.1 h⟩
    | ⟨.inr p, h⟩ => f' ⟨p, inr_mem_boundary_iff.1 h⟩
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨p | p, h⟩
    · refine ((IsOpenEmbedding.inl.restrictPreimage ((𝓡∂ 2).boundary (S ⊕ T))).continuousAt_iff
        (x := (⟨p, h⟩ : Sum.inl ⁻¹' (𝓡∂ 2).boundary (S ⊕ T)))).1 ?_
      exact (f.continuous.comp (continuous_subtype_val.subtype_mk
        fun q => inl_mem_boundary_iff.1 q.2)).continuousAt
    · refine ((IsOpenEmbedding.inr.restrictPreimage ((𝓡∂ 2).boundary (S ⊕ T))).continuousAt_iff
        (x := (⟨p, h⟩ : Sum.inr ⁻¹' (𝓡∂ 2).boundary (S ⊕ T)))).1 ?_
      exact (f'.continuous.comp (continuous_subtype_val.subtype_mk
        fun q => inr_mem_boundary_iff.1 q.2)).continuousAt
  refine ⟨⟨g, hg⟩, fun p => rfl, fun p => rfl, fun γ => ?_⟩
  have hc : Continuous fun z => (γ z).1 := continuous_subtype_val.comp γ.continuous
  rcases Sum.isConnected_iff.1 (isConnected_range hc) with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · obtain ⟨p, hp⟩ :=
      range_subset_range_iff_exists_comp.1 (ht.subset.trans (image_subset_range _ _))
    have h1 (z : Circle) : Sum.inl (p z) ∈ (𝓡∂ 2).boundary (S ⊕ T) := by
      rw [← Function.comp_apply (f := Sum.inl), ← hp]
      exact (γ z).2
    rw [hp] at hc
    refine .inl ⟨⟨fun z => ⟨p z, inl_mem_boundary_iff.1 (h1 z)⟩,
      (IsEmbedding.inl.continuous_iff.2 hc).subtype_mk _⟩, ContinuousMap.ext fun z => ?_⟩
    exact congrArg g (Subtype.ext (congrFun hp z) : γ z = ⟨.inl (p z), h1 z⟩)
  · obtain ⟨p, hp⟩ :=
      range_subset_range_iff_exists_comp.1 (ht.subset.trans (image_subset_range _ _))
    have h1 (z : Circle) : Sum.inr (p z) ∈ (𝓡∂ 2).boundary (S ⊕ T) := by
      rw [← Function.comp_apply (f := Sum.inr), ← hp]
      exact (γ z).2
    rw [hp] at hc
    refine .inr ⟨⟨fun z => ⟨p z, inr_mem_boundary_iff.1 (h1 z)⟩,
      (IsEmbedding.inr.continuous_iff.2 hc).subtype_mk _⟩, ContinuousMap.ext fun z => ?_⟩
    exact congrArg g (Subtype.ext (congrFun hp z) : γ z = ⟨.inr (p z), h1 z⟩)

variable {u v J} in
/-- Adapted rotations of a disjoint union. -/
theorem isAdapted_sumElim {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
    {f' : C((𝓡∂ 2).boundary T, OrientedFrameBundle o)} (h : IsAdapted J u i I f)
    (h' : IsAdapted J v i I' f') {g : C((𝓡∂ 2).boundary (S ⊕ T), OrientedFrameBundle o)}
    (hg : ∀ p : (𝓡∂ 2).boundary S, g ⟨.inl p, inl_mem_boundary_iff.2 p.2⟩ = f p)
    (hg' : ∀ p : (𝓡∂ 2).boundary T, g ⟨.inr p, inr_mem_boundary_iff.2 p.2⟩ = f' p) :
    IsAdapted J (Sum.elim u v) i (Sum.elim I I') g := by
  obtain ⟨h1, h2, e, he, h3, h4⟩ := h
  obtain ⟨h1', h2', e', he', h3', h4'⟩ := h'
  refine ⟨?_, ?_, Sum.elim e e', (isSmoothAlong_sumElim_iff u v).2 ⟨he, he'⟩, ?_, ?_⟩
  · rintro (p | p) hp
    · refine h1 p (disjoint_left.2 fun q hq hb => disjoint_left.1 hp ?_
        (inl_mem_boundary_iff.2 hb))
      exact continuous_inl.image_connectedComponent_subset p (mem_image_of_mem _ hq)
    · refine h1' p (disjoint_left.2 fun q hq hb => disjoint_left.1 hp ?_
        (inr_mem_boundary_iff.2 hb))
      exact continuous_inr.image_connectedComponent_subset p (mem_image_of_mem _ hq)
  · rintro ⟨p | p, hp⟩
    · rw [hg ⟨p, inl_mem_boundary_iff.1 hp⟩]
      exact h2 ⟨p, _⟩
    · rw [hg' ⟨p, inr_mem_boundary_iff.1 hp⟩]
      exact h2' ⟨p, _⟩
  · rintro (p | p)
    · exact h3 p
    · exact h3' p
  · rintro ⟨p | p, hp⟩
    · rw [hg ⟨p, inl_mem_boundary_iff.1 hp⟩]
      exact h4 ⟨p, _⟩
    · rw [hg' ⟨p, inr_mem_boundary_iff.1 hp⟩]
      exact h4' ⟨p, _⟩

variable {u v J} in
/-- **Signs of disjoint unions of curves multiply.** -/
theorem HasSignFor.sumElim [BorderedRiemannSurface S] [BorderedRiemannSurface T]
    {closes : C(Circle, OrientedFrameBundle o) → Prop} {ε δ : ℤˣ} (hu : HasSignFor J i closes u ε)
    (hv : HasSignFor J i closes v δ) : HasSignFor J i closes (Sum.elim u v) (ε * δ) := by
  obtain ⟨h1, I, f, c, hI, hf, hfc, hA, hc, ht⟩ := hu
  obtain ⟨h1', I', f', c', hI', hf', hfc', hA', hc', ht'⟩ := hv
  obtain ⟨g, hg, hg', hγ⟩ := exists_boundary_sumElim f f'
  have H := transportSign_prod ht ht' ε.ne_zero δ.ne_zero rfl
  refine ⟨?_, Sum.elim I I', g,
    (sumEquiv J u v I I' i).push ((inlBorder c).append (inrBorder c')),
    isNormalRotation_sumElim hI hI', ?_, fun γ => ?_, ?_, ?_, ?_⟩
  · rw [curveDeriv_sumElim]
    rintro (p | p) a
    · exact h1 p a
    · exact h1' p a
  · rw [curveDeriv_sumElim]
    rintro ⟨p | p, hp⟩
    · rw [hg ⟨p, inl_mem_boundary_iff.1 hp⟩]
      exact hf ⟨p, _⟩
    · rw [hg' ⟨p, inr_mem_boundary_iff.1 hp⟩]
      exact hf' ⟨p, _⟩
  · rcases hγ γ with ⟨γ', h⟩ | ⟨γ', h⟩
    · exact h ▸ hfc γ'
    · exact h ▸ hfc' γ'
  · exact isAdapted_sumElim hA hA' hg hg'
  · obtain ⟨⟨A, hA0, -⟩, B, hB0⟩ := ht.1 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨⟨A', hA0', -⟩, B', hB0'⟩ := ht'.1 0 ⟨le_rfl, zero_le_one⟩
    rw [← hA0, ← hB0] at hc
    rw [← hA0', ← hB0'] at hc'
    have hp := isComplexFraming_prod (by funext p; simp) (by funext p; simp) hc hc'
    rw [Submodule.prod_coe, Submodule.prod_coe, hA0, hA0', hB0, hB0'] at hp
    refine (sumEquiv J u v I I' i).isComplexFraming_push
      (fun w _ => normalOperator_sumElim u v J I I' 1 w.1 w.2) (fun w => ?_) (fun w => ?_) hp
    · funext p
      rcases p with p | p <;> rfl
    · funext p
      rcases p with p | p <;> rfl
  · obtain ⟨-, B, hB⟩ := H.1 0 ⟨le_rfl, zero_le_one⟩
    have h := (sumEquiv J u v I I' i).transportSign_push
      (by rw [← hB]; exact fun _ h _ h' => B.sub_mem h h') (by rw [← hB]; exact B.zero_mem)
      (fun t w => normalOperator_sumElim u v J I I' t w.1 w.2) H
    have e : (sumEquiv J u v I I' i).push
        ((inlBorder ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩).append
          (inrBorder ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩)) =
        ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :=
      Border.mk_eq_mk rfl rfl (fun j : Fin 0 => j.elim0) (fun _ (j : Fin 0) => j.elim0)
        fun j : Fin 0 => j.elim0
    rwa [e] at h

end Fields

end BareCurves
