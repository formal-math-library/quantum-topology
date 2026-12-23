/-
The double of a compact oriented manifold with boundary, with the exchange of its two copies.
-/
import Canon.Lemmas.Bordism.GlueSmooth
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.SeamDiffeomorph
import Canon.Lemmas.Manifold.Orientation.SeamGluing
import Canon.Lemmas.Manifold.OverVectorSpace

/-!
# The double with its involution

A compact oriented three-manifold with boundary is a fundamental domain of a smooth involution of
a closed oriented three-manifold, its double: two copies are glued along the boundary by the
identity, and the involution exchanges them.

## Main result

* `BorderedFloer.Doubling.exists_involutive_double`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BorderedFloer.Doubling

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A map which on a collar is the half `s ≤ 0` of a two-sided collar is smooth at the end of the
collar, with bijective differential. -/
theorem contMDiffAt_of_bicollar {j : A → X} {c : EuclideanHalfSpace 1 × N → A} {β : ℝ × N → X}
    {y : N} (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ c (halfLineMk 0, y))
    (hβ : IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I ∞ β (0, y))
    (h : ∀ q, j (c q) = β (-halfLineCoord q.1, q.2)) :
    ContMDiffAt I I ∞ j (c (halfLineMk 0, y)) ∧
      Bijective (mfderiv I I j (c (halfLineMk 0, y))) := by
  have h0 : -halfLineCoord (halfLineMk 0) = 0 := by
    rw [halfLineCoord_mk_of_nonneg le_rfl, neg_zero]
  have hφ : ContMDiff ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J) ∞
      (fun q : EuclideanHalfSpace 1 × N => (-halfLineCoord q.1, q.2)) :=
    (contDiff_neg.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk
      contMDiff_snd
  have hjc : j ∘ c = β ∘ fun q : EuclideanHalfSpace 1 × N => (-halfLineCoord q.1, q.2) := funext h
  have hβ' : IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I ∞ β (-halfLineCoord (halfLineMk 0), y) := by
    rwa [h0]
  have hj : ContMDiffAt I I ∞ j (c (halfLineMk 0, y)) := by
    refine hc.contMDiffAt_of_comp ?_
    rw [hjc]
    exact ContMDiffAt.comp (halfLineMk 0, y) hβ'.contMDiffAt hφ.contMDiffAt
  refine ⟨hj, ?_⟩
  have hL : HasMFDerivAt ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J)
      (fun q : EuclideanHalfSpace 1 × N => (-halfLineCoord q.1, q.2)) (halfLineMk 0, y)
      ((-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prodMap
        (ContinuousLinearMap.id ℝ F)) :=
    ((hasMFDerivAt_halfLineCoord (halfLineMk 0)).neg.comp (halfLineMk 0, y)
      (hasMFDerivAt_fst (halfLineMk 0, y))).prodMk (hasMFDerivAt_snd (halfLineMk 0, y))
  have hproj : Bijective (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    ⟨fun v w hvw => by
      ext i
      rw [Subsingleton.elim i 0]
      exact hvw, fun t => ⟨EuclideanSpace.single 0 t, by simp⟩⟩
  have hLb : Bijective ((-(EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prodMap (ContinuousLinearMap.id ℝ F)) :=
    ((Equiv.neg ℝ).bijective.comp hproj).prodMap bijective_id
  have h₁ := (hj.mdifferentiableAt (by simp)).hasMFDerivAt.comp (halfLineMk 0, y)
    (hc.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := ((hβ'.mdifferentiableAt (by simp)).hasMFDerivAt.comp (halfLineMk 0, y)
    hL).congr_of_eventuallyEq (Filter.Eventually.of_forall h)
  have hcb : Bijective (mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, y)) :=
    (hc.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hβb : Bijective (mfderiv (𝓘(ℝ).prod J) I β (-halfLineCoord (halfLineMk 0), y)) :=
    (hβ'.mfderivToContinuousLinearEquiv (by simp)).bijective
  refine (Bijective.of_comp_iff (mfderiv I I j (c (halfLineMk 0, y))) hcb).1 ?_
  have h₃ : mfderiv I I j (c (halfLineMk 0, y)) ∘ mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, y) =
      mfderiv (𝓘(ℝ).prod J) I β (-halfLineCoord (halfLineMk 0), y) ∘
        (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).prodMap
          (ContinuousLinearMap.id ℝ F) :=
    funext fun v => DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) v
  rw [h₃]
  exact hβb.comp hLb

end Half

/-- **The double with its involution.**  A compact oriented three-manifold `Y` with boundary is
embedded in a closed oriented three-manifold `M` with a smooth involution `s` that reverses
orientation: `Y` and its image under `s` cover `M` and meet exactly in the boundary of `Y`, which
`s` fixes pointwise; the embedding is smooth and preserves orientation. -/
theorem exists_involutive_double (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    (o : Manifold.Orientation (𝓡∂ 3) Y) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (oM : Manifold.Orientation (𝓡 3) M) (s : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (j : Y → M),
      Involutive s ∧ oM.Reverses oM s ∧ Topology.IsEmbedding j ∧
      range j ∪ range (s ∘ j) = univ ∧
      (∀ a b, j a = s (j b) ↔ a = b ∧ (𝓡∂ 3).IsBoundaryPoint a) ∧
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j ∧ o.Preserves oM j := by
  -- the boundary with a collar
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary Y) :=
    BoundaryChart.boundaryChartedSpace 3 Y
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace 3 Y
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary Y) := BoundaryChart.isManifold_boundary 3 Y
  have : CompactSpace ((𝓡∂ 3).boundary Y) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := Y) (n := ∞) (by simp)).isCompact
  obtain ⟨oN, hoN⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs o
  obtain ⟨c, hc, hci, hc0, hcr⟩ := hoN.exists_collar_reverses (m := 2)
    (BoundaryChart.contMDiff_subtypeVal (n := 3) cs hcs)
  set a : (𝓡∂ 3).boundary Y → Y := Subtype.val
  have ha : range a = (𝓡∂ 3).boundary Y := Subtype.range_val
  have hae : Topology.IsClosedEmbedding a :=
    isClosedEmbedding_of_collar hc.contMDiff.continuous hci hc0
  have hzero : c '' {p | p.1.1 0 = 0} = range a := by
    ext y
    constructor
    · rintro ⟨⟨t, x⟩, ht, rfl⟩
      exact ⟨x, (hc0 x).symm.trans (congrArg c (eq_halfLineMk_zero_prod ht).symm)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(halfLineMk 0, x), halfLineCoord_mk_of_nonneg le_rfl, hc0 x⟩
  -- the glued space
  let ch : ChartedSpace (EuclideanHalfSpace 3) (GluedSpace a a) :=
    gluedChartedSpace hc hci hc hci hc0 hc0
  have : IsManifold (𝓡∂ 3) ∞ (GluedSpace a a) :=
    isManifold_gluedChartedSpace hc hci hc hci hc0 hc0
  have : T2Space (GluedSpace a a) := GluedSpace.t2Space hae hae
  have hl : ∀ w ∉ range a, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (GluedSpace.inl a a) w :=
    fun w hw => isLocalDiffeomorphAt_glue_inl hc hci hc hci hc0 hc0 hw
  have hr : ∀ w ∉ range a, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (GluedSpace.inr a a) w :=
    fun w hw => isLocalDiffeomorphAt_glue_inr hc hci hc hci hc0 hc0 hw
  have hb : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ (glueBicollar a a c c) p :=
    fun p => isLocalDiffeomorphAt_glueBicollar hc hci hc hci hc0 hc0 p
  -- the inclusions of the two copies, and the exchange of the copies
  have hcov : range (GluedSpace.inl a a) ∪ range (GluedSpace.inr a a) = univ :=
    eq_univ_of_forall fun x => by
      rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨w, rfl⟩
      · exact Or.inr ⟨w, rfl⟩
  have hil : Injective (GluedSpace.inl a a) := GluedSpace.inl_injective hae.injective hae.injective
  have hir : Injective (GluedSpace.inr a a) := GluedSpace.inr_injective hae.injective hae.injective
  have heq : ∀ x y, GluedSpace.inl a a x = GluedSpace.inr a a y ↔
      ∃ z, x = c (halfLineMk 0, z) ∧ y = c (halfLineMk 0, z) := fun x y => by
    simp only [hc0]
    exact GluedSpace.inl_eq_inr_iff hae.injective hae.injective
  have heq' : ∀ x y, GluedSpace.inr a a x = GluedSpace.inl a a y ↔
      ∃ z, x = c (halfLineMk 0, z) ∧ y = c (halfLineMk 0, z) := fun x y => by
    rw [eq_comm, heq]
    simp only [and_comm]
  let r : (ℝ × (𝓡∂ 3).boundary Y) ≃ₘ^∞⟮𝓘(ℝ).prod (𝓡 2), 𝓘(ℝ).prod (𝓡 2)⟯
      (ℝ × (𝓡∂ 3).boundary Y) :=
    (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.prodCongr
      (Diffeomorph.refl (𝓡 2) ((𝓡∂ 3).boundary Y) ∞)
  have hβ : (fun p : ℝ × (𝓡∂ 3).boundary Y => if p.1 ≤ 0
      then GluedSpace.inr a a (c (halfLineMk (-p.1), p.2))
      else GluedSpace.inl a a (c (halfLineMk p.1, p.2))) = glueBicollar a a c c ∘ r := by
    funext ⟨t, y⟩
    have hr : r (t, y) = (-t, y) := rfl
    rw [comp_apply, hr]
    by_cases ht : t ≤ 0
    · rw [glueBicollar_of_nonneg hc0 hc0 (neg_nonneg.2 ht)]
      exact if_pos ht
    · rw [glueBicollar_of_nonpos (neg_nonpos.2 (not_le.1 ht).le), neg_neg]
      exact if_neg ht
  have hbr : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ (glueBicollar a a c c ∘ r) p :=
    r.isLocalDiffeomorph_comp_diffeomorph_iff.2 hb
  have hl' := hl
  rw [← hzero] at hl'
  have hr' := hr
  rw [← hzero] at hr'
  obtain ⟨σ, hσl, hσr⟩ := exists_diffeomorph_of_seam ⟨hil, hir⟩ hcov heq hl' hr'
    (fun y => hb (0, y)) ⟨hir, hil⟩ ((union_comm _ _).trans hcov) heq' hr' hl'
    (fun y => by rw [hβ]; exact hbr (0, y))
  obtain ⟨oG, ⟨hol, hor⟩, -⟩ := Orientation.existsUnique_of_seamGluing o (-o) oN hc hci hcr hc hci
    hcr hil hir hcov heq hl' hr' fun y => hb (0, y)
  have hσo : oG.Reverses oG σ :=
    Orientation.preserves_of_seam σ.isLocalDiffeomorph hσl hσr hcov
      (fun y => (heq _ _).2 ⟨y, rfl, rfl⟩) hci
      (fun x hx => ⟨hl' x hx, hol x hx⟩) (fun x hx => ⟨hr' x hx, hor x hx⟩) (fun y => hb (0, y))
      (fun x hx => Orientation.neg_neg o ▸ (hor x hx).neg) (fun x hx => (hol x hx).neg)
  -- the first inclusion is smooth and preserves orientation, also along the seam
  have hseam : ∀ y, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (GluedSpace.inl a a) (a y) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (GluedSpace.inl a a) (a y)) := fun y => by
    rw [← hc0 y]
    refine contMDiffAt_of_bicollar (hc _) (hb (0, y)) fun q => ?_
    rw [glueBicollar_of_nonpos (neg_nonpos.2 (halfLineCoord_nonneg q.1)), _root_.neg_neg,
      halfLineMk_coord]
  have hinl : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (GluedSpace.inl a a) := fun w => by
    by_cases hw : w ∈ range a
    · obtain ⟨y, rfl⟩ := hw
      exact (hseam y).1
    · exact (hl w hw).contMDiffAt
  have hinlo : o.Preserves oG (GluedSpace.inl a a) := fun w => by
    refine Orientation.preservesAt_of_mem_closure ((hinl w).of_le (by simp)) ?_ ?_
    · by_cases hw : w ∈ range a
      · obtain ⟨y, rfl⟩ := hw
        exact (hseam y).2
      · exact ((hl w hw).mfderivToContinuousLinearEquiv (by simp)).bijective
    · refine closure_mono (fun x hx => hol x ?_) ((𝓡∂ 3).dense_interior w)
      rw [hzero, ha]
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
  -- there is no boundary
  have hbl : BoundarylessManifold (𝓡∂ 3) (GluedSpace a a) := ⟨fun x => by
    have hs : ∀ w, (𝓡∂ 3).IsInteriorPoint (GluedSpace.inl a a w) := fun w => by
      by_cases hw : w ∈ range a
      · obtain ⟨y, rfl⟩ := hw
        have h0 : GluedSpace.inl a a (a y) = glueBicollar a a c c (0, y) := by
          rw [glueBicollar_of_nonpos le_rfl, neg_zero, hc0]
        rw [h0]
        exact ((hb (0, y)).isInteriorPoint_iff (by simp)).1
          (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ).prod (𝓡 2)))
      · refine ((hl w hw).isInteriorPoint_iff (by simp)).1 ?_
        rw [ha] at hw
        exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 hw
    rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact hs w
    · rw [← hσl w]
      exact ((σ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (hs w)⟩
  -- the model without boundary
  let Φ : GluedSpace a a ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ OverVectorSpace (𝓡∂ 3) (GluedSpace a a) :=
    OverVectorSpace.diffeomorph (𝓡∂ 3) (GluedSpace a a) ∞
  have hΦ : oG.Preserves (OverVectorSpace.orientation oG) Φ := OverVectorSpace.preserves_equiv oG
  have hinv : ∀ x, σ (σ x) = x := fun x => by
    rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hσl, hσr]
    · rw [hσr, hσl]
  have hsj : ∀ w, ((Φ.symm.trans σ).trans Φ) (Φ (GluedSpace.inl a a w)) =
      Φ (GluedSpace.inr a a w) := fun w => by
    rw [← hσl w]
    exact congrArg (fun x => Φ (σ x)) (Φ.symm_apply_apply _)
  refine ⟨OverVectorSpace (𝓡∂ 3) (GluedSpace a a), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, OverVectorSpace.orientation oG, (Φ.symm.trans σ).trans Φ,
    Φ ∘ GluedSpace.inl a a, fun x => ?_, ?_, ?_, ?_, fun x y => ?_, ?_, ?_⟩
  · show Φ (σ (Φ.symm (Φ (σ (Φ.symm x))))) = x
    rw [Φ.symm_apply_apply, hinv, Φ.apply_symm_apply]
  · exact fun x => ((Orientation.preserves_neg_neg_iff.2 hΦ) _).comp
      (f := Φ.symm.trans σ) ((hσo _).comp (f := Φ.symm) (hΦ.diffeomorph_symm x)
        (σ.mdifferentiable (by simp) _) (Φ.symm.mdifferentiable (by simp) x))
      (Φ.mdifferentiable (by simp) _) ((Φ.symm.trans σ).mdifferentiable (by simp) x)
  · exact Φ.toHomeomorph.isEmbedding.comp (GluedSpace.isClosedEmbedding_inl hae hae).isEmbedding
  · rw [show (Φ.symm.trans σ).trans Φ ∘ Φ ∘ GluedSpace.inl a a = Φ ∘ GluedSpace.inr a a from
      funext hsj, range_comp, range_comp, ← image_union, hcov, image_univ]
    exact Φ.surjective.range_eq
  · rw [comp_apply, comp_apply, hsj]
    refine Φ.injective.eq_iff.trans ((heq x y).trans ⟨?_, ?_⟩)
    · rintro ⟨z, rfl, rfl⟩
      rw [hc0]
      exact ⟨rfl, z.2⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨⟨x, hx⟩, (hc0 ⟨x, hx⟩).symm, (hc0 ⟨x, hx⟩).symm⟩
  · exact Φ.contMDiff.comp hinl
  · exact fun w => (hΦ _).comp (hinlo w) (Φ.mdifferentiable (by simp) _)
      (hinl.mdifferentiable (by simp) w)

end BorderedFloer.Doubling

end
