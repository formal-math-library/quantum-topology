/-
The pointed diagram on the model of a stabilised surface.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# The model of a stabilised diagram

A pointed diagram and a coordinate at a point, whose disc of radius four avoids the circles and
the basepoints, give a pointed diagram on the sewn surface: the old circles, and the two
coordinate circles of the torus as the last circle of each family.

## Main definitions

* `FloerAnalysis.Stab.modelDiagram`: the stabilised diagram.

## Main results

* `FloerAnalysis.Stab.velocity_oldMap_comp`, `FloerAnalysis.Stab.velocity_newMap_comp`: the
  velocities of circles are unchanged.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

/-- The circle `Im = 0` of the torus. -/
def torusLower (t : Circle) : AngleTorus := AngleTorus.mk t 1

/-- The circle `Re = 0` of the torus. -/
def torusUpper (t : Circle) : AngleTorus := AngleTorus.mk 1 t

/-- The circle without one point is connected. -/
theorem isPreconnected_compl_one : IsPreconnected ({1}ᶜ : Set Circle) := by
  have h : ({1}ᶜ : Set Circle) = Circle.exp '' Ioo 0 (2 * Real.pi) := by
    ext u
    constructor
    · intro hu
      obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioc (-Real.pi) Real.pi, Circle.exp θ = u :=
        ⟨_, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Circle.exp_arg u⟩
      have hne : θ ≠ 0 := fun h => hu (by simp [h])
      rcases hne.lt_or_gt with h | h
      · exact ⟨θ + 2 * Real.pi, ⟨by linarith [hθ.1], by linarith⟩, by simp [Circle.exp_add]⟩
      · exact ⟨θ, ⟨h, by linarith [hθ.2, Real.pi_pos]⟩, rfl⟩
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩ he
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 he
      have : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have h2 : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
  rw [h]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

/-- A torus without one coordinate circle is connected. -/
theorem isPreconnected_compl_torusLower :
    IsPreconnected (range torusLower)ᶜ ∧ IsPreconnected (range torusUpper)ᶜ := by
  constructor
  · have h : (range torusLower)ᶜ =
        (fun q : Circle × Circle => AngleTorus.mk q.1 q.2) '' (univ ×ˢ {1}ᶜ) := by
      refine Set.ext fun q => ⟨fun h => ⟨(q.1, q.2),
        ⟨mem_univ _, fun h2 => h ⟨q.1, Prod.ext rfl h2.symm⟩⟩, rfl⟩, ?_⟩
      rintro ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩ ⟨t, ht⟩
      exact hv (congrArg Prod.snd ht).symm
    rw [h]
    exact (isPreconnected_univ.prod isPreconnected_compl_one).image _
      (AngleTorus.continuous_mk continuous_fst continuous_snd).continuousOn
  · have h : (range torusUpper)ᶜ =
        (fun q : Circle × Circle => AngleTorus.mk q.1 q.2) '' ({1}ᶜ ×ˢ univ) := by
      refine Set.ext fun q => ⟨fun h => ⟨(q.1, q.2),
        ⟨fun h2 => h ⟨q.2, Prod.ext h2.symm rfl⟩, mem_univ _⟩, rfl⟩, ?_⟩
      rintro ⟨⟨u, v⟩, ⟨hu, -⟩, rfl⟩ ⟨t, ht⟩
      exact hu (congrArg Prod.fst ht).symm
    rw [h]
    exact (isPreconnected_compl_one.prod isPreconnected_univ).image _
      (AngleTorus.continuous_mk continuous_fst continuous_snd).continuousOn

/-- The coordinate circles of the torus avoid the chart at the puncture. -/
theorem disjoint_torusCoord_source :
    Disjoint (torusCoordinates.coord 0).source (range torusLower) ∧
      Disjoint (torusCoordinates.coord 0).source (range torusUpper) :=
  ⟨Set.disjoint_right.2 (forall_mem_range.2 fun t => (mk_notMem_torusCoord_source t).1),
    Set.disjoint_right.2 (forall_mem_range.2 fun t => (mk_notMem_torusCoord_source t).2)⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- A circle of the old piece has the same velocity in the model. -/
theorem velocity_oldMap_comp {a : Circle → X} (ha : ∀ t, a t ∈ (oldMap c).source) (s : Circle) :
    velocity (oldMap c ∘ a) s = velocity a s := by
  simp only [velocity, Function.comp_apply, chartAt_oldMap c (ha s),
    OpenPartialHomeomorph.coe_trans]
  simp only [(oldMap c).left_inv (ha _)]

/-- A circle of the torus off the chart at the puncture has the same velocity in the model. -/
theorem velocity_newMap_comp (hc : (c.coord 0).target = ball 0 4) {a : Circle → AngleTorus}
    (ha : ∀ t, a t ∉ (torusCoordinates.coord 0).source) (s : Circle) :
    velocity (newMap c ∘ a) s = velocity a s := by
  have hs : ∀ t, a t ∈ (newMap c).source := fun t => by
    rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates (ha t)
  simp only [velocity, Function.comp_apply, chartAt_newMap c hc (ha s),
    OpenPartialHomeomorph.coe_trans]
  simp only [(newMap c).left_inv (hs _)]

/-- A map holomorphic on a set is smooth there over the reals. -/
theorem contMDiffOn_real {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] {f : Y → Z} {s : Set Y}
    (h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f s) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s :=
  fun x hx => ⟨(h x hx).1, ((h x hx).2.restrict_scalars ℝ).of_le le_top⟩

/-- The composite of a smooth circle of nonzero velocity with a piece is a smoothly embedded
circle, when it has the same velocity. -/
theorem isSmoothEmbedding_comp_piece {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]
    (e : OpenPartialHomeomorph Y Z) (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    {a : Circle → Y} (ha : ∀ t, a t ∈ e.source) (hinj : Function.Injective a)
    (hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a (Circle.exp θ))
    (hv : ∀ s, velocity (e ∘ a) s ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e ∘ a) := by
  have := SmoothEmbedding.isManifold_real Y
  have := SmoothEmbedding.isManifold_real Z
  refine SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun s t h => hinj (e.injOn (ha s) (ha t) h)) ?_ hv
  exact (contMDiffOn_real he).comp_contMDiff hs fun θ => ha _

variable (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1)
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

/-- A family of circles of the model: the old circles, and one circle of the torus last. -/
def modelCircles (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus) :
    Fin (D.d + 1) → Circle → ModelSurface c :=
  Fin.snoc (fun i => oldMap c ∘ γ i) (newMap c ∘ δ)

/-- The circles of a family of the model cover the images of the old ones and of the new one. -/
theorem iUnion_range_modelCircles (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus) :
    ⋃ i, range (modelCircles D c γ δ i) =
      oldMap c '' (⋃ i, range (γ i)) ∪ newMap c '' range δ := by
  rw [image_iUnion]
  ext q
  simp only [mem_iUnion, mem_union, Fin.exists_fin_succ', modelCircles, Fin.snoc_castSucc,
    Fin.snoc_last, range_comp]

include hdis in
/-- The old circles and basepoints avoid the coordinate disc. -/
theorem notMem_coord_source :
    (∀ i t, D.lower i t ∉ (c.coord 0).source) ∧ (∀ i t, D.upper i t ∉ (c.coord 0).source) ∧
      ∀ m, D.w m ∉ (c.coord 0).source := by
  refine ⟨fun i t h => ?_, fun i t h => ?_, fun m h => ?_⟩ <;>
    refine Set.disjoint_left.1 hdis h ?_
  · exact Or.inl (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
  · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩))
  · exact Or.inr ⟨m, rfl⟩

variable {D c}

include hc in
/-- A family of the model consists of smoothly embedded circles. -/
theorem isSmoothEmbedding_modelCircles {γ : Fin D.d → Circle → D.Surface}
    (hγ : ∀ i t, γ i t ∈ (oldMap c).source)
    (hs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) {δ : Circle → AngleTorus}
    (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source) (hδi : Function.Injective δ)
    (hδs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => δ (Circle.exp θ))
    (hδv : ∀ s, velocity δ s ≠ 0) (i : Fin (D.d + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (modelCircles D c γ δ i) := by
  have := SmoothEmbedding.isManifold_real D.Surface
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [modelCircles, Fin.snoc_last]
    refine isSmoothEmbedding_comp_piece _ (contMDiffOn_newMap c).1 (fun t => ?_) hδi hδs
      fun s => by rw [velocity_newMap_comp c hc hδ]; exact hδv s
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (hδ t)
  · have h := SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := (id : D.Surface → D.Surface)) Topology.IsEmbedding.id contMDiff_id
      (fun x => by rw [mfderiv_id]; exact Function.injective_id) (α := γ i) (fun _ => rfl) (hs i)
    rw [modelCircles, Fin.snoc_castSucc]
    exact isSmoothEmbedding_comp_piece _ (contMDiffOn_oldMap c).1 (hγ i)
      (hs i).isEmbedding.injective h.1
      fun s => by rw [velocity_oldMap_comp c (hγ i)]; exact h.2 s

include hc in
/-- Distinct circles of a family of the model are disjoint. -/
theorem disjoint_modelCircles {γ : Fin D.d → Circle → D.Surface}
    (hγ : ∀ i t, γ i t ∈ (oldMap c).source)
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {δ : Circle → AngleTorus}
    (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source) :
    Pairwise fun i j =>
      Disjoint (range (modelCircles D c γ δ i)) (range (modelCircles D c γ δ j)) := by
  have hmix : ∀ i, Disjoint (range (oldMap c ∘ γ i)) (range (newMap c ∘ δ)) := fun i => by
    rw [range_comp (newMap c) δ]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩
    exact oldMap_notMem_newMap_image c (hγ i t)
      (Set.disjoint_right.2 (forall_mem_range.2 hδ)) hc
  intro i
  refine Fin.lastCases (fun j hne => ?_) (fun i j hne => ?_) i
  · induction j using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast j => simpa [modelCircles] using (hmix j).symm
  · induction j using Fin.lastCases with
    | last => simpa [modelCircles] using hmix i
    | cast j =>
      simp only [modelCircles, Fin.snoc_castSucc]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact Set.disjoint_left.1 (hd fun h => hne (congrArg Fin.castSucc h)) ⟨s, rfl⟩
        ⟨t, (oldMap c).injOn (hγ j t) (hγ i s) ht⟩

include hc in
/-- Two families of the model cross when the old ones and the new circles do. -/
theorem crosses_modelCircles {γ γ' : Fin D.d → Circle → D.Surface}
    (hγ : ∀ i t, γ i t ∉ (c.coord 0).source) (hγ' : ∀ i t, γ' i t ∉ (c.coord 0).source)
    (hcross : ∀ i j s t, γ i s = γ' j t →
      ((starRingEnd ℂ) (velocity (γ i) s) * velocity (γ' j) t).im ≠ 0)
    {δ δ' : Circle → AngleTorus}
    (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source)
    (hδ' : ∀ t, δ' t ∉ (torusCoordinates.coord 0).source)
    (ht : ∀ s t, δ s = δ' t → ((starRingEnd ℂ) (velocity δ s) * velocity δ' t).im ≠ 0)
    (i j : Fin (D.d + 1)) (s t : Circle)
    (h : modelCircles D c γ δ i s = modelCircles D c γ' δ' j t) :
    ((starRingEnd ℂ) (velocity (modelCircles D c γ δ i) s) *
      velocity (modelCircles D c γ' δ' j) t).im ≠ 0 := by
  have hlo : ∀ i t, γ i t ∈ (oldMap c).source := fun i t => by
    rw [oldMap_source]; exact notMem_small_disc c (hγ i t)
  have huo : ∀ i t, γ' i t ∈ (oldMap c).source := fun i t => by
    rw [oldMap_source]; exact notMem_small_disc c (hγ' i t)
  have hδT : Disjoint (torusCoordinates.coord 0).source (range δ) :=
    Set.disjoint_right.2 (forall_mem_range.2 hδ)
  have hδT' : Disjoint (torusCoordinates.coord 0).source (range δ') :=
    Set.disjoint_right.2 (forall_mem_range.2 hδ')
  revert h
  refine Fin.lastCases ?_ (fun i => ?_) i
  · induction j using Fin.lastCases with
    | last =>
      simp only [modelCircles, Fin.snoc_last, Function.comp_apply]
      intro h
      rw [velocity_newMap_comp c hc hδ, velocity_newMap_comp c hc hδ']
      exact ht s t ((newMap c).injOn
        (by rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates (hδ s))
        (by rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates (hδ' t)) h)
    | cast j =>
      simp only [modelCircles, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply]
      exact fun h => absurd ⟨_, ⟨s, rfl⟩, h⟩ (oldMap_notMem_newMap_image c (huo j t) hδT hc)
  · induction j using Fin.lastCases with
    | last =>
      simp only [modelCircles, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply]
      exact fun h =>
        absurd ⟨_, ⟨t, rfl⟩, h.symm⟩ (oldMap_notMem_newMap_image c (hlo i s) hδT' hc)
    | cast j =>
      simp only [modelCircles, Fin.snoc_castSucc, Function.comp_apply]
      intro h
      rw [velocity_oldMap_comp c (hlo i), velocity_oldMap_comp c (huo j)]
      exact hcross i j s t ((oldMap c).injOn (hlo i s) (huo j t) h)

include hc hdis in
/-- The circles of the model cross transversally when the new circles do. -/
theorem transverse_modelCircles {δ δ' : Circle → AngleTorus}
    (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source)
    (hδ' : ∀ t, δ' t ∉ (torusCoordinates.coord 0).source)
    (ht : ∀ s t, δ s = δ' t → ((starRingEnd ℂ) (velocity δ s) * velocity δ' t).im ≠ 0)
    (i j : Fin (D.d + 1)) (s t : Circle)
    (h : modelCircles D c D.lower δ i s = modelCircles D c D.upper δ' j t) :
    ((starRingEnd ℂ) (velocity (modelCircles D c D.lower δ i) s) *
      velocity (modelCircles D c D.upper δ' j) t).im ≠ 0 :=
  crosses_modelCircles hc (notMem_coord_source D c hdis).1 (notMem_coord_source D c hdis).2.1
    D.transverse hδ hδ' ht i j s t h

include hdis in
/-- The basepoints of the model are different. -/
theorem injective_oldMap_w : Function.Injective (oldMap c ∘ D.w) := fun m m' h => by
  have hw : ∀ m, D.w m ∈ (oldMap c).source := fun m => by
    rw [oldMap_source]; exact notMem_small_disc c ((notMem_coord_source D c hdis).2.2 m)
  exact D.w_injective ((oldMap c).injOn (hw m) (hw m') h)

include hc hdis in
/-- The basepoints of the model lie on no circle of it. -/
theorem oldMap_w_notMem_modelCircles {δ δ' : Circle → AngleTorus}
    (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source)
    (hδ' : ∀ t, δ' t ∉ (torusCoordinates.coord 0).source) (m : Fin D.k) :
    oldMap c (D.w m) ∉ (⋃ i, range (modelCircles D c D.lower δ i)) ∪
      ⋃ i, range (modelCircles D c D.upper δ' i) := by
  obtain ⟨hl, hu, hw⟩ := notMem_coord_source D c hdis
  have hws : D.w m ∈ (oldMap c).source := by
    rw [oldMap_source]; exact notMem_small_disc c (hw m)
  rw [iUnion_range_modelCircles, iUnion_range_modelCircles]
  rintro ((⟨x, hx, he⟩ | h) | ⟨x, hx, he⟩ | h)
  · refine D.w_notMem m (Or.inl ((oldMap c).injOn ?_ hws he ▸ hx))
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [oldMap_source]; exact notMem_small_disc c (hl i t)
  · exact oldMap_notMem_newMap_image c hws (Set.disjoint_right.2 (forall_mem_range.2 hδ)) hc h
  · refine D.w_notMem m (Or.inr ((oldMap c).injOn ?_ hws he ▸ hx))
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [oldMap_source]; exact notMem_small_disc c (hu i t)
  · exact oldMap_notMem_newMap_image c hws (Set.disjoint_right.2 (forall_mem_range.2 hδ')) hc h

variable (D c)

/-- **The model of the stabilised diagram.** -/
def modelDiagram : PointedDiagram where
  genus := D.genus + 1
  k := D.k
  d := D.d + 1
  d_add_one := by have := D.d_add_one; omega
  d_pos := Nat.succ_pos _
  Surface := ModelSurface c
  topology := inferInstance
  chartedSpace := inferInstance
  riemannSurface := inferInstance
  nonemptySurface := inferInstance
  isOfType := isOfType_modelSurface c D.isOfType
  lower := modelCircles D c D.lower torusLower
  upper := modelCircles D c D.upper torusUpper
  w := oldMap c ∘ D.w
  lower_isSmoothEmbedding := isSmoothEmbedding_modelCircles hc
    (fun i t => by
      rw [oldMap_source]; exact notMem_small_disc c ((notMem_coord_source D c hdis).1 i t))
    D.lower_isSmoothEmbedding (fun t => (mk_notMem_torusCoord_source t).1)
    (fun _ _ h => congrArg Prod.fst h) (AngleTorus.contMDiff_fst 1)
    fun s => by
      rw [show velocity torusLower s = 1 from AngleTorus.deriv_chartAt_fst 1 s]
      exact one_ne_zero
  upper_isSmoothEmbedding := isSmoothEmbedding_modelCircles hc
    (fun i t => by
      rw [oldMap_source]; exact notMem_small_disc c ((notMem_coord_source D c hdis).2.1 i t))
    D.upper_isSmoothEmbedding (fun t => (mk_notMem_torusCoord_source t).2)
    (fun _ _ h => congrArg Prod.snd h) (AngleTorus.contMDiff_snd 1)
    fun s => by
      rw [show velocity torusUpper s = Complex.I from AngleTorus.deriv_chartAt_snd 1 s]
      exact Complex.I_ne_zero
  lower_disjoint := disjoint_modelCircles hc
    (fun i t => by
      rw [oldMap_source]; exact notMem_small_disc c ((notMem_coord_source D c hdis).1 i t))
    D.lower_disjoint fun t => (mk_notMem_torusCoord_source t).1
  upper_disjoint := disjoint_modelCircles hc
    (fun i t => by
      rw [oldMap_source]; exact notMem_small_disc c ((notMem_coord_source D c hdis).2.1 i t))
    D.upper_disjoint fun t => (mk_notMem_torusCoord_source t).2
  transverse := transverse_modelCircles hc hdis (fun t => (mk_notMem_torusCoord_source t).1)
    (fun t => (mk_notMem_torusCoord_source t).2) fun s t _ => by
      rw [show velocity torusLower s = 1 from AngleTorus.deriv_chartAt_fst 1 s,
        show velocity torusUpper t = Complex.I from AngleTorus.deriv_chartAt_snd 1 t]
      simp
  w_injective := injective_oldMap_w hdis
  w_notMem := oldMap_w_notMem_modelCircles hc hdis (fun t => (mk_notMem_torusCoord_source t).1)
    fun t => (mk_notMem_torusCoord_source t).2
  lower_component p hp := by
    rw [iUnion_range_modelCircles] at hp ⊢
    exact existsUnique_mem_component c hc
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1)
      (hdis.mono_right fun x hx => Or.inl (Or.inl hx)) (notMem_coord_source D c hdis).2.2
      (isCompact_range (AngleTorus.continuous_mk continuous_id continuous_const)).isClosed
      disjoint_torusCoord_source.1 isPreconnected_compl_torusLower.1 D.lower_component hp
  upper_component p hp := by
    rw [iUnion_range_modelCircles] at hp ⊢
    exact existsUnique_mem_component c hc
      (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)
      (hdis.mono_right fun x hx => Or.inl (Or.inr hx)) (notMem_coord_source D c hdis).2.2
      (isCompact_range (AngleTorus.continuous_mk continuous_const continuous_id)).isClosed
      disjoint_torusCoord_source.2 isPreconnected_compl_torusLower.2 D.upper_component hp

end FloerAnalysis.Stab
