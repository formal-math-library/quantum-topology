/-
Disjoint unions of defect surfaces.
-/
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Triangulation.FundamentalClassMap

/-!
# Disjoint unions of defect surfaces exist

The disjoint union of two triangulations carries the disjoint union of two complexes, with the
vertices of the first doubled and those of the second doubled and increased by one.

## Main results

* `DefectTQFT.RTDefect.exists_isSum`: any two defect surfaces have a disjoint union.
-/

open scoped Manifold ContDiff
open Finset AbstractSimplicialComplex

noncomputable section

universe u

namespace DefectTQFT.RTDefect

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X Y : Type} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I 1 X] [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
  {T₁ : TriangulationB X} {T₂ : TriangulationB Y}

/-- Extension by zero to the last coordinates. -/
def extendFirst (m n : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin (m + n) → ℝ) :=
  ContinuousLinearMap.pi (Fin.addCases (motive := fun _ => (Fin m → ℝ) →L[ℝ] ℝ)
    (fun i => ContinuousLinearMap.proj i) fun _ => 0)

theorem extendFirst_apply (m n : ℕ) (x : Fin m → ℝ) : extendFirst m n x = Fin.append x 0 := by
  funext k
  induction k using Fin.addCases with
  | left i => simp [extendFirst]
  | right j => simp [extendFirst]

/-- Extension by zero to the first coordinates. -/
def extendLast (m n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (m + n) → ℝ) :=
  ContinuousLinearMap.pi (Fin.addCases (motive := fun _ => (Fin n → ℝ) →L[ℝ] ℝ)
    (fun _ => 0) fun j => ContinuousLinearMap.proj j)

theorem extendLast_apply (m n : ℕ) (x : Fin n → ℝ) : extendLast m n x = Fin.append 0 x := by
  funext k
  induction k using Fin.addCases with
  | left i => simp [extendLast]
  | right j => simp [extendLast]

/-- The part of a `C¹` triangulation of a disjoint union over one summand. -/
theorem isOfClass_part {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I 1 Z] {m N : ℕ}
    {inc : M → Z} (hinc : ContMDiff I I 1 inc)
    (ret : Z → M) (hret : ContMDiff I I 1 ret) (hri : ∀ x, ret (inc x) = x)
    (σ : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)) (π : (Fin N → ℝ) →L[ℝ] (Fin m → ℝ))
    (hπσ : ∀ x, π (σ x) = x)
    {s : Finset (Fin m)} {e : Fin m ↪ Fin N}
    (hσ : ∀ x ∈ closedFace s, σ x ∈ closedFace (s.map e))
    (hπ : ∀ z ∈ closedFace (s.map e), π z ∈ closedFace s ∧ σ (π z) = z)
    (htan : ∀ v : Fin N → ℝ, (∀ i, i ∉ s.map e → v i = 0) → ∑ i, v i = 0 →
      σ (π v) = v ∧ (∀ i, i ∉ s → π v i = 0) ∧ ∑ i, π v i = 0)
    {g : (Fin m → ℝ) → M} (hg : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I 1 g (closedFace s))
    (hinj : ∀ y ∈ closedFace s, ∀ L,
      HasMFDerivWithinAt 𝓘(ℝ, Fin m → ℝ) I g (closedFace s) y L →
      ∀ v : Fin m → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0) :
    ContMDiffOn 𝓘(ℝ, Fin N → ℝ) I 1 (inc ∘ g ∘ π) (closedFace (s.map e)) ∧
      ∀ y ∈ closedFace (s.map e), ∀ L,
        HasMFDerivWithinAt 𝓘(ℝ, Fin N → ℝ) I (inc ∘ g ∘ π) (closedFace (s.map e)) y L →
        ∀ v : Fin N → ℝ, (∀ i, i ∉ s.map e → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 := by
  refine ⟨hinc.comp_contMDiffOn (hg.comp π.contMDiff.contMDiffOn fun z hz => (hπ z hz).1),
    fun y hy L hL v hv hsum hLv => ?_⟩
  obtain ⟨hσv, hv', hsum'⟩ := htan v hv hsum
  have hσd : HasMFDerivWithinAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin N → ℝ) σ (closedFace s) (π y) σ :=
    σ.hasMFDerivWithinAt
  have hy' : σ (π y) = y := (hπ y hy).2
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, Fin m → ℝ) I ((inc ∘ g ∘ π) ∘ σ) (closedFace s) (π y)
      (L.comp σ) := by
    refine HasMFDerivWithinAt.comp (u := closedFace (s.map e)) (π y) ?_ hσd fun x hx => hσ x hx
    rw [hy']
    exact hL
  have hr : MDifferentiableAt I I ret (((inc ∘ g ∘ π) ∘ σ) (π y)) :=
    (hret _).mdifferentiableAt one_ne_zero
  have h2 := HasMFDerivWithinAt.comp (u := Set.univ) (π y) hr.hasMFDerivAt.hasMFDerivWithinAt h1
    fun _ _ => Set.mem_univ _
  have heq : (ret ∘ (inc ∘ g ∘ π) ∘ σ) = g := funext fun x => by simp [hri, hπσ]
  have h3 : HasMFDerivWithinAt 𝓘(ℝ, Fin m → ℝ) I g (closedFace s) (π y)
      ((mfderiv I I ret (((inc ∘ g ∘ π) ∘ σ) (π y))).comp (L.comp σ)) :=
    h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (congrFun heq x).symm)
      (congrFun heq _).symm
  have h4 := hinj (π y) (hπ y hy).1 _ h3 (π v) hv' hsum' (by
    exact (congrArg (mfderiv I I ret (((inc ∘ g ∘ π) ∘ σ) (π y)))
      ((congrArg L hσv).trans hLv)).trans (map_zero _))
  rw [← hσv, h4, map_zero]

/-- A positive ordering of the first triangulation is one of the disjoint union. -/
theorem isPositiveOrdering_sum_inl [T2Space X] [T2Space Y] {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation I Y} {d : ℕ}
    {a : Fin (d + 1) → Fin T₁.numVertices} (h : T₁.IsPositiveOrdering o a) :
    (T₁.sum T₂).IsPositiveOrdering (o.sum o') (fun i => Fin.castAdd T₂.numVertices (a i)) := by
  obtain ⟨ha, hs, F, hF, hFp⟩ := h
  refine ⟨(Fin.castAdd_injective _ _).comp ha, Or.inl ⟨_, hs, ?_⟩, Sum.inl ∘ F, fun t => ?_,
    fun t => (Manifold.Orientation.preservesAt_inl_comp_iff o o' _ F t).2 (hFp t)⟩
  · exact (Finset.map_eq_image _ _).trans Finset.image_image
  · have hx : F t = T₁.toHomeomorph _ := hF t
    refine (congrArg Sum.inl hx).trans ((T₁.sum_toHomeomorph_inl T₂ _).symm.trans
      (congrArg (T₁.sum T₂).toHomeomorph (Subtype.ext ?_)))
    exact (TriangulationB.coe_stdSimplex_map_castAdd a _ (fun _ => rfl)
      (TriangulationB.barycentric t)).symm

/-- A positive ordering of the second triangulation is one of the disjoint union. -/
theorem isPositiveOrdering_sum_inr [T2Space X] [T2Space Y] {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation I Y} {d : ℕ}
    {a : Fin (d + 1) → Fin T₂.numVertices} (h : T₂.IsPositiveOrdering o' a) :
    (T₁.sum T₂).IsPositiveOrdering (o.sum o') (fun i => Fin.natAdd T₁.numVertices (a i)) := by
  obtain ⟨ha, hs, F, hF, hFp⟩ := h
  refine ⟨(Fin.natAdd_injective _ _).comp ha, Or.inr ⟨_, hs, ?_⟩, Sum.inr ∘ F, fun t => ?_,
    fun t => (Manifold.Orientation.preservesAt_inr_comp_iff o o' _ F t).2 (hFp t)⟩
  · exact (Finset.map_eq_image _ _).trans Finset.image_image
  · have hx : F t = T₂.toHomeomorph _ := hF t
    refine (congrArg Sum.inr hx).trans ((T₁.sum_toHomeomorph_inr T₂ _).symm.trans
      (congrArg (T₁.sum T₂).toHomeomorph (Subtype.ext ?_)))
    exact (TriangulationB.coe_stdSimplex_map_natAdd a _ (fun _ => rfl)
      (TriangulationB.barycentric t)).symm

end General

open StratifiedComplex

variable {D : DefectData.{u} 3}

/-- The names of the vertices of a disjoint union. -/
def sumVertex (S S' : DefectSurface D) :
    Fin (S.triangulation.numVertices + S'.triangulation.numVertices) → ℕ :=
  Fin.addCases (fun i => 2 * S.vertex i) fun j => 2 * S'.vertex j + 1

/-- If the first coordinates of a point of the standard simplex add up to one, the last vanish. -/
theorem last_eq_zero {m n : ℕ} {z : Fin (m + n) → ℝ} (h : ∑ i, z i = 1) (h0 : ∀ i, 0 ≤ z i)
    {y : Fin m → ℝ} (hz : ∀ i, z (Fin.castAdd n i) = y i) (hy : ∑ i, y i = 1) (j : Fin n) :
    z (Fin.natAdd m j) = 0 := by
  rw [Fin.sum_univ_add] at h
  simp only [hz, hy] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 _).1 (by linarith) j (mem_univ _)

/-- If the last coordinates of a point of the standard simplex add up to one, the first vanish. -/
theorem first_eq_zero {m n : ℕ} {z : Fin (m + n) → ℝ} (h : ∑ i, z i = 1) (h0 : ∀ i, 0 ≤ z i)
    {y : Fin n → ℝ} (hz : ∀ j, z (Fin.natAdd m j) = y j) (hy : ∑ j, y j = 1) (i : Fin m) :
    z (Fin.castAdd n i) = 0 := by
  rw [Fin.sum_univ_add] at h
  simp only [hz, hy] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 _).1 (by linarith) i (mem_univ _)

/-- Doubling, or doubling and adding one, keeps the order. -/
theorem relabelSign_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (s : Finset ℕ) :
    relabelSign f s = 1 := by
  rw [relabelSign, filter_eq_empty_iff.2 fun p _ hp => (hf hp.1).not_gt hp.2]
  rfl

theorem image_map_castAdd {m n : ℕ} (s : Finset (Fin m)) (v : Fin (m + n) → ℕ) :
    (s.map (Fin.castAddEmb n)).image v = s.image fun i => v (Fin.castAdd n i) := by
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

theorem image_map_natAdd {m n : ℕ} (s : Finset (Fin n)) (v : Fin (m + n) → ℕ) :
    (s.map (Fin.natAddEmb m)).image v = s.image fun j => v (Fin.natAdd m j) := by
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

theorem sumVertex_castAdd (S S' : DefectSurface D) (i : Fin S.triangulation.numVertices) :
    sumVertex S S' (Fin.castAdd _ i) = 2 * S.vertex i := by
  simp [sumVertex]

theorem sumVertex_natAdd (S S' : DefectSurface D) (j : Fin S'.triangulation.numVertices) :
    sumVertex S S' (Fin.natAdd _ j) = 2 * S'.vertex j + 1 := by
  simp [sumVertex]

/-- The disjoint union of the triangulations of two defect surfaces. -/
abbrev sumTriangulation (S S' : DefectSurface D) :
    TriangulationB (S.toExtendedSurface.sum S'.toExtendedSurface).surface.carrier :=
  S.triangulation.sum S'.triangulation

/-- The disjoint union of the triangulations of two defect surfaces triangulates the disjoint
union with the complex of the disjoint union. -/
theorem isRealisation_sum (S S' : DefectSurface D) :
    IsRealisation (S.shape.tensor S'.shape).complex (sumTriangulation S S')
      (sumVertex S S') (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation 2 := by
  obtain ⟨hc, hi, hf, hr, ho⟩ := S.isRealisation
  obtain ⟨hc', hi', hf', hr', ho'⟩ := S'.isRealisation
  set P := S.shape.complex
  set Q := S'.shape.complex
  have hP : Set.InjOn (fun v => 2 * v) P.vertices := injOn_two_mul _
  have hQ : Set.InjOn (fun v => 2 * v + 1) Q.vertices := injOn_two_mul_add_one _
  have hU : ∀ t, t ∈ (S.shape.tensor S'.shape).complex.faces ↔
      (∃ s ∈ P.faces, s.image (2 * ·) = t) ∨ ∃ s ∈ Q.faces, s.image (2 * · + 1) = t := fun t => by
    change t ∈ ((P.map (2 * ·)).union (Q.map (2 * · + 1))).faces ↔ _
    rw [faces_union]
    exact or_congr (mem_faces_map hP) (mem_faces_map hQ)
  have hinjv : Function.Injective (sumVertex S S') := fun x y h => by
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp only [sumVertex_castAdd, sumVertex_natAdd] at h
    · exact congrArg _ (hi (by omega))
    · omega
    · omega
    · exact congrArg _ (hi' (by omega))
  have himg : ∀ s : Finset (Fin S.triangulation.numVertices),
      (s.map (Fin.castAddEmb _)).image (sumVertex S S') = (s.image S.vertex).image (2 * ·) :=
    fun s => by simp only [image_map_castAdd, sumVertex_castAdd, Finset.image_image]; rfl
  have himg' : ∀ s : Finset (Fin S'.triangulation.numVertices),
      (s.map (Fin.natAddEmb _)).image (sumVertex S S') = (s.image S'.vertex).image (2 * · + 1) :=
    fun s => by simp only [image_map_natAdd, sumVertex_natAdd, Finset.image_image]; rfl
  refine ⟨⟨le_rfl, fun t ht => ?_⟩, hinjv, fun t => ⟨fun ht => ?_, fun ht => ?_⟩,
    fun t ht => ?_, fun a ha hta => ?_⟩
  · rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨g, hgy, hg, hgi⟩ := hc.2 s hs
      have hx₀ : Nonempty S.surface.carrier := ⟨g fun _ => 0⟩
      refine ⟨Sum.inl ∘ g ∘ ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
        (Fin.castAdd S'.triangulation.numVertices i), fun z hz => ?_, ?_⟩
      · obtain ⟨x, hx, hxz⟩ := TriangulationB.exists_append_zero_of_mem_closedFace hz
        have hxm : x ∈ ⋃ u ∈ S.triangulation.faces, closedFace u :=
          Set.mem_iUnion₂.2 ⟨s, hs, hx⟩
        have hz' : z = S.triangulation.sumRealizationMap S'.triangulation (Sum.inl ⟨x, hxm⟩) :=
          Subtype.ext hxz.symm
        rw [hz']
        refine Eq.trans ?_ (S.triangulation.sum_toHomeomorph_inl S'.triangulation ⟨x, hxm⟩).symm
        refine congrArg Sum.inl (Eq.trans (congrArg g ?_) (hgy ⟨x, hxm⟩ hx))
        funext i
        exact Fin.append_left _ _ i
      · refine isOfClass_part ContMDiff.inl (Sum.elim id fun _ => hx₀.some)
          (contMDiff_id.sumElim contMDiff_const) (fun _ => rfl) (extendFirst _ _) _ (fun x => ?_)
          (fun x hx => ?_) (fun z hz => ?_) (fun v hv hsum => ?_) hg hgi
        · funext i
          simp [extendFirst_apply]
        · rw [extendFirst_apply]
          exact TriangulationB.append_zero_mem_closedFace hx
        · obtain ⟨x, hx, rfl⟩ := TriangulationB.exists_append_zero_of_mem_closedFace hz
          have e : (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
              (Fin.castAdd S'.triangulation.numVertices i)) (Fin.append x 0) = x :=
            funext fun i => Fin.append_left _ _ i
          rw [e, extendFirst_apply]
          exact ⟨hx, rfl⟩
        · have h0 : ∀ j, v (Fin.natAdd S.triangulation.numVertices j) = 0 := fun j =>
            hv _ fun h => by
              obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
              exact TriangulationB.castAdd_ne_natAdd i j hi
          refine ⟨?_, fun i hi => hv _ fun h => hi (by simpa using h), ?_⟩
          · rw [extendFirst_apply]
            funext k
            induction k using Fin.addCases with
            | left i => simp
            | right j => simp [h0]
          · rw [Fin.sum_univ_add] at hsum
            simpa [h0] using hsum
    · obtain ⟨g, hgy, hg, hgi⟩ := hc'.2 s hs
      have hx₀ : Nonempty S'.surface.carrier := ⟨g fun _ => 0⟩
      refine ⟨Sum.inr ∘ g ∘ ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
        (Fin.natAdd S.triangulation.numVertices i), fun z hz => ?_, ?_⟩
      · obtain ⟨x, hx, hxz⟩ := TriangulationB.exists_zero_append_of_mem_closedFace hz
        have hxm : x ∈ ⋃ u ∈ S'.triangulation.faces, closedFace u :=
          Set.mem_iUnion₂.2 ⟨s, hs, hx⟩
        have hz' : z = S.triangulation.sumRealizationMap S'.triangulation (Sum.inr ⟨x, hxm⟩) :=
          Subtype.ext hxz.symm
        rw [hz']
        refine Eq.trans ?_ (S.triangulation.sum_toHomeomorph_inr S'.triangulation ⟨x, hxm⟩).symm
        refine congrArg Sum.inr (Eq.trans (congrArg g ?_) (hgy ⟨x, hxm⟩ hx))
        funext i
        exact Fin.append_right _ _ i
      · refine isOfClass_part ContMDiff.inr (Sum.elim (fun _ => hx₀.some) id)
          (contMDiff_const.sumElim contMDiff_id) (fun _ => rfl) (extendLast _ _) _ (fun x => ?_)
          (fun x hx => ?_) (fun z hz => ?_) (fun v hv hsum => ?_) hg hgi
        · funext i
          simp [extendLast_apply]
        · rw [extendLast_apply]
          exact TriangulationB.zero_append_mem_closedFace hx
        · obtain ⟨x, hx, rfl⟩ := TriangulationB.exists_zero_append_of_mem_closedFace hz
          have e : (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
              (Fin.natAdd S.triangulation.numVertices i)) (Fin.append 0 x) = x :=
            funext fun i => Fin.append_right _ _ i
          rw [e, extendLast_apply]
          exact ⟨hx, rfl⟩
        · have h0 : ∀ i, v (Fin.castAdd S'.triangulation.numVertices i) = 0 := fun i =>
            hv _ fun h => by
              obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h
              exact TriangulationB.castAdd_ne_natAdd i j hj.symm
          refine ⟨?_, fun i hi => hv _ fun h => hi (by simpa using h), ?_⟩
          · rw [extendLast_apply]
            funext k
            induction k using Fin.addCases with
            | left i => simp [h0]
            | right j => simp
          · rw [Fin.sum_univ_add] at hsum
            simpa [h0] using hsum
  · rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact (hU _).2 (Or.inl ⟨_, (hf s).1 hs, (himg s).symm⟩)
    · exact (hU _).2 (Or.inr ⟨_, (hf' s).1 hs, (himg' s).symm⟩)
  · rcases (hU _).1 ht with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
    · obtain ⟨u, rfl⟩ : ∃ u, u.image S.vertex = s :=
        ⟨univ.filter fun i => S.vertex i ∈ s, by
          ext x
          refine ⟨fun hx => ?_, fun hx => ?_⟩
          · obtain ⟨i, hi', rfl⟩ := mem_image.1 hx
            exact (mem_filter.1 hi').2
          · obtain ⟨i, rfl⟩ := hr s hs hx
            exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hx⟩)⟩
      refine Or.inl ⟨u, (hf u).2 hs, ?_⟩
      exact Finset.image_injective hinjv ((himg u).trans hst)
    · obtain ⟨u, rfl⟩ : ∃ u, u.image S'.vertex = s :=
        ⟨univ.filter fun i => S'.vertex i ∈ s, by
          ext x
          refine ⟨fun hx => ?_, fun hx => ?_⟩
          · obtain ⟨i, hi'', rfl⟩ := mem_image.1 hx
            exact (mem_filter.1 hi'').2
          · obtain ⟨i, rfl⟩ := hr' s hs hx
            exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hx⟩)⟩
      refine Or.inr ⟨u, (hf' u).2 hs, ?_⟩
      exact Finset.image_injective hinjv ((himg' u).trans hst)
  · intro x hx
    rcases (hU t).1 ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
      obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    · obtain ⟨i, rfl⟩ := hr s hs hw
      exact ⟨Fin.castAdd _ i, sumVertex_castAdd S S' i⟩
    · obtain ⟨i, rfl⟩ := hr' s hs hw
      exact ⟨Fin.natAdd _ i, sumVertex_natAdd S S' i⟩
  · rcases hta with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩ <;> simp only at hst
    · have hmem : ∀ j, ∃ i, Fin.castAdd S'.triangulation.numVertices i = a j := fun j => by
        have : a j ∈ s.map (Fin.castAddEmb _) := hst ▸ mem_image_of_mem a (mem_univ j)
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 this
        exact ⟨i, hi⟩
      choose b hb using hmem
      obtain rfl : a = fun j => Fin.castAdd _ (b j) := funext fun j => (hb j).symm
      have hmono : StrictMono (S.vertex ∘ b) := fun i j hij => by
        have := ha hij
        simp only [Function.comp, sumVertex_castAdd] at this ⊢
        omega
      have hbf : univ.image b ∈ S.triangulation.faces := by
        have e : (univ.image b).map (Fin.castAddEmb S'.triangulation.numVertices) =
            s.map (Fin.castAddEmb _) := by
          rw [hst, Finset.map_eq_image, Finset.image_image]; rfl
        rwa [Finset.map_injective _ e]
      have hs0 := (hf _).1 hbf
      have hsgn := ho b hmono hbf
      rw [Finset.image_image] at hs0
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs0
      have hcard : (univ.image (S.vertex ∘ b)).card = 3 := by
        rw [card_image_of_injective _ hmono.injective]; rfl
      have htop : P.IsTop (univ.image (S.vertex ∘ b)) := by
        refine ⟨x, hx, ?_⟩
        have h1 := P.card_le hx
        have h2 : (x.1 : ℕ) < 4 := x.1.2
        omega
      have e : univ.image (sumVertex S S' ∘ fun j => Fin.castAdd _ (b j)) =
          (univ.image (S.vertex ∘ b)).image (2 * ·) := by
        rw [Finset.image_image]
        exact Finset.image_congr fun j _ => sumVertex_castAdd S S' (b j)
      have horient : (S.shape.tensor S'.shape).complex.orient
          (univ.image (sumVertex S S' ∘ fun j => Fin.castAdd _ (b j))) =
          P.orient (univ.image (S.vertex ∘ b)) := by
        obtain ⟨hT, hO⟩ := orient_map_image hP htop
        rw [e]
        refine (if_pos (mem_faces.1 hT.mem_faces)).trans ?_
        rw [hO, relabelSign_of_strictMono (fun p q (h : p < q) => by omega), mul_one]
      refine (congrArg (HasSimplexSign _ _ _) horient).mpr ?_
      unfold HasSimplexSign at hsgn ⊢
      rcases Int.units_eq_one_or (P.orient (univ.image (S.vertex ∘ b))) with h | h <;>
        rw [h] at hsgn ⊢
      · rw [if_pos rfl] at hsgn ⊢
        exact isPositiveOrdering_sum_inl hsgn
      · rw [if_neg (by decide)] at hsgn ⊢
        change TriangulationB.IsPositiveOrdering
          (-(S.surface.orientation.sum S'.surface.orientation)) _ _
        rw [Manifold.Orientation.neg_sum]
        exact isPositiveOrdering_sum_inl hsgn
    · have hmem : ∀ j, ∃ i, Fin.natAdd S.triangulation.numVertices i = a j := fun j => by
        have : a j ∈ s.map (Fin.natAddEmb _) := hst ▸ mem_image_of_mem a (mem_univ j)
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 this
        exact ⟨i, hi⟩
      choose b hb using hmem
      obtain rfl : a = fun j => Fin.natAdd _ (b j) := funext fun j => (hb j).symm
      have hmono : StrictMono (S'.vertex ∘ b) := fun i j hij => by
        have := ha hij
        simp only [Function.comp, sumVertex_natAdd] at this ⊢
        omega
      have hbf : univ.image b ∈ S'.triangulation.faces := by
        have e : (univ.image b).map (Fin.natAddEmb S.triangulation.numVertices) =
            s.map (Fin.natAddEmb _) := by
          rw [hst, Finset.map_eq_image, Finset.image_image]; rfl
        rwa [Finset.map_injective _ e]
      have hs0 := (hf' _).1 hbf
      have hsgn := ho' b hmono hbf
      rw [Finset.image_image] at hs0
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs0
      have hcard : (univ.image (S'.vertex ∘ b)).card = 3 := by
        rw [card_image_of_injective _ hmono.injective]; rfl
      have htop : Q.IsTop (univ.image (S'.vertex ∘ b)) := by
        refine ⟨x, hx, ?_⟩
        have h1 := Q.card_le hx
        have h2 : (x.1 : ℕ) < 4 := x.1.2
        omega
      have e : univ.image (sumVertex S S' ∘ fun j => Fin.natAdd _ (b j)) =
          (univ.image (S'.vertex ∘ b)).image (2 * · + 1) := by
        rw [Finset.image_image]
        exact Finset.image_congr fun j _ => sumVertex_natAdd S S' (b j)
      have hnot : ¬ ((P.map (2 * ·)).label
          ((univ.image (S'.vertex ∘ b)).image (2 * · + 1))).isSome := fun h => by
        obtain ⟨u, hu, he⟩ := exists_of_mem_faces_map (mem_faces.2 h)
        obtain ⟨w, hw⟩ := nonempty_of_mem_faces hu
        obtain ⟨q, -, hq⟩ := mem_image.1 (he ▸ mem_image_of_mem (2 * ·) hw)
        omega
      have horient : (S.shape.tensor S'.shape).complex.orient
          (univ.image (sumVertex S S' ∘ fun j => Fin.natAdd _ (b j))) =
          Q.orient (univ.image (S'.vertex ∘ b)) := by
        obtain ⟨hT, hO⟩ := orient_map_image hQ htop
        rw [e]
        refine (if_neg hnot).trans ?_
        rw [hO, relabelSign_of_strictMono (fun p q (h : p < q) => by omega), mul_one]
      refine (congrArg (HasSimplexSign _ _ _) horient).mpr ?_
      unfold HasSimplexSign at hsgn ⊢
      rcases Int.units_eq_one_or (Q.orient (univ.image (S'.vertex ∘ b))) with h | h <;>
        rw [h] at hsgn ⊢
      · rw [if_pos rfl] at hsgn ⊢
        exact isPositiveOrdering_sum_inr hsgn
      · rw [if_neg (by decide)] at hsgn ⊢
        change TriangulationB.IsPositiveOrdering
          (-(S.surface.orientation.sum S'.surface.orientation)) _ _
        rw [Manifold.Orientation.neg_sum]
        exact isPositiveOrdering_sum_inr hsgn

/-- Any two defect surfaces have a disjoint union. -/
theorem exists_isSum (S S' : DefectSurface D) : ∃ U, DefectSurface.IsSum S S' U := by
  have key : ∀ z w : ↥(⋃ s ∈ (S.triangulation.sum S'.triangulation).faces, closedFace s),
      ∑ i, z.1 i = 1 ∧ (∀ i, 0 ≤ z.1 i) :=
    fun z _ => by
      obtain ⟨s, -, hz⟩ := Set.mem_iUnion₂.1 z.2
      exact ⟨hz.1.2, hz.1.1⟩
  refine ⟨_, _, _, isRealisation_sum S S', rfl, fun y z hz => ?_, fun y z hz => ?_⟩
  · have hy : ∑ i, (y : Fin S.triangulation.numVertices → ℝ) i = 1 := by
      obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
      exact hy.1.2
    have hfirst : ∀ i, z.1 (Fin.castAdd S'.triangulation.numVertices i) = y.1 i :=
      fun i => hz i _ (sumVertex_castAdd S S' i)
    have hlast : ∀ j, z.1 (Fin.natAdd S.triangulation.numVertices j) = 0 := by
      exact last_eq_zero (key z z).1 (key z z).2 hfirst hy
    have he : z = S.triangulation.sumRealizationMap S'.triangulation (Sum.inl y) := by
      refine Subtype.ext (funext fun k => ?_)
      induction k using Fin.addCases with
      | left i => exact (hfirst i).trans (Fin.append_left _ _ i).symm
      | right j => exact (hlast j).trans (Fin.append_right
        (y : Fin S.triangulation.numVertices → ℝ) (0 : Fin S'.triangulation.numVertices → ℝ) j).symm
    rw [he]
    exact S.triangulation.sum_toHomeomorph_inl S'.triangulation y
  · have hy : ∑ i, (y : Fin S'.triangulation.numVertices → ℝ) i = 1 := by
      obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
      exact hy.1.2
    have hlast : ∀ j, z.1 (Fin.natAdd S.triangulation.numVertices j) = y.1 j :=
      fun j => hz j _ (sumVertex_natAdd S S' j)
    have hfirst : ∀ i, z.1 (Fin.castAdd S'.triangulation.numVertices i) = 0 := by
      exact first_eq_zero (key z z).1 (key z z).2 hlast hy
    have he : z = S.triangulation.sumRealizationMap S'.triangulation (Sum.inr y) := by
      refine Subtype.ext (funext fun k => ?_)
      induction k using Fin.addCases with
      | left i => exact (hfirst i).trans (Fin.append_left
        (0 : Fin S.triangulation.numVertices → ℝ) (y : Fin S'.triangulation.numVertices → ℝ) i).symm
      | right j => exact (hlast j).trans (Fin.append_right _ _ j).symm
    rw [he]
    exact S.triangulation.sum_toHomeomorph_inr S'.triangulation y

end DefectTQFT.RTDefect

end
