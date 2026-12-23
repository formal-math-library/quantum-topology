/-
The double of one triangulation mapped to a mixed double.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.MixedDouble
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation

/-!
# The double of the second triangulation in the mixed double

A diffeomorphism of a mixed double which fixes the seam and carries the second copy to the first
turns the double of the second triangulation into a triangulation of class `C¹` of the mixed
double, the positive half being mapped as in the mixed double.

## Main definitions

* `FieldTheoryResults.Orbifold.MixedDouble.relabelCLM`: coordinates moved along embeddings of vertices.

## Main results

* `FieldTheoryResults.Orbifold.MixedDouble.exists_comparisonMap`
-/

open Set Function Topology AbstractSimplicialComplex TriangulationB
open Canon (IsC1Triangulation)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.MixedDouble

variable {m n n' : ℕ}

open Classical in
/-- The coordinates at the vertices of the second embedding are those at the same of the first,
all others vanish. -/
def relabelCLM (a : Fin m ↪ Fin n) (b : Fin m ↪ Fin n') : (Fin n → ℝ) →L[ℝ] (Fin n' → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    if h : ∃ i, b i = k then ContinuousLinearMap.proj (a h.choose) else 0

/-- It extends by zero the restriction. -/
theorem relabelCLM_apply (a : Fin m ↪ Fin n) (b : Fin m ↪ Fin n') (z : Fin n → ℝ) :
    relabelCLM a b z = extend b (fun i => z (a i)) 0 := by
  funext k
  by_cases h : ∃ i, b i = k
  · obtain ⟨i, rfl⟩ := h
    have h : ∃ j, b j = b i := ⟨i, rfl⟩
    rw [b.injective.extend_apply]
    simp only [relabelCLM, ContinuousLinearMap.pi_apply, dif_pos h]
    rw [b.injective h.choose_spec]
    rfl
  · rw [extend_apply' _ _ _ h]
    simp [relabelCLM, dif_neg h]

/-- It carries a point extended along the first embedding to the same along the second. -/
theorem relabelCLM_extend (a : Fin m ↪ Fin n) (b : Fin m ↪ Fin n') (y : Fin m → ℝ) :
    relabelCLM a b (extend a y 0) = extend b y 0 := by
  rw [relabelCLM_apply, show (fun i => extend a y (0 : Fin n → ℝ) (a i)) = y from
    funext fun i => a.injective.extend_apply _ _ i]

/-- At a unit vector. -/
theorem relabelCLM_unitVertex (a : Fin m ↪ Fin n) (b : Fin m ↪ Fin n') (i : Fin m) :
    relabelCLM a b (Canon.unitVertex (a i)) = Canon.unitVertex (b i) := by
  rw [relabelCLM_apply]
  funext k
  by_cases h : ∃ j, b j = k
  · obtain ⟨j, rfl⟩ := h
    rw [b.injective.extend_apply]
    simp [Canon.unitVertex_apply, a.injective.eq_iff, b.injective.eq_iff]
  · rw [extend_apply' _ _ _ h, Canon.unitVertex_apply, if_neg fun e => h ⟨i, e.symm⟩,
      Pi.zero_apply]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
  {𝔄 : Set (OpenPartialHomeomorph M F)}

open Classical in
/-- A face covered by simplices of regularity is one after a relabelling of its vertices. -/
theorem exists_regular_relabel (a : Fin m ↪ Fin n) (b : Fin m ↪ Fin n') {h : (Fin n → ℝ) → M}
    {g : (Fin n' → ℝ) → M} (s : Finset (Fin m))
    (hS : ∃ S : Set (Finset (Fin n → ℝ)), S.Finite ∧
      convexHull ℝ ((s.image a).map Canon.unitVertex : Set (Fin n → ℝ)) ⊆
        ⋃ v ∈ S, convexHull ℝ (v : Set (Fin n → ℝ)) ∧
      ∀ v ∈ S, (v : Set (Fin n → ℝ)) ⊆
          convexHull ℝ ((s.image a).map Canon.unitVertex : Set (Fin n → ℝ)) ∧
        Canon.IsRegularOn 𝔄 h v)
    (hg : EqOn g (h ∘ relabelCLM b a)
      (convexHull ℝ ((s.image b).map Canon.unitVertex : Set (Fin n' → ℝ)))) :
    ∃ S : Set (Finset (Fin n' → ℝ)), S.Finite ∧
      convexHull ℝ ((s.image b).map Canon.unitVertex : Set (Fin n' → ℝ)) ⊆
        ⋃ v ∈ S, convexHull ℝ (v : Set (Fin n' → ℝ)) ∧
      ∀ v ∈ S, (v : Set (Fin n' → ℝ)) ⊆
          convexHull ℝ ((s.image b).map Canon.unitVertex : Set (Fin n' → ℝ)) ∧
        Canon.IsRegularOn 𝔄 g v := by
  obtain ⟨S, hS, hcov, hreg⟩ := hS
  set A := convexHull ℝ ((s.image a).map Canon.unitVertex : Set (Fin n → ℝ))
  have himg : relabelCLM a b '' A =
      convexHull ℝ ((s.image b).map Canon.unitVertex : Set (Fin n' → ℝ)) := by
    have h := (relabelCLM a b : (Fin n → ℝ) →ₗ[ℝ] (Fin n' → ℝ)).image_convexHull
      ((s.image a).map Canon.unitVertex : Set (Fin n → ℝ))
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [h]
    congr 1
    simp only [Finset.coe_map, Finset.coe_image, image_image, relabelCLM_unitVertex]
  have hQP : ∀ x ∈ A, relabelCLM b a (relabelCLM a b x) = x := by
    refine fun x hx => convexHull_min (fun y hy => ?_)
      (LinearMap.eqLocus (((relabelCLM b a).comp (relabelCLM a b) :
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) LinearMap.id).convex hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
    show relabelCLM b a (relabelCLM a b (Canon.unitVertex (a i))) = Canon.unitVertex (a i)
    rw [relabelCLM_unitVertex, relabelCLM_unitVertex]
  refine ⟨Finset.image (relabelCLM a b) '' S, hS.image _, ?_, ?_⟩
  · rw [← himg]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 (hcov hx)
    refine mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hv, ?_⟩
    rw [Finset.coe_image]
    have h := mem_image_of_mem (relabelCLM a b : (Fin n → ℝ) →ₗ[ℝ] (Fin n' → ℝ)) hxv
    rw [LinearMap.image_convexHull] at h
    exact h
  · rintro _ ⟨v, hv, rfl⟩
    have hsub : ((v.image (relabelCLM a b) : Finset (Fin n' → ℝ)) : Set (Fin n' → ℝ)) ⊆
        convexHull ℝ ((s.image b).map Canon.unitVertex : Set (Fin n' → ℝ)) := by
      rw [Finset.coe_image, ← himg]
      exact image_mono (hreg v hv).1
    exact ⟨hsub, ((hreg v hv).2.image (relabelCLM a b) (relabelCLM b a)
      fun x hx => hQP x ((hreg v hv).1 hx)).congr fun z hz =>
        hg (convexHull_min hsub (convex_convexHull ℝ _) hz)⟩

variable {X : Type} [TopologicalSpace X] {T S : TriangulationB X} {B : Set X}
  {D : BoundaryMatch T S B} (A : MixedDouble D) (A' : MixedDouble D.diag)

open Classical in
/-- **The double of the second triangulation in the mixed double.**  A diffeomorphism of the
mixed double which fixes the seam and exchanges the sides makes the double of the second
triangulation one of class `C¹`. -/
theorem exists_comparisonMap [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A.Space]
    [IsManifold (𝓡 3) ∞ A.Space] {f : (Fin A.card → ℝ) → A.Space} (hf : ∀ x : A.Space, f x = x)
    (hC1 : IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ A.Space) A.geometricComplex f)
    (Θ : A.Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ A.Space) (hΘ0 : ∀ p, A.heightFun p.1 = 0 → Θ p = p)
    (hΘp : ∀ p, 0 < A.heightFun p.1 ↔ A.heightFun (Θ p).1 < 0) :
    ∃ g : (Fin A'.card → ℝ) → A.Space,
      IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ A.Space) A'.geometricComplex g ∧
        (∀ y, g (A'.sndPoint y).1 = A.sndPoint y) ∧
        ∀ y, g (A'.fstPoint y).1 = Θ (A.sndPoint y) := by
  let g : (Fin A'.card → ℝ) → A.Space := fun z =>
    if 0 ≤ A'.heightFun z then f (relabelCLM A'.snd A.snd z)
    else Θ (f (relabelCLM A'.fst A.snd z))
  have hsnd : ∀ y : S.complex.stdRealization,
      f (relabelCLM A'.snd A.snd (A'.sndPoint y).1) = A.sndPoint y := fun y => by
    rw [show relabelCLM A'.snd A.snd (A'.sndPoint y).1 = (A.sndPoint y).1 from
      relabelCLM_extend _ _ _, hf]
  have hfst : ∀ y : S.complex.stdRealization,
      f (relabelCLM A'.fst A.snd (A'.fstPoint y).1) = A.sndPoint y := fun y => by
    rw [show relabelCLM A'.fst A.snd (A'.fstPoint y).1 = (A.sndPoint y).1 from
      relabelCLM_extend _ _ _, hf]
  have hgs : ∀ y, g (A'.sndPoint y).1 = A.sndPoint y := fun y => by
    simp only [g, if_pos (A'.heightFun_sndPoint y).1, hsnd]
  have hgf : ∀ y, g (A'.fstPoint y).1 = Θ (A.sndPoint y) := fun y => by
    by_cases h : 0 ≤ A'.heightFun (A'.fstPoint y).1
    · have hB := (A'.heightFun_fstPoint y).2.1 (le_antisymm (A'.heightFun_fstPoint y).1 h)
      have e : A'.fstPoint y = A'.sndPoint y := by
        have := (A'.fst_eq_snd_iff (x := S.toHomeomorph y) (y := S.toHomeomorph y)).2 ⟨rfl, hB⟩
        simpa using this
      rw [e, hgs, hΘ0 _ ((A.heightFun_sndPoint y).2.2 hB)]
    · simp only [g, if_neg h, hfst]
  refine ⟨g, ⟨?_, fun s hs => ?_, fun C _ => A'.finite_faces_geometricComplex.subset
    fun s hs => hs.1, fun s hs => ?_⟩, hgs, hgf⟩
  · rw [A'.space_geometricComplex]
    refine ⟨mapsTo_univ _ _, fun a ha b hb e => ?_, fun p _ => ?_⟩
    · have hmix : ∀ y z, A.sndPoint y = Θ (A.sndPoint z) → A'.sndPoint y = A'.fstPoint z := by
        intro y z e
        have hz : A.heightFun (A.sndPoint z).1 = 0 := by
          by_contra h
          have := (hΘp _).1 ((A.heightFun_sndPoint z).1.lt_of_ne' h)
          rw [← e] at this
          exact this.not_ge (A.heightFun_sndPoint y).1
        have hzy : z = y := A.isClosedEmbedding_sndPoint.injective (by rw [e, hΘ0 _ hz])
        subst hzy
        have := (A'.fst_eq_snd_iff (x := S.toHomeomorph z) (y := S.toHomeomorph z)).2
          ⟨rfl, (A.heightFun_sndPoint z).2.1 hz⟩
        simpa using this.symm
      rcases A'.mem_range_or ⟨a, ha⟩ with ⟨y, hy⟩ | ⟨y, hy⟩ <;>
        rcases A'.mem_range_or ⟨b, hb⟩ with ⟨z, hz⟩ | ⟨z, hz⟩ <;>
        obtain rfl := congrArg Subtype.val hy <;> obtain rfl := congrArg Subtype.val hz
      · rw [hgf, hgf] at e
        rw [A.isClosedEmbedding_sndPoint.injective (Θ.injective e)]
      · rw [hgf, hgs] at e
        rw [hmix z y e.symm]
      · rw [hgs, hgf] at e
        rw [hmix y z e]
      · rw [hgs, hgs] at e
        rw [A.isClosedEmbedding_sndPoint.injective e]
    · rcases le_or_gt 0 (A.heightFun p.1) with h | h
      · obtain ⟨y, hy⟩ : p ∈ range A.sndPoint := A.range_sndPoint ▸ h
        exact ⟨_, (A'.sndPoint y).2, (hgs y).trans hy⟩
      · have h1 := hΘp (Θ.symm p)
        rw [Θ.apply_symm_apply] at h1
        obtain ⟨y, hy⟩ : Θ.symm p ∈ range A.sndPoint :=
          A.range_sndPoint ▸ (show 0 ≤ A.heightFun (Θ.symm p).1 from (h1.2 h).le)
        exact ⟨_, (A'.fstPoint y).2, (hgf y).trans (by rw [hy, Θ.apply_symm_apply])⟩
  all_goals
    obtain ⟨r, hr, rfl⟩ := (Canon.Triangulation.mem_faces_geometricComplex _).1 hs
    have hpt : ∀ (b : Fin S.numVertices ↪ Fin A'.card) (t : Finset (Fin S.numVertices)),
        t ∈ S.faces → t.image b = r →
        ∀ z ∈ convexHull ℝ ((r.map Canon.unitVertex : Finset (Fin A'.card → ℝ)) :
          Set (Fin A'.card → ℝ)), ∃ y : S.complex.stdRealization, extend b y.1 0 = z := by
      intro b t ht e z hz
      subst e
      rw [Canon.convexHull_map_unitVertex] at hz
      refine ⟨⟨fun i => z (b i), mem_iUnion₂.2 ⟨t, ht,
        (comp_mem_closedFace_image b.injective hz).1⟩⟩, funext fun k => ?_⟩
      by_cases h : ∃ i, b i = k
      · obtain ⟨i, rfl⟩ := h
        exact b.injective.extend_apply _ _ i
      · rw [extend_apply' _ _ _ h]
        exact (hz.2 k fun hk => h (let ⟨i, _, e⟩ := Finset.mem_image.1 hk; ⟨i, e⟩)).symm
  · rcases hr with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · refine (Θ.continuous.comp_continuousOn ((hC1.continuousOn _
        ((Canon.Triangulation.mem_faces_geometricComplex _).2
          ⟨t.image A.snd, Or.inr ⟨t, ht, rfl⟩, rfl⟩)).comp
        (relabelCLM A'.fst A.snd).continuous.continuousOn fun z hz => ?_)).congr fun z hz => ?_
      · obtain ⟨y, rfl⟩ := hpt A'.fst t ht e z hz
        rw [relabelCLM_extend, Canon.convexHull_map_unitVertex]
        rw [Canon.convexHull_map_unitVertex] at hz
        subst e
        have h := (comp_mem_closedFace_image A'.fst.injective hz).1
        simp only [Function.comp_def, A'.fst.injective.extend_apply] at h
        exact extend_mem_closedFace A.snd.injective h
      · obtain ⟨y, rfl⟩ := hpt A'.fst t ht e z hz
        exact (hgf y).trans (congrArg Θ (hfst y).symm)
    · refine ((hC1.continuousOn _
        ((Canon.Triangulation.mem_faces_geometricComplex _).2
          ⟨t.image A.snd, Or.inr ⟨t, ht, rfl⟩, rfl⟩)).comp
        (relabelCLM A'.snd A.snd).continuous.continuousOn fun z hz => ?_).congr fun z hz => ?_
      · obtain ⟨y, rfl⟩ := hpt A'.snd t ht e z hz
        rw [relabelCLM_extend, Canon.convexHull_map_unitVertex]
        rw [Canon.convexHull_map_unitVertex] at hz
        subst e
        have h := (comp_mem_closedFace_image A'.snd.injective hz).1
        simp only [Function.comp_def, A'.snd.injective.extend_apply] at h
        exact extend_mem_closedFace A.snd.injective h
      · obtain ⟨y, rfl⟩ := hpt A'.snd t ht e z hz
        exact (hgs y).trans (hsnd y).symm
  · rcases hr with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ <;> subst e
    · refine exists_regular_relabel A.snd A'.fst t
        ((Manifold3.isC1Triangulation_comp_diffeomorph hC1 Θ).regular _
          ((Canon.Triangulation.mem_faces_geometricComplex _).2
            ⟨t.image A.snd, Or.inr ⟨t, ht, rfl⟩, rfl⟩)) fun z hz => ?_
      obtain ⟨y, rfl⟩ := hpt A'.fst t ht rfl z hz
      exact (hgf y).trans (congrArg Θ (hfst y).symm)
    · refine exists_regular_relabel A.snd A'.snd t
        (hC1.regular _ ((Canon.Triangulation.mem_faces_geometricComplex _).2
          ⟨t.image A.snd, Or.inr ⟨t, ht, rfl⟩, rfl⟩)) fun z hz => ?_
      obtain ⟨y, rfl⟩ := hpt A'.snd t ht rfl z hz
      exact (hgs y).trans (hsnd y).symm

end FieldTheoryResults.Orbifold.MixedDouble
