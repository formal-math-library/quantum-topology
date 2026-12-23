/-
Prisms, and bijections matching superlevel sets of two functions affine on the faces.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassNames
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.LinearCentres
import Canon.Lemmas.HandleCalculus.Collapse.Staircase
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Levels

/-!
# Matching levels

The prism over a finite complex has a triangulation whose vertices lie over the vertices at the
two ends.  If two functions affine on the faces of a complex have the same vertices above a level
and none on it, a change of centres carries the superlevel set of one onto that of the other and
does not move the faces in which the two levels are the same.

## Main results

* `HandleCalculus.exists_prism`: the triangulation of the prism.
* `HandleCalculus.exists_bijOn_superlevel`: the bijection.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

/-- The prism over a finite complex is triangulated with its vertices at the two ends over the
vertices of the complex, each face over a face. -/
theorem exists_prism {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) :
    ∃ M : SimplicialComplex ℝ (E × ℝ), M.faces.Finite ∧ M.space = L.space ×ˢ Icc (0 : ℝ) 1 ∧
      ∀ u ∈ M.faces, u.image Prod.fst ∈ L.faces ∧ ∀ z ∈ u, z.2 = 0 ∨ z.2 = 1 := by
  classical
  have hinl : InjOn (LinearMap.inl ℝ E ℝ) L.space := LinearMap.inl_injective.injOn
  set H := L.imageOfInjOn (LinearMap.inl ℝ E ℝ) hinl
  have hHs : H.space = (fun x ↦ (x, (0 : ℝ))) '' L.space := SimplicialComplex.space_imageOfInjOn ..
  have hHf : ∀ c ∈ H.faces, ∃ s ∈ L.faces, c = s.image fun x ↦ (x, (0 : ℝ)) := fun c hc ↦ by
    obtain ⟨s, hs, rfl⟩ := (SimplicialComplex.mem_faces_imageOfInjOn _ _ _).1 hc
    exact ⟨s, hs, rfl⟩
  have hH : H.faces.Finite := SimplicialComplex.finite_faces_imageOfInjOn _ _ _ hL
  have hV : H.vertices.Finite := by
    rw [vertices_eq]
    exact hH.biUnion fun c _ ↦ c.finite_toSet
  let r : E × ℝ → ℕ := fun v ↦
    if h : v ∈ hV.toFinset then (hV.toFinset.equivFin ⟨v, h⟩ : ℕ) else 0
  have hr : InjOn r H.vertices := fun a ha b hb h ↦ by
    simp only [r, dif_pos (hV.mem_toFinset.2 ha), dif_pos (hV.mem_toFinset.2 hb)] at h
    exact congrArg Subtype.val (hV.toFinset.equivFin.injective (Fin.ext h))
  let d : E × ℝ := (0, 1)
  have hd : ∀ x ∈ H.space, ∀ x' ∈ H.space, ∀ t : ℝ, x + t • d = x' → t = 0 := by
    rw [hHs]
    rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ t h
    simpa [d] using congrArg Prod.snd h
  have hconst : ∀ e : ℝ, ∀ c ∈ H.faces,
      ∃ g : E × ℝ →ᵃ[ℝ] ℝ, EqOn (fun _ ↦ e) g (convexHull ℝ (c : Set (E × ℝ))) :=
    fun e _ _ ↦ ⟨AffineMap.const ℝ (E × ℝ) e, fun _ _ ↦ rfl⟩
  have hinj := injOn_stairMap (lo := fun _ ↦ (0 : ℝ)) (hi := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) hr hd
  have hfin := finite_stairFaces hH (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) r
  refine ⟨_, SimplicialComplex.finite_faces_imageOfInjOn _ _ hinj (hfin.image _), ?_, ?_⟩
  · rw [SimplicialComplex.space_imageOfInjOn]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h0, h1, hs, -, -⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
      have hμ : weightedSum (E × ℝ) (stairWeights (E × ℝ) y) ∈ H.space :=
        image_weightedSum_space H ▸ mem_image_of_mem _ ((mem_space_onFinsupp_iff_support _ _).2
          ⟨fun h ↦ stairWeights_apply y h ▸ add_nonneg (h0 _) (h0 _),
            (coordSum_stairWeights y).trans h1, support_stairWeights h0 ▸ hs⟩)
      rw [hHs] at hμ
      obtain ⟨x, hx, he⟩ := hμ
      have hh := stairHeight_eq (lo := fun _ ↦ (0 : ℝ)) (hi := fun _ ↦ (1 : ℝ)) y
        (stairBase y.support) fun o ho ↦ Finset.mem_image_of_mem _ ho
      have hw1 : ∑ h ∈ stairBase y.support, stairWeights (E × ℝ) y h = 1 := by
        rw [← coordSum_eq_sum fun i hi ↦ Finsupp.notMem_support_iff.1
          (support_stairWeights h0 ▸ hi), coordSum_stairWeights, h1]
      rw [stairMap_eq, ← he, hh]
      simp only [mul_zero, Finset.sum_const_zero, sub_zero, mul_one, zero_add, d]
      refine mk_mem_prod (by simpa using hx) ⟨?_, ?_⟩ <;> simp only [Prod.smul_snd,
        zero_add, smul_eq_mul, mul_one]
      · exact Finset.sum_nonneg fun h _ ↦ h0 _
      · rw [← hw1]
        exact Finset.sum_le_sum fun h _ ↦ stairWeights_apply y h ▸ le_add_of_nonneg_left (h0 _)
    · rintro ⟨hx, ht⟩
      have hx' : (z.1, (0 : ℝ)) ∈ H.space := hHs ▸ mem_image_of_mem _ hx
      rw [← image_weightedSum_space H] at hx'
      obtain ⟨μ, hμ, he⟩ := hx'
      obtain ⟨y, hy, hye, -⟩ := exists_stairMap_eq (d := d) (hconst 0) (hconst 1)
        (fun _ _ ↦ zero_le_one) hr hμ ht
      refine ⟨y, hy, hye.trans ?_⟩
      rw [he]
      simp [d]
  · intro v hv
    obtain ⟨w, ⟨u, hu, rfl⟩, rfl⟩ := (SimplicialComplex.mem_faces_imageOfInjOn _ _ _).1 hv
    obtain ⟨s, hs, hsu⟩ := hHf _ hu.1
    have hpt : ∀ o ∈ u, (stairPoint d (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) o).1 = (Sum.elim id id o).1 ∧
        ((stairPoint d (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) o).2 = 0 ∨
          (stairPoint d (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) o).2 = 1) := fun o ho ↦ by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hsu ▸ Finset.mem_image_of_mem _ ho :
        Sum.elim id id o ∈ s.image fun x ↦ (x, (0 : ℝ)))
      rcases o with h | h <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at hx <;> subst hx <;>
        simp [stairPoint, d]
    have himg : (u.image fun o ↦ Finsupp.single o (1 : ℝ)).image
        (stairMap d (fun _ ↦ (0 : ℝ)) fun _ ↦ 1) =
          u.image (stairPoint d (fun _ ↦ (0 : ℝ)) fun _ ↦ 1) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun o _ ↦ by simp [stairMap]
    rw [himg]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · have : (stairBase u).image Prod.fst = s := by
        rw [hsu, Finset.image_image]
        exact Finset.image_id
      have he : u.image (Prod.fst ∘ stairPoint d (fun _ ↦ (0 : ℝ)) fun _ ↦ 1) = s :=
        (Finset.image_congr fun o ho ↦ (hpt o ho).1).trans
          (Finset.image_image.symm.trans this)
      rw [Finset.image_image]
      exact he.symm ▸ hs
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
      exact (hpt o ho).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E}

omit [DecidableEq E] in
/-- A function affine on the faces is given by its values at the vertices. -/
theorem vertexMap_eq_self {f : E → ℝ}
    (hf : ∀ s ∈ T.faces, ∃ g : E →ᴬ[ℝ] ℝ, EqOn f g (convexHull ℝ (s : Set E))) {y : E}
    (hy : y ∈ T.space) : vertexMap T f y = f y := by
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
  obtain ⟨g, hg⟩ := hf s hs
  rw [vertexMap_eq_affine hs hys fun v hv ↦ (hg (subset_convexHull ℝ _ hv)).symm, hg hys]

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- A bijection linear on chains carries each face onto itself. -/
theorem image_convexHull_of_linear {c d : Finset E → E} (hc : IsCentreMap T c)
    (hd : IsCentreMap T d) {h : E → E}
    (hlin : ∀ C : Finset (Finset E), IsFaceChain T C → ∀ l : Finset E → ℝ, (∀ r ∈ C, 0 ≤ l r) →
      ∑ r ∈ C, l r = 1 → h (∑ r ∈ C, l r • c r) = ∑ r ∈ C, l r • d r)
    {t : Finset E} (ht : t ∈ T.faces) :
    h '' convexHull ℝ (t : Set E) = convexHull ℝ (t : Set E) := by
  classical
  have hchain : ∀ {e : Finset E → E}, IsCentreMap T e →
      convexHull ℝ (t : Set E) = Canon.GluingSpines.chainSet T e {r | r ⊆ t} := fun he ↦ by
    rw [chainSet_eq_biUnion (S := {r | r ⊆ t}) he fun r hr q hq _ ↦ hq.trans hr]
    exact Subset.antisymm
      (subset_biUnion_of_mem (u := fun r : Finset E ↦ convexHull ℝ (r : Set E))
        (show t ∈ {r ∈ T.faces | r ∈ {r | r ⊆ t}} from ⟨ht, Finset.Subset.refl t⟩))
      (iUnion₂_subset fun r hr ↦ convexHull_mono (Finset.coe_subset.2 hr.2))
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [hchain hc] at hy
    obtain ⟨C, l, hC, hCt, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc hy
    rw [hlin C hC l (fun r _ ↦ hl r) hl1, hchain hd]
    exact sum_smul_mem_chainSet (h := fun r ↦ r) (by rwa [Finset.image_id']) (fun r hr ↦ hCt hr)
      (fun r _ ↦ hl r) hl1
  · rw [hchain hd] at hy
    obtain ⟨C, l, hC, hCt, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hd hy
    refine ⟨∑ r ∈ C, l r • c r, ?_, hlin C hC l (fun r _ ↦ hl r) hl1⟩
    rw [hchain hc]
    exact sum_smul_mem_chainSet (h := fun r ↦ r) (by rwa [Finset.image_id']) (fun r hr ↦ hCt hr)
      (fun r _ ↦ hl r) hl1

/-- **Matching levels.**  Two functions affine on the faces with the same vertices above a level
and none on it have superlevel sets carried onto each other by a bijection that keeps every face
and fixes those in which the two levels agree. -/
theorem exists_bijOn_superlevel (hT : T.faces.Finite) {f g : E → ℝ} {θ : ℝ}
    (hf : ∀ s ∈ T.faces, ∃ a : E →ᴬ[ℝ] ℝ, EqOn f a (convexHull ℝ (s : Set E)))
    (hg : ∀ s ∈ T.faces, ∃ a : E →ᴬ[ℝ] ℝ, EqOn g a (convexHull ℝ (s : Set E)))
    (hne : ∀ v, ({v} : Finset E) ∈ T.faces → f v ≠ θ ∧ g v ≠ θ ∧ (θ < f v ↔ θ < g v)) :
    ∃ G : E → E, IsPiecewiseAffineBijOn G T.space T.space ∧
      G '' {y ∈ T.space | θ ≤ g y} = {y ∈ T.space | θ ≤ f y} ∧
      (∀ t ∈ T.faces, G '' convexHull ℝ (t : Set E) = convexHull ℝ (t : Set E)) ∧
      ∀ t ∈ T.faces, (∀ y ∈ convexHull ℝ (t : Set E), f y = θ ↔ g y = θ) →
        EqOn G id (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨c, hc⟩ := Canon.GluingSpines.exists_isCentreMap T
  obtain ⟨df, hdf, hlf, -⟩ := exists_levelCentres hc f θ
  obtain ⟨dg, hdg, hlg, -⟩ := exists_levelCentres hc g θ
  let agree : Finset E → Prop := fun r ↦ ∀ y ∈ convexHull ℝ (r : Set E), f y = θ ↔ g y = θ
  let dg' : Finset E → E := fun r ↦ if agree r then df r else dg r
  have hdg' : IsCentreMap T dg' := fun r hr ↦ by
    simp only [dg']
    split_ifs
    exacts [hdf r hr, hdg r hr]
  have hside : ∀ r ∈ T.faces, ∀ v ∈ r, (θ < f v ↔ θ < g v) ∧ (f v < θ ↔ g v < θ) := fun r hr v hv ↦
    have h := hne v (T.down_closed hr (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))
    ⟨h.2.2, ⟨fun hlt ↦ (not_lt.1 fun h' ↦ hlt.not_gt (h.2.2.2 h')).lt_of_ne h.2.1,
      fun hlt ↦ (not_lt.1 fun h' ↦ hlt.not_gt (h.2.2.1 h')).lt_of_ne h.1⟩⟩
  have hlg' : ∀ r ∈ T.faces, (∃ a ∈ r, θ < g a) → (∃ b ∈ r, g b < θ) →
      vertexMap T g (dg' r) = θ := fun r hr ⟨a, ha, haθ⟩ ⟨b, hb, hbθ⟩ ↦ by
    simp only [dg']
    split_ifs with h
    · have hmem := openFace_subset_convexHull r (hdf r hr)
      rw [vertexMap_eq_self hg (T.convexHull_subset_space hr hmem), ← h _ hmem,
        ← vertexMap_eq_self hf (T.convexHull_subset_space hr hmem)]
      exact hlf r hr ⟨a, ha, (hside r hr a ha).1.2 haθ⟩ ⟨b, hb, (hside r hr b hb).2.2 hbθ⟩
    · exact hlg r hr ⟨a, ha, haθ⟩ ⟨b, hb, hbθ⟩
  obtain ⟨G, hG, hcell, hlin⟩ := exists_bijOn_centres_linear hT hdg' hdf
  have hsup : ∀ {P : E → ℝ} {d : Finset E → E}, IsCentreMap T d →
      (∀ s ∈ T.faces, ∃ a : E →ᴬ[ℝ] ℝ, EqOn P a (convexHull ℝ (s : Set E))) →
      (∀ v, ({v} : Finset E) ∈ T.faces → P v ≠ θ) →
      (∀ r ∈ T.faces, (∃ a ∈ r, θ < P a) → (∃ b ∈ r, P b < θ) → vertexMap T P (d r) = θ) →
      derivedNhd T d {v | θ < P v} = {y ∈ T.space | θ ≤ P y} := fun hd hP hPne hl ↦ by
    rw [derivedNhd_eq_superlevel hd hPne hl]
    exact Set.ext fun y ↦ and_congr_right fun hy ↦ by rw [vertexMap_eq_self hP hy]
  refine ⟨G, hG, ?_, fun t ht ↦ image_convexHull_of_linear hdg' hdf hlin ht,
    fun t ht h ↦ eqOn_id_of_linear hdg' hlin ht fun r hr hrt ↦ if_pos fun y hy ↦
      h y (convexHull_mono (Finset.coe_subset.2 hrt) hy)⟩
  rw [← hsup hdg' hg (fun v hv ↦ (hne v hv).2.1) hlg', ← hsup hdf hf (fun v hv ↦ (hne v hv).1) hlf,
    derivedNhd_congr (V := {v | θ < f v}) (V' := {v | θ < g v}) fun v hv ↦ (hne v hv).2.2,
    derivedNhd, derivedNhd, image_iUnion₂]
  refine iUnion₂_congr fun v _ ↦ ?_
  by_cases hv : ({v} : Finset E) ∈ T.faces
  · exact hcell _ hv
  · have he : ∀ d : Finset E → E, dualCell T d {v} = ∅ := fun d ↦
      eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨C, hC, ⟨r, hr⟩, hCv, -⟩ := mem_dualCell.1 hx
        exact hv (T.down_closed (hC.1 r hr) (hCv r hr) (Finset.singleton_nonempty v))
    rw [he, he, image_empty]

end HandleCalculus
