/-
Normal position and boundary shifts read on a model of a triangulated surface.
-/
import Canon.Bridge.Proofs.Export.Skein.ShiftedDiagram
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Export.Surface.NormalColouring

/-!
# Triangulations of a surface and of a model of it

A homeomorphism from a marked surface carries its triangulation to one of the surface when it
commutes with the maps of the faces.  Then sets in normal position with respect to the triangles
correspond to sets with face arcs, boundary tails to tails towards head vertices, and shifts off
the marked points to shifted curves.

## Main definitions

* `Export.IsTriangleModel`: the condition on the homeomorphism and the labels.

## Main results

* `Export.IsTriangleModel.hasFaceArcs_iff`
* `Export.IsTriangleModel.isShiftedCurve`, `Export.IsTriangleModel.isBoundaryShift`
-/

noncomputable section

open Set Filter Topology Function

namespace Export

open Canon Canon.IdealTriangulation Canon.Skein Canon.MarkedSurface

variable {M : Canon.MarkedSurface} {S : Type*} [TopologicalSpace S] {F E : Type*}
  {U : TopologicalSpace.Opens S}

/-- The homeomorphism `Φ` and the bijections of edges and faces carry the triangulation `T` of
the marked surface `M` to the triangulation `Δ` of the open part `U` of `S`. -/
structure IsTriangleModel (T : Canon.IdealTriangulation M)
    (Δ : Surface.IdealTriangulation U F E) (Φ : M.carrier ≃ₜ S) (eE : Fin T.numEdges ≃ E)
    (eF : Fin T.numFaces ≃ F) : Prop where
  image_eq : Φ '' (M.punctured : Set M.carrier) = U
  face_eq : ∀ f p (h : Surface.planeToTriangle p ∈ Surface.idealTriangle),
    Φ (T.face f p) = Δ.faceMap (eF f) ⟨_, h⟩
  side_eq : ∀ f k, eE (T.gluing.side f k) = Δ.side (eF f) k
  edge_eq : ∀ i, Φ '' (T.edge i).inner = Subtype.val '' Δ.edgeSet (eE i)

/-- The point of the plane with the given barycentric coordinates. -/
def trianglePlane (x : Fin 3 → ℝ) : EuclideanPlane := !₂[x 1, x 2]

lemma continuous_trianglePlane : Continuous trianglePlane := by
  unfold trianglePlane; fun_prop

lemma trianglePlane_planeToTriangle (p : EuclideanPlane) :
    trianglePlane (Surface.planeToTriangle p) = p := by
  ext i; fin_cases i <;> simp [trianglePlane, Surface.planeToTriangle]

lemma planeToTriangle_trianglePlane {x : Fin 3 → ℝ} (hx : x ∈ Surface.idealTriangle) :
    Surface.planeToTriangle (trianglePlane x) = x := by
  have h := hx.1.2
  rw [Fin.sum_univ_three] at h
  funext i
  fin_cases i <;> simp [trianglePlane, Surface.planeToTriangle]
  linarith

lemma planeToTriangle_eq_coord (p : EuclideanPlane) (k : Fin 3) :
    stdTriangleCoord k p = Surface.planeToTriangle p k := by
  fin_cases k <;> simp [stdTriangleCoord, Surface.planeToTriangle]

/-- A side of the plane triangle in coordinates. -/
lemma mem_stdTriangleSide_iff {p : EuclideanPlane} {k : Fin 3} :
    p ∈ stdTriangleSide k ↔
      Surface.planeToTriangle p ∈ Surface.idealTriangle ∧
        Surface.planeToTriangle p (k + 2) = 0 := by
  constructor
  · intro hp
    obtain ⟨t, ht, rfl⟩ := (Surface.image_planeSide k).superset hp
    rw [Surface.planeToTriangle_planeSide]
    exact ⟨Surface.sideAt_mem k ht.1 ht.2, Surface.sideAt_add_two k t⟩
  · rintro ⟨hp, h0⟩
    have he := Surface.eq_sideAt hp h0
    obtain ⟨-, hpos⟩ := Surface.idealTriangle_pos_of_side hp h0
    rw [← Surface.image_planeSide k]
    refine ⟨_, ⟨hpos, Surface.idealTriangle_lt_one hp (k + 1)⟩, ?_⟩
    rw [← trianglePlane_planeToTriangle p, he,
      ← Surface.planeToTriangle_planeSide, trianglePlane_planeToTriangle]
    simp [Surface.planeToTriangle_planeSide, Surface.sideAt_add_one]

namespace IsTriangleModel

variable {T : Canon.IdealTriangulation M} {Δ : Surface.IdealTriangulation U F E}
  {Φ : M.carrier ≃ₜ S} {eE : Fin T.numEdges ≃ E} {eF : Fin T.numFaces ≃ F}

/-- A point lies off the marked points exactly when its image lies in the open part. -/
lemma notMem_marked_iff (h : IsTriangleModel T Δ Φ eE eF) {x : M.carrier} :
    x ∉ M.marked ↔ Φ x ∈ U := by
  rw [← SetLike.mem_coe (p := U), ← h.image_eq, Φ.injective.mem_set_image]
  rfl

/-- A set in the surface less the marked points read on the model. -/
lemma preimage_inter_inner (h : IsTriangleModel T Δ Φ eE eF) (Y : Set U) (i : Fin T.numEdges) :
    (Φ ⁻¹' (Subtype.val '' Y) ∩ (T.edge i).inner).ncard = (Y ∩ Δ.edgeSet (eE i)).ncard := by
  rw [← ncard_image_of_injective _ Φ.injective, ← ncard_image_of_injective _ Subtype.val_injective,
    image_inter Φ.injective, image_preimage_eq _ Φ.surjective, h.edge_eq,
    image_inter Subtype.val_injective]

/-- An edge is in the boundary exactly when it is the side of one face only. -/
lemma isBoundary_iff (h : IsTriangleModel T Δ Φ eE eF) (f : Fin T.numFaces) (k : Fin 3) :
    (T.edge (T.side f k)).IsBoundary ↔ Δ.IsBoundaryEdge (Δ.side (eF f) k) := by
  rw [← T.gluing_isBoundaryEdge_iff, TriangleGluing.IsBoundaryEdge, ncard_eq_one,
    Surface.IdealTriangulation.IsBoundaryEdge]
  let e : Fin T.numFaces × Fin 3 ≃ F × Fin 3 := eF.prodCongr (Equiv.refl _)
  have he : ∀ p, Δ.side (e p).1 (e p).2 = Δ.side (eF f) k ↔ p ∈ T.gluing.incidences (T.side f k) :=
    fun p => by
      show Δ.side (eF p.1) p.2 = _ ↔ T.gluing.side p.1 p.2 = T.gluing.side f k
      rw [← h.side_eq, ← h.side_eq, eE.apply_eq_iff_eq]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨e p, (he p).2 (hp.superset rfl), fun q hq => ?_⟩
    obtain ⟨q, rfl⟩ := e.surjective q
    exact congrArg e (hp.subset ((he q).1 hq))
  · rintro ⟨q, hq, huniq⟩
    obtain ⟨p, rfl⟩ := e.surjective q
    exact ⟨p, Subset.antisymm (fun r hr => e.injective (huniq (e r) ((he r).2 hr)))
      (singleton_subset_iff.2 ((he p).1 hq))⟩

/-- The points of a face over a set, in barycentric coordinates. -/
lemma mem_inter_preimage_iff (h : IsTriangleModel T Δ Φ eE eF) (Y : Set U)
    (f : Fin T.numFaces) (p : EuclideanPlane) :
    p ∈ stdTriangle ∩ T.face f ⁻¹' (Φ ⁻¹' (Subtype.val '' Y)) ↔
      ∃ hp : Surface.planeToTriangle p ∈ Surface.idealTriangle,
        Δ.faceMap (eF f) ⟨_, hp⟩ ∈ Y := by
  constructor
  · rintro ⟨hp, hy⟩
    rcases Surface.planeToTriangle_mem_or_eq_vertex hp with hp' | ⟨k, rfl⟩
    · refine ⟨hp', ?_⟩
      rw [mem_preimage, mem_preimage, h.face_eq f p hp'] at hy
      exact Subtype.val_injective.mem_set_image.1 hy
    · obtain ⟨y, -, hy⟩ := hy
      exact absurd (T.face_vertex_mem_marked f k) (h.notMem_marked_iff.2 (hy ▸ y.2))
  · rintro ⟨hp, hy⟩
    refine ⟨Surface.mem_stdTriangle_iff.2 fun i => hp.1.1 i, ?_⟩
    rw [mem_preimage, mem_preimage, h.face_eq f p hp]
    exact mem_image_of_mem _ hy

/-- **Face arcs on the model are normal position with respect to the triangles.** -/
theorem hasFaceArcs_iff (h : IsTriangleModel T Δ Φ eE eF) (Y : Set U) :
    HasFaceArcs T (Φ ⁻¹' (Subtype.val '' Y)) ↔ IsTriangleNormal Δ Y := by
  constructor
  · intro H g
    obtain ⟨f, rfl⟩ := eF.surjective g
    obtain ⟨N, u, hu, hd, hcov⟩ := H f
    have hm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ hp : Surface.planeToTriangle (u i t) ∈
        Surface.idealTriangle, Δ.faceMap (eF f) ⟨_, hp⟩ ∈ Y := fun i t ht =>
      (h.mem_inter_preimage_iff Y f _).1 (hcov.superset (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
    let γ : Fin N → unitInterval → Surface.idealTriangle := fun i t => ⟨_, (hm i t t.2).1⟩
    refine ⟨N, γ, fun i => ⟨?_, fun s t e => ?_, fun t h0 h1 => ?_, ?_⟩, fun i j hij => ?_, ?_⟩
    · exact (Surface.continuous_planeToTriangle.comp
        ((hu i).continuousOn.comp_continuous continuous_subtype_val fun t => t.2)).subtype_mk _
    · refine Subtype.ext ((hu i).injOn s.2 t.2 ?_)
      rw [← trianglePlane_planeToTriangle (u i s), ← trianglePlane_planeToTriangle (u i t)]
      exact congrArg trianglePlane (congrArg Subtype.val e)
    · refine Surface.mem_stdTriangleInterior_iff.1 ((hu i).mapsTo
        ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
          lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩)
    · obtain ⟨k, l, hkl, h0, h1⟩ := (hu i).exists_sides
      exact ⟨k, l, hkl, (mem_stdTriangleSide_iff.1 h0).2, (mem_stdTriangleSide_iff.1 h1).2⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      refine (hd hij).notMem_of_mem_left (mem_image_of_mem _ s.2) ⟨t, t.2, ?_⟩
      rw [← trianglePlane_planeToTriangle (u j t), ← trianglePlane_planeToTriangle (u i s)]
      exact congrArg trianglePlane (congrArg Subtype.val e)
    · ext x
      constructor
      · intro hx
        have hx' : trianglePlane x ∈ stdTriangle ∩ T.face f ⁻¹' (Φ ⁻¹' (Subtype.val '' Y)) := by
          refine (h.mem_inter_preimage_iff Y f _).2
            ⟨(planeToTriangle_trianglePlane x.2).symm ▸ x.2, ?_⟩
          simpa only [planeToTriangle_trianglePlane x.2, mem_preimage] using hx
        obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 (hcov.subset hx')
        refine mem_iUnion.2 ⟨i, ⟨t, ht⟩, Subtype.ext ?_⟩
        show Surface.planeToTriangle (u i t) = _
        rw [e, planeToTriangle_trianglePlane x.2]
      · intro hx
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
        exact (hm i t t.2).2
  · intro H f
    obtain ⟨N, γ, hγ, hd, hcov⟩ := H (eF f)
    let u : Fin N → ℝ → EuclideanPlane := fun i t =>
      trianglePlane ((IccExtend zero_le_one (γ i) t : Surface.idealTriangle) : Fin 3 → ℝ)
    have hu : ∀ i (t : unitInterval), Surface.planeToTriangle (u i t) = (γ i t : Fin 3 → ℝ) :=
      fun i t => by
        show Surface.planeToTriangle
          (trianglePlane
            ((IccExtend zero_le_one (γ i) (t : ℝ) : Surface.idealTriangle) : Fin 3 → ℝ)) = _
        rw [IccExtend_val]
        exact planeToTriangle_trianglePlane (γ i t).2
    refine ⟨N, u, fun i => ⟨?_, fun s hs t ht e => ?_, fun t ht => ?_, ?_⟩, fun i j hij => ?_, ?_⟩
    · exact (continuous_trianglePlane.comp
        (continuous_subtype_val.comp (hγ i).1.Icc_extend')).continuousOn
    · refine congrArg Subtype.val ((hγ i).2.1 (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) (Subtype.ext ?_))
      rw [← hu i ⟨s, hs⟩, ← hu i ⟨t, ht⟩, e]
    · refine Surface.mem_stdTriangleInterior_iff.2 fun j => ?_
      rw [hu i ⟨t, Ioo_subset_Icc_self ht⟩]
      exact (hγ i).2.2.1 _ (fun e => ht.1.ne' (congrArg Subtype.val e))
        (fun e => ht.2.ne (congrArg Subtype.val e)) j
    · obtain ⟨k, l, hkl, h0, h1⟩ := (hγ i).2.2.2
      refine ⟨k, l, hkl, mem_stdTriangleSide_iff.2 ?_, mem_stdTriangleSide_iff.2 ?_⟩
      · rw [show u i 0 = u i ((0 : unitInterval) : ℝ) from rfl, hu i 0]
        exact ⟨(γ i 0).2, h0⟩
      · rw [show u i 1 = u i ((1 : unitInterval) : ℝ) from rfl, hu i 1]
        exact ⟨(γ i 1).2, h1⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
      refine (hd hij).notMem_of_mem_left (mem_range_self (⟨s, hs⟩ : unitInterval))
        ⟨⟨t, ht⟩, Subtype.ext ?_⟩
      rw [← hu i ⟨s, hs⟩, ← hu j ⟨t, ht⟩]
      exact congrArg _ e
    · ext p
      rw [h.mem_inter_preimage_iff]
      constructor
      · rintro ⟨hp, hy⟩
        obtain ⟨i, t, e⟩ := mem_iUnion.1 (hcov.subset (show (⟨_, hp⟩ : Surface.idealTriangle) ∈ _
          from hy))
        refine mem_iUnion.2 ⟨i, t, t.2, ?_⟩
        rw [← trianglePlane_planeToTriangle p, ← trianglePlane_planeToTriangle (u i t), hu, e]
      · intro hp
        obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        refine ⟨(hu i ⟨t, ht⟩).symm ▸ (γ i ⟨t, ht⟩).2, ?_⟩
        have := hcov.superset (mem_iUnion.2 ⟨i, mem_range_self (⟨t, ht⟩ : unitInterval)⟩)
        simpa only [hu i ⟨t, ht⟩, mem_preimage] using this

/-- **A tail towards a head vertex on the model is a boundary tail.** -/
theorem isBoundaryTail_iff (h : IsTriangleModel T Δ Φ eE eF) (g : ℝ → M.carrier) :
    (∃ s : Fin T.numFaces × Fin 3, (T.edge (T.side s.1 s.2)).IsBoundary ∧
      (∀ r ∈ Ioc (0 : ℝ) (1 / 3), g r ∈ (T.edge (T.side s.1 s.2)).inner) ∧
      T.IsTail g (𝓝[>] 0) s (s.2 + 1)) ↔ IsBoundaryTail Δ (fun r => Φ (g r)) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc (0 : ℝ) (1 / 3) := Ioc_mem_nhdsGT (by norm_num)
  constructor
  · rintro ⟨⟨f, m⟩, hb, hin, htail⟩
    choose! z hz hzg using fun r (hr : r ∈ Ioc (0 : ℝ) (1 / 3)) =>
      (T.face_side f m).surjOn (hin r hr)
    refine ⟨eF f, m, fun r => Surface.planeToTriangle (z r) (m + 1), (h.isBoundary_iff f m).1 hb,
      Metric.tendsto_nhds.2 fun δ hδ => ?_, fun r hr => ?_⟩
    · filter_upwards [htail δ hδ, hev] with r ⟨w, hw, hwg, hn⟩ hr
      obtain rfl := (T.face_side f m).injOn hw (hz r hr) (hwg.trans (hzg r hr).symm)
      rw [planeToTriangle_eq_coord] at hn
      have := Surface.idealTriangle_lt_one (mem_stdTriangleSide_iff.1 hw).1 (m + 1)
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    · have hp := mem_stdTriangleSide_iff.1 (hz r hr)
      refine ⟨Δ.faceMap (eF f) ⟨_, hp.1⟩, ?_, ⟨_, hp.1⟩, hp.2, rfl, rfl⟩
      rw [← h.face_eq f _ hp.1, hzg r hr]
  · rintro ⟨g', m, s, hb, hlim, hpt⟩
    obtain ⟨f, rfl⟩ := eF.surjective g'
    have hmem : ∀ r ∈ Ioc (0 : ℝ) (1 / 3), ∃ z ∈ stdTriangleSide m,
        T.face f z = g r ∧ stdTriangleCoord (m + 1) z = s r := by
      intro r hr
      obtain ⟨u, hu, x, hx0, hxs, hxu⟩ := hpt r hr
      dsimp only at hu
      have hx : Surface.planeToTriangle (trianglePlane x) ∈ Surface.idealTriangle :=
        (planeToTriangle_trianglePlane x.2).symm ▸ x.2
      refine ⟨_, mem_stdTriangleSide_iff.2
        ⟨hx, by rw [planeToTriangle_trianglePlane x.2]; exact hx0⟩, Φ.injective ?_, ?_⟩
      · rw [h.face_eq f _ hx, ← hu, ← hxu]
        congr 2
        exact Subtype.ext (planeToTriangle_trianglePlane x.2)
      · rw [planeToTriangle_eq_coord, planeToTriangle_trianglePlane x.2, hxs]
    refine ⟨(f, m), (h.isBoundary_iff f m).2 hb, fun r hr => ?_, fun δ hδ => ?_⟩
    · obtain ⟨z, hz, hzg, -⟩ := hmem r hr
      exact hzg ▸ (T.face_side f m).mapsTo hz
    · filter_upwards [Metric.tendsto_nhds.1 hlim δ hδ, hev] with r hr hr'
      obtain ⟨z, hz, hzg, hzs⟩ := hmem r hr'
      refine ⟨z, hz, hzg, ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff] at hr
      show 1 - δ < stdTriangleCoord (m + 1) z
      linarith [hr.2]

/-- The parameters of a curve in the two parts of the library. -/
lemma domain_eq_bif (l : Bool) :
    _root_.Skein.HomotopicMulticurves.MarkedCurve.domain l =
      bif !l then Icc (0 : ℝ) 1 else univ := by
  cases l <;> simp [_root_.Skein.HomotopicMulticurves.MarkedCurve.domain]

/-- Tails at both ends towards head vertices are boundary tails at both ends. -/
lemma hasHeadTails_iff (h : IsTriangleModel T Δ Φ eE eF) (y : ℝ → M.carrier) :
    HasHeadTails T y ↔ IsBoundaryTail Δ (fun t => Φ (y t)) ∧
      IsBoundaryTail Δ (fun t => Φ (y (1 - t))) := by
  refine ⟨fun hy => ⟨(h.isBoundaryTail_iff y).1 (hy false), (h.isBoundaryTail_iff _).1 (hy true)⟩,
    fun hy e => ?_⟩
  cases e
  · exact (h.isBoundaryTail_iff y).2 hy.1
  · exact (h.isBoundaryTail_iff fun r => y (1 - r)).2 hy.2

variable {n : ℕ} {loop : Fin n → Bool} {g : Fin n → ℝ → S}

/-- **A shift off the marked points, read on the model, shifts curve by curve.** -/
theorem isShiftedCurve (h : IsTriangleModel T Δ Φ eE eF) {y : Fin n → ℝ → U}
    (hy : IsBoundaryShift Δ loop g y) :
    (∀ i, IsShiftedCurve T (!loop i) (fun t => Φ.symm (g i t)) fun t => Φ.symm (y i t)) ∧
      Pairwise (Disjoint on fun i => curveImage (!loop i) fun t => Φ.symm (y i t : S)) ∧
      (⋃ i, curveImage (!loop i) fun t => Φ.symm (y i t : S)) =
        Φ ⁻¹' (Subtype.val '' ⋃ i, y i ''
          _root_.Skein.HomotopicMulticurves.MarkedCurve.domain (loop i)) := by
  obtain ⟨-, hc, hinj, hloop, harc⟩ := hy
  have hm : ∀ i t, Φ.symm (y i t : S) ∉ M.marked := fun i t =>
    h.notMem_marked_iff.2 (by rw [Φ.apply_symm_apply]; exact (y i t).2)
  refine ⟨fun i => ⟨fun hi => ?_, fun hi => ?_, fun t _ => hm i t⟩, fun i j hij => ?_, ?_⟩
  · obtain hi : loop i = false := by simpa using hi
    have hdom : ∀ {t}, t ∈ Icc (0 : ℝ) 1 →
        t ∈ _root_.Skein.HomotopicMulticurves.MarkedCurve.domain (loop i) := fun {t} ht => by
      rw [domain_eq_bif, hi]; exact ht
    refine ⟨(Φ.symm.continuous.comp continuous_subtype_val).comp_continuousOn
      ((hc i).mono fun t ht => hdom ht), fun s hs t ht e => ?_, ?_⟩
    · obtain ⟨-, e' | ⟨hl, -⟩⟩ := hinj i s (hdom hs) i t (hdom ht)
        (Subtype.ext (Φ.symm.injective e))
      exacts [e', absurd hl (by simp [hi])]
    · obtain ⟨w, H, hw, hw₀, hw₁, hHc, hH, hH'⟩ := harc i hi
      refine ⟨fun t => Φ.symm (w t), ⟨fun q => Φ.symm (H q),
        Φ.symm.continuous.comp_continuousOn hHc, fun t ht => congrArg Φ.symm (hH t ht).1,
        fun t ht => congrArg Φ.symm (hH t ht).2,
        fun s hs => ⟨congrArg Φ.symm (hH' s hs).1, congrArg Φ.symm (hH' s hs).2.1⟩,
        fun s hs t ht => h.notMem_marked_iff.2 ?_⟩, (h.hasHeadTails_iff _).2 ⟨?_, ?_⟩,
        fun v hv => ?_⟩
      · rw [Φ.apply_symm_apply]; exact (hH' s hs).2.2 t ht
      · simpa only [Φ.apply_symm_apply] using hw₀
      · simpa only [Φ.apply_symm_apply] using hw₁
      · have := hw ((v + 1) / 3) ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [show 3 * ((v + 1) / 3) - 1 = v by ring] at this
        exact congrArg Φ.symm this.symm
  · obtain hi : loop i = true := by simpa using hi
    have hdom : ∀ t, t ∈ _root_.Skein.HomotopicMulticurves.MarkedCurve.domain (loop i) :=
      fun t => by rw [domain_eq_bif, hi]; exact mem_univ t
    obtain ⟨H, hHc, hH⟩ := hloop i hi
    have hper : ∀ t, y i (t + 1) = y i t := fun t => by
      rw [← (hH (t + 1)).2.1, ← (hH t).2.1]
      exact (hH t).2.2 1 (right_mem_Icc.2 zero_le_one)
    refine ⟨(Φ.symm.continuous.comp continuous_subtype_val).comp
      (continuousOn_univ.1 ((hc i).mono fun t _ => hdom t)), fun t => by simp only [hper t],
      fun s t e => ?_, fun q => Φ.symm (H q),
      (Φ.symm.continuous.comp continuous_subtype_val).comp_continuousOn hHc,
      fun q _ => h.notMem_marked_iff.2 (by rw [Φ.apply_symm_apply]; exact (H q).2),
      fun r hr u => by simp only [(hH u).2.2 r hr], fun u => congrArg Φ.symm (hH u).1,
      fun u => congrArg (fun z : U => Φ.symm (z : S)) (hH u).2.1⟩
    obtain ⟨-, e' | ⟨-, z, hz⟩⟩ := hinj i s (hdom s) i t (hdom t)
      (Subtype.ext (Φ.symm.injective e))
    exacts [⟨0, by simp [e']⟩, ⟨z, hz⟩]
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    rw [← domain_eq_bif] at hs ht
    exact hij (hinj i s hs j t ht (Subtype.ext (Φ.symm.injective e.symm))).1
  · simp only [curveImage, ← domain_eq_bif, image_iUnion, image_image, preimage_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← Φ.image_symm, image_image]

/-- **Shifted curves on the model give a shift off the marked points.** -/
theorem isBoundaryShift (h : IsTriangleModel T Δ Φ eE eF) {x : Fin n → ℝ → M.carrier}
    (hx : ∀ i, IsShiftedCurve T (!loop i) (fun t => Φ.symm (g i t)) (x i))
    (hd : Pairwise (Disjoint on fun i => curveImage (!loop i) (x i)))
    (hg : ∀ i, loop i = false → g i 0 ∉ U ∧ g i 1 ∉ U) :
    ∃ y : Fin n → ℝ → U, IsBoundaryShift Δ loop g y ∧
      (∀ i, ∀ t ∈ _root_.Skein.HomotopicMulticurves.MarkedCurve.domain (loop i),
        (y i t : S) = Φ (x i t)) ∧
      Φ ⁻¹' (Subtype.val '' ⋃ i, y i ''
          _root_.Skein.HomotopicMulticurves.MarkedCurve.domain (loop i)) =
        ⋃ i, curveImage (!loop i) (x i) := by
  let p : Fin n → ℝ → ℝ := fun i t => bif loop i then t else projIcc 0 1 zero_le_one t
  have hp : ∀ i, ∀ t ∈ _root_.Skein.HomotopicMulticurves.MarkedCurve.domain (loop i), p i t = t :=
    fun i t ht => by
      rw [domain_eq_bif] at ht
      cases hl : loop i
      · rw [hl] at ht
        simp [p, hl, projIcc_of_mem _ (show t ∈ Icc (0 : ℝ) 1 from ht)]
      · simp [p, hl]
  have hp' : ∀ i t, p i t ∈ bif !loop i then Icc (0 : ℝ) 1 else univ := fun i t => by
    cases hl : loop i
    · simp [p, hl]
    · simp
  let y : Fin n → ℝ → U := fun i t =>
    ⟨Φ (x i (p i t)), h.notMem_marked_iff.1 ((hx i).notMem_marked _ (hp' i t))⟩
  have hy : ∀ i, ∀ t ∈ _root_.Skein.HomotopicMulticurves.MarkedCurve.domain (loop i),
      (y i t : S) = Φ (x i t) := fun i t ht => by simp only [y, hp i t ht]
  refine ⟨y, ⟨hg, fun i => ?_, fun i s hs j t ht e => ?_, fun i hi => ?_, fun i hi => ?_⟩, hy, ?_⟩
  · have hxc : ContinuousOn (x i)
        (_root_.Skein.HomotopicMulticurves.MarkedCurve.domain (loop i)) := by
      rw [domain_eq_bif]
      cases hl : loop i
      · exact ((hx i).arc (by simp [hl])).1
      · exact ((hx i).loop (by simp [hl])).1.continuousOn
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((Φ.continuous.comp_continuousOn hxc).congr fun t ht => hy i t ht)
  · have e' := congrArg Subtype.val e
    rw [hy i s hs, hy j t ht] at e'
    have e'' := Φ.injective e'
    rw [domain_eq_bif] at hs ht
    obtain rfl : i = j := by_contra fun hne =>
      (hd hne).notMem_of_mem_left ⟨s, hs, rfl⟩ ⟨t, ht, e''.symm⟩
    refine ⟨rfl, ?_⟩
    cases hl : loop i
    · rw [hl] at hs ht
      exact .inl (((hx i).arc (by simp [hl])).2.1 hs ht e'')
    · exact .inr ⟨rfl, ((hx i).loop (by simp [hl])).2.2.1 s t e''⟩
  · obtain ⟨-, hper, -, H, hHc, hHm, hHp, h0, h1⟩ := (hx i).loop (by simp [hi])
    have hq : ∀ q : ℝ × ℝ, ((projIcc 0 1 zero_le_one q.1 : ℝ), q.2) ∈
        Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun q => ⟨(projIcc 0 1 zero_le_one q.1).2, trivial⟩
    refine ⟨fun q => ⟨Φ (H ((projIcc 0 1 zero_le_one q.1 : ℝ), q.2)),
      h.notMem_marked_iff.1 (hHm _ (hq q))⟩, ?_, fun t => ⟨?_, Subtype.ext ?_, fun s hs => ?_⟩⟩
    · exact (Continuous.subtype_mk (Φ.continuous.comp (hHc.comp_continuous (by fun_prop) hq))
        _).continuousOn
    · show Φ (H (_, t)) = g i t
      rw [projIcc_left, h0, Φ.apply_symm_apply]
    · show Φ (H (_, t)) = (y i t : S)
      rw [projIcc_right, h1, hy i t (by rw [domain_eq_bif, hi]; exact mem_univ t)]
    · simp only [hHp _ (projIcc 0 1 zero_le_one s).2]
  · obtain ⟨-, -, w, ⟨H, hHc, hH₀, hH₁, hHe, hHm⟩, ht, he⟩ := (hx i).arc (by simp [hi])
    obtain ⟨hw₀, hw₁⟩ := (h.hasHeadTails_iff w).1 ht
    refine ⟨fun t => Φ (w t), fun q => Φ (H q), fun t ht' => ?_, hw₀, hw₁,
      Φ.continuous.comp_continuousOn hHc, fun t ht' => ⟨?_, congrArg Φ (hH₁ t ht')⟩,
      fun s hs => ⟨?_, ?_, fun t ht' => h.notMem_marked_iff.1 (hHm s hs t ht')⟩⟩
    · have hv : 3 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have := he hv
      simp only [show (3 * t - 1 + 1) / 3 = t by ring] at this
      rw [hy i _ (by rw [domain_eq_bif, hi]; exact hv), this]
    · dsimp only
      rw [hH₀ t ht', Φ.apply_symm_apply]
    · dsimp only
      rw [(hHe s hs).1, Φ.apply_symm_apply]
    · dsimp only
      rw [(hHe s hs).2, Φ.apply_symm_apply]
  · simp only [curveImage, ← domain_eq_bif, image_iUnion, image_image, preimage_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← Φ.image_symm, image_image]
    exact image_congr fun t ht => by rw [hy i t ht, Φ.symm_apply_apply]

end IsTriangleModel

end Export

end
