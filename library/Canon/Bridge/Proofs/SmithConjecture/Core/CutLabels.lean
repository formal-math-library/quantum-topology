/-
The pattern of a disc with essential rim has no labels.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.DiscClass
import Canon.Other.Proofs.Lemmas.Manifold.PL.RimWalk
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscPattern

/-!
# The rim of a disc cut by a triangulation

Labels of the points of the pattern of a disc, transported along the arcs in the boundary by the
classes of segments, extend to a potential on the rim of the disc. So when the rim is essential in
the boundary there are none.

## Main results

* `SmithConjecture.exists_rim_potential`: labels give a potential on the rim.
* `SmithConjecture.exists_forall_not_isRimLabel`: an essential rim has no labels.
-/

open Set Topology Geometry

noncomputable section

namespace SmithConjecture

open Canon Canon.TriangleSurface Exchange
open Canon.Triangulation (convex_closedSimplex closedSimplex_subset_plBoundary unitVertex_mem)

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}
  {K' : SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
  {h : (Fin T.numVertices → ℝ) → ℝ} {D : Set (Fin T.numVertices → ℝ)}

/-- The ends of a segment of a face that lies in the rim are in one segment of the rim. -/
theorem exists_common_rimLink (C : T.IsDiscCut K' h D) {t : Finset (Fin T.numVertices → ℝ)}
    (ht : t ∈ K'.faces) {u v : Fin T.numVertices → ℝ}
    (hu : u ∈ convexHull ℝ (t : Set (Fin T.numVertices → ℝ)))
    (hv : v ∈ convexHull ℝ (t : Set (Fin T.numVertices → ℝ)))
    (huv : segment ℝ u v ⊆ D ∩ plBoundary 3 T.geometricComplex.space) :
    ∃ τ ∈ C.rimLinks, u ∈ zeroCell K' h τ ∧ v ∈ zeroCell K' h τ := by
  classical
  set m := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v with hm
  have hmseg : m ∈ segment ℝ u v :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨τ, hτ, hmτ⟩ := C.mem_rim_iff.1 (huv hmseg)
  obtain ⟨hτK, -, -⟩ := C.piece.mem_faces.1
    (let ⟨_, _, hl⟩ := hτ; (C.mem_links.1 hl).1)
  obtain ⟨σ, hσt, hσne, hmσ⟩ :=
    exists_mem_openFace ((convex_convexHull ℝ _).segment_subset hu hv hmseg)
  have hσ := K'.down_closed ht hσt hσne
  have hστ := face_subset_of_mem hσ hτK hmσ hmτ.1
  obtain ⟨a₀, -, a₁, a₂⟩ := bary_spec ht hu
  obtain ⟨b₀, -, b₁, b₂⟩ := bary_spec ht hv
  have havg : ∀ y ∈ t, bary K' y m = (bary K' y u + bary K' y v) / 2 := fun y hy ↦ by
    have e : m = ∑ z ∈ t, ((bary K' z u + bary K' z v) / 2) • z := by
      rw [Finset.sum_congr rfl fun z _ ↦ show ((bary K' z u + bary K' z v) / 2) • z =
          (1 / 2 : ℝ) • (bary K' z u • z) + (1 / 2 : ℝ) • (bary K' z v • z) by
          rw [smul_smul, smul_smul, ← add_smul]; ring_nf,
        Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, a₂, b₂]
    rw [e, bary_eq ht (fun z _ ↦ by linarith [a₀ z, b₀ z]) (by
      rw [← Finset.sum_div, Finset.sum_add_distrib, a₁, b₁]; norm_num)]
    simp [hy]
  have hzero : ∀ y ∈ t, y ∉ σ → bary K' y u = 0 ∧ bary K' y v = 0 := fun y hy hyσ ↦ by
    have := (bary_spec hσ (openFace_subset_convexHull σ hmσ)).2.1 y hyσ
    rw [havg y hy] at this
    constructor <;> linarith [a₀ y, b₀ y]
  have hmem : ∀ {w}, segment ℝ u v w → w ∈ convexHull ℝ (t : Set (Fin T.numVertices → ℝ)) →
      (∀ y ∈ t, y ∉ σ → bary K' y w = 0) → w ∈ zeroCell K' h τ := fun {w} hw hwt h0 ↦ by
    obtain ⟨c₀, -, c₁, c₂⟩ := bary_spec ht hwt
    refine ⟨convexHull_mono (Finset.coe_subset.2 hστ) (Finset.mem_convexHull'.2
      ⟨fun y ↦ bary K' y w, fun y _ ↦ c₀ y, ?_, ?_⟩), (C.piece.mem_space (huv hw).1).2⟩
    · rwa [Finset.sum_subset hσt fun y hy hyσ ↦ h0 y hy hyσ]
    · rwa [Finset.sum_subset hσt fun y hy hyσ ↦ by simp [h0 y hy hyσ]]
  exact ⟨τ, hτ, hmem (left_mem_segment ℝ u v) hu fun y hy hy' ↦ (hzero y hy hy').1,
    hmem (right_mem_segment ℝ u v) hv fun y hy hy' ↦ (hzero y hy hy').2⟩

/-- Labels of the pattern of a cut give a potential on the segments of its rim, for any values
multiplicative on the boundary triangles. -/
theorem exists_rim_potential (C : T.IsDiscCut K' h D) {G : Type*} [Group G]
    {ℓ : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) → G}
    (hℓ : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ a ∈ closedSimplex F,
      ∀ b ∈ closedSimplex F, ∀ c ∈ closedSimplex F, ℓ a b * ℓ b c = ℓ a c)
    {f : Finset (Fin T.numVertices) × ℤ → G}
    (hf : IsRimLabel C.pattern (fun a b ↦ ℓ (unitVertex a) (unitVertex b)) f) :
    ∃ H : (Fin T.numVertices → ℝ) → G, ∀ τ ∈ C.rimLinks, ∀ u ∈ zeroCell K' h τ,
      ∀ v ∈ zeroCell K' h τ, H v = H u * ℓ u v := by
  classical
  let base : Finset (Fin T.numVertices) → Fin T.numVertices → ℝ := fun s ↦
    if hs : s.Nonempty then unitVertex (s.min' hs) else 0
  let atPoint : Finset (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) → G := fun r z ↦
    f (C.pointOf r) * ℓ (base (T.carrier r)) z
  let val : Finset (Fin T.numVertices) → Finset (Fin T.numVertices → ℝ) →
      (Fin T.numVertices → ℝ) → G := fun F b z ↦
    if hr : ∃ r, C.Joined F b r ∧ T.carrier r ≠ F then atPoint hr.choose z
    else ℓ (base F) z
  have hbase : ∀ {s F : Finset (Fin T.numVertices)}, s.Nonempty → s ⊆ F →
      base s ∈ closedSimplex F := fun {s F} hs hsF ↦ by
    simp only [base, dif_pos hs]
    exact unitVertex_mem (hsF (s.min'_mem hs))
  have hrim : ∀ {F r}, T.tetraComplex.IsBoundaryTriangle F → r ∈ C.nodes F → T.carrier r ≠ F →
      (T.carrier r).Nonempty ∧ base (T.carrier r) ∈ closedSimplex F := fun {F r} hF hr hne ↦ by
    have hn : (T.carrier r).Nonempty :=
      Finset.card_pos.1 (by rw [C.card_carrier_of_rim hF.1 hr hne]; norm_num)
    exact ⟨hn, hbase hn (C.mem_nodes.1 hr).2.2⟩
  -- every end gives the value
  have hval : ∀ {F b r z}, T.tetraComplex.IsBoundaryTriangle F → z ∈ closedSimplex F →
      C.Joined F b r → T.carrier r ≠ F → val F b z = atPoint r z := by
    intro F b r z hF hz hj hr
    have hex : ∃ r, C.Joined F b r ∧ T.carrier r ≠ F := ⟨r, hj, hr⟩
    simp only [val, dif_pos hex]
    obtain ⟨hj', hr'⟩ := hex.choose_spec
    generalize hex.choose = r' at hj' hr'
    rcases C.eq_or_eq_endAt hF.1 hr hr' (C.joined_trans (C.joined_symm hj) hj') with rfl | rfl
    · rfl
    have hrn := hj.2.1
    have hrn' := hj'.2.1
    obtain ⟨hn, hb⟩ := hrim hF hrn hr
    obtain ⟨hn', hb'⟩ := hrim hF hrn' hr'
    have hi : C.pattern.IsIncidence F (C.pointOf r) :=
      ⟨hF.1, C.pointOf_mem_edgePoints hF.1 hrn hr, (C.mem_nodes.1 hrn).2.2⟩
    have hp : C.pattern.partner F (C.pointOf r) = C.pointOf (C.endAt F r) := by
      show C.pointOf (C.endAt F (C.cellOf (C.pointOf r))) = _
      rw [C.cellOf_pointOf (C.mem_nodes.1 hrn).1 (C.mem_nodes.1 hrn).2.1
        (C.card_carrier_of_rim hF.1 hrn hr)]
    have e := hf F _ hi hF _ _ ((T.carrier r).isLeast_min' hn)
      (by rw [hp]; exact (T.carrier (C.endAt F r)).isLeast_min' hn')
    rw [hp] at e
    simp only [atPoint, e, base, dif_pos hn, dif_pos hn', mul_assoc]
    simp only [base, dif_pos hn] at hb
    simp only [base, dif_pos hn'] at hb'
    rw [hℓ F hF _ hb _ hb' z hz]
  -- the value along one segment
  have hvalmul : ∀ {F b u v}, T.tetraComplex.IsBoundaryTriangle F → u ∈ closedSimplex F →
      v ∈ closedSimplex F → val F b v = val F b u * ℓ u v := by
    intro F b u v hF hu hv
    by_cases hr : ∃ r, C.Joined F b r ∧ T.carrier r ≠ F
    · simp only [val, dif_pos hr, atPoint, mul_assoc]
      rw [hℓ F hF _ (hrim hF hr.choose_spec.1.2.1 hr.choose_spec.2).2 u hu v hv]
    · simp only [val, dif_neg hr]
      rw [hℓ F hF _ (hbase (Finset.card_pos.1 (by
        rw [TetraComplex.card_of_mem_triangles hF.1]; norm_num)) subset_rfl) u hu v hv]
  let Holds : (Fin T.numVertices → ℝ) → Finset (Fin T.numVertices) ×
      Finset (Fin T.numVertices → ℝ) × Finset (Fin T.numVertices → ℝ) → Prop := fun z q ↦
    T.tetraComplex.IsBoundaryTriangle q.1 ∧ q.2.1 ∈ C.links q.1 ∧ q.2.2 ∈ C.nodes q.1 ∧
      q.2.2 ⊆ q.2.1 ∧ z ∈ zeroCell K' h q.2.1
  have hmem : ∀ {z q}, Holds z q → z ∈ closedSimplex q.1 := fun {z q} ⟨_, hl, _, _, hz⟩ ↦
    C.convexHull_subset_of_carrier_subset (C.piece.mem_faces.1 (C.mem_links.1 hl).1).1
      (C.mem_links.1 hl).2.2.subset hz.1
  have hwell : ∀ {z q q'}, Holds z q → Holds z q' → val q.1 q.2.2 z = val q'.1 q'.2.2 z := by
    rintro z ⟨F, τ, b⟩ ⟨F', τ', b'⟩ hq hq'
    have hzF := hmem hq
    have hzF' := hmem hq'
    obtain ⟨hF, hl, hb, hbτ, hz⟩ := hq
    obtain ⟨hF', hl', hb', hbτ', hz'⟩ := hq'
    by_cases hFF : F = F'
    · subst hFF
      have hbb := C.joined_of_meet hl hl' hz hz' hb hbτ hb' hbτ'
      by_cases hr : ∃ r, C.Joined F b r ∧ T.carrier r ≠ F
      · obtain ⟨r, hj, hne⟩ := hr
        rw [hval hF hzF hj hne, hval hF hzF (C.joined_trans (C.joined_symm hbb) hj) hne]
      · have hr' : ¬ ∃ r, C.Joined F b' r ∧ T.carrier r ≠ F := fun ⟨r, hj, hne⟩ ↦
          hr ⟨r, C.joined_trans hbb hj, hne⟩
        simp only [val, dif_neg hr, dif_neg hr']
    · obtain ⟨σ, hσ, hσ', hne, hne', hστ, hστ', -⟩ :=
        C.exists_rim_of_meet hF.1 hF'.1 hFF hl hl' hz hz'
      rw [hval hF hzF (C.joined_of_link hl hbτ hστ hb hσ) hne,
        hval hF' hzF' (C.joined_of_link hl' hbτ' hστ' hb' hσ') hne']
  let H : (Fin T.numVertices → ℝ) → G := fun z ↦
    if hz : ∃ q, Holds z q then val hz.choose.1 hz.choose.2.2 z else 1
  refine ⟨H, fun τ hτ u hu v hv ↦ ?_⟩
  obtain ⟨F, hF, hl⟩ := hτ
  obtain ⟨b, hbτ, hb₂, hbc⟩ := (C.piece.mem_faces.1 (C.mem_links.1 hl).1).2.1.exists_edge
  have hb := C.mem_nodes_of_link hl hbτ hb₂ hbc
  have hq : ∀ {z}, z ∈ zeroCell K' h τ → Holds z (F, τ, b) := fun hz ↦ ⟨hF, hl, hb, hbτ, hz⟩
  have hH : ∀ {z}, z ∈ zeroCell K' h τ → H z = val F b z := fun {z} hz ↦ by
    have hex : ∃ q, Holds z q := ⟨_, hq hz⟩
    simp only [H, dif_pos hex]
    exact hwell hex.choose_spec (hq hz)
  rw [hH hu, hH hv, hvalmul hF (hmem (hq hu)) (hmem (hq hv))]

/-- **An essential rim has no labels**: over some base point the classes of segments admit no
labels of the points of the pattern of the disc. -/
theorem exists_forall_not_isRimLabel (C : T.IsDiscCut K' h D)
    {j : (Fin 2 → ℝ) → Fin T.numVertices → ℝ}
    (hj : IsPLDiscIn T.geometricComplex.space (plBoundary 3 T.geometricComplex.space) j)
    (hD : j '' plBall 2 = D)
    (hess : IsEssential (plBoundary 3 T.geometricComplex.space) (ContinuousMap.id _)
      (j '' plSphere 1)) :
    ∃ y₀, ∀ f, ¬ IsRimLabel C.pattern (fun a b ↦ rimLabel y₀
      (ContinuousMap.id (plBoundary 3 T.geometricComplex.space)) (unitVertex a) (unitVertex b))
        f := by
  classical
  set R := plBoundary 3 T.geometricComplex.space
  set S := D ∩ R
  have hSR : S ⊆ R := inter_subset_right
  have hsph : j '' plSphere 1 = S := by rw [← hj.inter_plBoundary, hD]
  let ι : C(S, R) := ⟨Set.inclusion hSR, continuous_inclusion hSR⟩
  have hjS : ∀ w : plSphere 1, j w ∈ S := fun w ↦ hsph ▸ mem_image_of_mem j w.2
  obtain ⟨K'', y₀, l, -, hsub, hl, hprod⟩ := exists_walk_of_rim C.piece.finite
    hj.isPiecewiseAffineOn (fun w hw ↦ C.isSubdivision.space_eq.symm ▸ hj.mapsTo hw) ι hjS
    fun δ hδ ↦ hess.not_nullhomotopic (isCompact_plSphere 1)
      (hj.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1))
      (hj.injOn.mono (plSphere_subset_plBall 1)) (fun w ↦ hSR (hjS w)) fun w ↦ hδ w
  refine ⟨y₀, fun f hf ↦ hprod ?_⟩
  obtain ⟨H, hH⟩ := exists_rim_potential C (ℓ := rimLabel y₀ (ContinuousMap.id R))
    (fun F hF a ha b hb c hc ↦ rimLabel_mul
    (ContinuousMap.id R) (convex_closedSimplex F) (closedSimplex_subset_plBoundary C.manifold hF)
    ha hb hc) hf
  have hstep : ∀ p ∈ cyclicPairs l,
      rimLabel y₀ ι p.1 p.2 = (H p.1)⁻¹ * 1 * H p.2 := fun p hp ↦ by
    obtain ⟨⟨s, hs, h₁, h₂⟩, hseg⟩ := hl p hp
    obtain ⟨t, ht, hst⟩ := hsub.exists_face s hs
    obtain ⟨τ, hτ, hu, hv⟩ := exists_common_rimLink C ht (hst h₁) (hst h₂) hseg
    have := rimLabel_comp (y₀ := y₀) (ContinuousMap.id R) ι (f := id) (fun w ↦ rfl)
      (segment_symm ℝ p.1 p.2 ▸ hseg) (g := ContinuousAffineMap.id ℝ (Fin T.numVertices → ℝ))
      fun z _ ↦ rfl
    rw [ContinuousMap.id_comp] at this
    rw [this, mul_one, hH τ hτ _ hu _ hv, inv_mul_cancel_left]
    rfl
  obtain _ | ⟨x, t⟩ := l
  · simp [rimProd, cyclicPairs]
  rw [rimProd_cons, List.cons_append, pathProd_conj (fun _ _ ↦ 1) _ H x (t ++ [x])
    fun p hp ↦ hstep p ((congrArg (p ∈ ·) (zip_closed x t)).mp hp)]
  have hone : ∀ q : List (Fin T.numVertices → ℝ),
      pathProd (fun _ _ ↦ (1 : FundamentalGroup R y₀)) q = 1 := fun q ↦ by
    induction q with
    | nil => rfl
    | cons a q ih =>
      cases q with
      | nil => rfl
      | cons b q => rw [pathProd, ih, one_mul]
  rw [hone, List.getLast_cons (by simp), List.getLast_append_singleton, mul_one, inv_mul_cancel]

end SmithConjecture
