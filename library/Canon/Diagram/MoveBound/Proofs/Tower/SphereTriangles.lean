/-
The triangles of a complex whose space is a sphere.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkEuler
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The triangles of a triangulated sphere

A complex in a vector space whose space is a sphere is coned to a point of one dimension higher.
The cone is a three-ball with the apex inside, so the complex is the link of an interior vertex:
its triangles form a closed connected surface of Euler characteristic two, and every face of the
complex lies in a triangle.

## Main results

* `LowDimensionalTopology.Tower.exists_sphereTriangles`: the triangles.
-/

open Set Metric Topology Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The apex of a cone. -/
def coneApex (V : Type*) [Zero V] : V × ℝ := (0, 1)

/-- The faces of the cone on a family: those of the family at height zero, and these with the
apex. -/
def coneFaces [DecidableEq V] (T : Finset (Finset V)) : Set (Finset (V × ℝ)) :=
  {f | ∃ s ∈ insert ∅ T, f = s.image (LinearMap.inl ℝ V ℝ) ∨
    f = insert (coneApex V) (s.image (LinearMap.inl ℝ V ℝ))}

/-- The apex is at height one. -/
theorem coneApex_notMem [DecidableEq V] (s : Finset V) :
    coneApex V ∉ s.image (LinearMap.inl ℝ V ℝ) := by
  simp [coneApex, Prod.ext_iff]

/-- A point of a cone on a simplex is the apex or a point of a segment to the simplex. -/
theorem eq_apex_or_of_mem_hull {s : Finset V} {x : V × ℝ}
    (hx : x ∈ convexHull ℝ (insert (coneApex V) (LinearMap.inl ℝ V ℝ '' (s : Set V)))) :
    x = coneApex V ∨ ∃ c ∈ Ioc (0 : ℝ) 1, ∃ y ∈ convexHull ℝ (s : Set V), x = (c • y, 1 - c) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.coe_empty, image_empty, insert_empty_eq, convexHull_singleton] at hx
    exact Or.inl hx
  rw [convexHull_insert (hs.to_set.image _), ← LinearMap.image_convexHull,
    convexJoin_singleton_left] at hx
  obtain ⟨_, ⟨y, hy, rfl⟩, p, q, hp, hq, hpq, rfl⟩ := mem_iUnion₂.1 hx
  rcases hq.eq_or_lt with rfl | hq0
  · exact Or.inl (by rw [add_zero] at hpq; simp [hpq])
  · exact Or.inr ⟨q, ⟨hq0, by linarith⟩, y, hy, by
      simp [coneApex, eq_sub_iff_add_eq.2 hpq]⟩

/-- A point of a segment to a simplex is in the cone on it. -/
theorem mk_mem_hull {s : Finset V} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {y : V}
    (hy : y ∈ convexHull ℝ (s : Set V)) :
    (c • y, 1 - c) ∈ convexHull ℝ (insert (coneApex V) (LinearMap.inl ℝ V ℝ '' (s : Set V))) := by
  have h1 : LinearMap.inl ℝ V ℝ y ∈
      convexHull ℝ (insert (coneApex V) (LinearMap.inl ℝ V ℝ '' (s : Set V))) := by
    refine convexHull_mono (subset_insert _ _) ?_
    rw [← LinearMap.image_convexHull]
    exact mem_image_of_mem _ hy
  refine Convex.segment_subset (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (mem_insert _ _)) h1 ⟨1 - c, c, sub_nonneg.2 hc.2, hc.1, by ring, ?_⟩
  simp [coneApex]

section ConeMap

variable {X : Set V} (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The cone on a set homeomorphic to the sphere, with the ball as parameters. -/
def coneMap (z : EuclideanSpace ℝ (Fin 3)) : V × ℝ :=
  (if hz : z = 0 then 0 else ‖z‖ • (e.symm ⟨‖z‖⁻¹ • z, by simp [norm_smul, hz]⟩ : V), 1 - ‖z‖)

/-- The centre goes to the apex. -/
theorem coneMap_zero : coneMap e 0 = coneApex V := by
  simp [coneMap, coneApex]

/-- The parameters of a point of a segment. -/
theorem coneMap_smul (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {c : ℝ} (hc : 0 < c) :
    coneMap e (c • (u : EuclideanSpace ℝ (Fin 3))) = (c • (e.symm u : V), 1 - c) := by
  have hn : ‖c • (u : EuclideanSpace ℝ (Fin 3))‖ = c := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hc.le]
  have hne : c • (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    norm_ne_zero_iff.1 (hn.symm ▸ hc.ne')
  simp only [coneMap, dif_neg hne, hn, inv_smul_smul₀ hc.ne', Subtype.coe_eta]

/-- The cone map is continuous. -/
theorem continuous_coneMap : Continuous (coneMap e) := by
  have := e.symm.compactSpace
  obtain ⟨M, hM⟩ := (isCompact_iff_compactSpace.2 this : IsCompact X).isBounded.exists_norm_le
  refine Continuous.prodMk (continuous_iff_continuousAt.2 fun z => ?_) (by fun_prop)
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, dif_pos rfl]
    refine squeeze_zero_norm (a := fun y => ‖y‖ * max M 0) (fun y => ?_) ?_
    · split_ifs with hy
      · simp [hy]
      · rw [norm_smul, norm_norm]
        exact mul_le_mul_of_nonneg_left ((hM _ (Subtype.coe_prop _)).trans (le_max_left _ _))
          (norm_nonneg y)
    · simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 3))).mul_const (max M 0)
  · refine ContinuousOn.continuousAt ?_ (isOpen_compl_singleton.mem_nhds hz)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hu : Continuous fun y : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
        (⟨‖(y : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (y : EuclideanSpace ℝ (Fin 3)),
          by simp [norm_smul, norm_ne_zero_iff.2 (show y.1 ≠ 0 from y.2)]⟩ :
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀ fun y =>
        norm_ne_zero_iff.2 y.2).smul continuous_subtype_val) _
    refine (continuous_subtype_val.norm.smul
      ((continuous_subtype_val.comp e.symm.continuous).comp hu)).congr fun y => ?_
    simp only [Pi.smul_apply', Function.comp_apply, Set.domRestrict_apply,
      dif_neg (show y.1 ≠ 0 from y.2)]

/-- A parameter is a multiple of a point of the sphere. -/
theorem exists_sphere_smul {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, z = ‖z‖ • (u : EuclideanSpace ℝ (Fin 3)) :=
  ⟨⟨‖z‖⁻¹ • z, by simp [norm_smul, hz]⟩, (smul_inv_smul₀ (norm_ne_zero_iff.2 hz) z).symm⟩

/-- Different parameters give different points of the cone. -/
theorem coneMap_injective : Function.Injective (coneMap e) := by
  intro z w h
  have hn : ‖z‖ = ‖w‖ := by simpa [coneMap] using congrArg Prod.snd h
  rcases eq_or_ne z 0 with rfl | hz
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  have hw : w ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 hz)
  obtain ⟨u, hu⟩ := exists_sphere_smul hz
  obtain ⟨v, hv⟩ := exists_sphere_smul hw
  rw [← hn] at hv
  rw [hu, hv, coneMap_smul e u (norm_pos_iff.2 hz), coneMap_smul e v (norm_pos_iff.2 hz),
    Prod.ext_iff] at h
  rw [hu, hv, e.symm.injective (Subtype.ext (smul_right_injective V (norm_ne_zero_iff.2 hz) h.1))]

/-- The cone map takes the ball onto the segments from the apex to the set. -/
theorem image_coneMap :
    coneMap e '' closedBall 0 1 =
      {coneApex V} ∪ (fun p : ℝ × V => (p.1 • p.2, 1 - p.1)) '' (Ioc 0 1 ×ˢ X) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl (coneMap_zero e)
    · obtain ⟨u, hu⟩ := exists_sphere_smul hz0
      rw [hu, coneMap_smul e u (norm_pos_iff.2 hz0)]
      exact Or.inr ⟨(‖z‖, (e.symm u : V)),
        ⟨⟨norm_pos_iff.2 hz0, mem_closedBall_zero_iff.1 hz⟩, Subtype.coe_prop _⟩, rfl⟩
  · rintro _ (rfl | ⟨⟨c, y⟩, ⟨hc, hy⟩, rfl⟩)
    · exact ⟨0, mem_closedBall_self zero_le_one, coneMap_zero e⟩
    · refine ⟨c • (e ⟨y, hy⟩ : EuclideanSpace ℝ (Fin 3)), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 (e ⟨y, hy⟩).2, mul_one,
          Real.norm_of_nonneg hc.1.le]
        exact hc.2
      · rw [coneMap_smul e _ hc.1, e.symm_apply_apply]

/-- The cone on a set homeomorphic to the sphere is a ball, the apex at the centre. -/
theorem exists_homeomorph_cone (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {Y : Set (V × ℝ)}
    (hY : Y = {coneApex V} ∪ (fun p : ℝ × V => (p.1 • p.2, 1 - p.1)) '' (Ioc 0 1 ×ˢ X)) :
    ∃ h : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ Y,
      (h ⟨0, mem_closedBall_self zero_le_one⟩ : V × ℝ) = coneApex V := by
  have him : coneMap e '' closedBall 0 1 = Y := (image_coneMap e).trans hY.symm
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let G : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y :=
    fun z => ⟨coneMap e z, him.subset (mem_image_of_mem _ z.2)⟩
  have hG : Continuous G := ((continuous_coneMap e).comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective G :=
    ⟨fun z w h => Subtype.ext (coneMap_injective e (congrArg Subtype.val h)), fun ⟨y, hy⟩ =>
      let ⟨z, hz, he⟩ := him.superset hy
      ⟨⟨z, hz⟩, Subtype.ext he⟩⟩
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨hG, hbij⟩).homeomorph G, coneMap_zero e⟩

end ConeMap

variable [DecidableEq V] {T : Finset (Finset V)}

/-- A face of the cone. -/
theorem mem_coneFaces_cases {f : Finset (V × ℝ)} (hf : f ∈ coneFaces T) :
    ∃ s ∈ insert ∅ T, s.image (LinearMap.inl ℝ V ℝ) ⊆ f ∧
      f ⊆ insert (coneApex V) (s.image (LinearMap.inl ℝ V ℝ)) := by
  obtain ⟨s, hs, rfl | rfl⟩ := hf
  exacts [⟨s, hs, subset_rfl, Finset.subset_insert _ _⟩, ⟨s, hs, Finset.subset_insert _ _,
    subset_rfl⟩]

/-- The faces of the cone meet in common faces. -/
theorem coneFaces_inter (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set V) ∩
      convexHull ℝ (u : Set V) ⊆ convexHull ℝ ((s : Set V) ∩ u))
    {f g : Finset (V × ℝ)} (hf : f ∈ coneFaces T) (hg : g ∈ coneFaces T) :
    convexHull ℝ (f : Set (V × ℝ)) ∩ convexHull ℝ (g : Set (V × ℝ)) ⊆
      convexHull ℝ ((f : Set (V × ℝ)) ∩ g) := by
  obtain ⟨s, hs, hsf, hfs⟩ := mem_coneFaces_cases hf
  obtain ⟨u, hu, hug, hgu⟩ := mem_coneFaces_cases hg
  -- a point with an apex weight lies in a face with the apex
  have hapex : ∀ {h : Finset (V × ℝ)} {w : Finset V},
      h ⊆ insert (coneApex V) (w.image (LinearMap.inl ℝ V ℝ)) →
      ∀ x ∈ convexHull ℝ (h : Set (V × ℝ)), x.2 ≠ 0 → coneApex V ∈ h := by
    intro h w hw x hx hx2
    by_contra hn
    have : (h : Set (V × ℝ)) ⊆ {z | z.2 = 0} := fun z hz => by
      rcases Finset.mem_insert.1 (hw hz) with rfl | hz'
      · exact absurd hz hn
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz'
        rfl
    exact hx2 (convexHull_min this
      (convex_hyperplane (LinearMap.snd ℝ V ℝ).isLinear 0) hx)
  rintro x ⟨hxf, hxg⟩
  have hsplit : ∀ {h : Finset (V × ℝ)} {w : Finset V},
      h ⊆ insert (coneApex V) (w.image (LinearMap.inl ℝ V ℝ)) →
      x ∈ convexHull ℝ (h : Set (V × ℝ)) →
      x = coneApex V ∨ ∃ c ∈ Ioc (0 : ℝ) 1, ∃ y ∈ convexHull ℝ (w : Set V), x = (c • y, 1 - c) :=
    fun hw hx => eq_apex_or_of_mem_hull (convexHull_mono (by
      rw [← Finset.coe_image, ← Finset.coe_insert]
      exact Finset.coe_subset.2 hw) hx)
  rcases hsplit hfs hxf with rfl | ⟨c, hc, y, hy, rfl⟩
  · exact subset_convexHull ℝ _ ⟨hapex hfs _ hxf (by simp [coneApex]),
      hapex hgu _ hxg (by simp [coneApex])⟩
  rcases hsplit hgu hxg with he | ⟨c', hc', y', hy', he⟩
  · simp only [coneApex, Prod.ext_iff] at he
    linarith [hc.1, he.2]
  simp only [Prod.ext_iff] at he
  obtain rfl : c = c' := by linarith [he.2]
  obtain rfl : y = y' := smul_right_injective V hc.1.ne' he.1
  have hsT : s ∈ T := (Finset.mem_insert.1 hs).resolve_left fun h => by simp [h] at hy
  have huT : u ∈ T := (Finset.mem_insert.1 hu).resolve_left fun h => by simp [h] at hy'
  have hbase : LinearMap.inl ℝ V ℝ y ∈ convexHull ℝ ((f : Set (V × ℝ)) ∩ g) := by
    refine convexHull_mono ?_ ((LinearMap.image_convexHull _ _).subset
      (mem_image_of_mem _ (hint s hsT u huT ⟨hy, hy'⟩)))
    rintro _ ⟨v, ⟨hvs, hvu⟩, rfl⟩
    exact ⟨hsf (Finset.mem_image_of_mem _ hvs), hug (Finset.mem_image_of_mem _ hvu)⟩
  rcases hc.2.eq_or_lt with rfl | hc1
  · simpa using hbase
  · have h2 : (1 : ℝ) - c ≠ 0 := (sub_pos.2 hc1).ne'
    have hfg : coneApex V ∈ (f : Set (V × ℝ)) ∩ g :=
      ⟨hapex hfs _ hxf h2, hapex hgu _ hxg h2⟩
    refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hfg) hbase
      ⟨1 - c, c, (sub_pos.2 hc1).le, hc.1.le, by ring, ?_⟩
    simp [coneApex]

/-- The faces of the cone are affinely independent. -/
theorem coneFaces_indep (hind : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → V))
    {f : Finset (V × ℝ)} (hf : f ∈ coneFaces T) :
    AffineIndependent ℝ ((↑) : f → V × ℝ) := by
  obtain ⟨s, hs, -, hfs⟩ := mem_coneFaces_cases hf
  set S := s.image (LinearMap.inl ℝ V ℝ)
  suffices AffineIndependent ℝ ((↑) : (insert (coneApex V) S : Finset _) → V × ℝ) from
    this.mono (Finset.coe_subset.2 hfs)
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hw
  rw [Finset.univ.weightedVSub_eq_linear_combination hw0] at hw
  let w' : V × ℝ → ℝ := fun z => if hz : z ∈ insert (coneApex V) S then w ⟨z, hz⟩ else 0
  have hsum0 : ∑ z ∈ insert (coneApex V) S, w' z = 0 := by
    rw [← Finset.sum_attach, ← hw0, Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun z _ => dif_pos z.2
  have hsum1 : ∑ z ∈ insert (coneApex V) S, w' z • z = 0 := by
    rw [← Finset.sum_attach, ← hw, Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun z _ => congrArg (· • (z : V × ℝ)) (dif_pos z.2)
  rw [Finset.sum_insert (coneApex_notMem s),
    Finset.sum_image LinearMap.inl_injective.injOn] at hsum0 hsum1
  have ha : w' (coneApex V) = 0 := by
    simpa [coneApex, Prod.snd_sum] using congrArg Prod.snd hsum1
  have hrest : ∀ v ∈ s, w' (LinearMap.inl ℝ V ℝ v) = 0 := by
    rcases Finset.mem_insert.1 hs with rfl | hsT
    · simp
    refine fun v hv => affineIndependent_iff.1 (hind s hsT) Finset.univ
      (fun u => w' (LinearMap.inl ℝ V ℝ u)) ?_ ?_ ⟨v, hv⟩ (Finset.mem_univ _)
    · rw [ha, zero_add] at hsum0
      rwa [Finset.univ_eq_attach, Finset.sum_attach s fun u => w' (LinearMap.inl ℝ V ℝ u)]
    · rw [ha, zero_smul, zero_add] at hsum1
      rw [Finset.univ_eq_attach, Finset.sum_attach s fun u => w' (LinearMap.inl ℝ V ℝ u) • u]
      simpa [Prod.fst_sum] using congrArg Prod.fst hsum1
  rintro ⟨z, hz⟩
  have hwz : w ⟨z, hz⟩ = w' z := by simp only [w', dif_pos hz]
  rw [hwz]
  rcases Finset.mem_insert.1 hz with rfl | hz'
  · exact ha
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz'
    exact hrest v hv

/-- **The triangles of a triangulated sphere.**  If the space of a complex is a sphere, its
triangles fill it and form a closed connected surface of Euler characteristic two. -/
theorem exists_sphereTriangles [FiniteDimensional ℝ V]
    (hT : ∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → V) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set V) ∩
      convexHull ℝ (u : Set V) ⊆ convexHull ℝ ((s : Set V) ∩ u))
    (e : ↥(⋃ s ∈ T, convexHull ℝ (s : Set V)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ T' ⊆ T, IsSurface T' ∧ boundary T' = ∅ ∧ IsConnected T' ∧ eulerChar T' = 2 ∧
      (∀ s ∈ T, ∃ u ∈ T', s ⊆ u) ∧
      ⋃ s ∈ T', convexHull ℝ (s : Set V) = ⋃ s ∈ T, convexHull ℝ (s : Set V) := by
  classical
  set inl := LinearMap.inl ℝ V ℝ
  have hinj : Function.Injective inl := LinearMap.inl_injective
  have hdown : IsLowerSet (coneFaces T) := by
    intro f g hgf hf
    obtain ⟨s, hs, -, hfs⟩ := mem_coneFaces_cases hf
    refine ⟨s.filter fun v => inl v ∈ g, ?_, ?_⟩
    · rcases (s.filter fun v => inl v ∈ g).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact Finset.mem_insert_of_mem ((hT s ((Finset.mem_insert.1 hs).resolve_left
          (h.mono (Finset.filter_subset _ _)).ne_empty)).2.2 _ (Finset.filter_subset _ _) h)
    · by_cases hag : coneApex V ∈ g
      · refine Or.inr (Finset.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
        · rcases Finset.mem_insert.1 (hfs (hgf hz)) with rfl | hz'
          · exact Finset.mem_insert_self _ _
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz'
            exact Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hz⟩))
        · rcases Finset.mem_insert.1 hz with rfl | hz'
          · exact hag
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz'
            exact (Finset.mem_filter.1 hv).2
      · refine Or.inl (Finset.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
        · rcases Finset.mem_insert.1 (hfs (hgf hz)) with rfl | hz'
          · exact absurd hz hag
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz'
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hz⟩)
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
          exact (Finset.mem_filter.1 hv).2
  let K := Geometry.SimplicialComplex.ofErase (coneFaces T)
    (fun f hf => coneFaces_indep (fun s hs => (hT s hs).2.1) hf) hdown
    (fun f hf g hg => coneFaces_inter hint hf hg)
  have hK : K.faces.Finite := by
    refine Set.Finite.subset (((insert ∅ T).image (Finset.image inl) ∪
      (insert ∅ T).image fun s => insert (coneApex V) (s.image inl))).finite_toSet ?_
    rintro f ⟨⟨s, hs, rfl | rfl⟩, -⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  have hface : ∀ s ∈ insert ∅ T, insert (coneApex V) (s.image inl) ∈ K.faces := fun s hs =>
    ⟨⟨s, hs, Or.inr rfl⟩, Finset.insert_ne_empty _ _⟩
  have hspace : K.space = {coneApex V} ∪
      (fun p : ℝ × V => (p.1 • p.2, 1 - p.1)) ''
        (Ioc 0 1 ×ˢ ⋃ s ∈ T, convexHull ℝ (s : Set V)) := by
    ext x
    simp only [Geometry.SimplicialComplex.mem_space_iff, mem_union, mem_singleton_iff,
      mem_image, mem_prod, mem_iUnion₂, Prod.exists]
    constructor
    · rintro ⟨f, ⟨hf, -⟩, hx⟩
      obtain ⟨s, hs, -, hfs⟩ := mem_coneFaces_cases hf
      refine (eq_apex_or_of_mem_hull (s := s) (convexHull_mono ?_ hx)).imp id ?_
      · rw [← Finset.coe_image, ← Finset.coe_insert]
        exact Finset.coe_subset.2 hfs
      · rintro ⟨c, hc, y, hy, rfl⟩
        exact ⟨c, y, ⟨hc, s, (Finset.mem_insert.1 hs).resolve_left fun h => by simp [h] at hy,
          hy⟩, rfl⟩
    · rintro (rfl | ⟨c, y, ⟨hc, s, hs, hy⟩, rfl⟩)
      · exact ⟨_, hface ∅ (Finset.mem_insert_self _ _),
          subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩
      · refine ⟨_, hface s (Finset.mem_insert_of_mem hs), ?_⟩
        rw [Finset.coe_insert, Finset.coe_image]
        exact mk_mem_hull ⟨hc.1.le, hc.2⟩ hy
  obtain ⟨H, h0⟩ := exists_homeomorph_cone e hspace
  have hM : IsTopologicalManifoldWithBoundary 3 K.space :=
    isTopologicalManifoldWithBoundary_closedBall.of_homeomorph H
  have hPL := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hM
  set a := coneApex V
  have ha : ({a} : Finset (V × ℝ)) ∈ K.faces := by
    simpa using hface ∅ (Finset.mem_insert_self _ _)
  have haK : a ∈ K.space := K.subset_space ha (Finset.mem_coe.2 (Finset.mem_singleton_self a))
  have hab : a ∉ plBoundary 3 K.space := fun hb => by
    have hb' := (mem_plBoundary_iff_mem_manifoldBoundary hPL ⟨a, haK⟩).1 hb
    rw [← image_manifoldBoundary H] at hb'
    obtain ⟨z, hz, hza⟩ := hb'
    have h1 : ‖z.1‖ = 1 := mem_manifoldBoundary_closedBall_iff.1 hz
    have : z = ⟨0, mem_closedBall_self zero_le_one⟩ := H.injective
      (hza.trans (Subtype.ext h0.symm))
    simp [this] at h1
  obtain ⟨U, f, hf, haU⟩ := hPL a haK
  obtain ⟨hS, hc⟩ := isSurface_linkTriangles hK hf ha haU
  have hb : boundary (linkTriangles hK a) = ∅ := Finset.not_nonempty_iff_eq_empty.1
    fun hne => hab ((boundary_linkTriangles_nonempty hK hf ha haU).1 hne)
  have hχ : eulerChar (linkTriangles hK a) = 2 := by
    rw [eulerChar_linkTriangles hK hf ha haU, if_neg hab]
  -- the link lies at height zero
  have hlink : ∀ q ∈ linkTriangles hK a, ∃ s ∈ T, s.card = 3 ∧ q = s.image inl := by
    intro q hq
    obtain ⟨haq, hqK, hq3⟩ := (mem_linkTriangles hK).1 hq
    obtain ⟨⟨s, hs, he | he⟩, -⟩ := hqK
    · exact absurd (he ▸ Finset.mem_insert_self a q) (coneApex_notMem s)
    · have hq' : q = s.image inl := by
        rw [← Finset.erase_insert haq, he, Finset.erase_insert (coneApex_notMem s)]
      rw [hq', Finset.card_image_of_injective _ hinj] at hq3
      exact ⟨s, (Finset.mem_insert.1 hs).resolve_left fun h => by simp [h] at hq3, hq3, hq'⟩
  have hsurf : ∀ q ∈ linkTriangles hK a, q.image Prod.fst ∈ T := fun q hq => by
    obtain ⟨s, hs, -, rfl⟩ := hlink q hq
    simpa [Finset.image_image, Function.comp_def, inl] using hs
  have hr : Set.InjOn Prod.fst (vertices (linkTriangles hK a) : Set (V × ℝ)) := by
    have hz : ∀ z ∈ vertices (linkTriangles hK a), z = inl z.1 := fun z hz => by
      obtain ⟨q, hq, hzq⟩ := mem_vertices.1 hz
      obtain ⟨s, -, -, rfl⟩ := hlink q hq
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hzq
      rfl
    exact fun z hz' w hw he => (hz z hz').trans ((congrArg inl he).trans (hz w hw).symm)
  have hcover : ∀ s ∈ T, ∃ u ∈ (linkTriangles hK a).image (Finset.image Prod.fst), s ⊆ u := by
    intro s hs
    obtain ⟨q, hq, hsq⟩ := exists_topFace_superset_of_manifold hK hM
      (hface s (Finset.mem_insert_of_mem hs))
    obtain ⟨hqK, hq4⟩ := (mem_topFaces hK).1 hq
    have haq : a ∈ q := hsq (Finset.mem_insert_self _ _)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨(mem_topFaces hK).2 ⟨hqK, hq4⟩, haq⟩)), fun v hv => ?_⟩
    exact Finset.mem_image.2 ⟨inl v, Finset.mem_erase.2
      ⟨fun h => coneApex_notMem s (show a ∈ _ from h ▸ Finset.mem_image_of_mem inl hv),
        hsq (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))⟩, rfl⟩
  have hsub : (linkTriangles hK a).image (Finset.image Prod.fst) ⊆ T :=
    Finset.image_subset_iff.2 hsurf
  refine ⟨_, hsub, hS.image hr, ?_, hc.image hr, (eulerChar_image hr).trans hχ, hcover, ?_⟩
  · rw [boundary_image hr, hb, Finset.image_empty]
  · refine subset_antisymm (biUnion_subset_biUnion_left hsub) (iUnion₂_subset fun s hs => ?_)
    obtain ⟨u, hu, hsu⟩ := hcover s hs
    exact subset_iUnion₂_of_subset u hu (convexHull_mono (Finset.coe_subset.2 hsu))

end LowDimensionalTopology.Tower
