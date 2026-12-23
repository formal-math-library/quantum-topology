/-
Piecewise linear approximation of maps of decorated surfaces.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.CoordinateMaps
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges
import Canon.Lemmas.DefectTQFT.SmoothBord.OrientedCharts
import Canon.Lemmas.PL.Proofs.SurfaceApproximation.Main
import Canon.Lemmas.TopManifold.ConvexChart

/-!
# Piecewise linear approximation of maps of decorated surfaces

A map between decorated surfaces, perhaps with boundary, becomes piecewise linear after a small map
that fixes the vertices and keeps the labels.

## Main results

* `DefectTQFT.StratifiedComplex.IsFullSubdivision.exists_approximation`: maps that are small in a
  subdivision.
* `DefectTQFT.StratifiedComplex.exists_small_isPLAt`: arbitrarily small maps.
-/

open Set Filter Topology Geometry Canon
open NormalSurfaces.Conjugacy (InSegments inSegments_segment)

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

variable (P) in
/-- The simplices that lie in no region. -/
def wallFaces : Set (Finset ℕ) :=
  {t ∈ P.faces | ∀ y, P.label t ≠ some ⟨Fin.last n, y⟩}

/-- The points of these simplices are the points in no region. -/
theorem coords_mem_part_wallFaces (hF : P.Frontier) {x : P.Space} :
    P.coords x.1 ∈ P.part P.wallFaces ↔ ∀ y, P.labelAt x ≠ some ⟨Fin.last n, y⟩ := by
  rw [mem_part]
  constructor
  · rintro ⟨t, ⟨ht, h⟩, hx⟩ c hc
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ht
    rcases hF hz hx hc with e | e
    · exact h c (by rw [hz, e])
    · exact absurd z.1.is_le (by simpa [Fin.lt_def] using e)
  · exact fun h => ⟨_, ⟨x.2.2.2.1, h⟩, subset_rfl⟩

/-- In a surface these simplices are vertices and edges. -/
theorem card_le_two_of_mem_wallFaces (hn : n ≤ c + 2) {t : Finset ℕ} (ht : t ∈ P.wallFaces) :
    t.card ≤ 2 := by
  obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 ht.1
  have h := P.card_le hz
  have hi : (i : ℕ) ≠ n := fun hi => by
    obtain rfl : i = Fin.last n := Fin.ext hi
    exact ht.2 z hz
  have := i.is_le
  simp only at h
  omega

/-- The label is constant near a point of a region. -/
theorem eventually_labelAt_eq_last (hF : P.Frontier) {x : P.Space} {y : L (Fin.last n)}
    (hx : P.labelAt x = some ⟨Fin.last n, y⟩) :
    ∀ᶠ z in 𝓝 x, P.labelAt z = some ⟨Fin.last n, y⟩ := by
  filter_upwards [eventually_support_subset x] with z hz
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 z.2.2.2.1
  rcases hF hw hz hx with h | h
  · exact hw.trans (congrArg some h.symm)
  · exact absurd w.1.is_le (by simpa [Fin.lt_def] using h)

/-- The vertices and edges lie in finitely many segments. -/
theorem IsFullSubdivision.inSegments {K : SimplicialComplex ℝ (P.vertexFinset → ℝ)}
    {e : P.Space ≃ₜ K.space} (hE : P.IsFullSubdivision K e) :
    InSegments K {y | ∃ x : P.Space, P.coords x.1 = y ∧ (P.support x.1).card ≤ 2} := by
  classical
  let w (v : ℕ) : P.vertexFinset → ℝ := P.coords (Pi.single v 1)
  have hseg {a b : ℕ} (h : {a, b} ∈ P.faces) : segment ℝ (w a) (w b) = P.part {{a, b}} := by
    rw [part_singleton h, Finset.coe_image, Finset.coe_pair, image_pair, convexHull_pair]
    exact (image_segment ℝ P.coords.toAffineMap (Pi.single a 1) (Pi.single b 1)).symm
  refine ⟨((P.vertexFinset ×ˢ P.vertexFinset).filter fun p => {p.1, p.2} ∈ P.faces).image
    fun p => (w p.1, w p.2), fun p hp => ?_, ?_⟩
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hp
    rw [hseg (Finset.mem_filter.1 hab).2]
    rintro _ ⟨x, rfl, -⟩
    exact hE.apply_eq x ▸ (e x).2
  · rintro _ ⟨x, rfl, hx⟩
    have h0 := (nonempty_of_mem_faces x.2.2.2.1).card_pos
    obtain ⟨a, b, hab⟩ : ∃ a b, P.support x.1 = {a, b} := by
      obtain h | h : (P.support x.1).card = 1 ∨ (P.support x.1).card = 2 := by omega
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
        exact ⟨a, a, by simp [ha]⟩
      · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 h
        exact ⟨a, b, hab⟩
    have hf : {a, b} ∈ P.faces := hab ▸ x.2.2.2.1
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨subset_vertexFinset hf (by simp), subset_vertexFinset hf (by simp)⟩,
        hf⟩, rfl⟩)) ?_
    rw [hseg hf]
    exact ⟨x, rfl, _, rfl, hab.subset⟩

variable {K : SimplicialComplex ℝ (P.vertexFinset → ℝ)} {e : P.Space ≃ₜ K.space}

/-- **Piecewise linear approximation of maps of decorated surfaces.**  Let the simplices of a
subdivision of a surface `P` be small, and let the boundary lie in the edges and vertices `B`.  A
homeomorphism `g` that carries walls into vertices and edges and is linear on those in `B` is
piecewise linear after a small map `u` that fixes the vertices and the points of `B` and keeps the
labels and the simplices in the walls. -/
theorem IsFullSubdivision.exists_approximation (hE : P.IsFullSubdivision K e) (hn : n ≤ c + 2)
    (hF : P.Frontier) (hM : TopManifold.IsTopologicalManifold 2 P.Space)
    (hch : ∀ t ∈ K.faces, t.card = 3 → ∃ (H : Set ℂ) (ψ : H → P.Space), Convex ℝ H ∧
      IsOpenEmbedding ψ ∧ ∀ x, (e x : P.vertexFinset → ℝ) ∈ convexHull ℝ (t : Set _) → x ∈ range ψ)
    {B : Set (Finset ℕ)} (hB : B ⊆ P.faces) (hB2 : ∀ s ∈ B, s.card ≤ 2)
    (hBch : ∀ x : P.Space, (∀ s ∈ B, ¬ P.support x.1 ⊆ s) →
      ∃ φ : OpenPartialHomeomorph P.Space ℂ, x ∈ φ.source) (g : P.Space ≃ₜ Q.Space)
    (hg : ∀ x, (∀ y, P.labelAt x ≠ some ⟨Fin.last n, y⟩) → (Q.support (g x).1).card ≤ 2)
    (hgB : ∀ s ∈ B, ∃ a : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ, ∀ x : P.Space, P.support x.1 ⊆ s →
      (g x).1 = a x.1)
    {U : Finset (P.vertexFinset → ℝ) → Set K.space} (hU : ∀ s ∈ K.faces, IsOpen (U s) ∧
      ∀ x : K.space, (x : P.vertexFinset → ℝ) ∈ convexHull ℝ (s : Set (P.vertexFinset → ℝ)) →
        x ∈ U s) :
    ∃ u : P.Space ≃ₜ P.Space, (∀ x, IsPLAt (u.trans g) x) ∧
      (∀ x v, P.support x.1 = {v} → u x = x) ∧
      (∀ x, (∀ y, P.labelAt x ≠ some ⟨Fin.last n, y⟩) → P.support (u x).1 = P.support x.1) ∧
      (∀ x, P.labelAt (u x) = P.labelAt x) ∧
      (∀ s ∈ B, ∀ x, P.support x.1 ⊆ s → u x = x) ∧
      ∀ s ∈ K.faces, ∀ x, (e x : P.vertexFinset → ℝ) ∈ convexHull ℝ (s : Set _) →
        e (u x) ∈ U s := by
  classical
  obtain ⟨L', e', hE', -⟩ := Q.exists_isFullSubdivision one_pos
  have hK := hE.finite_faces
  set T := P.wallFaces
  have hT : T ⊆ P.faces := fun _ h => h.1
  let φ : K.space ≃ₜ L'.space := (e.symm.trans g).trans e'
  have hφ (x : P.Space) : φ (e x) = e' (g x) := by simp [φ]
  have hpart (x : P.Space) : (e x : P.vertexFinset → ℝ) ∈ P.part T ↔
      ∀ y, P.labelAt x ≠ some ⟨Fin.last n, y⟩ := by
    rw [hE.apply_eq, coords_mem_part_wallFaces hF]
  have hcell {s : Finset (P.vertexFinset → ℝ)} (hs : s ∈ K.faces) {y : P.vertexFinset → ℝ}
      (hy : y ∈ openFace s) {t : Finset ℕ} (ht : t ∈ P.faces) (hyt : y ∈ P.part {t}) :
      convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ⊆ P.part {t} :=
    hE.convexHull_subset {t} (singleton_subset_iff.2 ht) s hs (.inr ⟨y, hy, hyt⟩)
  have hle {s : Finset (P.vertexFinset → ℝ)} (hs : s ∈ K.faces) {y : P.vertexFinset → ℝ}
      (hy : y ∈ openFace s) {t : Finset ℕ} (ht : t ∈ P.faces) (hyt : y ∈ P.part {t}) :
      s.card ≤ t.card :=
    hE.card_le s hs t ht ((subset_convexHull ℝ _).trans (hcell hs hy ht hyt))
  -- the images of the faces in walls are made of segments
  have hseg (s) (hs : convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ⊆ P.part T) :
      InSegments L' ((fun x => (φ x : Q.vertexFinset → ℝ)) ''
        {x | (x : P.vertexFinset → ℝ) ∈ convexHull ℝ ↑s}) := by
    refine hE'.inSegments.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨g x, ((hE'.apply_eq _).symm.trans (congrArg Subtype.val (hφ x).symm)),
      hg x ((hpart x).1 (hs hy))⟩
  -- the map is affine on the faces in the boundary
  have haff (s) (hs : s ∈ K.faces) (hsB : convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ⊆ P.part B) :
      s.card ≤ 2 ∧ ∃ a : (P.vertexFinset → ℝ) →ᴬ[ℝ] Q.vertexFinset → ℝ, ∀ x : K.space,
        (x : P.vertexFinset → ℝ) ∈ convexHull ℝ (s : Set (P.vertexFinset → ℝ)) →
          (φ x : Q.vertexFinset → ℝ) = a x := by
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨x, rfl, t, ht, hxt⟩ := hsB (openFace_subset_convexHull s hy)
    have hyt : P.coords x.1 ∈ P.part {t} := ⟨x, rfl, t, rfl, hxt⟩
    refine ⟨(hle hs hy (hB ht) hyt).trans (hB2 t ht), ?_⟩
    obtain ⟨a, ha⟩ := hgB t ht
    refine ⟨(LinearMap.toContinuousLinearMap (Q.coords ∘ₗ a ∘ₗ
      Function.ExtendByZero.linearMap ℝ Subtype.val)).toContinuousAffineMap, fun z hz => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    have hzt := hcell hs hy (hB ht) hyt hz
    rw [hE.apply_eq, mem_part] at hzt
    obtain ⟨_, rfl, hzt⟩ := hzt
    rw [hφ, hE'.apply_eq, ha z hzt, hE.apply_eq]
    exact congrArg (fun z => Q.coords (a z)) (extend_coords z.2).symm
  -- the vertices are vertices of the subdivision
  have hvertex {x : P.Space} {v : ℕ} (hx : P.support x.1 = {v}) :
      {(e x : P.vertexFinset → ℝ)} ∈ K.faces := by
    obtain ⟨s, hs, h⟩ := exists_face_mem_openFace K (e x).2
    have hsub := hcell hs h (hx ▸ x.2.2.2.1) (hE.apply_eq x ▸ ⟨x, rfl, _, rfl, hx.subset⟩)
    have hs' : s = {(e x : P.vertexFinset → ℝ)} :=
      (K.nonempty_of_mem_faces hs).subset_singleton_iff.1 fun w hw => by
        obtain ⟨y, rfl, _, rfl, hy⟩ := hsub (subset_convexHull ℝ _ hw)
        rw [hE.apply_eq, eq_single_of_support_eq x.2 hx, eq_single_of_support_eq y.2
          ((nonempty_of_mem_faces y.2.2.2.1).subset_singleton_iff.1 hy)]
        exact Finset.mem_singleton_self _
    exact hs' ▸ hs
  have hnotB (x : P.Space) (hx : ∀ s ∈ K.faces, convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ⊆
      P.part B → (e x : P.vertexFinset → ℝ) ∉ convexHull ℝ (s : Set (P.vertexFinset → ℝ)))
      (s) (hs : s ∈ B) : ¬ P.support x.1 ⊆ s := fun h => by
    obtain ⟨t, ht, hxt⟩ := exists_face_mem_openFace K (e x).2
    exact hx t ht (hE.convexHull_subset B hB t ht
      (.inr ⟨_, hxt, hE.apply_eq x ▸ ⟨x, rfl, s, hs, h⟩⟩)) (openFace_subset_convexHull t hxt)
  obtain ⟨u₀, τ, _, hτ, -, hu, hvert, hedge, hfix, hsmall⟩ :=
    PL.exists_surface_approximation hK hE'.finite_faces (hM.of_homeomorph e) φ
      (fun t ht => by
        obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 ht
        obtain ⟨H, ψ, hH, hψ, htψ⟩ := hch t htK h3
        refine ⟨H, e ∘ ψ, hH, e.isOpenEmbedding.comp hψ, fun x hx => ?_⟩
        obtain ⟨z, hz⟩ := htψ (e.symm x) (by rwa [e.apply_symm_apply])
        exact ⟨z, (congrArg e hz).trans (e.apply_symm_apply x)⟩)
      (B := {s ∈ K.faces | convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ⊆ P.part B})
      (fun s hs => by
        obtain ⟨h2, a, ha⟩ := haff s hs.1 hs.2
        have h0 := (K.nonempty_of_mem_faces hs.1).card_pos
        obtain ⟨p, q, hpq⟩ : ∃ p q, s = {p, q} := by
          obtain h | h : s.card = 1 ∨ s.card = 2 := by omega
          · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h
            exact ⟨p, p, by simp [hp]⟩
          · obtain ⟨p, q, -, hpq⟩ := Finset.card_eq_two.1 h
            exact ⟨p, q, hpq⟩
        have himg : (fun x => (φ x : Q.vertexFinset → ℝ)) ''
            {x | (x : P.vertexFinset → ℝ) ∈ convexHull ℝ ↑s} = segment ℝ (a p) (a q) := by
          refine .trans ?_ (image_segment ℝ (a : _ →ᵃ[ℝ] Q.vertexFinset → ℝ) p q)
          rw [← convexHull_pair, ← Finset.coe_pair, ← hpq]
          ext y
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (ha x hx).symm.trans h⟩, fun ⟨x, hx, h⟩ =>
            ⟨⟨x, K.convexHull_subset_space hs.1 hx⟩, hx, (ha _ hx).trans h⟩⟩
        refine ⟨hs.1, h2, himg ▸ inSegments_segment (himg ▸ ?_)⟩
        rintro _ ⟨x, -, rfl⟩
        exact (φ x).2)
      (fun x hx => by
        obtain ⟨x, rfl⟩ := e.surjective x
        obtain ⟨ψ, hψ⟩ := hBch x (hnotB x fun s hs hsB => hx s ⟨hs, hsB⟩)
        exact ⟨e.symm.transOpenPartialHomeomorph ψ, by simpa using hψ⟩)
      (fun t ht => by
        obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 ht
        by_contra! h
        have := (haff t htK (hE.convexHull_subset B hB t htK (.inl fun v hv => by
          obtain ⟨s, hs, hvs⟩ := h v hv
          exact hs.2 (subset_convexHull ℝ _ hvs)))).1
        omega) hU
  let u : P.Space ≃ₜ P.Space := (e.trans u₀).trans e.symm
  have hue (x : P.Space) : e (u x) = u₀ (e x) := by simp [u]
  -- it keeps the faces in walls
  have hin {y : P.vertexFinset → ℝ} (hyK : y ∈ K.space) (hy : y ∈ P.part T) : ∃ s ∈ K.faces,
      y ∈ openFace s ∧ convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ⊆ P.part T := by
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hyK
    exact ⟨s, hs, hys, hE.convexHull_subset T hT s hs (.inr ⟨y, hys, hy⟩)⟩
  have hWu {s : Finset (P.vertexFinset → ℝ)} (hs : s ∈ K.faces)
      (hsT : convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ⊆ P.part T) (y : K.space) :
      (u₀ y : P.vertexFinset → ℝ) ∈ convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ↔
        (y : P.vertexFinset → ℝ) ∈ convexHull ℝ (s : Set (P.vertexFinset → ℝ)) := by
    have h1 := (K.nonempty_of_mem_faces hs).card_pos
    obtain ⟨z, hz⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨x, hx, t, ht, hxt⟩ := hsT (openFace_subset_convexHull s hz)
    have h2 := (hle hs hz ht.1 ⟨x, hx, t, rfl, hxt⟩).trans (card_le_two_of_mem_wallFaces hn ht)
    obtain h | h : s.card = 1 ∨ s.card = 2 := by omega
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      have ha := hvert ⟨a, K.convexHull_subset_space hs (by simp)⟩ hs
      rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff, mem_singleton_iff]
      constructor
      · intro h
        exact congrArg Subtype.val
          (u₀.injective (Subtype.ext (h.trans (congrArg Subtype.val ha).symm)))
      · rintro rfl
        exact congrArg Subtype.val ha
    · exact hedge s ((mem_topFaces hK).2 ⟨hs, h⟩) (hseg s hsT) y
  have hTu (y : K.space) : (u₀ y : P.vertexFinset → ℝ) ∈ P.part T ↔
      (y : P.vertexFinset → ℝ) ∈ P.part T := by
    constructor <;> intro hy <;> obtain ⟨s, hs, h, hsT⟩ := hin (Subtype.prop _) hy
    · exact hsT ((hWu hs hsT y).1 (openFace_subset_convexHull s h))
    · exact hsT ((hWu hs hsT y).2 (openFace_subset_convexHull s h))
  have hsupp (x : P.Space) (hx : ∀ y, P.labelAt x ≠ some ⟨Fin.last n, y⟩) :
      P.support (u x).1 = P.support x.1 := by
    have key {t : Finset ℕ} (ht : t ∈ P.faces) : P.support (u x).1 ⊆ t ↔ P.support x.1 ⊆ t := by
      have h : (e (u x) : P.vertexFinset → ℝ) ∈ P.part {t} ↔
          (e x : P.vertexFinset → ℝ) ∈ P.part {t} := by
        rw [hue]
        constructor <;> intro hy
        · obtain ⟨s, hs, h, hsT⟩ := hin (u₀ (e x)).2 ((hTu _).2 ((hpart x).2 hx))
          exact hcell hs h ht hy ((hWu hs hsT _).1 (openFace_subset_convexHull s h))
        · obtain ⟨s, hs, h, hsT⟩ := hin (e x).2 ((hpart x).2 hx)
          exact hcell hs h ht hy ((hWu hs hsT _).2 (openFace_subset_convexHull s h))
      simpa only [hE.apply_eq, mem_part, mem_singleton_iff, exists_eq_left] using h
    exact ((key x.2.2.2.1).2 subset_rfl).antisymm ((key (u x).2.2.2.1).1 subset_rfl)
  have hlab (x : P.Space) : P.labelAt (u x) = P.labelAt x := by
    by_cases hx : ∀ y, P.labelAt x ≠ some ⟨Fin.last n, y⟩
    · rw [labelAt, labelAt, hsupp x hx]
    have hxT : (e x : P.vertexFinset → ℝ) ∉ P.part T := fun h => hx ((hpart x).1 h)
    obtain ⟨s, hs, h⟩ := exists_face_mem_openFace K (e x).2
    obtain ⟨v, hv, hvT⟩ : ∃ v ∈ s, v ∉ P.part T := by
      by_contra! hall
      exact hxT (hE.convexHull_subset T hT s hs (.inl hall) (openFace_subset_convexHull s h))
    -- the segment to this vertex lies in no wall
    have hoff {p : P.vertexFinset → ℝ} (hp : p ∈ segment ℝ (e x : P.vertexFinset → ℝ) v) :
        p ∈ convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ∧ p ∉ P.part T := by
      have hxs := openFace_subset_convexHull s h
      have hvs := subset_convexHull ℝ (s : Set (P.vertexFinset → ℝ)) hv
      have hps := (convex_convexHull ℝ _).segment_subset hxs hvs hp
      refine ⟨hps, fun hpT => ?_⟩
      obtain ⟨s', hs', hne, hp'⟩ := exists_mem_openFace hps
      have hsT := hE.convexHull_subset T hT s' (K.down_closed hs hs' hne) (.inr ⟨p, hp', hpT⟩)
      rw [← insert_endpoints_openSegment] at hp
      rcases hp with rfl | rfl | hp
      · exact hxT hpT
      · exact hvT hpT
      · exact hxT (hsT ((isExtreme_convexHull_face (K.indep hs) hs').2 hxs hvs
          (openFace_subset_convexHull s' hp') hp))
    have hconst {γ : unitInterval → K.space} (hγ : Continuous γ)
        (h : ∀ t, (γ t : P.vertexFinset → ℝ) ∉ P.part T) :
        P.labelAt (e.symm (γ 0)) = P.labelAt (e.symm (γ 1)) := by
      refine IsLocallyConstant.apply_eq_of_preconnectedSpace
        (f := fun t => P.labelAt (e.symm (γ t)))
        ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_) 0 1
      obtain ⟨y, hy⟩ : ∃ y, P.labelAt (e.symm (γ t)) = some ⟨Fin.last n, y⟩ := by
        by_contra! h'
        exact h t (by simpa using (hpart (e.symm (γ t))).2 h')
      rw [hy]
      exact (e.symm.continuous.comp hγ).continuousAt.eventually (eventually_labelAt_eq_last hF hy)
    let γ (t : unitInterval) : K.space :=
      ⟨AffineMap.lineMap (e x : P.vertexFinset → ℝ) v (t : ℝ), K.convexHull_subset_space hs
        (hoff (segment_eq_image_lineMap ℝ _ v ▸ mem_image_of_mem _ t.2)).1⟩
    have hγ : Continuous γ := Continuous.subtype_mk
      ((AffineMap.lineMap_continuous).comp continuous_subtype_val) _
    have hγT (t : unitInterval) : (γ t : P.vertexFinset → ℝ) ∉ P.part T :=
      (hoff (segment_eq_image_lineMap ℝ _ v ▸ mem_image_of_mem _ t.2)).2
    have hγ0 : γ 0 = e x := Subtype.ext (by simp [γ])
    have hγ1 : {(γ 1 : P.vertexFinset → ℝ)} ∈ K.faces := by
      have : (γ 1 : P.vertexFinset → ℝ) = v := by simp [γ]
      rw [this]
      exact K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have h1 := hconst hγ hγT
    have h2 := hconst (u₀.continuous.comp hγ) fun t => mt (hTu _).1 (hγT t)
    simp only [Function.comp_apply] at h2
    rw [hvert _ hγ1, ← h1, hγ0, ← hue, e.symm_apply_apply, e.symm_apply_apply] at h2
    exact h2
  refine ⟨u, isPLAt_of_coords e hE.apply_eq hτ fun x => ?_, fun x v hx =>
    e.injective ((hue x).trans (hvert _ (hvertex hx))), hsupp, hlab, fun s hs x hx => ?_,
    fun s hs x hx => hue x ▸ hsmall s hs _ hx⟩
  · rw [(hu (e x)).1, ← hue, hφ, hE'.apply_eq]
    rfl
  · obtain ⟨t, ht, hxt⟩ := exists_face_mem_openFace K (e x).2
    have htB := hE.convexHull_subset B hB t ht
      (.inr ⟨_, hxt, hE.apply_eq x ▸ ⟨x, rfl, s, hs, hx⟩⟩)
    obtain ⟨h2, a, ha⟩ := haff t ht htB
    refine e.injective ((hue x).trans ?_)
    have h0 := (K.nonempty_of_mem_faces ht).card_pos
    obtain h | h : t.card = 1 ∨ t.card = 2 := by omega
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
      rw [openFace_singleton, mem_singleton_iff] at hxt
      exact hvert _ (hxt ▸ ht)
    · exact hfix t ((mem_topFaces hK).2 ⟨ht, h⟩) a ha _ (openFace_subset_convexHull t hxt)

/-- **Piecewise linear approximation of maps of decorated surfaces.**  Let the boundary of a surface
`P` lie in the edges and vertices `B`.  A homeomorphism `g` that keeps the labels and is linear on
the simplices in `B` is piecewise linear after an arbitrarily small map `u` that keeps the labels
and fixes the points of `B`. -/
theorem exists_small_isPLAt (hn : n ≤ c + 2) (hF : P.Frontier)
    (hM : TopManifold.IsTopologicalManifold 2 P.Space) {B : Set (Finset ℕ)} (hB : B ⊆ P.faces)
    (hB2 : ∀ s ∈ B, s.card ≤ 2) (hBch : ∀ x : P.Space, (∀ s ∈ B, ¬ P.support x.1 ⊆ s) →
      ∃ φ : OpenPartialHomeomorph P.Space ℂ, x ∈ φ.source) (g : P.Space ≃ₜ Q.Space)
    (hg : ∀ x, Q.labelAt (g x) = P.labelAt x)
    (hgB : ∀ s ∈ B, ∃ a : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ, ∀ x : P.Space, P.support x.1 ⊆ s →
      (g x).1 = a x.1) {U : Finset ℕ → Set P.Space}
    (hU : ∀ s ∈ P.faces, IsOpen (U s) ∧ ∀ x : P.Space, P.support x.1 ⊆ s → x ∈ U s) :
    ∃ u : P.Space ≃ₜ P.Space, (∀ x, IsPLAt (u.trans g) x) ∧
      (∀ x, P.labelAt (u x) = P.labelAt x) ∧ (∀ s ∈ B, ∀ x, P.support x.1 ⊆ s → u x = x) ∧
      ∀ s ∈ P.faces, ∀ x, P.support x.1 ⊆ s → u x ∈ U s := by
  -- a Lebesgue number for the charts
  obtain ⟨K₁, e₁, hE₁, -⟩ := P.exists_isFullSubdivision one_pos
  choose H ψ hH hψ hxψ using hM.exists_convex_chart
  have : CompactSpace K₁.space := isCompact_iff_compactSpace.1
    (hE₁.finite_faces.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  obtain ⟨δ, hδ, hδψ⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := K₁.space))
    (c := fun x => e₁ '' range (ψ x)) (fun x => e₁.isOpenMap _ (hψ x).isOpen_range)
    fun y _ => mem_iUnion.2 ⟨e₁.symm y, e₁.symm y, hxψ _, e₁.apply_symm_apply y⟩
  obtain ⟨K, e, hE, hsmall⟩ := P.exists_isFullSubdivision (half_pos hδ)
  have hcell {s : Finset (P.vertexFinset → ℝ)} (hs : s ∈ K.faces) {x : P.Space}
      (hx : (e x : P.vertexFinset → ℝ) ∈ openFace s) {t : Finset ℕ} (ht : t ∈ P.faces)
      (hxt : P.support x.1 ⊆ t) : convexHull ℝ (s : Set (P.vertexFinset → ℝ)) ⊆ P.part {t} :=
    hE.convexHull_subset {t} (singleton_subset_iff.2 ht) s hs
      (.inr ⟨_, hx, hE.apply_eq x ▸ ⟨x, rfl, t, rfl, hxt⟩⟩)
  have hch (t) (ht : t ∈ K.faces) : ∃ (H : Set ℂ) (ψ : H → P.Space), Convex ℝ H ∧
      IsOpenEmbedding ψ ∧ ∀ x, (e x : P.vertexFinset → ℝ) ∈ convexHull ℝ (t : Set _) →
        x ∈ range ψ := by
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht
    have hvt := subset_convexHull ℝ (t : Set (P.vertexFinset → ℝ)) hv
    obtain ⟨y, hy⟩ := e.surjective ⟨v, K.convexHull_subset_space ht hvt⟩
    obtain ⟨z, hz⟩ := hδψ (e₁ y) (mem_univ _)
    refine ⟨H z, ψ z, hH z, hψ z, fun x hx => ?_⟩
    obtain ⟨w, hw, hwx⟩ := hz (show e₁ x ∈ Metric.ball (e₁ y) δ by
      have := hsmall t ht _ hx _ hvt
      rw [show v = (e y : P.vertexFinset → ℝ) from (congrArg Subtype.val hy).symm, hE.apply_eq,
        hE.apply_eq, ← hE₁.apply_eq, ← hE₁.apply_eq] at this
      exact this.trans_lt (half_lt_self hδ))
    exact e₁.injective hwx ▸ hw
  let V (t : Finset (P.vertexFinset → ℝ)) : Set K.space := ⋂ s ∈ {s ∈ P.faces |
    convexHull ℝ (t : Set (P.vertexFinset → ℝ)) ⊆ P.part {s}}, e.symm ⁻¹' U s
  have hV (t) (ht : t ∈ K.faces) : IsOpen (V t) ∧ ∀ x : K.space, (x : P.vertexFinset → ℝ) ∈
      convexHull ℝ (t : Set (P.vertexFinset → ℝ)) → x ∈ V t := by
    refine ⟨(P.finite_faces.subset fun s hs => hs.1).isOpen_biInter fun s hs =>
      (hU s hs.1).1.preimage e.symm.continuous, fun x hx => mem_iInter₂.2 fun s hs => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    have := hs.2 hx
    rw [hE.apply_eq, mem_part] at this
    obtain ⟨t', ht', h⟩ := this
    rw [mem_preimage, e.symm_apply_apply]
    exact (hU s hs.1).2 x (h.trans_eq ht')
  obtain ⟨u, hu, -, -, hl, hfix, hs⟩ := hE.exists_approximation hn hF hM (fun t ht _ => hch t ht) hB
    hB2 hBch g (fun x hx => card_le_two_of_mem_wallFaces hn
      ⟨(g x).2.2.2.1, fun y => (hg x).trans_ne (hx y)⟩) hgB hV
  refine ⟨u, hu, hl, hfix, fun s hs' x hx => ?_⟩
  obtain ⟨t, ht, hxt⟩ := exists_face_mem_openFace K (e x).2
  have := mem_iInter₂.1 (hs t ht x (openFace_subset_convexHull t hxt)) s ⟨hs', hcell ht hxt hs' hx⟩
  rwa [mem_preimage, e.symm_apply_apply] at this

end DefectTQFT.StratifiedComplex
