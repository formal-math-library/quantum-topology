/-
Subdivisions of a stratified complex in which all its subcomplexes are full.
-/
import Canon.Bridge.Proofs.PL.FaceHull
import Canon.Lemmas.DefectTQFT.Bord.Rays
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.SignSubdivision
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Full subdivisions of stratified complexes

A stratified complex is drawn in the space of the coordinates at its vertices, and it has a
subdivision there with small simplices in which each of its subcomplexes is a full subcomplex.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.part S T`: the union of the simplices in `T`.
* `DefectTQFT.StratifiedComplex.IsFullSubdivision S K e`: the subdivision `K` is full.
* `DefectTQFT.StratifiedComplex.exists_isFullSubdivision`: such subdivisions exist.
-/

open Set Topology Geometry Canon

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} (S : StratifiedComplex L c)

/-- The coordinates at the vertices. -/
def coords : (ℕ → ℝ) →ₗ[ℝ] (S.vertexFinset → ℝ) :=
  LinearMap.funLeft ℝ ℝ Subtype.val

/-- The points of the simplices in `T`, in coordinates. -/
def part (T : Set (Finset ℕ)) : Set (S.vertexFinset → ℝ) :=
  {y | ∃ x : S.Space, S.coords x.1 = y ∧ ∃ t ∈ T, S.support x.1 ⊆ t}

variable {S}

/-- The coordinates at the vertices determine a point. -/
theorem injOn_coords : InjOn S.coords S.points := fun x hx y hy h => funext fun v => by
  by_cases hv : v ∈ S.vertexFinset
  · exact congrFun h ⟨v, hv⟩
  · rw [hx.2.1 v hv, hy.2.1 v hv]

theorem mem_part {T : Set (Finset ℕ)} {x : S.Space} :
    S.coords x.1 ∈ S.part T ↔ ∃ t ∈ T, S.support x.1 ⊆ t :=
  ⟨fun ⟨_, h, ht⟩ => Subtype.ext (injOn_coords x.2 (Subtype.prop _) h.symm) ▸ ht,
    fun h => ⟨x, rfl, h⟩⟩

/-- The points of a simplex are the hull of its vertices. -/
theorem part_singleton [DecidableEq (ℕ → ℝ)] {t : Finset ℕ} (ht : t ∈ S.faces) :
    S.part {t} =
      S.coords '' convexHull ℝ (t.image fun k => (Pi.single k 1 : ℕ → ℝ) : Set (ℕ → ℝ)) := by
  ext y
  constructor
  · rintro ⟨x, rfl, t, rfl, hx⟩
    exact ⟨_, mem_convexHull_single.2 ⟨x.2.1, fun k hk => eq_zero_of_support_subset x hx hk,
      sum_eq_one S x (subset_vertexFinset ht) hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, h2⟩ := mem_convexHull_single.1 hx
    exact ⟨⟨x, mem_points_of_mem_faces ht h0 h1 h2⟩, rfl, t, rfl, fun v hv => by
      by_contra h
      exact (mem_support.1 hv).2 (h1 v h)⟩

variable (S) in
/-- The complex `K` is a subdivision of `S`, by the map `e` to the coordinates at the vertices, in
which each subcomplex of `S` is full: a simplex that has its vertices in a subcomplex or comes to it
with an inner point lies in it. -/
structure IsFullSubdivision (K : SimplicialComplex ℝ (S.vertexFinset → ℝ))
    (e : S.Space ≃ₜ K.space) : Prop where
  finite_faces : K.faces.Finite
  apply_eq : ∀ x, (e x : S.vertexFinset → ℝ) = S.coords x.1
  convexHull_subset : ∀ T ⊆ S.faces, ∀ s ∈ K.faces,
    (↑s ⊆ S.part T ∨ (openFace s ∩ S.part T).Nonempty) →
      convexHull ℝ (s : Set (S.vertexFinset → ℝ)) ⊆ S.part T
  card_le : ∀ s ∈ K.faces, ∀ t ∈ S.faces, ↑s ⊆ S.part {t} → s.card ≤ t.card

variable (S) in
/-- A subdivision with small simplices on each of which the coordinates are ordered. -/
private theorem exists_orderedSubdivision {K₀ : SimplicialComplex ℝ (S.vertexFinset → ℝ)}
    (hK₀ : K₀.faces.Finite) (h₀ : ∀ y ∈ K₀.space, ∀ v, 0 ≤ y v ∧ y v ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : SimplicialComplex ℝ (S.vertexFinset → ℝ), K.faces.Finite ∧ K.space = K₀.space ∧
      (∀ s ∈ K.faces, ∃ t ∈ K₀.faces, convexHull ℝ (s : Set (S.vertexFinset → ℝ)) ⊆
        convexHull ℝ (t : Set (S.vertexFinset → ℝ))) ∧
      (∀ s ∈ K.faces, ∀ v w, (∀ x ∈ convexHull ℝ (s : Set (S.vertexFinset → ℝ)), x w ≤ x v) ∨
        ∀ x ∈ convexHull ℝ (s : Set (S.vertexFinset → ℝ)), x v ≤ x w) ∧
      ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set (S.vertexFinset → ℝ)),
        ∀ y ∈ convexHull ℝ (s : Set (S.vertexFinset → ℝ)), dist x y ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let D (p : S.vertexFinset × S.vertexFinset) : (S.vertexFinset → ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj p.1).toAffineMap - (LinearMap.proj p.2).toAffineMap
  let G (p : S.vertexFinset × Fin N) : (S.vertexFinset → ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj p.1).toAffineMap - AffineMap.const ℝ _ ((p.2 : ℕ) * ε)
  obtain ⟨K, hK, hsp, hsub, hsign⟩ := SimplicialComplex.exists_subdivision_sign_of_finite K₀ hK₀
    ((finite_range D).union (finite_range G))
  refine ⟨K, hK, hsp, hsub, fun s hs v w => ?_, fun s hs x hx y hy => ?_⟩
  · refine (hsign s hs (D (v, w)) (.inl ⟨_, rfl⟩)).imp (fun h x hx => ?_) fun h x hx => ?_
    · exact sub_nonneg.1 (h x hx)
    · exact sub_nonpos.1 (h x hx)
  · have key {x y : S.vertexFinset → ℝ} (hx : x ∈ convexHull ℝ (s : Set (S.vertexFinset → ℝ)))
        (hy : y ∈ convexHull ℝ (s : Set (S.vertexFinset → ℝ))) (v : S.vertexFinset) :
        y v - x v ≤ ε := by
      by_contra! h
      have hx' := h₀ x (hsp ▸ K.convexHull_subset_space hs hx) v
      have hy' := h₀ y (hsp ▸ K.convexHull_subset_space hs hy) v
      have h₁ : x v < (⌊x v / ε⌋₊ + 1 : ℕ) * ε := by
        rw [← div_lt_iff₀ hε]
        exact_mod_cast Nat.lt_floor_add_one (x v / ε)
      have h₂ : (⌊x v / ε⌋₊ + 1 : ℕ) * ε < y v := by
        have := (le_div_iff₀ hε).1 (Nat.floor_le (div_nonneg hx'.1 hε.le))
        push_cast
        linarith
      have h₃ : ⌊x v / ε⌋₊ + 1 < N := by
        have := (lt_div_iff₀ hε).2 (h₂.trans_le hy'.2)
        exact_mod_cast this.trans hN
      obtain h | h := hsign s hs (G (v, ⟨_, h₃⟩)) (.inr ⟨_, rfl⟩)
      · exact (sub_nonneg.1 (h x hx)).not_gt h₁
      · exact (sub_nonpos.1 (h y hy)).not_gt h₂
    exact (dist_pi_le_iff hε.le).2 fun v => abs_sub_le_iff.2 ⟨key hy hx v, key hx hy v⟩

variable (S) in
/-- **Full subdivisions** with small simplices exist. -/
theorem exists_isFullSubdivision {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : SimplicialComplex ℝ (S.vertexFinset → ℝ)) (e : S.Space ≃ₜ K.space),
      S.IsFullSubdivision K e ∧ ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set (S.vertexFinset → ℝ)),
        ∀ y ∈ convexHull ℝ (s : Set (S.vertexFinset → ℝ)), dist x y ≤ ε := by
  classical
  have hinj : InjOn S.coords S.realisation.space := space_realisation S ▸ injOn_coords
  let K₀ := S.realisation.imageOfInjOn S.coords hinj
  have hsp₀ : K₀.space = S.coords '' S.points := by
    rw [SimplicialComplex.space_imageOfInjOn, space_realisation]
  obtain ⟨K, hK, hsp, hsub, hord, hsmall⟩ := S.exists_orderedSubdivision (K₀ := K₀)
    ((finite_faces_realisation S).image _) (fun y hy v => by
      obtain ⟨x, hx, rfl⟩ := hsp₀.subset hy
      exact ⟨hx.1 v, hx.2.2.2 ▸ Finset.single_le_sum (fun v _ => hx.1 v) v.2⟩) hε
  replace hsp := hsp.trans hsp₀
  let cell (t : Finset ℕ) : Finset (S.vertexFinset → ℝ) :=
    (t.image fun k => (Pi.single k 1 : ℕ → ℝ)).image S.coords
  have hcell {t : Finset ℕ} (ht : t ∈ S.faces) :
      convexHull ℝ (cell t : Set (S.vertexFinset → ℝ)) = S.part {t} := by
    rw [part_singleton ht, S.coords.image_convexHull, Finset.coe_image]
  have hmem {t : Finset ℕ} (ht : t ∈ S.faces) : cell t ∈ K₀.faces :=
    ⟨_, mem_faces_realisation.2 ⟨t, ht, rfl⟩, rfl⟩
  let f (x : S.Space) : K.space := ⟨S.coords x.1, hsp ▸ mem_image_of_mem _ x.2⟩
  have hf : Continuous f := Continuous.subtype_mk
    (continuous_pi fun v => (continuous_apply v.1).comp continuous_subtype_val) _
  have hf' : Function.Bijective f := ⟨fun x y h => Subtype.ext (injOn_coords x.2 y.2
    (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, hxy⟩ := hsp.subset y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hT {T : Set (Finset ℕ)} {t : Finset ℕ} (ht : t ∈ T) : S.part {t} ⊆ S.part T :=
    fun _ ⟨x, h, _, e, hx⟩ => ⟨x, h, t, ht, e ▸ hx⟩
  refine ⟨K, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf') hf,
    ⟨hK, fun _ => rfl, fun T hTS s hs h => ?_, fun s hs t ht h => ?_⟩, hsmall⟩
  · obtain h | ⟨y, hy, x, rfl, t, ht, hx⟩ := h
    · -- the support of one vertex contains those of the others
      have hpos (b) (hb : b ∈ s) (v) : 0 ≤ b v := by
        obtain ⟨x, hx, rfl⟩ := hsp.subset (K.convexHull_subset_space hs (subset_convexHull ℝ _ hb))
        exact hx.1 v
      obtain ⟨a, ha, hmax⟩ := s.exists_max_image
        (fun y => (Finset.univ.filter fun v => 0 < y v).card) (K.nonempty_of_mem_faces hs)
      have key (b) (hb : b ∈ s) (v) (hv : a v = 0) : b v = 0 := by
        by_contra! hv'
        obtain ⟨w, hw, hw'⟩ : ∃ w, 0 < a w ∧ ¬0 < b w := by
          by_contra! h
          refine (hmax b hb).not_gt (Finset.card_lt_card (Finset.ssubset_iff_of_subset
            (fun w hw => ?_) |>.2 ⟨v, ?_, ?_⟩))
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ w, h w (Finset.mem_filter.1 hw).2⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ v, (hpos b hb v).lt_of_ne' hv'⟩
          · simp [hv]
        obtain h | h := hord s hs v w
        · exact (hw.trans_le (h a (subset_convexHull ℝ _ ha))).ne' hv
        · exact hw' (((hpos b hb v).lt_of_ne' hv').trans_le (h b (subset_convexHull ℝ _ hb)))
      obtain ⟨x, rfl, t, ht, hx⟩ := h ha
      refine .trans ?_ (hT ht)
      rw [← hcell (hTS ht)]
      refine convexHull_min (fun b hb => ?_) (convex_convexHull ℝ _)
      obtain ⟨y, hy, rfl⟩ := hsp.subset (K.convexHull_subset_space hs (subset_convexHull ℝ _ hb))
      rw [hcell (hTS ht)]
      refine ⟨⟨y, hy⟩, rfl, t, rfl, fun v hv => hx ?_⟩
      obtain ⟨hv, hv'⟩ := mem_support.1 hv
      exact mem_support.2 ⟨hv, fun h => hv' (key _ hb ⟨v, hv⟩ h)⟩
    · obtain ⟨r, hr, hsr⟩ := hsub s hs
      have hyt : S.coords x.1 ∈ convexHull ℝ (cell t : Set (S.vertexFinset → ℝ)) :=
        hcell (hTS ht) ▸ ⟨x, rfl, t, rfl, hx⟩
      exact ((convexHull_subset_of_openFace_mem hr (hmem (hTS ht)) ((subset_convexHull ℝ _).trans
        hsr) hy hyt).trans (hcell (hTS ht)).subset).trans (hT ht)
  · rw [← hcell ht] at h
    exact ((K.indep hs).card_le_card_of_subset_affineSpan
      (h.trans (convexHull_subset_affineSpan _))).trans (Finset.card_image_le.trans
        Finset.card_image_le)

end DefectTQFT.StratifiedComplex
