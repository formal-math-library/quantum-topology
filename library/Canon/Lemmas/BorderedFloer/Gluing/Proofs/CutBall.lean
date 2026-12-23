/-
Bodies that are balls with pairs of discs in the sphere identified.
-/
import Canon.Lemmas.Brouwer.ChartedDomain
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingMap
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Balls with pairs of discs identified

A cutting map without its collars: a map of the closed ball onto a body that identifies the discs
of each pair in the sphere and nothing else, and sends the rest of the sphere onto the surface.
The pairs may be numbered by any finite type, so that two of them can be joined.

## Main definitions

* `BorderedFloer.Gluing.IsBallCut`: such a map.

## Main results

* `BorderedFloer.Gluing.IsBallCut.unique_of_notMem_curve`: one point over a point off the curves.
* `BorderedFloer.Gluing.IsBallCut.rim_subset_closure`: rims are approached from off the discs.
* `BorderedFloer.Gluing.IsBallCut.exists_spanningDisc`: every curve bounds a disc in the body.
* `BorderedFloer.Gluing.isBallCut_of_cuttingMap`: cutting maps are such maps.
-/

noncomputable section

open Set Metric Function Topology

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- The map `G` of the closed ball onto `U` identifies just the discs `d (i, true)` and
`d (i, false)` of the sphere, which span the curve `c i`, and sends the rest of the sphere onto
`F`. -/
structure IsBallCut (U F : Set X) (c : ι → Set X) (G : E3 → X) (d : ι × Bool → E2 → E3) :
    Prop where
  /-- The surface lies in the body. -/
  subset : F ⊆ U
  /-- The map is continuous. -/
  continuousOn_map : ContinuousOn G (closedBall 0 1)
  /-- It is onto. -/
  image_eq : G '' closedBall 0 1 = U
  /-- The discs are continuous. -/
  continuousOn_disc : ∀ p, ContinuousOn (d p) (closedBall 0 1)
  /-- They lie in the sphere. -/
  mapsTo_disc : ∀ p, MapsTo (d p) (closedBall 0 1) (sphere 0 1)
  /-- They are embedded and disjoint. -/
  disc_injective : ∀ {p q z w}, z ∈ closedBall (0 : E2) 1 → w ∈ closedBall (0 : E2) 1 →
    d p z = d q w → p = q ∧ z = w
  /-- The two discs of a pair are identified. -/
  apply_disc : ∀ i z, z ∈ closedBall (0 : E2) 1 → G (d (i, true) z) = G (d (i, false) z)
  /-- Nothing else is identified. -/
  eq_or_of_apply_eq : ∀ {x y}, x ∈ closedBall (0 : E3) 1 → y ∈ closedBall (0 : E3) 1 →
    G x = G y → x = y ∨ ∃ i b z, z ∈ closedBall (0 : E2) 1 ∧ x = d (i, b) z ∧ y = d (i, !b) z
  /-- Exactly the sphere off the open discs is over the surface. -/
  mem_iff : ∀ {x}, x ∈ closedBall (0 : E3) 1 →
    (G x ∈ F ↔ x ∈ sphere (0 : E3) 1 ∧ ∀ p, x ∉ d p '' ball 0 1)
  /-- The rims are over the curves. -/
  rim_eq : ∀ p, G '' (d p '' sphere 0 1) = c p.1

/-- A cutting map is a ball with pairs of discs identified. -/
theorem isBallCut_of_cuttingMap {m : ℕ} {U F : Set X} {c : Fin m → Set X}
    (P : Canon.CuttingMap U F c) : IsBallCut U F c P.toFun P.disc :=
  ⟨P.subset, P.continuousOn_toFun, P.image_eq, P.continuousOn_disc, P.mapsTo_disc,
    P.disc_injective, P.apply_disc, P.eq_or_of_apply_eq, P.mem_iff, P.rim_eq⟩

variable {U F : Set X} {c : ι → Set X} {G : E3 → X} {d : ι × Bool → E2 → E3}
  (h : IsBallCut U F c G d)

namespace IsBallCut

include h

/-- The pairs may be renumbered. -/
theorem reindex {κ : Type*} (σ : κ ≃ ι) :
    IsBallCut U F (c ∘ σ) G fun p => d (σ p.1, p.2) where
  subset := h.subset
  continuousOn_map := h.continuousOn_map
  image_eq := h.image_eq
  continuousOn_disc p := h.continuousOn_disc _
  mapsTo_disc p := h.mapsTo_disc _
  disc_injective {p q z w} hz hw e := by
    obtain ⟨h1, h2⟩ := h.disc_injective hz hw e
    simp only [Prod.mk.injEq] at h1
    exact ⟨Prod.ext (σ.injective h1.1) h1.2, h2⟩
  apply_disc i z hz := h.apply_disc _ z hz
  eq_or_of_apply_eq {x y} hx hy e := by
    refine (h.eq_or_of_apply_eq hx hy e).imp_right ?_
    rintro ⟨i, b, z, hz, e1, e2⟩
    refine ⟨σ.symm i, b, z, hz, ?_, ?_⟩ <;> simpa using ‹_›
  mem_iff {x} hx := by
    rw [h.mem_iff hx]
    refine and_congr_right fun _ => ⟨fun H p => H _, fun H p => ?_⟩
    obtain ⟨i, b⟩ := p
    simpa using H (σ.symm i, b)
  rim_eq p := h.rim_eq _

theorem disc_mem_closedBall (p : ι × Bool) {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    d p z ∈ closedBall (0 : E3) 1 :=
  sphere_subset_closedBall (h.mapsTo_disc p hz)

theorem apply_disc_not (i : ι) (b : Bool) {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    G (d (i, !b) z) = G (d (i, b) z) := by
  cases b
  exacts [h.apply_disc i z hz, (h.apply_disc i z hz).symm]

/-- A rim goes to the curve in the surface. -/
theorem apply_rim_mem (p : ι × Bool) {θ : E2} (hθ : θ ∈ sphere (0 : E2) 1) :
    G (d p θ) ∈ F ∩ c p.1 := by
  refine ⟨(h.mem_iff (h.disc_mem_closedBall p (sphere_subset_closedBall hθ))).2
    ⟨h.mapsTo_disc p (sphere_subset_closedBall hθ), ?_⟩,
    h.rim_eq p ▸ mem_image_of_mem _ (mem_image_of_mem _ hθ)⟩
  rintro q ⟨w, hw, e⟩
  obtain ⟨-, rfl⟩ := h.disc_injective (ball_subset_closedBall hw) (sphere_subset_closedBall hθ) e
  exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hθ)

theorem curve_subset (i : ι) : c i ⊆ F := by
  rw [← h.rim_eq (i, true)]
  rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
  exact (h.apply_rim_mem _ hθ).1

/-- A point of the sphere over the surface in a closed disc is on its rim. -/
theorem mem_sphere_of_disc_mem {p : ι × Bool} {z : E2} (hz : z ∈ closedBall (0 : E2) 1)
    (hF : G (d p z) ∈ F) : z ∈ sphere (0 : E2) 1 := by
  refine mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).antisymm ?_)
  by_contra hlt
  exact ((h.mem_iff (h.disc_mem_closedBall p hz)).1 hF).2 p
    ⟨z, mem_ball_zero_iff.2 (not_le.1 hlt), rfl⟩

/-- Over a point of the surface off the curves there is just one point, off the discs. -/
theorem unique_of_notMem_curve {x y : E3} (hx : x ∈ closedBall (0 : E3) 1)
    (hy : y ∈ closedBall (0 : E3) 1) (hF : G x ∈ F) (hc : G x ∉ ⋃ i, c i) (e : G y = G x) :
    y = x ∧ ∀ p, x ∉ d p '' closedBall 0 1 := by
  have hoff : ∀ p, x ∉ d p '' closedBall 0 1 := by
    rintro p ⟨z, hz, rfl⟩
    exact hc (mem_iUnion.2 ⟨_, (h.apply_rim_mem p (h.mem_sphere_of_disc_mem hz hF)).2⟩)
  refine ⟨(h.eq_or_of_apply_eq hy hx e).resolve_right ?_, hoff⟩
  rintro ⟨i, b, z, hz, -, e'⟩
  exact hoff _ ⟨z, hz, e'.symm⟩

/-- The points over a point of a curve are on the two rims. -/
theorem exists_eq_disc_of_mem_curve {x : E3} (hx : x ∈ closedBall (0 : E3) 1) {i : ι}
    (hc : G x ∈ c i) : ∃ b, ∃ θ ∈ sphere (0 : E2) 1, x = d (i, b) θ := by
  rw [← h.rim_eq (i, true)] at hc
  obtain ⟨_, ⟨θ, hθ, rfl⟩, e⟩ := hc
  rcases h.eq_or_of_apply_eq hx (h.disc_mem_closedBall _ (sphere_subset_closedBall hθ)) e.symm with
    rfl | ⟨j, b, z, hz, rfl, e'⟩
  · exact ⟨true, θ, hθ, rfl⟩
  · obtain ⟨hp, rfl⟩ := h.disc_injective (sphere_subset_closedBall hθ) hz e'
    exact ⟨b, θ, hθ, by rw [show i = j from congrArg Prod.fst hp]⟩

/-- Two rim points over one point are equal or are opposite. -/
theorem rim_eq_or {i : ι} {b b' : Bool} {θ θ' : E2} (hθ : θ ∈ sphere (0 : E2) 1)
    (hθ' : θ' ∈ sphere (0 : E2) 1) (e : G (d (i, b) θ) = G (d (i, b') θ')) : θ = θ' := by
  rcases h.eq_or_of_apply_eq (h.disc_mem_closedBall _ (sphere_subset_closedBall hθ))
    (h.disc_mem_closedBall _ (sphere_subset_closedBall hθ')) e with e' | ⟨j, s, z, hz, e1, e2⟩
  · exact (h.disc_injective (sphere_subset_closedBall hθ) (sphere_subset_closedBall hθ') e').2
  · exact (h.disc_injective (sphere_subset_closedBall hθ) hz e1).2.trans
      (h.disc_injective (sphere_subset_closedBall hθ') hz e2).2.symm

/-- Finitely many points are over each point. -/
theorem finite_fibre [Finite ι] (q : X) : {y ∈ closedBall (0 : E3) 1 | G y = q}.Finite := by
  classical
  rcases {y ∈ closedBall (0 : E3) 1 | G y = q}.eq_empty_or_nonempty with he | ⟨y₀, hy₀, rfl⟩
  · rw [he]; exact finite_empty
  let z₀ : ι × Bool → E2 := fun p =>
    if hp : ∃ z ∈ closedBall (0 : E2) 1, y₀ = d p z then hp.choose else 0
  refine ((finite_singleton y₀).union (Set.finite_range fun p : ι × Bool =>
    d (p.1, !p.2) (z₀ p))).subset ?_
  rintro y ⟨hy, e⟩
  rcases h.eq_or_of_apply_eq hy₀ hy e.symm with rfl | ⟨i, b, z, hz, e1, e2⟩
  · exact .inl rfl
  · have hex : ∃ z ∈ closedBall (0 : E2) 1, y₀ = d (i, b) z := ⟨z, hz, e1⟩
    refine .inr ⟨(i, b), ?_⟩
    show d (i, !b) (z₀ (i, b)) = y
    rw [show z₀ (i, b) = hex.choose from dif_pos hex,
      (h.disc_injective hex.choose_spec.1 hz (hex.choose_spec.2.symm.trans e1)).2, e2]

/-- A rim is approached from the sphere off all discs. -/
theorem rim_subset_closure [Finite ι] (p : ι × Bool) :
    d p '' sphere 0 1 ⊆ closure (sphere (0 : E3) 1 \ ⋃ q, d q '' closedBall 0 1) := by
  rintro _ ⟨θ, hθ, rfl⟩
  by_contra hcl
  have hθb := sphere_subset_closedBall hθ
  set O : Set E3 := (closure (sphere (0 : E3) 1 \ ⋃ q, d q '' closedBall 0 1) ∪
    ⋃ q : {q // q ≠ p}, d q.1 '' closedBall 0 1)ᶜ with hO
  have hOo : IsOpen O := (isClosed_closure.union (isClosed_iUnion_of_finite fun q =>
    ((isCompact_closedBall (0 : E2) 1).image_of_continuousOn
      (h.continuousOn_disc _)).isClosed)).isOpen_compl
  have hθO : d p θ ∈ O := by
    rintro (hm | hm)
    · exact hcl hm
    · obtain ⟨q, z, hz, e⟩ := mem_iUnion.1 hm
      exact q.2 (h.disc_injective hz hθb e).1
  -- near the point the sphere is inside the disc
  have hsub : O ∩ sphere (0 : E3) 1 ⊆ d p '' closedBall 0 1 := by
    rintro y ⟨hy, hys⟩
    by_contra hyp
    refine hy (.inl (subset_closure ⟨hys, fun hu => ?_⟩))
    obtain ⟨q, hq⟩ := mem_iUnion.1 hu
    by_cases hqp : q = p
    · exact hyp (hqp ▸ hq)
    · exact hy (.inr (mem_iUnion.2 ⟨⟨q, hqp⟩, hq⟩))
  -- so the disc would map a part of the plane about a point of its rim onto an open set
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set T : Set (sphere (0 : E3) 1) := Subtype.val ⁻¹' O
  have hT : IsOpen T := hOo.preimage continuous_subtype_val
  have hlift : ∀ y : sphere (0 : E3) 1, y ∈ T → ∃ z ∈ closedBall (0 : E2) 1, d p z = y :=
    fun y hy => hsub ⟨hy, y.2⟩
  choose! κ hκ using hlift
  have hκc : ContinuousOn κ T := fun y hy =>
    Canon.tendsto_of_unique_fibre (isCompact_closedBall (0 : E2) 1)
      (eventually_nhdsWithin_of_forall fun z hz => (hκ z hz).1) (h.continuousOn_disc p)
      (((continuous_subtype_val.continuousWithinAt (s := T) (x := y)).congr
        (fun z hz => (hκ z hz).2) (hκ y hy).2).tendsto)
      fun z hz e => (h.disc_injective hz (hκ y hy).1 (e.trans rfl)).2
  have hκi : InjOn κ T := fun y hy y' hy' e => Subtype.ext (by
    rw [← (hκ y hy).2, ← (hκ y' hy').2, e])
  have hop : IsOpen (κ '' T) := Brouwer.isOpen_image_of_charted (E := E2) (F := E2) rfl
    hT hκc hκi
  have hθimg : θ ∈ κ '' T := ⟨⟨d p θ, h.mapsTo_disc p hθb⟩, hθO,
    (h.disc_injective (hκ _ hθO).1 hθb (hκ ⟨d p θ, h.mapsTo_disc p hθb⟩ hθO).2).2⟩
  have hball : κ '' T ⊆ closedBall (0 : E2) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hκ y hy).1
  have hint := interior_maximal hball hop hθimg
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hint
  exact hint.ne (mem_sphere_zero_iff_norm.1 hθ)

/-- Every curve bounds the image of its discs. -/
theorem exists_spanningDisc [T2Space X] (i : ι) :
    ∃ D : closedBall (0 : ℂ) 1 → X, IsEmbedding D ∧ range D ⊆ U ∧
      (∀ z, D z ∈ F ↔ ‖(z : ℂ)‖ = 1) ∧ D '' {z | ‖(z : ℂ)‖ = 1} = c i := by
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ z : closedBall (0 : ℂ) 1, L z ∈ closedBall (0 : E2) 1 := fun z => by
    rw [mem_closedBall_zero_iff, L.norm_map]
    exact mem_closedBall_zero_iff.1 z.2
  refine ⟨fun z => G (d (i, true) (L z)), ?_, ?_, fun z => ?_, ?_⟩
  · refine ((h.continuousOn_map.comp_continuous ((h.continuousOn_disc _).comp_continuous
      (L.continuous.comp continuous_subtype_val) hL) fun z =>
        h.disc_mem_closedBall _ (hL z)).isClosedEmbedding fun z w e =>
          Subtype.ext (L.injective ?_)).isEmbedding
    rcases h.eq_or_of_apply_eq (h.disc_mem_closedBall _ (hL z)) (h.disc_mem_closedBall _ (hL w)) e
      with e' | ⟨j, b, v, hv, e1, e2⟩
    · exact (h.disc_injective (hL z) (hL w) e').2
    · exact (h.disc_injective (hL z) hv e1).2.trans (h.disc_injective (hL w) hv e2).2.symm
  · exact range_subset_iff.2 fun z =>
      h.image_eq ▸ mem_image_of_mem _ (h.disc_mem_closedBall _ (hL z))
  · rw [← L.norm_map]
    refine ⟨fun hF => mem_sphere_zero_iff_norm.1 (h.mem_sphere_of_disc_mem (hL z) hF), fun hz => ?_⟩
    exact (h.apply_rim_mem _ (mem_sphere_zero_iff_norm.2 hz)).1
  · rw [← h.rim_eq (i, true), image_image]
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨L z, mem_sphere_zero_iff_norm.2 ((L.norm_map _).trans hz), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖L.symm z‖ = 1 := (L.symm.norm_map z).trans (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨⟨L.symm z, mem_closedBall_zero_iff.2 hz'.le⟩, hz', by simp⟩

end IsBallCut

end BorderedFloer.Gluing
