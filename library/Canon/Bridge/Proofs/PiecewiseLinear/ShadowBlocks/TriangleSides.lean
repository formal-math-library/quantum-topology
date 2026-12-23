/-
The sides of the block at a triangle of a shadow.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexGraph
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.LinearCentres
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Sides
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereLinks
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Neighbourhood

/-!
# The two sides of a triangle block

At an inner triangle of a 4-manifold the link is a circle, so both sides of the split block of the
triangle are discs.  The stars of the centres of the edges and vertices divide the rim inside, and
an isomorphism of shadows that respects the centres carries these pieces onto those of the image.

## Main results

* `HandleCalculus.exists_circle_link_triangle`: the link.
* `HandleCalculus.isPLCell_lowChains`, `HandleCalculus.isPLCell_upChains_triangle`: the discs.
* `HandleCalculus.image_chainSet_of_vertexIso`, `HandleCalculus.mem_lowChains_image_iff`: images.
* `HandleCalculus.chainSet_lowStars`: unions of stars in the rim inside.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet space_restrict IsVertexIso centre_mem_iff)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

/-- The link of a face with one more vertex is a link in the link. -/
theorem link_insert_eq {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s.Nonempty) {u : E}
    (hu : u ∉ s) : (K.link s).link {u} = K.link (insert u s) := by
  refine SimplicialComplex.ext (Set.ext fun t ↦ ?_)
  show (t ∈ K.faces ∧ Disjoint s t ∧ s ∪ t ∈ K.faces) ∧ Disjoint {u} t ∧
      ({u} ∪ t ∈ K.faces ∧ Disjoint s ({u} ∪ t) ∧ s ∪ ({u} ∪ t) ∈ K.faces) ↔
    t ∈ K.faces ∧ Disjoint (insert u s) t ∧ insert u s ∪ t ∈ K.faces
  rw [show s ∪ ({u} ∪ t) = insert u s ∪ t by
      rw [Finset.union_left_comm, ← Finset.union_assoc, ← Finset.insert_eq],
    Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.disjoint_union_right,
    Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨⟨ht, hd, -⟩, hut, -, -, h⟩
    exact ⟨ht, ⟨hut, hd⟩, h⟩
  · rintro ⟨ht, ⟨hut, hd⟩, h⟩
    exact ⟨⟨ht, hd, K.down_closed h (Finset.union_subset_union_left (Finset.subset_insert u s))
      (hs.mono Finset.subset_union_left)⟩, hut,
      K.down_closed h (Finset.union_subset_union_left (by simp)) ⟨u, by simp⟩, ⟨hu, hd⟩, h⟩

variable [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E}
  {hc : IsCentreMap K c} {σ τ : Finset E} {X : Set E}

/-- The link of an inner triangle of a 4-manifold is a circle. -/
theorem exists_circle_link_triangle (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3)
    (hσX : (σ : Set E) ⊆ X) :
    ∃ ψ : (Fin 2 → ℝ) → E, IsPiecewiseAffineBijOn ψ (plSphere 1) (K.link σ).space := by
  obtain ⟨v, u, w, hvu, hvw, huw, rfl⟩ := Finset.card_eq_three.1 hσ3
  have hvK : ({v} : Finset E) ∈ K.faces :=
    K.down_closed hσ (by simp) (Finset.singleton_nonempty v)
  obtain ⟨ψ₀, hψ₀⟩ := exists_link_sphere (m := 3) hK hvK
    (disjoint_left.1 (disjoint_plBoundary_of_flat hX) (hσX (by simp)))
  have huK : ({u} : Finset E) ∈ (K.link {v}).faces :=
    ⟨K.down_closed hσ (by simp) (Finset.singleton_nonempty u), by simpa using hvu,
      K.down_closed hσ (by simp [Finset.insert_subset_iff]) ⟨v, by simp⟩⟩
  obtain ⟨ψ₁, hψ₁⟩ := exists_link_sphere_of_plSphere (m := 2) (finite_link hK.1 {v}) hψ₀ huK
  rw [link_insert_eq (Finset.singleton_nonempty v) (by simpa using hvu.symm)] at hψ₁
  have hwK : ({w} : Finset E) ∈ (K.link (insert u {v})).faces :=
    ⟨K.down_closed hσ (by simp) (Finset.singleton_nonempty w), by simp [huw.symm, hvw.symm],
      K.down_closed hσ (by simp [Finset.insert_subset_iff]) ⟨v, by simp⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_link_sphere_of_plSphere (m := 1) (finite_link hK.1 _) hψ₁ hwK
  rw [link_insert_eq (Finset.insert_nonempty u {v}) (by simp [huw.symm, hvw.symm])] at hψ
  exact ⟨ψ, by rwa [show ({v, u, w} : Finset E) = insert w (insert u {v}) by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]⟩

omit [DecidableEq F] [FiniteDimensional ℝ E] in
/-- A bijection of a chain set has an inverse. -/
theorem exists_symm_chainSet [FiniteDimensional ℝ F] {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite) (hc₁ : IsCentreMap T c₁) {S : Set (Finset E)} {g : E → F} {t : Set F}
    (hg : IsPiecewiseAffineBijOn g (chainSet T c₁ S) t) :
    ∃ k, IsPiecewiseAffineBijOn k t (chainSet T c₁ S) ∧ InvOn k g (chainSet T c₁ S) t := by
  rw [chainSet_eq_fullSet_derived hc₁, ← space_restrict] at hg ⊢
  exact exists_symm_space
    (L := restrict (derived T c₁ hc₁) (c₁ '' {r | r ∈ T.faces ∧ r ∈ S}))
    ((finite_derived hT).subset fun _ h ↦ h.1) hg

omit [FiniteDimensional ℝ E] in
/-- A set of chains through a vertex with a circle as rim makes a disc. -/
theorem isPLCell_chainSet {T : SimplicialComplex ℝ E} (hc₁ : IsCentreMap T c₁) {s : Finset E}
    (hs : s ∈ T.faces) {S : Set (Finset E)} (hsS : s ∈ S) (hS : ∀ r ∈ S, s ⊆ r) {m : ℕ}
    {ψ : (Fin (m + 1) → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere m) (chainSet T c₁ (S \ {s}))) :
    IsPLCell m (chainSet T c₁ S) (chainSet T c₁ (S \ {s})) := by
  have hne : (chainSet T c₁ (S \ {s})).Nonempty :=
    ⟨_, hψ.bijOn.mapsTo (show (fun _ ↦ (1 : ℝ)) ∈ plSphere m from ⟨fun _ ↦ by simp, 0, by simp⟩)⟩
  obtain ⟨hn, hray⟩ := isRadialBase_chainSet hc₁ hs hS
  rw [chainSet_eq_coneOver hs hsS hS hne]
  refine isPLCell_coneOver hψ _ fun y hy z hz a ha b hb he ↦ ?_
  have h : a • (y - c₁ s) = b • (z - c₁ s) := add_left_cancel he
  have hzy : z - c₁ s = (a / b) • (y - c₁ s) := by
    rw [div_eq_inv_mul, ← smul_smul, h, inv_smul_smul₀ hb.1.ne']
  obtain rfl := hray y hy z hz (a / b) (div_pos ha.1 hb.1) hzy
  refine ⟨rfl, ?_⟩
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, sub_eq_zero] at h
  exact h.resolve_right fun h' ↦ hn (h' ▸ hy)

/-- The part inside of the block of a triangle is a disc. -/
theorem isPLCell_lowChains (hK : K.faces.Finite) (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3)
    (hc₁ : IsCentreMap (derived K c hc) c₁) :
    IsPLCell 1 (chainSet (derived K c hc) c₁ (lowChains K c σ))
      (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})) := by
  have hS : (properFaceComplex σ (K.indep hσ)).space =
      ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, convexHull ℝ (τ : Set E) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun τ hτ x hx ↦ ?_)
    · obtain ⟨τ, ⟨hne, hτσ, hne'⟩, hxτ⟩ := mem_space_iff.1 hx
      exact mem_biUnion (show τ ∈ {τ ∈ K.faces | τ ⊂ σ} from
        ⟨K.down_closed hσ hτσ hne, hτσ.ssubset_of_ne hne'⟩) hxτ
    · exact mem_space_iff.2 ⟨τ, ⟨K.nonempty_of_mem_faces hτ.1, hτ.2.subset, hτ.2.ne⟩, hx⟩
  obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere finite_properFaceComplex
    (isCombinatorialSphere_properFaceComplex (n := 1) (K.indep hσ) hσ3)
  rw [hS] at hψ
  obtain ⟨k, hk, -⟩ := exists_symm_chainSet (finite_derived hK) hc₁
    (isPiecewiseAffineBijOn_eraseMap_lowRim hσ hK hc₁)
  exact isPLCell_chainSet hc₁ (singleton_mem_derived.2 ⟨σ, hσ, rfl⟩)
    (singleton_mem_lowChains hc hσ) (fun r hr ↦ Finset.singleton_subset_iff.2 hr.1) (hk.comp hψ)

/-- The part around of the block of an inner triangle is a disc. -/
theorem isPLCell_upChains_triangle (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3)
    (hσX : (σ : Set E) ⊆ X) (hc₁ : IsCentreMap (derived K c hc) c₁) :
    IsPLCell 1 (chainSet (derived K c hc) c₁ (upChains K c σ))
      (chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})) := by
  obtain ⟨ψ, hψ⟩ := exists_circle_link_triangle hK hX hσ hσ3 hσX
  obtain ⟨q, hq⟩ := exists_bijOn_upperLink (c := c) (hc := hc) (s := σ) hK.1
  obtain ⟨p, hp, -⟩ := exists_symm_space (finite_upperLink hK.1) hq
  obtain ⟨k, hk, -⟩ := exists_symm_chainSet (finite_derived hK.1) hc₁
    (isPiecewiseAffineBijOn_eraseMap_upRim hσ hK.1 hc₁)
  exact isPLCell_chainSet hc₁ (singleton_mem_derived.2 ⟨σ, hσ, rfl⟩)
    (singleton_mem_upChains hc hσ) (fun r hr ↦ Finset.singleton_subset_iff.2 hr.1)
    (hk.comp (hp.comp hψ))

omit [FiniteDimensional ℝ E] in
/-- The chains inside that contain the centres of some faces make the union of their stars. -/
theorem chainSet_lowStars (hc₁ : IsCentreMap (derived K c hc) c₁) (P : Set (Finset E)) :
    chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | ∃ τ ∈ P, c τ ∈ r} =
      ⋃ τ ∈ P, chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (iUnion₂_subset fun τ hτ ↦ chainSet_mono fun r hr ↦ ⟨hr.1, τ, hτ, hr.2⟩)
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card
    (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero))
  obtain ⟨-, τ, hτ, hτm⟩ := hCS hm
  refine mem_biUnion hτ ?_
  refine sum_smul_mem_chainSet (h := fun r ↦ r) (S := {r ∈ lowChains K c σ | c τ ∈ r}) (l := l)
    (by rwa [Finset.image_id']) (fun r hr ↦ ⟨(hCS hr).1, ?_⟩) (fun r _ ↦ hl r) hl1
  exact (hC.2 m hm r hr).elim (fun h ↦ h hτm) fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin r hr)).symm ▸ hτm

section Image

variable {T : SimplicialComplex ℝ E} {T' : SimplicialComplex ℝ F} {c' c₁' : Finset F → F}
  {X' : Set F} {f : E → F}

omit [FiniteDimensional ℝ E] in
/-- An isomorphism affine on the faces and respecting the centres carries chain sets of the
polyhedron onto chain sets. -/
theorem image_chainSet_of_vertexIso (hT : T.faces.Finite) (hc₁ : IsCentreMap T c₁)
    (hc₁' : IsCentreMap T' c₁') (hiso : IsVertexIso f (restrict T X) (restrict T' X'))
    (haff : ∀ s ∈ (restrict T X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcent : ∀ r ∈ (restrict T X).faces, c₁' (r.image f) = f (c₁ r)) {S : Set (Finset E)}
    {S' : Set (Finset F)} (hS : ∀ r ∈ T.faces, r ∈ S → (r : Set E) ⊆ X)
    (hS' : ∀ r ∈ T'.faces, r ∈ S' → (r : Set F) ⊆ X')
    (hiff : ∀ r ∈ (restrict T X).faces, r.image f ∈ S' ↔ r ∈ S) :
    f '' chainSet T c₁ S = chainSet T' c₁' S' := by
  classical
  have hval : ∀ C : Finset (Finset E), IsFaceChain T C → ↑C ⊆ S → ∀ l : Finset E → ℝ,
      (∀ r ∈ C, 0 ≤ l r) → ∑ r ∈ C, l r = 1 →
      f (∑ r ∈ C, l r • c₁ r) = ∑ r ∈ C, l r • c₁' (r.image f) := by
    intro C hC hCS l hl hl1
    obtain ⟨t, ht, hle⟩ := hC.exists_top (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero))
    obtain ⟨g, hg⟩ := haff t ⟨hC.1 t ht, hS t (hC.1 t ht) (hCS ht)⟩
    rw [map_sum_smul_of_affineOn hg hl hl1 fun r hr ↦ convexHull_mono
      (Finset.coe_subset.2 (hle r hr)) (openFace_subset_convexHull r (hc₁ r (hC.1 r hr)))]
    exact Finset.sum_congr rfl fun r hr ↦ by
      rw [hcent r ⟨hC.1 r hr, hS r (hC.1 r hr) (hCS hr)⟩]
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    have hmem : ∀ r ∈ C, r ∈ (restrict T X).faces := fun r hr ↦
      ⟨hC.1 r hr, hS r (hC.1 r hr) (hCS hr)⟩
    rw [hval C hC hCS l (fun r _ ↦ hl r) hl1]
    refine sum_smul_mem_chainSet (h := fun r : Finset E ↦ r.image f) ⟨?_, ?_⟩
      (fun r hr ↦ (hiff r (hmem r hr)).2 (hCS hr)) (fun r _ ↦ hl r) hl1
    · simp only [Finset.forall_mem_image]
      exact fun r hr ↦ (hiso.image_mem (hmem r hr)).1
    · simp only [Finset.forall_mem_image]
      exact fun r hr q hq ↦ (hC.2 r hr q hq).imp Finset.image_subset_image
        Finset.image_subset_image
  · obtain ⟨D, m, hD, hDS, hm, -, hm1, rfl⟩ := exists_weights_of_mem_chainSet hc₁' hy
    set C := hT.toFinset.filter fun r ↦ r ∈ S ∧ r.image f ∈ D
    have hCmem : ∀ r ∈ C, r ∈ (restrict T X).faces ∧ r ∈ S ∧ r.image f ∈ D := fun r hr ↦ by
      obtain ⟨hr, hrS, hrD⟩ := Finset.mem_filter.1 hr
      exact ⟨⟨hT.mem_toFinset.1 hr, hS r (hT.mem_toFinset.1 hr) hrS⟩, hrS, hrD⟩
    have hinj : InjOn (Finset.image f) ↑C := hiso.image_injOn.mono fun r hr ↦ (hCmem r hr).1
    have himg : C.image (Finset.image f) = D := by
      refine Finset.Subset.antisymm (Finset.image_subset_iff.2 fun r hr ↦ (hCmem r hr).2.2)
        fun q hq ↦ ?_
      obtain ⟨r, hr, rfl⟩ := hiso.faces_eq.subset
        (show q ∈ (restrict T' X').faces from ⟨hD.1 q hq, hS' q (hD.1 q hq) (hDS hq)⟩)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨hT.mem_toFinset.2 hr.1, (hiff r hr).1 (hDS hq), hq⟩)
    have hC : IsFaceChain T C := ⟨fun r hr ↦ (hCmem r hr).1.1, fun r hr q hq ↦
      (hD.2 _ (hCmem r hr).2.2 _ (hCmem q hq).2.2).imp
        (hiso.image_subset_iff (hCmem r hr).1 (hCmem q hq).1).1
        (hiso.image_subset_iff (hCmem q hq).1 (hCmem r hr).1).1⟩
    have hsum : ∑ r ∈ C, m (r.image f) = 1 := by rw [← Finset.sum_image hinj, himg, hm1]
    refine ⟨∑ r ∈ C, m (r.image f) • c₁ r, sum_smul_mem_chainSet (h := fun r ↦ r)
      (by rwa [Finset.image_id']) (fun r hr ↦ (hCmem r hr).2.1) (fun r _ ↦ hm _) hsum, ?_⟩
    rw [hval C hC (fun r hr ↦ (hCmem r hr).2.1) _ (fun r _ ↦ hm _) hsum]
    exact (Finset.sum_image (f := fun q ↦ m q • c₁' q) hinj).symm.trans (by rw [himg])

omit [FiniteDimensional ℝ E] [DecidableEq F] in
/-- A chain of centres inside a face of the polyhedron lies in it. -/
theorem coe_subset_of_mem_lowChains (hfull : fullSet K X = X) (hσX : (σ : Set E) ⊆ X)
    {r : Finset E} (hr : r ∈ (derived K c hc).faces) (h : r ∈ lowChains K c σ) :
    (r : Set E) ⊆ X := fun z hz ↦ by
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hr
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
  exact (centre_mem_iff hc hfull (hC.1 τ hτ)).2
    ((Finset.coe_subset.2 (h.2 τ (hC.1 τ hτ) (Finset.mem_image_of_mem c hτ))).trans hσX)

omit [FiniteDimensional ℝ E] [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The centre of a face of the polyhedron goes into an image only from itself. -/
theorem centre_mem_image_vertex_iff (hc : IsCentreMap K c) (hfull : fullSet K X = X) (hf : InjOn f X)
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    {r : Finset E} (hr : (r : Set E) ⊆ X) (hτ : τ ∈ (restrict K X).faces) :
    c' (τ.image f) ∈ r.image f ↔ c τ ∈ r := by
  rw [hcc τ hτ, Finset.mem_image]
  refine ⟨fun ⟨z, hz, he⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
  rwa [← hf (hr hz) ((centre_mem_iff hc hfull hτ.1).2 hτ.2) he]

omit [FiniteDimensional ℝ E] in
/-- The chains inside the image of a face are the images of those inside the face. -/
theorem mem_lowChains_image_iff {K' : SimplicialComplex ℝ F} {hc' : IsCentreMap K' c'}
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X')) (hf : IsPiecewiseAffineBijOn f X X')
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hσ : σ ∈ (restrict K X).faces) {r : Finset E}
    (hr : r ∈ (restrict (derived K c hc) X).faces) :
    r.image f ∈ lowChains K' c' (σ.image f) ↔ r ∈ lowChains K c σ := by
  refine and_congr (centre_mem_image_vertex_iff hc hfull hf.bijOn.injOn hcc hr.2 hσ) ?_
  constructor
  · intro h τ hτ hτr
    have hτX : τ ∈ (restrict K X).faces := ⟨hτ, (centre_mem_iff hc hfull hτ).1 (hr.2 hτr)⟩
    exact (hiso.image_subset_iff hτX hσ).1 (h _ (hiso.image_mem hτX).1
      ((centre_mem_image_vertex_iff hc hfull hf.bijOn.injOn hcc hr.2 hτX).2 hτr))
  · intro h τ' hτ' hτr
    obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 hτr
    obtain ⟨τ, hτ, rfl⟩ := hiso.faces_eq.subset (show τ' ∈ (restrict K' X').faces from
      ⟨hτ', (centre_mem_iff hc' hfull' hτ').1 (hze ▸ hf.bijOn.mapsTo (hr.2 hz))⟩)
    exact (hiso.image_subset_iff hτ hσ).2
      (h τ hτ.1 ((centre_mem_image_vertex_iff hc hfull hf.bijOn.injOn hcc hr.2 hτ).1 hτr))

end Image

end HandleCalculus
