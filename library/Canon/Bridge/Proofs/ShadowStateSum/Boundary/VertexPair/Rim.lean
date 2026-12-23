/-
The spheres of the two halves of a corner, carried to each other.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Ball
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension

/-!
# The two spheres of a corner

With angles on the half circles of the triangles that agree where the halves meet, each band is a
rectangle; so the two spheres correspond: the common part is fixed, a band goes to the band by
its coordinates, and the disc of an edge by coning what this gives on its circle.

## Main definitions

* `Canon.ShadowRow.IsVertexAngles`: the angles, and the two sides of each triangle;
* `Canon.ShadowRow.cornerRim`: the sphere less the open discs of the edges;
* `Canon.ShadowRow.bandSet`, `Canon.ShadowRow.pathCoord`: a band and its coordinates.

## Main results

* `Canon.ShadowRow.IsVertexAngles.exists_sphereMap`: the correspondence of the spheres.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
  Topology

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- Maps on finitely many closed sets that agree where these meet are one map on their union. -/
theorem exists_glue {ι α β : Type*} [Finite ι] [TopologicalSpace α] [TopologicalSpace β]
    [Nonempty β] {S : ι → Set α} {f : ι → α → β} (hS : ∀ i, IsClosed (S i))
    (hf : ∀ i, ContinuousOn (f i) (S i)) (he : ∀ i j, EqOn (f i) (f j) (S i ∩ S j)) :
    ∃ g : α → β, ContinuousOn g (⋃ i, S i) ∧ ∀ i, EqOn g (f i) (S i) := by
  classical
  let g : α → β := fun x => if h : ∃ i, x ∈ S i then f h.choose x else Classical.arbitrary β
  have hg : ∀ i, EqOn g (f i) (S i) := fun i x hx => by
    have h : ∃ j, x ∈ S j := ⟨i, hx⟩
    simp only [g, dif_pos h]
    exact he _ i ⟨h.choose_spec, hx⟩
  exact ⟨g, (locallyFinite_of_finite S).continuousOn_iUnion hS fun i => (hf i).congr (hg i), hg⟩

variable {K : SimplicialComplex ℝ E} {X : Set E} {v : E} {A : Bool → Set E}

/-- The band of a triangle on the side `b`. -/
def bandSet (K : SimplicialComplex ℝ E) (X : Set E) (v : E) (A : Bool → Set E) (t : Finset E)
    (b : Bool) : Set E :=
  cornerPiece K X v ∩ levelPiece K X t ∩ A b

/-- The sphere of a half without the inside of the discs of the edges. -/
def cornerRim (K : SimplicialComplex ℝ E) (X : Set E) (v : E) (A : Bool → Set E) (b : Bool) :
    Set E :=
  cornerPiece K X v ∩ A b ∩ (A (!b) ∪ ⋃ t ∈ facesAt K X v 3, levelPiece K X t)

/-- The coordinates of a band: the place along the path and the angle. -/
def pathCoord (ends : facesAt K X v 3 → Bool → facesAt K X v 2)
    (θ : facesAt K X v 3 → Bool → E → ℝ) (t : facesAt K X v 3) (b : Bool) (x : E) : ℝ × ℝ :=
  (pathPlace K t (ends t false) (ends t true) x, θ t b (fibrePoint K t x))

/-- Angles on the half circles of the triangles, agreeing where the halves meet, and the two
sides of each triangle at the vertex. -/
structure IsVertexAngles (A : Bool → Set E) (ends : facesAt K X v 3 → Bool → facesAt K X v 2)
    (θ : facesAt K X v 3 → Bool → E → ℝ) : Prop where
  union_ends : ∀ t, (ends t false : Finset E) ∪ ends t true = t
  continuousOn : ∀ t b, ContinuousOn (θ t b) (levelFibre K X t ∩ A b)
  bijOn : ∀ t b, BijOn (θ t b) (levelFibre K X t ∩ A b) (Icc (-1) 1)
  eqOn : ∀ t, EqOn (θ t true) (θ t false) (levelFibre K X t ∩ (A true ∩ A false))

variable (h : IsVertexCut K X v A) {ends : facesAt K X v 3 → Bool → facesAt K X v 2}
  {θ : facesAt K X v 3 → Bool → E → ℝ} (hθ : IsVertexAngles A ends θ)

namespace IsVertexAngles

variable [FiniteDimensional ℝ E]

include h hθ

omit [FiniteDimensional ℝ E] in
theorem bijOn_pathCoord (t : facesAt K X v 3) (b : Bool) :
    BijOn (pathCoord ends θ t b) (bandSet K X v A t b) bandDomain := by
  have hP := bijOn_pathPlace h.card_le t.2 (ends t false).2 (ends t true).2 (hθ.union_ends t)
  have hA := fun x (hx : x ∈ levelPiece K X t.1) => h.fibrePoint_iff b t t.2.1 t.2.2.1 x hx
  refine ⟨fun x hx => ⟨(hP.mapsTo hx.1).1,
    (hθ.bijOn t b).mapsTo ⟨(hP.mapsTo hx.1).2, (hA x hx.1.2).2 hx.2⟩⟩,
    fun x hx y hy e => ?_, fun p hp => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact hP.injOn hx.1 hy.1 (Prod.ext e1 ((hθ.bijOn t b).injOn
      ⟨(hP.mapsTo hx.1).2, (hA x hx.1.2).2 hx.2⟩ ⟨(hP.mapsTo hy.1).2, (hA y hy.1.2).2 hy.2⟩ e2))
  · obtain ⟨z, hz, e⟩ := (hθ.bijOn t b).surjOn hp.2
    obtain ⟨x, hx, e'⟩ := hP.surjOn (show (p.1, z) ∈ _ from ⟨hp.1, hz.1⟩)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    exact ⟨x, ⟨hx, (hA x hx.2).1 (e2 ▸ hz.2)⟩, Prod.ext e1 (by
      show θ t b (fibrePoint K t x) = p.2
      rw [e2, e])⟩

theorem pathCoord_snd_iff {t : facesAt K X v 3} {b : Bool} {x : E}
    (hx : x ∈ bandSet K X v A t b) :
    ((pathCoord ends θ t b x).2 = -1 ∨ (pathCoord ends θ t b x).2 = 1) ↔ x ∈ A (!b) := by
  rw [← h.fibrePoint_iff (!b) t t.2.1 t.2.2.1 x hx.1.2]
  exact h.abs_angle_eq_one_iff t.2 (hθ.continuousOn t b) (hθ.bijOn t b)
    ⟨(fibrePoint_spec t.2.1.2 ⟨v, t.2.2.1⟩ hx.1.2).1, (h.fibrePoint_iff b t t.2.1 t.2.2.1 x hx.1.2).2 hx.2⟩

omit [FiniteDimensional ℝ E] in
theorem pathCoord_congr {t : facesAt K X v 3} {x : E} (hx : x ∈ cornerPiece K X v ∩ levelPiece K X t)
    (hA : ∀ b, x ∈ A b) (b b' : Bool) : pathCoord ends θ t b x = pathCoord ends θ t b' x := by
  have hf := fun b => (h.fibrePoint_iff b t t.2.1 t.2.2.1 x hx.2).2 (hA b)
  have := hθ.eqOn t ⟨(fibrePoint_spec t.2.1.2 ⟨v, t.2.2.1⟩ hx.2).1, hf true, hf false⟩
  simp only [pathCoord]
  cases b <;> cases b' <;> simp [this]

omit [FiniteDimensional ℝ E] h in
theorem ends_eq_or {t : facesAt K X v 3} {e : facesAt K X v 2} (hsub : (e : Finset E) ⊆ t) :
    e = ends t false ∨ e = ends t true :=
  (eq_or_eq_of_subset e.2 (ends t false).2 (ends t true).2 (by rwa [hθ.union_ends t])).imp
    Subtype.ext Subtype.ext

omit [FiniteDimensional ℝ E] in
/-- A band meets the disc of an edge in an end. -/
theorem mem_levelFibre_iff {t : facesAt K X v 3} {b : Bool} {x : E} (e : facesAt K X v 2)
    (hx : x ∈ bandSet K X v A t b) :
    x ∈ levelFibre K X e ↔ ∃ s, ends t s = e ∧ (pathCoord ends θ t b x).1 = endTime s := by
  have key : ∀ s, x ∈ levelFibre K X (ends t s : Finset E) ↔
      (pathCoord ends θ t b x).1 = endTime s := by
    intro s
    cases s
    · exact mem_levelFibre_iff_pathPlace h.card_le t.2 (ends t false).2 (ends t true).2
        (hθ.union_ends t) hx.1
    · rw [mem_levelFibre_iff_pathPlace h.card_le t.2 (ends t true).2 (ends t false).2
        (by rw [Finset.union_comm, hθ.union_ends t]) hx.1, pathPlace_swap, sub_eq_zero, eq_comm]
      rfl
  refine ⟨fun hxe => ?_, fun ⟨s, he, hs⟩ => he ▸ (key s).2 hs⟩
  rcases hθ.ends_eq_or (subset_of_mem_levelFibre e.2.1 h.card_le ⟨hxe, hx.1.2⟩) with rfl | rfl
  exacts [⟨false, rfl, (key false).1 hxe⟩, ⟨true, rfl, (key true).1 hxe⟩]

theorem continuousOn_pathCoord (t : facesAt K X v 3) (b : Bool) :
    ContinuousOn (pathCoord ends θ t b) (bandSet K X v A t b) := by
  have hne : t.1.Nonempty := ⟨v, t.2.2.1⟩
  have hw : ∀ e : Finset E, ContinuousOn (fun x => ∑ u ∈ e, pieceWeight K t x u) (levelPiece K X t) :=
    fun e => continuousOn_finsetSum _ fun u _ => continuousOn_pieceWeight h.finite t.2.1.2 hne h.card_le u
  refine (((continuousOn_const.add (hw _)).sub (hw _)).mono fun x hx => hx.1.2).prodMk
    ((hθ.continuousOn t b).comp ((continuousOn_fibrePoint h.finite t).mono fun x hx => hx.1.2.1.1) ?_)
  exact fun x hx => ⟨(fibrePoint_spec t.2.1.2 hne hx.1.2).1,
    (h.fibrePoint_iff b t t.2.1 t.2.2.1 x hx.1.2).2 hx.2⟩

omit hθ in
theorem isCompact_bandSet (t : facesAt K X v 3) (b : Bool) : IsCompact (bandSet K X v A t b) :=
  (h.isCompact_cornerPiece.inter_right (isCompact_levelPiece h.finite _).isClosed).inter_right
    (h.isClosed_side b)

omit hθ in
theorem isCompact_cornerRim (b : Bool) : IsCompact (cornerRim K X v A b) :=
  (h.isCompact_cornerPiece.inter_right (h.isClosed_side b)).inter_right
    ((h.isClosed_side _).union
      ((h.finite_facesAt 3).isClosed_biUnion fun _ _ => (isCompact_levelPiece h.finite _).isClosed))

omit [DecidableEq E] [FiniteDimensional ℝ E] h hθ in
theorem cornerRim_subset_cornerSphere (b : Bool) :
    cornerRim K X v A b ⊆ cornerSphere K X v A b :=
  fun _ hx => ⟨hx.1, hx.2.imp id .inr⟩

/-- The common part and the bands of the two halves correspond, the common part fixed. -/
theorem exists_rimMap :
    ∃ g : Bool → E → E, (∀ b, ContinuousOn (g b) (cornerRim K X v A b) ∧
      MapsTo (g b) (cornerRim K X v A b) (cornerRim K X v A (!b)) ∧
      (∀ x ∈ cornerRim K X v A b, g (!b) (g b x) = x) ∧
      ∀ (t : facesAt K X v 3), ∀ x ∈ bandSet K X v A t b, g b x ∈ bandSet K X v A t (!b) ∧
        pathCoord ends θ t (!b) (g b x) = pathCoord ends θ t b x) ∧
      ∀ b, ∀ x ∈ cornerPiece K X v ∩ A b ∩ A (!b), g b x = x := by
  classical
  have : Nonempty E := ⟨0⟩
  have : Finite (facesAt K X v 3) := (h.finite_facesAt 3).to_subtype
  let C := bandSet K X v A
  let β : facesAt K X v 3 → Bool → ℝ × ℝ → E := fun t b =>
    invFunOn (pathCoord ends θ t b) (C t b)
  let f : facesAt K X v 3 → Bool → E → E := fun t b x => β t (!b) (pathCoord ends θ t b x)
  have hf : ∀ (t : facesAt K X v 3) b, ∀ x ∈ C t b, f t b x ∈ C t (!b) ∧
      pathCoord ends θ t (!b) (f t b x) = pathCoord ends θ t b x := fun t b x hx => by
    have := (hθ.bijOn_pathCoord h t (!b)).surjOn ((hθ.bijOn_pathCoord h t b).mapsTo hx)
    exact ⟨invFunOn_mem this, invFunOn_eq this⟩
  have hfc : ∀ (t : facesAt K X v 3) b, ContinuousOn (f t b) (C t b) := fun t b =>
    ((Canon.continuousOn_invFunOn (isCompact_bandSet h t (!b)) (hθ.continuousOn_pathCoord h t (!b))
      (hθ.bijOn_pathCoord h t (!b)).injOn).mono (hθ.bijOn_pathCoord h t (!b)).image_eq.superset).comp
      (hθ.continuousOn_pathCoord h t b) (hθ.bijOn_pathCoord h t b).mapsTo
  have hfix : ∀ (t : facesAt K X v 3) b, ∀ x ∈ C t b, x ∈ A (!b) → f t b x = x := fun t b x hx hx' =>
    (hθ.bijOn_pathCoord h t (!b)).injOn (hf t b x hx).1 ⟨hx.1, hx'⟩ ((hf t b x hx).2.trans
      (hθ.pathCoord_congr h hx.1 (fun c => by cases b <;> cases c <;> first | exact hx.2 | exact hx') _ _))
  have heq : ∀ (t t' : facesAt K X v 3) b, ∀ x ∈ C t b, x ∈ C t' b → t = t' :=
    fun t t' b x hx hx' => Subtype.ext (eq_of_mem_inter h.card_le t.2 t'.2 hx.1.2 hx'.1.2)
  -- the common part and the bands
  let S : Bool → Unit ⊕ facesAt K X v 3 → Set E := fun b i =>
    i.elim (fun _ => cornerPiece K X v ∩ A b ∩ A (!b)) fun t => C t b
  have hS : ∀ b i, IsClosed (S b i) := fun b i => by
    cases i
    · exact ((h.isCompact_cornerPiece.isClosed.inter (h.isClosed_side b)).inter (h.isClosed_side _))
    · exact (isCompact_bandSet h _ b).isClosed
  choose g₀ hg₀c hg₀ using fun b => exists_glue (hS b)
    (f := fun i => i.elim (fun _ => id) fun t => f t b)
    (fun i => by cases i; exacts [continuousOn_id, hfc _ b]) (fun i j x hx => by
      rcases i with _ | t <;> rcases j with _ | t'
      · rfl
      · exact (hfix t' b x hx.2 hx.1.2).symm
      · exact hfix t b x hx.1 hx.2.2
      · rw [heq t t' b x hx.1 hx.2])
  let R : Bool → Set E := fun b => ⋃ i, S b i
  have hRm : ∀ b, ∀ x ∈ R b, g₀ b x ∈ R (!b) ∧ g₀ (!b) (g₀ b x) = x := by
    intro b x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rcases i with u | t
    · rw [hg₀ b (.inl u) hi]
      have hi' : x ∈ S (!b) (.inl u) := ⟨⟨hi.1.1, hi.2⟩, by rw [Bool.not_not]; exact hi.1.2⟩
      exact ⟨mem_iUnion.2 ⟨.inl u, hi'⟩, hg₀ (!b) (.inl u) hi'⟩
    · rw [hg₀ b (.inr t) hi]
      refine ⟨mem_iUnion.2 ⟨.inr t, (hf t b x hi).1⟩, (hg₀ (!b) (.inr t) (hf t b x hi).1).trans ?_⟩
      obtain ⟨h1, h2⟩ := hf t (!b) _ (hf t b x hi).1
      show f t (!b) (f t b x) = x
      rw [Bool.not_not] at h1 h2
      exact (hθ.bijOn_pathCoord h t b).injOn h1 hi (h2.trans (hf t b x hi).2)
  have hR : ∀ b, R b = cornerRim K X v A b := fun b => by
    refine Subset.antisymm (iUnion_subset fun i => ?_) fun x hx => ?_
    · rcases i with u | t
      exacts [fun x hx => ⟨hx.1, .inl hx.2⟩,
        fun x hx => ⟨⟨hx.1.1, hx.2⟩, .inr (mem_iUnion₂.2 ⟨t, t.2, hx.1.2⟩)⟩]
    · rcases hx.2 with hA | hB
      · exact mem_iUnion.2 ⟨.inl (), hx.1, hA⟩
      · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hB
        exact mem_iUnion.2 ⟨.inr ⟨t, ht⟩, ⟨hx.1.1, hxt⟩, hx.1.2⟩
  refine ⟨g₀, fun b => ⟨(hg₀c b).mono (hR b).superset, fun x hx => ?_, fun x hx => ?_, fun t x hx => ?_⟩,
    fun b x hx => hg₀ b (.inl ()) hx⟩
  · exact (hR (!b)).subset (hRm b x ((hR b).superset hx)).1
  · exact (hRm b x ((hR b).superset hx)).2
  · rw [hg₀ b (.inr t) hx]
    exact hf t b x hx

/-- **The spheres of the halves correspond**, the common part fixed, band to band by the
coordinates and disc to disc. -/
theorem exists_sphereMap :
    ∃ g : Bool → E → E, ∀ b, ContinuousOn (g b) (cornerSphere K X v A b) ∧
      MapsTo (g b) (cornerSphere K X v A b) (cornerSphere K X v A (!b)) ∧
      (∀ x ∈ cornerSphere K X v A b, g (!b) (g b x) = x) ∧
      (∀ x ∈ cornerPiece K X v ∩ A b ∩ A (!b), g b x = x) ∧
      (∀ (e : facesAt K X v 2), MapsTo (g b) (levelFibre K X e ∩ A b) (levelFibre K X e ∩ A (!b))) ∧
      ∀ (t : facesAt K X v 3), ∀ x ∈ bandSet K X v A t b, g b x ∈ bandSet K X v A t (!b) ∧
        pathCoord ends θ t (!b) (g b x) = pathCoord ends θ t b x := by
  classical
  have : Nonempty E := ⟨0⟩
  have : Finite (facesAt K X v 2) := (h.finite_facesAt 2).to_subtype
  obtain ⟨g₀, hg₀, hfix⟩ := hθ.exists_rimMap h
  let R : Bool → Set E := cornerRim K X v A
  have hg₀c : ∀ b, ContinuousOn (g₀ b) (R b) := fun b => (hg₀ b).1
  have hRm : ∀ b, ∀ x ∈ R b, g₀ b x ∈ R (!b) ∧ g₀ (!b) (g₀ b x) = x := fun b x hx =>
    ⟨(hg₀ b).2.1 hx, (hg₀ b).2.2.1 x hx⟩
  -- a disc of an edge meets them in its circle, and this is kept
  have hkeep : ∀ b (e : facesAt K X v 2), ∀ x ∈ R b, x ∈ levelFibre K X e →
      g₀ b x ∈ levelFibre K X e ∩ A (!b) := by
    intro b e x hx hxe
    refine ⟨?_, (hRm b x hx).1.1.2⟩
    rcases hx.2 with hA | hB
    · rw [hfix b x ⟨hx.1, hA⟩]
      exact hxe
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hB
      obtain ⟨hf₁, hf₂⟩ := (hg₀ b).2.2.2 ⟨t, ht⟩ x ⟨⟨hx.1.1, hxt⟩, hx.1.2⟩
      refine (hθ.mem_levelFibre_iff h e hf₁).2 ?_
      obtain ⟨s, he, hs⟩ := (hθ.mem_levelFibre_iff h (t := ⟨t, ht⟩) e ⟨⟨hx.1.1, hxt⟩, hx.1.2⟩).1 hxe
      exact ⟨s, he, ((congrArg Prod.fst hf₂).trans hs)⟩
  choose d hdc hd hds using fun (e : facesAt K X v 2) b => h.exists_discMap e.2 b
  have hcirc : ∀ e b, ∀ z ∈ closedBall (0 : ℂ) 1, d e b z ∈ R b ↔ z ∈ sphere (0 : ℂ) 1 := by
    intro e b z hz
    have hm := (hd e b).mapsTo hz
    have hC := levelFibre_subset_cornerPiece e.2 hm.1
    refine ⟨fun hR => ?_, fun hs => ?_⟩
    · obtain ⟨w, hw, hwz⟩ := (hds e b).superset (show d e b z ∈ _ from ⟨hm, hR.2⟩)
      rwa [← (hd e b).injOn (sphere_subset_closedBall hw) hz hwz]
    · exact ⟨⟨hC, hm.2⟩, ((hds e b).subset (mem_image_of_mem _ hs)).2⟩
  let c : ∀ (_ : facesAt K X v 2) (_ : Bool), ℂ → ℂ := fun e b z =>
    invFunOn (d e (!b)) (closedBall 0 1) (g₀ b (d e b z))
  have hc : ∀ e b, ∀ z ∈ sphere (0 : ℂ) 1,
      c e b z ∈ sphere (0 : ℂ) 1 ∧ d e (!b) (c e b z) = g₀ b (d e b z) := by
    intro e b z hz
    have hR := (hcirc e b z (sphere_subset_closedBall hz)).2 hz
    have hsurj := (hd e (!b)).surjOn (hkeep b e _ hR ((hd e b).mapsTo (sphere_subset_closedBall hz)).1)
    have hmem : c e b z ∈ closedBall (0 : ℂ) 1 := invFunOn_mem hsurj
    have heq : d e (!b) (c e b z) = g₀ b (d e b z) := invFunOn_eq hsurj
    exact ⟨(hcirc e (!b) _ hmem).1 (heq ▸ (hRm b _ hR).1), heq⟩
  let γ : facesAt K X v 2 → Bool → sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun e b z =>
    ⟨c e b z, (hc e b z z.2).1⟩
  have hγc : ∀ e b, Continuous (γ e b) := fun e b => by
    refine Continuous.subtype_mk (f := fun z : sphere (0 : ℂ) 1 => c e b z) ?_ _
    refine ContinuousOn.domRestrict (f := c e b) ?_
    refine ((Canon.continuousOn_invFunOn (isCompact_closedBall _ _) (hdc e (!b))
      (hd e (!b)).injOn).mono (hd e (!b)).image_eq.superset).comp
      ((hg₀c b).comp ((hdc e b).mono sphere_subset_closedBall) fun z hz =>
        (hcirc e b z (sphere_subset_closedBall hz)).2 hz) fun z hz => ?_
    exact hkeep b e _ ((hcirc e b z (sphere_subset_closedBall hz)).2 hz)
      ((hd e b).mapsTo (sphere_subset_closedBall hz)).1
  have hγ : ∀ e b z, γ e (!b) (γ e b z) = z := fun e b z => by
    refine Subtype.ext ?_
    obtain ⟨h1, h2⟩ := hc e b z z.2
    obtain ⟨h3, h4⟩ := hc e (!b) _ h1
    rw [Bool.not_not] at h4
    refine (hd e b).injOn (sphere_subset_closedBall h3) (sphere_subset_closedBall z.2) ?_
    show d e b (c e (!b) (c e b z)) = d e b z
    rw [h4, h2]
    exact (hRm b _ ((hcirc e b z (sphere_subset_closedBall z.2)).2 z.2)).2
  let F : facesAt K X v 2 → Bool → E → E := fun e b x =>
    d e (!b) (radialMap (γ e b) (invFunOn (d e b) (closedBall 0 1) x))
  have hball : ∀ e b, ∀ z ∈ closedBall (0 : ℂ) 1, radialMap (γ e b) z ∈ closedBall (0 : ℂ) 1 :=
    fun e b z hz => by rwa [mem_closedBall_zero_iff, norm_radialMap, ← mem_closedBall_zero_iff]
  have hFd : ∀ e b, ∀ z ∈ closedBall (0 : ℂ) 1, F e b (d e b z) = d e (!b) (radialMap (γ e b) z) :=
    fun e b z hz => by simp only [F]; rw [(hd e b).injOn.leftInvOn_invFunOn hz]
  let T : Bool → Option (facesAt K X v 2) → Set E := fun b i =>
    i.elim (R b) fun e => levelFibre K X e ∩ A b
  have hTc : ∀ b i, IsClosed (T b i) := fun b i => by
    cases i with
    | none => exact (isCompact_cornerRim h b).isClosed
    | some e =>
      show IsClosed (levelFibre K X e ∩ A b)
      rw [← (hd e b).image_eq]
      exact ((isCompact_closedBall _ _).image_of_continuousOn (hdc e b)).isClosed
  have hT : ∀ b, ⋃ i, T b i = cornerSphere K X v A b := by
    intro b
    refine Subset.antisymm (iUnion_subset fun i => ?_) fun x hx => ?_
    · cases i with
      | none => exact cornerRim_subset_cornerSphere b
      | some e =>
        exact fun x hx => ⟨⟨levelFibre_subset_cornerPiece e.2 hx.1, hx.2⟩,
          .inr (.inl (mem_iUnion₂.2 ⟨e, e.2, hx.1⟩))⟩
    · rcases hx.2 with hA | hN | hB
      · exact mem_iUnion.2 ⟨none, hx.1, .inl hA⟩
      · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hN
        exact mem_iUnion.2 ⟨some ⟨e, he⟩, hxe, hx.1.2⟩
      · exact mem_iUnion.2 ⟨none, hx.1, .inr hB⟩
  have hdisj : ∀ b (e e' : facesAt K X v 2), ∀ x ∈ T b (some e), x ∈ T b (some e') → e = e' :=
    fun b e e' x hx hx' => Subtype.ext (Finset.eq_of_subset_of_card_le
      (subset_of_mem_levelFibre e.2.1 h.card_le ⟨hx.1, hx'.1.1⟩) (by rw [e.2.2.2, e'.2.2.2]))
  have hagree : ∀ b (e : facesAt K X v 2), ∀ x ∈ R b, x ∈ T b (some e) → g₀ b x = F e b x := by
    intro b e x hx hxe
    obtain ⟨z, hz, rfl⟩ := (hd e b).surjOn hxe
    have hs := (hcirc e b z hz).1 hx
    rw [hFd e b z hz, radialMap_coe (γ e b) ⟨z, hs⟩]
    exact (hc e b z hs).2.symm
  choose g hgc hg using fun b => exists_glue (hTc b)
    (f := fun i => i.elim (g₀ b) fun e => F e b)
    (fun i => by
      cases i with
      | none => exact hg₀c b
      | some e =>
        exact (hdc e (!b)).comp ((continuous_radialMap (hγc e b)).comp_continuousOn
          ((Canon.continuousOn_invFunOn (isCompact_closedBall _ _) (hdc e b) (hd e b).injOn).mono
            (hd e b).image_eq.superset)) fun x hx => hball e b _ (invFunOn_mem ((hd e b).surjOn hx)))
    (fun i j x hx => by
      rcases i with _ | e <;> rcases j with _ | e'
      · rfl
      · exact hagree b e' x hx.1 hx.2
      · exact (hagree b e x hx.2 hx.1).symm
      · rw [hdisj b e e' x hx.1 hx.2])
  have hmap : ∀ b i, ∀ x ∈ T b i, g b x ∈ T (!b) i ∧ g (!b) (g b x) = x := by
    intro b i x hx
    rw [hg b i hx]
    cases i with
    | none =>
      exact ⟨(hRm b x hx).1, (hg (!b) none (hRm b x hx).1).trans (hRm b x hx).2⟩
    | some e =>
      obtain ⟨z, hz, rfl⟩ := (hd e b).surjOn hx
      show F e b (d e b z) ∈ _ ∧ _
      rw [show (some e : Option (facesAt K X v 2)).elim (g₀ b) (fun e => F e b) = F e b from rfl,
        hFd e b z hz]
      have hm : d e (!b) (radialMap (γ e b) z) ∈ T (!b) (some e) :=
        (hd e (!b)).mapsTo (hball e b z hz)
      refine ⟨hm, (hg (!b) (some e) hm).trans ?_⟩
      show F e (!b) _ = _
      rw [hFd e (!b) _ (hball e b z hz), Bool.not_not, radialMap_radialMap (hγ e b)]
  refine ⟨g, fun b => ⟨hT b ▸ hgc b, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun e x hx => (hmap b (some e) x hx).1, fun t x hx => ?_⟩⟩
  · rw [← hT b] at hx
    rw [← hT (!b)]
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, (hmap b i x hi).1⟩
  · rw [← hT b] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hmap b i x hi).2
  · exact (hg b none ⟨hx.1, .inl hx.2⟩).trans (hfix b x hx)
  · rw [hg b none ⟨⟨hx.1.1, hx.2⟩, .inr (mem_iUnion₂.2 ⟨t, t.2, hx.1.2⟩)⟩]
    exact (hg₀ b).2.2.2 t x hx

end IsVertexAngles

end Canon.ShadowRow

end
