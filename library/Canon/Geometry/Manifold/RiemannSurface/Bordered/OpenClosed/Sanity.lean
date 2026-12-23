import Canon.Geometry.Manifold.RiemannSurface.Bordered.OpenClosed
import Canon.Geometry.Manifold.RiemannSurface.Bordered.Sanity
import Canon.Lemmas.RiemannSurface.FourHoledSphere

/-!
# Tests for Riemann surfaces with open-closed boundary

Examples: the half-plane with one incoming and one outgoing open boundary, and two annuli
carrying one boundary of each of the four kinds. General facts: the boundary is cut into three
disjoint parts, isomorphisms compose, invert and preserve the free part, and a surface without
incoming closed boundary and without free boundary is empty.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace OpenClosedRiemannSurface

open EuclideanHalfSpace BorderedRiemannSurface Canon.Models.Annulus

variable {CIn COut OIn OOut : Type} {S T U : OpenClosedRiemannSurface CIn COut OIn OOut}

/-! ### The three kinds of boundary -/

theorem closedParam_mem_boundary (c : CIn ⊕ COut) (ζ : Circle) :
    S.closedParam c ζ ∈ (𝓡∂ 2).boundary S.carrier :=
  connectedComponentIn_subset _ _ ((S.range_closedParam c).subset (mem_range_self ζ))

/-- The closed boundaries, the open boundaries and the free boundary make up the boundary. -/
theorem boundary_eq_union : (𝓡∂ 2).boundary S.carrier =
    (⋃ c, range (S.closedParam c)) ∪ (⋃ o, range (S.arcParam o)) ∪ S.freeBoundary := by
  refine (union_sdiff_cancel (union_subset ?_ ?_)).symm <;>
    simp only [iUnion_subset_iff, range_subset_iff]
  · exact closedParam_mem_boundary
  · exact S.arcParam_mem_boundary

theorem disjoint_parts : Disjoint (⋃ c, range (S.closedParam c)) (⋃ o, range (S.arcParam o)) ∧
    Disjoint S.freeBoundary (⋃ c, range (S.closedParam c)) ∧
    Disjoint S.freeBoundary (⋃ o, range (S.arcParam o)) := by
  refine ⟨?_, disjoint_sdiff_left.mono_right subset_union_left,
    disjoint_sdiff_left.mono_right subset_union_right⟩
  simp only [disjoint_left, mem_iUnion, not_exists]
  rintro _ ⟨c, hc⟩ o ⟨t, rfl⟩
  exact S.arcParam_notMem_closed o t c hc

/-- Incoming closed boundaries follow the boundary orientation, outgoing ones run against it. -/
theorem closed_sense :
    ∀ (A B C D : Type) (S : OpenClosedRiemannSurface A B C D),
      (∀ c t, 0 < boundarySpeed (fun u => S.closedParam (Sum.inl c) (Circle.exp u)) univ t) ∧
      ∀ c t, boundarySpeed (fun u => S.closedParam (Sum.inr c) (Circle.exp u)) univ t < 0 :=
  fun _ _ _ _ S => ⟨fun c t => by simpa using S.closedParam_sense (Sum.inl c) t,
    fun c t => by simpa using S.closedParam_sense (Sum.inr c) t⟩

/-- Incoming open boundaries follow the boundary orientation, outgoing ones run against it. -/
theorem open_sense :
    ∀ (A B C D : Type) (S : OpenClosedRiemannSurface A B C D),
      (∀ o, ∀ t ∈ Icc (0 : ℝ) 1, 0 < boundarySpeed
        (S.arcParam (Sum.inl o) ∘ projIcc 0 1 zero_le_one) (Icc 0 1) t) ∧
      ∀ o, ∀ t ∈ Icc (0 : ℝ) 1, boundarySpeed
        (S.arcParam (Sum.inr o) ∘ projIcc 0 1 zero_le_one) (Icc 0 1) t < 0 :=
  fun _ _ _ _ S => ⟨fun o t ht => by simpa using S.arcParam_sense (Sum.inl o) t ht,
    fun o t ht => by simpa using S.arcParam_sense (Sum.inr o) t ht⟩

/-- Without incoming closed boundary and without free boundary there is no surface at all; so a
closed surface, or one with outgoing closed boundaries only, is excluded. -/
theorem isEmpty_of_freeBoundary_eq_empty (S : OpenClosedRiemannSurface Empty COut OIn OOut)
    (h : S.freeBoundary = ∅) : IsEmpty S.carrier := ⟨fun x => by
  rcases S.standing x with ⟨c, -⟩ | ⟨y, -, hy, hc, ho⟩
  · exact c.elim
  · refine eq_empty_iff_forall_notMem.1 h y ⟨hy, ?_⟩
    rintro (h' | h') <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exacts [hc i hi, ho i hi]⟩

theorem isEmpty_of_boundary_eq_empty (S : OpenClosedRiemannSurface Empty COut OIn OOut)
    (h : (𝓡∂ 2).boundary S.carrier = ∅) : IsEmpty S.carrier :=
  isEmpty_of_freeBoundary_eq_empty S (subset_eq_empty sdiff_subset h)

/-- Each component by itself meets the requirement: its boundary is never made of outgoing closed
boundaries only. -/
theorem not_only_outgoing_closed :
    ∀ (A B C D : Type) (S : OpenClosedRiemannSurface A B C D) (x : S.carrier),
      ¬ ∀ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary S.carrier →
        ∃ c, y ∈ range (S.closedParam (Sum.inr c)) := fun A B C D S x h => by
  rcases S.standing x with ⟨c, ζ, hc⟩ | ⟨y, hy, hb, hc, -⟩
  · obtain ⟨c', ζ', h'⟩ := h _ hc (closedParam_mem_boundary _ _)
    exact Sum.inr_ne_inl (Prod.ext_iff.1 (@S.injective_closedParam (.inr c', ζ') (.inl c, ζ) h')).1
  · obtain ⟨c', h'⟩ := h y hy hb
    exact hc _ h'

/-! ### Isomorphisms -/

theorem isHolomorphic_id {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] :
    IsHolomorphic (id : X → X) := ⟨continuous_id, fun e he e' he' => by
  have h := BorderedRiemannSurface.isHolomorphicInside e he e' he'
  rw [OpenPartialHomeomorph.trans_source] at h
  exact h⟩

theorem isoVia_id : S.IsoVia S id :=
  ⟨Diffeomorph.refl _ _ _, rfl, ⟨isHolomorphic_id, isHolomorphic_id⟩, fun _ _ => rfl,
    fun _ _ => rfl⟩

theorem exists_isoVia_symm {Φ : S.carrier → T.carrier} (h : S.IsoVia T Φ) :
    ∃ Ψ, T.IsoVia S Ψ ∧ Function.LeftInverse Ψ Φ ∧ Function.RightInverse Ψ Φ := by
  obtain ⟨e, rfl, ⟨h₁, h₂⟩, hc, ho⟩ := h
  refine ⟨e.symm, ⟨e.symm, rfl, ⟨h₂, h₁⟩, fun c ζ => ?_, fun o t => ?_⟩, e.symm_apply_apply,
    e.apply_symm_apply⟩
  · rw [← hc c ζ, e.symm_apply_apply]
  · rw [← ho o t, e.symm_apply_apply]

/-- An isomorphism carries the free boundary onto the free boundary. -/
theorem image_freeBoundary {Φ : S.carrier → T.carrier} (h : S.IsoVia T Φ) :
    Φ '' S.freeBoundary = T.freeBoundary := by
  obtain ⟨e, rfl, -, hc, ho⟩ := h
  rw [freeBoundary, freeBoundary, image_sdiff (f := ⇑e) e.injective, e.image_boundary (by simp),
    image_union, image_iUnion, image_iUnion]
  simp only [← range_comp, Function.comp_def, hc, ho]

/-! ### The half-plane with two open boundaries -/

/-- On the real line: incoming from `0` to `1`, outgoing from `3` to `2`. -/
def linePoint : Fin 1 ⊕ Fin 1 → ℝ → ℝ
  | .inl _, u => 1 * u + 0
  | .inr _, u => -1 * u + 3

theorem ofComplex_ofReal_injective {x y : ℝ} (h : ofComplex x = ofComplex y) : x = y := by
  have hx := congrArg (fun v => toComplex v) h
  simp only [toComplex_ofComplex (z := (x : ℂ)) (by simp),
    toComplex_ofComplex (z := (y : ℂ)) (by simp)] at hx
  exact_mod_cast hx

theorem ofComplex_mem_boundary_iff {z : ℂ} (hz : 0 ≤ z.im) :
    ofComplex z ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ z.im = 0 := by
  show (𝓡∂ 2).IsBoundaryPoint _ ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  show (0 : ℝ) = ((chartAt (EuclideanHalfSpace 2) (ofComplex z)) (ofComplex z)).val 0 ↔ _
  rw [chartAt_self_eq]
  show (0 : ℝ) = (ofComplex z).val 0 ↔ _
  rw [(ofComplex_val hz).1, eq_comm]

theorem contMDiff_line (c d : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun u : ℝ => ofComplex ((c * u + d : ℝ) : ℂ) := fun t => by
  refine contMDiffAt_of_written ?_ (g := fun u : ℝ => vec 0 (c * u + d)) ?_ ?_
  · exact (continuous_ofComplex.comp (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add continuous_const))).continuousAt
  · exact (contDiff_piLp 2).2 <| Fin.forall_fin_two.2 ⟨by simpa using contDiff_const,
      by simpa using (contDiff_const.mul contDiff_id).add contDiff_const⟩
  · filter_upwards with u
    obtain ⟨v0, v1⟩ := ofComplex_val (z := ((c * u + d : ℝ) : ℂ)) (by simp)
    refine PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simpa [writtenInExtChartAt, chartAt_self_eq] using v0
    · simpa [writtenInExtChartAt, chartAt_self_eq] using v1

/-- The half-plane with an incoming open boundary `[0, 1]` and an outgoing one from `3` to `2`. -/
def halfPlaneArcs : OpenClosedRiemannSurface Empty Empty (Fin 1) (Fin 1) where
  carrier := EuclideanHalfSpace 2
  closedParam := Sum.elim Empty.elim Empty.elim
  arcParam o t := ofComplex (linePoint o t : ℂ)
  contMDiff_closedParam := isEmptyElim
  injective_closedParam p := isEmptyElim p.1
  range_closedParam := isEmptyElim
  closedParam_sense := isEmptyElim
  contMDiff_arcParam o := by
    rcases o with o | o
    · exact (contMDiff_line 1 0).contMDiffOn.congr fun u hu => by
        simp [linePoint, projIcc_of_mem zero_le_one hu]
    · exact (contMDiff_line (-1) 3).contMDiffOn.congr fun u hu => by
        simp [linePoint, projIcc_of_mem zero_le_one hu]
  injective_arcParam := by
    rintro ⟨o, t⟩ ⟨o', t'⟩ h
    have h' := ofComplex_ofReal_injective h
    have := t.2.1; have := t.2.2; have := t'.2.1; have := t'.2.2
    rcases o with o | o <;> rcases o' with o' | o' <;> simp only [linePoint] at h'
    · exact Prod.ext (congrArg Sum.inl (Subsingleton.elim o o')) (Subtype.ext (by linarith))
    · linarith
    · linarith
    · exact Prod.ext (congrArg Sum.inr (Subsingleton.elim o o')) (Subtype.ext (by linarith))
  arcParam_mem_boundary o t := (ofComplex_mem_boundary_iff (by simp)).2 (by simp)
  arcParam_notMem_closed _ _ c := isEmptyElim c
  locallyFinite_arcParam := locallyFinite_of_finite _
  arcParam_sense o t ht := by
    have key : ∀ (c d : ℝ), (∀ u : unitInterval, linePoint o u = c * u + d) →
        boundarySpeed ((fun v : unitInterval => ofComplex (linePoint o v : ℂ)) ∘
          projIcc 0 1 zero_le_one) (Icc 0 1) t = c := by
      intro c d h
      rw [← boundarySpeed_line c d (uniqueDiffOn_Icc zero_lt_one t ht)]
      simp only [boundarySpeed, Function.comp_apply, h]
      rw [projIcc_of_mem _ ht]
      exact derivWithin_congr (fun u hu => by rw [projIcc_of_mem _ hu]) (by rw [projIcc_of_mem _ ht])
    rcases o with o | o
    · rw [key 1 0 fun _ => rfl]; simp
    · rw [key (-1) 3 fun _ => rfl]; simp
  standing x := Or.inr ⟨ofComplex ((3 / 2 : ℝ) : ℂ),
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
    (ofComplex_mem_boundary_iff (by simp)).2 (by simp), fun c => isEmptyElim c, by
      rintro o ⟨t, h⟩
      have h' := ofComplex_ofReal_injective h
      have := t.2.1; have := t.2.2
      rcases o with o | o <;> simp only [linePoint] at h' <;> linarith⟩

/-- The middle point between the two intervals is free, an end point is not, and neither is an
interior point. -/
theorem halfPlaneArcs_freeBoundary :
    ofComplex ((3 / 2 : ℝ) : ℂ) ∈ halfPlaneArcs.freeBoundary ∧
      ofComplex ((0 : ℝ) : ℂ) ∉ halfPlaneArcs.freeBoundary ∧
      ofComplex Complex.I ∉ halfPlaneArcs.freeBoundary := by
  refine ⟨⟨(ofComplex_mem_boundary_iff (by simp)).2 (by simp), ?_⟩, fun h => h.2 ?_, fun h => ?_⟩
  · rintro (h | h) <;> obtain ⟨o, ho⟩ := mem_iUnion.1 h
    · exact isEmptyElim o
    · obtain ⟨t, ht⟩ := ho
      have h' := ofComplex_ofReal_injective ht
      have := t.2.1; have := t.2.2
      rcases o with o | o <;> simp only [linePoint] at h' <;> linarith
  · exact Or.inr (mem_iUnion.2 ⟨.inl 0, 0, by simp [halfPlaneArcs, linePoint]⟩)
  · simpa using (ofComplex_mem_boundary_iff (by simp)).1 h.1

/-- An outgoing interval can run with unit speed against the boundary orientation: from `3` down
to `2` on the real line. -/
theorem exists_outgoing_speed_neg_one :
    ∃ S : OpenClosedRiemannSurface Empty Empty (Fin 1) (Fin 1), ∀ t ∈ Icc (0 : ℝ) 1,
      boundarySpeed (S.arcParam (Sum.inr 0) ∘ projIcc 0 1 zero_le_one) (Icc 0 1) t = -1 := by
  refine ⟨halfPlaneArcs, fun t ht => ?_⟩
  rw [← boundarySpeed_line (-1) 3 (uniqueDiffOn_Icc zero_lt_one t ht)]
  simp only [boundarySpeed, halfPlaneArcs, linePoint, Function.comp_apply]
  rw [projIcc_of_mem _ ht]
  exact derivWithin_congr (fun u hu => by rw [projIcc_of_mem _ hu]; rfl)
    (by rw [projIcc_of_mem _ ht]; rfl)

/-- The half-plane with all of its boundary free. -/
def freeHalfPlane : OpenClosedRiemannSurface Empty Empty Empty Empty where
  carrier := EuclideanHalfSpace 2
  closedParam := Sum.elim Empty.elim Empty.elim
  arcParam := Sum.elim Empty.elim Empty.elim
  contMDiff_closedParam := isEmptyElim
  injective_closedParam p := isEmptyElim p.1
  range_closedParam := isEmptyElim
  closedParam_sense := isEmptyElim
  contMDiff_arcParam := isEmptyElim
  injective_arcParam p := isEmptyElim p.1
  arcParam_mem_boundary := isEmptyElim
  arcParam_notMem_closed := isEmptyElim
  locallyFinite_arcParam := locallyFinite_of_finite _
  arcParam_sense := isEmptyElim
  standing _ := Or.inr ⟨ofComplex 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
    (ofComplex_mem_boundary_iff (by simp)).2 (by simp), fun c => isEmptyElim c,
    fun o => isEmptyElim o⟩

/-- Holomorphy counts: of the scalings of the half-plane only the real multiples of the identity
are isomorphisms. -/
theorem isoVia_scale_iff {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    freeHalfPlane.IsoVia freeHalfPlane (scale a b ha) ↔ a = b := by
  refine ⟨?_, fun h => ⟨scaleDiffeo a b ha hb, rfl,
    (isBiholomorphism_scaleDiffeo_iff ha hb).2 h, isEmptyElim, isEmptyElim⟩⟩
  rintro ⟨e, he, ⟨h, -⟩, -, -⟩
  rw [he] at h
  exact (isHolomorphicInside_scale_iff ha).1 (isHolomorphic_halfSpace_iff.1 h).2

/-- Parametrisations count: doubling is no automorphism of the half-plane with its two intervals. -/
theorem not_isoVia_double : ¬ halfPlaneArcs.IsoVia halfPlaneArcs (scale 2 2 two_pos) := by
  rintro ⟨e, -, -, -, h⟩
  have h' := congrArg (fun v => (toComplex v).re) (h (Sum.inl 0) 1)
  have v1 := (ofComplex_val (z := (1 : ℂ)) (by simp)).2
  simp [halfPlaneArcs, toComplex, scale, linePoint] at h'
  simp only [Complex.one_re] at v1
  linarith

/-- The open boundaries are cut out of the boundary: without closed boundaries the free part can
still be smaller than the boundary. -/
theorem not_forall_freeBoundary_eq_boundary :
    ¬ ∀ S : OpenClosedRiemannSurface Empty Empty (Fin 1) (Fin 1),
      S.freeBoundary = (𝓡∂ 2).boundary S.carrier :=
  fun h => halfPlaneArcs_freeBoundary.2.1 <| by
    rw [h halfPlaneArcs]
    exact (ofComplex_mem_boundary_iff (by simp)).2 (by simp)

/-- A diffeomorphism fixing every parametrisation need not be an isomorphism. -/
theorem not_forall_isoVia_of_fixing :
    ¬ ∀ (A B C D : Type) (S : OpenClosedRiemannSurface A B C D)
      (e : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier),
      (∀ c ζ, e (S.closedParam c ζ) = S.closedParam c ζ) →
      (∀ o t, e (S.arcParam o t) = S.arcParam o t) → S.IsoVia S e := fun h => by
  have h' := h _ _ _ _ freeHalfPlane (scaleDiffeo 1 2 one_pos two_ne_zero) isEmptyElim isEmptyElim
  exact absurd ((isoVia_scale_iff one_pos two_ne_zero).1 h') (by norm_num)

/-- A biholomorphism need not be an isomorphism: it may move the open boundaries. -/
theorem not_forall_isoVia_of_biholomorphism :
    ¬ ∀ (S : OpenClosedRiemannSurface Empty Empty (Fin 1) (Fin 1))
      (e : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier),
      IsBiholomorphism e → S.IsoVia S e := fun h =>
  not_isoVia_double <| h halfPlaneArcs (scaleDiffeo 2 2 two_pos two_ne_zero)
    ((isBiholomorphism_scaleDiffeo_iff two_pos two_ne_zero).2 rfl)

/-! ### Two annuli with the four kinds of boundary -/

/-- The angle of a point of the unit circle. -/
def angle (ζ : Circle) : Circ := (AddCircle.homeomorphCircle one_ne_zero).symm ζ

theorem angle_exp (t : ℝ) : angle (Circle.exp t) = (((2 * Real.pi)⁻¹ * t : ℝ) : Circ) := by
  rw [angle, Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk]
  congr 1
  field_simp

/-- Incoming boundaries lie on bottom ends, outgoing ones on top ends. -/
def endOf (x : Fin 1 ⊕ Fin 1) : Bool := Sum.elim (fun _ => false) (fun _ => true) x

theorem endOf_injective : Function.Injective endOf := by
  rintro (a | a) (b | b) h <;> simp_all [endOf, Fin.fin_one_eq_zero]

theorem fl_endOf (x : Fin 1 ⊕ Fin 1) :
    (Sum.elim 1 (-1) x : ℝ) * fl (endOf x) 1 = 1 := by
  cases x <;> simp [endOf]

/-- The height on the first annulus, two more than the height on the second. -/
def level : Ann ⊕ Ann → ℝ := Sum.elim (fun p => p.2) fun p => p.2 + 2

theorem continuous_level : Continuous level :=
  (continuous_subtype_val.comp continuous_snd).sumElim
    ((continuous_subtype_val.comp continuous_snd).add continuous_const)

theorem mapsTo_level : MapsTo level ((𝓡∂ 2).boundary (Ann ⊕ Ann)) ({0, 1, 2, 3} : Set ℝ) := by
  rw [ModelWithCorners.boundary_disjointUnion, boundary_ann]
  rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> rcases hp with hp | hp <;>
    simp only [level, Sum.elim_inl, Sum.elim_inr, hp] <;> norm_num

theorem range_inl_end (b : Bool) :
    range (fun ζ : Circle => (Sum.inl (incl (endpt b) (angle ζ)) : Ann ⊕ Ann)) =
      connectedComponentIn ((𝓡∂ 2).boundary (Ann ⊕ Ann)) (Sum.inl (incl (endpt b) (angle 1))) := by
  have hsub : range (fun ζ : Circle => (Sum.inl (incl (endpt b) (angle ζ)) : Ann ⊕ Ann)) ⊆
      (𝓡∂ 2).boundary (Ann ⊕ Ann) := by
    rintro _ ⟨ζ, rfl⟩
    rw [boundary_twoAnn]
    cases b
    · exact Or.inl ⟨.inl (angle ζ), rfl⟩
    · exact Or.inr ⟨.inl (angle ζ), rfl⟩
  refine Subset.antisymm ((isPreconnected_range ?_).subset_connectedComponentIn
    ⟨1, rfl⟩ hsub) fun y hy => ?_
  · exact continuous_inl.comp ((continuous_id.prodMk continuous_const).comp
      (AddCircle.homeomorphCircle one_ne_zero).continuous_invFun)
  · have h := (isPreconnected_connectedComponentIn).constant_of_mapsTo (Set.toFinite _).isDiscrete
      continuous_level.continuousOn (mapsTo_level.mono_left (connectedComponentIn_subset _ _)) hy
      (mem_connectedComponentIn (hsub ⟨1, rfl⟩))
    rcases y with ⟨θ, s⟩ | ⟨θ, s⟩
    · refine ⟨AddCircle.homeomorphCircle one_ne_zero θ, ?_⟩
      refine congrArg Sum.inl (Prod.ext ?_ (Subtype.ext h.symm))
      exact (AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply θ
    · exfalso
      have := s.2.1; have := (endpt b).2.2
      simp only [level, Sum.elim_inl, Sum.elim_inr, incl] at h
      linarith

theorem boundarySpeed_inl (γ : ℝ → Ann) (s : Set ℝ) (t : ℝ) :
    boundarySpeed (fun u => (Sum.inl (γ u) : Ann ⊕ Ann)) s t = boundarySpeed γ s t := by
  simp only [boundarySpeed, sum_chartAt_inl_apply]

theorem boundarySpeed_inr (γ : ℝ → Ann) (s : Set ℝ) (t : ℝ) :
    boundarySpeed (fun u => (Sum.inr (γ u) : Ann ⊕ Ann)) s t = boundarySpeed γ s t := by
  simp only [boundarySpeed, sum_chartAt_inr_apply]

theorem contMDiff_loop_mul (b : Bool) (p : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun u => loopFun b (p * u) := fun t =>
  ((loop_affine b (p * t)).1).comp t (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt

theorem half_ne {t : unitInterval} {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 1) :
    (((2 : ℝ)⁻¹ * t : ℝ) : Circ) ≠ (r : Circ) := fun h => by
  have := t.2.1; have := t.2.2; have := hr.1
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by constructor <;> linarith) (by constructor <;> linarith [hr.2])).1 h
  linarith

instance : PreconnectedSpace Ann :=
  haveI : PreconnectedSpace Circ := ⟨isPreconnected_univ_circ⟩
  inferInstance

/-- Two annuli: the first with an incoming and an outgoing closed boundary, the second with an
incoming open boundary on half of its bottom circle and an outgoing one on half of the top. -/
def twoAnnuli : OpenClosedRiemannSurface (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  carrier := Ann ⊕ Ann
  closedParam c ζ := .inl (incl (endpt (endOf c)) (angle ζ))
  arcParam o t := .inr (loopFun (endOf o) ((2 : ℝ)⁻¹ * t))
  contMDiff_closedParam c := by
    simp only [angle_exp]
    exact ContMDiff.inl.comp (contMDiff_loop_mul (endOf c) _)
  injective_closedParam := by
    rintro ⟨c, ζ⟩ ⟨c', ζ'⟩ h
    have h' := Prod.ext_iff.1 (Sum.inl_injective h)
    refine Prod.ext (endOf_injective ?_)
      ((AddCircle.homeomorphCircle one_ne_zero).symm.injective h'.1)
    rw [← side_endpt (endOf c) (angle ζ), ← side_endpt (endOf c') (angle ζ')]
    exact congrArg side (Sum.inl_injective h)
  range_closedParam c := range_inl_end (endOf c)
  closedParam_sense c t := by
    have h : (fun u => (Sum.inl (incl (endpt (endOf c)) (angle (Circle.exp u))) : Ann ⊕ Ann)) =
        fun u => Sum.inl (loopFun (endOf c) ((2 * Real.pi)⁻¹ * u)) := by
      simp only [angle_exp]; rfl
    rw [h, boundarySpeed_inl, boundarySpeed_loopFun _ _ uniqueDiffWithinAt_univ, mul_left_comm,
      fl_endOf, mul_one]
    positivity
  contMDiff_arcParam o :=
    (ContMDiff.inr.comp (contMDiff_loop_mul (endOf o) 2⁻¹)).contMDiffOn.congr fun u hu => by
      simp [projIcc_of_mem zero_le_one hu]
  injective_arcParam := by
    rintro ⟨o, t⟩ ⟨o', t'⟩ h
    have h' := congrArg side (Sum.inr_injective h)
    have h' := (side_endpt (endOf o) _).symm.trans (h'.trans (side_endpt (endOf o') _))
    have h'' := (Prod.ext_iff.1 (Sum.inr_injective h)).1
    have := t.2.1; have := t.2.2; have := t'.2.1; have := t'.2.2
    have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (by constructor <;> linarith) (by constructor <;> linarith)).1 h''
    exact Prod.ext (endOf_injective h') (Subtype.ext (by linarith))
  arcParam_mem_boundary o t := by
    rw [boundary_twoAnn]
    rcases o with o | o
    · exact Or.inl ⟨.inr _, rfl⟩
    · exact Or.inr ⟨.inr _, rfl⟩
  arcParam_notMem_closed o t c := by rintro ⟨ζ, h⟩; exact Sum.inl_ne_inr h
  locallyFinite_arcParam := locallyFinite_of_finite _
  arcParam_sense o t ht := by
    have h : boundarySpeed ((fun v : unitInterval =>
        (Sum.inr (loopFun (endOf o) ((2 : ℝ)⁻¹ * v)) : Ann ⊕ Ann)) ∘ projIcc 0 1 zero_le_one)
        (Icc 0 1) t = 2⁻¹ * fl (endOf o) 1 := by
      rw [← boundarySpeed_loopFun (endOf o) 2⁻¹ (uniqueDiffOn_Icc zero_lt_one t ht),
        ← boundarySpeed_inr]
      simp only [boundarySpeed, Function.comp_apply]
      rw [projIcc_of_mem _ ht]
      exact derivWithin_congr (fun u hu => by rw [projIcc_of_mem _ hu]) (by rw [projIcc_of_mem _ ht])
    rw [h, mul_left_comm, fl_endOf, mul_one]
    positivity
  standing x := by
    rcases x with x | x
    · exact Or.inl ⟨0, 1, (isPreconnected_range continuous_inl).subset_connectedComponent
        ⟨x, rfl⟩ ⟨_, rfl⟩⟩
    · refine Or.inr ⟨.inr (loopFun false (3 / 4)),
        (isPreconnected_range continuous_inr).subset_connectedComponent ⟨x, rfl⟩ ⟨_, rfl⟩, ?_,
        fun c => ?_, fun o => ?_⟩
      · rw [boundary_twoAnn]
        exact Or.inl ⟨.inr _, rfl⟩
      · rintro ⟨ζ, h⟩; exact Sum.inl_ne_inr h
      · rintro ⟨t, h⟩
        exact half_ne (by norm_num) (congrArg Prod.fst (Sum.inr_injective h))

/-- Three quarters round either circle of the second annulus is free; a quarter round is not,
and neither is any point of the first annulus. -/
theorem twoAnnuli_freeBoundary (b : Bool) :
    .inr (loopFun b (3 / 4)) ∈ twoAnnuli.freeBoundary ∧
      .inr (loopFun b (1 / 4)) ∉ twoAnnuli.freeBoundary ∧
      ∀ θ, .inl (incl (endpt b) θ) ∉ twoAnnuli.freeBoundary := by
  refine ⟨⟨?_, ?_⟩, fun h => h.2 (Or.inr ?_), fun θ h => h.2 (Or.inl ?_)⟩
  · show _ ∈ (𝓡∂ 2).boundary (Ann ⊕ Ann)
    rw [boundary_twoAnn]
    cases b
    · exact Or.inl ⟨.inr _, rfl⟩
    · exact Or.inr ⟨.inr _, rfl⟩
  · rintro (h | h) <;> obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    · exact Sum.inl_ne_inr ht
    · exact half_ne (by norm_num) (congrArg Prod.fst (Sum.inr_injective ht))
  · refine mem_iUnion.2 ⟨if b then .inr 0 else .inl 0, ⟨1 / 2, by norm_num⟩, ?_⟩
    cases b <;> simp [twoAnnuli, endOf] <;> norm_num
  · refine mem_iUnion.2 ⟨if b then .inr 0 else .inl 0, AddCircle.homeomorphCircle one_ne_zero θ, ?_⟩
    cases b <;> simp [twoAnnuli, endOf, angle]

/-! ### The compact notion -/

/-- On a compact surface there are finitely many closed and finitely many open boundaries, so the
index types are finite as in the source. -/
theorem finite_of_compactSpace (S : OpenClosedRiemannSurface CIn COut OIn OOut)
    [CompactSpace S.carrier] : Finite CIn ∧ Finite COut ∧ Finite OIn ∧ Finite OOut := by
  have hB : CompactSpace ((𝓡∂ 2).boundary S.carrier) :=
    isCompact_iff_compactSpace.1 (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact)
  choose f hf using exists_boundary_chart (X := S.carrier)
  let _ : ChartedSpace ℝ ((𝓡∂ 2).boundary S.carrier) :=
    { atlas := range f
      chartAt := f
      mem_chart_source := hf
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S.carrier) :=
    ChartedSpace.locallyConnectedSpace ℝ _
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : (𝓡∂ 2).boundary S.carrier => connectedComponent x)
    (fun _ => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  let p : CIn ⊕ COut → (𝓡∂ 2).boundary S.carrier := fun c =>
    ⟨S.closedParam c 1, closedParam_mem_boundary c 1⟩
  have hc : ∀ c, ∃ x ∈ F, connectedComponent (p c) = connectedComponent x := fun c => by
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 (hF (mem_univ (p c)))
    exact ⟨x, hx, (connectedComponent_eq hp).symm⟩
  choose g hgF hg using hc
  have hinj : Function.Injective fun c => (⟨g c, hgF c⟩ : F) := by
    intro c c' h
    have h1 : connectedComponent (p c) = connectedComponent (p c') := by
      have h' : g c = g c' := congrArg Subtype.val h
      rw [hg c, hg c', h']
    have h2 : range (S.closedParam c) = range (S.closedParam c') := by
      rw [S.range_closedParam, S.range_closedParam,
        connectedComponentIn_eq_image (closedParam_mem_boundary c 1),
        connectedComponentIn_eq_image (closedParam_mem_boundary c' 1)]
      exact congrArg (image Subtype.val) h1
    obtain ⟨ζ, hζ⟩ := h2.subset (mem_range_self 1)
    exact (Prod.ext_iff.1 (@S.injective_closedParam (c', ζ) (c, 1) hζ)).1.symm
  have hC : Finite (CIn ⊕ COut) := Finite.of_injective _ hinj
  have hO : Finite (OIn ⊕ OOut) := by
    have h := S.locallyFinite_arcParam.finite_nonempty_of_compact
    rw [show {o | (range (S.arcParam o)).Nonempty} = univ from
      eq_univ_of_forall fun o => range_nonempty _] at h
    exact finite_univ_iff.1 h
  exact ⟨Finite.sum_left COut, Finite.sum_right CIn, Finite.sum_left OOut, Finite.sum_right OIn⟩

/-! ### The sphere minus four discs -/

open Canon.Models.FourHoledSphere

/-- The sphere minus four discs with one boundary of each of the four kinds: an incoming and an
outgoing closed boundary on two circles, an incoming interval on half of the third and an
outgoing one on half of the fourth. -/
def fourHoledSphere : OpenClosedRiemannSurface (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  carrier := Canon.Models.FourHoledSphere.Surface
  closedParam := Sum.elim (fun _ ζ => circlePoint 0 ζ⁻¹) fun _ ζ => circlePoint 1 ζ
  arcParam := Sum.elim (fun _ t => loop 2 (-Real.pi) 0 t) fun _ t => loop 3 (-Real.pi) 0 t
  contMDiff_closedParam c := by
    rcases c with c | c
    · convert! contMDiff_loop 0 (-1) 0 using 1
      funext t
      simp [loop, Circle.exp_neg]
    · convert! contMDiff_loop 1 1 0 using 1
      funext t
      simp [loop]
  injective_closedParam := by
    rintro ⟨c | c, ζ⟩ ⟨c' | c', ζ'⟩ h
    · have h' := Prod.ext_iff.1 (@circlePoint_injective (0, ζ⁻¹) (0, ζ'⁻¹) h)
      exact Prod.ext (congrArg Sum.inl (Subsingleton.elim c c')) (inv_injective h'.2)
    · exact absurd (Prod.ext_iff.1 (@circlePoint_injective (0, ζ⁻¹) (1, ζ') h)).1 (by simp)
    · exact absurd (Prod.ext_iff.1 (@circlePoint_injective (1, ζ) (0, ζ'⁻¹) h)).1 (by simp)
    · have h' := Prod.ext_iff.1 (@circlePoint_injective (1, ζ) (1, ζ') h)
      exact Prod.ext (congrArg Sum.inr (Subsingleton.elim c c')) h'.2
  range_closedParam c := by
    rcases c with c | c
    · simp only [Sum.elim_inl]
      rw [connectedComponentIn_boundary]
      exact (Function.Surjective.range_comp (fun ζ : Circle => ⟨ζ⁻¹, inv_inv ζ⟩) (circlePoint 0))
    · simp only [Sum.elim_inr]
      rw [connectedComponentIn_boundary]
  closedParam_sense c t := by
    rcases c with c | c
    · obtain ⟨r, hr, h⟩ := boundarySpeed_loop 0 (-1) 0 (uniqueDiffWithinAt_univ (x := t))
      have e : (fun u => circlePoint 0 (Circle.exp u)⁻¹) = loop 0 (-1) 0 := by
        funext u
        simp [loop, Circle.exp_neg]
      simp only [Sum.elim_inl, Pi.one_apply, e, h]
      simpa [sense] using hr
    · obtain ⟨r, hr, h⟩ := boundarySpeed_loop 1 1 0 (uniqueDiffWithinAt_univ (x := t))
      have e : (fun u => circlePoint 1 (Circle.exp u)) = loop 1 1 0 := by
        funext u
        simp [loop]
      simp only [Sum.elim_inr, Pi.neg_apply, Pi.one_apply, e, h]
      simpa [sense] using hr
  contMDiff_arcParam o := by
    rcases o with o | o
    · exact (contMDiff_loop 2 (-Real.pi) 0).contMDiffOn.congr fun u hu => by
        simp [projIcc_of_mem zero_le_one hu]
    · exact (contMDiff_loop 3 (-Real.pi) 0).contMDiffOn.congr fun u hu => by
        simp [projIcc_of_mem zero_le_one hu]
  injective_arcParam := by
    have key : ∀ (j k : Fin 4) (t t' : unitInterval),
        loop j (-Real.pi) 0 t = loop k (-Real.pi) 0 t' → j = k ∧ t = t' := by
      intro j k t t' h
      obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (@circlePoint_injective (j, _) (k, _) h)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
      have ht := t.2; have ht' := t'.2
      have hπ := Real.pi_pos
      have hm' : (t' : ℝ) - t = 2 * m := mul_left_cancel₀ hπ.ne' (by linear_combination hm)
      have : m = 0 := by
        have h1 : (m : ℝ) < 1 := by linarith [ht.1, ht.2, ht'.1, ht'.2]
        have h2 : (-1 : ℝ) < m := by linarith [ht.1, ht.2, ht'.1, ht'.2]
        exact le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h1))
          (Int.le_of_sub_one_lt (by exact_mod_cast h2))
      subst this
      exact ⟨rfl, Subtype.ext (by simp at hm'; linarith)⟩
    rintro ⟨o | o, t⟩ ⟨o' | o', t'⟩ h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
      obtain ⟨hk, ht⟩ := key _ _ _ _ h <;>
      first
        | exact absurd hk (by decide)
        | exact Prod.ext (congrArg Sum.inl (Subsingleton.elim o o')) ht
        | exact Prod.ext (congrArg Sum.inr (Subsingleton.elim o o')) ht
  arcParam_mem_boundary o t := by
    rcases o with o | o <;> exact (mem_boundary_iff _).2 ⟨_, gap_circlePoint _ _⟩
  arcParam_notMem_closed o t c := by
    rintro ⟨ζ, h⟩
    rcases o with o | o <;> rcases c with c | c <;>
      exact absurd (Prod.ext_iff.1 (@circlePoint_injective (_, _) (_, _) h)).1 (by simp)
  locallyFinite_arcParam := locallyFinite_of_finite _
  arcParam_sense o t ht := by
    have e : ∀ k : Fin 4, boundarySpeed ((fun v : unitInterval => loop k (-Real.pi) 0 v) ∘
        projIcc 0 1 zero_le_one) (Icc 0 1) t = boundarySpeed (loop k (-Real.pi) 0) (Icc 0 1) t := by
      intro k
      simp only [boundarySpeed, Function.comp_apply]
      rw [projIcc_of_mem _ ht]
      exact derivWithin_congr (fun u hu => by rw [projIcc_of_mem _ hu]) (by rw [projIcc_of_mem _ ht])
    rcases o with o | o
    · obtain ⟨r, hr, h⟩ := boundarySpeed_loop 2 (-Real.pi) 0 (uniqueDiffOn_Icc zero_lt_one t ht)
      simp only [Sum.elim_inl, Pi.one_apply, e, h]
      simp [sense]
      positivity
    · obtain ⟨r, hr, h⟩ := boundarySpeed_loop 3 (-Real.pi) 0 (uniqueDiffOn_Icc zero_lt_one t ht)
      simp only [Sum.elim_inr, Pi.neg_apply, Pi.one_apply, e, h]
      simp [sense]
      positivity
  standing x := Or.inr ⟨circlePoint 3 (Circle.exp (Real.pi / 2)),
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
    (mem_boundary_iff _).2 ⟨_, gap_circlePoint _ _⟩, by
      rintro (c | c) ⟨ζ, h⟩ <;>
        exact absurd (Prod.ext_iff.1 (@circlePoint_injective (_, _) (_, _) h)).1 (by simp), by
      rintro (o | o) ⟨t, h⟩
      · exact absurd (Prod.ext_iff.1 (@circlePoint_injective (_, _) (_, _) h)).1 (by simp)
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1
          (@circlePoint_injective (_, _) (_, _) h)).2
        have hπ := Real.pi_pos
        have hm' : -(t : ℝ) - 1 / 2 = 2 * m := mul_left_cancel₀ hπ.ne' (by linear_combination hm)
        have h1 : (m : ℝ) < 0 := by linarith [t.2.1]
        have h2 : (-1 : ℝ) < m := by linarith [t.2.2]
        have h1' : m < 0 := by exact_mod_cast h1
        have h2' : -1 < m := by exact_mod_cast h2
        omega⟩

/-- It is compact and connected. -/
theorem fourHoledSphere_compact_connected :
    CompactSpace fourHoledSphere.carrier ∧ PreconnectedSpace fourHoledSphere.carrier :=
  ⟨inferInstanceAs (CompactSpace Canon.Models.FourHoledSphere.Surface),
    inferInstanceAs (PreconnectedSpace Canon.Models.FourHoledSphere.Surface)⟩

/-- Its boundary is four disjoint circles, each a component; the upper halves of the two circles
carrying intervals are free, the lower halves and the two closed circles are not. -/
theorem fourHoledSphere_boundary :
    (𝓡∂ 2).boundary fourHoledSphere.carrier = (⋃ k, range (circlePoint k)) ∧
      Function.Injective (fun p : Fin 4 × Circle => circlePoint p.1 p.2) ∧
      (∀ ζ, circlePoint 0 ζ ∉ fourHoledSphere.freeBoundary ∧
        circlePoint 1 ζ ∉ fourHoledSphere.freeBoundary) ∧
      circlePoint 2 (Circle.exp (Real.pi / 2)) ∈ fourHoledSphere.freeBoundary ∧
      circlePoint 2 (Circle.exp (-Real.pi / 2)) ∉ fourHoledSphere.freeBoundary := by
  refine ⟨boundary_eq, circlePoint_injective, fun ζ => ⟨fun h => h.2 (Or.inl ?_),
    fun h => h.2 (Or.inl ?_)⟩, ⟨(mem_boundary_iff _).2 ⟨_, gap_circlePoint _ _⟩, ?_⟩,
    fun h => h.2 (Or.inr ?_)⟩
  · exact mem_iUnion.2 ⟨.inl 0, ζ⁻¹, congrArg (circlePoint 0) (inv_inv ζ)⟩
  · exact mem_iUnion.2 ⟨.inr 0, ζ, rfl⟩
  · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨η, hη⟩ := hi
      rcases i with i | i <;>
        exact absurd (Prod.ext_iff.1 (@circlePoint_injective (_, _) (_, _) hη)).1 (by simp)
    · obtain ⟨t, ht⟩ := hi
      rcases i with i | i
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1
          (@circlePoint_injective (_, _) (_, _) ht)).2
        have hπ := Real.pi_pos
        have hm' : -(t : ℝ) - 1 / 2 = 2 * m := mul_left_cancel₀ hπ.ne' (by linear_combination hm)
        have h1 : (m : ℝ) < 0 := by linarith [t.2.1]
        have h2 : (-1 : ℝ) < m := by linarith [t.2.2]
        have h1' : m < 0 := by exact_mod_cast h1
        have h2' : -1 < m := by exact_mod_cast h2
        omega
      · exact absurd (Prod.ext_iff.1 (@circlePoint_injective (_, _) (_, _) ht)).1 (by simp)
  · refine mem_iUnion.2 ⟨.inl 0, ⟨1 / 2, by norm_num⟩, ?_⟩
    show circlePoint 2 (Circle.exp (-Real.pi * (1 / 2 : ℝ) + 0)) = _
    congr 2
    ring

end OpenClosedRiemannSurface

end
