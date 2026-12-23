/-
Tests for exteriors adapted to a spanning surface.
-/
import Canon.Knot.AdaptedExterior
import Canon.Knot.Exterior
import Canon.Knot.SpanningSurface.Sanity
import Canon.Lemmas.FurtherTheory.GreatCircleExterior
import Canon.Lemmas.FurtherTheory.SpanningExterior
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeOpenEmbedding

/-!
# Tests for `Knot.Link.IsExteriorAdaptedTo`

Examples: the exterior of the standard tube of the great circle, adapted to the hemisphere that it
bounds, and an exterior adapted to a band with half a twist. Non-examples: a surface must contain
the link and cannot fill the sphere, the whole sphere is no exterior. For a knot an adapted exterior
is an exterior, and for a link it is cut out by exteriors of the components; the surface meets its
boundary in one circle for each component. Every tube of a knot, however twisted, gives one for its
collar. Every spanning surface of the sphere has adapted exteriors, in which it is properly embedded
and meets each meridian once, and the subsets of the exterior that meet the meridians so are the
traces of the sets it is adapted to.
-/

namespace Knot.AdaptedExteriorSanity

open scoped Manifold
open Set Metric

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The hemisphere `x₃ = 0 ≤ x₂` spanned by the great circle. -/
def hemisphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {x | x.1 3 = 0 ∧ 0 ≤ x.1 2}

/-- The exterior of the standard tube is adapted to the hemisphere. -/
theorem isExteriorAdaptedTo_hemisphere :
    SphereTube.greatCircle.IsExteriorAdaptedTo hemisphere (SphereTube.tube 0).exterior := by
  refine ⟨fun _ p => SphereTube.tube 0 0 (Complex.arg (p.1 : ℂ), p.2),
    fun _ => Tube.isOpenEmbedding_apply_arg _, fun i => ?_,
    fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => ⟨ContinuousMap.const _ 1, fun z w _ => ?_⟩, ?_⟩
  · rw [Tube.image_apply_arg_core]
    exact (iUnion_congr fun j => by rw [Subsingleton.elim j i]).trans
      (iUnion_const (ι := Fin 1) _)
  · simp only [ContinuousMap.const_apply, Circle.coe_one, mul_one]
    have hr := SphereTube.rho_pos (Complex.arg (z : ℂ), w)
    have h2 : ((SphereTube.tube 0 0 (Complex.arg (z : ℂ), w)).1 : EuclideanSpace ℝ (Fin 4)) 2 =
        (SphereTube.rho (Complex.arg (z : ℂ), w))⁻¹ * w.re := by
      change SphereTube.tubeFun 0 (Complex.arg (z : ℂ), w) 2 = _
      simp [SphereTube.tubeFun, SphereTube.twist]
    have h3 : ((SphereTube.tube 0 0 (Complex.arg (z : ℂ), w)).1 : EuclideanSpace ℝ (Fin 4)) 3 =
        (SphereTube.rho (Complex.arg (z : ℂ), w))⁻¹ * w.im := by
      change SphereTube.tubeFun 0 (Complex.arg (z : ℂ), w) 3 = _
      simp [SphereTube.tubeFun, SphereTube.twist]
    change (_ = 0 ∧ 0 ≤ _) ↔ _
    rw [h2, h3, mul_eq_zero, or_iff_right (inv_ne_zero hr.ne'),
      mul_nonneg_iff_of_pos_left (inv_pos.2 hr)]
    constructor
    · rintro ⟨hi, hre⟩
      rw [← (Complex.abs_re_eq_norm).2 hi, abs_of_nonneg hre]
      exact Complex.ext (Complex.ofReal_re _).symm (hi.trans (Complex.ofReal_im _).symm)
    · intro h
      rw [h]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact norm_nonneg w⟩
  · rw [iUnion_const, Tube.image_apply_arg_unitTube]
    rfl

/-- The surface contains the link. -/
theorem carrier_subset (h : L.IsExteriorAdaptedTo F E) : L.carrier ⊆ F := by
  obtain ⟨ν, -, hcore, -, hF, -⟩ := h
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [← hcore i] at hi
  obtain ⟨⟨z, w⟩, hw, rfl⟩ := hi
  obtain ⟨σ, hσ⟩ := hF i
  have hw0 : w = 0 := hw
  exact (hσ z w (by simp [hw0])).2 (by simp [hw0])

/-- The exterior is compact. -/
theorem isCompact (h : L.IsExteriorAdaptedTo F E) : IsCompact E := by
  obtain ⟨ν, hν, -, -, -, rfl⟩ := h
  refine IsClosed.isCompact (isOpen_iUnion fun i => (hν i).isOpenMap _ ?_).isClosed_compl
  exact isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

/-- The exterior misses the link. -/
theorem disjoint_carrier (h : L.IsExteriorAdaptedTo F E) : Disjoint L.carrier E := by
  obtain ⟨ν, -, hcore, -, -, rfl⟩ := h
  refine disjoint_left.2 fun x hx hE => hE ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [← hcore i] at hi
  obtain ⟨p, hp, rfl⟩ := hi
  exact mem_iUnion.2 ⟨i, p, by simp [show p.2 = 0 from hp], rfl⟩

/-- Each boundary torus contains points of the surface and points off it. -/
theorem exists_mem_boundary (h : L.IsExteriorAdaptedTo F E) (i : Fin n) :
    (∃ x ∈ E, x ∈ F) ∧ ∃ x ∈ E, x ∉ F := by
  obtain ⟨ν, hν, -, hdis, hF, rfl⟩ := h
  obtain ⟨σ, hσ⟩ := hF i
  have hout : ∀ w : ℂ, ‖w‖ = 1 → ν i (1, w) ∈ (⋃ j, ν j '' {p | ‖p.2‖ < 1})ᶜ := by
    intro w hw hmem
    obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hmem
    rcases eq_or_ne j i with rfl | hji
    · rw [(hν j).injective he] at hq
      exact absurd hq (by simp [hw])
    · exact disjoint_left.1 (hdis hji) (mem_range_self q) ⟨(1, w), he.symm⟩
  refine ⟨⟨_, hout _ (Circle.norm_coe (σ 1)), ?_⟩, ⟨_, hout (-(σ 1 : ℂ)) (by rw [norm_neg, Circle.norm_coe]), ?_⟩⟩
  · exact (hσ 1 _ (Circle.norm_coe _).le).2 (by rw [Circle.norm_coe, Complex.ofReal_one, one_mul])
  · intro hmem
    have h1 := (hσ 1 (-(σ 1 : ℂ)) (by rw [norm_neg, Circle.norm_coe])).1 hmem
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul, neg_eq_self] at h1
    exact Circle.coe_ne_zero _ h1

/-- The whole sphere is not a spanning surface of a link. -/
theorem not_isExteriorAdaptedTo_univ_surface (hn : 0 < n) : ¬ L.IsExteriorAdaptedTo univ E :=
  fun h => (exists_mem_boundary h ⟨0, hn⟩).2.elim fun _ hx => hx.2 (mem_univ _)

/-- The empty set is no spanning surface of a link. -/
theorem not_isExteriorAdaptedTo_empty (hn : 0 < n) : ¬ L.IsExteriorAdaptedTo ∅ E := fun h =>
  carrier_subset h (mem_iUnion.2 ⟨⟨0, hn⟩, mem_range_self 0⟩)

/-- The whole sphere is no exterior. -/
theorem not_isExteriorAdaptedTo_univ (hn : 0 < n) : ¬ L.IsExteriorAdaptedTo F univ := fun h =>
  disjoint_left.1 (disjoint_carrier h) (mem_iUnion.2 ⟨⟨0, hn⟩, mem_range_self 0⟩) (mem_univ _)

/-- An adapted exterior of a knot is an exterior of it. -/
theorem isExterior {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsExteriorAdaptedTo F E) : IsExterior K.carrier E := by
  obtain ⟨ν, hν, hcore, -, -, rfl⟩ := h
  refine ⟨ν 0, hν 0, ?_, ?_⟩
  · rw [hcore 0]
    exact (iUnion_const (ι := Fin 1) (range (K 0))).symm.trans
      (iUnion_congr fun i => by rw [Subsingleton.elim i 0])
  · rw [show (⋃ i, ν i '' {p | ‖p.2‖ < 1}) = ν 0 '' {p | ‖p.2‖ < 1} from
      (iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)]

/-- The surface meets the boundary of an adapted exterior in one circle for each component, as a
surface properly embedded in the exterior of a link that it spans does. -/
theorem exists_boundary_curves (h : L.IsExteriorAdaptedTo F E) :
    ∃ c : Fin n × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding c ∧ range c = F ∩ frontier E := by
  obtain ⟨ν, hν, -, hdis, hF, rfl⟩ := h
  choose σ hσ using hF
  have heq : ∀ {i j : Fin n} {p q : Circle × ℂ}, ν i p = ν j q → i = j ∧ p = q := by
    intro i j p q he
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (hν i).injective he⟩
    · exact (disjoint_left.1 (hdis hij) (mem_range_self p) ⟨q, he.symm⟩).elim
  let c : Fin n × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun q => ν q.1 (q.2, (σ q.1 q.2 : ℂ))
  have hcc : Continuous c := continuous_prod_of_discrete_left.2 fun i =>
    (hν i).continuous.comp
      (continuous_id.prodMk (continuous_subtype_val.comp (σ i).continuous))
  refine ⟨c, (hcc.isClosedEmbedding fun a b hab => ?_).isEmbedding, ?_⟩
  · obtain ⟨h1, h2⟩ := heq hab
    exact Prod.ext h1 (congrArg Prod.fst h2)
  set U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⋃ i, ν i '' {p | ‖p.2‖ < 1}
  have hUo : IsOpen U := isOpen_iUnion fun i =>
    (hν i).isOpenMap _ (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  rw [frontier_compl, hUo.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨i, z⟩, rfl⟩
    refine ⟨(hσ i z _ (Circle.norm_coe _).le).2
      (by rw [Circle.norm_coe, Complex.ofReal_one, one_mul]), ?_, ?_⟩
    · refine closure_mono (subset_iUnion _ i) (image_closure_subset_closure_image
        (hν i).continuous ⟨_, ?_, rfl⟩)
      show (z, (σ i z : ℂ)) ∈ closure ((fun p : Circle × ℂ => p.2) ⁻¹' {w | ‖w‖ < 1})
      rw [← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd]
      show (σ i z : ℂ) ∈ closure {w : ℂ | ‖w‖ < 1}
      have hb : {w : ℂ | ‖w‖ < 1} = ball (0 : ℂ) 1 := by ext; simp
      rw [hb, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, Circle.norm_coe]
    · intro hU
      obtain ⟨j, p, hp, hpe⟩ := mem_iUnion.1 hU
      rw [(heq hpe).2, mem_ofPred_eq, Circle.norm_coe] at hp
      exact lt_irrefl _ hp
  · rintro ⟨hxF, hxc, hxU⟩
    have hK : IsClosed (⋃ i, ν i '' {p | ‖p.2‖ ≤ 1}) := by
      refine (isCompact_iUnion fun i => IsCompact.image ?_ (hν i).continuous).isClosed
      rw [show {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ closedBall (0 : ℂ) 1 by ext; simp]
      exact isCompact_univ.prod (isCompact_closedBall _ _)
    have hsub : U ⊆ ⋃ i, ν i '' {p | ‖p.2‖ ≤ 1} :=
      iUnion_mono fun i => image_mono fun p hp => le_of_lt (mem_ofPred_eq ▸ hp)
    obtain ⟨i, ⟨z, w⟩, hp, rfl⟩ := mem_iUnion.1 (closure_minimal hsub hK hxc)
    have hw : ‖w‖ = 1 := le_antisymm hp (not_lt.1 fun hlt => hxU
      (mem_iUnion.2 ⟨i, (z, w), hlt, rfl⟩))
    refine ⟨(i, z), ?_⟩
    show ν i (z, (σ i z : ℂ)) = ν i (z, w)
    rw [(hσ i z w hp).1 hxF, hw, Complex.ofReal_one, one_mul]

/-- The exterior is cut out by exteriors of the components, so it is the exterior of the link
whatever the surface. -/
theorem exists_isExterior_components (h : L.IsExteriorAdaptedTo F E) :
    ∃ X : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i, IsExterior (range (L i)) (X i)) ∧ E = ⋂ i, X i ∧
        Pairwise fun i j => Disjoint (X i)ᶜ (X j)ᶜ := by
  obtain ⟨ν, hν, hcore, hdis, -, rfl⟩ := h
  refine ⟨fun i => (ν i '' {p | ‖p.2‖ < 1})ᶜ, fun i => ⟨ν i, hν i, hcore i, rfl⟩,
    compl_iUnion _, fun i j hij => ?_⟩
  simp only [compl_compl]
  exact (hdis hij).mono (image_subset_range _ _) (image_subset_range _ _)

/-- Every tube of a knot gives an exterior adapted to a collar that winds as the tube does: the
image of the real radius of each disc. -/
theorem isExteriorAdaptedTo_collar
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) :
    K.IsExteriorAdaptedTo
      ((fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2)) '' {p | p.2 = (‖p.2‖ : ℂ)})
      T.exterior := by
  refine ⟨fun _ p => T 0 (Complex.arg (p.1 : ℂ), p.2),
    fun _ => Tube.isOpenEmbedding_apply_arg _, fun i => ?_,
    fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => ⟨ContinuousMap.const _ 1, fun z w _ => ?_⟩, ?_⟩
  · rw [Tube.image_apply_arg_core]
    exact (iUnion_congr fun j => by rw [Subsingleton.elim j i]).trans
      (iUnion_const (ι := Fin 1) _)
  · rw [(Tube.isOpenEmbedding_apply_arg T).injective.mem_set_image]
    simp only [mem_ofPred_eq, ContinuousMap.const_apply, Circle.coe_one, mul_one]
  · rw [iUnion_const, Tube.image_apply_arg_unitTube]
    rfl

/-- The hemisphere reaches into the exterior. -/
theorem hemisphere_exterior_nonempty :
    (hemisphere ∩ (SphereTube.tube 0).exterior).Nonempty := by
  obtain ⟨⟨x, hx, hF⟩, -⟩ := exists_mem_boundary isExteriorAdaptedTo_hemisphere 0
  exact ⟨x, hF, hx⟩

/-- A spanning surface in the sphere, whose boundary is the link, becomes in an adapted exterior a
compact properly embedded surface, each of whose components has boundary points. -/
theorem exterior_of_isSpanningSurface (hF : L.IsSpanningSurface F) (h : L.IsExteriorAdaptedTo F E) :
    IsCompact (F ∩ E) ∧ TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' F : Set E) ∧
      ∀ x ∈ F ∩ E, (connectedComponentIn (F ∩ E) x ∩ frontier E).Nonempty := by
  obtain ⟨hFc, hcomp, hint, -⟩ := hF
  refine ⟨hFc.inter (isCompact h), FurtherTheory.isProperSubmanifold_exterior h hFc.isClosed
    fun x hx hxL => ?_, FurtherTheory.connectedComponentIn_exterior_inter_frontier_nonempty h
    hFc.isClosed hcomp⟩
  obtain ⟨φ, -, hxφ, hφ⟩ := hint x ⟨hx, hxL⟩
  refine FurtherTheory.exists_planeChart φ hxφ 0 fun q hq => ⟨fun hqF => ?_, fun h0 => ?_⟩
  · exact (hφ.subset (mem_image_of_mem φ ⟨hq, hqF⟩)).2
  · obtain ⟨p, ⟨hp, hpF⟩, hpq⟩ := hφ.superset ⟨φ.map_source hq, h0⟩
    exact φ.injOn hp hq hpq ▸ hpF

/-- The closed traces on an exterior of the sets to which it is adapted are the closed subsets that
meet each meridian of the boundary tori in one point. -/
theorem exists_isExteriorAdaptedTo_iff (hF : IsClosed F) :
    (∃ F', L.IsExteriorAdaptedTo F' E ∧ F' ∩ E = F) ↔
      ∃ ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (∀ i, Topology.IsOpenEmbedding (ν i)) ∧ (∀ i, ν i '' {p | p.2 = 0} = range (L i)) ∧
        Pairwise (fun i j => Disjoint (range (ν i)) (range (ν j))) ∧
        E = (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ ∧ F ⊆ E ∧
        ∀ i (z : Circle), ∃! w : Circle, ν i (z, (w : ℂ)) ∈ F := by
  have hrad : ∀ {ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      (∀ i, Topology.IsOpenEmbedding (ν i)) →
      Pairwise (fun i j => Disjoint (range (ν i)) (range (ν j))) →
      ∀ i p, ν i p ∈ (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ ↔ 1 ≤ ‖p.2‖ := by
    intro ν hν hdis i p
    rw [mem_compl_iff, ← not_lt, not_iff_not]
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, h, rfl⟩⟩
    obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (hdis hij) (mem_range_self q) ⟨p, hqp.symm⟩
    exact (hν j).injective hqp ▸ hq
  constructor
  · rintro ⟨F', ⟨ν, hν, hcore, hdis, hray, rfl⟩, rfl⟩
    refine ⟨ν, hν, hcore, hdis, rfl, inter_subset_right, fun i z => ?_⟩
    obtain ⟨σ, hσ⟩ := hray i
    have h1 : ∀ w : Circle, ν i (z, (w : ℂ)) ∈ F' ↔ w = σ z := fun w => by
      rw [hσ z w (Circle.norm_coe w).le, Circle.norm_coe, Complex.ofReal_one, one_mul,
        Circle.coe_inj]
    exact ⟨σ z, ⟨(h1 _).2 rfl, (hrad hν hdis i _).2 (Circle.norm_coe _).ge⟩, fun w hw => (h1 w).1 hw.1⟩
  · rintro ⟨ν, hν, hcore, hdis, rfl, hFE, hmer⟩
    choose s hs hs' using fun i z => (hmer i z)
    have hsc : ∀ i, Continuous (s i) := fun i => continuous_iff_isClosed.2 fun C hC => by
      have hcl : IsClosed {p : Circle × Circle | ν i (p.1, (p.2 : ℂ)) ∈ F ∧ p.2 ∈ C} :=
        (hF.preimage ((hν i).continuous.comp (by fun_prop))).inter (hC.preimage continuous_snd)
      convert isClosedMap_fst_of_compactSpace _ hcl using 1
      ext z
      exact ⟨fun hz => ⟨(z, s i z), ⟨hs i z, hz⟩, rfl⟩, by
        rintro ⟨⟨z, w⟩, ⟨h1, h2⟩, rfl⟩
        exact (hs' i z w h1) ▸ h2⟩
    refine ⟨F ∪ ⋃ i, ν i '' {p | ‖p.2‖ ≤ 1 ∧ p.2 = (‖p.2‖ : ℂ) * (s i p.1 : ℂ)},
      ⟨ν, hν, hcore, hdis, fun i => ⟨⟨s i, hsc i⟩, fun z w hw => ?_⟩, rfl⟩, ?_⟩
    · rw [mem_union, mem_iUnion]
      refine ⟨?_, fun h => Or.inr ⟨i, (z, w), ⟨hw, h⟩, rfl⟩⟩
      rintro (h | ⟨j, q, ⟨-, hq⟩, hqp⟩)
      · have h1 : ‖w‖ = 1 := hw.antisymm ((hrad hν hdis i _).1 (hFE h))
        have h2 := hs' i z ⟨w, mem_sphere_zero_iff_norm.2 h1⟩ h
        rw [h1, Complex.ofReal_one, one_mul]
        exact congrArg (Subtype.val) h2
      · obtain rfl : j = i := by
          by_contra hij
          exact disjoint_left.1 (hdis hij) (mem_range_self q) ⟨(z, w), hqp.symm⟩
        obtain rfl := (hν j).injective hqp
        exact hq
    · refine Subset.antisymm ?_ fun x hx => ⟨Or.inl hx, hFE hx⟩
      rintro x ⟨h | h, hE⟩
      · exact h
      · obtain ⟨i, ⟨z, w⟩, ⟨hw, hq⟩, rfl⟩ := mem_iUnion.1 h
        have h1 : ‖w‖ = 1 := le_antisymm hw ((hrad hν hdis i _).1 hE)
        have h2 : w = (s i z : ℂ) := by simpa [h1] using hq
        exact h2 ▸ hs i z

/-- **The two ways to define a spanning surface agree.** A surface embedded in the sphere with the
link for boundary has adapted exteriors with tubes as thin as one likes. In each adapted exterior it
is a compact properly embedded surface without closed components that meets each meridian of the
boundary tori in one point. -/
theorem exists_exterior_of_isSpanningSurface (hF : L.IsSpanningSurface F) :
    (∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen U → L.carrier ⊆ U →
      ∃ E, L.IsExteriorAdaptedTo F E ∧ Eᶜ ⊆ U) ∧
    ∀ E, L.IsExteriorAdaptedTo F E →
      IsCompact (F ∩ E) ∧ TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' F : Set E) ∧
      (∀ x ∈ F ∩ E, (connectedComponentIn (F ∩ E) x ∩ frontier E).Nonempty) ∧
      ∃ ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (∀ i, Topology.IsOpenEmbedding (ν i)) ∧ (∀ i, ν i '' {p | p.2 = 0} = range (L i)) ∧
        Pairwise (fun i j => Disjoint (range (ν i)) (range (ν j))) ∧
        E = (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ ∧
        ∀ i (z : Circle), ∃! w : Circle, ν i (z, (w : ℂ)) ∈ F ∩ E := by
  refine ⟨fun U hU hLU => FurtherTheory.exists_isExteriorAdaptedTo hF hU hLU, fun E hE => ?_⟩
  obtain ⟨h1, h2, h3⟩ := exterior_of_isSpanningSurface hF hE
  obtain ⟨ν, hν, hcore, hdis, hEν, -, hmer⟩ :=
    (exists_isExteriorAdaptedTo_iff h1.isClosed).1 ⟨F, hE, rfl⟩
  exact ⟨h1, h2, h3, ν, hν, hcore, hdis, hEν, hmer⟩

/-- A band with half a twist, which is not orientable, has an adapted exterior. -/
theorem exists_isExteriorAdaptedTo_halfTwistBand :
    ∃ E, halfTwistKnot.toSphere.IsExteriorAdaptedTo (stereoInv '' halfTwistBand) E :=
  let ⟨E, hE, _⟩ := FurtherTheory.exists_isExteriorAdaptedTo_stereoInv
    SpanningSurfaceSanity.isSpanningSurface_halfTwistBand isOpen_univ (subset_univ _)
  ⟨E, hE⟩

end Knot.AdaptedExteriorSanity
