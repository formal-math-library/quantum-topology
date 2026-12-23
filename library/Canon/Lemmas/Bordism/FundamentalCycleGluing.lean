/-
Gluing of fundamental cycles of bordisms.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# Gluing of fundamental cycles

In a gluing of two bordisms along a common end, the sum of the images of two fundamental cycles
whose boundaries agree on the common end is a fundamental cycle.

The boundary of the sum is computed from the three identities between the ends of the pieces
and of the gluing.  Away from the seam, the sum represents the orientation because each of the
two maps into the gluing is an orientation-preserving local diffeomorphism and the image of the
other piece misses the point.  A point of the seam is reached from the points off the seam
inside a connected open set of interior points.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {S S' S'' : ClosedOrientedManifold m}

namespace IsGluing

variable {W₁ : BordismB S S'} {W₂ : BordismB S' S''} {X : BordismB S S''}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- In a gluing, the outgoing end of the first bordism and the incoming end of the second have
the same image: the seam. -/
theorem comp_outEnd_eq_comp_inEnd (h : IsGluing W₁ W₂ X j₁ j₂) :
    (⟨j₁, h.continuous_left⟩ : C(W₁.carrier, X.carrier)).comp W₁.outEnd =
      (⟨j₂, h.continuous_right⟩ : C(W₂.carrier, X.carrier)).comp W₂.inEnd :=
  ContinuousMap.ext fun y => (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩

/-- The incoming end of a gluing is the incoming end of the first bordism. -/
theorem comp_inEnd_eq (h : IsGluing W₁ W₂ X j₁ j₂) :
    (⟨j₁, h.continuous_left⟩ : C(W₁.carrier, X.carrier)).comp W₁.inEnd = X.inEnd := by
  obtain ⟨ε, hε, hε'⟩ := h.exists_inCollar
  refine ContinuousMap.ext fun x => hε' (Manifold.halfLineMk 0, x) ?_
  rw [(halfLine_coord_eq_zero_iff _).2 rfl]
  exact hε

/-- The outgoing end of a gluing is the outgoing end of the second bordism. -/
theorem comp_outEnd_eq (h : IsGluing W₁ W₂ X j₁ j₂) :
    (⟨j₂, h.continuous_right⟩ : C(W₂.carrier, X.carrier)).comp W₂.outEnd = X.outEnd := by
  obtain ⟨ε, hε, hε'⟩ := h.exists_outCollar
  refine ContinuousMap.ext fun x => hε' (Manifold.halfLineMk 0, x) ?_
  rw [(halfLine_coord_eq_zero_iff _).2 rfl]
  exact hε

/-- The boundary of the sum of the images of two chains whose boundaries agree on the common
end is made of the two remaining ends. -/
theorem singularChainBoundary_push_add_push (h : IsGluing W₁ W₂ X j₁ j₂)
    {w₁ : singularChain W₁.carrier (m + 1)} {w₂ : singularChain W₂.carrier (m + 1)}
    {y : singularChain S.carrier m} {y' : singularChain S'.carrier m}
    {y'' : singularChain S''.carrier m}
    (h₁ : singularChainBoundary W₁.carrier (m + 1) w₁ =
      singularChainPush m W₁.outEnd y' - singularChainPush m W₁.inEnd y)
    (h₂ : singularChainBoundary W₂.carrier (m + 1) w₂ =
      singularChainPush m W₂.outEnd y'' - singularChainPush m W₂.inEnd y') :
    singularChainBoundary X.carrier (m + 1)
        (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁ +
          singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂) =
      singularChainPush m X.outEnd y'' - singularChainPush m X.inEnd y := by
  have e₁ : singularChainBoundary X.carrier (m + 1)
      (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁) =
      singularChainPush m ⟨j₁, h.continuous_left⟩
        (singularChainPush m W₁.outEnd y' - singularChainPush m W₁.inEnd y) := by
    rw [singularChainBoundary_singularChainPush, h₁]
    rfl
  have e₂ : singularChainBoundary X.carrier (m + 1)
      (singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂) =
      singularChainPush m ⟨j₂, h.continuous_right⟩
        (singularChainPush m W₂.outEnd y'' - singularChainPush m W₂.inEnd y') := by
    rw [singularChainBoundary_singularChainPush, h₂]
    rfl
  rw [map_add, e₁, e₂, map_sub, map_sub, ← singularChainPush_comp, ← singularChainPush_comp,
    ← singularChainPush_comp, ← singularChainPush_comp, h.comp_outEnd_eq_comp_inEnd,
    h.comp_inEnd_eq, h.comp_outEnd_eq]
  abel

/-- A point of the first bordism off the seam is the image of no point of the second. -/
theorem left_ne_right_of_notMem (h : IsGluing W₁ W₂ X j₁ j₂) {p : W₁.carrier}
    (hp : p ∉ W₁.outCollar '' {p | p.1.1 0 = 0}) (q : W₂.carrier) : j₂ q ≠ j₁ p := by
  intro hq
  obtain ⟨y, hy, -⟩ := (h.eq_iff p q).1 hq.symm
  exact hp ⟨(Manifold.halfLineMk 0, y), (halfLine_coord_eq_zero_iff _).2 rfl, hy.symm⟩

/-- A point of the second bordism off the seam is the image of no point of the first. -/
theorem right_ne_left_of_notMem (h : IsGluing W₁ W₂ X j₁ j₂) {q : W₂.carrier}
    (hq : q ∉ W₂.inCollar '' {p | p.1.1 0 = 0}) (p : W₁.carrier) : j₁ p ≠ j₂ q := by
  intro hp
  obtain ⟨y, -, hy⟩ := (h.eq_iff p q).1 hp
  exact hq ⟨(Manifold.halfLineMk 0, y), (halfLine_coord_eq_zero_iff _).2 rfl, hy.symm⟩

/-- Off the seam, on the side of the first bordism, the sum of the images of a fundamental
cycle of the first bordism and of any chain of the second represents the orientation of the
gluing. -/
theorem isLocalCycleAt_left (h : IsGluing W₁ W₂ X j₁ j₂)
    {w₁ : singularChain W₁.carrier (m + 1)} (w₂ : singularChain W₂.carrier (m + 1))
    (hw₁ : Manifold.IsFundamentalCycle W₁.orientation w₁) {p : W₁.carrier}
    (hp : p ∉ W₁.outCollar '' {p | p.1.1 0 = 0})
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint (j₁ p)) :
    Manifold.IsLocalCycleAt X.orientation
      (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁ +
        singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂) (j₁ p) := by
  have hdiff := h.isLocalDiffeomorphAt_left p hp
  have hpi : (𝓡∂ (m + 1)).IsInteriorPoint p := (hdiff.isInteriorPoint_iff (by simp)).2 hx
  have h1 : Manifold.IsLocalCycleAt X.orientation
      (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁) (j₁ p) :=
    Manifold.IsLocalCycleAt.push (o := W₁.orientation) (o' := X.orientation) hw₁.1
      ⟨j₁, h.continuous_left⟩ hpi hx (hdiff.mdifferentiableAt (by simp))
      (h.preservesAt_left p hp) (fun _ hy => h.injective_left hy) (hw₁.2.2 p hpi)
  refine h1.of_homologousRel
    ⟨0, singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂, ?_, by simp⟩
  exact singularChainPush_mem_singularChainsIn_of_forall (m + 1) _
    (fun q => h.left_ne_right_of_notMem hp q) w₂

/-- Off the seam, on the side of the second bordism, the sum of the images of any chain of the
first bordism and of a fundamental cycle of the second represents the orientation of the
gluing. -/
theorem isLocalCycleAt_right (h : IsGluing W₁ W₂ X j₁ j₂)
    (w₁ : singularChain W₁.carrier (m + 1)) {w₂ : singularChain W₂.carrier (m + 1)}
    (hw₂ : Manifold.IsFundamentalCycle W₂.orientation w₂) {q : W₂.carrier}
    (hq : q ∉ W₂.inCollar '' {p | p.1.1 0 = 0})
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint (j₂ q)) :
    Manifold.IsLocalCycleAt X.orientation
      (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁ +
        singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂) (j₂ q) := by
  have hdiff := h.isLocalDiffeomorphAt_right q hq
  have hqi : (𝓡∂ (m + 1)).IsInteriorPoint q := (hdiff.isInteriorPoint_iff (by simp)).2 hx
  have h1 : Manifold.IsLocalCycleAt X.orientation
      (singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂) (j₂ q) :=
    Manifold.IsLocalCycleAt.push (o := W₂.orientation) (o' := X.orientation) hw₂.1
      ⟨j₂, h.continuous_right⟩ hqi hx (hdiff.mdifferentiableAt (by simp))
      (h.preservesAt_right q hq) (fun _ hy => h.injective_right hy) (hw₂.2.2 q hqi)
  refine h1.of_homologousRel
    ⟨0, singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁, ?_, by simp⟩
  exact singularChainPush_mem_singularChainsIn_of_forall (m + 1) _
    (fun p => h.right_ne_left_of_notMem hq p) w₁

/-- At an interior point of the gluing which lies on the seam, a chain whose boundary is
carried by the boundary of the gluing, and which is the sum of the images of a fundamental
cycle of the first bordism and of a chain of the second, represents the orientation. -/
theorem isLocalCycleAt_seam (h : IsGluing W₁ W₂ X j₁ j₂)
    {w₁ : singularChain W₁.carrier (m + 1)} (w₂ : singularChain W₂.carrier (m + 1))
    (hw₁ : Manifold.IsFundamentalCycle W₁.orientation w₁)
    (hbd : singularChainBoundary X.carrier (m + 1)
        (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁ +
          singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂) ∈
      singularChainsIn X.carrier ((𝓡∂ (m + 1)).boundary X.carrier) (m + 1 - 1))
    (q : S'.carrier)
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint (j₁ (W₁.outCollar (Manifold.halfLineMk 0, q)))) :
    Manifold.IsLocalCycleAt X.orientation
      (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁ +
        singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂)
      (j₁ (W₁.outCollar (Manifold.halfLineMk 0, q))) := by
  have hlc : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) X.carrier
  set x : X.carrier := j₁ (W₁.outCollar (Manifold.halfLineMk 0, q)) with hxdef
  -- the connected component of the seam point in the interior of the gluing
  have hV : IsOpen ((𝓡∂ (m + 1)).interior X.carrier) :=
    (𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp)
  set Ω : Set X.carrier := connectedComponentIn ((𝓡∂ (m + 1)).interior X.carrier) x with hΩdef
  have hΩo : IsOpen Ω := hV.connectedComponentIn
  have hxΩ : x ∈ Ω := mem_connectedComponentIn hx
  have hΩV : ∀ y ∈ Ω, (𝓡∂ (m + 1)).IsInteriorPoint y := fun y hy =>
    (connectedComponentIn_subset ((𝓡∂ (m + 1)).interior X.carrier) x hy :
      y ∈ (𝓡∂ (m + 1)).interior X.carrier)
  -- a point off the seam in that component
  have hcont : Continuous fun t : ℝ => j₁ (W₁.outCollar (Manifold.halfLineMk t, q)) :=
    h.continuous_left.comp (W₁.continuous_outCollar.comp
      (Manifold.continuous_halfLineMk.prodMk continuous_const))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), j₁ (W₁.outCollar (Manifold.halfLineMk t, q)) ∈ Ω :=
    hcont.continuousAt.eventually (hΩo.mem_nhds hxΩ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht : 0 < ε / 2 := half_pos hε
  have htΩ : j₁ (W₁.outCollar (Manifold.halfLineMk (ε / 2), q)) ∈ Ω :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hε)
  have hp : W₁.outCollar (Manifold.halfLineMk (ε / 2), q) ∉
      W₁.outCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨p', hp', hpp⟩
    have hp'' : p' = (Manifold.halfLineMk (ε / 2), q) := W₁.injective_outCollar hpp
    rw [hp''] at hp'
    have h0 : Manifold.halfLineCoord (Manifold.halfLineMk (ε / 2)) = 0 := hp'
    rw [Manifold.halfLineCoord_mk_of_nonneg ht.le] at h0
    exact ht.ne' h0
  have h1 := h.isLocalCycleAt_left w₂ hw₁ hp (hΩV _ htΩ)
  have hsub : (𝓡∂ (m + 1)).boundary X.carrier ⊆ Ωᶜ := fun y hy hyΩ =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint y).1 (hΩV y hyΩ) hy
  exact Manifold.IsLocalCycleAt.of_isPreconnected hw₁.1 hΩo
    isPreconnected_connectedComponentIn hΩV (singularChainsIn_mono hsub _ hbd) htΩ hxΩ h1

/-- **Gluing of fundamental cycles.**  In a gluing `X` of the bordisms `W₁` and `W₂`, the sum
of the images of fundamental cycles of `W₁` and `W₂` whose boundaries agree on the common end is
a fundamental cycle of `X`, with the boundary made of the two remaining ends. -/
theorem isFundamentalCycle (h : IsGluing W₁ W₂ X j₁ j₂) {w₁ : singularChain W₁.carrier (m + 1)}
    {w₂ : singularChain W₂.carrier (m + 1)}
    (hw₁ : Manifold.IsFundamentalCycle W₁.orientation w₁)
    (hw₂ : Manifold.IsFundamentalCycle W₂.orientation w₂) {y : singularChain S.carrier m}
    {y' : singularChain S'.carrier m} {y'' : singularChain S''.carrier m}
    (h₁ : singularChainBoundary W₁.carrier (m + 1) w₁ =
      singularChainPush m W₁.outEnd y' - singularChainPush m W₁.inEnd y)
    (h₂ : singularChainBoundary W₂.carrier (m + 1) w₂ =
      singularChainPush m W₂.outEnd y'' - singularChainPush m W₂.inEnd y') :
    Manifold.IsFundamentalCycle X.orientation
        (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁ +
          singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂) ∧
      singularChainBoundary X.carrier (m + 1)
          (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁ +
            singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂) =
        singularChainPush m X.outEnd y'' - singularChainPush m X.inEnd y := by
  have hbd := h.singularChainBoundary_push_add_push h₁ h₂
  have hzero : (Manifold.halfLineMk 0).1 0 = 0 := (halfLine_coord_eq_zero_iff _).2 rfl
  -- the boundary of the sum is carried by the boundary of the gluing
  have hcar : singularChainBoundary X.carrier (m + 1)
      (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ w₁ +
        singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ w₂) ∈
      singularChainsIn X.carrier ((𝓡∂ (m + 1)).boundary X.carrier) (m + 1 - 1) := by
    rw [hbd]
    refine Submodule.sub_mem _
      (singularChainPush_mem_singularChainsIn_of_forall m X.outEnd (fun z => ?_) y'')
      (singularChainPush_mem_singularChainsIn_of_forall m X.inEnd (fun z => ?_) y)
    · rw [X.boundary_eq]
      exact Or.inr ⟨(Manifold.halfLineMk 0, z), hzero, rfl⟩
    · rw [X.boundary_eq]
      exact Or.inl ⟨(Manifold.halfLineMk 0, z), hzero, rfl⟩
  refine ⟨Manifold.isFundamentalCycle_iff.2 ⟨hw₁.1, hcar, fun x hx => ?_⟩, hbd⟩
  have hcov : x ∈ Set.range j₁ ∪ Set.range j₂ := h.range_union ▸ Set.mem_univ x
  rcases hcov with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · by_cases hp : p ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, q⟩, ht, rfl⟩ := hp
      obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
      exact h.isLocalCycleAt_seam w₂ hw₁ hcar q hx
    · exact h.isLocalCycleAt_left w₂ hw₁ hp hx
  · by_cases hp : p ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, q⟩, ht, rfl⟩ := hp
      obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
      have hs : j₂ (W₂.inCollar (Manifold.halfLineMk 0, q)) =
          j₁ (W₁.outCollar (Manifold.halfLineMk 0, q)) := ((h.eq_iff _ _).2 ⟨q, rfl, rfl⟩).symm
      rw [hs] at hx ⊢
      exact h.isLocalCycleAt_seam w₂ hw₁ hcar q hx
    · exact h.isLocalCycleAt_right w₁ hw₂ hp hx

end IsGluing

end BordismB
