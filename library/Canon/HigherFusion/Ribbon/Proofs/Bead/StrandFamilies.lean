import Canon.HigherFusion.Ribbon.Proofs.Bead.UprightGraphs

/-!
# Families of strands

A set of points of space without heights over the parameters which near each of its points is the
graph over the last time of a section smooth along the fibres, which avoids the intervals of the
first two directions and is closed over the boxes, is a family of tangles: its tangent lines are
spanned by the derivatives of the sections, so they move the last time.

## Main definitions

* `HigherFusion.Bead.IsLastGraph M O W ρ`: near `W` the set is the graph of `ρ`.
* `HigherFusion.Bead.graphVelocity ρ q`: the derivative of a section, as a vector of space.

## Main results

* `HigherFusion.Bead.IsLastGraph.span_tangentConeAt`: the tangent lines.
* `HigherFusion.Bead.isTangFamily_of_lastGraphs`: the families.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside)
open TangleGeneral.Labels (PathSpace)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

variable {P : Type} [TopologicalSpace P]

/-- The unit vector of the last time. -/
def lastAxis : GraphSpace :=
  (0, Pi.single 2 1)

/-- Its last time is one. -/
theorem lastTime_lastAxis : lastTime lastAxis = 1 :=
  Pi.single_eq_same (M := fun _ : Fin (2 + 1) ↦ ℝ) 2 1

/-- A set over the parameters is near `W` the graph over the last time of a section smooth along
the fibres. -/
structure IsLastGraph (M : Set (Canon.Bordism.Ambient (2 + 1) × P)) (O : Set (ℝ × P))
    (W : Set (Canon.Bordism.Ambient (2 + 1) × P)) (ρ : ℝ × P → GraphSpace) : Prop where
  isOpen_dom : IsOpen O
  isOpen_nhd : IsOpen W
  smooth : IsSmoothAlongFibres ρ O
  mem : ∀ q ∈ O, (inclLinear (2 + 1) 0 (ρ q), q.2) ∈ M
  last : ∀ q ∈ O, lastTime (ρ q) = q.1
  unique : ∀ q ∈ W, q ∈ M →
    (q.1.2 2, q.2) ∈ O ∧ inclLinear (2 + 1) 0 (ρ (q.1.2 2, q.2)) = q.1

/-- The velocity of a section: its derivative along the last time, as a vector of space. -/
def graphVelocity (ρ : ℝ × P → GraphSpace) (q : ℝ × P) : Canon.Bordism.Ambient (2 + 1) :=
  inclLinear (2 + 1) 0 (fibreDeriv ρ q 1)

namespace IsLastGraph

variable {M : Set (Canon.Bordism.Ambient (2 + 1) × P)} {O : Set (ℝ × P)}
  {W : Set (Canon.Bordism.Ambient (2 + 1) × P)} {ρ : ℝ × P → GraphSpace}

/-- A velocity moves the last time at unit speed. -/
theorem graphVelocity_last (h : IsLastGraph M O W ρ) {q : ℝ × P} (hq : q ∈ O) :
    (graphVelocity ρ q).2 2 = 1 :=
  (h.smooth.fibreDeriv_section h.isOpen_dom lastTime (ι := ContinuousLinearMap.id ℝ ℝ) h.last hq
    1).trans rfl

/-- A section of the same graph over an axis of the space of times. -/
private theorem exists_axisGraph (h : IsLastGraph M O W ρ) :
    ∃ (pr : GraphSpace →L[ℝ] (Submodule.span ℝ ({lastAxis} : Set GraphSpace)))
      (O' : Set (Submodule.span ℝ ({lastAxis} : Set GraphSpace) × P))
      (σ' : Submodule.span ℝ ({lastAxis} : Set GraphSpace) × P → GraphSpace),
      (∀ x : Submodule.span ℝ ({lastAxis} : Set GraphSpace), pr x = x) ∧
      (∀ x, (pr x : GraphSpace) = lastTime x • lastAxis) ∧
      IsOpen O' ∧ IsSmoothAlongFibres σ' O' ∧
      (∀ x ∈ O', (σ' x, x.2) ∈ paramIncl 0 ⁻¹' M ∧ pr (σ' x) = x.1) ∧
      (∀ x, σ' x = ρ (lastTime (x.1 : GraphSpace), x.2)) ∧
      ∀ q ∈ paramIncl 0 ⁻¹' W, q ∈ paramIncl 0 ⁻¹' M →
        (pr q.1, q.2) ∈ O' ∧ σ' (pr q.1, q.2) = q.1 := by
  let T := Submodule.span ℝ ({lastAxis} : Set GraphSpace)
  let pr : GraphSpace →L[ℝ] T := (lastTime.smulRight lastAxis).codRestrict T fun x ↦
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let L : T →L[ℝ] ℝ := lastTime.comp T.subtypeL
  have hline : ∀ x : T, (x : GraphSpace) = L x • lastAxis := fun x ↦ by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
    change (x : GraphSpace) = lastTime (x : GraphSpace) • lastAxis
    rw [← ha, map_smul, lastTime_lastAxis, smul_eq_mul, mul_one]
  have hLpr : ∀ x : GraphSpace, L (pr x) = lastTime x := fun x ↦ by
    change lastTime (lastTime x • lastAxis) = lastTime x
    rw [map_smul, lastTime_lastAxis, smul_eq_mul, mul_one]
  refine ⟨pr, {x | (L x.1, x.2) ∈ O}, fun x ↦ ρ (L x.1, x.2),
    fun x ↦ Subtype.ext (hline x).symm, fun x ↦ rfl, h.isOpen_dom.preimage (by fun_prop),
    h.smooth.comp_right h.isOpen_dom L, fun x hx ↦ ⟨?_, ?_⟩, fun x ↦ rfl, fun q hqW hqM ↦ ?_⟩
  · rw [mem_preimage, paramIncl_eq]
    exact h.mem _ hx
  · refine Subtype.ext ?_
    change lastTime (ρ (L x.1, x.2)) • lastAxis = _
    rw [h.last _ hx, ← hline]
  · obtain ⟨hO, he⟩ := h.unique (paramIncl 0 q) hqW hqM
    have hq : ((paramIncl 0 q).1.2 2, (paramIncl 0 q).2) = (L (pr q.1), q.2) := by
      rw [hLpr]
      rfl
    refine ⟨show (L (pr q.1), q.2) ∈ O from hq ▸ hO, ?_⟩
    rw [hq, paramIncl_eq] at he
    exact Function.LeftInverse.injective projLinear_inclLinear he

/-- A set without heights is near such a graph a fibrewise submanifold. -/
theorem exists_submanifold_nhd (h : IsLastGraph M O W ρ) {x : GraphSpace × P}
    (hxW : paramIncl 0 x ∈ W) (hxM : paramIncl 0 x ∈ M) :
    ∃ (Φ : OpenPartialHomeomorph (GraphSpace × P) (GraphSpace × P)) (L : Submodule ℝ GraphSpace),
      x ∈ Φ.source ∧ Module.finrank ℝ L = 1 ∧ (∀ q ∈ Φ.source, (Φ q).2 = q.2) ∧
      IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source ∧
      IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target ∧
      ∀ q ∈ Φ.source, (q ∈ paramIncl 0 ⁻¹' M ↔ (Φ q).1 ∈ L) := by
  obtain ⟨pr, O', σ', hpr, -, hO', hσ', hval, -, huniq⟩ := h.exists_axisGraph
  have hW : IsOpen (paramIncl 0 ⁻¹' W : Set (GraphSpace × P)) :=
    h.isOpen_nhd.preimage (continuous_paramIncl 0)
  have hsec : ∀ x ∈ O', pr (σ' x) = x.1 := fun x hx ↦ (hval x hx).2
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_graphChart (π := pr) (hπ := hpr) (hO := hO')
    (hσ := hσ') (hsec := hsec)
  refine ⟨(graphChart _ pr hpr O' hO' σ' hσ' hsec).restrOpen _ hW,
    Submodule.span ℝ ({lastAxis} : Set GraphSpace),
    ⟨(huniq x hxW hxM).1, hxW⟩, finrank_span_singleton fun h0 ↦ ?_, fun q _ ↦ rfl,
    hs.mono inter_subset_left, hs'.mono inter_subset_left, fun q hq ↦ ?_⟩
  · exact one_ne_zero (lastTime_lastAxis.symm.trans (by rw [h0, map_zero]))
  · exact Iff.trans ⟨fun hqM ↦ (huniq q hq.2 hqM).2, fun hq' ↦
      (Prod.ext hq'.symm rfl : q = (σ' (pr q.1, q.2), q.2)) ▸ (hval _ hq.1).1⟩
        (graphChart_mem_iff (hπ := hpr) (hO := hO') (hσ := hσ') (hsec := hsec) hq.1).symm

/-- **The tangent line of a graph** is spanned by the velocity of its section. -/
theorem span_tangentConeAt (h : IsLastGraph M O W ρ) (h₀ : ∀ q ∈ M, q.1.1 = 0)
    {p : Canon.Bordism.Ambient (2 + 1) × P} (hpW : p ∈ W) (hpM : p ∈ M) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ M} p.1) =
      Submodule.span ℝ {graphVelocity ρ (p.1.2 2, p.2)} := by
  obtain ⟨pr, O', σ', hpr, hprv, hO', hσ', hval, hσeq, huniq⟩ := h.exists_axisGraph
  have hN : ∀ q ∈ M, ∀ j, 0 ≤ j → q.1.1 j = 0 := fun q hq j _ ↦ congrFun (h₀ q hq) j
  set q₀ : GraphSpace × P := (projLinear (2 + 1) 0 p.1, p.2)
  have hq₀ : paramIncl 0 q₀ = p := paramIncl_projLinear (hN p hpM)
  have hq₀W : q₀ ∈ paramIncl 0 ⁻¹' W := show paramIncl 0 q₀ ∈ W by rwa [hq₀]
  have hq₀M : q₀ ∈ paramIncl 0 ⁻¹' M := show paramIncl 0 q₀ ∈ M by rwa [hq₀]
  have ht := paramTangent_paramIncl hN q₀
  rw [hq₀, paramTangent, span_tangentConeAt_of_graph pr hpr hO'
    (h.isOpen_nhd.preimage (continuous_paramIncl 0)) hσ' hval huniq hq₀W hq₀M] at ht
  rw [ht]
  let L : Submodule.span ℝ ({lastAxis} : Set GraphSpace) →L[ℝ] ℝ :=
    lastTime.comp (Submodule.span ℝ ({lastAxis} : Set GraphSpace)).subtypeL
  have hL : L (pr q₀.1) = p.1.2 2 := by
    change lastTime (pr q₀.1 : GraphSpace) = _
    rw [hprv, map_smul, lastTime_lastAxis, smul_eq_mul, mul_one]
    rfl
  have hO₀ : (p.1.2 2, p.2) ∈ O := (h.unique p hpW hpM).1
  have hd : fibreDeriv σ' (pr q₀.1, p.2) = (fibreDeriv ρ (p.1.2 2, p.2)).comp L := by
    rw [show σ' = fun x ↦ ρ (L x.1, x.2) from funext hσeq]
    exact ((hL.symm ▸ h.smooth.hasFDerivAt hO₀ : HasFDerivAt (fun t ↦ ρ (t, p.2))
      (fibreDeriv ρ (p.1.2 2, p.2)) (L (pr q₀.1))).comp _ L.hasFDerivAt).fderiv
  rw [hd]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨L y, ?_⟩
    change L y • inclLinear (2 + 1) 0 (fibreDeriv ρ (p.1.2 2, p.2) 1) =
      inclLinear (2 + 1) 0 (fibreDeriv ρ (p.1.2 2, p.2) (L y))
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
  · rintro _ rfl
    refine ⟨_, ⟨⟨lastAxis, Submodule.subset_span rfl⟩, rfl⟩, ?_⟩
    change inclLinear (2 + 1) 0 (fibreDeriv ρ (p.1.2 2, p.2) (lastTime lastAxis)) = _
    rw [lastTime_lastAxis]
    rfl

end IsLastGraph

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane 2 1)} {K : Fin (2 + 1) → ℕ}

/-- Members made of local graphs over the last time form a family of members. -/
theorem isMemberFamily_of_lastGraphs {b : P → FamilyMember (2 + 1) 1 K} (G : ParamGrid K P)
    (hlo : ∀ s i j, (b s).lo i j = G.lo i j s) (hhi : ∀ s i j, (b s).hi i j = G.hi i j s)
    (h₀ : ∀ q ∈ totalSet b, q.1.1 = 0)
    (hbox : ∀ q ∈ totalSet b, q.1 ∈ timesInside (b q.2).lo (b q.2).hi)
    (hclosed : ∀ q ∈ closure (totalSet b),
      q.1 ∈ timesInside (b q.2).lo (b q.2).hi → q ∈ totalSet b)
    (havoid : ∀ q ∈ totalSet b, ∀ i, i ≠ 2 → ∀ j,
      q.1.2 i ∉ Icc ((b q.2).lo i j) ((b q.2).hi i j))
    (hgraph : ∀ q ∈ totalSet b, ∃ O W ρ, IsLastGraph (totalSet b) O W ρ ∧ q ∈ W) :
    IsMemberFamily 1 b := by
  have hbx : ∀ (q : Canon.Bordism.Ambient (2 + 1) × P),
      q.1 ∈ timesInside (b q.2).lo (b q.2).hi ↔ paramTime q ∈ G.box := fun q ↦ by
    simp only [timesInside, ParamGrid.box, mem_ofPred_eq, hlo, hhi, paramTime]
  refine ⟨⟨G, fun _ ↦ totalSet b, fun _ ↦ ⟨0, ⟨fun q hq ↦ (hbx q).1 (hbox q hq),
    fun q hq j _ ↦ congrFun (h₀ q hq) j, fun x hx ↦ ?_, fun q hq hb ↦ hclosed q hq ((hbx q).2 hb),
    ?_, fun q hq i j hij ↦ ?_⟩⟩, fun β γ h ↦ (h (Subsingleton.elim β γ)).elim⟩, funext fun s ↦ ?_⟩
  · obtain ⟨O, W, ρ, h, hxW⟩ := hgraph _ hx
    exact h.exists_submanifold_nhd hxW hx
  · refine (Bornology.isBounded_singleton (x := (0 : ℕ → ℝ))).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact h₀ q hq
  · have hi : i = 2 := by
      by_contra hi
      exact havoid q hq i hi j (by rwa [hlo, hhi])
    subst hi
    obtain ⟨O, W, ρ, h, hqW⟩ := hgraph q hq
    intro w
    refine ⟨w 2 • graphVelocity ρ (q.1.2 2, q.2), ?_, fun j hj ↦ ?_⟩
    · rw [paramTangent, h.span_tangentConeAt h₀ hqW hq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · have hj2 : j = 2 := le_antisymm (Fin.le_last j) hj
      subst hj2
      simp [h.graphVelocity_last (h.unique q hqW hq).1]
  · refine FamilyMember.ext (funext fun i ↦ funext fun j ↦ (hlo s i j).symm)
      (funext fun i ↦ funext fun j ↦ (hhi s i j).symm) (funext fun β ↦ ?_)
    change (b s).union = (b s).part β
    exact subset_antisymm (iUnion_subset fun γ ↦ by rw [Subsingleton.elim γ β])
      (subset_iUnion (b s).part β)

/-- **Strands form families of tangles**: members made of local graphs, with continuous labels
whose paths start normal to the velocities. -/
theorem isTangFamily_of_lastGraphs {v : P → TangMember π K} (G : ParamGrid K P)
    (hlo : ∀ s i j, (v s).base.lo i j = G.lo i j s)
    (hhi : ∀ s i j, (v s).base.hi i j = G.hi i j s)
    (h₀ : ∀ q ∈ totalSet (fun s ↦ (v s).base), q.1.1 = 0)
    (hbox : ∀ q ∈ totalSet (fun s ↦ (v s).base),
      q.1 ∈ timesInside (v q.2).base.lo (v q.2).base.hi)
    (hclosed : ∀ q ∈ closure (totalSet fun s ↦ (v s).base),
      q.1 ∈ timesInside (v q.2).base.lo (v q.2).base.hi → q ∈ totalSet fun s ↦ (v s).base)
    (havoid : ∀ q ∈ totalSet (fun s ↦ (v s).base), ∀ i, i ≠ 2 → ∀ j,
      q.1.2 i ∉ Icc ((v q.2).base.lo i j) ((v q.2).base.hi i j))
    (hnone : ∀ s e, e ∉ (v s).base.union → (v s).label e = none)
    (hgraph : ∀ q ∈ totalSet (fun s ↦ (v s).base), ∃ O W ρ,
      IsLastGraph (totalSet fun s ↦ (v s).base) O W ρ ∧ q ∈ W ∧ ∀ z,
        (v q.2).label q.1 = some z →
          (z.1.2 0).1 (toEuclid (2 + 1) (graphVelocity ρ (q.1.2 2, q.2))) = 0)
    (hlabel : ∃ w : totalSet (fun s ↦ (v s).base) → PathSpace π, Continuous w ∧
      ∀ p, (v p.1.2).label p.1.1 = some (w p)) : IsTangFamily v := by
  obtain ⟨w, hw, hwv⟩ := hlabel
  refine ⟨isMemberFamily_of_lastGraphs G hlo hhi h₀ hbox hclosed havoid
    fun q hq ↦ (hgraph q hq).imp fun O ⟨W, ρ, h, hW, _⟩ ↦ ⟨W, ρ, h, hW⟩,
    fun s e he ↦ h₀ (e, s) he, hnone, ⟨w, hw, fun p ↦ ⟨hwv p, ?_⟩⟩⟩
  obtain ⟨O, W, ρ, h, hpW, hnormal⟩ := hgraph p.1 p.2
  rw [show Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).base.union p.1.1) =
    Submodule.span ℝ {graphVelocity ρ (p.1.1.2 2, p.1.2)} from h.span_tangentConeAt h₀ hpW p.2]
  set D := graphVelocity ρ (p.1.1.2 2, p.1.2)
  obtain ⟨Kp, hKp, hP⟩ := isStarProjection_iff_eq_starProjection.1 ((w p).1.2 0).2.1
  have hne : toEuclid (2 + 1) D ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ _ ↦ x (.inr 2)) h0
    simp only [toEuclid_apply_inr] at h1
    rw [h.graphVelocity_last (h.unique p.1 hpW p.2).1] at h1
    simp at h1
  have hmem : toEuclid (2 + 1) D ∈ Kpᗮ :=
    (Submodule.starProjection_apply_eq_zero_iff Kp).1 (hP ▸ hnormal _ (hwv p))
  have hk : Module.finrank ℝ Kp = 0 + 2 := by
    rw [← Submodule.range_starProjection Kp, ← hP]
    exact ((w p).1.2 0).2.2
  have hd : Module.finrank ℝ Kpᗮ = 1 := by
    have h := Kp.finrank_add_finrank_orthogonal
    rw [hk, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    omega
  have hspan : Kpᗮ = Submodule.span ℝ {toEuclid (2 + 1) D} :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
      ((finrank_span_singleton hne).trans hd.symm)).symm
  change ((w p).1.2 0).toSubmodule = _
  rw [Submodule.map_span, image_singleton]
  change ((w p).1.2 0).1.range = (Submodule.span ℝ {toEuclid (2 + 1) D})ᗮ
  rw [hP, Submodule.range_starProjection, ← hspan, Submodule.orthogonal_orthogonal]

end HigherFusion.Bead

end
