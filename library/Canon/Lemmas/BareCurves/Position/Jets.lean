/-
Equations for the values and derivatives of a family of maps at several points.
-/
import Canon.Lemmas.BareCurves.Position.Equations
import Canon.Lemmas.BareCurves.Position.Velocities

/-!
# Values and derivatives at several points

## Main definition

* `BareCurves.jets`: the values and derivatives of a map at several points, in coordinates.

## Main result

* `BareCurves.IsMapFamily.exists_equations_jets`: an equation between the values and derivatives of
  maps that move freely is regular if the linear equation between the velocities is onto.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {V B ι X : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup B] [NormedSpace ℝ B]

section

variable {c : X → B} {w : V → S → X} {z : V}

/-- At rest. -/
theorem HasJetVelocity.zero {p : S} (k : directions p) : HasJetVelocity c w z 0 p k 0 0 :=
  ⟨0, 0, map_zero _, by
    have h : ((0 : V), (0 : directions p)) = 0 := rfl
    simp only [h, map_zero, add_zero]⟩

/-- Velocities of values and derivatives add up. -/
theorem HasJetVelocity.add {v v' : V} {p : S} {k : directions p} {e₀ e₁ e₀' e₁' : B}
    (h : HasJetVelocity c w z v p k e₀ e₁) (h' : HasJetVelocity c w z v' p k e₀' e₁') :
    HasJetVelocity c w z (v + v') p k (e₀ + e₀') (e₁ + e₁') := by
  obtain ⟨α, β, h1, h2⟩ := h
  obtain ⟨α', β', h1', h2'⟩ := h'
  refine ⟨α + α', β + β', ?_, ?_⟩
  · rw [← Prod.mk_add_mk, map_add, h1, h1']
  · have h3 : ((0 : V), β + β') = (0, β) + (0, β') := by simp
    rw [← Prod.mk_add_mk, map_add, h3, map_add, add_add_add_comm, h2, h2']

/-- The values and derivatives at several points of a family of maps in the coordinates `c`. -/
private def familyJets (c : X → B) (w : V → S → X) (P : ι → S) (x : V × ∀ l, directions (P l))
    (l : ι) : B × (directions (P l) →L[ℝ] B) :=
  let F := familyInChart c w (P l)
  (F (x.1, x.2 l), (fderiv ℝ F (x.1, x.2 l)).comp (.inr ℝ V (directions (P l))))

/-- The parameter and the coordinates of one of the points. -/
private def coordsAt (P : ι → S) (l : ι) : (V × ∀ l, directions (P l)) →L[ℝ] V × directions (P l) :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.proj l).comp (.snd ℝ _ _))

private theorem hasFDerivAt_coordsAt (P : ι → S) (l : ι)
    (x : V × ∀ l, directions (P l)) : HasFDerivAt (coordsAt P l) (coordsAt P l) x :=
  ContinuousLinearMap.hasFDerivAt (E := V × ∀ l, directions (P l)) (F := V × directions (P l)) _

/-- The coordinates of points near `P`. -/
private def pointCoords (P Q : ι → S) (l : ι) : directions (P l) :=
  pointCoord (P l) (Q l)

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]

variable [IsManifold (𝓡∂ 2) ∞ S]

variable (E) in
/-- The values and derivatives of the map `u` at the points `Q` near `P` in the coordinates `c`. -/
def jets (c : X → B) (u : S → X) (P Q : ι → S) (l : ι) : B × (directions (P l) →L[ℝ] B) :=
  (c (u (Q l)), (coordinatesDeriv (E := E) c (u (Q l))).comp ((curveDeriv u (Q l)).comp
    ((show _ →L[ℝ] _ from tangentCoordChange (𝓡∂ 2) (P l) (Q l) (Q l)).comp
      (directions (P l)).subtypeL)))

/-- The derivatives at the points `P` themselves. -/
theorem jets_self_snd_apply (c : X → B) (u : S → X) (P : ι → S) (l : ι) (k : directions (P l)) :
    (jets E c u P P l).2 k = coordinatesDeriv (E := E) c (u (P l)) (curveDeriv u (P l) k) :=
  congrArg (fun v => coordinatesDeriv (E := E) c (u (P l)) (curveDeriv u (P l) v))
    (tangentCoordChange_self (mem_extChartAt_source (P l)))

variable [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {J : V → EndoField E X} {U : Set V}
  {w : V → S → X} {c : OpenPartialHomeomorph X E}

namespace IsMapFamily

variable (h : IsMapFamily J i U w) {z : V} (hz : z ∈ U)
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
include h hz hc

section Points

variable [Fintype ι] {P : ι → S} (hP : ∀ l, w z (P l) ∈ c.source)
include hP

/-- Values and derivatives are smooth. -/
private theorem eventually_contDiffAt_familyJets :
    ∀ᶠ x in 𝓝 (z, pointCoords P P), ContDiffAt ℝ ∞ (familyJets c w P) x := by
  have h1 (l : ι) := ((coordsAt P l).continuous.continuousAt (x := (z, pointCoords P P))).eventually
    (eventually_familyInChart (p := P l) h.isOpen hz h.contMDiffOn
      ((c.open_source.eventually_mem (hP l)).mono fun x => contMDiffAt_of_mem_maximalAtlas hc))
  filter_upwards [eventually_all.2 h1] with x h2
  refine contDiffAt_pi.2 fun l => ?_
  have hA : ContDiffAt ℝ ∞ (coordsAt P l) x := ContDiff.contDiffAt
    (ContinuousLinearMap.contDiff (E := V × ∀ l, directions (P l)) (F := V × directions (P l)) _)
  exact ((h2 l).1.comp x hA).prodMk ((((h2 l).1.fderiv_right (m := ∞) (by simp)).comp x
    hA).clm_comp contDiffAt_const)

/-- Values and derivatives at points near `P`. -/
private theorem eventually_familyJets : ∀ᶠ x in 𝓝 (z, P),
    (∀ l, P l ∈ (𝓡∂ 2).boundary S → x.2 l ∈ (𝓡∂ 2).boundary S) →
      familyJets c w P (x.1, pointCoords P x.2) = jets E c (w x.1) P x.2 := by
  have h1 (l : ι) := (by fun_prop : ContinuousAt (fun x : V × (ι → S) => (x.1, x.2 l))
    (z, P)).eventually (eventually_familyInChart_pointCoord (p := P l) h.isOpen hz h.contMDiffOn
      ((c.open_source.eventually_mem (hP l)).mono fun x => contMDiffAt_of_mem_maximalAtlas hc))
  filter_upwards [eventually_all.2 h1] with x h2 h3
  exact funext fun l => Prod.ext (h2 l (h3 l)).1 (ContinuousLinearMap.ext (h2 l (h3 l)).2)

/-- Maps that move freely have all velocities of values and derivatives at several points. -/
private theorem exists_fderiv_familyJets_eq [T2Space S] (hPi : Injective P)
    (hv : HasVelocities (E := E) i w z (range P)) {k : ∀ p, directions p} (hk : ∀ l, k (P l) ≠ 0)
    {T : ι → Submodule ℝ E} (hT : ∀ l, ∀ᶠ q in 𝓝 (P l), q ∈ (𝓡∂ 2).boundary S →
      ∀ e ∈ T l, ∃ m, i m = w z q ∧ ∃ a, chartField c e (w z q) = threefoldDeriv i m a)
    {e₀ e₁ : ι → E} (h₀ : ∀ l, e₀ l ∈ T l) (h₁ : ∀ l, e₁ l ∈ T l) :
    ∃ u, ∀ l, (fderiv ℝ (familyJets c w P) (z, pointCoords P P) u l).1 = e₀ l ∧
      ∃ β, (fderiv ℝ (familyJets c w P) (z, pointCoords P P) u l).2 (k (P l)) +
        (familyJets c w P (z, pointCoords P P) l).2 β = e₁ l := by
  classical
  have h1 (s : Finset ι) : ∃ v, ∀ l, HasJetVelocity c w z v (P l) (k (P l))
      (if l ∈ s then e₀ l else 0) (if l ∈ s then e₁ l else 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun l => by simpa using HasJetVelocity.zero _⟩
    | insert a s ha hs =>
      obtain ⟨v, hv'⟩ := hs
      obtain ⟨v', h2, h3⟩ := h.exists_hasJetVelocity hz (finite_range P) hv hc
        (forall_mem_range.2 hP) k (mem_range_self a) (hk a) (hT a) (h₀ a) (h₁ a)
      refine ⟨v + v', fun l => ?_⟩
      by_cases hl : l = a
      · subst hl
        simpa [ha] using (hv' l).add h2
      · simpa [hl] using (hv' l).add (h3 (P l) (mem_range_self l) (hPi.ne hl))
  obtain ⟨v, hv'⟩ := h1 Finset.univ
  simp only [Finset.mem_univ, if_true] at hv'
  choose α β h2 h3 using hv'
  refine ⟨(v, α), fun l => ?_⟩
  have h4 := (eventually_familyInChart (p := P l) h.isOpen hz h.contMDiffOn
    ((c.open_source.eventually_mem (hP l)).mono fun x =>
      contMDiffAt_of_mem_maximalAtlas hc)).self_of_nhds.1
  let F := familyInChart c w (P l)
  have h5 : HasFDerivAt F _ (coordsAt P l (z, pointCoords P P)) :=
    (h4.differentiableAt (by simp)).hasFDerivAt
  have h6 : HasFDerivAt (fderiv ℝ F) _ (coordsAt P l (z, pointCoords P P)) :=
    ((h4.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h7 := (h5.comp _ (hasFDerivAt_coordsAt P l _)).prodMk ((h6.comp _
    (hasFDerivAt_coordsAt P l _)).clm_comp (hasFDerivAt_const (.inr ℝ V (directions (P l))) _))
  have h8 := (hasFDerivAt_pi'.1 ((h.eventually_contDiffAt_familyJets hz hc
    hP).self_of_nhds.differentiableAt (by simp)).hasFDerivAt l).unique h7
  have h9 (u : V × ∀ l, directions (P l)) : fderiv ℝ (familyJets c w P) (z, pointCoords P P) u l =
      (fderiv ℝ F (z, pointCoord (P l) (P l)) (u.1, u.2 l),
        (fderiv ℝ (fderiv ℝ F) (z, pointCoord (P l) (P l)) (u.1, u.2 l)).comp
          (.inr ℝ V (directions (P l)))) := by
    refine (congrArg (fun L : _ →L[ℝ] _ => L u) h8).trans ?_
    refine Prod.ext rfl ?_
    ext k
    simp [F, coordsAt]
  have h10 := (h6.clm_apply (hasFDerivAt_const ((0 : V), k (P l)) _)).fderiv
  rw [h9]
  refine ⟨h2 l, β l, (congrArg₂ (· + ·) ?_ rfl).trans (h3 l)⟩
  refine Eq.trans ?_ (congrArg (fun L : _ →L[ℝ] _ => L (v, α l)) h10).symm
  simp [F]

/-- **Equations for maps that move freely** at the points `P`, from a function `g` of their values
and derivatives. -/
theorem exists_equations_jets [T2Space S] (hPi : Injective P)
    (hv : HasVelocities (E := E) i w z (range P)) {k : ∀ p, directions p} (hk : ∀ l, k (P l) ≠ 0)
    {T : ι → Submodule ℝ E} (hT : ∀ l, ∀ᶠ q in 𝓝 (P l), q ∈ (𝓡∂ 2).boundary S →
      ∀ e ∈ T l, ∃ m, i m = w z q ∧ ∃ a, chartField c e (w z q) = threefoldDeriv i m a)
    [FiniteDimensional ℝ B] {g : (∀ l, E × (directions (P l) →L[ℝ] E)) → B} {g' : _ →L[ℝ] B}
    (hg : ContDiff ℝ ∞ g) (hg' : HasFDerivAt g g' (jets E c (w z) P P))
    (hs : ∀ b, ∃ e₀ e₁ : ι → E, (∀ l, e₀ l ∈ T l ∧ e₁ l ∈ T l) ∧
      ∀ j, (∀ l, (j l).1 = e₀ l ∧ ∃ β, (j l).2 (k (P l)) + (jets E c (w z) P P l).2 β = e₁ l) →
        g' j = b)
    {Q : Set (V × (ι → S))} (hQ : ∀ᶠ x in 𝓝[Q] (z, P),
      (∀ l, P l ∈ (𝓡∂ 2).boundary S → x.2 l ∈ (𝓡∂ 2).boundary S) ∧ g (jets E c (w x.1) P x.2) = 0) :
    ∃ e : Equations V (ι → S), e.pairs ∈ 𝓝[Q] (z, P) ∧
      e.a = ∑ l, Module.finrank ℝ (directions (P l)) ∧ e.b = Module.finrank ℝ B := by
  have h1 := h.eventually_contDiffAt_familyJets hz hc hP
  have h2 := h.eventually_familyJets hz hc hP
  have h3 := h2.self_of_nhds fun _ => id
  have h4 : ContinuousAt (pointCoords P) P := continuousAt_pi.2 fun l =>
    ContinuousAt.comp (g := pointCoord (P l)) (f := fun Q : ι → S => Q l)
      (continuousAt_pointCoord (P l)) (continuous_apply l).continuousAt
  have h5 : Surjective (fderiv ℝ (g ∘ familyJets c w P) (z, pointCoords P P)) := by
    intro b
    obtain ⟨e₀, e₁, h5, h6⟩ := hs b
    obtain ⟨u, hu⟩ := h.exists_fderiv_familyJets_eq hz hc hP hPi hv hk hT (fun l => (h5 l).1)
      fun l => (h5 l).2
    refine ⟨u, ?_⟩
    rw [(HasFDerivAt.comp _ (by rwa [h3])
      (h1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv]
    refine h6 _ fun l => ?_
    rw [← h3]
    exact hu l
  obtain ⟨e, K, L, he, -, -⟩ := exists_equations (x₀ := (z, P)) (T := Q) h4
    (h1.mono fun x hx => hg.contDiffAt.comp x hx) h5 (by
      filter_upwards [hQ, eventually_nhdsWithin_of_eventually_nhds h2] with x h5 h6
      exact (congrArg g (h6 h5.1)).trans h5.2)
  refine ⟨e, he, ?_, ?_⟩
  · simpa [Module.finrank_pi_fintype] using K.toLinearEquiv.finrank_eq.symm
  · simpa using L.toLinearEquiv.finrank_eq.symm

end Points

end IsMapFamily

end BareCurves
