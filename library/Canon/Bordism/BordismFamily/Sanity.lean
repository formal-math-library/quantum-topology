/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.BordismFamily
import Canon.Bordism.Basic.Sanity
import Canon.Bordism.Monoidal
import Canon.Bordism.TwoDim.Sanity
import Canon.Lemmas.Bordism.SphereTwist
import Canon.Lemmas.Bordism.TwoDiscs
import Canon.Lemmas.Manifold.SmoothFormTopology.Functions
import Canon.KTheory.CliffordTwisting.Sanity
import Canon.Manifold.Orientation.Sanity

/-!
# Tests for families of bordisms

The family over the circle of four points of two discs exchanged around the loop (Example 4.3 of
Freed, Hopkins and Teleman): its fibres have two outgoing circles, its fibrewise cohomology is a
flat bundle with `H⁰` of rank two and nothing else, and going around the loop exchanges the two
generators of `H⁰`.  In the family of turning spheres over the line the changes of trivialisation
vary with the point.  The derivatives of the changes of trivialisation are always continuous.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open AlgebraicTopology

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- The identity of a bordism, as a diffeomorphism with moving ends. -/
def EndsDiffeo.refl (W : BordismB M N) : EndsDiffeo W W where
  toDiffeo := Diffeomorph.refl _ _ _
  inEnd := Diffeomorph.refl _ _ _
  outEnd := Diffeomorph.refl _ _ _
  preserves_toDiffeo := W.orientation.preserves_id_self
  preserves_inEnd := M.orientation.preserves_id_self
  preserves_outEnd := N.orientation.preserves_id_self
  map_inCollar _ _ := rfl
  map_outCollar _ _ := rfl

/-- The exchange of the summands of a disjoint union of two bordisms. -/
def EndsDiffeo.sumComm (W : BordismB M N) (W' : BordismB M' N') :
    EndsDiffeo (W.sum W') (W'.sum W) where
  toDiffeo := Diffeomorph.sumComm _ _ _ _
  inEnd := ClosedOrientedManifold.sumComm M M'
  outEnd := ClosedOrientedManifold.sumComm N N'
  preserves_toDiffeo := Manifold.Orientation.preserves_sumSwap _ _
  preserves_inEnd := ClosedOrientedManifold.preserves_sumComm M M'
  preserves_outEnd := ClosedOrientedManifold.preserves_sumComm N N'
  map_inCollar := by rintro ⟨t, x | x⟩ _ <;> rfl
  map_outCollar := by rintro ⟨t, y | y⟩ _ <;> rfl

/-- A family of bordisms restricts to bundles of its ends: the changes of trivialisation of the
outgoing ends are continuous. -/
theorem BordismFamily.continuous_outEnd_transition {S : Type} [TopologicalSpace S]
    (F : BordismFamily S m) (c c' : F.Chart) :
    Continuous fun p : ↥(F.dom c ∩ F.dom c') × (F.modelOut c).carrier =>
      (F.triv c' p.1.1 p.1.2.2).outEnd ((F.triv c p.1.1 p.1.2.1).outEnd.symm p.2) := by
  let z : EuclideanHalfSpace 1 := Manifold.halfLineMk 0
  have hz : z.1 0 = 0 := by simp [z, Manifold.halfLineMk]
  have hemb : Topology.IsEmbedding fun y : (F.modelOut c').carrier =>
      (F.model c').outCollar (z, y) :=
    (BasicSanity.isOpenEmbedding_outCollar (F.model c')).isEmbedding.comp (isEmbedding_prodMkRight z)
  rw [hemb.continuous_iff]
  have h1 : Continuous fun p : ↥(F.dom c ∩ F.dom c') × (F.modelOut c).carrier =>
      (p.1, (F.model c).outCollar (z, p.2)) :=
    continuous_fst.prodMk ((F.model c).isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_snd))
  refine ((F.continuous_transition c c').comp h1).congr fun p => ?_
  simp only [Function.comp_apply]
  have e : (F.triv c p.1.1 p.1.2.1).toDiffeo.symm ((F.model c).outCollar (z, p.2)) =
      (F.fiber p.1.1).outCollar (z, (F.triv c p.1.1 p.1.2.1).outEnd.symm p.2) := by
    refine (F.triv c p.1.1 p.1.2.1).toDiffeo.toEquiv.symm_apply_eq.2
      (Eq.trans ?_ ((F.triv c p.1.1 p.1.2.1).map_outCollar _ hz).symm)
    exact congrArg (fun y => (F.model c).outCollar (z, y))
      ((F.triv c p.1.1 p.1.2.1).outEnd.apply_symm_apply p.2).symm
  rw [e, (F.triv c' p.1.1 p.1.2.2).map_outCollar _ hz]

/-- **The derivatives of the changes of trivialisation are continuous** in the point of the base:
they depend on it continuously as diffeomorphisms and not only as maps. -/
theorem BordismFamily.continuous_mfderiv_transition {S : Type} [TopologicalSpace S]
    (F : BordismFamily S m) (c c' : F.Chart) {f : (F.model c').carrier → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (x : (F.model c).carrier)
    (v : TangentSpace (𝓡∂ (m + 1)) x) :
    Continuous fun s => (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (f ∘ F.transition c c' s) x v : ℝ) :=
  Manifold.continuous_mfderiv (fun s : ↥(F.dom c ∩ F.dom c') =>
    (hf.comp ((F.triv c' s.1 s.2.2).toDiffeo.contMDiff.comp
      (F.triv c s.1 s.2.1).toDiffeo.symm.contMDiff)).mdifferentiable (by simp))
    (F.continuous_comp_transition c c' f hf) x v

/-- The exchange of two discs moves the ends. -/
theorem EndsDiffeo.sumComm_outEnd_ne_id :
    ⇑(EndsDiffeo.sumComm disc disc).outEnd ≠ id := fun h =>
  Sum.inr_ne_inl (congrFun h (Sum.inl (1 : Circle)))

/-- A diffeomorphism of bordisms determines the diffeomorphism of the incoming ends. -/
theorem EndsDiffeo.inEnd_eq {W : BordismB M N} {W' : BordismB M' N'} (e e' : EndsDiffeo W W')
    (h : e.toDiffeo = e'.toDiffeo) : e.inEnd = e'.inEnd := by
  refine Diffeomorph.ext fun x => ?_
  have hz : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 := by
    simp [Manifold.halfLineMk]
  have h' := (e.map_inCollar (Manifold.halfLineMk 0, x) hz).symm.trans
    ((congrArg (fun d : _ ≃ₘ^∞⟮_, _⟯ _ => d (W.inCollar (Manifold.halfLineMk 0, x))) h).trans
      (e'.map_inCollar (Manifold.halfLineMk 0, x) hz))
  exact (Prod.ext_iff.1 (W'.injective_inCollar h')).2

/-- A diffeomorphism of bordisms determines the diffeomorphism of the outgoing ends. -/
theorem EndsDiffeo.outEnd_eq {W : BordismB M N} {W' : BordismB M' N'} (e e' : EndsDiffeo W W')
    (h : e.toDiffeo = e'.toDiffeo) : e.outEnd = e'.outEnd := by
  refine Diffeomorph.ext fun x => ?_
  have hz : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 := by
    simp [Manifold.halfLineMk]
  have h' := (e.map_outCollar (Manifold.halfLineMk 0, x) hz).symm.trans
    ((congrArg (fun d : _ ≃ₘ^∞⟮_, _⟯ _ => d (W.outCollar (Manifold.halfLineMk 0, x))) h).trans
      (e'.map_outCollar (Manifold.halfLineMk 0, x) hz))
  exact (Prod.ext_iff.1 (W'.injective_outCollar h')).2

/-- An equivalence of bordisms with the same ends is a diffeomorphism with moving ends whose maps
of the ends are the identities. -/
theorem EndsDiffeo.exists_of_equiv {W W' : BordismB M N} (h : W.Equiv W') :
    ∃ e : EndsDiffeo W W', e.inEnd = Diffeomorph.refl _ _ _ ∧ e.outEnd = Diffeomorph.refl _ _ _ := by
  obtain ⟨ψ, hψ, ⟨ε, hε, h₁⟩, δ, hδ, h₂⟩ := h
  exact ⟨{ toDiffeo := ψ
           inEnd := Diffeomorph.refl _ _ _
           outEnd := Diffeomorph.refl _ _ _
           preserves_toDiffeo := hψ
           preserves_inEnd := M.orientation.preserves_id_self
           preserves_outEnd := N.orientation.preserves_id_self
           map_inCollar := fun p hp => h₁ p (lt_of_eq_of_lt hp hε)
           map_outCollar := fun p hp => h₂ p (lt_of_eq_of_lt hp hδ) }, rfl, rfl⟩

/-- Over a discrete space cohomology of finite rank always forms a flat bundle. -/
theorem isCohomologyFlat_of_discreteTopology {S : Type} [TopologicalSpace S] [DiscreteTopology S]
    (F : BordismFamily S m)
    (hfin : ∀ (c : F.Chart) (q : ℕ),
      Module.Finite ℝ (singularCohomologyB ℝ (F.model c).carrier ℝ q)) : F.IsCohomologyFlat :=
  ⟨hfin, fun _ _ _ _ => IsLocallyConstant.of_discrete _⟩

open KTheory FourPointCircle in
/-- The trivialisation over an arc of the family of two exchanged discs. -/
def swapTriv (i : Bool) (x : FourPointCircle) : EndsDiffeo twoDiscs twoDiscs :=
  if i && x.isOpenPoint && x.index then EndsDiffeo.sumComm disc disc else EndsDiffeo.refl _

/-- Two different arcs meet in the two open points, a discrete space. -/
theorem discreteTopology_inter_arc {c c' : Bool} (h : c ≠ c') :
    DiscreteTopology ↥(KTheory.FourPointCircle.arc c ∩ KTheory.FourPointCircle.arc c') := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ⟨{x.1}, ?_, ?_⟩
  swap
  · ext y
    simp [Subtype.ext_iff]
  intro i j hx
  have h1 := x.2.1
  have h2 := x.2.2
  rw [← Set.mem_singleton_iff.1 hx] at h1 h2
  exact absurd ((h1.resolve_left Bool.false_ne_true).symm.trans
    (h2.resolve_left Bool.false_ne_true)) h

open KTheory in
/-- The family over the circle of four points of two discs exchanged around the loop. -/
def swapDiscs : BordismFamily FourPointCircle 1 where
  Y₀ _ := (ClosedOrientedManifold.empty 1).sum (ClosedOrientedManifold.empty 1)
  Y₁ _ := circle.sum circle
  fiber _ := twoDiscs
  Chart := Bool
  dom := FourPointCircle.arc
  isOpen_dom := FourPointCircle.isOpen_arc
  exists_mem_dom x := ⟨x.index, Or.inr rfl⟩
  modelIn _ := (ClosedOrientedManifold.empty 1).sum (ClosedOrientedManifold.empty 1)
  modelOut _ := circle.sum circle
  model _ := twoDiscs
  triv i x _ := swapTriv i x
  continuous_transition c c' := by
    rcases eq_or_ne c c' with rfl | h
    · simpa using continuous_snd
    · have := discreteTopology_inter_arc h
      exact continuous_prod_of_discrete_left.2 fun s =>
        (swapTriv c' s.1).toDiffeo.continuous.comp (swapTriv c s.1).toDiffeo.symm.continuous
  continuous_comp_transition c c' f _ := by
    let := Manifold.smoothFormTopology (𝓡∂ (1 + 1)) twoDiscs.carrier ℝ 0
    rcases eq_or_ne c c' with rfl | h
    · simpa using continuous_const
    · have := discreteTopology_inter_arc h
      exact continuous_of_discreteTopology

/-- A fibre is empty exactly when the fibres nearby are: the chart domains are open, so a family
over the Sierpiński space cannot lose its fibre at the open point. -/
theorem BordismFamily.nonempty_fiber_iff_of_specializes {S : Type} [TopologicalSpace S]
    (F : BordismFamily S m) {s t : S} (h : s ⤳ t) :
    Nonempty (F.fiber s).carrier ↔ Nonempty (F.fiber t).carrier := by
  obtain ⟨c, hc⟩ := F.exists_mem_dom t
  have hs : s ∈ F.dom c := h.mem_open (F.isOpen_dom c) hc
  exact ((F.triv c s hs).toDiffeo.toEquiv.trans
    (F.triv c t hc).toDiffeo.toEquiv.symm).nonempty_congr

/-- A diffeomorphism with moving ends preserves orientation: the identity of a non-empty bordism
gives none from the bordism to its reverse. -/
theorem EndsDiffeo.toDiffeo_ne_id_reverse {W : BordismB M N} [Nonempty W.carrier]
    (e : EndsDiffeo W W.reverse) : ⇑e.toDiffeo ≠ id := fun h => by
  obtain ⟨x⟩ := ‹Nonempty W.carrier›
  have h1 := e.preserves_toDiffeo x
  rw [h] at h1
  exact h1.not_neg (Manifold.Orientation.reverses_neg_iff.2
    ((Manifold.Orientation.preserves_iff_forall_preservesAt).2 fun y =>
      Manifold.Orientation.preservesAt_id _ y) x)

/-- With identities at the ends a diffeomorphism with moving ends is relative to the boundary. -/
theorem EndsDiffeo.toDiffeo_collar_of_refl {W W' : BordismB M N} (e : EndsDiffeo W W')
    (hin : e.inEnd = Diffeomorph.refl _ _ _) (hout : e.outEnd = Diffeomorph.refl _ _ _) :
    (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 = 0 →
      e.toDiffeo (W.inCollar p) = W'.inCollar p) ∧
    ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 = 0 →
      e.toDiffeo (W.outCollar p) = W'.outCollar p :=
  ⟨fun p hp => by rw [e.map_inCollar p hp, hin]; rfl,
    fun p hp => by rw [e.map_outCollar p hp, hout]; rfl⟩

/-- Between the two arcs the changes of trivialisation differ at the two open points: one is the
exchange of the discs and the other the identity. -/
theorem swapDiscs_transition_ne (x : disc.carrier) :
    swapDiscs.transition false true ⟨⟨true, true⟩, KTheory.FourPointCircle.open_mem_arc _ _,
        KTheory.FourPointCircle.open_mem_arc _ _⟩ (Sum.inl x) ≠
      swapDiscs.transition false true ⟨⟨true, false⟩, KTheory.FourPointCircle.open_mem_arc _ _,
        KTheory.FourPointCircle.open_mem_arc _ _⟩ (Sum.inl x) :=
  Sum.inr_ne_inl

/-- The fibre has no incoming boundary and a non-empty outgoing boundary. -/
theorem swapDiscs_ends (x : KTheory.FourPointCircle) :
    IsEmpty (swapDiscs.Y₀ x).carrier ∧ Nonempty (swapDiscs.Y₁ x).carrier :=
  ⟨inferInstanceAs (IsEmpty (Empty ⊕ Empty)), ⟨Sum.inl (1 : Circle)⟩⟩

/-- A twist of the sphere that is the identity near the pole, as a trivialisation. -/
def EndsDiffeo.sphereTwist {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h : ∀ᶠ t in 𝓝 1, θ t = 0) :
    EndsDiffeo (sphere 1) (sphere 1) where
  toDiffeo := BordismB.sphereTwist θ hθ
  inEnd := Diffeomorph.refl _ _ _
  outEnd := Diffeomorph.refl _ _ _
  preserves_toDiffeo := preserves_sphereTwist hθ h
  preserves_inEnd := (ClosedOrientedManifold.empty 1).orientation.preserves_id_self
  preserves_outEnd := (ClosedOrientedManifold.empty 1).orientation.preserves_id_self
  map_inCollar p := isEmptyElim p.2
  map_outCollar p := isEmptyElim p.2

/-- The angles at height `t` of the two trivialisations of the turning sphere over `s`. -/
def turningAngle (c : Bool) (s t : ℝ) : ℝ :=
  if c then s * Real.smoothTransition (2 - 4 * t) else 0

theorem contDiff_turningAngle (c : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => turningAngle c p.1 p.2 := by
  cases c
  · exact contDiff_const
  · exact contDiff_fst.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_snd)))

theorem contDiff_turningAngle_apply (c : Bool) (s : ℝ) : ContDiff ℝ ∞ (turningAngle c s) :=
  (contDiff_turningAngle c).comp (contDiff_const.prodMk contDiff_id)

theorem eventually_turningAngle_eq_zero (c : Bool) (s : ℝ) :
    ∀ᶠ t in 𝓝 1, turningAngle c s t = 0 := by
  filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
  cases c
  · rfl
  · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith))

/-- The changes of trivialisation of the turning sphere are jointly smooth. -/
theorem contMDiff_turningSphere (c c' : Bool) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) ∞ fun p : ℝ × (sphere 1).carrier =>
      sphereTwist (turningAngle c' p.1) (contDiff_turningAngle_apply c' p.1)
        ((sphereTwist (turningAngle c p.1) (contDiff_turningAngle_apply c p.1)).symm p.2) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) ∞
      fun p : ℝ × (sphere 1).carrier => (p.1,
        (sphereTwist (turningAngle c p.1) (contDiff_turningAngle_apply c p.1)).symm p.2) :=
    contMDiff_fst.prodMk (contMDiff_sphereTwist (fun s => (contDiff_turningAngle_apply c s).neg)
      (contDiff_turningAngle c).neg)
  exact (contMDiff_sphereTwist _ (contDiff_turningAngle c')).comp h

/-- The family of spheres over the line with two trivialisations, which over the number `s` differ
by a turn of the southern hemisphere by the angle `s`. -/
def turningSphere : BordismFamily ℝ 1 where
  Y₀ _ := ClosedOrientedManifold.empty 1
  Y₁ _ := ClosedOrientedManifold.empty 1
  fiber _ := sphere 1
  Chart := Bool
  dom _ := Set.univ
  isOpen_dom _ := isOpen_univ
  exists_mem_dom _ := ⟨true, trivial⟩
  modelIn _ := ClosedOrientedManifold.empty 1
  modelOut _ := ClosedOrientedManifold.empty 1
  model _ := sphere 1
  triv c s _ := EndsDiffeo.sphereTwist (contDiff_turningAngle_apply c s)
    (eventually_turningAngle_eq_zero c s)
  continuous_transition c c' := by
    have h : Continuous fun p : ↥(Set.univ ∩ Set.univ : Set ℝ) × (sphere 1).carrier =>
      (p.1.1, p.2) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h1 := (contMDiff_turningSphere c c').continuous.comp h
    exact h1
  continuous_comp_transition c c' f hf := by
    let := Manifold.smoothFormTopology (𝓡∂ (1 + 1)) (sphere 1).carrier ℝ 0
    have h1 := Manifold.continuous_functionForm (g := fun s x =>
      f (sphereTwist (turningAngle c' s) (contDiff_turningAngle_apply c' s)
        ((sphereTwist (turningAngle c s) (contDiff_turningAngle_apply c s)).symm x)))
      (hf.comp (contMDiff_turningSphere c c'))
    have h2 := h1.comp (continuous_subtype_val (p := (· ∈ (Set.univ ∩ Set.univ : Set ℝ))))
    exact h2

/-- The changes of trivialisation of the turning sphere vary with the point: over `s` the point
`(0, 1, 0)` of the equator turns by the angle `s`. -/
theorem turningSphere_transition_apply (s : ℝ) :
    (toSphere.symm (turningSphere.transition false true ⟨s, trivial, trivial⟩
      (toSphere ⟨EuclideanSpace.single 1 1, by simp⟩))).1 = !₂[0, Real.cos s, Real.sin s] := by
  change Surface.axisTwist (turningAngle true s)
    (Surface.axisTwist (fun t => -turningAngle false s t) (EuclideanSpace.single 1 1)) = _
  have h : Real.smoothTransition 2 = 1 := Real.smoothTransition.one_of_one_le one_le_two
  simp [Surface.axisTwist_apply, turningAngle, h]

/-- The fibrewise cohomology of the exchanged discs is a flat bundle. -/
theorem isCohomologyFlat_swapDiscs : swapDiscs.IsCohomologyFlat := by
  refine ⟨fun c q => ?_, fun c c' q x => ?_⟩
  · rcases eq_or_ne q 0 with rfl | hq
    · exact Module.Finite.equiv degreeZeroEquiv.symm
    · have := subsingleton_cohomology_twoDiscs hq
      exact inferInstanceAs (Module.Finite ℝ (singularCohomologyB ℝ twoDiscs.carrier ℝ q))
  · rcases eq_or_ne c c' with rfl | h
    · convert IsLocallyConstant.const x using 1
      funext s
      have hid : swapDiscs.transition c c s = ContinuousMap.id _ :=
        ContinuousMap.ext fun y => (swapDiscs.triv c s.1 s.2.2).toDiffeo.apply_symm_apply y
      rw [hid, singularCohomologyB.map_id]
      rfl
    · have : DiscreteTopology ↥(swapDiscs.dom c ∩ swapDiscs.dom c') :=
        discreteTopology_inter_arc (c := c) (c' := c') h
      exact IsLocallyConstant.of_discrete _

end BordismB

end
