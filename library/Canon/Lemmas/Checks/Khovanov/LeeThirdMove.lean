/-
Lee homology under the third Reidemeister move: the isomorphism in the form of its definition.
-/
import Canon.Khovanov.LeeSpectralSequence
import Canon.Lemmas.Checks.Khovanov.ReducedCycles
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.KhovanovR3.LeePosition
import Canon.Lemmas.KhovanovR3.TriangleFlip
import Canon.Lemmas.Lee.TrackedMove

/-!
# Lee homology under the third Reidemeister move, by Lee's formula

At a third Reidemeister move the two Lee complexes contain isomorphic subcomplexes, which carry the
whole homology.  Let the crossings of the triangle be the last three.  The subcomplex of `D`
consists of the chains `v + β' v + w` with `v` over the states `(1, 0, 0)` at these crossings and
`w` over the states with the 1-smoothing at the last; here `β'` is the component of Lee's
differential from `(1, 0, 0)` to `(1, 1, 0)` followed by the map `ι` to `(0, 1, 0)` that labels the
circle of the triangle by `v₊` (`Checks.LeeThirdMove.reduced`).  The subcomplex of `D'` has the same
form with the first two of the three crossings exchanged, and the isomorphism keeps `v` and `w`.

## Main results

* `Checks.LeeThirdMove.exists_linearEquiv`: the isomorphism of the Lee homologies that this map
  induces; it sends canonical classes to nonzero multiples of canonical classes and respects the
  orientations.
* `Checks.LeeThirdMove.isCancellation`, `Checks.LeeThirdMove.incl_add`: the subcomplex as the part
  of Lee's complex that is left when the generators over the other states are cancelled in pairs.
* `Checks.LeeThirdMove.transport_comm`: what is left on the two sides of the move agrees.
-/

namespace Checks.LeeThirdMove

open Diagram Function ReidemeisterII KhovanovB KhovanovB.CubeFace MatchingSplitting KhovanovR3
  ReducedCycles

section Complex

variable {D : PD}

/-- The maps of the edges of Lee's cube that change the crossing `c`, without their signs, as one
linear map: the components of Lee's differential along these edges. -/
def leeEdgeMap (D : PD) (c : D.Crossing) : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) :=
  Matrix.vecMulLinear
    (Matrix.of fun S T => (edgeIncidence leeMulCoeff leeComulCoeff D c S T : ℚ))

/-- The incidence numbers of the cube of circles of `D` for Lee's structure constants. -/
def leeCircleIncidence (D : PD) : Gen D.Circle → Gen D.Circle → ℤ :=
  CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
    leeMulCoeff leeComulCoeff

/-- They are the incidence numbers of a cube with Lee's structure constants. -/
theorem isCubeIncidence (D : PD) : IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff CubeCommutes.edgeSign
    (leeCircleIncidence D) :=
  isCubeIncidence_cubeIncidence _ _ _ _ _

/-- The basis element `v₊` is the unit of `m′`, and the counit of `Δ′` reads off `v₋`. -/
theorem isUnital : IsUnital leeMulCoeff leeComulCoeff := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Lee's differential on the chains of the cube of circles. -/
theorem sigmaChains_symm_conj (hD : D.IsPlanar) (f : Gen D.Circle → ℚ) (y : Gen D.Circle) :
    (sigmaChains ℚ D).symm.conj (leeDifferential D) f y =
      ∑ x, f x * (leeCircleIncidence D x y : ℚ) := by
  show ∑ S, sigmaChains ℚ D f S * (leeIncidence D S ((EnhancedState.equivSigma D).symm y) : ℚ) = _
  refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x => ?_
  unfold leeIncidence
  rw [cubeIncidence_eq_of_isPlanar hD, Equiv.apply_symm_apply]
  rfl

/-- The absolute value of a coefficient of Lee's differential along an edge that changes `c` is the
coefficient of the map of the edge. -/
theorem natAbs_eq (hD : D.IsPlanar) {c : D.Crossing} {S T : EnhancedState D}
    (hS : S.state c = false) (hT : T.state c = true) :
    ((leeCircleIncidence D (EnhancedState.equivSigma D S)
      (EnhancedState.equivSigma D T)).natAbs : ℤ) =
      edgeIncidence leeMulCoeff leeComulCoeff D c S T := by
  have h1 : leeCircleIncidence D (EnhancedState.equivSigma D S) (EnhancedState.equivSigma D T) =
      KhovanovB.edgeSign S.state c * edgeIncidence leeMulCoeff leeComulCoeff D c S T := by
    rw [leeCircleIncidence, ← cubeIncidence_eq_of_isPlanar hD]
    refine Finset.sum_eq_single c (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ c) h
    by_contra h0
    obtain ⟨-, h2⟩ := edgeIncidence_ne_zero (right_ne_zero_of_mul h0)
    rw [h2, update_of_ne (Ne.symm hk), hS] at hT
    exact Bool.false_ne_true hT
  have h2 : 0 ≤ edgeIncidence leeMulCoeff leeComulCoeff D c S T := by
    have hm : ∀ a b c, 0 ≤ leeMulCoeff a b c := by decide
    have hΔ : ∀ a b c, 0 ≤ leeComulCoeff a b c := by decide
    unfold edgeIncidence
    split_ifs
    exacts [hm _ _ _, hΔ _ _ _, le_rfl, le_rfl]
  rw [h1, Int.natCast_natAbs, abs_mul, abs_of_nonneg h2]
  rcases edgeSign_eq_one_or S.state c with h | h <;> rw [h] <;> simp

end Complex

section Triangle

variable {D : PD} {k₁ k₂ k₃ : D.Crossing} {W : Set D.Edge}
  {e : (Src D.Circle k₁ k₂ k₃ false ⊕ Tgt D.Circle k₁ k₂ k₃ false) ⊕
      (Src D.Circle k₁ k₂ k₃ false ⊕ Tgt D.Circle k₁ k₂ k₃ false) ⊕
        Rest D.Circle k₁ k₂ k₃ false ≃ Gen D.Circle}

open Classical in
/-- **The cancellation of Lee's complex at a triangle**: the generators over the states `(0, 0, 0)`,
`(1, 0, 0)` and `(1, 1, 0)` at its three crossings are matched in pairs with the coefficient `1` or
`-1`. -/
theorem isCancellation (hM : IsTriangleMatching D.circleOf k₁ k₂ k₃ false W e) (hD : D.IsPlanar)
    (hT : IsTriangleCube D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2)) k₁ k₂ k₃
      false W) :
    IsCancellation (leeDifferential D) ((sigmaChains ℚ D).conj (restr ℚ (IsSource e)))
      ((sigmaChains ℚ D).conj (restr ℚ (IsTarget e)))
      ((sigmaChains ℚ D).conj (matchInv e fun k =>
        (matchSign (Λ := ℤ) CubeCommutes.edgeSign k₁ k₂ k₃ false k : ℚ))) := by
  have hdd : ∀ f : Gen D.Circle → ℚ, (sigmaChains ℚ D).symm.conj (leeDifferential D)
      ((sigmaChains ℚ D).symm.conj (leeDifferential D) f) = 0 := fun f => by
    have h := LinearMap.congr_fun (leeDifferential_comp_leeDifferential D) (sigmaChains ℚ D f)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, h, map_zero]
  have h := (hM.isCancellation hT (isCubeIncidence D) isUnital CubeRelabel.edgeSign_mul_self
    (sigmaChains_symm_conj hD) hdd).conj (sigmaChains ℚ D)
  rwa [sigmaChains_conj_symm_conj] at h

open Classical in
/-- The projection onto the remaining generators keeps their coefficients. -/
theorem pW_sigmaChains_apply (hM : IsTriangleMatching D.circleOf k₁ k₂ k₃ false W e)
    (f : EnhancedState D → ℚ) (S : EnhancedState D) :
    pW ((sigmaChains ℚ D).conj (restr ℚ (IsSource e)))
      ((sigmaChains ℚ D).conj (restr ℚ (IsTarget e))) f S =
      if RestState k₁ k₂ k₃ false S.state then f S else 0 := by
  rw [pW_conj_apply, sigmaChains_apply, hM.pW_apply]
  rfl

open Classical in
/-- **The reduced chains.**  For a chain `v` over the states `(0, 1, 0)` and a chain `v'` over the
states with the 1-smoothing at `k₃`, the reduced chain with the part `v + v'` is
`v + t (δ v) + v'`: here `δ` is the map of the edges at `k₁`, and `t` changes `k₂` to its
0-smoothing and labels the circle of the triangle, which is split off, by `v₊`. -/
theorem incl_add (hM : IsTriangleMatching D.circleOf k₁ k₂ k₃ false W e) (hD : D.IsPlanar)
    (hT : IsTriangleCube D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2)) k₁ k₂ k₃
      false W) (hadj : (k₁ : ℕ) = k₂ + 1 ∨ (k₂ : ℕ) = k₁ + 1) {w : D.Dart} (hw : D.edgeOf w ∈ W)
    {v v' : EnhancedState D → ℚ}
    (hv : ∀ S, v S ≠ 0 → S.state k₃ = false ∧ S.state k₁ = false ∧ S.state k₂ = true)
    (hv' : ∀ S, v' S ≠ 0 → S.state k₃ = true) :
    incl (leeDifferential D) ((sigmaChains ℚ D).conj (restr ℚ (IsSource e)))
      ((sigmaChains ℚ D).conj (restr ℚ (IsTarget e)))
      ((sigmaChains ℚ D).conj (matchInv e fun k =>
        (matchSign (Λ := ℤ) CubeCommutes.edgeSign k₁ k₂ k₃ false k : ℚ))) (v + v') =
      v + splitOff ℚ D k₂ w false (leeEdgeMap D k₁ v) + v' := by
  have hR : ∀ S, (v + v') S ≠ 0 → RestState k₁ k₂ k₃ false S.state := fun S hS => by
    by_cases h : v S = 0
    · refine Or.inl fun h0 => ?_
      rw [Pi.add_apply, h, zero_add] at hS
      exact Bool.false_ne_true (h0.symm.trans (hv' S hS))
    · exact Or.inr (hv S h).2
  have hpW : pW ((sigmaChains ℚ D).conj (restr ℚ (IsSource e)))
      ((sigmaChains ℚ D).conj (restr ℚ (IsTarget e))) (v + v') = v + v' := by
    funext S
    rw [pW_sigmaChains_apply hM]
    by_cases h0 : (v + v') S = 0
    · rw [h0, ite_self]
    · rw [if_pos (hR S h0)]
  rw [incl_apply, hpW, sub_eq_add_neg, add_right_comm v]
  refine congrArg (· + v') (congrArg (v + ·) (funext fun S => ?_))
  have hdv : (fun x => leeDifferential D (v + v') ((EnhancedState.equivSigma D).symm x)) =
      (sigmaChains ℚ D).symm.conj (leeDifferential D) ((sigmaChains ℚ D).symm (v + v')) := by
    funext x
    rfl
  rw [Pi.neg_apply, sigmaChains_conj_apply, hdv, hM.matchInv_d_apply hT (isCubeIncidence D)
    (sigmaChains_symm_conj hD) CubeRelabel.edgeSign_mul_self
    (fun x y hx hy => natAbs_inc_eq (isCubeIncidence D) (by decide) (by decide)
      CubeRelabel.edgeSign_mul_self hx hy)
    (fun s h1 h2 => edgeSign_mul_of_adjacent hadj h1 h2) ((sigmaChains ℚ D).symm (v + v'))
    (fun x hx => hR _ hx), neg_neg]
  show _ = ∑ T : EnhancedState D, leeEdgeMap D k₁ v T *
    (if IsSplitOff D k₂ w false T S then (1 : ℚ) else 0)
  refine (Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun T => ?_).symm
  have h1 : leeEdgeMap D k₁ v T = ∑ x : Gen D.Circle, (sigmaChains ℚ D).symm (v + v') x *
      (if x.1 k₂ = true ∧ x.1 k₁ = false ∧ x.1 k₃ = false ∧
        (EnhancedState.equivSigma D T).1 k₁ = true
      then ((leeCircleIncidence D x (EnhancedState.equivSigma D T)).natAbs : ℚ) else 0) := by
    refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x => ?_
    show v x * (edgeIncidence leeMulCoeff leeComulCoeff D k₁ x T : ℚ) = (v x + v' x) *
      (if x.state k₂ = true ∧ x.state k₁ = false ∧ x.state k₃ = false ∧ T.state k₁ = true
        then ((leeCircleIncidence D (EnhancedState.equivSigma D x)
          (EnhancedState.equivSigma D T)).natAbs : ℚ) else 0)
    by_cases h0 : v x = 0
    · by_cases h2 : v' x = 0
      · rw [h0, h2, zero_mul, zero_add, zero_mul]
      · rw [h0, zero_mul, if_neg fun h => Bool.false_ne_true (h.2.2.1.symm.trans (hv' x h2)),
          mul_zero]
    · obtain ⟨h3, h4, h5⟩ := hv x h0
      have h2 : v' x = 0 := by_contra fun h2 => Bool.false_ne_true (h3.symm.trans (hv' x h2))
      rw [h2, add_zero]
      by_cases hT1 : T.state k₁ = true
      · rw [if_pos ⟨h5, h4, h3, hT1⟩, ← natAbs_eq hD h4 hT1, Int.cast_natCast]
      · have h6 : edgeIncidence leeMulCoeff leeComulCoeff D k₁ x T = 0 := by
          by_contra h
          exact hT1 (by rw [(edgeIncidence_ne_zero h).2, update_self])
        rw [if_neg fun h => hT1 h.2.2.2, h6, Int.cast_zero]
  rw [h1]
  by_cases h0 : ∑ x : Gen D.Circle, (sigmaChains ℚ D).symm (v + v') x *
      (if x.1 k₂ = true ∧ x.1 k₁ = false ∧ x.1 k₃ = false ∧
        (EnhancedState.equivSigma D T).1 k₁ = true
      then ((leeCircleIncidence D x (EnhancedState.equivSigma D T)).natAbs : ℚ) else 0) = 0
  · rw [h0, zero_mul, zero_mul]
  · obtain ⟨t1, t2, t3⟩ := tgtState_of_sum_ne_zero hT (isCubeIncidence D) _ _ h0
    have hiff : IsSplitOff D k₂ w false T S ↔ (EnhancedState.equivSigma D T).1 k₂ = true ∧
        (EnhancedState.equivSigma D S).1 = update (EnhancedState.equivSigma D T).1 k₂ false ∧
        SmallLift D.circleOf W false (EnhancedState.equivSigma D T)
          (EnhancedState.equivSigma D S) :=
      isSplitOff_iff_smallLift hw hT.pq₂
        (hT.small _ (by rw [update_of_ne hT.ne₁₂]; exact t1) (update_self _ _ _)
          (by rw [update_of_ne hT.ne₂₃.symm]; exact t3))
    congr 1
    by_cases hs : IsSplitOff D k₂ w false T S
    · rw [if_pos hs, if_pos (hiff.1 hs)]
    · rw [if_neg hs, if_neg fun h => hs (hiff.2 h)]

end Triangle

section Pair

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {r : D.Crossing → ZMod 4}
  {e₀ : (Src D.Circle b a c false ⊕ Tgt D.Circle b a c false) ⊕
    (Src D.Circle b a c false ⊕ Tgt D.Circle b a c false) ⊕ Rest D.Circle b a c false ≃
      Gen D.Circle}
  {e₁ : (Src D'.Circle (e b) (e a) (e c) false ⊕ Tgt D'.Circle (e b) (e a) (e c) false) ⊕
    (Src D'.Circle (e b) (e a) (e c) false ⊕ Tgt D'.Circle (e b) (e a) (e c) false) ⊕
      Rest D'.Circle (e b) (e a) (e c) false ≃ Gen D'.Circle}
  {β : {S : EnhancedState D // RestState b a c false S.state} ≃
    {S' : EnhancedState D' // RestState (e b) (e a) (e c) false S'.state}}

open Classical in
/-- **What the cancellations leave of Lee's differentials on the two sides of a third move is
identified** by the bijection of the remaining enhanced states. -/
theorem transport_comm (hL : IsLeePosition D D' a b c x y z e r)
    (hM : IsTriangleMatching D.circleOf b a c false (innerEdges D x y z) e₀)
    (hM₁ : IsTriangleMatching D'.circleOf (e b) (e a) (e c) false
      (innerEdges D' (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
        (dartEquiv e r (D.opp z))) e₁)
    (hβ : ∀ (w : Gen D.Circle) (hw : RestState b a c false w.1) (x' : Gen (pullCirc e D'.Circle)),
      Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) hL.loops.symm) D.circleOf
        (pullCircle e D'.circleOf) b a c false w x' →
      (β ⟨(EnhancedState.equivSigma D).symm w, hw⟩).1 =
        (EnhancedState.equivSigma D').symm (push e D'.Circle x'))
    (v : EnhancedState D → ℚ) :
    transport ℚ β (pW ((sigmaChains ℚ D).conj (restr ℚ (IsSource e₀)))
        ((sigmaChains ℚ D).conj (restr ℚ (IsTarget e₀)))
        (leeDifferential D (incl (leeDifferential D)
          ((sigmaChains ℚ D).conj (restr ℚ (IsSource e₀)))
          ((sigmaChains ℚ D).conj (restr ℚ (IsTarget e₀)))
          ((sigmaChains ℚ D).conj (matchInv e₀ fun k =>
            (matchSign (Λ := ℤ) CubeCommutes.edgeSign b a c false k : ℚ))) v))) =
      pW ((sigmaChains ℚ D').conj (restr ℚ (IsSource e₁)))
        ((sigmaChains ℚ D').conj (restr ℚ (IsTarget e₁)))
        (leeDifferential D' (incl (leeDifferential D')
          ((sigmaChains ℚ D').conj (restr ℚ (IsSource e₁)))
          ((sigmaChains ℚ D').conj (restr ℚ (IsTarget e₁)))
          ((sigmaChains ℚ D').conj (matchInv e₁ fun k =>
            (matchSign (Λ := ℤ) CubeCommutes.edgeSign (e b) (e a) (e c) false k : ℚ)))
          (transport ℚ β v))) := by
  have hP := hL.isTrianglePair
  obtain ⟨e₀', hM'⟩ := hP.tri'.exists_matching
  have hI' := isCubeIncidence_pull e (isCubeIncidence D')
  have hd' : ∀ (f : Gen (pullCirc e D'.Circle) → ℚ) (y : Gen (pullCirc e D'.Circle)),
      (pullChains ℚ e).symm.conj (leeDifferential D') f y = ∑ x, f x *
        (leeCircleIncidence D' (push e D'.Circle x) (push e D'.Circle y) : ℚ) := fun f y => by
    refine (sigmaChains_symm_conj hL.planar' (fun g => f ((push e D'.Circle).symm g))
      (push e D'.Circle y)).trans (Fintype.sum_equiv (push e D'.Circle).symm _ _ fun g => ?_)
    rw [Equiv.apply_symm_apply]
  have hdd' : ∀ f : Gen (pullCirc e D'.Circle) → ℚ, (pullChains ℚ e).symm.conj (leeDifferential D')
      ((pullChains ℚ e).symm.conj (leeDifferential D') f) = 0 := fun f => by
    have h := LinearMap.congr_fun (leeDifferential_comp_leeDifferential D') (pullChains ℚ e f)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, h, map_zero]
  have hcp := (hM'.isCancellation (R := ℚ) hP.tri' hI' isUnital
    (fun s k => CubeRelabel.edgeSign_mul_self _ _) hd' hdd').conj (pullChains ℚ e)
  rw [pullChains_conj_symm_conj] at hcp
  have hA : (pullChains ℚ e).conj (restr ℚ (IsSource e₀')) =
      (sigmaChains ℚ D').conj (restr ℚ (IsSource e₁)) := by
    refine LinearMap.ext fun f => funext fun S => ?_
    rw [pullChains_conj_restr_apply, sigmaChains_conj_restr_apply,
      isSource_push_iff e hL.isTriangleCube' hM' hM₁, Equiv.apply_symm_apply]
  have hB : (pullChains ℚ e).conj (restr ℚ (IsTarget e₀')) =
      (sigmaChains ℚ D').conj (restr ℚ (IsTarget e₁)) := by
    refine LinearMap.ext fun f => funext fun S => ?_
    rw [pullChains_conj_restr_apply, sigmaChains_conj_restr_apply,
      isTarget_push_iff e hL.isTriangleCube' hM' hM₁, Equiv.apply_symm_apply]
  rw [hA, hB] at hcp
  have hΨ := hcp.ψ_unique (isCancellation hM₁ hL.planar' hL.isTriangleCube')
  have key := hP.conj_pW_d_incl_comm (R := ℚ) (by decide) (by decide) isUnital
    isSignSystem_edgeSign (fun s k => congrFun (congrFun hL.sign_eq s) k) (isCubeIncidence D) hI'
    hM hM' (fun s _ => hL.triGauge_eq_one s) (sigmaChains_symm_conj hL.planar) hd'
    (sigmaChains ℚ D) (pullChains ℚ e) (transport ℚ β)
    (fun u x' hx => by
      rw [pullChains_symm_apply]
      exact transport_apply_of_not β u fun h => hx ((restState_push_iff e x').2 h))
    (fun u w x' hw hp => by
      rw [pullChains_symm_apply, ← hβ w hw x' hp, transport_apply_coe]
      rfl) v
  rw [sigmaChains_conj_symm_conj, pullChains_conj_symm_conj, hA, hB, hΨ] at key
  exact key

end Pair

section Labels

variable {D : PD} {k₁ k₂ k₃ : D.Crossing} {W : Set D.Edge}
  {e : (Src D.Circle k₁ k₂ k₃ false ⊕ Tgt D.Circle k₁ k₂ k₃ false) ⊕
      (Src D.Circle k₁ k₂ k₃ false ⊕ Tgt D.Circle k₁ k₂ k₃ false) ⊕
        Rest D.Circle k₁ k₂ k₃ false ≃ Gen D.Circle}

/-- A property of generators that is kept by the change of a label commutes with the restriction of
chains to the generators with the property. -/
theorem leeFlip_restr {P : Gen D.Circle → Prop} [DecidablePred P] {i : D.Edge}
    (hP : ∀ g, P g → P (CubeDegree.flip D.circleOf i g)) (f : EnhancedState D → ℚ) :
    leeFlip i ((sigmaChains ℚ D).conj (restr ℚ P) f) =
      (sigmaChains ℚ D).conj (restr ℚ P) (leeFlip i f) := by
  funext S
  rw [leeFlip_apply, sigmaChains_conj_restr_apply, sigmaChains_conj_restr_apply, leeFlip_apply]
  refine if_congr ⟨fun h => ?_, fun h => hP _ h⟩ rfl rfl
  have h1 := hP _ h
  rwa [show EnhancedState.equivSigma D (S.flip i) =
    CubeDegree.flip D.circleOf i (EnhancedState.equivSigma D S) from rfl,
    CubeDegree.flip_flip] at h1

open Classical in
/-- **Changes of labels respect the reduced chains**, for the circles through the arcs off the small
circle. -/
theorem leeFlip_incl (hM : IsTriangleMatching D.circleOf k₁ k₂ k₃ false W e) (hD : D.IsPlanar)
    (hT : IsTriangleCube D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2)) k₁ k₂ k₃
      false W) {i : D.Edge} (hi : i ∉ W) (v : EnhancedState D → ℚ) :
    leeFlip i (incl (leeDifferential D) ((sigmaChains ℚ D).conj (restr ℚ (IsSource e)))
      ((sigmaChains ℚ D).conj (restr ℚ (IsTarget e)))
      ((sigmaChains ℚ D).conj (matchInv e fun k =>
        (matchSign (Λ := ℤ) CubeCommutes.edgeSign k₁ k₂ k₃ false k : ℚ))) v) =
      incl (leeDifferential D) ((sigmaChains ℚ D).conj (restr ℚ (IsSource e)))
        ((sigmaChains ℚ D).conj (restr ℚ (IsTarget e)))
        ((sigmaChains ℚ D).conj (matchInv e fun k =>
          (matchSign (Λ := ℤ) CubeCommutes.edgeSign k₁ k₂ k₃ false k : ℚ))) (leeFlip i v) :=
  map_incl (isCancellation hM hD hT)
    (fun v => LinearMap.congr_fun (leeFlip_comp_leeDifferential hD i) v)
    (leeFlip_restr (by rintro _ ⟨k, rfl⟩; exact ⟨_, (hM.flip_src hT hi k).symm⟩))
    (leeFlip_restr (by rintro _ ⟨k, rfl⟩; exact ⟨_, (hM.flip_tgt hT hi k).symm⟩)) v

end Labels

section Equiv

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {r : D.Crossing → ZMod 4}
  {β : {S : EnhancedState D // RestState b a c false S.state} ≃
    {S' : EnhancedState D' // RestState (e b) (e a) (e c) false S'.state}}

/-- The identification of the remaining chains respects the changes of the labels of the circles
through corresponding arcs off the triangles. -/
theorem transport_leeFlip (hL : IsLeePosition D D' a b c x y z e r)
    (hβ₁ : ∀ S, ∃ X : Gen (pullCirc e D'.Circle),
      Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) hL.loops.symm) D.circleOf
        (pullCircle e D'.circleOf) b a c false (EnhancedState.equivSigma D S.1) X ∧
        (β S).1 = (EnhancedState.equivSigma D').symm (push e D'.Circle X))
    (hβ₂ : ∀ (w : Gen D.Circle) (hw : RestState b a c false w.1) (X : Gen (pullCirc e D'.Circle)),
      Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) hL.loops.symm) D.circleOf
        (pullCircle e D'.circleOf) b a c false w X →
      (β ⟨(EnhancedState.equivSigma D).symm w, hw⟩).1 =
        (EnhancedState.equivSigma D').symm (push e D'.Circle X))
    (i : Outer D x y z) (v : EnhancedState D → ℚ) :
    transport ℚ β (leeFlip (outerEdge D x y z i) v) =
      leeFlip (flipOuterEdge (dartEquiv e r) hL.loops.symm i) (transport ℚ β v) := by
  funext S'
  by_cases h : RestState (e b) (e a) (e c) false S'.state
  · obtain ⟨w, rfl⟩ : ∃ w, (β w).1 = S' := ⟨β.symm ⟨S', h⟩, by rw [Equiv.apply_symm_apply]⟩
    obtain ⟨X, hX, hXe⟩ := hβ₁ w
    have h1 : (β w).1.flip (flipOuterEdge (dartEquiv e r) hL.loops.symm i) =
        (β ⟨w.1.flip (outerEdge D x y z i), w.2⟩).1 := by
      rw [hXe]
      exact (hβ₂ (CubeDegree.flip D.circleOf (outerEdge D x y z i) (EnhancedState.equivSigma D w.1))
        w.2 _ ⟨hX.1.flip i, hX.2⟩).symm
    rw [transport_apply_coe, leeFlip_apply, leeFlip_apply, h1, transport_apply_coe]
  · rw [transport_apply_of_not β _ h, leeFlip_apply]
    exact (transport_apply_of_not (g' := S'.flip _) β v h).symm

end Equiv

section Move

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {r : D.Crossing → ZMod 4}

/-- The chain `v + β' v + w`, where `β'` is the map of the edges of Lee's cube at the crossing `b`
followed by the map that changes the crossing `a` to its 0-smoothing and labels the circle through
the dart `x`, which is split off, by `v₊`. -/
def reduced (D : PD) (a b : D.Crossing) (x : D.Dart) (v w : EnhancedState D → ℚ) :
    EnhancedState D → ℚ :=
  v + splitOff ℚ D a x false (leeEdgeMap D b v) + w

/-- Every component has an arc off the sides of the triangle. -/
theorem exists_outerEdge (hT : IsTriangle D x y z) (C : D.Component) :
    ∃ i : Outer D x y z, D.edgeComponent (outerEdge D x y z i) = C := by
  rcases C with q | l
  · induction q using Quotient.ind with
    | _ d =>
      by_cases hd : IsInner x y z d
      · exact ⟨Sum.inl ⟨D.opp d, not_isInner_opp hT hd⟩, D.componentOf_opp d⟩
      · exact ⟨Sum.inl ⟨d, hd⟩, rfl⟩
  · exact ⟨Sum.inr l, rfl⟩

/-- **What the isomorphism does to the canonical classes.**  An isomorphism of Lee homologies that
intertwines the changes of labels at the arcs off the triangle sends every canonical class to a
nonzero multiple of a canonical class, and the canonical classes of an orientation are the images,
up to nonzero factors, of canonical classes of the corresponding orientation. -/
theorem canonical_of_intertwines (hL : IsLeePosition D D' a b c x y z e r)
    (Ψ : LeeHomology D ≃ₗ[ℚ] LeeHomology D')
    (hΨ : ∀ (i : Outer D x y z) (q : LeeHomology D),
      Ψ (leeFlipH hL.planar (outerEdge D x y z i) q) =
        leeFlipH hL.planar' (flipOuterEdge (dartEquiv e r) hL.loops.symm i) (Ψ q)) :
    (∀ s : {s : EnhancedState D // s.IsAlternating},
      ∃ (s' : {s' : EnhancedState D' // s'.IsAlternating}) (k : ℚ), k ≠ 0 ∧
        Ψ (leeCanonical hL.planar s) = k • leeCanonical hL.planar' s') ∧
    ∀ (o : D.Orientation) (o' : D'.Orientation), (∀ d, o'.out (dartEquiv e r d) = o.out d) →
      ∀ s' : {s' : EnhancedState D' // s'.IsAlternating}, s'.1.state = D'.orientedState o' →
        ∃ (s : {s : EnhancedState D // s.IsAlternating}) (k : ℚ),
          s.1.state = D.orientedState o ∧ k ≠ 0 ∧
            Ψ (leeCanonical hL.planar s) = k • leeCanonical hL.planar' s' := by
  classical
  obtain ⟨γ, -, hγ⟩ := exists_isMonomialAlong_of_intertwines hL.planar hL.planar' Ψ
    (fun j => if h : ∃ i, outerEdge D x y z i = j then
      flipOuterEdge (dartEquiv e r) hL.loops.symm h.choose else D'.edgeOf (dartEquiv e r x))
    (Set.range (outerEdge D x y z))
    (by
      rintro _ ⟨i, rfl⟩ q
      have h : ∃ j, outerEdge D x y z j = outerEdge D x y z i := ⟨i, rfl⟩
      have h1 := hΨ h.choose q
      rw [h.choose_spec] at h1
      simpa only [dif_pos h] using h1)
    (fun C => (exists_outerEdge hL.isTriangle C).elim fun i hi => ⟨_, ⟨i, rfl⟩, hi⟩)
  refine ⟨fun s => ?_, fun o o' ho s' hs' => ?_⟩
  · obtain ⟨β, hβ, -⟩ := hγ
    exact ⟨β s, hβ s⟩
  · obtain ⟨s, k, hk, h1⟩ := hγ.exists_preimage s'
    refine ⟨s, k, s.2.state_eq_orientedState_of_triangle s'.2 hL.isTriangle
      hL.isFlipVia.rot ho hs' fun d hd => ?_, hk, h1⟩
    refine colour_eq_of_intertwines hL.planar hL.planar' Ψ.toLinearMap (hΨ (Sum.inl ⟨d, hd⟩)) ?_
    rw [LinearEquiv.coe_coe, h1, map_smul, leeCoordEquiv_leeCanonical, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one]
    exact hk

/-- **The isomorphism of Lee homology at a third move.**  Let the diagrams `D` and `D'` differ by a
third Reidemeister move at their last three crossings, `a`, `b`, `c` in `D`.  Every class of Lee
homology of `D` contains a cycle `v + β' v + w`, with `v` over the states `(1, 0, 0)` and `w` over
the states with the 1-smoothing at `c`, and some isomorphism of the Lee homologies of `D` and `D'`
sends the class of every such cycle to the class of `v + β' v + w` in `D'`; here `v` and `w` become
chains of `D'` by the map `J`, which carries an enhanced state to the one that agrees with it
outside the triangle.  The isomorphism sends every canonical class to a nonzero multiple of a
canonical class, and every canonical class of an orientation of `D'` is up to a nonzero factor the
image of a canonical class of the corresponding orientation of `D`. -/
theorem exists_linearEquiv (hL : IsLeePosition D D' a b c x y z e r) :
    ∃ (J : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D' → ℚ))
      (Ψ : LeeHomology D ≃ₗ[ℚ] LeeHomology D'),
      (∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
        ∃ S' : EnhancedState D', J (Pi.single S 1) = Pi.single S' 1 ∧
          (∀ k, S'.state (e k) =
            S.state (if S.state c = true then Equiv.swap a b k else k : Fin D.numCrossings)) ∧
          (∀ u : D.Dart, u ≠ x → u ≠ y → u ≠ z → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ z →
            S'.labelAt (Sum.inl (dartEquiv e r (D.trianglePerm x y z u))) =
              S.labelAt (Sum.inl u)) ∧
          ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
            S'.labelAt (Sum.inr l') = S.labelAt (Sum.inr l)) ∧
      (∀ q : LeeHomology D, ∃ (v w : EnhancedState D → ℚ) (h : reduced D a b x v w ∈ leeCycles D),
        (∀ S, v S ≠ 0 → S.state c = false ∧ S.state b = false ∧ S.state a = true) ∧
        (∀ S, w S ≠ 0 → S.state c = true) ∧ Submodule.Quotient.mk ⟨_, h⟩ = q) ∧
      (∀ (v w : EnhancedState D → ℚ) (h : reduced D a b x v w ∈ leeCycles D),
        (∀ S, v S ≠ 0 → S.state c = false ∧ S.state b = false ∧ S.state a = true) →
        (∀ S, w S ≠ 0 → S.state c = true) →
        ∃ h' : reduced D' (e a) (e b) (dartEquiv e r (D.opp x)) (J v) (J w) ∈ leeCycles D',
          Ψ (Submodule.Quotient.mk ⟨_, h⟩) = Submodule.Quotient.mk ⟨_, h'⟩) ∧
      (∀ s : {s : EnhancedState D // s.IsAlternating},
        ∃ (s' : {s' : EnhancedState D' // s'.IsAlternating}) (k : ℚ), k ≠ 0 ∧
          Ψ (leeCanonical hL.planar s) = k • leeCanonical hL.planar' s') ∧
      ∀ (o : D.Orientation) (o' : D'.Orientation), (∀ d, o'.out (dartEquiv e r d) = o.out d) →
        ∀ s' : {s' : EnhancedState D' // s'.IsAlternating}, s'.1.state = D'.orientedState o' →
          ∃ (s : {s : EnhancedState D // s.IsAlternating}) (k : ℚ),
            s.1.state = D.orientedState o ∧ k ≠ 0 ∧
              Ψ (leeCanonical hL.planar s) = k • leeCanonical hL.planar' s' := by
  classical
  obtain ⟨β, hβs, hβd, hβ₁, hβ₂⟩ := hL.exists_partnerEquiv
  have hT := hL.isTrianglePair.tri
  have hT' := hL.isTriangleCube'
  obtain ⟨e₀, hM⟩ := hT.exists_matching
  obtain ⟨e₁, hM₁⟩ := hT'.exists_matching
  have hc := isCancellation hM hL.planar hT
  have hc' := isCancellation hM₁ hL.planar' hT'
  have hstate : ∀ w, (β w).1.state (e c) = w.1.state c := fun w => by
    rw [hβs, Equiv.swap_apply_of_ne_of_ne hL.ne_ac.symm hL.ne_bc.symm, ite_self]
  obtain ⟨Ψ, hΨ⟩ := exists_homologyEquiv hc hc' (transport ℚ β)
    (fun v => by
      funext S'
      by_cases h : RestState (e b) (e a) (e c) false S'.state
      · obtain ⟨w, rfl⟩ : ∃ w, (β w).1 = S' := ⟨β.symm ⟨S', h⟩, by rw [Equiv.apply_symm_apply]⟩
        rw [transport_apply_coe, transport_apply_coe, pW_sigmaChains_apply hM, if_pos w.2]
      · rw [transport_apply_of_not β _ h, transport_apply_of_not β _ h])
    (fun v => by
      funext S'
      rw [pW_sigmaChains_apply hM₁]
      by_cases h : RestState (e b) (e a) (e c) false S'.state
      · rw [if_pos h]
      · rw [if_neg h, transport_apply_of_not β _ h])
    (fun v hv h0 => by
      rw [← transport_symm_transport (R := ℚ) β (f := v) fun S hS => ?_, h0, map_zero]
      by_contra hn
      exact hS (by rw [← hv, pW_sigmaChains_apply hM, if_neg hn]))
    (fun w hw => ⟨transport ℚ β.symm w, transport_symm_transport β.symm fun S hS => by
      by_contra hn
      exact hS (by rw [← hw, pW_sigmaChains_apply hM₁, if_neg hn])⟩)
    (transport_comm hL hM hM₁ hβ₂)
  have hJ₀ : ∀ v : EnhancedState D → ℚ,
      (∀ S, v S ≠ 0 → S.state c = false ∧ S.state b = false ∧ S.state a = true) → ∀ S',
        transport ℚ β v S' ≠ 0 →
          S'.state (e c) = false ∧ S'.state (e b) = false ∧ S'.state (e a) = true :=
    fun v hv S' h => by
      obtain ⟨w, rfl, hw⟩ := exists_of_transport_ne_zero β h
      obtain ⟨h1, h2, h3⟩ := hv _ hw
      have h4 : ¬ w.1.state c = true := by rw [h1]; exact Bool.false_ne_true
      rw [hβs, hβs, hβs, if_neg h4, if_neg h4, if_neg h4]
      exact ⟨h1, h2, h3⟩
  have hJ₁ : ∀ v : EnhancedState D → ℚ, (∀ S, v S ≠ 0 → S.state c = true) → ∀ S',
      transport ℚ β v S' ≠ 0 → S'.state (e c) = true := fun v hv S' h => by
    obtain ⟨w, rfl, hw⟩ := exists_of_transport_ne_zero β h
    exact (hstate w).trans (hv _ hw)
  have hred := fun v w hv hw => incl_add hM hL.planar hT (Or.inl hL.succ) hL.edgeOf_mem (v := v)
    (v' := w) hv hw
  have hred' := fun v w hv hw => incl_add hM₁ hL.planar' hT' (Or.inr hL.succ') hL.edgeOf_mem'
    (v := v) (v' := w) hv hw
  refine ⟨transport ℚ β, Ψ, fun S hS' => ?_, fun q => ?_, fun v w h hv hw => ?_,
    canonical_of_intertwines hL Ψ fun i q => ?_⟩
  · have hS : RestState b a c false S.state :=
      hS'.imp (fun h hf => Bool.noConfusion (h.symm.trans hf)) fun h => ⟨h.2, h.1⟩
    obtain ⟨X, hX, hXe⟩ := hβ₁ ⟨S, hS⟩
    refine ⟨(β ⟨S, hS⟩).1, transport_single β ⟨S, hS⟩, hβs ⟨S, hS⟩,
      fun u h1 h2 h3 h4 h5 h6 => ?_, fun l l' hl => ?_⟩
    · rw [hXe]
      exact hL.labelAt_inl_of_partner hX h1 h2 h3 h4 h5 h6
    · rw [hXe]
      exact hL.labelAt_inr_of_partner hX l l' hl
  · obtain ⟨u, hu, rfl⟩ := exists_mk_incl hc q
    let v : EnhancedState D → ℚ := fun S =>
      if S.state c = false ∧ S.state b = false ∧ S.state a = true then u S else 0
    let w : EnhancedState D → ℚ := fun S => if S.state c = true then u S else 0
    have hv : ∀ S, v S ≠ 0 → S.state c = false ∧ S.state b = false ∧ S.state a = true :=
      fun S hS => by_contra fun h => hS (if_neg h)
    have hw : ∀ S, w S ≠ 0 → S.state c = true := fun S hS => by_contra fun h => hS (if_neg h)
    have h0 := hc.incl_pW u
    have h1 : pW ((sigmaChains ℚ D).conj (restr ℚ (IsSource e₀)))
        ((sigmaChains ℚ D).conj (restr ℚ (IsTarget e₀))) u = v + w := by
      funext S
      rw [pW_sigmaChains_apply hM, Pi.add_apply]
      rcases Bool.eq_false_or_eq_true (S.state c) with h | h <;> simp [v, w, RestState, h]
    rw [h1, hred v w hv hw] at h0
    have h2 := hu
    rw [← h0] at h2
    exact ⟨v, w, h2, hv, hw, congrArg Submodule.Quotient.mk (Subtype.ext h0)⟩
  · obtain ⟨h1, h2⟩ := hΨ (v + w) (by rw [hred v w hv hw]; exact h)
    have h3 := hred' (transport ℚ β v) (transport ℚ β w) (hJ₀ v hv) (hJ₁ w hw)
    rw [← map_add] at h3
    have h4 := h1
    rw [h3] at h4
    exact ⟨h4, (congrArg Ψ (congrArg Submodule.Quotient.mk
      (Subtype.ext (hred v w hv hw).symm))).trans
        (h2.trans (congrArg Submodule.Quotient.mk (Subtype.ext h3)))⟩
  · obtain ⟨u, hu, rfl⟩ := exists_mk_incl hc q
    obtain ⟨hu', h1⟩ := hΨ u hu
    have h2 := leeFlip_incl hM hL.planar hT (hL.isTrianglePair.notMem i) u
    have h3 := leeFlip_incl hM₁ hL.planar' hT' (hL.isTrianglePair.notMem' i) (transport ℚ β u)
    rw [← transport_leeFlip hL hβ₁ hβ₂] at h3
    obtain ⟨h4, h5⟩ := hΨ (leeFlip (outerEdge D x y z i) u)
      (h2 ▸ FilteredComplex.map_mem_ker (leeFlip_comp_leeDifferential hL.planar _) ⟨_, hu⟩)
    rw [h1]
    exact (congrArg Ψ (congrArg Submodule.Quotient.mk (Subtype.ext h2))).trans
      (h5.trans (congrArg Submodule.Quotient.mk (Subtype.ext h3.symm)))

end Move

end Checks.LeeThirdMove
