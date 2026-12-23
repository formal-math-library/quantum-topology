/-
Surgery presentations of closed pieces with an integral class positive on all meridians.
-/
import Canon.Bridge.Proofs.Kirby.NonzeroMeridians
import Canon.Lemmas.Kirby.BraidExterior.Closure
import Canon.Lemmas.Kirby.CableSpace.Orientation
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSurgeryPath

/-!
# Surgery presentations of pieces without ends

A closed connected oriented three-manifold with a non-zero integral class is integral surgery on
an oriented link in the 3-sphere such that the class is positive on every meridian.  With
decorations found backwards, the complement of the link, its tori parametrised anew, is then
filled to the manifold by a chain on whose cores the class is negative, and the class pulled back
is admissible.

The parallels of the tube of the surgery die in the manifold, so the class with the values `a i`
on the meridians vanishes on them.  In the tube twisted once its values on the parallels are the
`a i`; the cable of `a i` copies of the components in that tube has the exterior of a closed
braid, and the complement of the link with that tube is the same piece in other coordinates of
the end tori (`SeibergWitten.TorsionSide.linkPiece_twist`).

## Main results

* `SeibergWitten.TorsionSide.exists_surgeryMap_meridians_pos`: the presentation.
* `SeibergWitten.TorsionSide.sum_linkingMatrix_twist_mul_eq`: the parallels of the twisted tube.
* `SeibergWitten.TorsionSide.exists_surgeryPresentation`: with the twisted tube and its cable.
* `SeibergWitten.TorsionSide.exists_fillPath_meridians_pos`: the chain of fillings.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Metric Set SingularHomology Knot

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ConnectedSpace M]

/-- **Surgery presentations with meridians of positive class.** -/
theorem exists_surgeryMap_meridians_pos (o : Manifold.Orientation (𝓡 3) M)
    {c : (closedPiece o).H →+ ℤ} (hc : c ≠ 0) :
    ∃ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (T : Tube L)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (μ : Fin (n + 1) → C(Circle, M)),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g ∧
        (∀ i (z : Circle), μ i z = g (T i (0, (z : ℂ)))) ∧
        ∀ i, 0 < c ((closedPiece o).classMap
          (integralH1.map (μ i) integralH1.circleGenerator)) := by
  have hα : c.comp (closedPiece o).classMap ≠ 0 := fun h => hc <| AddMonoidHom.ext fun x => by
    obtain ⟨y, rfl⟩ := (closedPiece o).surjective_classMap x
    exact DFunLike.congr_fun h y
  obtain ⟨n, L, T, g, hg, hval⟩ := Kirby.exists_isSurgeryMap_meridians_ne_zero o hα
  choose ν hν hne using hval
  let val : Fin (n + 1) → ℤ := fun i =>
    c ((closedPiece o).classMap (integralH1.map (ν i) integralH1.circleGenerator))
  classical
  let ε : Fin (n + 1) → Bool := fun i => decide (val i < 0)
  refine ⟨n, L.reorient ε, _, g,
    fun i => bif ε i then (ν i).comp (Circle.zpowMap (-1)) else ν i, hg.reorient ε,
    fun i z => ?_, fun i => ?_⟩
  · show (bif ε i then (ν i).comp (Circle.zpowMap (-1)) else ν i) z =
      g (T i (Tube.flipCLE (ε i) (0, (z : ℂ))))
    cases ε i
    · rw [Tube.flipCLE_false, cond_false]
      exact hν i z
    · rw [Tube.flipCLE_true, cond_true, neg_zero, ← Circle.coe_inv_eq_conj, ← zpow_neg_one]
      exact hν i _
  · rcases lt_or_gt_of_ne (hne i) with hi | hi
    · simp only [show ε i = true from decide_eq_true hi, cond_true]
      rw [integralH1.map_comp_apply, integralH1.map_zpowMap_circleGenerator, neg_one_zsmul,
        map_neg]
      exact lt_of_lt_of_eq (neg_pos.2 hi)
        ((map_neg c _).symm.trans (congrArg c (map_neg (closedPiece o).classMap _).symm))
    · simp only [show ε i = false from decide_eq_false hi.not_gt, cond_false]
      exact hi

/-- **The parallels of the tube twisted once** of a surgery map: a class has on each the value it
has on the meridian, as it vanishes on the parallels of the tube of the surgery. -/
theorem sum_linkingMatrix_twist_mul_eq (o : Manifold.Orientation (𝓡 3) M) {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g)
    (μ : Fin n → C(Circle, M)) (hμ : ∀ i (z : Circle), μ i z = g (T i (0, (z : ℂ))))
    (c : (closedPiece o).H →+ ℤ) :
    (T.twist fun _ => 1).PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, ∑ j, L.linkingMatrix
        (fun l => ((T.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j *
          c ((closedPiece o).classMap (integralH1.map (μ j) integralH1.circleGenerator)) =
        c ((closedPiece o).classMap (integralH1.map (μ i) integralH1.circleGenerator)) := by
  let v : Fin n → ℤ := fun i =>
    c ((closedPiece o).classMap (integralH1.map (μ i) integralH1.circleGenerator))
  -- the parallels die in the manifold
  set F : Fin n → ℤ := fun i => (T.corePair i).sphereLinkingNumber 0 1
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let f : Additive (FundamentalGroup M x₀) →+ ℤ := (c.comp (closedPiece o).classMap).comp
    (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x₀)
  have hrow : ∀ i, ∑ j, L.linkingMatrix F i j * v j = 0 := fun i => by
    refine hg.sum_linkingMatrix_zsmul_eq_zero ((singularCohomologyOneEquivHom ℤ M ℤ x₀).symm f) v
      (fun j γ hγ => ?_) i
    obtain rfl : γ = μ j := ContinuousMap.ext fun z => (hγ z).trans (hμ j z).symm
    obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop x₀ (μ j)
    rw [Manifold3.evalLoop_circleLoop_eq_of_representsLoop _ hu, LinearEquiv.apply_symm_apply]
    exact congrArg (fun x => c ((closedPiece o).classMap x))
      (integralH1.map_circleGenerator_eq_loopClass hu).symm
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) := hg.2.1
  have hN : (T.twist fun _ => 1).PreservesOrientation (Manifold.sphereOrientation 3) :=
    (Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair _).2 fun i => by
      rw [Tube.meridianPair_twist]
      exact (Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair T).1 hT i
  refine ⟨hN, fun i => ?_⟩
  show ∑ j, L.linkingMatrix _ i j * v j = v i
  have hsplit : ∀ j, L.linkingMatrix
      (fun l => ((T.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j * v j =
      L.linkingMatrix F i j * v j + if i = j then v j else 0 := fun j => by
    simp only [Link.linkingMatrix, Matrix.of_apply,
      Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT]
    split_ifs
    · show ((T.corePair i).sphereLinkingNumber 0 1 + 1) * _ = _
      rw [add_one_mul]
    · rw [add_zero]
  rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, hrow i, zero_add,
    Finset.sum_ite_eq]
  simp

/-- **The presentation.**  A non-zero class of a closed connected oriented three-manifold has
positive values `a i` on the meridian circles of some surgery presentation; in the tube twisted
once they are also its values on the parallels, and the cable of `a i` copies of the components
has the exterior of a closed braid. -/
theorem exists_surgeryPresentation
    (o : Manifold.Orientation (𝓡 3) M) {c : (closedPiece o).H →+ ℤ} (hc : c ≠ 0) :
    ∃ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (T : Tube L)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (μ : Fin (n + 1) → C(Circle, M))
      (a : Fin (n + 1) → ℕ),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g ∧
      (∀ i (z : Circle), μ i z = g (T i (0, (z : ℂ)))) ∧ (∀ i, 1 ≤ a i) ∧
      (∀ i, c ((closedPiece o).classMap (integralH1.map (μ i) integralH1.circleGenerator)) =
        (a i : ℤ)) ∧
      (T.twist fun _ => 1).PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i, ∑ j, L.linkingMatrix
        (fun l => ((T.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) =
          (a i : ℤ)) ∧
      ∃ (k : ℕ) (β : Braid.BraidGroup k) (C : Braid.ClosureTube β),
        ((T.twist fun _ => 1).cableTube a).SameExterior C.tube := by
  obtain ⟨n, L, T, g, μ, hg, hμ, hpos⟩ := exists_surgeryMap_meridians_pos o hc
  let a : Fin (n + 1) → ℕ := fun i =>
    (c ((closedPiece o).classMap (integralH1.map (μ i) integralH1.circleGenerator))).natAbs
  have hca : ∀ i, c ((closedPiece o).classMap
      (integralH1.map (μ i) integralH1.circleGenerator)) = (a i : ℤ) := fun i =>
    (Int.natAbs_of_nonneg (hpos i).le).symm
  obtain ⟨hN, hl⟩ := sum_linkingMatrix_twist_mul_eq o hg μ hμ c
  refine ⟨n, L, T, g, μ, a, hg, hμ, fun i => Int.natAbs_pos.2 (hpos i).ne', hca, hN, fun i => ?_,
    Braid.exists_closureTube_sameExterior _ (hN.cableTube a)⟩
  simpa only [hca] using hl i

/-- **The chain of fillings of a presentation**: the complement of the link is filled to the
manifold along cores of negative class, and the class pulled back is admissible. -/
theorem exists_fillPath_meridians_pos (K : Comparison) (hK : K.Restricts)
    (o : Manifold.Orientation (𝓡 3) M) (b : K.Base (closedPiece o))
    {c : (closedPiece o).H →+ ℤ} (hc : c ≠ 0) :
    ∃ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (T : Tube L)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (μ : Fin (n + 1) → C(Circle, M))
      (φ : Fin (n + 1) → TorusDiffeomorph)
      (i₀ : C(((linkPiece T (Manifold.sphereOrientation 3)).reparam φ).carrier, M))
      (b₀ : K.Base ((linkPiece T (Manifold.sphereOrientation 3)).reparam φ))
      (p : FillPath (geometricSystem K) (K.piece _ b₀) (K.piece (closedPiece o) b)),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g ∧
        (∀ i (z : Circle), μ i z = g (T i (0, (z : ℂ)))) ∧ (∀ y, i₀ y = g y.1) ∧
        (∀ i, 0 < c ((closedPiece o).classMap
          (integralH1.map (μ i) integralH1.circleGenerator))) ∧
        p.incl = TorusManifold.mapH i₀ ∧
        p.cores = List.ofFn (fun i =>
          -(closedPiece o).classMap (integralH1.map (μ i) integralH1.circleGenerator)) ∧
        ((linkPiece T (Manifold.sphereOrientation 3)).reparam φ).IsAdmissible (c.comp p.incl) := by
  obtain ⟨n, L, T, g, μ, hg, hμ, hpos⟩ := exists_surgeryMap_meridians_pos o hc
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨φ, -, i₀, hi₀, b₀, p, hincl, hcores, hadm⟩ := exists_fillPath_surgery K hK hg b μ hμ
  exact ⟨n, L, T, g, μ, φ, i₀, b₀, p, hg, hμ, hi₀, hpos, hincl, hcores,
    hadm c fun i => (hpos i).ne'⟩

end SeibergWitten.TorsionSide

end
