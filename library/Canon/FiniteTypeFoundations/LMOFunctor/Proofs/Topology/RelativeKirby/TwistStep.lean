/-
Configurations along a unit circle step.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Components
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Normalise
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Normal forms along a unit circle step

Two configurations in good position about the twist of a unit circle step, with one placement of
the box and with tangles that differ by the twist, have normal forms that differ by a twist move.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsConfiguration.eqvGen_of_twist`
-/

open Set Filter Topology Function
open Canon (SphereThree SpatialFramedLink toSphereThree ofSphereThree fullTwist twistWall
  twistCylinder horizontalUnitCircle IsOrientationPreserving ManifoldOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a m k n : ℕ}

/-- The tangle with the closed components renumbered. -/
def renumber (S : FramedTangleB a n) (e : Fin k ≃ Fin n) : FramedTangleB a k where
  width := S.width
  height := S.height
  width_pos := S.width_pos
  height_pos := S.height_pos
  arc := S.arc
  circle j := S.circle (e j)
  arc_contDiff := S.arc_contDiff
  circle_contDiff j := S.circle_contDiff _
  circle_periodic j := S.circle_periodic _
  arc_deriv_ne_zero := S.arc_deriv_ne_zero
  circle_deriv_ne_zero j := S.circle_deriv_ne_zero _
  arc_injective := S.arc_injective
  circle_injective j j' t ht t' ht' h :=
    (S.circle_injective _ _ t ht t' ht' h).imp (fun h => e.injective h) _root_.id
  arc_ne_circle i j := S.arc_ne_circle i _
  arc_mem_openBox := S.arc_mem_openBox
  circle_mem_openBox j := S.circle_mem_openBox _
  arc_zero_mem := S.arc_zero_mem
  arc_one_mem := S.arc_one_mem
  arcFrame := S.arcFrame
  circleFrame j := S.circleFrame (e j)
  arcFrame_not_tangent := S.arcFrame_not_tangent
  arcFrame_zero := S.arcFrame_zero
  arcFrame_one := S.arcFrame_one
  arcFrame_contDiff := S.arcFrame_contDiff
  circleFrame_not_tangent j := S.circleFrame_not_tangent _
  circleFrame_periodic j := S.circleFrame_periodic _
  circleFrame_contDiff j := S.circleFrame_contDiff _

/-- A twist move read in any numbering of the components. -/
theorem eqvGen_of_twistPair {S : FramedTangleB a n} {S' : FramedTangleB a k}
    (e : Option (Fin k) ≃ Fin n) {ε : ℤ} {c : E → ℝ × ℝ × ℝ} {W : Set E} {K : SpatialFramedLink}
    {i₀ : Fin K.numComponents} (hε : ε = 1 ∨ ε = -1) (hW : IsOpen W) (hWc : twistCylinder ⊆ W)
    (hc : ContDiffOn ℝ ∞ c W) (hi : InjOn c W)
    (hb : MapsTo c W (TangleB.openBox S.width S.height))
    (hdet : ∀ x ∈ W, 0 < (fderiv ℝ (fun y => TangleB.toSpace (c y)) x).det)
    (hK : K.curve i₀ = Canon.HopfPair.horizontalCircle) (hn : K.framingNumber i₀ = ε)
    (hcircle : ∀ t, S.circle (e none) t = c (K.curve i₀ t) ∧
      S.circleFrame (e none) t = fderiv ℝ c (K.curve i₀ t) (K.framing i₀ t))
    (hw : S'.width = S.width) (hh : S'.height = S.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S.arc i t ∉ c '' twistWall ∧
      S'.arc i t = chartTwist c (-ε) (S.arc i t) ∧
      S'.arcFrame i t = fderiv ℝ (chartTwist c (-ε)) (S.arc i t) (S.arcFrame i t))
    (hrest : ∀ l t, S.circle (e (some l)) t ∉ c '' twistWall ∧
      S'.circle l t = chartTwist c (-ε) (S.circle (e (some l)) t) ∧
      S'.circleFrame l t = fderiv ℝ (chartTwist c (-ε)) (S.circle (e (some l)) t)
        (S.circleFrame (e (some l)) t)) :
    Relation.EqvGen TangleMove ⟨n, S⟩ ⟨k, S'⟩ := by
  let e' : Fin (k + 1) ≃ Fin n := finSuccEquivLast.trans e
  refine (Relation.EqvGen.rel _ _ (tangleMove_of_eq e'.symm (S' := renumber S e') rfl rfl
    (fun i t _ => ⟨rfl, rfl⟩) fun j t => by simp [renumber])).trans _ _ _
    (.rel _ _ (.twist ⟨Fin.last k, ε, c, W, K, i₀, hε, hW, hWc, hc, hi, hb, hdet, hK, hn,
      fun t => ?_, hw, hh, harc, fun l t => ?_⟩))
  · simpa [renumber, e'] using hcircle t
  · simpa [renumber, e'] using hrest l t

section Reading

variable {w h : ℝ} {A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {z : E}

/-- Reading is injective away from the point at infinity of the box. -/
theorem readBox_injective {x : E} (hz : A SphereThree.northPole ≠ toSphereThree z)
    (hx : A SphereThree.northPole ≠ toSphereThree x) (e : readBox A z = readBox A x) : z = x :=
  Canon.toSphereThree_injective ((readBox_spec hz).1.symm.trans
    ((congrArg (A ∘ boxSphere) e).trans (readBox_spec hx).1))

/-- Off the placed exterior the point at infinity of the box is not met. -/
theorem northPole_ne_of_notMem_placedExterior (hz : z ∉ placedExterior w h A) :
    A SphereThree.northPole ≠ toSphereThree z :=
  fun e => hz ⟨_, (isCompact_boxExterior w h).2, e⟩

/-- The reading of space keeps the orientation. -/
theorem det_fderiv_readBox_pos
    (hA : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) A)
    (hz : A SphereThree.northPole ≠ toSphereThree z) :
    0 < (fderiv ℝ (fun y => TangleB.toSpace (readBox A y)) z).det := by
  rw [show (fun y => TangleB.toSpace (readBox A y)) = ofSphereThree ∘ A.symm ∘ toSphereThree from
    funext fun y => by
      rw [← spaceEquiv_apply]
      exact spaceEquiv.apply_symm_apply _]
  have hne : A.symm (toSphereThree z) ≠ SphereThree.northPole := fun e =>
    hz (by rw [← e, Diffeomorph.apply_symm_apply])
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) toSphereThree z :=
    Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) A.symm (toSphereThree z) :=
    A.symm.contMDiff.mdifferentiableAt (by simp)
  have h12 : Canon.PreservesOrientationAt (Canon.standardOrientation 3)
      (ManifoldOrientation.sphere 3) (A.symm ∘ toSphereThree) z :=
    Canon.PreservesOrientationAt.comp (hA.symm_diffeomorph (toSphereThree z))
      (Canon.preservesOrientationAt_toSphereThree z) h2 h1
  have h := Canon.PreservesOrientationAt.comp (x := z) (f := A.symm ∘ toSphereThree)
    (Canon.isLocalDiffeomorphAt_ofSphereThree hne).2 h12
    ((Canon.isLocalDiffeomorphAt_ofSphereThree hne).1.mdifferentiableAt (by simp))
    (h2.comp z h1)
  unfold Canon.PreservesOrientationAt at h
  rw [show Canon.differential (𝓡 3) (𝓡 3) (ofSphereThree ∘ A.symm ∘ toSphereThree) z =
    fderiv ℝ (ofSphereThree ∘ A.symm ∘ toSphereThree) z from mfderiv_eq_fderiv] at h
  exact (Canon.preservesOrientation_self_iff_det_pos _ _).1 h

/-- In good position the twist in the chart is the twist, with its differential. -/
theorem chartTwist_readBox (hX : Disjoint (placedExterior w h A) twistCylinder)
    (hz : A SphereThree.northPole ≠ toSphereThree z) (hw : z ∉ twistWall) (n : ℤ) :
    A SphereThree.northPole ≠ toSphereThree (fullTwist n z) ∧
      chartTwist (readBox A) n (readBox A z) = readBox A (fullTwist n z) ∧
      DifferentiableAt ℝ (chartTwist (readBox A) n) (readBox A z) := by
  have hkey : ∀ y : E, A SphereThree.northPole ≠ toSphereThree y →
      A SphereThree.northPole ≠ toSphereThree (fullTwist n y) ∧
        chartTwist (readBox A) n (readBox A y) = readBox A (fullTwist n y) := fun y hy => by
    by_cases hc : y ∈ twistCylinder
    · have hout : ∀ x ∈ twistCylinder, x ∈ (placedExterior w h A)ᶜ := fun x hx hm =>
        disjoint_left.1 hX hm hx
      have hcy : fullTwist n y ∈ twistCylinder :=
        ⟨by rw [Canon.fullTwist_radius]; exact hc.1, by rw [Canon.fullTwist_apply_two]; exact hc.2⟩
      exact ⟨northPole_ne_of_notMem_placedExterior (hout _ hcy), chartTwist_apply hout
        (fun x hx x' hx' e => readBox_injective (northPole_ne_of_notMem_placedExterior hx)
          (northPole_ne_of_notMem_placedExterior hx') e) n (hout _ hc)⟩
    · rw [Canon.fullTwist_of_notMem_twistCylinder n hc]
      refine ⟨hy, chartTwist_of_notMem n fun ⟨x, hx, e⟩ => hc ?_⟩
      rwa [← readBox_injective (northPole_ne_of_notMem_placedExterior
        fun hm => disjoint_left.1 hX hm hx) hy e]
  obtain ⟨hz', hval⟩ := hkey z hz
  refine ⟨hz', hval, ?_⟩
  obtain ⟨hspec, hd⟩ := readBox_spec hz
  let inv : ℝ × ℝ × ℝ → E := fun p => ofSphereThree (A (boxSphere p))
  have hfin : A (boxSphere (readBox A z)) ≠ SphereThree.northPole := by
    rw [hspec]
    exact Canon.toSphereThree_ne_northPole z
  have hinv : ContDiffAt ℝ ∞ inv (readBox A z) := by
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (fun p => ofSphereThree (A (boxSphere p)))
        (readBox A z) :=
      ContMDiffAt.comp (g := ofSphereThree) (f := fun p => A (boxSphere p)) (readBox A z)
        (Canon.isLocalDiffeomorphAt_ofSphereThree hfin).1.contMDiffAt
        (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (fun p => A (boxSphere p)) (readBox A z) from
          A.contMDiff.contMDiffAt.comp _ (Canon.contMDiff_toSphereThree.contMDiffAt.comp _
            spaceEquiv.contDiff.contMDiff.contMDiffAt))
    exact contMDiffAt_iff_contDiffAt.1 h3
  have hinvz : inv (readBox A z) = z := by
    show ofSphereThree _ = z
    rw [hspec, Canon.ofSphereThree_toSphereThree]
  refine DifferentiableAt.congr_of_eventuallyEq
    (f := readBox A ∘ fullTwist n ∘ inv) ?_ ?_
  · refine DifferentiableAt.comp _ ?_ (DifferentiableAt.comp _ ?_ (hinv.differentiableAt (by simp)))
    · rw [comp_apply, hinvz]
      exact (readBox_spec hz').2.differentiableAt (by simp)
    · rw [hinvz]
      exact (Canon.contDiffAt_fullTwist n hw).differentiableAt (by simp)
  · filter_upwards [(A.contMDiff.continuous.comp (boxSphere_spec 0).2.2.1).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds hfin)] with p hp
    have hto : toSphereThree (inv p) = A (boxSphere p) := Canon.toSphereThree_ofSphereThree hp
    have hne : A SphereThree.northPole ≠ toSphereThree (inv p) := fun e =>
      (boxSphere_spec p).2.2.2 (A.injective (e.trans hto)).symm
    show chartTwist (readBox A) n p = readBox A (fullTwist n (inv p))
    rw [← (hkey _ hne).2, readBox_of_eq hto.symm]

end Reading

namespace IsConfiguration

variable {P : FramedTangleB a m} {L L' : SpatialFramedLink} {ψ ψ' : SphereThree → SphereThree}
  {G G' A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {u : ℝ × ℝ × ℝ → E}
  {e : Option (Fin L'.numComponents) ≃ Fin L.numComponents} {ε : ℤ}

/-- **Two configurations in good position whose tangles differ by the twist of a unit circle have
normal forms one twist move apart.** -/
theorem eqvGen_of_twist (hε : ε = 1 ∨ ε = -1)
    (hK : L.curve (e none) = Canon.HopfPair.horizontalCircle)
    (hn : L.framingNumber (e none) = ε)
    (hk : ∀ l t, L.curve (e (some l)) t ∉ twistWall ∧
      L'.curve l t = fullTwist (-ε) (L.curve (e (some l)) t) ∧
      L'.framing l t =
        fderiv ℝ (fullTwist (-ε)) (L.curve (e (some l)) t) (L.framing (e (some l)) t))
    (hc : IsConfiguration P L ψ G A u) (g : L.IsGluedBy (ManifoldOrientation.sphere 3) ψ)
    (hX : Disjoint (placedExterior P.width P.height A) twistCylinder)
    (hu : Disjoint (u '' P.carrier) twistWall)
    {S : FramedTangleB a (m + L.numComponents)} (hS : IsNormalForm P L A u S)
    {S' : FramedTangleB a (m + L'.numComponents)}
    (hS' : IsNormalForm P L' A (fullTwist (-ε) ∘ u) S') :
    Relation.EqvGen TangleMove ⟨_, S⟩ ⟨_, S'⟩ := by
  obtain ⟨hw, hh, harc, hcirc, hlink⟩ := hS
  obtain ⟨hw', hh', harc', hcirc', hlink'⟩ := hS'
  let e' : Option (Fin (m + L'.numComponents)) ≃ Fin (m + L.numComponents) :=
    (Equiv.optionCongr finSumFinEquiv.symm).trans ((Equiv.optionEquivSumPUnit.{0} _).trans
      ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr
        ((Equiv.optionEquivSumPUnit _).symm.trans e)).trans finSumFinEquiv)))
  have hW : IsOpen (placedExterior P.width P.height A)ᶜ :=
    hc.isCompact_placed.1.isClosed.isOpen_compl
  have hinjW : InjOn (readBox A) (placedExterior P.width P.height A)ᶜ := fun x hx x' hx' e =>
    readBox_injective (northPole_ne_of_notMem_placedExterior hx)
      (northPole_ne_of_notMem_placedExterior hx') e
  have hwallX : ∀ x ∈ twistWall, x ∉ placedExterior P.width P.height A := fun x hx hm =>
    disjoint_left.1 hX hm ⟨hx.1.le, hx.2⟩
  have hnotwall : ∀ z, A SphereThree.northPole ≠ toSphereThree z → z ∉ twistWall →
      readBox A z ∉ readBox A '' twistWall := fun z hz hw ⟨x, hx, e⟩ => hw
    (readBox_injective (northPole_ne_of_notMem_placedExterior (hwallX x hx)) hz e ▸ hx)
  have hpass : ∀ p ∈ P.carrier, ∀ v,
      readBox A (u p) ∉ readBox A '' twistWall ∧
      readBox A (fullTwist (-ε) (u p)) = chartTwist (readBox A) (-ε) (readBox A (u p)) ∧
      fderiv ℝ (readBox A ∘ (fullTwist (-ε) ∘ u)) p v =
        fderiv ℝ (chartTwist (readBox A) (-ε)) (readBox A (u p))
          (fderiv ℝ (readBox A ∘ u) p v) := fun p hp v => by
    have hz := hc.northPole_ne.2 p hp
    have hzw : u p ∉ twistWall := fun hm => disjoint_left.1 hu (mem_image_of_mem u hp) hm
    obtain ⟨-, hval, hdiff⟩ := chartTwist_readBox hX hz hzw (-ε)
    refine ⟨hnotwall _ hz hzw, hval.symm, ?_⟩
    obtain ⟨hd, -⟩ := hc.fderiv_readBox_comp_injective g hp
    have hev : readBox A ∘ (fullTwist (-ε) ∘ u) =ᶠ[𝓝 p]
        chartTwist (readBox A) (-ε) ∘ (readBox A ∘ u) := by
      have hu' := (hc.passive.self_of_nhdsSet p hp).1.continuousAt
      have hwall : IsClosed twistWall := by
        have h1 : Continuous fun p : E => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
        have h2 : Continuous fun p : E => |p 2| := by fun_prop
        exact (isClosed_eq h1 continuous_const).inter (isClosed_le h2 continuous_const)
      filter_upwards [hu'.eventually (hwall.isOpen_compl.mem_nhds hzw),
        hu'.eventually ((Canon.continuous_toSphereThree.tendsto _).eventually
          (isOpen_compl_singleton.mem_nhds hz.symm))] with q hq hq'
      exact (chartTwist_readBox hX (Ne.symm hq') hq (-ε)).2.1.symm
    rw [hev.fderiv_eq, fderiv_comp p hdiff (hd.differentiableAt (by simp))]
    rfl
  refine eqvGen_of_twistPair e' (c := readBox A) (W := (placedExterior P.width P.height A)ᶜ)
    (K := L) (i₀ := e none) hε hW (fun x hx hm => disjoint_left.1 hX hm hx)
    (fun x hx => (readBox_spec (northPole_ne_of_notMem_placedExterior hx)).2.contDiffWithinAt)
    hinjW (fun x hx => ?_) (fun x hx => det_fderiv_readBox_pos hc.orientation
      (northPole_ne_of_notMem_placedExterior hx)) hK hn ?_ (hw'.trans hw.symm)
    (hh'.trans hh.symm) ?_ ?_
  · rw [hw, hh]
    by_contra hb
    refine hx ⟨boxSphere (readBox A x), fun ⟨p, hp, e⟩ => hb ((boxSphere_spec p).1 e ▸ hp),
      (readBox_spec (northPole_ne_of_notMem_placedExterior hx)).1⟩
  · intro t
    rw [show e' none = Fin.natAdd m (e none) by simp [e', Equiv.optionEquivSumPUnit, Equiv.sumAssoc, ← Equiv.optionCongr_symm]]
    exact hlink (e none) t
  · intro i t ht
    obtain ⟨h1, h2, h3⟩ := hpass _ (.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)) (P.arcFrame i t)
    rw [(harc i t ht).1, (harc i t ht).2, (harc' i t ht).1, (harc' i t ht).2]
    exact ⟨h1, h2, h3⟩
  · intro l t
    induction l using Fin.addCases with
    | left j =>
      obtain ⟨h1, h2, h3⟩ := hpass _ (.inr (mem_iUnion.2 ⟨j, t, rfl⟩)) (P.circleFrame j t)
      rw [show e' (some (Fin.castAdd _ j)) = Fin.castAdd _ j by simp [e', Equiv.optionEquivSumPUnit, Equiv.sumAssoc, ← Equiv.optionCongr_symm], (hcirc j t).1,
        (hcirc j t).2, (hcirc' j t).1, (hcirc' j t).2]
      exact ⟨h1, h2, h3⟩
    | right i =>
      set z := L.curve (e (some i)) t
      have hmem : z ∈ L.toLink.image := mem_iUnion.2 ⟨e (some i), t, rfl⟩
      have hz := hc.northPole_ne.1 z hmem
      obtain ⟨hz', hval, hdiff⟩ := chartTwist_readBox hX hz (hk i t).1 (-ε)
      have hwall : IsClosed twistWall := by
        have h1 : Continuous fun p : E => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
        have h2 : Continuous fun p : E => |p 2| := by fun_prop
        exact (isClosed_eq h1 continuous_const).inter (isClosed_le h2 continuous_const)
      have hev : readBox A ∘ fullTwist (-ε) =ᶠ[𝓝 z]
          chartTwist (readBox A) (-ε) ∘ readBox A := by
        filter_upwards [hwall.isOpen_compl.mem_nhds (hk i t).1,
          (Canon.continuous_toSphereThree.tendsto z).eventually
            (isOpen_compl_singleton.mem_nhds hz.symm)] with y hy hy'
        exact (chartTwist_readBox hX (Ne.symm hy') hy (-ε)).2.1.symm
      rw [show e' (some (Fin.natAdd m i)) = Fin.natAdd m (e (some i)) by simp [e', Equiv.optionEquivSumPUnit, Equiv.sumAssoc, ← Equiv.optionCongr_symm],
        (hlink _ t).1, (hlink _ t).2, (hlink' i t).1, (hlink' i t).2, (hk i t).2.1, (hk i t).2.2]
      refine ⟨hnotwall _ hz (hk i t).1, hval.symm, ?_⟩
      have h4 := DFunLike.congr_fun ((fderiv_comp z ((readBox_spec hz').2.differentiableAt (by simp))
        ((Canon.contDiffAt_fullTwist (-ε) (hk i t).1).differentiableAt (by simp))).symm.trans
          (hev.fderiv_eq.trans (fderiv_comp z hdiff
            ((readBox_spec hz).2.differentiableAt (by simp))))) (L.framing (e (some i)) t)
      exact h4

end IsConfiguration

end FiniteTypeFoundations.RelativeKirby

end
