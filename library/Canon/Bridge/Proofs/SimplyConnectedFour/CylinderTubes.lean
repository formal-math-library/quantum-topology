/-
Circle tubes over a surgery link in the middle of the cylinder on a homology sphere.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.Glue
import Canon.Bridge.Proofs.Manifold.HomologySphereDegrees
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.DualTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.LevelFrames
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.SlabTube
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Tubes
import Canon.Manifold3.HomologySphere
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkOfSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkSpin
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold

/-!
# Circle tubes in the middle of a cylinder

A homology sphere is surgery on a framed link with even unimodular linking matrix, so it has one
spin structure and the frames along the new cores have value one for it.  Thickened in the middle
of the cylinder the new cores are circle tubes, and in whatever oriented open set the interior of
the cylinder lies, every class which is one on the turns is one on their frames.

## Main definitions

* `SimplyConnectedFour.cylinderPoint`, `SimplyConnectedFour.cylinderHeight`: the coordinates about
  the middle of the cylinder.

## Main results

* `SimplyConnectedFour.exists_cylinderTubes`: the tubes.
-/

open Set Function Filter Topology Metric Module Canon
open BordismB (cylinder cylinderDiffeomorph glue glueInl)
open HandleCalculus.Wall
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- Space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable (N : BordismB.ClosedOrientedManifold 3)

/-- The point of the cylinder at a height over its middle. -/
def cylinderPoint (p : ℝ × N.carrier) : (cylinder N).carrier :=
  (cylinderDiffeomorph N).symm (projIcc 0 1 zero_le_one (1 / 2 + p.1), p.2)

/-- The height of a point of the cylinder over the middle. -/
def cylinderHeight (x : (cylinder N).carrier) : ℝ := ((cylinderDiffeomorph N x).1 : ℝ) - 1 / 2

variable {N}

/-- The height of a point at a small height. -/
theorem cylinderHeight_point {p : ℝ × N.carrier} (hp : |p.1| ≤ 1 / 2) :
    cylinderHeight N (cylinderPoint N p) = p.1 ∧
      (cylinderDiffeomorph N (cylinderPoint N p)).2 = p.2 := by
  obtain ⟨h0, h1⟩ := abs_le.1 hp
  simp only [cylinderHeight, cylinderPoint, Diffeomorph.apply_symm_apply, and_true]
  rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
  simp

/-- Every point is the point at its height. -/
theorem cylinderPoint_height (x : (cylinder N).carrier) :
    cylinderPoint N (cylinderHeight N x, (cylinderDiffeomorph N x).2) = x := by
  simp only [cylinderPoint, cylinderHeight]
  rw [show (1 / 2 : ℝ) + (((cylinderDiffeomorph N x).1 : ℝ) - 1 / 2) =
    ((cylinderDiffeomorph N x).1 : ℝ) by ring, projIcc_val, Diffeomorph.symm_apply_apply]

/-- The height lies between those of the ends. -/
theorem abs_cylinderHeight_le (x : (cylinder N).carrier) : |cylinderHeight N x| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := (cylinderDiffeomorph N x).1.2
  exact abs_le.2 ⟨by simp only [cylinderHeight]; linarith,
    by simp only [cylinderHeight]; linarith⟩

/-- The height is smooth. -/
theorem contMDiff_cylinderHeight : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (cylinderHeight N) :=
  ((contMDiff_subtypeVal_Icc (n := ∞)).comp
    (contMDiff_fst.comp (cylinderDiffeomorph N).contMDiff)).sub contMDiff_const

/-- The middle of the cylinder is injectively parametrised. -/
theorem injOn_cylinderPoint : InjOn (cylinderPoint N) {p | |p.1| ≤ 1 / 2} := fun _ hp _ hq h =>
  Prod.ext
    ((cylinderHeight_point hp).1.symm.trans ((congrArg _ h).trans (cylinderHeight_point hq).1))
    ((cylinderHeight_point hp).2.symm.trans
      ((congrArg (fun x => (cylinderDiffeomorph N x).2) h).trans (cylinderHeight_point hq).2))

/-- The parametrisation of the middle is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cylinderPoint {p : ℝ × N.carrier} (hp : |p.1| < 1 / 2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ (cylinderPoint N) p := by
  obtain ⟨h0, h1⟩ := abs_lt.1 hp
  refine IsLocalDiffeomorphAt.comp (g := (cylinderDiffeomorph N).symm)
    (f := fun p : ℝ × N.carrier => (projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + p.1), p.2)) _ _ ?_
    ((cylinderDiffeomorph N).symm.isLocalDiffeomorph _)
  exact Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 3) (N := N.carrier)
    (Manifold.isRealCoord_Icc (a := (0 : ℝ)) (b := 1))
    (U := Ioo (-(1 / 2)) (1 / 2)) (V := Ioo 0 1) isOpen_Ioo isOpen_Ioo
    (φ := fun s => 1 / 2 + s) (ψ := fun t => t - 1 / 2)
    (contDiff_const.add contDiff_id).contDiffOn (contDiff_id.sub contDiff_const).contDiffOn
    (fun t ht _ => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    (fun s hs _ => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩)
    (fun t _ _ => by ring) (fun s _ _ => by ring) (p := p) ⟨h0, h1⟩

/-- The parametrisation of the middle is positive. -/
theorem preservesAt_cylinderPoint {p : ℝ × N.carrier} (hp : |p.1| < 1 / 2) :
    (Manifold.lineOrientation.prod N.orientation).PreservesAt (cylinder N).orientation
      (cylinderPoint N) p := by
  obtain ⟨h0, h1⟩ := abs_lt.1 hp
  have hm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) 1
      (fun s : ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + s)) p.1 :=
    ((contMDiffOn_projIcc _ ⟨by linarith, by linarith⟩).contMDiffAt
      (Icc_mem_nhds (by linarith) (by linarith))).comp p.1
      (contMDiffAt_const.add contMDiffAt_id)
  have hs : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation
      (fun s : ℝ => 1 / 2 + s) p.1 :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
      ((hasDerivAt_id p.1).const_add (1 / 2)) one_pos _
  refine Manifold.Orientation.PreservesAt.comp (g := (cylinderDiffeomorph N).symm)
    (BordismB.preserves_cylinderDiffeomorph_symm N _)
    ((Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_projIcc (by linarith) (by linarith)) hs
      (((contMDiffOn_projIcc (n := 1) _ ⟨by linarith, by linarith⟩).contMDiffAt
        (Icc_mem_nhds (by linarith) (by linarith))).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_const.add mdifferentiableAt_id)).prodMap
      (N.orientation.preservesAt_id p.2) (hm.mdifferentiableAt one_ne_zero) mdifferentiableAt_id)
    ((cylinderDiffeomorph N).symm.mdifferentiable (by simp) _)
    ((hm.mdifferentiableAt one_ne_zero).prodMap mdifferentiableAt_id)

/-- The heights of the ends. -/
theorem cylinderHeight_end (a : N.carrier) :
    cylinderHeight N ((cylinder N).inEnd a) = -(1 / 2) ∧
      cylinderHeight N ((cylinder N).outEnd a) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · show ((BordismB.cylinderInCollar N.carrier (Manifold.halfLineMk 0, a)).1 : ℝ) - 1 / 2 = _
    rw [(BordismB.cylinderInCollar_fst_eq_zero_iff _).2 (by simp)]
    norm_num
  · show ((BordismB.cylinderOutCollar N.carrier (Manifold.halfLineMk 0, a)).1 : ℝ) - 1 / 2 = _
    rw [(BordismB.cylinderOutCollar_fst_eq_one_iff _).2 (by simp)]
    norm_num

/-- The interior is what lies strictly between the ends. -/
theorem isInteriorPoint_iff_abs_cylinderHeight (x : (cylinder N).carrier) :
    (𝓡∂ 4).IsInteriorPoint x ↔ |cylinderHeight N x| < 1 / 2 := by
  rw [(𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint]
  show x ∉ (𝓡∂ 4).boundary _ ↔ _
  rw [(cylinder N).boundary_eq]
  constructor
  · intro h
    refine (abs_cylinderHeight_le x).lt_of_ne fun he => h ?_
    rcases (abs_eq (by norm_num)).1 he with he | he
    · refine Or.inr ⟨(Manifold.halfLineMk 0, (cylinderDiffeomorph N x).2),
        Manifold.halfLineCoord_mk_of_nonneg le_rfl, ?_⟩
      refine (cylinderDiffeomorph N).injective (Prod.ext (Subtype.ext ?_) rfl)
      show ((BordismB.cylinderOutCollar N.carrier _).1 : ℝ) = ((cylinderDiffeomorph N) x).1
      rw [(BordismB.cylinderOutCollar_fst_eq_one_iff _).2 (by simp)]
      simp only [cylinderHeight] at he
      linarith
    · refine Or.inl ⟨(Manifold.halfLineMk 0, (cylinderDiffeomorph N x).2),
        Manifold.halfLineCoord_mk_of_nonneg le_rfl, ?_⟩
      refine (cylinderDiffeomorph N).injective (Prod.ext (Subtype.ext ?_) rfl)
      show ((BordismB.cylinderInCollar N.carrier _).1 : ℝ) = ((cylinderDiffeomorph N) x).1
      rw [(BordismB.cylinderInCollar_fst_eq_zero_iff _).2 (by simp)]
      simp only [cylinderHeight] at he
      linarith
  · rintro h (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> refine absurd ?_ (ne_of_lt h)
    · show |((BordismB.cylinderInCollar N.carrier p).1 : ℝ) - 1 / 2| = _
      rw [(BordismB.cylinderInCollar_fst_eq_zero_iff _).2 hp]
      norm_num
    · show |((BordismB.cylinderOutCollar N.carrier p).1 : ℝ) - 1 / 2| = _
      rw [(BordismB.cylinderOutCollar_fst_eq_one_iff _).2 hp]
      norm_num

/-- **The tubes in the middle of the cylinder** over the new cores of an even surgery: in whatever
open set the interior is carried into, every class which is one on the turns is one on them. -/
theorem exists_cylinderTubes [ConnectedSpace N.carrier]
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) :
    ∃ (L : Link) (τ : Fin L.numComponents → ℝ × ℂ → R3) (ψ : SphereThree → N.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → N.carrier) (ρ : ℝ) (η : Fin L.numComponents → ℝ)
      (U : Fin L.numComponents → CircleModel → (cylinder N).carrier),
      0 < ρ ∧ ρ < 1 / 2 ∧ (∀ j, η j = 1 ∨ η j = -1) ∧
      L.IsSurgeryGluing N.toOther.orientation τ ψ σ ∧
      (∀ j, IsCircleTubeIn (cylinder N) (U j)) ∧
      (Pairwise fun i j => Disjoint (range (U i)) (range (U j))) ∧
      (∀ j (a : R3) (t : ℝ), U j (a, Circle.exp (2 * π * t)) = cylinderPoint N
        (η j * squash ρ a 2,
          σ j (t, (squash ρ a 0 : ℂ) + (squash ρ a 1 : ℂ) * Complex.I))) ∧
      ∀ {Z : ClosedFour} {O : Set Z.carrier} (g : (cylinder N).carrier → Z.carrier),
        (∀ x, (𝓡∂ 4).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g x ∧
          (cylinder N).orientation.PreservesAt Z.orientation g x ∧ g x ∈ O) →
        InjOn g {x | (𝓡∂ 4).IsInteriorPoint x} →
        ∀ (u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2), HandleCalculus.Wall.IsTurnOdd u →
        ∀ j (hT : IsCircleTube Z (g ∘ U j)) (hTO : ∀ θ, g (U j (0, θ)) ∈ O),
          u (closedCurveClass (hT.frameLoop (B := O) hTO)) = 1 := by
  have hN' : Canon.IsIntegralHomologySphere N.toOther.carrier :=
    (Manifold3.isIntegralHomologySphere_iff_other_of_bundled N).1 hN
  -- the one spin structure of an even presentation
  obtain ⟨μ, hμ⟩ := Canon.ClosedOrientedManifold.exists_isRokhlinInvariant (M := N.toOther) hN'
  obtain ⟨E, ⟨τ, ψ, σ, hτ, gl⟩, ⟨-, heven⟩, ⟨-, hdet⟩, -⟩ := hμ
  have hchar : IsCharacteristicSet E.linkingMatrix ∅ :=
    (isCharacteristicSet_empty_iff _).2 heven
  have hodd : Odd E.linkingMatrix.det := by
    rcases Int.isUnit_iff.1 hdet with h | h <;> simp [h]
  obtain ⟨s, hs⟩ := SpatialFramedLink.exists_spin_of_isCharacteristicSet hτ gl hchar
  choose η γ hη hγ hval using fun j => monodromy_coreFrame gl s hs j
  have hsys := gl.isSurgeryExchange.target_tubes
  set ρ : ℝ := 1 / 4 with hρdef
  have hρ : 0 < ρ := by norm_num
  let coord : R3 → ℂ := fun a => ((squash ρ a 0 : ℝ) : ℂ) + ((squash ρ a 1 : ℝ) : ℂ) * Complex.I
  have hsmall : ∀ j (a : R3), |η j * squash ρ a 2| < 1 / 2 := fun j a => by
    have h : |squash ρ a 2| ≤ ‖squash ρ a‖ := by
      simpa using PiLp.norm_apply_le (squash ρ a) 2
    rw [abs_mul, show |η j| = 1 by rcases hη j with h | h <;> simp [h], one_mul]
    exact (h.trans_lt (norm_squash_lt hρ a)).trans (by norm_num)
  let U : Fin E.numComponents → CircleModel → (cylinder N).carrier := fun j p => cylinderPoint N
    (η j * squash ρ p.1 2, σ j (Complex.arg (p.2 : ℂ) / (2 * π), coord p.1))
  have hUf : ∀ j (a : R3) (t : ℝ), U j (a, Circle.exp (2 * π * t)) =
      cylinderPoint N (η j * squash ρ a 2, σ j (t, coord a)) := fun j a t => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * t)))
    simp only [U]
    rw [hk, show (2 * π * t + k * (2 * π)) / (2 * π) = t + k by field_simp]
    have h : Periodic (fun t => σ j (t, coord a)) 1 := fun t => hsys.periodic j t _
    exact congrArg (fun y => cylinderPoint N (_, y)) (by simpa using h.int_mul k t)
  have hUint : ∀ j p, (𝓡∂ 4).IsInteriorPoint (U j p) := fun j p => by
    rw [isInteriorPoint_iff_abs_cylinderHeight, (cylinderHeight_point (hsmall j p.1).le).1]
    exact hsmall j p.1
  -- in a closed manifold
  have key : ∀ {Z : ClosedFour} {O : Set Z.carrier} (g : (cylinder N).carrier → Z.carrier),
      (∀ x, (𝓡∂ 4).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g x ∧
        (cylinder N).orientation.PreservesAt Z.orientation g x ∧ g x ∈ O) →
      InjOn g {x | (𝓡∂ 4).IsInteriorPoint x} → ∀ j,
      ∃ (hT : IsCircleTube Z (g ∘ U j)) (hTO : ∀ θ, g (U j (0, θ)) ∈ O),
        ∀ (u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2), HandleCalculus.Wall.IsTurnOdd u →
          u (closedCurveClass (hT.frameLoop (B := O) hTO)) = 1 := by
    intro Z O g hg hgi j
    let b : ℝ × N.carrier → Z.carrier := g ∘ cylinderPoint N
    have hint : ∀ p : ℝ × N.carrier, |p.1| < 1 / 2 →
        (𝓡∂ 4).IsInteriorPoint (cylinderPoint N p) := fun p hp => by
      rwa [isInteriorPoint_iff_abs_cylinderHeight, (cylinderHeight_point hp.le).1]
    have hb : ∀ p : ℝ × N.carrier, |p.1| < 1 / 2 →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ b p := fun p hp =>
      IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_cylinderPoint hp) (hg _ (hint p hp)).1
    have hbo : ∀ p : ℝ × N.carrier, |p.1| < 1 / 2 →
        (Manifold.lineOrientation.prod N.orientation).PreservesAt Z.orientation b p :=
      fun p hp => Manifold.Orientation.PreservesAt.comp (hg _ (hint p hp)).2.1
        (preservesAt_cylinderPoint hp) ((hg _ (hint p hp)).1.mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_cylinderPoint hp).mdifferentiableAt (by simp))
    have hbi : InjOn b {p : ℝ × N.carrier | |p.1| < 1 / 2} := fun p hp q hq h =>
      injOn_cylinderPoint (le_of_lt (show |p.1| < 1 / 2 from hp))
        (le_of_lt (show |q.1| < 1 / 2 from hq)) (hgi (hint p hp) (hint q hq) h)
    have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
    obtain ⟨Φ, hΦ, hΦ3, hΦf, hΦt⟩ := exists_levelFrames (by norm_num : (0 : ℝ) < 1 / 2) hb hbo
    have hΦO : ∀ e, (Φ e).1 ∈ framesOn Z.orientation O := fun e => by
      show (footOn Z.orientation univ (Φ e)).1 ∈ O
      rw [hΦf]
      exact (hg _ (hint (0, _) h0)).2.2
    let Ψ : C(PositiveFrames N.orientation.toOther 3, ↥(framesOn Z.orientation O)) :=
      ⟨fun e => ⟨(Φ e).1, hΦO e⟩,
        (continuous_subtype_val.comp Φ.continuous).subtype_mk _⟩
    have hσd := hsys.isLocalDiffeomorph j
    have hbd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡∂ 4) (fun x => b (0, x)) y := fun y =>
      ((hb (0, y) h0).contMDiffAt.comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hcomp : ∀ v : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) (fun p => b (0, σ j p)) v =
          tangentMap (𝓡 3) (𝓡∂ 4) (fun x => b (0, x))
            (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ j) v) := fun v =>
      tangentMap_comp_at v (hbd _) (hσd.contMDiff.mdifferentiableAt (by simp))
    obtain ⟨U', hU', hU'O, hU'f, hU'c⟩ := exists_slabTube (X := univ) (fun p hp _ => hb p hp)
      (hbi.mono fun _ hp => hp.1) hσd (fun _ _ _ => trivial) (hsys.periodic j)
      (fun p q hpq => (hsys.eq_imp j j p q hpq).2) hρ (by norm_num : ρ ≤ 1 / 2) (hη j)
      (Ψ.comp (γ j)) fun t => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hcomp, ← (hγ j t).1]
          exact hΦ _ 0
        · rw [hcomp, ← (hγ j t).2.1]
          exact hΦ _ 1
        · rw [hcomp, ← (hγ j t).2.2]
          exact hΦ _ 2
        · refine (hΦ3 _).trans ?_
          rw [show PositiveFrames.foot N.orientation.toOther 3 (γ j (Circle.exp (2 * π * t))) =
            σ j (t, 0) from congrArg Bundle.TotalSpace.proj (hγ j t).1]
    obtain rfl : U' = g ∘ U j := funext fun ⟨a, θ⟩ => by
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq θ
      exact (hU'f a t).trans (congrArg g (hUf j a t)).symm
    refine ⟨hU', hU'O, fun u hu => ?_⟩
    rw [hU'c]
    let s' : ManifoldSpinStructure N.toOther.orientation 3 :=
      ⟨finrank_euclideanSpace_fin, u.comp (singularHomologyMap 1 Ψ), fun c hc => by
        rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
        exact hu _ (hΦt c hc)⟩
    obtain ⟨C, hC, hp⟩ := SpatialFramedLink.exists_sublink hτ gl s'
    obtain rfl : C = ∅ := IsCharacteristicSet.eq_of_odd_det hodd hC hchar
    have hss : s = s' :=
      (SpatialFramedLink.existsUnique_spin_of_isCharacteristicSet hτ gl hchar).unique hs hp
    refine Eq.trans ?_ (hval j)
    rw [hss]
    show _ = (u.comp (singularHomologyMap 1 Ψ)) _
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  -- in the double of the cylinder they are tubes
  set Z₀ : ClosedFour := glue (cylinder N).bendIn (cylinder N).bendIn.reverse
  let g₀ : (cylinder N).carrier → Z₀.carrier :=
    glueInl (cylinder N).bendIn (cylinder N).bendIn.reverse
  have hg₀b : ∀ x, (𝓡∂ 4).IsInteriorPoint x →
      x ∉ (cylinder N).bendIn.outCollar '' {p | p.1.1 0 = 0} := fun x hx hm =>
    (𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x |>.1 hx
      ((cylinder N).bendIn.boundary_eq.symm.subset (Or.inr hm))
  have hg₀ : ∀ x, (𝓡∂ 4).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g₀ x ∧
      (cylinder N).orientation.PreservesAt Z₀.orientation g₀ x ∧ g₀ x ∈ univ := fun x hx =>
    ⟨BordismB.isLocalDiffeomorphAt_glueInl (W₁ := (cylinder N).bendIn)
        (W₂ := (cylinder N).bendIn.reverse) x (hg₀b x hx),
      BordismB.preservesAt_glueInl (W₁ := (cylinder N).bendIn)
        (W₂ := (cylinder N).bendIn.reverse) x (hg₀b x hx), trivial⟩
  have hg₀i : Injective g₀ := BordismB.injective_glueInl _ _
  have hU : ∀ j, IsCircleTubeIn (cylinder N) (U j) := fun j => by
    obtain ⟨hT, -⟩ := key g₀ hg₀ hg₀i.injOn j
    have hd : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (U j) := fun p =>
      Manifold.isLocalDiffeomorphAt_of_comp_left hg₀i (hg₀ _ (hUint j p)).1
        (hT.isLocalDiffeomorph p)
    exact ⟨hd, fun p q h => hT.injective (congrArg g₀ h), fun p =>
      Manifold.Orientation.PreservesAt.of_comp_left (g := g₀) (hg₀ _ (hUint j p)).2.1
        (hT.preserves p) ((hg₀ _ (hUint j p)).1.mdifferentiableAt (by simp))
        ((hd p).mdifferentiableAt (by simp))⟩
  refine ⟨E.toLink, τ, ψ, σ, ρ, η, U, hρ, by norm_num, hη, gl, hU, ?_, hUf,
    fun g hg hgi u hu j hT hTO => ?_⟩
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨a, θ⟩, rfl⟩ ⟨⟨a', θ'⟩, h⟩
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq θ
    obtain ⟨t', rfl⟩ := exists_exp_two_pi_eq θ'
    rw [hUf, hUf] at h
    exact hij (hsys.eq_imp j i _ _ (congrArg Prod.snd
      (injOn_cylinderPoint (le_of_lt (hsmall j a')) (le_of_lt (hsmall i a)) h))).1.symm
  · obtain ⟨_, _, h⟩ := key g hg hgi j
    exact h u hu

end SimplyConnectedFour
