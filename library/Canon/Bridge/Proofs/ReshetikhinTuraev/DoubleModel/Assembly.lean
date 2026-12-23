/-
Doubles of connected fillings are surgery on doubled links.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.DoubleExchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Gluing
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryPresentation

/-!
# Doubles of fillings as surgery on doubled links

A filling glued to the reverse of another is surgery on the sphere along the cut circles, the half
link of the first and the reflected half link of the second.

## Main definitions

* `Canon.DoubleModel.HalfPresentation.doubledTube`: the squeezed tubes about the doubled link.

## Main results

* `Canon.DoubleModel.HalfPresentation.exists_doubledGluing`,
  `Canon.DoubleModel.HalfPresentation.isIntegralSurgery_doubledLink`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- Components with equal curves and framings have equal framing numbers. -/
theorem SpatialFramedLink.framingNumber_eq_of_eq {F G : SpatialFramedLink}
    {i : Fin F.numComponents} {j : Fin G.numComponents} (hc : F.curve i = G.curve j)
    (hf : F.framing i = G.framing j) : F.framingNumber i = G.framingNumber j :=
  F.framingNumber_eq_of_hasPushOffLinking i (by
    rw [hc, hf]; exact G.hasPushOffLinking_framingNumber j)

namespace DoubleModel.HalfPresentation

open SolidTorus (coverManifoldOrientation)
open Link (tubeCover)

variable {g : ℕ} {x y : Bordism (ClosedOrientedManifold.empty 2) (boundarySurface g)}
  (P : HalfPresentation x) (Q : HalfPresentation y)

/-- The tubes about the doubled link, squeezed. -/
def doubledTube (δ₂ δ : ℝ) :
    Fin (doubledLink P.isHalfLink Q.isHalfLink).numComponents → ℝ × ℂ →
      EuclideanSpace ℝ (Fin 3) :=
  Fin.append (fun i (p : ℝ × ℂ) => cutTube g i (p.1, squeeze δ₂ p.2))
    (Fin.append (fun i (p : ℝ × ℂ) => P.tube i (p.1, squeeze δ p.2))
      fun j (p : ℝ × ℂ) => Q.mirrorTube j (p.1, squeeze δ p.2))

/-- The index of a circle in a doubled link. -/
abbrev circleIndex (i : Fin g) : Fin (doubledLink P.isHalfLink Q.isHalfLink).numComponents :=
  Fin.castAdd (P.link.numComponents + Q.link.numComponents) i

/-- The index of a component of the first half in a doubled link. -/
abbrev upperIndex (i : Fin P.link.numComponents) :
    Fin (doubledLink P.isHalfLink Q.isHalfLink).numComponents :=
  Fin.natAdd g (Fin.castAdd Q.link.numComponents i)

/-- The index of a component of the second half in a doubled link. -/
abbrev lowerIndex (j : Fin Q.link.numComponents) :
    Fin (doubledLink P.isHalfLink Q.isHalfLink).numComponents :=
  Fin.natAdd g (Fin.natAdd P.link.numComponents j)

/-- At a cut circle the doubled tube is the squeezed tube of that circle. -/
theorem doubledTube_circleIndex (δ₂ δ : ℝ) (i : Fin g) :
    P.doubledTube Q δ₂ δ (P.circleIndex Q i) = fun p => cutTube g i (p.1, squeeze δ₂ p.2) :=
  Fin.append_left ..

/-- At an upper component the doubled tube is the squeezed tube of the first link. -/
theorem doubledTube_upperIndex (δ₂ δ : ℝ) (i : Fin P.link.numComponents) :
    P.doubledTube Q δ₂ δ (P.upperIndex Q i) = fun p => P.tube i (p.1, squeeze δ p.2) :=
  (Fin.append_right ..).trans (Fin.append_left ..)

/-- At a lower component the doubled tube is the squeezed mirror tube of the second link. -/
theorem doubledTube_lowerIndex (δ₂ δ : ℝ) (j : Fin Q.link.numComponents) :
    P.doubledTube Q δ₂ δ (P.lowerIndex Q j) = fun p => Q.mirrorTube j (p.1, squeeze δ p.2) :=
  (Fin.append_right ..).trans (Fin.append_right ..)

/-- Every component of a doubled link is of one of the three kinds. -/
theorem forall_doubledIndex {p : Fin (doubledLink P.isHalfLink Q.isHalfLink).numComponents → Prop}
    (h₀ : ∀ i, p (P.circleIndex Q i)) (h₁ : ∀ i, p (P.upperIndex Q i))
    (h₂ : ∀ j, p (P.lowerIndex Q j)) : ∀ a, p a :=
  Fin.addCases h₀ (Fin.addCases h₁ h₂)

/-- The doubled link has the cut circles among its framed components. -/
theorem doubledLink_circleIndex (i : Fin g) :
    (doubledLink P.isHalfLink Q.isHalfLink).curve (P.circleIndex Q i) =
        (cutCircles (cutAxis g)).curve i ∧
      (doubledLink P.isHalfLink Q.isHalfLink).framing (P.circleIndex Q i) =
        (cutCircles (cutAxis g)).framing i :=
  ⟨SpatialFramedLink.join_curve_left (P.isHalfLink.isApart_join Q.isHalfLink) i,
    SpatialFramedLink.join_framing_left (P.isHalfLink.isApart_join Q.isHalfLink) i⟩

/-- The doubled link has the framed components of the first link. -/
theorem doubledLink_upperIndex (i : Fin P.link.numComponents) :
    (doubledLink P.isHalfLink Q.isHalfLink).curve (P.upperIndex Q i) = P.link.curve i ∧
      (doubledLink P.isHalfLink Q.isHalfLink).framing (P.upperIndex Q i) = P.link.framing i :=
  ⟨(SpatialFramedLink.join_curve_right (P.isHalfLink.isApart_join Q.isHalfLink) _).trans
      (SpatialFramedLink.join_curve_left (P.isHalfLink.isApart_cutMirror Q.isHalfLink) i),
    (SpatialFramedLink.join_framing_right (P.isHalfLink.isApart_join Q.isHalfLink) _).trans
      (SpatialFramedLink.join_framing_left (P.isHalfLink.isApart_cutMirror Q.isHalfLink) i)⟩

/-- The doubled link has the mirrored framed components of the second link. -/
theorem doubledLink_lowerIndex (j : Fin Q.link.cutMirror.numComponents) :
    (doubledLink P.isHalfLink Q.isHalfLink).curve (P.lowerIndex Q j) =
        Q.link.cutMirror.curve j ∧
      (doubledLink P.isHalfLink Q.isHalfLink).framing (P.lowerIndex Q j) =
        Q.link.cutMirror.framing j :=
  ⟨(SpatialFramedLink.join_curve_right (P.isHalfLink.isApart_join Q.isHalfLink) _).trans
      (SpatialFramedLink.join_curve_right (P.isHalfLink.isApart_cutMirror Q.isHalfLink) j),
    (SpatialFramedLink.join_framing_right (P.isHalfLink.isApart_join Q.isHalfLink) _).trans
      (SpatialFramedLink.join_framing_right (P.isHalfLink.isApart_cutMirror Q.isHalfLink) j)⟩

/-- A point of the second copy on a belt disc. -/
def meridianPoint (δ₂ : ℝ) (i : Fin g) (w : ℂ) : (doubleGluing g).Space :=
  beltTube g i (tubeCover (turnTube (0, squeeze δ₂ w)))

/-- A filling glued to the reverse of another is surgery on the squeezed tubes about the doubled
link, the belt discs missing the inner tubes in both copies. -/
theorem exists_doubledGluing (N : ClosedOrientedManifold 3)
    (κ : N.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (x.comp y.reverse).carrier)
    (hκ : IsOrientationPreserving N.orientation (x.comp y.reverse).orientation κ) :
    ∃ δ₂ δ : ℝ, 0 < δ₂ ∧ 0 < δ ∧
      (doubledLink P.isHalfLink Q.isHalfLink).toLink.HasTubeFramings (P.doubledTube Q δ₂ δ)
        (doubledLink P.isHalfLink Q.isHalfLink).framingNumber ∧
      (∀ i w j z, meridianPoint δ₂ i w ≠ upperCopy g (P.innerTube j (z, 0))) ∧
      (∀ i w j z, meridianPoint δ₂ i w ≠ lowerCopy g (Q.innerTube j (z, 0))) ∧
      ∃ ψ σ, (doubledLink P.isHalfLink Q.isHalfLink).toLink.IsSurgeryGluing N.orientation
        (P.doubledTube Q δ₂ δ) ψ σ := by
  obtain ⟨C₀, κ₀, hκ₀⟩ := (standardDouble g).exists_closedOrientedManifold_diffeomorph
  obtain ⟨ρ, φ, H⟩ := P.exists_isSurgeryExchange Q κ₀ hκ₀ κ hκ
  have gF := isSurgeryGluing_cutCircles g κ₀ hκ₀
  set θ := P.bothTubes Q κ₀.symm
  have hθl : ∀ i p, θ (Fin.castAdd _ i) p = κ₀.symm (upperCopy g (P.innerTube i (tubeCover p))) :=
    fun i p => congrFun (Fin.append_left ..) p
  have hθr : ∀ j (p : ℝ × ℂ), θ (Fin.natAdd _ j) p =
      κ₀.symm (lowerCopy g (Q.innerTube j (tubeCover (-p.1, p.2)))) :=
    fun j p => congrFun (Fin.append_right ..) p
  have hψl : ∀ i p, (κ₀.symm ∘ cutPoint g) (toSphereThree (P.tube i p)) =
      θ (Fin.castAdd _ i) p := fun i p =>
    ((congrArg κ₀.symm (P.cutPoint_tube i p)).trans (hθl i p).symm)
  have hψr : ∀ j p, (κ₀.symm ∘ cutPoint g) (toSphereThree (Q.mirrorTube j p)) =
      θ (Fin.natAdd _ j) p := fun j p =>
    ((congrArg κ₀.symm (Q.cutPoint_mirrorTube j p).2).trans (hθr j p).symm)
  have hd : ∀ a t, ∃ v ∉ (cutCircles (cutAxis g)).toLink.image,
      (κ₀.symm ∘ cutPoint g) (toSphereThree v) = θ a (t, 0) := fun a t => by
    induction a using Fin.addCases with
    | left i => exact ⟨_, notMem_image_cutCircles g (P.mem_offCircles i _), hψl i _⟩
    | right j => exact ⟨_, notMem_image_cutCircles g (Q.cutPoint_mirrorTube j _).1, hψr j _⟩
  obtain ⟨δ, δ₂, T, σT, hδ, hδ₂, hT, G, hl, hr, hout, -, -⟩ := gF.exists_combinedGluing H hd
  have hgF := gF.isSurgeryExchange
  have hcF := gF.tubes.tubeCores_toSphereThree
  have hoff : ∀ v, cutTurn (toSphereThree v) ∈ offCircles g →
      toSphereThree v ∈ (tubeCores fun i p => toSphereThree (cutTube g i p))ᶜ := fun v hv hm => by
    obtain ⟨u, hu, e⟩ := hcF.subset hm
    exact notMem_image_cutCircles g hv (toSphereThree_injective e ▸ hu)
  have hinj : ∀ a v (p : ℝ × ℂ), cutTurn (toSphereThree v) ∈ offCircles g →
      (κ₀.symm ∘ cutPoint g) (toSphereThree v) = θ a (p.1, squeeze δ p.2) →
      T (Fin.natAdd _ a) p = v := fun a v p hv e => by
    refine toSphereThree_injective (hgF.injOn ?_ (hoff v hv) ((hr a p).trans e.symm))
    intro hm
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    have h2 := (hT.eq_imp (Fin.castAdd _ i) (Fin.natAdd _ a) (t, 0) p (by
      rw [hl]
      simpa [squeeze_zero] using toSphereThree_injective ht)).1
    have hv := congrArg Fin.val h2
    simp at hv
    omega
  have hT' : T = P.doubledTube Q δ₂ δ := by
    funext a p
    induction a using P.forall_doubledIndex Q with
    | h₀ i => exact (hl i p).trans (congrFun (P.doubledTube_circleIndex Q δ₂ δ i) p).symm
    | h₁ i =>
      rw [P.doubledTube_upperIndex Q δ₂ δ i]
      exact hinj _ _ p (P.mem_offCircles i _) (hψl i _)
    | h₂ j =>
      rw [P.doubledTube_lowerIndex Q δ₂ δ j]
      exact hinj _ _ p (Q.cutPoint_mirrorTube j _).1 (hψr j _)
  subst hT'
  set D := doubledLink P.isHalfLink Q.isHalfLink
  have hD : D.toLink.IsOpenTubeFamily (P.doubledTube Q δ₂ δ) :=
    { smooth := hT.contDiff
      periodic := hT.periodic
      deriv_bijective := hT.bijective_fderiv
      eq_imp := hT.eq_imp
      core := fun a t => by
        induction a using P.forall_doubledIndex Q with
        | h₀ i =>
          rw [P.doubledTube_circleIndex Q δ₂ δ i]
          simp only [squeeze_zero, cutTube_zero]
          exact (congrFun (P.doubledLink_circleIndex Q i).1 t).symm
        | h₁ i =>
          rw [P.doubledTube_upperIndex Q δ₂ δ i]
          simp only [squeeze_zero, P.tubes.core]
          exact (congrFun (P.doubledLink_upperIndex Q i).1 t).symm
        | h₂ j =>
          rw [P.doubledTube_lowerIndex Q δ₂ δ j]
          simp only [squeeze_zero]
          exact (Q.isOpenTubeFamily_mirrorTube.core j t).trans
            (congrFun (P.doubledLink_lowerIndex Q j).1 t).symm }
  refine ⟨δ₂, δ, hδ₂, hδ, Link.hasTubeFramings_of_hasPushOffLinking hD fun a => ?_,
    fun i w j z e => ?_, fun i w j z e => ?_, φ ∘ κ₀.symm ∘ cutPoint g, _,
    hD.isSurgeryGluing_of_isSurgeryExchange G⟩
  · induction a using P.forall_doubledIndex Q with
    | h₀ i =>
      have h := ((hasTubeFramings_cutTube g).shrink (δ := fun _ => δ₂)
        fun _ => hδ₂).hasPushOffLinking i
      obtain ⟨hc, hf⟩ := P.doubledLink_circleIndex Q i
      rw [SpatialFramedLink.framingNumber_eq_of_eq hc hf]
      show HasPushOffLinking _ (fun t => fderiv ℝ (P.doubledTube Q δ₂ δ _) (t, 0) (0, 1)) _
      rw [P.doubledTube_circleIndex Q δ₂ δ i, hc]
      exact h
    | h₁ i =>
      have h := (P.hasTubeFramings.shrink (δ := fun _ => δ) fun _ => hδ).hasPushOffLinking i
      obtain ⟨hc, hf⟩ := P.doubledLink_upperIndex Q i
      rw [SpatialFramedLink.framingNumber_eq_of_eq hc hf]
      show HasPushOffLinking _ (fun t => fderiv ℝ (P.doubledTube Q δ₂ δ _) (t, 0) (0, 1)) _
      rw [P.doubledTube_upperIndex Q δ₂ δ i, hc]
      exact h
    | h₂ j =>
      have h := (Q.hasTubeFramings_mirrorTube.shrink (δ := fun _ => δ)
        fun _ => hδ).hasPushOffLinking j
      obtain ⟨hc, hf⟩ := P.doubledLink_lowerIndex Q j
      rw [SpatialFramedLink.framingNumber_eq_of_eq hc hf]
      show HasPushOffLinking _ (fun t => fderiv ℝ (P.doubledTube Q δ₂ δ _) (t, 0) (0, 1)) _
      rw [P.doubledTube_lowerIndex Q δ₂ δ j, hc]
      exact h
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z :=
      ⟨_, congrArg Prod.fst (Link.tubeCover_arg z 0)⟩
    exact (hout i (0, w)).1 (mem_iUnion.2 ⟨Fin.castAdd _ j, t,
      (hθl j (t, 0)).trans (congrArg κ₀.symm e.symm)⟩)
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z :=
      ⟨_, congrArg Prod.fst (Link.tubeCover_arg z 0)⟩
    refine (hout i (0, w)).1 (mem_iUnion.2 ⟨Fin.natAdd _ j, -t,
      (hθr j (-t, 0)).trans ?_⟩)
    rw [neg_neg]
    exact congrArg κ₀.symm e.symm

/-- The tubes about the doubled link are positive. -/
theorem preservesOrientationAt_doubledTube {δ₂ δ : ℝ} (hδ₂ : 0 < δ₂) (hδ : 0 < δ)
    (a : Fin (doubledLink P.isHalfLink Q.isHalfLink).numComponents) :
    PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
      (P.doubledTube Q δ₂ δ a) 0 := by
  have key : ∀ (f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) {ε : ℝ}, 0 < ε → ContDiff ℝ ∞ f →
      PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) f 0 →
      PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
        (fun p => f (p.1, squeeze ε p.2)) 0 := fun f ε hε hf h => by
    have h0 : ((0 : ℝ × ℂ).1, squeeze ε (0 : ℝ × ℂ).2) = 0 := by simp [squeeze_zero]
    exact PreservesOrientationAt.comp (g := f) (h0.symm ▸ h)
      (preservesOrientationAt_squeeze_zero hε)
      (hf.differentiable (by simp) _).mdifferentiableAt
      ((isLocalDiffeomorphAt_squeeze hε 0).mdifferentiableAt (by simp))
  induction a using P.forall_doubledIndex Q with
  | h₀ i =>
    rw [P.doubledTube_circleIndex Q δ₂ δ i]
    exact key _ hδ₂ ((isTubeSystem_cutTube g).contDiff i) (preservesOrientationAt_cutTube g i 0)
  | h₁ i =>
    rw [P.doubledTube_upperIndex Q δ₂ δ i]
    exact key _ hδ (P.tubes.smooth i) (P.positive i 0)
  | h₂ j =>
    rw [P.doubledTube_lowerIndex Q δ₂ δ j]
    exact key _ hδ (Q.isTubeSystem_mirrorTube.contDiff j)
      (Q.preservesOrientationAt_mirrorTube j 0)

/-- A filling glued to the reverse of another is integral surgery on the doubled link. -/
theorem isIntegralSurgery_doubledLink (N : ClosedOrientedManifold 3)
    (κ : N.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (x.comp y.reverse).carrier)
    (hκ : IsOrientationPreserving N.orientation (x.comp y.reverse).orientation κ) :
    (doubledLink P.isHalfLink Q.isHalfLink).toLink.IsIntegralSurgery
      (doubledLink P.isHalfLink Q.isHalfLink).framingNumber N.orientation := by
  obtain ⟨δ₂, δ, -, -, hf, -, -, ψ, σ, hg⟩ := P.exists_doubledGluing Q N κ hκ
  exact ⟨_, ψ, σ, hf, hg⟩

end DoubleModel.HalfPresentation

end Canon

end
