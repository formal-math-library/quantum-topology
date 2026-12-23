/-
Boxes of a presented manifold lifted to space along the surgery map.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.BoxChart
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.Drawing

/-!
# Lifts along the surgery map of a presentation

The surgery map of a presentation of a closed filling, read from space off the link, is an
orientation preserving parametrisation of an open set whose complement lies on finitely many
curves.  A box that a diffeomorphism moves into this open set lifts to a box of space.

## Main definitions

* `ShortProofs.SurgeryHQFT.spaceSurgery`: the surgery map read from space.
* `ShortProofs.SurgeryHQFT.offLink`: the points of space off the link.
* `ShortProofs.SurgeryHQFT.spaceLift`: a map into the manifold lifted.

## Main results

* `ShortProofs.SurgeryHQFT.exists_curves_spaceSurgery`: what is not reached from space.
* `ShortProofs.SurgeryHQFT.isSpaceBox_spaceLift`: lifted boxes.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The surgery map of a presentation read from space. -/
def spaceSurgery (v : EuclideanSpace ℝ (Fin 3)) : P.bare.W :=
  Q.surgery (Knot.stereoInv v)

/-- The points of space off the link of a presentation. -/
def offLink : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ∀ c s, Q.link c s ≠ v}

/-- A map into the manifold, lifted to space where it is reached from it. -/
def spaceLift {α : Type*} (g : α → P.bare.W) (a : α) : EuclideanSpace ℝ (Fin 3) :=
  invFunOn (spaceSurgery Q) (offLink Q) (g a)

/-- Off the link means in the complement of the link of the sphere. -/
theorem mem_offLink_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ offLink Q ↔ Knot.stereoInv v ∈ Q.link.toSphere.complement := by
  rw [Knot.Link.mem_complement]
  exact ⟨fun h c s e => h c s (Knot.stereoInv_injective e),
    fun h c s e => h c s (congrArg Knot.stereoInv e)⟩

/-- The points off the link form an open set. -/
theorem isOpen_offLink : IsOpen (offLink Q) := by
  rw [show offLink Q = Knot.stereoInv ⁻¹' (Q.link.toSphere.complement : Set _) from
    Set.ext fun v => mem_offLink_iff Q]
  exact Q.link.toSphere.complement.2.preimage Knot.contMDiff_stereoInv.continuous

/-- The surgery map is one to one off the link. -/
theorem injOn_spaceSurgery : InjOn (spaceSurgery Q) (offLink Q) := fun _ hv _ hv' e =>
  Knot.stereoInv_injective
    (Q.isSurgeryMap.injOn ((mem_offLink_iff Q).1 hv) ((mem_offLink_iff Q).1 hv') e)

/-- A point off the link is the lift of its image. -/
theorem spaceLift_eq {α : Type*} {g : α → P.bare.W} {a : α} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ offLink Q) (e : spaceSurgery Q v = g a) : spaceLift Q g a = v := by
  rw [spaceLift, ← e]
  exact (injOn_spaceSurgery Q).leftInvOn_invFunOn hv

/-- **What the surgery map does not reach from space** lies on finitely many curves. -/
theorem exists_curves_spaceSurgery :
    ∃ γ : Option (Fin Q.components) → ℝ → P.bare.W,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (γ i)) ∧
      (spaceSurgery Q '' offLink Q)ᶜ ⊆ ⋃ i, range (γ i) := by
  obtain ⟨-, -, core, r, s, -, -, -, hcore, -, hcov, -, hglue, -, -⟩ := Q.isSurgeryMap
  refine ⟨fun c t => c.elim (Q.surgery Knot.spherePole) fun c => core c (t, 0), fun c => ?_,
    fun y hy => ?_⟩
  · cases c with
    | none => exact contMDiff_const
    | some c => exact (hcore c).comp (contDiff_id.prodMk contDiff_const).contMDiff
  -- what comes from the sphere and not from space is the image of the pole
  have hpole : ∀ z ∈ Q.link.toSphere.complement, Q.surgery z = y → y = Q.surgery Knot.spherePole :=
    fun z hz e => by
      by_contra hne
      have hz' := Knot.stereoInv_stereoProj_of_ne_spherePole fun h => hne (h ▸ e.symm)
      exact hy ⟨_, (mem_offLink_iff Q).2 (hz'.symm ▸ hz), (congrArg Q.surgery hz').trans e⟩
  refine mem_iUnion.2 ?_
  rcases (hcov ▸ mem_univ y : y ∈ _) with ⟨z, hz⟩ | hc
  · exact ⟨none, 0, (hpole z z.2 hz).symm⟩
  obtain ⟨c, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hc
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨some c, t, rfl⟩
  have hz := Q.tube.mem_complement c (((1 : ℤ) : ℝ) * w.arg + (s c : ℝ) * t)
    (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
      (((0 : ℤ) * w.arg + (r c : ℝ) * t : ℝ) : ℂ) * Complex.I))
  exact ⟨none, 0, (hpole _ hz ((hglue c ⟨_, hz⟩ t (Real.log ‖w‖) w.arg rfl).trans
    (congrArg (fun u => core c (t, u)) (Complex.exp_log hw)))).symm⟩

variable (h : IsEmpty P.surface.M)

include h in
/-- **The surgery map read from space** is an oriented local diffeomorphism off the link. -/
theorem spaceSurgery_localDiffeomorph {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ offLink Q) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (spaceSurgery Q) v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt P.bare.orientation.toOrientation
        (spaceSurgery Q) v := by
  have h₀ : IsEmpty P.bare.base₀.M := P.isEmpty₀
  have h₁ : IsEmpty P.bare.base₁.M := h
  have hW : BoundarylessManifold (𝓡∂ (2 + 1)) P.bare.W :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty
      (by rw [← P.bare.range_union, range_eq_empty, range_eq_empty, union_empty])
  obtain ⟨-, -, -, -, -, -, hgs, ⟨oU, hoU, hgo⟩, -⟩ := Q.isSurgeryMap
  have hσd : ∀ y ∈ Q.link.toSphere.complement, ContMDiffAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ Q.surgery y ∧
      (Manifold.sphereOrientation 3).PreservesAt P.bare.orientation.toOrientation Q.surgery y :=
    fun y hy => by
      have h1 : ContMDiffAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ Q.surgery y :=
        contMDiffAt_subtype_iff.1 (hgs (⟨y, hy⟩ : Q.link.toSphere.complement))
      exact ⟨h1, Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
        (hoU (⟨y, hy⟩ : Q.link.toSphere.complement)) (hgo ⟨y, hy⟩) (h1.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))⟩
  obtain ⟨h1, h2⟩ := hσd _ ((mem_offLink_iff Q).1 hv)
  have h3 : (Manifold.Orientation.euclidean 3).PreservesAt P.bare.orientation.toOrientation
      (spaceSurgery Q) v :=
    h2.comp (Knot.preserves_stereoInv v) (h1.mdifferentiableAt (by simp))
      (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt h3), h3⟩
  filter_upwards [(isOpen_offLink Q).mem_nhds hv] with z hz
  exact (hσd _ ((mem_offLink_iff Q).1 hz)).1.comp z
    Knot.contMDiff_stereoInv.contMDiffAt

include h in
/-- The part reached from space is open. -/
theorem isOpen_image_spaceSurgery : IsOpen (spaceSurgery Q '' offLink Q) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_offLink Q) fun _ hv =>
    (spaceSurgery_localDiffeomorph Q h hv).1

include h in
/-- The inverse of the surgery map is continuous. -/
theorem continuousOn_invFunOn_spaceSurgery :
    ContinuousOn (invFunOn (spaceSurgery Q) (offLink Q)) (spaceSurgery Q '' offLink Q) := by
  rintro _ ⟨v, hv, rfl⟩
  exact (Manifold.isLocalDiffeomorphAt_invFunOn (isOpen_offLink Q) (injOn_spaceSurgery Q) hv
    (spaceSurgery_localDiffeomorph Q h hv).1).contMDiffAt.continuousAt.continuousWithinAt

include h in
/-- **Lifted boxes.**  A box that an orientation preserving diffeomorphism moves into the part
reached from space lifts to a box of space off the link. -/
theorem isSpaceBox_spaceLift
    {Φ : P.bare.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P.bare.W}
    (hΦ : P.bare.orientation.toOrientation.Preserves P.bare.orientation.toOrientation Φ)
    {e : ℝ × ℝ × ℝ → P.bare.W} (he : IsBoxEmbedding P.bare.toCobordism e)
    (hin : ∀ q ∈ box, Φ (e q) ∈ spaceSurgery Q '' offLink Q) :
    IsSpaceBox (spaceLift Q fun q => Φ (e q)) ∧ ∀ᶠ q in 𝓝ˢ box,
      spaceLift Q (fun q => Φ (e q)) q ∈ offLink Q ∧
        e q = Φ.symm (spaceSurgery Q (spaceLift Q (fun q => Φ (e q)) q)) := by
  have h₀ : IsEmpty P.bare.base₀.M := P.isEmpty₀
  have h₁ : IsEmpty P.bare.base₁.M := h
  have hW : BoundarylessManifold (𝓡∂ (2 + 1)) P.bare.W :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty
      (by rw [← P.bare.range_union, range_eq_empty, range_eq_empty, union_empty])
  obtain ⟨U, hU, hbU, hei, hel⟩ := IsBoxEmbedding.exists_localDiffeomorph he
  set F := spaceSurgery Q
  set A := offLink Q
  have hFl : ∀ v ∈ A, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ F v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt P.bare.orientation.toOrientation F v :=
    fun v hv => spaceSurgery_localDiffeomorph Q h hv
  set V : Set (ℝ × ℝ × ℝ) := U ∩ (fun q => Φ (e q)) ⁻¹' (F '' A)
  have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (Φ.continuous.continuousAt.comp (x := q)
      (hel q hq).1.contMDiffAt.continuousAt).continuousWithinAt) hU (isOpen_image_spaceSurgery Q h)
  set f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := spaceLift Q fun q => Φ (e q)
  have hfA : ∀ q ∈ V, f q ∈ A ∧ F (f q) = Φ (e q) := fun q hq => invFunOn_pos hq.2
  have hfl : ∀ q ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f q ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
        (Manifold.Orientation.euclidean 3) f q := fun q hq => by
    obtain ⟨hqA, hqF⟩ := hfA q hq
    have hl := Manifold.isLocalDiffeomorphAt_invFunOn (isOpen_offLink Q) (injOn_spaceSurgery Q)
      hqA (hFl _ hqA).1
    have hp : P.bare.orientation.toOrientation.PreservesAt (Manifold.Orientation.euclidean 3)
        (invFunOn F A) (F (f q)) := by
      refine Manifold.Orientation.PreservesAt.of_comp_right (hFl _ hqA).2 ?_
        (hl.mdifferentiableAt (by simp)) ((hFl _ hqA).1.mdifferentiableAt (by simp))
      exact (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_offLink Q).mem_nhds hqA) fun z hz =>
          ((injOn_spaceSurgery Q).leftInvOn_invFunOn hz).symm)
    change spaceSurgery Q (f q) = _ at hqF
    simp only [F, A] at hl hp hqF
    rw [hqF] at hl hp
    have hΦe : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Φ ∘ e) q :=
      Φ.contMDiff.contMDiffAt.comp q (hel q hq.1).1.contMDiffAt
    exact ⟨ContMDiffAt.comp (g := invFunOn F A) q hl.contMDiffAt hΦe,
      Manifold.Orientation.PreservesAt.comp (f := Φ ∘ e) (x := q) hp
        ((hΦ (e q)).comp (hel q hq.1).2 (Φ.mdifferentiable (by simp) _)
          ((hel q hq.1).1.mdifferentiableAt (by simp)))
        (hl.mdifferentiableAt (by simp)) (hΦe.mdifferentiableAt (by simp))⟩
  refine ⟨⟨V, hV, fun q hq => ⟨hbU hq, hin q hq⟩,
    fun q hq => (hfl q hq).1.contDiffAt.contDiffWithinAt, fun q hq q' hq' hqq => ?_,
    fun q hq => (hfl q hq).2⟩, eventually_of_mem
      (hV.mem_nhdsSet.2 fun q hq => ⟨hbU hq, hin q hq⟩) fun q hq => ⟨(hfA q hq).1, ?_⟩⟩
  · exact hei hq.1 hq'.1 (Φ.injective
      ((hfA q hq).2.symm.trans ((congrArg F hqq).trans (hfA q' hq').2)))
  · rw [(hfA q hq).2]
    exact (Φ.symm_apply_apply _).symm

end ShortProofs.SurgeryHQFT

end
