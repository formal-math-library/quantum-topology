/-
Tests for cobordisms of linked balls and the category of linked balls.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.FoamCategories.Ball.Coordinates
import Canon.Lemmas.FoamCategories.Ball.AnnuliSigns
import Canon.Lemmas.FoamCategories.Ball.EmptySurface
import Canon.Lemmas.FoamCategories.Ball.FramedCylinder
import Canon.Lemmas.FoamCategories.Ball.RadialCobordism
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.FoamCategories.Ball.StraightenedComposite
import Canon.Lemmas.FoamCategories.Ball.Witnesses.BentFraming
import Canon.Knot.Standard
import Canon.Lemmas.FloerLinks.Ball.CompositeExists
import Canon.Lemmas.FloerLinks.Ball.Shell
import Canon.Lemmas.FloerLinks.BallCoordinates.NestedBalls
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Agree
import Canon.Lemmas.KhovanovStudies.Ball.AnyPosition
import Canon.Lemmas.Lasagna.Pointless
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherNotions.LinkedBalls.Exchange
import Canon.Lemmas.FurtherNotions.LinkedBalls.FramedCylinders
import Canon.Lemmas.FurtherNotions.LinkedBalls.OuterIsotopy
import Canon.Lemmas.FurtherNotions.LinkedBalls.RelativeBoundary
import Canon.Lemmas.FurtherNotions.RadialUnits
import Mathlib.CategoryTheory.Types.Basic
import Canon.Lemmas.FurtherNotions.LinkedBalls.Carried
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Equivalence
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.InnerBall
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.TurnedEnds
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Turned

/-!
# Tests for cobordisms of linked balls

* The halved ball with nothing, or with a small 2-sphere, in the shell is a cobordism of bare
  balls.  The identity is none, and neither is halving followed by a reflection.
* A surface meets the two spheres in the two links, and contains them; none enters the inner ball.
* The annulus from the unknot does not end in the reversed unknot.
* Twisting the shell gives an equivalent cobordism with another surface; an empty surface is not
  equivalent to a sphere.  Every cobordism is equivalent to one with the inner ball anywhere else,
  but not relative to both spheres.
* Isotopies fix the points of the spheres alone.  They can turn an annulus about its ends, and it
  does not matter what a cobordism does inside the inner ball.
* The composite of two halvings is quartering, with the surface of the inner one carried in.
  Each piece of any composite stays on its side of the middle sphere and keeps its orientation
  there.
* Two cylinders over a link that meet at an angle in the middle sphere have the long cylinder as a
  composite, while their bare union is no surface: straightening is needed.
* Near the outer sphere a composite is its outer piece and near the inner ball its inner one, so
  straightening does not turn these ends: a cylinder isotopic to one of the pieces relative to both
  spheres need not have the same composites.
* Two straightenings of one pair give different, equivalent composites.
* Equivalence is an equivalence relation.  Equivalent morphisms are one cobordism in `ℝ³ × I`:
  in coordinates with the same identifications of the two spheres they read as the same one.
* Every linked ball has a cylinder.  The radial annuli over a link are one, and the cylinders are
  the cobordisms that read as the product over a link of `ℝ³` in coordinates that identify both ends
  in the same way.  A sphere in the shell is none, and neither are radial annuli with the inner ball
  glued in after half a turn that exchanges two circles.
* The relations on words identify isotopic cobordisms, two in a row with a composite, and the annuli
  over a link with the empty word.  They do not identify a sphere with nothing.
* In the category the cylinders are the identities, every morphism is the class of a cobordism, and
  its inner ball can be put in any position.  Two cobordisms have one class if a diffeomorphism of
  their regions that is the identity on both spheres carries one oriented surface to the other.
* The category does not collapse: a class remembers whether the surface is empty and which
  components of the two links it joins, so the exchange of two circles is no identity.
* Composites with cylinders are equivalent to what they were over every link cobordism of space.
  The composites and the unit law alone identify equivalent cobordisms.
* Framed cobordisms: every framed link of `ℝ³` has one.  A framing has one vector at each point and
  is nowhere tangent to the surface; it ends in framings of the two links that are tangent to the
  spheres.  Equivalences, composites and cylinders keep the framing, so two framings of one annulus
  are not equivalent.  Without framings a cobordism is its embedding and its surface.
* Framed cobordisms have a composite whenever their framings of the middle link agree, even if these
  meet in a bend there, so every morphism of the framed category is the class of a framed cobordism.
  This category has the framed cylinders as identities, does not collapse and maps to the unframed
  one.
-/

namespace FoamCat.Cobordism.Sanity

open scoped Manifold ContDiff Topology
open CategoryTheory Metric Module Manifold Set FoamCat.UnitBall FoamCat.BareShell

noncomputable section

/-- A cobordism of bare balls along a concentric ball of radius `r`. -/
def shell (e : Pt → Pt) (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 1 / 2)
    (hsm : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ e) (hinj : Function.Injective e)
    (hpr : orientation.Preserves orientation e) (hrange : range e ⊆ (𝓡∂ 4).interior Pt)
    (hint : e '' (𝓡∂ 4).interior Pt = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ < r})
    (hbd : e '' (𝓡∂ 4).boundary Pt = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ = r})
    (S : OrientedSurface (𝓡∂ 4) Pt) (hSb : S.boundary = ∅)
    (hS : ∀ q ∈ S.carrier, r + 1 / 16 ≤ ‖(q : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≤ 15 / 16) :
    BallCobordism BareShell.ball BareShell.ball where
  embedding := e
  contMDiff_embedding' := hsm
  injective_embedding' := hinj
  preserves_embedding' := hpr
  range_subset_interior' := hrange
  surface := S
  surface_subset' := fun q hq h => by
    have h' : ‖val (q : Pt)‖ < r := hint.le h
    exact absurd h' (not_lt.2 (le_trans (by linarith) (hS q hq).1))
  boundary_eq' := by
    refine hSb.trans (eq_empty_of_forall_notMem ?_).symm
    rintro q (hq | ⟨y, hy, -⟩)
    · exact (mem_iUnion.1 hq).elim fun i _ => i.elim0
    · exact (mem_iUnion.1 hy).elim fun i _ => i.elim0
  collar_outer' := by
    obtain ⟨ε, c, h0, hs, hi, hb, h1, h2, h3, h4⟩ :=
      exists_outer_collar hr (fun q hq => (hS q hq).2)
    refine ⟨ε, c, h0, hs, hi, hb, h1.trans boundary_eq.symm, ?_, ?_, ?_, fun p i => i.elim0⟩
    · exact hint.symm ▸ h2
    · exact fun x hx => hint.symm ▸ h3 x ((isBoundaryPoint_iff x).1 hx)
    · exact h4.trans (eq_empty_of_forall_notMem fun q hq =>
        hq.elim fun y hy => hy.1.2.elim fun i _ => i.elim0).symm
  collar_inner' := by
    obtain ⟨ε, c, h0, hs, hi, hb, h1, h2, h3, h4⟩ :=
      exists_inner_collar hr0 hr (fun q hq => (hS q hq).1)
    refine ⟨ε, c, h0, hs, hi, hb, h1.trans hbd.symm, ?_, ?_, ?_, fun p i => i.elim0⟩
    · exact hint.symm ▸ h2
    · exact fun x hx => hint.symm ▸ h3 x (hbd.le hx)
    · exact h4.trans (eq_empty_of_forall_notMem fun q hq =>
        hq.elim fun y hy => hy.1.2.elim fun i _ => i.elim0).symm

/-- The halved ball with a given surface in the middle of the shell. -/
def halfShell (S : OrientedSurface (𝓡∂ 4) Pt) (hSb : S.boundary = ∅)
    (hS : ∀ q ∈ S.carrier, 9 / 16 ≤ ‖(q : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≤ 15 / 16) :
    BallCobordism BareShell.ball BareShell.ball :=
  shell half (1 / 2) (by norm_num) le_rfl contMDiff_half half_injective preserves_half
    range_half_subset image_half_interior image_half_boundary S hSb fun q hq =>
      ⟨by linarith [(hS q hq).1], (hS q hq).2⟩

/-- The quartered ball with a given surface in the shell. -/
def quarterShell (S : OrientedSurface (𝓡∂ 4) Pt) (hSb : S.boundary = ∅)
    (hS : ∀ q ∈ S.carrier, 5 / 16 ≤ ‖(q : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≤ 15 / 16) :
    BallCobordism BareShell.ball BareShell.ball :=
  shell quarter (1 / 4) (by norm_num) (by norm_num) (contMDiff_half.comp contMDiff_half)
    (half_injective.comp half_injective) preserves_quarter
    ((range_comp_subset_range half half).trans range_half_subset)
    image_quarter_interior image_quarter_boundary S hSb fun q hq =>
      ⟨by linarith [(hS q hq).1], (hS q hq).2⟩

/-- The halved ball with nothing in the shell. -/
def emptyShell : BallCobordism BareShell.ball BareShell.ball :=
  halfShell (emptySurface (𝓡∂ 4) Pt) rfl fun _ h => h.elim

/-- The halved ball with a small sphere in the shell. -/
def sphereShell : BallCobordism BareShell.ball BareShell.ball :=
  halfShell sphereSurface rfl fun q ⟨p, hp⟩ => by
    subst hp
    exact ⟨le_trans (by norm_num) (norm_sphereEmb p).1,
      (norm_sphereEmb p).2.trans (by norm_num)⟩

/-- The twisted small sphere. -/
def twistedSphere : OrientedSurface (𝓡∂ 4) Pt :=
  sphereSurface.mapImmersion (twist 1) (twist 1).contMDiff (twist 1).injective fun x =>
    ((twist 1).mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The halved ball with the twisted sphere in the shell. -/
def twistedShell : BallCobordism BareShell.ball BareShell.ball :=
  halfShell twistedSphere (image_empty _) fun q ⟨y, hy, hq⟩ => by
    obtain ⟨p, rfl⟩ := hy
    subst hq
    rw [norm_twist]
    exact ⟨le_trans (by norm_num) (norm_sphereEmb p).1,
      (norm_sphereEmb p).2.trans (by norm_num)⟩

/-- The small sphere carried into the halved ball. -/
def halvedSphere : OrientedSurface (𝓡∂ 4) Pt :=
  sphereSurface.mapImmersion half contMDiff_half half_injective fun x =>
    (bijective_mfderiv_half x).1

/-- The quartered ball with that sphere in the shell. -/
def compositeShell : BallCobordism BareShell.ball BareShell.ball :=
  quarterShell halvedSphere (image_empty _) fun q ⟨y, hy, hq⟩ => by
    obtain ⟨p, rfl⟩ := hy
    subst hq
    rw [coe_half, norm_half_smul]
    constructor <;> linarith [(norm_sphereEmb p).1, (norm_sphereEmb p).2]

/-- There is a cobordism of bare balls with the halved ball inside and no surface. -/
theorem exists_ballCobordism :
    ∃ f : BallCobordism BareShell.ball BareShell.ball, f.surface.carrier = ∅ ∧
      ∀ x : Pt, f.embedding x = half x :=
  ⟨emptyShell, rfl, fun _ => rfl⟩

/-- There is one with the small sphere, with its orientation, for a surface. -/
theorem exists_ballCobordism_sphere :
    ∃ f : BallCobordism BareShell.ball BareShell.ball, f.surface = sphereSurface :=
  ⟨sphereShell, rfl⟩

/-- The radial annulus over the unknot, oriented outwards and then along the knot, is a cobordism
from the ball with the unknot to itself. -/
theorem exists_ballCobordism_annulus :
    ∃ f : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot),
      f.surface = BallCobordism.radialSurface Knot.unknot :=
  ⟨BallCobordism.radial Knot.unknot, rfl⟩

/-- The identity of a ball is no embedding of a cobordism: it does not land in the interior. -/
theorem no_identity_cobordism :
    ¬ ∃ f : BallCobordism BareShell.ball BareShell.ball, ∀ x : Pt, f.embedding x = x := by
  rintro ⟨f, hf⟩
  have hp : retract (EuclideanSpace.single 3 1) ∈ (𝓡∂ 4).interior Pt :=
    (congrArg (fun z : Pt => z ∈ (𝓡∂ 4).interior Pt) (hf (retract (EuclideanSpace.single 3 1)))).mp
      (f.range_subset_interior' (mem_range_self _))
  rw [mem_interior_iff, coe_retract (by simp)] at hp
  simp at hp

/-- The exchange of the first two coordinates. -/
def swap01 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 4) 1)).toContinuousLinearEquiv

/-- It keeps the norm. -/
theorem norm_swap01 (x : EuclideanSpace ℝ (Fin 4)) : ‖swap01 x‖ = ‖x‖ :=
  LinearIsometryEquiv.norm_map _ x

/-- A reflection composed with halving is no embedding of a cobordism: orientations matter. -/
theorem no_reflected_cobordism :
    ¬ ∃ f : BallCobordism BareShell.ball BareShell.ball,
      ∀ x : Pt, f.embedding x = retract (swap01 (half x : EuclideanSpace ℝ (Fin 4))) := by
  rintro ⟨f, hf⟩
  let g : Pt → Pt := fun x => retract (swap01 (half x : EuclideanSpace ℝ (Fin 4)))
  have hg : orientation.Preserves orientation g :=
    (funext hf : f.embedding = g) ▸ f.preserves_embedding'
  have hgs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g :=
    (funext hf : f.embedding = g) ▸ f.contMDiff_embedding'
  let x₀ : Pt := retract 0
  let L : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y => swap01 ((1 / 2 : ℝ) • y)
  have e : val ∘ g = L ∘ val := funext fun x => by
    show (retract (swap01 (half x : EuclideanSpace ℝ (Fin 4))) : EuclideanSpace ℝ (Fin 4)) = _
    rw [coe_retract (by rw [norm_swap01]; exact norm_val_le _), coe_half]
    rfl
  have hL : Differentiable ℝ L := fun y => (swap01.differentiableAt).comp y
    (differentiableAt_id.const_smul (1 / 2 : ℝ))
  have h1 : orientation.PreservesAt (Orientation.euclidean 4) (val ∘ g) x₀ :=
    (Orientation.preserves_comap _ _ _ _ (g x₀)).comp (hg x₀)
      ((contMDiff_val (g x₀)).mdifferentiableAt (by simp)) ((hgs x₀).mdifferentiableAt (by simp))
  rw [e] at h1
  have h2 := Orientation.PreservesAt.of_comp_right (Orientation.preserves_comap _ _ _ _ x₀) h1
    (hL _).mdifferentiableAt ((contMDiff_val x₀).mdifferentiableAt (by simp))
  have h3 := Orientation.euclidean_preservesAt_iff_det_pos.1 h2
  have hd : (fun j : Fin 4 => fderiv ℝ L (val x₀) (EuclideanSpace.single j (1 : ℝ))) =
      fun j => (1 / 2 : ℝ) • (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (Equiv.swap (0 : Fin 4) 1 j) := by
    funext j
    have hL' : L = ⇑((swap01 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _)) := rfl
    rw [hL', ContinuousLinearMap.fderiv]
    simp [swap01]
  replace h3 := lt_of_lt_of_eq h3 (congrArg (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det hd)
  rw [AlternatingMap.map_smul_univ, show (fun j : Fin 4 =>
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Equiv.swap (0 : Fin 4) 1 j)) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ∘ ⇑(Equiv.swap (0 : Fin 4) 1) from rfl,
    AlternatingMap.map_perm, Basis.det_self,
    Equiv.Perm.sign_swap (by decide)] at h3
  norm_num at h3

open scoped RealInnerProductSpace in
/-- The annulus from the unknot does not end in the reversed unknot: the two links carry the
orientation that the surface gives its boundary. -/
theorem no_reversed_annulus :
    ¬ ∃ f : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot.reverse),
      f.surface = BallCobordism.radialSurface Knot.unknot := by
  rintro ⟨f, hf⟩
  obtain ⟨ε, c, hε, hc, -, -, hc0, -, -, -, hfr⟩ := f.collar_outer'
  let L := UnitBall.link Knot.unknot.reverse
  obtain ⟨⟨p, s⟩, ⟨-, hs⟩, hp⟩ := hc0.ge
    (UnitBall.link_subset_boundary Knot.unknot.reverse (mem_iUnion.2 ⟨0, 0, rfl⟩) :
      (𝓡∂ 4).IsBoundaryPoint (L 0 0))
  obtain rfl : s = 0 := hs
  have h := hfr p 0 0 hp
  rw [hf] at h
  change _ ∈ annuliFrames Knot.unknot at h
  have hrev : sphereCurve Knot.unknot.reverse 0 = fun t => sphereCurve Knot.unknot 0 (-t) := rfl
  have hy : (L 0 0 : EuclideanSpace ℝ (Fin 4)) = sphereCurve Knot.unknot 0 0 :=
    (congrFun hrev 0).trans (by rw [neg_zero])
  have hv : dVal (L 0 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (L 0) 0 (1 : ℝ)) =
      (-1 : ℝ) • deriv (sphereCurve Knot.unknot 0) 0 := by
    refine (dVal_mfderiv ((L.contMDiff 0).mdifferentiableAt (by simp)) _).trans ?_
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (sphereCurve Knot.unknot.reverse 0) 0 :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (1 : ℝ) = _
    rw [fderiv_apply_one_eq_deriv, hrev, deriv_comp_neg, neg_zero, neg_one_smul]
  have hpos := mul_inner_pos_of_mem_annuliFrames hy hv h
  have hle := inner_collar_nonpos hε hc (p := p)
    (by rw [show val (c (p, 0)) = val (L 0 0) from congrArg val hp]
        exact hy ▸ norm_sphereCurve _ _ _)
  refine absurd hle (not_le.2 ?_)
  replace hpos := hpos.trans_eq (congrArg (fun z => (-1 : ℝ) * ⟪sphereCurve Knot.unknot 0 0, z⟫)
    ((dVal (L 0 0)).map_smul (-1 : ℝ) _))
  rw [inner_smul_right, ← mul_assoc, show (-1 : ℝ) * (-1) = 1 by norm_num, one_mul] at hpos
  exact hpos.trans_eq (congrArg₂ (fun a b => ⟪a, b⟫) (hy.symm.trans (congrArg val hp.symm))
    (dVal_eq_of_eq hp.symm _))

/-- A surface has its boundary among its points. -/
theorem boundary_subset_carrier {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (S : OrientedSurface (𝓡∂ 4) W) : S.boundary ⊆ S.carrier := by
  obtain ⟨T, iT, h2, hc, cT, mT, oT, ι, -, -, -, e1, e2, -⟩ := S.exists_parametrization'
  rw [e1, e2]
  exact image_subset_range _ _

/-- Both links lie on the surface. -/
theorem links_subset_surface : ∀ (X Y : BallLink) {framed : Bool} (f : BallCobordism X Y framed),
    Y.link.carrier ∪ f.embedding '' X.link.carrier ⊆ f.surface.carrier := fun _ _ _ f =>
  f.boundary_eq' ▸ boundary_subset_carrier f.surface

/-- The boundary of the surface lies on the two spheres: the surface is properly embedded. -/
theorem boundary_subset_spheres : ∀ (X Y : BallLink) {framed : Bool} (f : BallCobordism X Y framed),
    f.surface.boundary ⊆
      (𝓡∂ 4).boundary Y.space ∪ f.embedding '' (𝓡∂ 4).boundary X.space := fun X Y _ f =>
  f.boundary_eq' ▸ union_subset_union Y.link_subset_boundary'
    (image_mono X.link_subset_boundary')

/-- The surface meets the outer sphere only in the link there. -/
theorem surface_inter_outer_sphere : ∀ (X Y : BallLink) {framed : Bool}
    (f : BallCobordism X Y framed) (x : Y.space),
    x ∈ (𝓡∂ 4).boundary Y.space → x ∈ f.surface.carrier → x ∈ Y.link.carrier :=
  fun _ _ _ f _ => f.mem_link_of_mem_boundary

/-- It meets the inner ball only in the image of the link there. -/
theorem surface_inter_inner_ball : ∀ (X Y : BallLink) {framed : Bool}
    (f : BallCobordism X Y framed) (x : X.space),
    f.embedding x ∈ f.surface.carrier → x ∈ X.link.carrier :=
  fun _ _ _ f _ => f.mem_link_of_embedding_mem

/-- A sphere inside the inner ball is the surface of no cobordism: surfaces lie in the region
between the balls. -/
theorem no_cobordism_surface_inside :
    ¬ ∃ f : BallCobordism BareShell.ball BareShell.ball,
      (∀ x : Pt, f.embedding x = half x) ∧ f.surface.carrier = half '' sphereSurface.carrier := by
  rintro ⟨f, he, hS⟩
  obtain ⟨q, hq⟩ := nonempty_sphereSurface
  refine f.surface_subset' (hS.ge (mem_image_of_mem half hq)) ⟨q, ?_, he q⟩
  obtain ⟨p, rfl⟩ := hq
  exact (mem_interior_iff _).2 ((norm_sphereEmb p).2.trans_lt (by norm_num))

/-- The twist fixes the halved ball. -/
theorem twist_half (t : ℝ) (y : Pt) : twist t (half y) = half y := by
  refine twist_eq_self t (Or.inl ?_)
  rw [coe_half, norm_half_smul]
  norm_num
  nlinarith [norm_val_le y, norm_nonneg (val y)]

/-- The constant family is an isotopy fixing everything. -/
theorem isIsotopyFixing_refl {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] (U : Set W) :
    IsIsotopyFixing U fun _ => Diffeomorph.refl (𝓡∂ 4) W ∞ :=
  ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩

/-- Equivalence is reflexive, with the inner sphere movable or fixed. -/
theorem equivalent_refl : ∀ (X Y : BallLink) {framed : Bool} (f : BallCobordism X Y framed)
    (rel : Bool), f.Equivalent f rel :=
  fun _ _ _ => AdditionalLemmas.LinkedBalls.Equivalent.refl

/-- The twist of the shell is an isotopy that fixes the outer sphere and the halved ball. -/
theorem isIsotopyFixing_twist : IsIsotopyFixing ((𝓡∂ 4).boundary Pt ∪ range half) twist := by
  refine ⟨contMDiff_twistFun, twist_zero, fun t x hx => ?_⟩
  rcases hx with hx | ⟨y, rfl⟩
  exacts [twist_eq_self t (Or.inr (by rw [(isBoundaryPoint_iff x).1 hx]; norm_num)), twist_half t y]

/-- The twist moves the small sphere. -/
theorem not_subset_twistedSphere : ¬ sphereSurface.carrier ⊆ twistedSphere.carrier := fun h => by
  obtain ⟨q, hq⟩ := nonempty_sphereSurface
  obtain ⟨y, ⟨p, rfl⟩, hy⟩ := h hq
  exact twist_sphereEmb_notMem p (hy ▸ hq)

/-- So it carries the halved ball with the small sphere to that with the twisted one. -/
theorem equivalent_twistedShell (rel : Bool) : sphereShell.Equivalent twistedShell rel :=
  ⟨twist, ⟨isIsotopyFixing_twist.1, twist_zero,
      fun t x hx => isIsotopyFixing_twist.2.2 t x (Or.inl hx)⟩,
    fun _ t x _ => twist_half t x, fun x _ => twist_half 1 x, rfl, rfl, by simp⟩

/-- Twisting the shell gives an equivalent cobordism with a different surface. -/
theorem exists_equivalent_ne :
    ∃ f g : BallCobordism BareShell.ball BareShell.ball,
      BallCobordism.Equivalent f g ∧ ¬ f.surface.carrier ⊆ g.surface.carrier :=
  ⟨sphereShell, twistedShell, equivalent_twistedShell false, not_subset_twistedSphere⟩

/-- The twist is an isotopy relative to both spheres. -/
theorem exists_rel_ne :
    ∃ f g : BallCobordism BareShell.ball BareShell.ball,
      f.Equivalent g true ∧ ¬ f.surface.carrier ⊆ g.surface.carrier :=
  ⟨sphereShell, twistedShell, equivalent_twistedShell true, not_subset_twistedSphere⟩

/-- Isotopies relative to both spheres fix their points alone, so they can turn a surface about its
ends: two annuli over the unknot are isotopic although they leave the inner sphere at different
angles, and the outer one too. -/
theorem exists_rel_turned :
    ∃ f g : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot),
      f.Equivalent g true ∧ f.embedding = g.embedding ∧
        (∃ p ∈ f.surface.frames, p.1.proj ∈ f.embedding '' (𝓡∂ 4).boundary Pt ∧
          p ∉ g.surface.frames) ∧
        ∃ p ∈ f.surface.frames, p.1.proj ∈ (𝓡∂ 4).boundary Pt ∧ p ∉ g.surface.frames := by
  have hT := AdditionalLemmas.LinkedBalls.isIsotopyFixing_endTurn
  have ho : ∀ y ∈ (𝓡∂ 4).boundary Pt, AdditionalLemmas.LinkedBalls.endTurn 1 y = y := fun y hy =>
    hT.2.2 1 y (Or.inl hy)
  have hi : ∀ y ∈ (𝓡∂ 4).boundary Pt, AdditionalLemmas.LinkedBalls.endTurn 1 (half y) = half y :=
    fun y hy => hT.2.2 1 _ (Or.inr (mem_image_of_mem half hy))
  let f := BallCobordism.radial Knot.unknot
  refine ⟨f, FurtherNotions.LinkedBalls.carry f f (AdditionalLemmas.LinkedBalls.endTurn 1) ho hi
      (AdditionalLemmas.LinkedBalls.image_interior_eq (f := f) _ ho hi),
    BallCobordism.equivalent_rel_iff.2 ⟨_, hT, fun _ _ => rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
  · obtain ⟨p, hp, hx, h⟩ := AdditionalLemmas.LinkedBalls.exists_notMem_image_endTurn (Or.inl rfl)
    exact ⟨p, hp, image_half_boundary.ge hx, h⟩
  · obtain ⟨p, hp, hx, h⟩ := AdditionalLemmas.LinkedBalls.exists_notMem_image_endTurn (Or.inr rfl)
    exact ⟨p, hp, (isBoundaryPoint_iff _).2 hx, h⟩

/-- An isotopy relative to both spheres leaves the inner sphere where it is, point by point. -/
theorem embedding_eq_of_rel : ∀ (X Y : BallLink) {framed : Bool} (f g : BallCobordism X Y framed),
    f.Equivalent g true → ∀ x ∈ (𝓡∂ 4).boundary X.space, f.embedding x = g.embedding x :=
  fun _ _ _ _ _ h _ => AdditionalLemmas.LinkedBalls.Equivalent.embedding_eq h

/-- Equivalence is symmetric: run the isotopy backwards. -/
theorem equivalent_symm : ∀ (X Y : BallLink) {framed : Bool} (f g : BallCobordism X Y framed)
    (rel : Bool), f.Equivalent g rel → g.Equivalent f rel :=
  fun _ _ _ _ _ _ => AdditionalLemmas.LinkedBalls.Equivalent.symm

/-- Equivalence is transitive: run the two isotopies together. -/
theorem equivalent_trans : ∀ (X Y : BallLink) {framed : Bool} (f g h : BallCobordism X Y framed)
    (rel : Bool), f.Equivalent g rel → g.Equivalent h rel → f.Equivalent h rel :=
  fun _ _ _ _ _ _ _ => AdditionalLemmas.LinkedBalls.Equivalent.trans

/-- An equivalence can put the inner ball anywhere: every cobordism is equivalent to one that embeds
it as any other cobordism does. -/
theorem exists_equivalent_any_position : ∀ (X Y : BallLink) (f h : BallCobordism X Y),
    ∃ g : BallCobordism X Y, (∀ x, g.embedding x = h.embedding x) ∧ f.Equivalent g :=
  fun _ _ f h => (KhovanovStudies.Ball.exists_equivalent_embedding_eq f h.contMDiff_embedding'
    h.injective_embedding' h.preserves_embedding' h.range_subset_interior').imp fun _ hg =>
      ⟨hg.1, hg.2.equivalent⟩

/-- So the inner sphere can move: the halved ball can be shrunk to the quartered one. -/
theorem exists_equivalent_moved :
    ∃ f g : BallCobordism BareShell.ball BareShell.ball,
      f.Equivalent g ∧ ∃ x ∈ (𝓡∂ 4).boundary Pt, f.embedding x ≠ g.embedding x := by
  obtain ⟨g, hg, h⟩ := exists_equivalent_any_position _ _ emptyShell compositeShell
  have hx : val (retract (EuclideanSpace.single 3 1)) = EuclideanSpace.single 3 1 :=
    coe_retract (by simp)
  refine ⟨emptyShell, g, h, retract (EuclideanSpace.single 3 1),
    (isBoundaryPoint_iff _).2 (by rw [hx]; simp), fun e => ?_⟩
  have e' : retract (EuclideanSpace.single 3 1) = half (retract (EuclideanSpace.single 3 1)) :=
    half_injective (e.trans (hg _))
  have hn := congrArg (fun x : Pt => ‖val x‖) e'
  change ‖val _‖ = ‖val (half _)‖ at hn
  rw [coe_half, norm_half_smul, hx] at hn
  norm_num at hn

/-- The inner ball stands for a hole: what an embedding does inside it does not matter.  Two
cobordisms with one surface are equivalent if they embed the inner sphere in the same way. -/
theorem equivalent_of_eq_on_inner_sphere : ∀ (X Y : BallLink) {framed : Bool}
    (f g : BallCobordism X Y framed),
    (∀ x ∈ (𝓡∂ 4).boundary X.space, f.embedding x = g.embedding x) → f.surface = g.surface →
      f.framing = g.framing → f.Equivalent g true := fun _ _ _ _ _ he hs hn =>
  ⟨fun _ => Diffeomorph.refl _ _ _, isIsotopyFixing_refl _, fun _ _ _ _ => rfl, he,
    by simp [hs], by simp [hs], by simp [hn]⟩

/-- If the surfaces agree near the outer sphere, the isotopies can be taken trivial near it. -/
theorem equivalent_iff_isotopy_near_outer_sphere : ∀ (X Y : BallLink) (f g : BallCobordism X Y)
    (U : Set Y.space), IsOpen U → (𝓡∂ 4).boundary Y.space ⊆ U →
    U ∩ f.surface.carrier = U ∩ g.surface.carrier →
    (f.Equivalent g ↔ ∃ (V : Set Y.space) (ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space),
      IsOpen V ∧ (𝓡∂ 4).boundary Y.space ⊆ V ∧ IsIsotopyFixing V ψ ∧
        (∀ x ∈ (𝓡∂ 4).boundary X.space, ψ 1 (f.embedding x) = g.embedding x) ∧
        ψ 1 '' f.surface.carrier = g.surface.carrier ∧
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
          f.surface.frames = g.surface.frames) := by
  refine fun X Y f g U hU hbU hfg => BallCobordism.equivalent_iff.trans ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ, he, hc, hf⟩
    obtain ⟨V, χ, hV, hbV, hχ, hχe, h⟩ :=
      FurtherNotions.LinkedBalls.exists_isotopy_near_outer hU hbU hfg hψ hc hf
    exact ⟨V, χ, hV, hbV, hχ, fun x hx => (hχe x).trans (he x hx), h⟩
  · rintro ⟨V, ψ, -, hbV, hψ, h⟩
    exact ⟨ψ, ⟨hψ.1, hψ.2.1, fun t y hy => hψ.2.2 t y (hbV hy)⟩, h⟩

/-- Isotopy relative to both spheres is a special equivalence. -/
theorem equivalent_of_rel : ∀ (X Y : BallLink) {framed : Bool} (f g : BallCobordism X Y framed),
    f.Equivalent g true → f.Equivalent g :=
  fun _ _ _ _ _ => AdditionalLemmas.LinkedBalls.Equivalent.of_rel

/-- The converse fails: an equivalence can move the inner ball. -/
theorem exists_equivalent_not_rel : ∃ f g : BallCobordism BareShell.ball BareShell.ball,
    f.Equivalent g ∧ ¬ f.Equivalent g true :=
  exists_equivalent_moved.elim fun f hg => hg.elim fun g h =>
    ⟨f, g, h.1, fun hr => h.2.elim fun x hx => hx.2 (embedding_eq_of_rel _ _ f g hr x hx.1)⟩

/-- An equivalence ends at a diffeomorphism that restricts to the given identifications of both
ends, the identity of the outer sphere and the two embeddings of the inner one, and it carries the
inner ball to the inner ball. -/
theorem equivalent_rel_ends : ∀ (X Y : BallLink) (f g : BallCobordism X Y), f.Equivalent g →
    ∃ ψ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space, (∀ x ∈ (𝓡∂ 4).boundary Y.space, ψ x = x) ∧
      (∀ x ∈ (𝓡∂ 4).boundary X.space, ψ (f.embedding x) = g.embedding x) ∧
      ψ '' (f.embedding '' (𝓡∂ 4).interior X.space) = g.embedding '' (𝓡∂ 4).interior X.space ∧
      ψ '' f.surface.carrier = g.surface.carrier :=
  fun _ _ _ _ ⟨ψ, hψ, _, he, hs, _⟩ => ⟨ψ 1, hψ.2.2 1, he,
    AdditionalLemmas.LinkedBalls.image_interior_eq (ψ 1) (hψ.2.2 1) he, hs⟩

/-- Equivalent morphisms are one cobordism of abstract `S³ × I`: whatever link cobordism of
`ℝ³` the first is in product coordinates, the second is the same one in coordinates that agree on
the outer sphere and identify the inner one in the same way with the boundary of the inner ball. -/
theorem equivalent_same_cobordism : ∀ (X Y : BallLink) (f g : BallCobordism X Y)
    (Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space)
    (τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents)
    (K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Y.numComponents)
    (S : Knot.LinkCobordism K K'),
    f.Equivalent g → f.IsCobordismInCoordinates Θ τ S →
    ∃ Θ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space,
      g.IsCobordismInCoordinates Θ' τ S ∧ (∀ p, Θ' (p, 1) = Θ (p, 1)) ∧
        ∀ p x, Θ (p, 0) = f.embedding x → Θ' (p, 0) = g.embedding x := by
  rintro X Y f g Θ τ K K' S ⟨ψ, ⟨-, -, hfix⟩, -, he, hs, hfr, -⟩ hS
  obtain ⟨hΘ, ⟨q, hq, hoff⟩, hK, hK', hmem, hor⟩ := id hS
  have hfix' : ∀ x ∈ (𝓡∂ 4).boundary Y.space, ψ 1 x = x := hfix 1
  have hmem' : ∀ y, ψ 1 y ∈ g.surface.carrier ↔ y ∈ f.surface.carrier := fun y => by
    rw [← hs, Function.Injective.mem_set_image (f := ⇑(ψ 1)) (ψ 1).injective]
  refine ⟨ψ 1 ∘ Θ, ⟨FloerLinks.Ball.isAnnulusChart_comp hΘ hfix' he hs,
    ⟨q, hq, fun t ht h => hoff t ht ((hmem' _).1 h)⟩, fun i t => ?_, fun i t => ?_,
    fun x t ht => (hmem x t ht).trans (hmem' _).symm, fun V φ hφ v hv hv2 => ?_⟩, fun p => ?_,
    fun p x h => (congrArg (ψ 1) h).trans (he x ?_)⟩
  · rw [Function.comp_apply, hK, he _ (X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))]
  · rw [Function.comp_apply, hK',
      hfix' _ (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))]
  · set F : ℝ × ℝ → Y.space := fun w => Θ (τ (φ w).1, (φ w).2)
    have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v :=
      (FloerLinks.Ball.mdifferentiableAt_coordinates hS hv2).comp v
        (hφ.differentiableAt hv).mdifferentiableAt
    have e : ∀ w, (⟨ψ 1 (F v), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (ψ 1 ∘ F) v w⟩ :
        TangentBundle (𝓡∂ 4) Y.space) =
        tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v w⟩ := fun w => by
      rw [mfderiv_comp v (((ψ 1).contMDiff _).mdifferentiableAt (by simp)) hF]
      rfl
    exact hfr ▸ ⟨_, hor V φ hφ v hv hv2, (congrArg₂ Prod.mk (e (0, 1)) (e (1, 0))).symm⟩
  · exact hfix' _ (hΘ.2.2.2.2.1.2.2.1 ▸ mem_range_self (f := fun p => Θ (p, 1)) p)
  · obtain ⟨z, hz, e⟩ := hΘ.2.2.2.2.2.1.le
      ⟨(p, 0), ⟨mem_univ p, mem_singleton (0 : ℝ)⟩, rfl⟩
    exact f.injective_embedding' (e.trans h) ▸ hz

/-- An empty surface is equivalent to an empty one only. -/
theorem equivalent_empty : ∀ (X Y : BallLink) (f g : BallCobordism X Y),
    BallCobordism.Equivalent f g → (f.surface.carrier = ∅ ↔ g.surface.carrier = ∅) := by
  rintro X Y f g ⟨ψ, -, -, -, h, -⟩
  rw [← h, image_eq_empty]

/-- The sphere is not equivalent to the empty surface. -/
theorem exists_not_equivalent :
    ∃ f g : BallCobordism BareShell.ball BareShell.ball,
      (∀ x, f.embedding x = g.embedding x) ∧ ¬ BallCobordism.Equivalent f g :=
  ⟨sphereShell, emptyShell, fun _ => rfl, fun h =>
    nonempty_sphereSurface.ne_empty ((equivalent_empty _ _ _ _ h).2 rfl)⟩

/-- An equivalence does not move the outer sphere. -/
theorem equivalent_inter_boundary : ∀ (X Y : BallLink) (f g : BallCobordism X Y),
    BallCobordism.Equivalent f g →
      f.surface.carrier ∩ (𝓡∂ 4).boundary Y.space =
        g.surface.carrier ∩ (𝓡∂ 4).boundary Y.space := by
  rintro X Y f g ⟨ψ, ⟨-, -, hfix⟩, -, -, h, -⟩
  ext x
  constructor
  · exact fun hx => ⟨h ▸ ⟨x, hx.1, hfix 1 x hx.2⟩, hx.2⟩
  · rintro ⟨hg, hb⟩
    obtain ⟨y, hy, he⟩ := h.ge hg
    exact ⟨(ψ 1).injective (he.trans (hfix 1 x hb).symm) ▸ hy, hb⟩

/-- Quartering with the sphere carried in is the composite of the sphere and then the empty
cobordism. -/
theorem exists_isComposite :
    ∃ f g h : BallCobordism BareShell.ball BareShell.ball,
      f.surface = sphereSurface ∧ g.surface.carrier = ∅ ∧
        (∀ x : Pt, h.embedding x = half (half x)) ∧ BallCobordism.IsComposite h f g := by
  refine ⟨sphereShell, emptyShell, compositeShell, rfl, rfl, fun _ => rfl, univ, univ,
    fun _ => Diffeomorph.refl (𝓡∂ 4) Pt ∞, fun _ => Diffeomorph.refl (𝓡∂ 4) Pt ∞, isOpen_univ,
    subset_univ _, isIsotopyFixing_refl _, isOpen_univ, subset_univ _, isIsotopyFixing_refl _,
    fun _ => rfl, ?_, ?_, by simp⟩
  · show half '' sphereSurface.carrier =
      id '' (∅ : Set Pt) ∪ half '' sphereSurface.carrier
    rw [image_empty, empty_union]
  · show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) ''
        sphereSurface.frames =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) ''
          (∅ : Set (TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt)) ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) ''
          sphereSurface.frames
    rw [image_empty, empty_union]

/-- A composite has no surface exactly when neither piece has one. -/
theorem isComposite_empty : ∀ (X Y Z : BallLink) (f : BallCobordism X Y)
    (g : BallCobordism Y Z) (h : BallCobordism X Z), BallCobordism.IsComposite h f g →
      (h.surface.carrier = ∅ ↔ f.surface.carrier = ∅ ∧ g.surface.carrier = ∅) := by
  rintro X Y Z f g h ⟨U, V, φ, χ, -, -, -, -, -, -, -, hc, -⟩
  rw [hc, union_empty_iff, image_eq_empty, image_eq_empty, and_comm]

/-- Straightening keeps the outer surface out of the middle ball: it reaches that ball in the
middle link alone. -/
theorem outer_surface_stays_out {Y Z : BallLink} (g : BallCobordism Y Z) {V : Set Z.space}
    {χ : ℝ → Z.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.space}
    (hχ : IsIsotopyFixing (V ∪ g.embedding '' (𝓡∂ 4).boundary Y.space) χ) :
    ∀ x ∈ g.surface.carrier, ∀ y, g.embedding y = χ 1 x → y ∈ Y.link.carrier := fun _ hx _ hy =>
  mem_iUnion.2 ((FurtherNotions.LinkedBalls.mem_link_of_eq g hχ hx hy).imp fun _ h => mem_range.2 h)

/-- Each piece of a composite stays on its side: the composite meets the middle sphere in the
middle link alone, and inside the middle ball it is the first surface, moved by a diffeomorphism
of that ball which is fixed on its boundary and on the inner ball. -/
theorem isComposite_middle_ball : ∀ (X Y Z : BallLink) (f : BallCobordism X Y)
    (g : BallCobordism Y Z) (h : BallCobordism X Z), BallCobordism.IsComposite h f g →
      h.surface.carrier ∩ g.embedding '' (𝓡∂ 4).boundary Y.space =
          g.embedding '' Y.link.carrier ∧
        ∃ ψ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space,
          (∀ y ∈ range f.embedding ∪ (𝓡∂ 4).boundary Y.space, ψ y = y) ∧
            h.surface.carrier ∩ range g.embedding = g.embedding '' (ψ '' f.surface.carrier) := by
  rintro X Y Z f g h ⟨U, V, φ, χ, -, hfU, hφ, -, -, hχ, -, hc, -⟩
  have hside := outer_surface_stays_out g hχ
  have hl : g.embedding '' Y.link.carrier ⊆
      (fun y => g.embedding (φ 1 y)) '' f.surface.carrier := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, boundary_subset_carrier f.surface (f.boundary_eq'.ge (Or.inl hy)),
      congrArg g.embedding (hφ.2.2 1 y (Or.inr (Y.link_subset_boundary' hy)))⟩
  rw [hc]
  refine ⟨Subset.antisymm ?_ fun z hz => ⟨Or.inr (hl hz), image_mono Y.link_subset_boundary' hz⟩,
    φ 1, fun y hy => hφ.2.2 1 y (hy.imp (fun h => hfU h) id), ?_⟩
  · rintro _ ⟨⟨x, hx, e⟩ | ⟨x, hx, e⟩, y, hy, rfl⟩
    · exact mem_image_of_mem _ (hside x hx y e.symm)
    · have e' := g.injective_embedding' e
      obtain rfl : x = y := (φ 1).injective (e'.trans (hφ.2.2 1 y (Or.inr hy)).symm)
      exact mem_image_of_mem _ (f.mem_link_of_mem_boundary hy hx)
  · rw [image_image]
    refine Subset.antisymm ?_ fun z hz => ⟨Or.inr hz, ?_⟩
    · rintro _ ⟨⟨x, hx, e⟩ | hz, y, rfl⟩
      · exact hl (mem_image_of_mem _ (hside x hx y e.symm))
      · exact hz
    · obtain ⟨x, -, rfl⟩ := hz
      exact mem_range_self _

/-- Near the outer sphere a composite is its outer piece. -/
theorem isComposite_near_outer_sphere : ∀ (X Y Z : BallLink) (f : BallCobordism X Y)
    (g : BallCobordism Y Z) (h : BallCobordism X Z), BallCobordism.IsComposite h f g →
      ∃ U : Set Z.space, IsOpen U ∧ (𝓡∂ 4).boundary Z.space ⊆ U ∧
        U ∩ h.surface.carrier = U ∩ g.surface.carrier := by
  rintro X Y Z f g h ⟨U, V, φ, χ, -, -, -, hV, hbV, hχ, -, hc, -⟩
  have hfix : ∀ x ∈ V, χ 1 x = x := fun x hx => hχ.2.2 1 x (Or.inl hx)
  have : CompactSpace Y.space := ⟨by
    obtain ⟨p, hp, -, hi, -⟩ := Y.exists_parametrization'
    exact hi ▸ (isCompact_closedBall 0 1).image_of_continuousOn hp.continuousOn⟩
  refine ⟨V ∩ (range g.embedding)ᶜ,
    hV.inter (isCompact_range g.contMDiff_embedding'.continuous).isClosed.isOpen_compl,
    subset_inter hbV fun x hx hr => ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (g.range_subset_interior' hr) hx, ?_⟩
  rw [hc]
  ext x
  refine and_congr_right fun hx => ⟨?_, fun h => Or.inl ⟨x, h, hfix x hx.1⟩⟩
  rintro (⟨y, hy, e⟩ | ⟨y, -, e⟩)
  · exact (χ 1).injective (e.trans (hfix x hx.1).symm) ▸ hy
  · exact absurd ⟨_, e⟩ hx.2

/-- Near the inner ball a composite is its inner piece. -/
theorem isComposite_near_inner_ball : ∀ (X Y Z : BallLink) (f : BallCobordism X Y)
    (g : BallCobordism Y Z) (h : BallCobordism X Z), BallCobordism.IsComposite h f g →
      ∃ U : Set Y.space, IsOpen U ∧ range f.embedding ⊆ U ∧
        h.surface.carrier ∩ g.embedding '' U = g.embedding '' (f.surface.carrier ∩ U) := by
  rintro X Y Z f g h ⟨U, V, φ, χ, hU, hfU, hφ, -, -, hχ, -, hc, -⟩
  refine ⟨U, hU, hfU, ?_⟩
  rw [hc]
  ext z
  constructor
  · rintro ⟨⟨x, hx, e⟩ | ⟨x, hx, e⟩, y, hy, rfl⟩
    · exact ⟨y, ⟨links_subset_surface X Y f (Or.inl (outer_surface_stays_out g hχ x hx y e.symm)),
        hy⟩, rfl⟩
    · obtain rfl : x = y := (φ 1).injective
        ((g.injective_embedding' e).trans (hφ.2.2 1 y (Or.inl hy)).symm)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hyU⟩, rfl⟩
    exact ⟨Or.inr ⟨y, hy, congrArg g.embedding (hφ.2.2 1 y (Or.inl hyU))⟩, y, hyU, rfl⟩

/-- The composite carries the orientations of its pieces: at each point of the middle link its
positive bases include one by a vector that leaves the middle ball, followed by the velocity. -/
theorem isComposite_orientation : ∀ (X Y Z : BallLink) (f : BallCobordism X Y)
    (g : BallCobordism Y Z) (h : BallCobordism X Z), BallCobordism.IsComposite h f g →
      ∀ i t, ∃ (ε : ℝ) (a : ℝ → Z.space), 0 < ε ∧ a 0 = g.embedding (Y.link i t) ∧
        (∀ s ∈ Ico 0 ε, a s ∉ g.embedding '' (𝓡∂ 4).interior Y.space) ∧
        MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) a (Ico 0 ε) 0 ∧
        ((⟨g.embedding (Y.link i t),
            mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) a (Ico 0 ε) 0 (1 : ℝ)⟩,
          ⟨g.embedding (Y.link i t),
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun s => g.embedding (Y.link i s)) t (1 : ℝ)⟩) :
          TangentBundle (𝓡∂ 4) Z.space × TangentBundle (𝓡∂ 4) Z.space) ∈ h.surface.frames := by
  rintro X Y Z f g h ⟨U, V, φ, χ, -, -, -, -, -, hχ, -, -, hfr, -⟩ i t
  obtain ⟨ε, c, hε, hc, hinj, -, hc0, hcA, -, hS, hF⟩ := g.collar_inner'
  have hb : ∀ s, g.embedding (Y.link i s) ∈ g.embedding '' (𝓡∂ 4).boundary Y.space :=
    fun s => mem_image_of_mem _ (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, s, rfl⟩))
  have hfix : ∀ s, χ 1 (g.embedding (Y.link i s)) = g.embedding (Y.link i s) :=
    fun s => hχ.2.2 1 _ (Or.inr (hb s))
  obtain ⟨⟨p, r⟩, ⟨-, hr⟩, hp⟩ := hc0.ge (hb t)
  obtain rfl : r = 0 := hr
  refine ⟨ε, fun s => χ 1 (c (p, s)), hε, by simp [hp, hfix], fun s hs => ?_, ?_, ?_⟩
  · rintro ⟨y, hy, e⟩
    have hx : c (p, s) ∈ g.surface.carrier :=
      (hS.ge ⟨(p, s), ⟨⟨mem_univ _, hs⟩, i, t, hp⟩, rfl⟩).1
    obtain ⟨j, hj⟩ := mem_iUnion.1 (outer_surface_stays_out g hχ _ hx y e)
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy
      (Y.link_subset_boundary' (mem_iUnion.2 ⟨j, hj⟩))
  all_goals
    have h0 : ((p, (0 : ℝ))) ∈ (univ ×ˢ Ico 0 ε :
        Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)) := ⟨mem_univ _, le_rfl, hε⟩
    have hd := (hc _ h0).mdifferentiableWithinAt (by simp)
    have hline : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ))
        (fun s : ℝ => (p, s)) (Ico 0 ε) 0 :=
      (mdifferentiable_const.prodMk mdifferentiable_id 0).mdifferentiableWithinAt
    have hsub : Ico (0 : ℝ) ε ⊆ (fun s : ℝ => (p, s)) ⁻¹'
        (univ ×ˢ Ico 0 ε : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)) :=
      fun s hs => ⟨mem_univ _, hs⟩
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Ico (0 : ℝ) ε) 0 :=
      (uniqueDiffOn_Ico 0 ε _ ⟨le_rfl, hε⟩).uniqueMDiffWithinAt
    have hcl := hd.comp 0 hline hsub
    have hχd := ((χ 1).contMDiff (c (p, 0))).mdifferentiableAt (by simp)
  · exact hχd.comp_mdifferentiableWithinAt 0 hcl
  · refine hfr ▸ Or.inl ⟨_, hF p i t hp, ?_⟩
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun s => g.embedding (Y.link i s)) t :=
      (g.contMDiff_embedding'.mdifferentiable (by simp) _).comp t
        ((Y.link.contMDiff i).mdifferentiable (by simp) t)
    refine Prod.ext ?_ ?_
    · show tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) ⟨g.embedding (Y.link i t), _⟩ = _
      rw [tangentMap]
      refine Bundle.TotalSpace.ext (hfix t) ?_
      rw [one_smul]
      apply heq_of_eq
      show mfderiv (𝓡∂ 4) (𝓡∂ 4) (χ 1) (g.embedding (Y.link i t)) _ = _
      rw [← hp]
      have e := mfderiv_comp_mfderivWithin 0 hχd hcl hu
      rw [show (fun s => χ 1 (c (p, s))) = χ 1 ∘ (c ∘ fun s => (p, s)) from rfl, e,
        mfderivWithin_comp 0 hd hline hsub hu]
      have hl : mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (p, s)) (Ico 0 ε) 0
          (1 : ℝ) = ((0, (1 : ℝ)) : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ))) := by
        rw [mfderivWithin_eq_mfderiv hu (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
            MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (p, s)) 0),
          mfderiv_prod_right]
        rfl
      exact congrArg _ (congrArg _ hl.symm)
    · show tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) ⟨g.embedding (Y.link i t), _⟩ = _
      rw [tangentMap]
      refine Bundle.TotalSpace.ext (hfix t) (heq_of_eq ?_)
      show mfderiv (𝓡∂ 4) (𝓡∂ 4) (χ 1) (g.embedding (Y.link i t)) _ = _
      have e : (χ 1 ∘ fun s => g.embedding (Y.link i s)) = fun s => g.embedding (Y.link i s) :=
        funext hfix
      conv_rhs => rw [← e]
      rw [mfderiv_comp t (((χ 1).contMDiff _).mdifferentiableAt (by simp)) hγ]
      rfl

/-- The halved ball is no composite of two halved balls. -/
theorem not_isComposite :
    ∃ f g h : BallCobordism BareShell.ball BareShell.ball,
      f.surface.carrier = ∅ ∧ g.surface.carrier = ∅ ∧ h.surface.carrier = ∅ ∧
        ¬ BallCobordism.IsComposite h f g := by
  refine ⟨emptyShell, emptyShell, emptyShell, rfl, rfl, rfl, ?_⟩
  rintro ⟨U, V, φ, χ, -, -, -, -, -, -, he, -⟩
  have h := congrArg (fun z : Pt => ‖(z : EuclideanSpace ℝ (Fin 4))‖)
    (he (retract (EuclideanSpace.single 3 1)))
  change ‖(half _ : EuclideanSpace ℝ (Fin 4))‖ = ‖(half (half _) : EuclideanSpace ℝ (Fin 4))‖ at h
  rw [coe_half, coe_half, coe_half, norm_half_smul, coe_retract (by simp), norm_smul, norm_smul]
    at h
  norm_num at h

/-- Over every link the slanted cylinder followed by the radial one has the long radial cylinder
as a composite. -/
theorem exists_isComposite_cylinders : ∀ {n : ℕ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    ∃ f g h : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K),
      g.surface = BallCobordism.radialSurface K ∧ BallCobordism.IsComposite h f g := fun K =>
  ⟨BallCobordism.slanted K, BallCobordism.radial K, BallCobordism.longRadial K, rfl,
    BallCobordism.isComposite_longRadial K⟩

/-- Straightening is needed: two cylinders over the unknot have a composite, although no
cobordism has for its oriented surface the union of theirs with nothing moved. -/
theorem exists_isComposite_straightened :
    ∃ f g h : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot),
      BallCobordism.IsComposite h f g ∧
        ¬ ∃ h' : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot),
          h'.surface.frames = g.surface.frames ∪
            Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding)
              (tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding) '' f.surface.frames :=
  ⟨BallCobordism.slanted Knot.unknot, BallCobordism.radial Knot.unknot,
    BallCobordism.longRadial Knot.unknot, BallCobordism.isComposite_longRadial Knot.unknot,
    fun ⟨h', hh⟩ => BallCobordism.not_exists_bareUnion ⟨h'.surface, hh⟩⟩

/-- The unknot of the sphere is a great circle. -/
theorem sphereCurve_unknot (i : Fin 1) (t : ℝ) :
    sphereCurve Knot.unknot i t 0 = Real.cos t ∧ sphereCurve Knot.unknot i t 3 = 0 := by
  have e : (2 * Real.cos t) ^ 2 + (2 * Real.sin t) ^ 2 = 2 ^ 2 := by
    linear_combination 4 * Real.sin_sq_add_cos_sq t
  constructor <;>
    simp [sphereCurve, Knot.stereoInv, Knot.stereoVec, Knot.unknot, Knot.unknotCurve,
      EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_four, e]

/-- Straightening does not turn the outer end: a composite with the radial cylinder over the unknot
is none with a cylinder that leaves the outer sphere at a slant, although the two have one inner ball
and are isotopic relative to both spheres. -/
theorem exists_isotopic_not_isComposite :
    ∃ f g g' h : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot),
      g'.embedding = g.embedding ∧ g'.Equivalent g true ∧ BallCobordism.IsComposite h f g ∧
        ¬ BallCobordism.IsComposite h f g' := by
  let ψ : ℝ → Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt := fun τ =>
    angleTurnDiffeo (fun u => -(τ * highAngle u)) (contDiff_const.mul highAngle_props.1).neg
  have hψ : ψ 1 ∘ slant = id := funext fun x => by
    have e : (fun u => -(1 * highAngle u)) = -highAngle := funext fun u => by simp
    show angleTurn (fun u => -(1 * highAngle u)) (angleTurn highAngle x) = x
    rw [e]
    simpa using angleTurn_neg (-highAngle) x
  have hh : ∀ (τ : ℝ) (y : Pt), -(τ * highAngle (‖val (half y)‖ ^ 2)) = 0 := fun τ y => by
    rw [highAngle_of_le (by
      rw [show val (half y) = _ from coe_half y, norm_half_smul]
      nlinarith [norm_val_le y, norm_nonneg (val y)])]
    simp
  refine ⟨BallCobordism.slanted Knot.unknot, BallCobordism.radial Knot.unknot,
    BallCobordism.slanted Knot.unknot, BallCobordism.longRadial Knot.unknot, rfl,
    BallCobordism.equivalent_rel_iff.2 ⟨ψ, ⟨contMDiff_angleTurn_param highAngle_props.1,
      fun (x : Pt) => angleTurn_eq_self (by simp), fun τ (x : Pt) hx => angleTurn_eq_self ?_⟩,
      fun _ _ => rfl, ?_, ?_⟩, BallCobordism.isComposite_longRadial Knot.unknot, fun hc => ?_⟩
  · rcases hx with hx | ⟨(y : Pt), -, rfl⟩
    · rw [(isBoundaryPoint_iff x).1 hx, one_pow, highAngle_props.2.2]
      simp
    · exact hh τ y
  · show ψ 1 '' (slant '' range (annuliMap Knot.unknot)) = range (annuliMap Knot.unknot)
    rw [← image_comp, hψ, image_id]
  · show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
        (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) slant) (tangentMap (𝓡∂ 4) (𝓡∂ 4) slant) ''
          annuliFrames Knot.unknot) = annuliFrames Knot.unknot
    rw [← image_comp, Prod.map_comp_map, ← tangentMap_comp ((ψ 1).mdifferentiable (by simp))
      (slant.mdifferentiable (by simp)), hψ]
    simp [tangentMap_id]
  · obtain ⟨U, hU, hbU, h⟩ := isComposite_near_outer_sphere _ _ _ _ _ _ hc
    let c := sphereCurve Knot.unknot 0 0
    have hn : ∀ s ∈ Icc (0 : ℝ) 1, ‖s • c‖ ≤ 1 := fun s hs => by
      rw [norm_smul, norm_sphereCurve, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    let γ : ℝ → Pt := fun s => slant (retract (s • c))
    have hγ : ContinuousOn γ (Icc 0 1) := slant.continuous.comp_continuousOn
      (contMDiffOn_retract.continuousOn.comp (by fun_prop)
        fun s hs => mem_closedBall_zero_iff.2 (hn s hs))
    have h1 : γ 1 ∈ U := hbU ((isBoundaryPoint_iff _).2 (by
      rw [norm_slant, show val (retract ((1 : ℝ) • c)) = _ from coe_retract (hn 1 (by simp)),
        one_smul, norm_sphereCurve]))
    have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), γ s ∈ U :=
      ((hγ 1 ⟨zero_le_one, le_rfl⟩).eventually (hU.mem_nhds h1)).filter_mono
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
    obtain ⟨s, hsU, hs0, hs1⟩ :=
      (hev.and (Ioo_mem_nhdsLT (show (0.95 : ℝ) < 1 by norm_num))).exists
    have hv : val (retract (s • c)) = s • c := coe_retract (hn s ⟨by linarith, hs1.le⟩)
    have hm : γ s ∈ (BallCobordism.slanted Knot.unknot).surface.carrier :=
      mem_image_of_mem slant ((range_annuliMap_eq Knot.unknot).ge
        ⟨0, 0, s, ⟨by linarith, hs1.le⟩, hv⟩)
    obtain ⟨i, t, ρ, -, e⟩ := (image_shrink_radial Knot.unknot).1.le (h.ge ⟨hsU, hm⟩).2
    have hval : val (γ s) = BareShell.turn (highAngle (s ^ 2)) (s • c) := by
      rw [show val (γ s) = _ from coe_angleTurn highAngle _, hv, norm_smul, norm_sphereCurve,
        mul_one, Real.norm_eq_abs, sq_abs]
    have hang : highAngle (s ^ 2) = 1 - s ^ 2 := by
      rw [highAngle, Real.smoothTransition.one_of_one_le (by nlinarith), mul_one]
    have e3 : Real.sin (1 - s ^ 2) = 0 ∨ s = 0 := by
      simpa [BareShell.turn, c, sphereCurve_unknot, hang] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) (hval.symm.trans e)
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := 1 - s ^ 2) (by nlinarith)
      (by nlinarith [Real.pi_gt_three])
    exact e3.elim hpos.ne' fun h0 => by linarith

/-- Straightening does not turn the inner end: a composite of the slanted cylinder over the unknot
is none of a cylinder that is twisted next to the inner ball, even by an isotopy that fixes this ball
and the outer sphere. -/
theorem exists_isotopic_not_isComposite_inner :
    ∃ (f f' g h : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot))
      (ψ : ℝ → Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt),
      IsIsotopyFixing ((𝓡∂ 4).boundary Pt ∪ range f.embedding) ψ ∧ f'.embedding = f.embedding ∧
        ψ 1 '' f'.surface.carrier = f.surface.carrier ∧
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
          f'.surface.frames = f.surface.frames ∧
        BallCobordism.IsComposite h f g ∧ ¬ BallCobordism.IsComposite h f' g := by
  let a : ℝ → ℝ := fun u => (1 - u) * Real.smoothTransition (u - 1 / 4)
  have ha : ContDiff ℝ ∞ a := (contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have ha1 : a 1 = 0 := by simp [a]
  have ha0 : ∀ x : Pt, a (‖val (half x)‖ ^ 2) = 0 := fun x => by
    show _ * Real.smoothTransition _ = 0
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    rw [show val (half x) = _ from coe_half x, norm_half_smul]
    nlinarith [norm_val_le x, norm_nonneg (val x)]
  have hh : ∀ (τ : ℝ) (x : Pt), -(τ * a (‖val (half x)‖ ^ 2)) = 0 := fun τ x => by
    rw [ha0 x, mul_zero, neg_zero]
  let T := angleTurnDiffeo a ha
  have hT : ∀ x : Pt, T (half x) = half x := fun x => angleTurn_eq_self (ha0 x)
  let ψ : ℝ → Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt := fun τ =>
    angleTurnDiffeo (fun u => -(τ * a u)) (contDiff_const.mul ha).neg
  have hψ : ψ 1 ∘ T = id := funext fun x => by
    have e : (fun u => -(1 * a u)) = -a := funext fun u => by simp
    show angleTurn (fun u => -(1 * a u)) (angleTurn a x) = x
    rw [e]
    simpa using angleTurn_neg (-a) x
  let f := BallCobordism.slanted Knot.unknot
  let f' := FurtherNotions.LinkedBalls.carry f f T (fun y hy => angleTurn_eq_self (by
      rw [(isBoundaryPoint_iff y).1 hy, one_pow, ha1])) (fun x _ => hT x)
    ((image_image T half _).trans (image_congr fun x _ => hT x))
  refine ⟨f, f', BallCobordism.radial Knot.unknot, BallCobordism.longRadial Knot.unknot, ψ,
    ⟨contMDiff_angleTurn_param ha, fun (x : Pt) => angleTurn_eq_self (by simp),
      fun τ (x : Pt) hx => angleTurn_eq_self ?_⟩, rfl, ?_, ?_,
    BallCobordism.isComposite_longRadial Knot.unknot, fun hc => ?_⟩
  · show -(τ * a _) = 0
    rcases hx with hx | ⟨(y : Pt), rfl⟩
    · rw [(isBoundaryPoint_iff x).1 hx, one_pow, ha1, mul_zero, neg_zero]
    · exact hh τ y
  · show ψ 1 '' (T '' f.surface.carrier) = f.surface.carrier
    rw [← image_comp, hψ, image_id]
  · show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
        (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) ''
          f.surface.frames) = f.surface.frames
    rw [← image_comp, Prod.map_comp_map, ← tangentMap_comp ((ψ 1).mdifferentiable (by simp))
      (T.mdifferentiable (by simp)), hψ]
    simp [tangentMap_id]
  · obtain ⟨U, hU, hfU, h⟩ := isComposite_near_inner_ball _ _ _ _ _ _ hc
    let c := sphereCurve Knot.unknot 0 0
    have hv : ∀ s ∈ Icc (0 : ℝ) 1, val (retract (s • c)) = s • c := fun s hs => coe_retract (by
      rw [norm_smul, norm_sphereCurve, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2)
    let γ : ℝ → Pt := fun s => T (retract (s • c))
    have hγ : ContinuousOn γ (Icc 0 1) := T.continuous.comp_continuousOn
      (contMDiffOn_retract.continuousOn.comp (by fun_prop) fun s hs => mem_closedBall_zero_iff.2 (by
        rw [← hv s hs]
        exact norm_val_le _))
    have h1 : γ (1 / 2) ∈ U := by
      have e : retract ((1 / 2 : ℝ) • c) = half (retract c) := val_injective (by
        rw [hv _ (by norm_num), show val (half (retract c)) = _ from coe_half _,
          show val (retract c) = c by simpa using hv 1 (by simp)])
      show T (retract _) ∈ U
      rw [e, hT]
      exact hfU (mem_range_self (f := f'.embedding) (retract c))
    have hev : ∀ᶠ s in 𝓝[>] (1 / 2 : ℝ), γ s ∈ U :=
      ((hγ (1 / 2) (by norm_num)).eventually (hU.mem_nhds h1)).filter_mono
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem (by norm_num)))
    obtain ⟨s, hsU, hs0, hs1⟩ :=
      (hev.and (Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 0.7 by norm_num))).exists
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hn : ‖val (retract (s • c))‖ = s := by
      rw [hv s hs, norm_smul, norm_sphereCurve, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hm : γ s ∈ f'.surface.carrier := mem_image_of_mem T
      ⟨retract (s • c), (range_annuliMap_eq Knot.unknot).ge ⟨0, 0, s, ⟨hs0.le, hs.2⟩, hv s hs⟩,
        angleTurn_eq_self (highAngle_of_le (by rw [hn]; nlinarith))⟩
    obtain ⟨i, t, ρ, -, e⟩ := (image_shrink_radial Knot.unknot).1.le
      (h.ge (mem_image_of_mem _ ⟨hm, hsU⟩)).1
    have hval : val (half (γ s)) = (1 / 2 : ℝ) • BareShell.turn (a (s ^ 2)) (s • c) := by
      rw [show val (half (γ s)) = _ from coe_half _, show val (γ s) = _ from coe_angleTurn a _, hn,
        hv s hs]
    have hpos : 0 < a (s ^ 2) ∧ a (s ^ 2) < Real.pi := by
      have h0 := Real.smoothTransition.pos_of_pos (show 0 < s ^ 2 - 1 / 4 by nlinarith)
      have h2 := Real.smoothTransition.le_one (s ^ 2 - 1 / 4)
      refine ⟨mul_pos (by nlinarith) h0, lt_of_le_of_lt ?_ Real.pi_gt_three⟩
      show (1 - s ^ 2) * _ ≤ _
      nlinarith
    have e3 : Real.sin (a (s ^ 2)) = 0 ∨ s = 0 := by
      simpa [BareShell.turn, c, sphereCurve_unknot] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) (hval.symm.trans e)
    exact e3.elim (Real.sin_pos_of_pos_of_lt_pi hpos.1 hpos.2).ne' fun h0 => by linarith

/-- The twisted sphere carried into the halved ball. -/
def halvedTwistedSphere : OrientedSurface (𝓡∂ 4) Pt :=
  twistedSphere.mapImmersion half contMDiff_half half_injective fun x =>
    (bijective_mfderiv_half x).1

/-- The quartered ball with that sphere in the shell. -/
def twistedCompositeShell : BallCobordism BareShell.ball BareShell.ball :=
  quarterShell halvedTwistedSphere
    ((congrArg (half '' ·) (image_empty _)).trans (image_empty _)) fun q ⟨y, hy, hq⟩ => by
    obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hy
    subst hq
    rw [coe_half, norm_half_smul, norm_twist]
    constructor <;> linarith [(norm_sphereEmb p).1, (norm_sphereEmb p).2]

/-- Two straightenings of one pair give composites with different surfaces, and these are
equivalent. -/
theorem exists_two_composites :
    ∃ f g h h' : BallCobordism BareShell.ball BareShell.ball,
      BallCobordism.IsComposite h f g ∧ BallCobordism.IsComposite h' f g ∧
        h.surface.carrier ≠ h'.surface.carrier ∧ BallCobordism.Equivalent h h' := by
  let a : ℝ → ℝ := fun u => -(Real.pi * profile (4 * u))
  have ha : ContDiff ℝ ∞ a := (contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))))).neg
  let ψ : ℝ → Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt := fun τ =>
    angleTurnDiffeo (fun u => -(τ * a u)) (contDiff_const.mul ha).neg
  have hψ : ∀ (τ : ℝ) (x : Pt), ψ τ (half x) = half (twist τ x) := fun τ x => by
    refine val_injective ?_
    show (angleTurn _ (half x) : EuclideanSpace ℝ (Fin 4)) =
      (half (twistFun τ x) : EuclideanSpace ℝ (Fin 4))
    rw [coe_angleTurn, show val (half x) = _ from coe_half x, coe_half (twistFun τ x),
      coe_twistFun, norm_half_smul, twistSpace,
      show -(τ * a ((‖val x‖ / 2) ^ 2)) = τ * Real.pi * profile (‖val x‖ ^ 2) by
        simp only [a]; rw [show 4 * (‖val x‖ / 2) ^ 2 = ‖val x‖ ^ 2 by ring]; ring]
    ext i
    fin_cases i <;> simp [BareShell.turn] <;> ring
  refine ⟨sphereShell, emptyShell, compositeShell, twistedCompositeShell,
    ⟨univ, univ, fun _ => Diffeomorph.refl (𝓡∂ 4) Pt ∞, fun _ => Diffeomorph.refl (𝓡∂ 4) Pt ∞,
      isOpen_univ, subset_univ _, isIsotopyFixing_refl _, isOpen_univ, subset_univ _,
      isIsotopyFixing_refl _, fun _ => rfl, ?_, ?_, by simp⟩,
    ⟨{x : Pt | ‖val x‖ ^ 2 < 0.40}, univ, twist, fun _ => Diffeomorph.refl (𝓡∂ 4) Pt ∞,
      isOpen_lt (contMDiff_val.continuous.norm.pow 2) continuous_const, ?_,
      ⟨contMDiff_twistFun, twist_zero, fun τ (x : Pt) hx => twist_eq_self τ ?_⟩,
      isOpen_univ, subset_univ _, isIsotopyFixing_refl _, fun _ => rfl, ?_, ?_, by simp⟩, ?_, ?_⟩
  · exact (congrArg₂ (· ∪ ·) (image_empty _) rfl).trans (empty_union _) |>.symm
  · exact (congrArg₂ (· ∪ ·) (image_empty _) rfl).trans (empty_union _) |>.symm
  · rintro _ ⟨(x : Pt), rfl⟩
    show ‖(half x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 < 0.40
    rw [coe_half, norm_half_smul]
    norm_num
    nlinarith [norm_val_le x, norm_nonneg (val x)]
  · rcases hx with hx | hx
    · exact Or.inl (le_of_lt hx)
    · refine Or.inr ?_
      rw [(isBoundaryPoint_iff x).1 hx]
      norm_num
  · show half '' (twist 1 '' sphereSurface.carrier) =
      id '' (∅ : Set Pt) ∪ (fun y => half (twist 1 y)) '' sphereSurface.carrier
    rw [image_empty, empty_union, image_image]
  · show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) ''
        (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (twist 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (twist 1)) ''
          sphereSurface.frames) =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) ''
          (∅ : Set (TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt)) ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (half ∘ twist 1))
          (tangentMap (𝓡∂ 4) (𝓡∂ 4) (half ∘ twist 1)) '' sphereSurface.frames
    rw [image_empty, empty_union, ← image_comp, Prod.map_comp_map, ← tangentMap_comp
      (contMDiff_half.mdifferentiable (by simp)) ((twist 1).mdifferentiable (by simp))]
  · intro e
    obtain ⟨q, p, rfl⟩ := nonempty_sphereSurface
    obtain ⟨y, ⟨_, ⟨p', rfl⟩, rfl⟩, hy⟩ := e.le (mem_image_of_mem half (mem_range_self p))
    exact twist_sphereEmb_notMem p' ⟨p, (half_injective hy).symm⟩
  · refine BallCobordism.equivalent_iff.2 ⟨ψ,
      ⟨contMDiff_angleTurn_param ha, fun (x : Pt) => angleTurn_eq_self (by simp),
        fun τ (x : Pt) hx => angleTurn_eq_self ?_⟩, fun (x : Pt) _ => ?_, ?_, ?_⟩
    · simp [a, (isBoundaryPoint_iff x).1 hx, profile_eq_zero (u := 4) (Or.inr (by norm_num))]
    · show ψ 1 (half (half x)) = half (half x)
      rw [hψ, twist_eq_self 1 (Or.inl ?_)]
      rw [coe_half, norm_half_smul]
      norm_num
      nlinarith [norm_val_le x, norm_nonneg (val x)]
    · show ψ 1 '' (half '' sphereSurface.carrier) = half '' (twist 1 '' sphereSurface.carrier)
      simp only [image_image, hψ]
    · have hc : ψ 1 ∘ half = half ∘ twist 1 := funext (hψ 1)
      show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
          (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) ''
            sphereSurface.frames) =
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) ''
          (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (twist 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (twist 1)) ''
            sphereSurface.frames)
      rw [← image_comp, ← image_comp, Prod.map_comp_map, Prod.map_comp_map,
        ← tangentMap_comp ((ψ 1).mdifferentiable (by simp))
          (contMDiff_half.mdifferentiable (by simp)),
        ← tangentMap_comp (contMDiff_half.mdifferentiable (by simp))
          ((twist 1).mdifferentiable (by simp)), hc]

/-- The radial annuli over a link of `ℝ³` are a cylinder. -/
theorem isCylinder_radial : ∀ {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    FurtherNotions.LinkedBalls.IsCylinder (BallCobordism.radial K) := fun K =>
  FurtherNotions.LinkedBalls.isCylinder_of_isStandard (BallCobordism.isStandard_radial K)

/-- The cylinders are the cobordisms that are the product over a link of `ℝ³` in coordinates which
identify both ends in the same way. -/
theorem isCylinder_iff_coordinates : ∀ (X : BallLink) (c : BallCobordism X X),
    FurtherNotions.LinkedBalls.IsCylinder c ↔
      ∃ (Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → X.space)
        (τ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents),
        c.IsCobordismInCoordinates Θ τ (Knot.LinkCobordism.cylinder K) ∧
          ∀ p, Θ (p, 0) = c.embedding (Θ (p, 1)) :=
  fun _ _ => FurtherNotions.LinkedBalls.isCylinder_iff

/-- A small sphere in the shell outside the half ball is no cylinder. -/
theorem not_isCylinder_sphere :
    ∃ f : BallCobordism BareShell.ball BareShell.ball, f.surface = sphereSurface ∧
      (∀ x : Pt, f.embedding x = half x) ∧ ¬ FurtherNotions.LinkedBalls.IsCylinder f := by
  refine ⟨sphereShell, rfl, fun _ => rfl, ?_⟩
  rintro ⟨Θ, -, -, -, hD, -, -, hS, -⟩
  obtain ⟨q, hq⟩ := nonempty_sphereSurface
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hD.ge (sphereShell.surface_subset' hq)
  exact (mem_iUnion.1 ((hS p t ht).1 hq)).elim fun i _ => i.elim0

/-- Equivalent cobordisms give one morphism. -/
theorem homMk_eq_of_equivalent : ∀ (X Y : BallLink) (f g : BallCobordism X Y),
    BallCobordism.Equivalent f g → BallCat.homMk f = BallCat.homMk g :=
  fun _ _ _ _ => FurtherNotions.LinkedBalls.homMk_eq_of_equivalent

/-- The morphism of a composite is the composite of the morphisms, inner one first. -/
theorem homMk_comp_eq : ∀ (X Y Z : BallLink) (f : BallCobordism X Y) (g : BallCobordism Y Z)
    (h : BallCobordism X Z), BallCobordism.IsComposite h f g →
      BallCat.homMk f ≫ BallCat.homMk g = BallCat.homMk h := fun _ _ _ _ _ _ hc =>
  FurtherNotions.RadialUnits.homMk_comp_eq_of_isComposite hc

/-- Every linked ball has a cylinder, and every cylinder over it is its identity. -/
theorem exists_cylinder_eq_id : ∀ X : BallLink,
    (∃ c : BallCobordism X X, FurtherNotions.LinkedBalls.IsCylinder c) ∧
      ∀ c : BallCobordism X X, FurtherNotions.LinkedBalls.IsCylinder c →
        BallCat.homMk c = 𝟙 (⟨X⟩ : BallCat) :=
  fun X => ⟨FurtherNotions.LinkedBalls.exists_isCylinder X, fun _ h => h.homMk_eq_id⟩

/-- Every morphism of the category is the class of a cobordism. -/
theorem exists_homMk_eq : ∀ (X Y : BallLink) (m : (⟨X⟩ : BallCat) ⟶ ⟨Y⟩),
    ∃ f : BallCobordism X Y, BallCat.homMk f = m :=
  fun _ _ => FurtherNotions.LinkedBalls.exists_homMk_eq

/-- The surface of a cylinder is empty exactly if the link is. -/
theorem isCylinder_nonempty_iff {X : BallLink} {c : BallCobordism X X}
    (h : FurtherNotions.LinkedBalls.IsCylinder c) :
    c.surface.carrier.Nonempty ↔ X.link.carrier.Nonempty := by
  obtain ⟨Θ, -, -, -, hD, -, -, hS, -⟩ := h
  refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨q, hq⟩ => ⟨q, links_subset_surface X X c (Or.inl hq)⟩⟩
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hD.ge (c.surface_subset' hq)
  exact ⟨_, (hS p t ht).1 hq⟩

/-- A functor that tells whether a surface is empty.  A ball with a link goes to the point, a bare
ball to the two truth values, and a cobordism with points makes them true. -/
def occupied : BallCat ⥤ Type :=
  CategoryTheory.Quotient.lift (BallRel (ball := id) fun f => f) (Paths.lift
    { obj := fun X : BallLink => {q : Prop // X.link.carrier.Nonempty → q}
      map := fun {X Y} f => ↾fun q => ⟨q.1 ∨ (f : BallCobordism X Y).surface.carrier.Nonempty,
        fun h => Or.inr (h.mono fun _ hy => links_subset_surface X Y f (Or.inl hy))⟩ })
    fun X Y p q r => by
      cases r with
      | isotopic h =>
        obtain ⟨ψ, -, -, -, h, -⟩ := h
        ext q
        exact Subtype.ext (congrArg (q.1 ∨ ·) (propext (h ▸ image_nonempty.symm)))
      | composite h =>
        obtain ⟨_, _, φ, χ, -, -, -, -, -, -, -, h, -⟩ := h
        ext q
        refine Subtype.ext (propext ((or_assoc).trans (or_congr_right ?_)))
        rw [h, union_nonempty, image_nonempty, image_nonempty, or_comm]
      | cylinder h =>
        ext q
        exact Subtype.ext (propext
          ⟨fun hq => hq.elim id fun hc => q.2 ((isCylinder_nonempty_iff h).1 hc), Or.inl⟩)

/-- A sphere and nothing give two morphisms. -/
theorem homMk_sphereShell_ne : BallCat.homMk sphereShell ≠ BallCat.homMk emptyShell := by
  intro h
  have hb : BareShell.ball.link.carrier.Nonempty → False := fun ⟨_, hq⟩ =>
    (mem_iUnion.1 hq).elim fun i _ => i.elim0
  have e := congrArg Subtype.val (ConcreteCategory.congr_hom (congrArg occupied.map h) ⟨False, hb⟩)
  exact ((Iff.of_eq e).1 (Or.inr nonempty_sphereSurface)).elim id fun ⟨_, hq⟩ => hq

/-- So the embedding alone does not determine the morphism. -/
theorem exists_homMk_ne :
    ∃ f g : BallCobordism BareShell.ball BareShell.ball,
      (∀ x, f.embedding x = g.embedding x) ∧ BallCat.homMk f ≠ BallCat.homMk g :=
  ⟨sphereShell, emptyShell, fun _ => rfl, homMk_sphereShell_ne⟩

/-- One class can hold the inner ball in two positions. -/
theorem exists_homMk_eq_moved :
    ∃ f g : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot),
      (∃ x, f.embedding x ≠ g.embedding x) ∧ BallCat.homMk f = BallCat.homMk g :=
  KhovanovStudies.Ball.exists_homMk_eq_and_embedding_ne

/-- The position of the inner ball is no further datum of a class: given two cobordisms, the class
of the first has a representative with the inner ball of the second, so every class is that of a
cobordism in one fixed shell. -/
theorem exists_homMk_eq_any_position : ∀ (X Y : BallLink) (f h : BallCobordism X Y),
    ∃ g : BallCobordism X Y, (∀ x, g.embedding x = h.embedding x) ∧
      BallCat.homMk f = BallCat.homMk g :=
  fun _ _ f h => KhovanovStudies.Ball.exists_homMk_eq_embedding_eq f h

/-- Cobordisms count relative to the whole boundary of the region between the balls: two have one
class if a diffeomorphism `D` of their regions that is the identity on both spheres carries one
oriented surface to the other. -/
theorem homMk_eq_of_diffeomorphic_regions : ∀ (X Y : BallLink) (f f' : BallCobordism X Y)
    (D : Y.space → Y.space),
    let R : Set Y.space := (f.embedding '' (𝓡∂ 4).interior X.space)ᶜ
    let T := tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D R
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ D R → InjOn D R →
    (∀ y ∈ R, Function.Bijective (mfderivWithin (𝓡∂ 4) (𝓡∂ 4) D R y)) →
    D '' R = (f'.embedding '' (𝓡∂ 4).interior X.space)ᶜ →
    (∀ y ∈ (𝓡∂ 4).boundary Y.space, D y = y) →
    (∀ x ∈ (𝓡∂ 4).boundary X.space, D (f.embedding x) = f'.embedding x) →
    D '' f.surface.carrier = f'.surface.carrier →
    Prod.map T T '' f.surface.frames = f'.surface.frames →
    BallCat.homMk f = BallCat.homMk f' := fun _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 =>
  FurtherNotions.LinkedBalls.IsRegionDiffeomorph.homMk_eq ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- A class tells which components of the two links its surfaces join: a function with two values
that is locally constant on one of them has the values on the links of such a function on any
other. -/
theorem exists_colouring_of_homMk_eq : ∀ (X Y : BallLink) (f g : BallCobordism X Y),
    BallCat.homMk f = BallCat.homMk g → ∀ κ : Y.space → Bool, ContinuousOn κ f.surface.carrier →
      ∃ κ' : Y.space → Bool, ContinuousOn κ' g.surface.carrier ∧
        (∀ x ∈ X.link.carrier, κ' (g.embedding x) = κ (f.embedding x)) ∧
          ∀ y ∈ Y.link.carrier, κ' y = κ y := by
  intro X Y f g h κ hκ
  have hS := links_subset_surface X Y f
  have hc : ∀ {γ : ℝ → Y.space}, Continuous γ → (∀ t, γ t ∈ f.surface.carrier) →
      ∀ t, κ (γ t) = κ (γ 0) := fun hγ hγS t =>
    PreconnectedSpace.constant inferInstance (hκ.comp_continuous hγ hγS)
  have hX := fun i => hc (γ := fun t => f.embedding (X.link i t))
    (f.contMDiff_embedding'.continuous.comp (X.link.contMDiff i).continuous)
    fun t => hS (Or.inr ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩)
  have hY := fun i => hc (γ := Y.link i) (Y.link.contMDiff i).continuous
    fun t => hS (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
  obtain ⟨κ', h1, h2, h3⟩ := FurtherNotions.LinkedBalls.extends_of_homMk_eq h ⟨κ, hκ, hX, hY⟩
  refine ⟨κ', h1, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact (h2 i t).trans (hX i t).symm
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact (h3 i t).trans (hY i t).symm

/-- Radial annuli over two circles are no identity if the inner ball is glued in after half a turn
that exchanges the circles, so they are no cylinder either. -/
theorem exists_exchange_ne_id :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
      (f : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K)),
      f.surface = BallCobordism.radialSurface K ∧
        f.embedding '' (𝓡∂ 4).interior Pt = half '' (𝓡∂ 4).interior Pt ∧
        BallCat.homMk f ≠ 𝟙 (⟨BallLink.unitBall K⟩ : BallCat) := by
  refine ⟨_, FurtherNotions.LinkedBalls.exchange, rfl, ?_, FurtherNotions.LinkedBalls.homMk_exchange_ne_id⟩
  exact (image_comp half (FurtherNotions.LinkedBalls.turnBall Real.pi) _).trans
    (congrArg (half '' ·) ((FurtherNotions.LinkedBalls.turnBall Real.pi).image_interior (by simp)))

/-- The unit laws hold before the cylinders are made identities: every link cobordism of space is
placed in the shell, and composing with the radial cylinder over either of its links gives an
equivalent cobordism. -/
theorem link_cobordism_unit_laws : ∀ {n m : ℕ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (S : Knot.LinkCobordism K K'),
    (∃ f : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K'),
      f.IsStandard retract retract S) ∧
    ∀ f : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K'),
      f.IsStandard retract retract S →
        (∃ g : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K'),
          g.IsComposite (BallCobordism.radial K) f ∧ f.Equivalent g) ∧
        ∃ g : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K'),
          g.IsComposite f (BallCobordism.radial K') ∧ f.Equivalent g :=
  fun K _ S => ⟨FloerLinks.Ball.exists_isStandard_unitBall S,
    fun _ hf => FurtherNotions.RadialUnits.exists_isComposite_of_isStandard K hf⟩

/-- The composites and the unit law alone identify equivalent cobordisms: whatever gives every
cobordism a morphism of some category, composites to composites and identities to cylinders, has
one value on them. -/
theorem map_eq_of_equivalent : ∀ {C : Type*} [Category* C] (o : BallLink → C)
    (F : ∀ {X Y : BallLink}, BallCobordism X Y → (o X ⟶ o Y)),
    (∀ {X Y Z : BallLink} (f : BallCobordism X Y) (g : BallCobordism Y Z) (h : BallCobordism X Z),
      h.IsComposite f g → F f ≫ F g = F h) →
    (∀ {X : BallLink} (c : BallCobordism X X), FurtherNotions.LinkedBalls.IsCylinder c → F c = 𝟙 _) →
    ∀ {X Y : BallLink} (f g : BallCobordism X Y), f.Equivalent g → F f = F g := by
  intro C _ o F hF hc X Y f g h
  have hcarry : ∀ {f g : BallCobordism X Y}, AdditionalLemmas.LinkedBalls.IsCarriedTo f g →
      F f = F g := fun h => by
    obtain ⟨e, e', k, he, he', h1, h2⟩ := FurtherNotions.LinkedBalls.exists_isComposite_of_isCarriedTo h
    have h1 := hF _ _ _ h1
    have h2 := hF _ _ _ h2
    rw [hc e he, Category.comp_id] at h1
    rw [hc e' he', Category.comp_id] at h2
    exact h1.trans h2.symm
  obtain ⟨f₁, f₂, f₃, V, U, ⟨hV, hbV, h₁⟩, h₂, ⟨hU, hfU, h₃⟩, h₄⟩ :=
    AdditionalLemmas.LinkedBalls.exists_isTurned h
  obtain ⟨c, hcX⟩ := FurtherNotions.LinkedBalls.exists_isCylinder X
  obtain ⟨d, hdY⟩ := FurtherNotions.LinkedBalls.exists_isCylinder Y
  obtain ⟨k, hk⟩ := FloerLinks.LinkedBall.exists_isComposite c f₁
  obtain ⟨k', hk'⟩ := FloerLinks.LinkedBall.exists_isComposite f₃ d
  have e1 := (hF _ _ _ (AdditionalLemmas.LinkedBalls.isComposite_of_isTurned_outer hV hbV h₁ hk)).trans
    (hF _ _ _ hk).symm
  have e2 := (hF _ _ _ (AdditionalLemmas.LinkedBalls.isComposite_of_isTurned_inner hU hfU h₃ hk')).trans
    (hF _ _ _ hk').symm
  rw [hc c hcX, Category.id_comp, Category.id_comp] at e1
  rw [hc d hdY, Category.comp_id, Category.comp_id] at e2
  exact e1.trans ((hcarry h₂).trans (e2.trans (hcarry h₄)))

/-- Isotopic cobordisms are related, although their surfaces differ. -/
theorem exists_ballRel_ne :
    ∃ f g : BallCobordism BareShell.ball BareShell.ball, f.surface.carrier ≠ g.surface.carrier ∧
      BallRel (ball := id) (fun f => f)
        (@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball f)
        (@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball g) :=
  ⟨sphereShell, twistedShell, fun h => not_subset_twistedSphere h.le,
    .isotopic (equivalent_twistedShell true)⟩

/-- The relations do not identify a sphere with nothing. -/
theorem not_ballRel :
    ∃ f g : BallCobordism BareShell.ball BareShell.ball,
      ¬ BallRel (ball := id) (fun f => f)
        (@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball f)
        (@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball g) :=
  exists_homMk_ne.elim fun f hg => hg.elim fun g h =>
    ⟨f, g, fun hr => h.2 (CategoryTheory.Quotient.sound _ hr)⟩

/-- Every framed link of `ℝ³` has a framed cobordism: the annuli over it, framed at both ends by the
images of its vectors. -/
theorem exists_framed_annuli : ∀ {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)), IsFrame K ν →
    ∃ f : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K) true,
      f.surface = BallCobordism.radialSurface K ∧ f.inner = f.outer ∧
        f.outer = {v | ∃ i t, v = tangentMap (𝓡 3) (𝓡∂ 4) chart
          (⟨K i t, ν i t⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} :=
  fun _ _ h => ⟨BallCobordism.framedRadial h, rfl, rfl, radialNormals_one⟩

/-- The two ends of a framed surface can have different framings: those of the annuli over a framed
link can grow to twice their length. -/
theorem exists_framed_annuli_growing : ∀ {n : ℕ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)), IsFrame K ν →
    ∃ f : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K) true,
      f.surface = BallCobordism.radialSurface K ∧ f.inner = radialNormals K ν {1} ∧
        f.outer = radialNormals K (fun i t => (2 : ℝ) • ν i t) {1} :=
  fun _ _ h => ⟨BallCobordism.growingRadial h, rfl, rfl, rfl⟩

/-- An unframed cobordism has no data besides the embedding and the surface. -/
theorem eq_of_unframed : ∀ (X Y : BallLink) (f g : BallCobordism X Y),
    f.embedding = g.embedding → f.surface = g.surface → f = g := by
  rintro X Y ⟨e, _, _, _, _, S, _, _, _, _, a, b, c, h1, h2, h3⟩
    ⟨e', _, _, _, _, S', _, _, _, _, a', b', c', h1', h2', h3'⟩ he hS
  subst he hS h1 h2 h3 h1' h2' h3'
  rfl

/-- The framing of a framed surface has one vector at each point, and it is nowhere tangent to the
surface. -/
theorem framing_nowhere_tangent : ∀ (X Y : BallLink) (f : BallCobordism X Y true),
    (∀ y ∈ f.surface.carrier, ∃! v, v ∈ f.framing ∧ v.1 = y) ∧
      ∀ (y : Y.space) (u v w : TangentSpace (𝓡∂ 4) y), ((⟨y, u⟩, ⟨y, v⟩) :
        TangentBundle (𝓡∂ 4) Y.space × TangentBundle (𝓡∂ 4) Y.space) ∈ f.surface.frames →
          ⟨y, w⟩ ∈ f.framing → LinearIndependent ℝ ![u, v, w] := by
  refine fun X Y f => ⟨fun y hy => ?_, fun y u v w => f.linearIndependent_framing⟩
  obtain ⟨v, hv, e⟩ := f.bijOn_framing.surjOn hy
  exact ⟨v, ⟨hv, e⟩, fun w hw => f.bijOn_framing.injOn hw.1 hv (hw.2.trans e.symm)⟩

/-- The framings of the two links are what the framing of the surface is on the two spheres, and
they are tangent to the spheres. -/
theorem framing_at_ends : ∀ (X Y : BallLink) (f : BallCobordism X Y true),
    f.outer = {v ∈ f.framing | v.1 ∈ (𝓡∂ 4).boundary Y.space} ∧
      f.inner = tangentMap (𝓡∂ 4) (𝓡∂ 4) f.embedding ⁻¹' f.framing ∧
      (∀ v ∈ f.outer, v.2 ∈ boundaryTangentSpace (𝓡∂ 4) v.1) ∧
        ∀ v ∈ f.inner, v.2 ∈ boundaryTangentSpace (𝓡∂ 4) v.1 := fun _ _ f =>
  ⟨f.outer_eq, f.inner_eq, fun _ hv => (f.mem_boundaryTangentSpace_of_mem_outer hv).1,
    fun _ hv => (f.mem_boundaryTangentSpace_of_mem_inner hv).1⟩

/-- A field along the unknot that points out of the ball frames the unknot in the ball, but not in
the sphere. -/
theorem exists_not_isFraming : ∃ (X : BallLink) (K : Lasagna.OrientedFramedLink (𝓡∂ 4) X.space),
    K.carrier = X.link.carrier ∧ ¬ X.IsFraming K.framing := by
  obtain ⟨L, h1, h2⟩ := exists_framedLink (K := Knot.unknot) (w := sphereCurve Knot.unknot)
    (contDiff_sphereCurve _) (periodic_sphereCurve _) fun i t a e => by
      have := independent_sphereCurve Knot.unknot i t (a := 1) (b := -a) (by
        rw [one_smul, neg_smul, ← e, add_neg_cancel])
      exact one_ne_zero this.1
  refine ⟨BallLink.unitBall Knot.unknot, L, h1, fun h => ?_⟩
  have hp := norm_sphereCurve Knot.unknot 0 0
  let x : Pt := UnitBall.link Knot.unknot 0 0
  have ht := h.2 ⟨x, UnitBall.radial x⟩ (h2.ge ⟨0, 0, rfl, mfderiv_val_radial x⟩)
  exact (radial_zero_neg (p := x) hp).ne
    ((Manifold.mem_boundaryTangentSpace_iff ((isBoundaryPoint_iff x).2 hp) _).1 ht)

/-- Equivalent framed cobordisms have the same framings of the two links. -/
theorem framings_eq_of_equivalent : ∀ (X Y : BallLink) (f g : BallCobordism X Y true)
    (rel : Bool), f.Equivalent g rel → f.inner = g.inner ∧ f.outer = g.outer :=
  fun _ _ _ _ _ h => h.framings_eq

/-- Framed cobordisms with one surface and different framings are not equivalent. -/
theorem exists_framed_not_equivalent : ∃ (X : BallLink) (f g : BallCobordism X X true),
    f.embedding = g.embedding ∧ f.surface = g.surface ∧ ¬ f.Equivalent g ∧ ¬ f.Equivalent g true :=
  ⟨_, BallCobordism.framedRadial (isFrame_unknot.smul two_ne_zero),
    BallCobordism.framedRadial isFrame_unknot, rfl, rfl,
    fun h => radialNormals_smul_ne isFrame_unknot 0 (by norm_num) h.framings_eq.2,
    fun h => radialNormals_smul_ne isFrame_unknot 0 (by norm_num) h.framings_eq.2⟩

/-- In a composite of framed cobordisms the framings of the middle link agree, and those of the
other two links are the ones of the composite. -/
theorem isComposite_framings_eq : ∀ (X Y Z : BallLink) (f : BallCobordism X Y true)
    (g : BallCobordism Y Z true) (h : BallCobordism X Z true), h.IsComposite f g →
      h.inner = f.inner ∧ f.outer = g.inner ∧ h.outer = g.outer :=
  fun _ _ _ _ _ _ h => h.framings_eq

/-- Two framed annuli one in the other have the long annulus as a composite, but not with another
framing. -/
theorem exists_framed_isComposite : ∃ (X : BallLink) (f g h h' : BallCobordism X X true),
    h.IsComposite f g ∧ h'.embedding = h.embedding ∧ h'.surface = h.surface ∧
      ¬ h'.IsComposite f g :=
  ⟨_, BallCobordism.framedRadial isFrame_unknot, BallCobordism.framedRadial isFrame_unknot,
    BallCobordism.framedLongRadial isFrame_unknot,
    BallCobordism.framedLongRadial (isFrame_unknot.smul two_ne_zero),
    BallCobordism.isComposite_framedLongRadial isFrame_unknot, rfl, rfl, fun h =>
      radialNormals_smul_ne isFrame_unknot 0 (by norm_num) h.framings_eq.1⟩

/-- The framed annuli over a framed link are a cylinder. -/
theorem isCylinder_framedRadial : ∀ {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (h : IsFrame K ν),
    FurtherNotions.LinkedBalls.IsCylinder (BallCobordism.framedRadial h) := fun _ _ h =>
  BallCobordism.isCylinder_framedRadial h

/-- With a framing that is no product the annulus over the unknot is no cylinder. -/
theorem exists_framed_not_isCylinder : ∃ (X : BallLink) (c c' : BallCobordism X X true),
    FurtherNotions.LinkedBalls.IsCylinder c ∧ c'.embedding = c.embedding ∧ c'.surface = c.surface ∧
      ¬ FurtherNotions.LinkedBalls.IsCylinder c' :=
  ⟨_, BallCobordism.framedRadial isFrame_unknot, BallCobordism.growingRadial isFrame_unknot,
    BallCobordism.isCylinder_framedRadial isFrame_unknot, rfl, rfl, fun h =>
      radialNormals_smul_ne isFrame_unknot 0 (by norm_num) h.inner_eq_outer.symm⟩

/-- Without components a link has the empty framing. -/
theorem isFraming_empty : BareShell.ball.IsFraming ∅ := by
  obtain ⟨K, h1, h2⟩ := Lasagna.OrientedFramedLink.exists_tangents_eq_empty (I := 𝓡∂ 4) (W := Pt)
  refine ⟨⟨K, ?_, h2⟩, fun _ h => h.elim⟩
  refine ((congrArg (Bundle.TotalSpace.proj '' ·) h1).trans (image_empty _)).trans ?_
  exact (eq_empty_of_forall_notMem fun _ hx => (mem_iUnion.1 hx).elim fun i _ => i.elim0).symm

/-- The small sphere lies in a hyperplane. -/
theorem dVal_sphereEmb_zero (s : OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (w : TangentSpace (𝓡∂ 2) s) :
    dVal (sphereEmb s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) sphereEmb s w) 0 = 0 := by
  have hv : MDifferentiableAt (𝓡∂ 2) (𝓡 4) (fun x => val (sphereEmb x)) s :=
    (contMDiff_val.comp contMDiff_sphereEmb).mdifferentiableAt (by simp)
  have h := ((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
    (x := val (sphereEmb s))).hasMFDerivAt.comp s hv.hasMFDerivAt
  have hc : (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) ∘
      (fun x => val (sphereEmb x)) = fun _ => 0 := funext fun x => by
    show val (sphereEmb x) 0 = 0
    rw [sphereEmb, show val (retract _) = _ from coe_retract ((norm_le _).2.trans (by norm_num))]
    simp [include3]
  rw [hc] at h
  rw [dVal_mfderiv (contMDiff_sphereEmb.mdifferentiableAt (by simp))]
  exact DFunLike.congr_fun (hasMFDerivAt_unique h (hasMFDerivAt_const _ _)) w

/-- The vectors of the first axis frame the small sphere. -/
theorem exists_framed_sphere : ∃ S : Lasagna.Surface (𝓡∂ 4) Pt,
    S.carrier = sphereSurface.carrier ∧ S.frames = sphereSurface.frames ∧
      S.normal = {v | v.1 ∈ sphereSurface.carrier ∧ dVal v.1 v.2 = EuclideanSpace.single 0 1} := by
  refine exists_surface_field sphereSurface contDiff_const ?_
  rintro _ ⟨s, b, -, rfl⟩ x y h
  have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) h
  simp [dVal_sphereEmb_zero] at this

/-- The halved ball with the small framed sphere in the shell. -/
def framedSphereShell : BallCobordism BareShell.ball BareShell.ball true :=
  { sphereShell with
    inner := ∅
    outer := ∅
    framing := {v | v.1 ∈ sphereSurface.carrier ∧
      dVal v.1 v.2 = EuclideanSpace.single (0 : Fin 4) (1 : ℝ)}
    isFraming' := ⟨isFraming_empty, isFraming_empty, exists_framed_sphere, by simp⟩ }

/-- The halved ball with nothing in the shell, as a framed cobordism. -/
def framedEmptyShell : BallCobordism BareShell.ball BareShell.ball true :=
  { emptyShell with
    inner := ∅
    outer := ∅
    framing := ∅
    isFraming' := by
      obtain ⟨S, h1, -, h2, h3⟩ := Lasagna.Surface.exists_carrier_eq_empty (I := 𝓡∂ 4) (W := Pt)
      exact ⟨isFraming_empty, isFraming_empty, ⟨S, h1, h2, h3⟩, by simp⟩ }

/-- The framed sphere can be twisted too: an isotopy carries the framing along. -/
theorem exists_framed_equivalent_ne : ∃ f g : BallCobordism BareShell.ball BareShell.ball true,
    f.Equivalent g ∧ f.Equivalent g true ∧ ¬ f.surface.carrier ⊆ g.surface.carrier := by
  obtain ⟨S, h1, h2, h3⟩ := exists_framed_sphere
  obtain ⟨T, k1, -, k2, k3⟩ := S.exists_image uniqueMDiffOn_univ (subset_univ _)
    (twist 1).contMDiff.contMDiffOn (twist 1).injective.injOn fun x _ => by
      rw [mfderivWithin_univ]
      exact ((twist 1).mfderivToContinuousLinearEquiv (by simp) x).injective
  rw [tangentMapWithin_univ] at k2 k3
  let g : BallCobordism BareShell.ball BareShell.ball true :=
    { twistedShell with
      inner := ∅
      outer := ∅
      framing := tangentMap (𝓡∂ 4) (𝓡∂ 4) (twist 1) '' framedSphereShell.framing
      isFraming' := ⟨isFraming_empty, isFraming_empty, ⟨T, k1.trans (congrArg _ h1),
        k2.trans (congrArg _ h2), k3.trans (congrArg _ h3)⟩, by simp⟩ }
  have key : ∀ rel, framedSphereShell.Equivalent g rel := fun _ =>
    ⟨twist, ⟨isIsotopyFixing_twist.1, twist_zero,
        fun t x hx => isIsotopyFixing_twist.2.2 t x (Or.inl hx)⟩,
      fun _ t x _ => twist_half t x, fun x _ => twist_half 1 x, rfl, rfl, rfl⟩
  exact ⟨framedSphereShell, g, key false, key true, not_subset_twistedSphere⟩

/-- The class of an arrow between linked balls with framed links. -/
def framedClass {A B : FramedBallLink} (f : A ⟶ B) : (⟨A⟩ : BallCat true) ⟶ ⟨B⟩ :=
  (CategoryTheory.Quotient.functor _).map f.toPath

/-- It is the class of its framed cobordism. -/
theorem framedClass_eq_homMk {X Y : BallLink} (f : BallCobordism X Y true) :
    framedClass (A := ⟨⟨X, f.inner⟩, f.isFraming'.1⟩) (B := ⟨⟨Y, f.outer⟩, f.isFraming'.2.1⟩)
      ⟨f, rfl, rfl⟩ = BallCat.homMk f :=
  rfl

/-- Framed cobordisms that are isotopic relative to both spheres give one morphism. -/
theorem framedClass_eq_of_rel : ∀ {A B : FramedBallLink} (f g : A ⟶ B),
    f.1.Equivalent g.1 true → framedClass f = framedClass g :=
  fun _ _ h => CategoryTheory.Quotient.sound _ (.isotopic h)

/-- The morphism of a composite of framed cobordisms is the composite of the morphisms. -/
theorem framedClass_comp_eq : ∀ {A B C : FramedBallLink} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C),
    h.1.IsComposite f.1 g.1 → framedClass f ≫ framedClass g = framedClass h :=
  fun f g h hc => CategoryTheory.Quotient.sound
    (BallRel (V := FramedBallLink) (ball := fun A => A.1.1) fun f => f.1)
    (BallRel.composite (f := f) (g := g) (h := h) hc)

/-- A framed cylinder is the identity of its framed link. -/
theorem framedClass_eq_id : ∀ {A : FramedBallLink} (c : A ⟶ A),
    FurtherNotions.LinkedBalls.IsCylinder c.1 → framedClass c = 𝟙 (⟨A⟩ : BallCat true) :=
  fun _ hc => (CategoryTheory.Quotient.sound _ (.cylinder hc)).trans
    ((CategoryTheory.Quotient.functor _).map_id _)

/-- Two framed cobordisms have a composite exactly if their framings of the middle link agree. -/
theorem exists_framed_isComposite_iff : ∀ (X Y Z : BallLink) (f : BallCobordism X Y true)
    (g : BallCobordism Y Z true),
    (∃ h : BallCobordism X Z true, h.IsComposite f g) ↔ f.outer = g.inner :=
  fun _ _ _ f g => ⟨fun ⟨_, h⟩ => h.framings_eq.2.1, f.exists_isComposite_framed g⟩

/-- Framings that agree along the middle link need not fit smoothly: that of the inner cobordism,
carried along, and that of the outer one can meet in a bend, and then they frame no surface
together.  So composites take them up to isotopy. -/
theorem exists_union_framing_ne : ∃ (X : BallLink) (f g : BallCobordism X X true),
    f.outer = g.inner ∧ ∀ S : Lasagna.Surface (𝓡∂ 4) X.space,
      S.normal ≠ tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding '' f.framing ∪ g.framing := by
  refine ⟨_, BallCobordism.framedRadial isFrame_unknot, BallCobordism.growingRadial isFrame_unknot,
    rfl, fun S h => normal_ne_bent isFrame_unknot 0 S (h.trans (congrArg (· ∪ _) ?_))⟩
  refine (image_half_radialNormals (Icc_subset_Icc_left (by norm_num))).trans ?_
  rw [image_mul_left_Icc (by norm_num) (by norm_num)]
  norm_num

/-- Every morphism of the framed category is the class of a framed cobordism. -/
theorem exists_framedClass_eq : ∀ {A B : FramedBallLink} (m : (⟨A⟩ : BallCat true) ⟶ ⟨B⟩),
    ∃ f : A ⟶ B, framedClass f = m := by
  intro A B m
  let Q := CategoryTheory.Quotient.functor
    (BallRel (V := FramedBallLink) (ball := fun A => A.1.1) fun f => f.1)
  obtain ⟨p, rfl⟩ := Quot.exists_rep m
  have key : ∀ {C : FramedBallLink} (p : @Quiver.Path FramedBallLink _ A C), ∃ f : A ⟶ C,
      framedClass f = Q.map (X := A) (Y := C) p := fun {C} p => by
    induction p with
    | nil =>
      obtain ⟨c, h1, h2, hc⟩ := FurtherNotions.LinkedBalls.exists_framed_isCylinder A.2
      exact ⟨⟨c, h1, h2⟩, (framedClass_eq_id _ hc).trans (Q.map_id A).symm⟩
    | @cons C D p g ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨h, hh⟩ := f.1.exists_isComposite_framed g.1 (f.2.2.trans g.2.1.symm)
      obtain ⟨h1, -, h2⟩ := hh.framings_eq
      refine ⟨⟨h, h1.trans f.2.1, h2.trans g.2.2⟩, ?_⟩
      rw [← framedClass_comp_eq f g _ hh, hf]
      exact (Q.map_comp (X := A) (Y := C) (Z := D) p
        (@Quiver.Hom.toPath FramedBallLink _ C D g)).symm
  exact key p

/-- The framed annuli over a framed link of `ℝ³` are the identity of that framed link. -/
theorem homMk_framedRadial {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsFrame K ν) :
    BallCat.homMk (BallCobordism.framedRadial h) = 𝟙 _ :=
  framedClass_eq_id _ (BallCobordism.isCylinder_framedRadial h)

/-- The class of an arrow without its framings. -/
def forgetArrow : FramedBallLink ⥤q BallCat where
  obj A := ⟨A.1.1⟩
  map f := BallCat.homMk f.1.unframe

/-- Forgetting the framings is a functor to the category of unframed links and cobordisms. -/
def forgetFraming : BallCat true ⥤ BallCat :=
  CategoryTheory.Quotient.lift _ (Paths.lift forgetArrow) fun _ _ _ _ r => by
    have key : ∀ {A B : FramedBallLink} (f : A ⟶ B),
        (Paths.lift forgetArrow).map f.toPath = BallCat.homMk f.1.unframe :=
      fun f => Paths.lift_toPath forgetArrow f
    cases r with
    | isotopic h =>
      exact (key _).trans ((CategoryTheory.Quotient.sound _
        (BallRel.isotopic h.unframe)).trans (key _).symm)
    | composite h =>
      exact ((Paths.lift forgetArrow).map_comp _ _).trans
        ((congrArg₂ CategoryStruct.comp (key _) (key _)).trans
          ((homMk_comp_eq _ _ _ _ _ _ h.unframe).trans (key _).symm))
    | cylinder h =>
      exact (key _).trans (FurtherNotions.LinkedBalls.IsCylinder.homMk_eq_id h.unframe)

/-- It takes the class of a framed cobordism to that of the unframed one. -/
theorem forgetFraming_homMk {X Y : BallLink} (f : BallCobordism X Y true) :
    forgetFraming.map (BallCat.homMk f) = BallCat.homMk f.unframe :=
  Paths.lift_toPath forgetArrow _

/-- The framed category does not collapse either: a framed sphere and nothing are two morphisms. -/
theorem homMk_framedSphereShell_ne :
    BallCat.homMk framedSphereShell ≠ BallCat.homMk framedEmptyShell := fun h =>
  homMk_sphereShell_ne ((forgetFraming_homMk framedSphereShell).symm.trans
    ((congrArg forgetFraming.map h).trans (forgetFraming_homMk framedEmptyShell)))

/-- They relate two cobordisms only if these embed the inner sphere in the same way. -/
theorem embedding_eq_of_ballRel : ∀ (X Y : BallLink) (f g : BallCobordism X Y),
    BallRel (ball := id) (fun f => f) (@Quiver.Hom.toPath BallLink _ X Y f)
      (@Quiver.Hom.toPath BallLink _ X Y g) →
        ∀ x ∈ (𝓡∂ 4).boundary X.space, f.embedding x = g.embedding x := by
  intro X Y f g h
  cases h with
  | isotopic h => exact embedding_eq_of_rel _ _ _ _ h

/-- The relations make one cobordism of a small sphere and then nothing: the inner ball is halved
twice, so the halved ball is none. -/
theorem exists_ballRel_comp :
    ∃ f g h : BallCobordism BareShell.ball BareShell.ball, f.surface = sphereSurface ∧
      g.surface.carrier = ∅ ∧
      BallRel (ball := id) (fun f => f)
        ((@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball f).comp
          (@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball g))
        (@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball h) ∧
      ∀ k : BallCobordism BareShell.ball BareShell.ball, (∀ x : Pt, k.embedding x = half x) →
        ¬ BallRel (ball := id) (fun f => f)
          ((@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball f).comp
            (@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball g))
          (@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball k) := by
  obtain ⟨f, g, h, hf, hg, he, hc⟩ := exists_isComposite
  refine ⟨f, g, h, hf, hg, .composite hc, fun k hk r => ?_⟩
  cases r with
  | composite r =>
    obtain ⟨_, _, _, _, -, -, -, -, -, -, e, -⟩ := hc
    obtain ⟨_, _, _, _, -, -, -, -, -, -, e', -⟩ := r
    have h1 : half (retract (EuclideanSpace.single 3 1)) = half (half _) :=
      (hk _).symm.trans ((e' _).trans ((e _).symm.trans (he _)))
    have h2 := congrArg (fun z : Pt => ‖(z : EuclideanSpace ℝ (Fin 4))‖) (half_injective h1)
    change ‖(retract _ : EuclideanSpace ℝ (Fin 4))‖ = ‖(half _ : EuclideanSpace ℝ (Fin 4))‖ at h2
    rw [coe_half, norm_half_smul, coe_retract (by simp)] at h2
    norm_num at h2

/-- The relations make the annuli over a link the empty word, but not a sphere. -/
theorem ballRel_nil : (∀ {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    BallRel (ball := id) (fun f => f)
      (@Quiver.Hom.toPath BallLink _ _ _ (BallCobordism.radial K)) Quiver.Path.nil) ∧
    ∃ f : BallCobordism BareShell.ball BareShell.ball, f.surface = sphereSurface ∧
      ¬ BallRel (ball := id) (fun f => f)
        (@Quiver.Hom.toPath BallLink _ BareShell.ball BareShell.ball f) Quiver.Path.nil := by
  refine ⟨fun K => .cylinder (isCylinder_radial K), ?_⟩
  obtain ⟨f, hf, -, hn⟩ := not_isCylinder_sphere
  refine ⟨f, hf, fun r => ?_⟩
  cases r with
  | cylinder r => exact hn r

/-- The relations shorten words by one letter or leave them as long as they are. -/
theorem length_of_ballRel : ∀ {X Y : Paths BallLink} (p q : X ⟶ Y),
    BallRel (ball := id) (fun f => f) p q →
      Quiver.Path.length q ≤ Quiver.Path.length p ∧
        Quiver.Path.length p ≤ Quiver.Path.length q + 1 := by
  intro X Y p q h
  cases h with
  | isotopic h => exact ⟨le_rfl, Nat.le_succ _⟩
  | composite h => exact ⟨Nat.le_succ _, le_rfl⟩
  | cylinder h => exact ⟨Nat.le_succ _, le_rfl⟩

end

end FoamCat.Cobordism.Sanity
