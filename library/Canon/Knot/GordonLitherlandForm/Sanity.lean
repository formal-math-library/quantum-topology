/-
Tests of transfer linking numbers and of the Gordon–Litherland form.
-/
import Canon.Knot.GordonLitherlandForm
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.PlaneDiscPush
import Canon.Lemmas.Knot.HalfTwistCore
import Canon.Lemmas.Knot.HalfTwistLinking
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Knot.SeifertMatrixHandle
import Canon.Lemmas.Knot.HandcuffGenus
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.VerticalLinking
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.GordonLitherland.BasedForm
import Canon.Lemmas.GordonLitherland.HomologyForm
import Canon.Lemmas.GordonLitherland.Nudge
import Canon.Lemmas.GordonLitherland.SignatureGlue
import Canon.Lemmas.Knot.EmptyLinkSeifert
import Canon.Lemmas.Knot.LinkSurfaceBoundary
import Canon.Lemmas.Knot.PlaneAnnulusDisc
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests of the Gordon–Litherland form

* On a surface the transfer linking number is unique.
* Values: `0` for the edge of the flat disc and the core of the flat annulus, `-2` for the core
  of the band with one full twist, and the odd number `-1` for the core of the band with half a
  twist, whose normal line is not trivial.
* On an oriented Seifert surface the transfer linking number of `a` and `b` is
  `lk (a, b⁺) + lk (b, a⁺)`, and there is exactly one Gordon–Litherland form; it is symmetric,
  with the matrix `S + Sᵀ` in a basis in which the Seifert form has the matrix `S`.
* A curve that links the unit circle once has transfer linking number twice that with it.
* The class of a curve is the Hurewicz image of every loop representing it; at curves that do
  not meet the form is twice their linking number, also across components.
* The band with half a twist, which is not orientable, has exactly one form, with value `-1`
  on its core; the empty surface has the zero form; a set that spans no link, like a point or
  the round sphere, has no form.
* A vector field tangent to the surface, at a single time or always, is no normal field.
-/

namespace Knot

namespace GordonLitherlandFormSanity

open scoped Manifold ContDiff Topology
open AlgebraicTopology

/-- On a compact surface the transfer linking number is unique. -/
theorem transferLinkingNumber_unique {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (hb : ∀ t, b t ∈ F) {m m' : ℤ}
    (h : IsTransferLinkingNumber F a b m) (h' : IsTransferLinkingNumber F a b m') : m = m' := by
  obtain ⟨ν, ⟨hν, hn⟩, he⟩ := h
  obtain ⟨ν', ⟨hν', hn'⟩, he'⟩ := h'
  obtain ⟨ε, h1, h2⟩ := (he.and he').exists
  rcases normalAlong_eq_or_eq_neg hint hedge hb hν.continuous hν'.continuous hn hn' with e | e
  · simp only [e] at h2
    omega
  · simp only [e, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h2
    omega

/-- On an oriented Seifert surface the transfer linking number of two closed curves is the
symmetrised linking number with push-offs to the positive side. -/
theorem isTransferLinkingNumber_iff_of_oriented {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) (m : ℤ) :
    IsTransferLinkingNumber F a b m ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (fun t => b t + ε • ν (b t)) +
        curveLinkingNumber b (fun t => a t + ε • ν (a t)) = m := by
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, hv⟩ := hF
  have hc : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  have key := eventually_twoSided_linking_eq hc hint hedge hν hunit
    (fun γ w h h' => (hv γ w h h').1) ha hb hpa hpb haF hbF
  have hn : ∀ t, ‖ν (b t)‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (b t), inner ℝ (ν (b t)) w = 0 :=
    fun t => ⟨hunit _ (hbF t), fun w hw => by
      refine inner_eq_zero_of_mem_tangentConeAt (C := L.carrier) (hbF t) ?_
        (fun γ u hγ h0 hd => h0 ▸ (hv γ u hγ hd).1) hw
      by_cases hp : b t ∈ L.carrier
      · exact Or.inr (hedge _ hp)
      · exact Or.inl (hint _ ⟨hbF t, hp⟩)⟩
  constructor
  · rintro ⟨ν', ⟨hν', hn'⟩, he'⟩
    filter_upwards [key, he'] with ε h1 h2
    rcases normalAlong_eq_or_eq_neg hint hedge hbF (hν.continuous.comp hb.continuous)
      hν'.continuous hn hn' with e | e
    · simp only [e, Function.comp_apply] at h2
      omega
    · simp only [e, Function.comp_apply, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h2
      omega
  · intro h
    refine ⟨fun t => ν (b t), ⟨hν.comp hb, hn⟩, ?_⟩
    filter_upwards [key, h] with ε h1 h2
    omega

/-- The transfer linking number of the edge of the flat disc with itself is zero. -/
theorem isTransferLinkingNumber_planeDisc :
    IsTransferLinkingNumber planeDisc unknotCurve unknotCurve 0 := by
  refine ⟨fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ), ⟨contDiff_const, fun t =>
    ⟨by simp, fun w hw => ?_⟩⟩, ?_⟩
  · have h := fderiv_eq_zero_of_mem_tangentConeAt
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        (x := unknotCurve t))
      (eventually_mem_nhdsWithin.mono fun x hx => by
        show x 2 = unknotCurve t 2
        rw [hx.1]; rfl) hw
    simpa [EuclideanSpace.inner_single_left] using h
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hu : ContDiff ℝ 1 unknotCurve := contDiff_unknotCurve.of_le (by simp)
    have hoff : ∀ {δ : ℝ}, δ ≠ 0 → ∀ s t, unknotCurve s ≠
        unknotCurve t + δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun hδ s t h => hδ (by
      simpa [unknotCurve] using (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h).symm)
    have h2 : ∀ {δ : ℝ}, δ ≠ 0 → curveLinkingNumber unknotCurve (fun t => unknotCurve (2 * t) +
        δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := fun {δ} hδ => by
      rw [curveLinkingNumber_comp_two_mul
          (β := fun t => unknotCurve t + δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) hu
          (hu.add contDiff_const) periodic_unknotCurve
          (fun t => by simp only [periodic_unknotCurve t]) (hoff hδ),
        curveLinkingNumber_add_vertical hu (fun t => rfl) hδ, mul_zero]
    have h3 := h2 (neg_ne_zero.2 (ne_of_gt hε))
    simp only [neg_smul, ← sub_eq_add_neg] at h3
    rw [h2 (ne_of_gt hε), h3]
    rfl

/-- The core of the band with half a twist has transfer linking number `-1` with itself, an odd
number, and no other. -/
theorem isTransferLinkingNumber_halfTwistBand_iff (m : ℤ) :
    IsTransferLinkingNumber halfTwistBand unknotCurve unknotCurve m ↔ m = -1 := by
  have h1 : IsTransferLinkingNumber halfTwistBand unknotCurve unknotCurve (-1) := by
    refine ⟨halfTwistNormal, ⟨contDiff_halfTwistNormal, fun t => ⟨norm_halfTwistNormal t,
      fun w hw => inner_halfTwistNormal_eq_zero t hw⟩⟩, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    rw [curveLinkingNumber_halfTwist_push hε.1 hε.2]
    rfl
  refine ⟨fun h => ?_, fun h => h ▸ h1⟩
  exact transferLinkingNumber_unique (C := {x | x ∈ halfTwistBand ∧ bandEdge x = 0})
    (fun p hp => isSurfaceAt_halfTwistBand hp.1 fun he => hp.2 ⟨hp.1, he⟩)
    (fun p hp => isSurfaceWithEdgeAt_halfTwistBand hp.1 hp.2) unknotCurve_mem_halfTwistBand h h1

/-- A field tangent to the flat disc is no normal field of it. -/
theorem not_isNormalAlong_tangent :
    ¬ IsTransferLinkingNumber.IsNormalAlong planeDisc unknotCurve
      (fun t => -unknotCurve t) := fun h => by
  have h0 := (h.2 0).2 _ (posTangentConeAt_subset_tangentConeAt (neg_unknotCurve_mem_cone 0))
  rw [real_inner_self_eq_norm_sq, (h.2 0).1] at h0
  norm_num at h0

/-- The core of the band with one full twist has transfer linking number `-2` with itself, twice
its linking number with a push-off to one side. -/
theorem isTransferLinkingNumber_twistedBand :
    IsTransferLinkingNumber twistedBand unknotCurve unknotCurve (-2) := by
  have hm : ∀ t, unknotCurve t ∈ twistedBand := fun t => bandCore_exp t ▸ (bandCore _).2
  have hF : IsSeifertMatrix.IsOrientedSurface bandLink twistedBand bandNormal := by
    refine ⟨⟨0, Surface.isOfType_cylinder.of_homeomorph bandHomeomorph.symm⟩, ?_, ?_,
      contDiff_bandNormal, fun p hp => norm_bandNormal hp,
      fun γ w hγ hw => twistedBand_velocity hγ hw⟩ <;> rw [carrier_bandLink]
    · exact fun p hp => isSurfaceAt_twistedBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
    · exact fun p hp => isSurfaceWithEdgeAt_twistedBand hp.1 hp.2
  rw [isTransferLinkingNumber_iff_of_oriented hF contDiff_unknotCurve contDiff_unknotCurve
    periodic_unknotCurve periodic_unknotCurve hm hm]
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  rw [curveLinkingNumber_unknotCurve_bandNormal hε.1 hε.2]
  rfl

/-- The longitude and the meridian of the torus with one hole have transfer linking number `-1`,
although the linking numbers with the one-sided push-offs are `0` and `-1`. -/
theorem isTransferLinkingNumber_handleSurface :
    IsTransferLinkingNumber handleSurface handleLongitude handleMeridian (-1) := by
  obtain ⟨⟨g, hg⟩, hint, hedge⟩ := Handcuff.isSeifertSurface_unknot_handleSurface
  have hF : IsSeifertMatrix.IsOrientedSurface unknot handleSurface handleNormal :=
    ⟨⟨g, hg⟩, hint, hedge, contDiff_handleNormal, fun _ hp => norm_handleNormal hp.1,
      fun _ _ hγ hw => handleSurface_velocity hγ hw⟩
  rw [isTransferLinkingNumber_iff_of_oriented hF contDiff_handleLongitude contDiff_handleMeridian
    periodic_handleLongitude periodic_handleMeridian
    (fun t => handleBasisLoop_zero_exp t ▸ (handleBasisLoop 0 _).2) handleMeridian_mem]
  obtain ⟨x₀, b, -, -, hev⟩ := exists_seifertForm_handleSurface
  filter_upwards [hev] with ε hε
  have h10 := hε 1 0
  have h01 := hε 0 1
  simp only [handleBasisLoop_zero_exp, handleBasisLoop_one_exp] at h10 h01
  rw [← h01, ← h10]
  rfl

/-- The zero field is no normal field: a normal field has unit length. -/
theorem not_isNormalAlong_zero :
    ¬ IsTransferLinkingNumber.IsNormalAlong planeDisc unknotCurve (fun _ => 0) := fun h => by
  simpa using (h.2 0).1

/-- The edge of the flat disc run along the two sides links a vertical circle through its centre
twice as often as the edge itself. -/
theorem isTransferLinkingNumber_planeDisc_xzCircle :
    IsTransferLinkingNumber planeDisc (xzCircle 1) unknotCurve (-2) := by
  refine ⟨fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ), ⟨contDiff_const, fun t =>
    ⟨by simp, fun w hw => ?_⟩⟩, ?_⟩
  · have h := fderiv_eq_zero_of_mem_tangentConeAt
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        (x := unknotCurve t))
      (eventually_mem_nhdsWithin.mono fun x hx => by
        show x 2 = unknotCurve t 2
        rw [hx.1]; rfl) hw
    simpa [EuclideanSpace.inner_single_left] using h
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    have h1 := curveLinkingNumber_xzCircle_vertical 2 (δ := ε)
      (by rw [abs_of_pos hε.1]; exact hε.2)
    have h2 := curveLinkingNumber_xzCircle_vertical 2 (δ := -ε)
      (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2)
    push_cast at h1 h2
    simp only [neg_smul, ← sub_eq_add_neg] at h2
    rw [h1, h2]
    rfl

/-- A field orthogonal to the surface at all times but one is no normal field: on the plane with
a vertical line attached, the vertical field fails at the moment of crossing the line. -/
theorem not_isNormalAlong_spike :
    ¬ IsTransferLinkingNumber.IsNormalAlong
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∨ (x 0 = 1 ∧ x 1 = 0)}
      (fun t => !₂[1 + t, 0, 0]) (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := fun h => by
  have hw : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ posTangentConeAt
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∨ (x 0 = 1 ∧ x 1 = 0)} !₂[1 + (0 : ℝ), 0, 0] := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    intro x hx
    obtain ⟨a, b, -, -, hab, rfl⟩ := hx
    right
    constructor <;> simp
    exact hab
  have := (h.2 0).2 _ (posTangentConeAt_subset_tangentConeAt hw)
  simp at this

/-- The first singular homology `H₁(F; ℤ)` of a set in `ℝ³`, as in the form. -/
noncomputable abbrev H₁ (F : Set (EuclideanSpace ℝ (Fin 3))) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of F))

/-- An oriented Seifert surface has exactly one Gordon–Litherland form.  In a basis of the first
singular homology carried by curves in which the Seifert form has the matrix `S`, this form is
symmetric and has the matrix `S + Sᵀ`. -/
theorem existsUnique_isGordonLitherlandForm_of_oriented {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface L F ν) {r : ℕ} (a : Fin r → C(Circle, F))
    (v : Module.Basis (Fin r) ℤ (H₁ F))
    (hsm : ∀ j, ContDiff ℝ ∞ fun t : ℝ => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hv : ∀ j, v j = IsGordonLitherlandForm.curveClass (a j))
    {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S) :
    (∃! G, IsGordonLitherlandForm F G) ∧ ∀ G, IsGordonLitherlandForm F G →
      (∀ i j, G (v i) (v j) = S i j + S j i) ∧ ∀ x y, G x y = G y x := by
  have hF' := hF
  obtain ⟨⟨g₀, hg₀⟩, hint, hedge, hν, hunit, hor⟩ := hF'
  have hc : IsCompact F := isCompact_iff_compactSpace.2 hg₀.compactSpace
  have := hg₀.connectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  let x₀ : F := Classical.arbitrary F
  have hper : ∀ c : C(Circle, F), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) :=
    fun c t => by simp only [Circle.periodic_exp t]
  choose γ hγ using fun j => FundamentalGroup.exists_representsLoop x₀ (a j)
  set w := v.map (GordonLitherland.baseEquiv x₀).symm with hw
  have hγv : ∀ j, w j = Additive.ofMul (Abelianization.of (γ j)) := fun j => by
    rw [hw, Module.Basis.map_apply, LinearEquiv.symm_apply_eq, GordonLitherland.baseEquiv_apply
      (hγ j), hv]
  have hcomp : (Matrix.toBilin v (S + S.transpose)).comp
      (GordonLitherland.baseEquiv x₀).toLinearMap (GordonLitherland.baseEquiv x₀).toLinearMap =
        Matrix.toBilin w (S + S.transpose) := by
    refine LinearMap.BilinForm.ext fun x y => ?_
    simp [Matrix.toBilin_apply, hw]
  have hGL : IsGordonLitherlandForm F (Matrix.toBilin v (S + S.transpose)) := by
    refine (GordonLitherland.isGordonLitherlandForm_iff
      (GordonLitherland.isSpanningSurface_of_isOrientedSurface hn hF) x₀).2 ?_
    rw [hcomp]
    intro c d g h hcs hds hgc hhd
    rw [isTransferLinkingNumber_iff_of_oriented hF hcs hds (hper c) (hper d)
      (fun t => (c _).2) (fun t => (d _).2)]
    set x : Fin 2 → Additive (Abelianization (FundamentalGroup F x₀)) :=
      ![Additive.ofMul (Abelianization.of g), Additive.ofMul (Abelianization.of h)] with hx
    have hP : ∀ i, Additive.ofMul (Abelianization.of (![g, h] i)) =
        ∑ j, w.toMatrix x j i • Additive.ofMul (Abelianization.of (γ j)) := fun i => by
      have := (w.sum_toMatrix_smul_self x i).symm
      simp only [hγv] at this
      fin_cases i <;> exact this
    have key := eventually_curveLinkingNumber_eq_sum hc hint hedge hν hunit
      (fun γ w h h' => (hor γ w h h').1) a γ hγ hsm ![c, d] ![g, h]
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
      (w.toMatrix x) hP
    filter_upwards [key, hS] with ε hk hε
    have h01 := hk 0 1
    have h10 := hk 1 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10
    rw [h01, h10, Matrix.toBilin_apply]
    have hε' : ∀ j l, curveLinkingNumber
        (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • ν (a l (Circle.exp t))) = S j l := fun j l => (hε j l).symm
    simp only [hε', Matrix.add_apply, Matrix.transpose_apply]
    have hx0 : ∀ j, w.toMatrix x j 0 = w.repr (Additive.ofMul (Abelianization.of g)) j :=
      fun j => rfl
    have hx1 : ∀ j, w.toMatrix x j 1 = w.repr (Additive.ofMul (Abelianization.of h)) j :=
      fun j => rfl
    simp only [hx0, hx1]
    rw [Finset.sum_comm (f := fun j l => w.repr (Additive.ofMul (Abelianization.of h)) j *
      S j l * w.repr (Additive.ofMul (Abelianization.of g)) l), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hsymm : ∀ x y, Matrix.toBilin v (S + S.transpose) x y =
      Matrix.toBilin v (S + S.transpose) y x := fun x y => by
    rw [Matrix.toBilin_apply, Matrix.toBilin_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, Matrix.transpose_apply]
    ring
  have hval : ∀ i j, Matrix.toBilin v (S + S.transpose) (v i) (v j) = S i j + S j i := fun i j => by
    classical
    simp [Matrix.toBilin_apply, Finsupp.single_apply, ite_mul, mul_ite, Matrix.transpose_apply]
  have huniq : ∀ G, IsGordonLitherlandForm F G → G = Matrix.toBilin v (S + S.transpose) :=
    fun G hG => LinearMap.BilinForm.ext_basis v fun i j => by
      rw [hv i, hv j]
      exact transferLinkingNumber_unique hint hedge (fun _ => (a j _).2)
        (hG.2 (a i) (a j) (hsm i) (hsm j)) (hGL.2 (a i) (a j) (hsm i) (hsm j))
  refine ⟨⟨_, hGL, huniq⟩, fun G hG => ?_⟩
  rw [huniq G hG]
  exact ⟨hval, hsymm⟩

/-- Two Gordon–Litherland forms of one surface agree on the classes of smooth closed curves. -/
theorem apply_eq_of_isGordonLitherlandForm {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {G G' : LinearMap.BilinForm ℤ (H₁ F)}
    (hG : IsGordonLitherlandForm F G) (hG' : IsGordonLitherlandForm F G')
    {a b : C(Circle, F)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hb : ContDiff ℝ ∞ fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    G (IsGordonLitherlandForm.curveClass a) (IsGordonLitherlandForm.curveClass b) =
      G' (IsGordonLitherlandForm.curveClass a) (IsGordonLitherlandForm.curveClass b) :=
  transferLinkingNumber_unique hint hedge (fun _ => (b _).2) (hG.2 a b ha hb) (hG'.2 a b ha hb)

/-- The class of a curve is the Hurewicz image of every loop that represents it: so the form
depends on curves only through their classes in `π₁` up to conjugation. -/
theorem curveClass_eq_loopClass {F : Set (EuclideanSpace ℝ (Fin 3))} {x₀ : F}
    {g : FundamentalGroup F x₀} {a : C(Circle, F)} (hg : FundamentalGroup.RepresentsLoop g a) :
    IsGordonLitherlandForm.curveClass a =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) x₀ (Additive.ofMul g) :=
  GordonLitherland.curveClass_eq_of_representsLoop hg

/-- Every Gordon–Litherland form of the band with half a twist has the value `-1` on the class
of the core. -/
theorem apply_core_halfTwistBand {G : LinearMap.BilinForm ℤ (H₁ halfTwistBand)}
    (hG : IsGordonLitherlandForm halfTwistBand G) {c : C(Circle, halfTwistBand)}
    (hc : ∀ t, (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = unknotCurve t) :
    G (IsGordonLitherlandForm.curveClass c) (IsGordonLitherlandForm.curveClass c) = -1 := by
  have e : (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = unknotCurve := funext hc
  have hs : ContDiff ℝ ∞ fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) :=
    e ▸ contDiff_unknotCurve
  have h := hG.2 c c hs hs
  rw [e, isTransferLinkingNumber_halfTwistBand_iff] at h
  exact h

/-- On the band with one full twist the Gordon–Litherland form exists and has the value `-2` on
the class of the core, whereas the zero form is none. -/
theorem exists_isGordonLitherlandForm_twistedBand :
    (∃ G, IsGordonLitherlandForm twistedBand G ∧
        G (IsGordonLitherlandForm.curveClass bandCore) (IsGordonLitherlandForm.curveClass bandCore) =
          -2) ∧
      ¬ IsGordonLitherlandForm twistedBand 0 := by
  have hF : IsSeifertMatrix.IsOrientedSurface bandLink twistedBand bandNormal := by
    refine ⟨⟨0, Surface.isOfType_cylinder.of_homeomorph bandHomeomorph.symm⟩, ?_, ?_,
      contDiff_bandNormal, fun p hp => norm_bandNormal hp,
      fun γ w hγ hw => twistedBand_velocity hγ hw⟩ <;> rw [carrier_bandLink]
    · exact fun p hp => isSurfaceAt_twistedBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
    · exact fun p hp => isSurfaceWithEdgeAt_twistedBand hp.1 hp.2
  have e : (fun t : ℝ => (bandCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = unknotCurve :=
    funext bandCore_exp
  have hsm : ∀ _ : Fin 1,
      ContDiff ℝ ∞ fun t : ℝ => (bandCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) :=
    fun _ => e ▸ contDiff_unknotCurve
  have hS : IsSeifertMatrix.OfCurves bandNormal
      (fun (_ : Fin 1) t => (bandCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun _ _ => (-1 : ℤ)) := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε i j
    rw [e]
    exact (curveLinkingNumber_unknotCurve_bandNormal hε.1 hε.2).symm
  have := hF.1.choose_spec.connectedSpace
  have : PathConnectedSpace twistedBand := pathConnectedSpace_of_surface hF.2.1 hF.2.2.1
  let x₀ : twistedBand := bandCore 1
  have hb : ∀ i, (bandBasis x₀).map (GordonLitherland.baseEquiv x₀) i =
      IsGordonLitherlandForm.curveClass bandCore := fun i => by
    obtain ⟨g, hg, hbg⟩ := exists_representsLoop_bandCore x₀ i
    rw [Module.Basis.map_apply, hbg, GordonLitherland.baseEquiv_apply hg]
  obtain ⟨⟨G, hG, -⟩, hall⟩ := existsUnique_isGordonLitherlandForm_of_oriented (by norm_num) hF
    (fun _ => bandCore) ((bandBasis x₀).map (GordonLitherland.baseEquiv x₀)) hsm hb hS
  have hv := (hall G hG).1
  have hval : G (IsGordonLitherlandForm.curveClass bandCore)
      (IsGordonLitherlandForm.curveClass bandCore) = -2 := by
    rw [← hb 0, hv]
    rfl
  refine ⟨⟨G, hG, hval⟩, fun h0 => ?_⟩
  have := apply_eq_of_isGordonLitherlandForm hF.2.1 hF.2.2.1 hG h0 (hsm 0) (hsm 0)
  rw [hval] at this
  simp at this

/-- On the flat annulus the Gordon–Litherland form vanishes on the class of the core. -/
theorem exists_isGordonLitherlandForm_planeAnnulus :
    ∃ G, IsGordonLitherlandForm planeAnnulus G ∧
      G (IsGordonLitherlandForm.curveClass annulusCore)
        (IsGordonLitherlandForm.curveClass annulusCore) = 0 := by
  have hF : IsSeifertMatrix.IsOrientedSurface annulusLink planeAnnulus
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    refine ⟨⟨0, Surface.isOfType_cylinder.of_homeomorph annulusHomeomorph.symm⟩,
      fun p hp => isSurfaceAt_planeAnnulus hp, fun p hp => isSurfaceWithEdgeAt_planeAnnulus hp,
      contDiff_const, fun p _ => by simp, fun γ w hγ hw => ?_⟩
    obtain ⟨h1, h2⟩ := planeAnnulus_velocity hγ hw 1
    refine ⟨h1, fun i t h0 => ?_⟩
    obtain ⟨d, hd, he⟩ := h2 i t h0
    rw [he, one_mul]
    exact hd
  have e : (fun t : ℝ => (annulusCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = unknotCurve :=
    funext annulusCore_exp
  have := hF.1.choose_spec.connectedSpace
  have : PathConnectedSpace planeAnnulus := pathConnectedSpace_planeAnnulus
  let x₀ : planeAnnulus := annulusCore 1
  have hb : ∀ i, (annulusBasis x₀).map (GordonLitherland.baseEquiv x₀) i =
      IsGordonLitherlandForm.curveClass annulusCore := fun i => by
    obtain ⟨g, hg, hbg⟩ := exists_representsLoop_annulusCore x₀ i
    rw [Module.Basis.map_apply, hbg, GordonLitherland.baseEquiv_apply hg]
  obtain ⟨⟨G, hG, -⟩, hall⟩ := existsUnique_isGordonLitherlandForm_of_oriented (by norm_num) hF
    (fun _ => annulusCore) ((annulusBasis x₀).map (GordonLitherland.baseEquiv x₀))
    (fun _ => e ▸ contDiff_unknotCurve) hb
    (S := fun _ _ => 0) (by
      filter_upwards [self_mem_nhdsWithin] with ε hε i j
      rw [e]
      exact (curveLinkingNumber_add_vertical (contDiff_unknotCurve.of_le (by simp)) (fun t => rfl)
        (ne_of_gt hε)).symm)
  exact ⟨G, hG, by rw [← hb 0, (hall G hG).1]; rfl⟩

/-- At the classes of two curves that do not meet, which may lie in different components of the
surface, the form is twice their linking number: `τ b` is then homotopic to `b` run twice off
`a`.  So the form lives on all of `H₁(F; ℤ)`, cross terms between components included. -/
theorem apply_eq_two_mul_linkingNumber_of_disjoint {F : Set (EuclideanSpace ℝ (Fin 3))}
    {G : LinearMap.BilinForm ℤ (H₁ F)} (hG : IsGordonLitherlandForm F G) {a b : C(Circle, F)}
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hb : ContDiff ℝ ∞ fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hab : ∀ z w, (a z : EuclideanSpace ℝ (Fin 3)) ≠ b w) :
    G (IsGordonLitherlandForm.curveClass a) (IsGordonLitherlandForm.curveClass b) =
      2 * curveLinkingNumber (fun t => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨⟨n, L, hL⟩, hall⟩ := hG
  obtain ⟨ν, hν, he⟩ := hall a b ha hb
  have hper : ∀ c : C(Circle, F), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) :=
    fun c t => by simp only [Circle.periodic_exp t]
  have hd : Function.Periodic
      (fun t : ℝ => (b (Circle.exp (2 * t)) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := fun t => by
    have h := (hper b).nat_mul 2 (2 * t)
    push_cast at h
    simpa [mul_add] using h
  have hN := hν.periodic_double hL.2.2.1 hL.2.2.2 (fun t => (b _).2) (hper b)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => (b (Circle.exp (2 * t)) : EuclideanSpace ℝ (Fin 3)) :=
    hb.comp (contDiff_const.mul contDiff_id)
  have hν2 : ContDiff ℝ ∞ fun t : ℝ => ν (2 * t) := hν.1.comp (contDiff_const.mul contDiff_id)
  have p := GordonLitherland.eventually_curveLinkingNumber_push ha (hper a) h2 hd hν2 hN
    (fun s t => hab _ _)
  have q := GordonLitherland.eventually_curveLinkingNumber_push ha (hper a) h2 hd hν2.neg
    (fun t => congrArg Neg.neg (hN t)) (fun s t => hab _ _)
  obtain ⟨ε, h, hp, hq⟩ := (he.and ((p.and q).filter_mono nhdsWithin_le_nhds)).exists
  have hq' := hq.2
  simp only [smul_neg, ← sub_eq_add_neg] at hq'
  rw [hp.2, hq', curveLinkingNumber_comp_two_mul (ha.of_le (by simp)) (hb.of_le (by simp))
    (hper a) (hper b) fun s t => hab _ _] at h
  omega

/-- The surface with no component carries the zero form. -/
theorem isGordonLitherlandForm_empty :
    IsGordonLitherlandForm ∅
      (0 : LinearMap.BilinForm ℤ (H₁ (∅ : Set (EuclideanSpace ℝ (Fin 3))))) :=
  ⟨⟨0, trivialLink 0, isCompact_empty, fun _ hp => hp.elim, fun _ hp => hp.1.elim,
    fun _ hp => absurd hp (by simp [Link.carrier_eq_empty])⟩, fun a => (a 1).2.elim⟩

/-- A form needs a surface: a single point has none, although all its closed curves are
constant. -/
theorem not_isGordonLitherlandForm_singleton
    (G : LinearMap.BilinForm ℤ (H₁ ({0} : Set (EuclideanSpace ℝ (Fin 3))))) :
    ¬ IsGordonLitherlandForm {0} G := by
  rintro ⟨⟨n, L, hL⟩, -⟩
  obtain ⟨y, hy, hyL⟩ := hL.2.1 0 (Set.mem_singleton 0)
  obtain ⟨i, t, ht⟩ := Link.mem_carrier.1 hyL
  have hsub := Link.subset_of_isSurfaceWithEdgeAt hL.2.2.2
  have hconst : ∀ t, L i t = 0 := fun t => hsub (L.apply_mem_carrier i t)
  exact L.deriv_ne_zero i t (by rw [show L.toFun i = fun _ => 0 from funext hconst, deriv_const])

/-- The band with half a twist, which is not orientable, has exactly one Gordon–Litherland form.
It is symmetric and has the value `-1` on the class of the core, so it is negative definite and
odd. -/
theorem existsUnique_isGordonLitherlandForm_halfTwistBand :
    (∃! G : LinearMap.BilinForm ℤ (H₁ halfTwistBand), IsGordonLitherlandForm halfTwistBand G) ∧
      ∀ G : LinearMap.BilinForm ℤ (H₁ halfTwistBand), IsGordonLitherlandForm halfTwistBand G →
        (∀ x y, G x y = G y x) ∧
          G (IsGordonLitherlandForm.curveClass halfTwistCore)
            (IsGordonLitherlandForm.curveClass halfTwistCore) = -1 := by
  have hspan : halfTwistKnot.IsSpanningSurface halfTwistBand := by
    refine ⟨isCompact_isConnected_halfTwistBand.1, Link.component_inter_nonempty
      isCompact_isConnected_halfTwistBand.2.isPreconnected ?_
      ⟨_, halfTwistKnot.apply_mem_carrier 0 0⟩, ?_, ?_⟩ <;>
      rw [carrier_halfTwistKnot]
    · exact fun p hp => hp.1
    · exact fun p hp => isSurfaceAt_halfTwistBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
    · exact fun p hp => isSurfaceWithEdgeAt_halfTwistBand hp.1 hp.2
  obtain ⟨hc, hint, hedge⟩ := And.intro hspan.1 hspan.2.2
  have : ConnectedSpace halfTwistBand :=
    isConnected_iff_connectedSpace.1 isCompact_isConnected_halfTwistBand.2
  have : PathConnectedSpace halfTwistBand := pathConnectedSpace_of_surface hint hedge
  let x₀ : halfTwistBand := halfTwistCore 1
  obtain ⟨g₀, hg₀⟩ := FundamentalGroup.exists_representsLoop x₀ halfTwistCore
  have hper : ∀ c : C(Circle, halfTwistBand), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) :=
    fun c t => by simp only [Circle.periodic_exp t]
  have e : (fun t : ℝ => (halfTwistCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = unknotCurve :=
    funext halfTwistCore_exp
  have hes : ContDiff ℝ ∞
      fun t : ℝ => (halfTwistCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) :=
    e ▸ contDiff_unknotCurve
  obtain ⟨W₀, hW₀⟩ := GordonLitherland.exists_hom_isTransferLinkingNumber hint hedge hc hes
    (hper _) (fun t => (halfTwistCore _).2) x₀
  have hW₀g : W₀ (Additive.ofMul (Abelianization.of g₀)) = -1 := by
    have h := hW₀ _ g₀ hes hg₀
    rw [e, isTransferLinkingNumber_halfTwistBand_iff] at h
    exact h
  -- every class is a multiple of that of the core
  have hgen : ∀ g : FundamentalGroup halfTwistBand x₀,
      Additive.ofMul (Abelianization.of g) = -W₀ (Additive.ofMul (Abelianization.of g)) •
        Additive.ofMul (Abelianization.of g₀) := fun g => by
    obtain ⟨k, rfl⟩ := exists_zpow_eq_of_halfTwistCore hg₀ g
    rw [map_zpow, ofMul_zpow, map_zsmul, hW₀g, smul_eq_mul]
    simp
  -- so the form is minus the product of the multiples
  set B := LinearMap.mul ℤ ℤ with hB
  set G₀ : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup halfTwistBand x₀))) :=
    -B.compl₁₂ W₀.toIntLinearMap W₀.toIntLinearMap with hG₀
  have hG₀' : ∀ x y, G₀ x y = -(W₀ x * W₀ y) := fun x y => by simp [hG₀, hB]
  have hbased : GordonLitherland.IsBasedForm halfTwistBand x₀ G₀ := by
    intro a b g h ha hb hg hh
    obtain ⟨W, hW⟩ := GordonLitherland.exists_hom_isTransferLinkingNumber hint hedge hc ha
      (hper _) (fun t => (a _).2) x₀
    obtain ⟨φ, hφ⟩ := GordonLitherland.exists_hom_two_mul_isTransferLinkingNumber hint hedge hc x₀
      hes (hper _) fun t => (halfTwistCore _).2
    have e1 := hφ a g _ ha hg (hW _ g₀ hes hg₀)
    have e2 := hφ _ g₀ _ hes hg₀ (hW₀ _ g₀ hes hg₀)
    rw [hgen g, map_zsmul, e2, hW₀g, smul_eq_mul] at e1
    have e3 : W (Additive.ofMul (Abelianization.of h)) =
        -W₀ (Additive.ofMul (Abelianization.of h)) * W (Additive.ofMul (Abelianization.of g₀)) := by
      rw [congrArg W (hgen h), map_zsmul, smul_eq_mul]
    have := hW b h hb hh
    rwa [e3, show W (Additive.ofMul (Abelianization.of g₀)) =
      W₀ (Additive.ofMul (Abelianization.of g)) by omega, neg_mul, mul_comm, ← hG₀'] at this
  set E := GordonLitherland.baseEquiv x₀
  have hG : IsGordonLitherlandForm halfTwistBand
      (G₀.comp E.symm.toLinearMap E.symm.toLinearMap) := by
    refine (GordonLitherland.isGordonLitherlandForm_iff hspan x₀).2 ?_
    convert hbased using 1
    exact LinearMap.BilinForm.ext fun x y => by simp [E]
  have hcl : ∀ x, ∃ k : ℤ, x = k • IsGordonLitherlandForm.curveClass halfTwistCore := fun x => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul (E.symm x))
    refine ⟨-W₀ (Additive.ofMul (Abelianization.of g)), ?_⟩
    rw [← GordonLitherland.baseEquiv_apply hg₀, ← map_zsmul, ← hgen g,
      ← LinearEquiv.symm_apply_eq]
    exact (congrArg Additive.ofMul hg).symm
  -- a form is determined by its value on the core
  have hform : ∀ G, IsGordonLitherlandForm halfTwistBand G → ∀ k l : ℤ,
      G (k • IsGordonLitherlandForm.curveClass halfTwistCore)
        (l • IsGordonLitherlandForm.curveClass halfTwistCore) = -(k * l) := fun G hG' k l => by
    simp only [map_zsmul, LinearMap.smul_apply, apply_core_halfTwistBand hG' halfTwistCore_exp,
      smul_eq_mul]
    ring
  refine ⟨⟨_, hG, fun G hG' => LinearMap.BilinForm.ext fun x y => ?_⟩,
    fun G hG' => ⟨fun x y => ?_, apply_core_halfTwistBand hG' halfTwistCore_exp⟩⟩ <;>
    obtain ⟨k, rfl⟩ := hcl x <;> obtain ⟨l, rfl⟩ := hcl y
  · rw [hform G hG', hform _ hG]
  · rw [hform G hG', hform G hG', mul_comm]

/-- The round sphere, which has no boundary, has no Gordon–Litherland form. -/
theorem not_isGordonLitherlandForm_sphere
    (G : LinearMap.BilinForm ℤ (H₁ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    ¬ IsGordonLitherlandForm _ G := by
  rintro ⟨⟨n, L, hL⟩, -⟩
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))).2 zero_le_one
  obtain ⟨y, -, hy⟩ := hL.2.1 x hx
  have := (Link.carrier_eq_setOf_not_isSurfaceAt hL.2.2.1 hL.2.2.2 ▸ hy :
    y ∈ {p | p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ ¬ IsSurfaceAt _ p})
  exact this.2 (isSurfaceAt_sphere this.1)

end GordonLitherlandFormSanity

end Knot
