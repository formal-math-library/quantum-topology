/-
The caps matched to the tips of the legs.
-/
import Canon.Lemmas.CassonGordon.Gadget.InducedAlong
import Canon.Lemmas.CassonGordon.Gadget.TipEnd
import Canon.Lemmas.CassonGordon.Model.CornerEnd
import Canon.Lemmas.CassonGordon.Model.EndFamily
import Canon.Lemmas.CassonGordon.Pairing.CornerGluing
import Canon.Lemmas.CassonGordon.Pairing.SquareEuclidean
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCopies
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# Caps at the tips

The space induced from the square of the Fermat surface without its corners caps a leg: a corner
is matched to the tip by the inversion of a ball, smoothly, carrying the orientation of `ℂ²` to
the reversed orientation of the square.

## Main results

* `Knot.CassonGordon.SquareSurface.ofModel_coordOrientation`.
* `CassonGordon.Leg.exists_capTransition`, `CassonGordon.Leg.mapsOrientation_cap`.
-/

open Set Function Filter Topology Metric Manifold Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold3.ComplexSphere.fact_finrank_real

namespace Knot.CassonGordon.SquareSurface

/-- The orientation at the corners is the standard one of `ℝ⁴`. -/
theorem ofModel_coordOrientation :
    Orientation.ofModel (𝓡 4) coordOrientation = Orientation.euclidean 4 := by
  refine congrArg (Orientation.ofModel (𝓡 4)) ?_
  let c : Basis (Fin (finrank ℝ ℂ)) ℝ ℂ :=
    Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)
  have hp : _root_.Orientation.prod CyclicSurface.lineOrientation CyclicSurface.lineOrientation =
      _root_.Orientation.prod c.orientation c.orientation := by
    rcases c.orientation_eq_or_eq_neg CyclicSurface.lineOrientation with h | h
    · rw [h]
    · rw [h, _root_.Orientation.prod_neg_neg]
  rw [coordOrientation, hp, _root_.Orientation.prod_basis_orientation, ← Basis.orientation_map,
    ← Basis.orientation_reindex, ← Basis.orientation_reindex]
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun k => ?_)
  obtain ⟨k, rfl⟩ :=
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm).surjective k
  simp only [Basis.reindex_apply, Basis.map_apply, Equiv.symm_apply_apply]
  have hs : ∀ j : Fin (finrank ℝ ℂ) ⊕ Fin (finrank ℝ ℂ), (c.prod c) j =
      Sum.elim (fun i => ((c i : ℂ), (0 : ℂ))) (fun i => ((0 : ℂ), c i)) j := by
    rintro (i | i) <;> ext <;> simp
  rw [hs]
  fin_cases k <;> simp [c, _root_.Orientation.finSumFinrankEquiv, finSumFinEquiv, Fin.addCases,
    pairEquiv_apply, Manifold3.coordIsometry, Manifold3.coordLinear] <;> ext i <;> fin_cases i <;>
    simp [Fin.cast, Fin.castLT, Fin.subNat, Complex.finrank_real_complex]

end Knot.CassonGordon.SquareSurface

namespace CassonGordon

open Knot.CassonGordon

/-- The ball of radius `ρ` matched to the inverted ball of radius `r`. -/
def capMatch (r ρ : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ballInversion r ((r / ρ) • v)

section Match

variable {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)

include hr hρ in
/-- The scaled point lies in the ball. -/
theorem smul_mem_puncturedBall (w : puncturedBall ρ) :
    (r / ρ) • (w : EuclideanSpace ℝ (Fin 4)) ∈ puncturedBall r := by
  have hw := norm_mem_Ioo w
  refine mem_puncturedBall.2 ⟨?_, smul_ne_zero (div_pos hr hρ).ne' (mem_puncturedBall.1 w.2).2⟩
  rw [norm_smul, Real.norm_of_nonneg (div_pos hr hρ).le]
  calc r / ρ * ‖(w : EuclideanSpace ℝ (Fin 4))‖ < r / ρ * ρ :=
        mul_lt_mul_of_pos_left hw.2 (div_pos hr hρ)
    _ = r := div_mul_cancel₀ r hρ.ne'

include hr hρ in
/-- The matched point lies in the ball. -/
theorem capMatch_mem (w : puncturedBall ρ) :
    capMatch r ρ (w : EuclideanSpace ℝ (Fin 4)) ∈ puncturedBall r :=
  ballInversion_mem ⟨_, smul_mem_puncturedBall hr hρ w⟩

/-- In polar coordinates the sign of the time changes. -/
theorem capMatch_polarBall {Γ : Type} [CommGroup Γ]
    {R : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}
    (p : RotSphere R × ℝ) :
    capMatch r ρ (polarBall hρ p) = polarBall hr (p.1, -p.2) := by
  have e : (r / ρ) • ((polarBall hρ p : puncturedBall ρ) : EuclideanSpace ℝ (Fin 4)) =
      polarBall hr p := by
    rw [coe_polarBall, coe_polarBall, smul_smul, radiusAt, radiusAt, ← mul_assoc,
      div_mul_cancel₀ r hρ.ne']
  rw [capMatch, e, ballInversion_polarBall hr]

include hr hρ in
/-- The matching is a local diffeomorphism on the ball. -/
theorem isLocalDiffeomorphAt_capMatch (w : puncturedBall ρ) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (capMatch r ρ) (w : EuclideanSpace ℝ (Fin 4)) := by
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (r / ρ) (div_pos hr hρ).ne')
  let Ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) ∞ :=
    { toFun := ballInversion r
      invFun := ballInversion r
      source := puncturedBall r
      target := puncturedBall r
      map_source' := fun v hv => ballInversion_mem ⟨v, hv⟩
      map_target' := fun v hv => ballInversion_mem ⟨v, hv⟩
      left_inv' := fun v hv => by
        obtain ⟨p, hp⟩ := (polarBall
          (R := (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))))
          hr).surjective ⟨v, hv⟩
        rw [show v = polarBall hr p from (congrArg Subtype.val hp).symm,
          ballInversion_polarBall hr, ballInversion_polarBall hr, neg_neg]
      right_inv' := fun v hv => by
        obtain ⟨p, hp⟩ := (polarBall
          (R := (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))))
          hr).surjective ⟨v, hv⟩
        rw [show v = polarBall hr p from (congrArg Subtype.val hp).symm,
          ballInversion_polarBall hr, ballInversion_polarBall hr, neg_neg]
      open_source := (puncturedBall r).isOpen
      open_target := (puncturedBall r).isOpen
      contMDiffOn_toFun := fun v hv =>
        (contDiffAt_ballInversion ⟨v, hv⟩).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := fun v hv =>
        (contDiffAt_ballInversion ⟨v, hv⟩).contMDiffAt.contMDiffWithinAt }
  exact IsLocalDiffeomorphAt.comp (𝓡 4) _ (A.toDiffeomorph.isLocalDiffeomorph _)
    ⟨Ψ, smul_mem_puncturedBall hr hρ w, fun _ _ => rfl⟩

include hr hρ in
/-- The matching reverses the orientation. -/
theorem preservesAt_capMatch (w : puncturedBall ρ) :
    (Orientation.euclidean 4).PreservesAt (-Orientation.euclidean 4) (capMatch r ρ)
      (w : EuclideanSpace ℝ (Fin 4)) := by
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (r / ρ) (div_pos hr hρ).ne')
  have hA : 0 < LinearMap.det
      (A.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    have e : (A.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        (r / ρ) • LinearMap.id := LinearMap.ext fun v => rfl
    rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos (div_pos hr hρ) _
  exact Orientation.PreservesAt.comp (g := ballInversion r) (f := A)
    (preservesAt_neg_ballInversion _ ⟨_, smul_mem_puncturedBall hr hρ w⟩)
    (Orientation.euclidean_preserves_of_det_pos A hA _)
    ((contDiffAt_ballInversion ⟨_, smul_mem_puncturedBall hr hρ w⟩).contMDiffAt.mdifferentiableAt
      (by simp))
    (A.contDiff.contMDiff.mdifferentiableAt (n := (∞ : ℕ∞ω)) (by simp))

end Match

namespace Leg

variable {G : Type} [CommGroup G] (L : Leg G) [Fact (1 < L.order)] {ρ : ℝ} (hρ : 0 < ρ)

/-- The square which caps the leg. -/
abbrev Square : Type := SquareSurface L.order (L.weight : ZMod L.order)

/-- The square with its corners. -/
abbrev squareCorners : CornerData (Multiplicative (ZMod L.order)) L.Square
    (ZMod L.order × ZMod L.order) :=
  SquareSurface.cornerData L.isUnit_weight

/-- The cap: the induced space of the complement of the corners. -/
abbrev Cap : Type := InducedQuotient L.char L.squareCorners.Punctured

/-- The orientation of the cap: that of the square, reversed. -/
def capOrientation : singularChain L.Cap 4 → L.Cap → Prop :=
  inducedOrientation L.char (pullbackOrientation
    (⟨Subtype.val, continuous_subtype_val⟩ : C(L.squareCorners.Punctured, L.Square))
    fun (z : singularChain L.Square 4) p => IsLocalCycleAt (-SquareSurface.realOrientation) z p)

/-- The reversed square is oriented. -/
theorem isOrientation_square :
    IsOrientation fun (z : singularChain L.Square 4) p =>
      IsLocalCycleAt (-SquareSurface.realOrientation) z p :=
  Manifold.isOrientation_isLocalCycleAt _ (by simp) (by norm_num)
    fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)

/-- It is oriented without its corners. -/
theorem isOrientation_punctured :
    IsOrientation (pullbackOrientation (⟨Subtype.val, continuous_subtype_val⟩ : C(L.squareCorners.Punctured, L.Square))
      fun (z : singularChain L.Square 4) p => IsLocalCycleAt (-SquareSurface.realOrientation) z p) :=
  L.isOrientation_square.pullback
    L.squareCorners.puncture.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- The action keeps this orientation. -/
theorem mapsOrientation_smul_punctured (h : Multiplicative (ZMod L.order)) :
    MapsOrientation
      ((Homeomorph.smul h : L.squareCorners.Punctured ≃ₜ L.squareCorners.Punctured) :
        C(L.squareCorners.Punctured, L.squareCorners.Punctured))
      (pullbackOrientation (⟨Subtype.val, continuous_subtype_val⟩ : C(L.squareCorners.Punctured, L.Square))
        fun (z : singularChain L.Square 4) p => IsLocalCycleAt (-SquareSurface.realOrientation) z p)
      (pullbackOrientation (⟨Subtype.val, continuous_subtype_val⟩ : C(L.squareCorners.Punctured, L.Square))
        fun (z : singularChain L.Square 4) p =>
          IsLocalCycleAt (-SquareSurface.realOrientation) z p) :=
  mapsOrientation_pullbackOrientation_of_commute (Homeomorph.smul h).injective
    (Homeomorph.smul h).isOpenMap (gA := ((Homeomorph.smul h : L.Square ≃ₜ L.Square) :
      C(L.Square, L.Square))) (Homeomorph.smul h).injective (fun _ => rfl) fun z x hz =>
    hz.push (by simp) _ (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
      ((SquareSurface.contMDiff_smul_euclidean h).mdifferentiableAt (by simp))
      (SquareSurface.preserves_smul_realOrientation h x).neg
      fun _ h' => (Homeomorph.smul h).injective h'

/-- The cap is oriented. -/
theorem isOrientation_capOrientation : IsOrientation L.capOrientation :=
  isOrientation_inducedOrientation L.isOrientation_punctured L.mapsOrientation_smul_punctured

/-- The corner of the cap facing the tip. -/
def capEnd (q : ZMod L.order × ZMod L.order)
    (p : InducedQuotient L.char (RotSphere L.rot) × ℝ) : L.Cap :=
  L.squareCorners.cornerEnd L.char (Sheets.mk q p.1, -p.2)

/-- The point of the square facing a point of the ball at the tip. -/
def capPoint (q : ZMod L.order × ZMod L.order) : C(puncturedBall ρ, L.squareCorners.Punctured) :=
  (L.squareCorners.coord q).comp
    ⟨fun w => ⟨capMatch L.squareCorners.radius ρ w,
        capMatch_mem L.squareCorners.radius_pos hρ w⟩,
      Continuous.subtype_mk (continuous_iff_continuousAt.2 fun w =>
        (isLocalDiffeomorphAt_capMatch L.squareCorners.radius_pos hρ w).contMDiffAt.continuousAt.comp
          continuous_subtype_val.continuousAt) _⟩

/-- The point of the leg of a point of the ball. -/
def ballPoint : C(puncturedBall ρ, L.Plane) :=
  ⟨fun w => ⟨w, Or.inl (mem_puncturedBall.1 w.2).2⟩, continuous_subtype_val.subtype_mk _⟩

variable (q : ZMod L.order × ZMod L.order)

/-- The polar coordinates of the two sides. -/
theorem capEnd_class (g : G) (u : RotSphere L.rot) (t : ℝ) :
    L.capEnd q (inducedClass L.char g u, t) =
      inducedClass L.char g (L.capPoint hρ q (polarBall hρ (u, -t))) := by
  refine (L.squareCorners.cornerEnd_class L.char q g u (-t)).trans (congrArg _ ?_)
  refine congrArg (L.squareCorners.coord q) (Subtype.ext ?_)
  show ((polarBall _ (u, - -t) : puncturedBall _) : EuclideanSpace ℝ (Fin 4)) = capMatch _ _ _
  rw [capMatch_polarBall L.squareCorners.radius_pos hρ]

omit [Fact (1 < L.order)] in
/-- The tip on a point of the ball. -/
theorem tipPoint_eq_ballPoint (u : RotSphere L.rot) (t : ℝ) :
    L.tipPoint hρ (u, t) = L.ballPoint (polarBall hρ (u, -t)) := rfl

/-- The point of the square is a local diffeomorphism. -/
theorem isLocalDiffeomorph_capPoint :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (L.capPoint hρ q) := fun w => by
  refine IsLocalDiffeomorphAt.of_comp_left (q := (Subtype.val : L.squareCorners.Punctured → _))
    (L.capPoint hρ q).continuous.continuousAt (isLocalDiffeomorph_subtype_val _ _) ?_
  have hm := capMatch_mem L.squareCorners.radius_pos hρ w
  let Ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) L.Square (EuclideanSpace ℝ (Fin 4)) ∞ :=
    { toPartialEquiv := (L.squareCorners.chart q).toPartialEquiv
      open_source := (L.squareCorners.chart q).open_source
      open_target := (L.squareCorners.chart q).open_target
      contMDiffOn_toFun := L.squareCorners.contMDiffOn_chart q
      contMDiffOn_invFun := L.squareCorners.contMDiffOn_symm q }
  exact IsLocalDiffeomorphAt.comp (g := (L.squareCorners.chart q).symm) (𝓡 4) _
    (IsLocalDiffeomorphAt.comp (g := capMatch L.squareCorners.radius ρ) (𝓡 4) _
      (isLocalDiffeomorph_subtype_val _ w)
      (isLocalDiffeomorphAt_capMatch L.squareCorners.radius_pos hρ w))
    ⟨Ψ.symm, L.squareCorners.mem_target q ⟨_, hm⟩, fun _ _ => rfl⟩

/-- The point of the square carries the orientation of `ℂ²` to the reversed one. -/
theorem preserves_capPoint :
    ((Orientation.euclidean 4).restrictOpens (puncturedBall ρ)).Preserves
      ((-SquareSurface.realOrientation).restrictOpens L.squareCorners.puncture)
      (L.capPoint hρ q) := fun w => by
  set C := L.squareCorners
  set o := Orientation.euclidean 4
  have hm := capMatch_mem C.radius_pos hρ w
  set w' : puncturedBall C.radius := ⟨_, hm⟩
  have hc : (SquareSurface.realOrientation : Manifold.Orientation (𝓡 4) L.Square).PreservesAt o
      (C.chart q) (C.centre q) := by
    have h := SquareSurface.preservesAt_corner (N := L.order)
      (b := (L.weight : ZMod L.order)) q.1 q.2
    rwa [SquareSurface.ofModel_coordOrientation] at h
  have hd₁ : MDifferentiableAt (𝓡 4) (𝓡 4) (C.chart q).symm (w' : EuclideanSpace ℝ (Fin 4)) :=
    ((C.contMDiffOn_symm q).contMDiffAt
      ((C.chart q).open_target.mem_nhds (C.mem_target q w'))).mdifferentiableAt (by simp)
  have h₀ : o.PreservesAt SquareSurface.realOrientation (C.chart q).symm
      (w' : EuclideanSpace ℝ (Fin 4)) :=
    Orientation.PreservesAt.of_comp_left (g := C.chart q) (f := (C.chart q).symm)
      (C.preservesAt_chart_coord hc w')
      ((Orientation.preservesAt_id o _).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((C.chart q).open_target.mem_nhds (C.mem_target q w'))
          fun z hz => ((C.chart q).right_inv hz).symm))
      (((C.contMDiffOn_chart q).contMDiffAt ((C.chart q).open_source.mem_nhds
        ((C.chart q).map_target (C.mem_target q w')))).mdifferentiableAt (by simp)) hd₁
  have h₁ : (-o).PreservesAt (-SquareSurface.realOrientation) (C.chart q).symm
      (w' : EuclideanSpace ℝ (Fin 4)) := h₀.neg
  have hdm : MDifferentiableAt (𝓡 4) (𝓡 4) (capMatch C.radius ρ)
      (w : EuclideanSpace ℝ (Fin 4)) :=
    (isLocalDiffeomorphAt_capMatch C.radius_pos hρ w).contMDiffAt.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : puncturedBall ρ → EuclideanSpace ℝ (Fin 4)) w :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  refine Orientation.PreservesAt.of_comp_left (g := (Subtype.val : C.Punctured → L.Square))
    (Orientation.restrictOpens_preserves _ _ _) ?_
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((L.isLocalDiffeomorph_capPoint hρ q w).contMDiffAt.mdifferentiableAt (by simp))
  exact Orientation.PreservesAt.comp (g := (C.chart q).symm) h₁
    (Orientation.PreservesAt.comp (g := capMatch C.radius ρ)
      (preservesAt_capMatch C.radius_pos hρ w) (Orientation.restrictOpens_preserves _ _ w)
      hdm hval) hd₁ (hdm.comp w hval)

variable {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) A]
  {j : L.Space → A} (hj : IsOpenEmbedding j)
  (hjd : ∀ g, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (j ∘ inducedClass L.char g))

omit [Fact (1 < L.order)] in
include hjd in
/-- A class of the ball in the ambient space. -/
theorem isLocalDiffeomorph_ball [IsManifold (𝓡 4) ∞ A] (g : G) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (j ∘ inducedClass L.char g ∘ L.ballPoint (ρ := ρ)) :=
  fun w => IsLocalDiffeomorphAt.comp (g := j ∘ inducedClass L.char g) (𝓡 4) A
    (IsLocalDiffeomorphAt.of_comp_left (q := (Subtype.val : L.Plane → _))
      (L.ballPoint (ρ := ρ)).continuous.continuousAt (isLocalDiffeomorph_subtype_val _ _)
      (isLocalDiffeomorph_subtype_val _ w)) (hjd g _)

include hj hjd in
/-- **The smooth matching of a corner to the tip.** -/
theorem exists_capTransition [IsManifold (𝓡 4) ∞ A]
    (p₀ : InducedQuotient L.char (RotSphere L.rot) × ℝ) :
    ∃ φ : A → L.Cap, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ φ (j (L.tipCylinder hρ p₀)) ∧
      ∀ᶠ p in 𝓝 p₀, φ (j (L.tipCylinder hρ p)) = L.capEnd q p := by
  obtain ⟨l, t⟩ := p₀
  obtain ⟨g, u, rfl⟩ := exists_inducedClass_eq l
  set w₀ := polarBall (R := L.rot) hρ (u, -t)
  obtain ⟨Ψ, hw₀, hΨ⟩ := L.isLocalDiffeomorph_ball hjd g w₀
  have he : j (L.tipCylinder hρ (inducedClass L.char g u, t)) = Ψ w₀ := by
    rw [L.tipCylinder_class, L.tipPoint_eq_ballPoint]
    exact hΨ hw₀
  have hsm := L.squareCorners.contMDiff_smul_punctured
    (fun h => SquareSurface.contMDiff_smul_euclidean h)
  let β : puncturedBall ρ → L.Cap := inducedClass L.char g ∘ L.capPoint hρ q
  have hβ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ β := fun w =>
    IsLocalDiffeomorphAt.comp (g := inducedClass L.char g) (𝓡 4) _
      (L.isLocalDiffeomorph_capPoint hρ q w) (isLocalDiffeomorph_inducedClass hsm g _)
  refine ⟨β ∘ Ψ.symm, ?_, ?_⟩
  · rw [he]
    refine IsLocalDiffeomorphAt.comp (g := β) (𝓡 4) _
      ⟨Ψ.symm, Ψ.map_source hw₀, fun _ _ => rfl⟩ ?_
    show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β (Ψ.invFun (Ψ w₀))
    rw [show Ψ.invFun (Ψ w₀) = w₀ from Ψ.left_inv hw₀]
    exact hβ w₀
  · have hc : Continuous (j ∘ L.tipCylinder hρ) :=
      hj.continuous.comp (L.isOpenEmbedding_tipCylinder hρ).continuous
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Ψ.open_target.mem_nhds (show (j ∘ L.tipCylinder hρ) (inducedClass L.char g u, t) ∈
        Ψ.target by show j _ ∈ Ψ.target; rw [he]; exact Ψ.map_source hw₀))] with p hp
    set v := Ψ.symm (j (L.tipCylinder hρ p))
    obtain ⟨⟨u', s⟩, hv⟩ := (polarBall (R := L.rot) hρ).surjective v
    have h1 : j (L.tipCylinder hρ (inducedClass L.char g u', -s)) = j (L.tipCylinder hρ p) := by
      rw [L.tipCylinder_class, L.tipPoint_eq_ballPoint, neg_neg, hv]
      exact (hΨ (Ψ.map_target hp)).trans (Ψ.right_inv hp)
    obtain rfl := (L.isOpenEmbedding_tipCylinder hρ).injective (hj.injective h1)
    show β v = _
    rw [L.capEnd_class hρ, neg_neg, hv]
    rfl

include hj in
/-- **The matching of a corner keeps the orientations**, the cap reversed. -/
theorem mapsOrientation_cap [T2Space A] [IsManifold (𝓡 4) ∞ A]
    {oA : Manifold.Orientation (𝓡 4) A}
    (hjo : ∀ g, ((Orientation.euclidean 4).restrictOpens L.points).Preserves oA
      (j ∘ inducedClass L.char g))
    (hjd : ∀ g, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (j ∘ inducedClass L.char g))
    {e : C(InducedQuotient L.char (RotSphere L.rot) × ℝ, L.Cap)} (he : ∀ p, e p = L.capEnd q p)
    {a : C(InducedQuotient L.char (RotSphere L.rot) × ℝ, A)}
    (ha : ∀ p, a p = j (L.tipCylinder hρ p)) :
    MapsOrientation e
      (pullbackOrientation a fun (z : singularChain A 4) x => IsLocalCycleAt oA z x)
      L.capOrientation := by
  set C := L.squareCorners
  let oP : Manifold.Orientation (𝓡 4) L.Square := -SquareSurface.realOrientation
  let oY := oP.restrictOpens C.puncture
  let oB := (Orientation.euclidean 4).restrictOpens (puncturedBall ρ)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  have hOA : IsOrientation fun (z : singularChain A 4) x => IsLocalCycleAt oA z x :=
    Manifold.isOrientation_isLocalCycleAt oA hfin (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hOP := L.isOrientation_square
  let incl : C(C.Punctured, L.Square) := ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : IsOpenEmbedding incl := C.puncture.isOpen.isOpenEmbedding_subtypeVal
  have hOY := L.isOrientation_punctured
  have hkeep := L.mapsOrientation_smul_punctured
  have hcap := L.isOrientation_capOrientation
  have hle : IsOpenEmbedding a := by
    rw [show ⇑a = j ∘ L.tipCylinder hρ from funext ha]
    exact hj.comp (L.isOpenEmbedding_tipCylinder hρ)
  have hOE := hOA.pullback hle.isLocalHomeomorph
  have hei : Injective e := fun p p' h => by
    rw [he, he] at h
    have h1 := C.injective_cornerEnd L.char h
    exact Prod.ext (congrArg Sheets.proj (congrArg Prod.fst h1))
      (neg_injective (congrArg Prod.snd h1))
  -- the charts of the ends: open sets of the ball on which both sides are injective
  let k : G → puncturedBall ρ → L.Cap := fun g => inducedClass L.char g ∘ L.capPoint hρ q
  let α : G → puncturedBall ρ → A := fun g => j ∘ inducedClass L.char g ∘ L.ballPoint
  have hsm := C.contMDiff_smul_punctured (fun h => SquareSurface.contMDiff_smul_euclidean h)
  have hk : ∀ g, IsLocalHomeomorph (k g) := fun g =>
    (isLocalHomeomorph_inducedClass g).comp
      (L.isLocalDiffeomorph_capPoint hρ q).isLocalHomeomorph
  have hα : ∀ g, IsLocalHomeomorph (α g) := fun g =>
    (L.isLocalDiffeomorph_ball hjd g).isLocalHomeomorph
  let ι := G × {V : TopologicalSpace.Opens (puncturedBall ρ) //
    ∀ g, InjOn (α g) V ∧ InjOn (k g) V}
  let f : ∀ i : ι, C(↥i.2.1, InducedQuotient L.char (RotSphere L.rot) × ℝ) := fun i =>
    ⟨fun w => (inducedClass L.char i.1 ((polarBall (R := L.rot) hρ).symm w.1).1,
        -((polarBall (R := L.rot) hρ).symm w.1).2),
      ((inducedClass L.char i.1).continuous.comp
        (continuous_fst.comp ((polarBall hρ).symm.continuous.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp ((polarBall hρ).symm.continuous.comp continuous_subtype_val)).neg⟩
  have hfa : ∀ (i : ι) (w : ↥i.2.1), a (f i w) = α i.1 w.1 := fun i w => by
    obtain ⟨⟨u, t⟩, hw⟩ := (polarBall (R := L.rot) hρ).surjective w.1
    rw [ha]
    show j (L.tipCylinder hρ (inducedClass L.char i.1 _, -_)) = _
    rw [← hw, Homeomorph.symm_apply_apply, L.tipCylinder_class, L.tipPoint_eq_ballPoint, neg_neg]
    rfl
  have hfe : ∀ (i : ι) (w : ↥i.2.1), e (f i w) = k i.1 w.1 := fun i w => by
    obtain ⟨⟨u, t⟩, hw⟩ := (polarBall (R := L.rot) hρ).surjective w.1
    rw [he]
    show L.capEnd q (inducedClass L.char i.1 _, -_) = _
    rw [← hw, Homeomorph.symm_apply_apply, L.capEnd_class hρ, neg_neg]
    rfl
  have hP : ∀ i : ι, IsOrientation fun (z : singularChain ↥i.2.1 4) w =>
      IsLocalCycleAt (oB.restrictOpens i.2.1) z w := fun i =>
    Manifold.isOrientation_isLocalCycleAt _ hfin (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hval : ∀ (i : ι) (w : ↥i.2.1), MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : ↥i.2.1 → puncturedBall ρ) w := fun i w =>
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  refine mapsOrientation_of_cover (f := f) ?_ hP hOE hcap (fun i z w hz => ?_) hei
    fun i z w hz => ?_
  · rintro ⟨l, t⟩
    obtain ⟨g, u, rfl⟩ := exists_inducedClass_eq l
    obtain ⟨φ₁, h₁, e₁⟩ := hα g (polarBall (R := L.rot) hρ (u, -t))
    obtain ⟨φ₂, h₂, e₂⟩ := hk g (polarBall (R := L.rot) hρ (u, -t))
    let V : TopologicalSpace.Opens (puncturedBall ρ) :=
      ⟨φ₁.source ∩ φ₂.source, φ₁.open_source.inter φ₂.open_source⟩
    have hV : ∀ g', InjOn (α g') V ∧ InjOn (k g') V := fun g' => by
      have hl : ∀ w, α g' w = j ((g' * g⁻¹) • inducedClass L.char g (L.ballPoint w)) := fun w => by
        rw [smul_inducedClass, inv_mul_cancel_right]
        rfl
      have hl' : ∀ w, k g' w = (g' * g⁻¹) • inducedClass L.char g (L.capPoint hρ q w) := fun w => by
        rw [smul_inducedClass, inv_mul_cancel_right]
        rfl
      refine ⟨fun x hx y hy h => ?_, fun x hx y hy h => ?_⟩
      · rw [hl, hl] at h
        refine φ₁.injOn hx.1 hy.1 ?_
        rw [← e₁]
        exact congrArg j (MulAction.injective _ (hj.injective h))
      · rw [hl', hl'] at h
        refine φ₂.injOn hx.2 hy.2 ?_
        rw [← e₂]
        exact MulAction.injective _ h
    refine ⟨(g, ⟨V, hV⟩), ⟨polarBall hρ (u, -t), h₁, h₂⟩, ?_⟩
    show (inducedClass L.char g ((polarBall hρ).symm (polarBall hρ (u, -t))).1,
      -((polarBall hρ).symm (polarBall hρ (u, -t))).2) = _
    rw [Homeomorph.symm_apply_apply, neg_neg]
  · -- the first side is the orientation of the ball
    refine (mapsOrientation_pullbackOrientation_self hOA hle.injective).reflect hle hOE hOA ?_
    rw [← singularChainPush_comp]
    refine hz.push hfin (a.comp (f i)) (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := w))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4)) ?_ ?_ fun w' h => Subtype.ext
        ((i.2.2 i.1).1 w'.2 w.2 ((hfa i w').symm.trans (h.trans (hfa i w))))
    · rw [show ⇑(a.comp (f i)) = α i.1 ∘ Subtype.val from funext (hfa i)]
      exact ((L.isLocalDiffeomorph_ball hjd i.1 w.1).contMDiffAt.mdifferentiableAt (by simp)).comp
        w (hval i w)
    · rw [show ⇑(a.comp (f i)) = (j ∘ inducedClass L.char i.1) ∘ (L.ballPoint ∘ Subtype.val) from
        funext (hfa i)]
      have hd : MDifferentiableAt (𝓡 4) (𝓡 4)
          (L.ballPoint (ρ := ρ)) w.1 :=
        (IsLocalDiffeomorphAt.of_comp_left (q := (Subtype.val : L.Plane → _))
          (L.ballPoint (ρ := ρ)).continuous.continuousAt (isLocalDiffeomorph_subtype_val _ _)
          (isLocalDiffeomorph_subtype_val _ w.1)).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
      refine Orientation.PreservesAt.comp (g := j ∘ inducedClass L.char i.1) (hjo i.1 _) ?_
        ((hjd i.1).contMDiff.mdifferentiableAt (by simp)) (hd.comp w (hval i w))
      refine Orientation.PreservesAt.comp (g := L.ballPoint (ρ := ρ)) ?_
        (Orientation.restrictOpens_preserves oB _ w) hd (hval i w)
      exact Orientation.PreservesAt.of_comp_left (g := (Subtype.val : L.Plane → _))
        (Orientation.restrictOpens_preserves _ _ _)
        (Orientation.restrictOpens_preserves (Orientation.euclidean 4) (puncturedBall ρ) w.1)
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hd
  · -- the second side is the reversed square
    let c : C(↥i.2.1, C.Punctured) :=
      (L.capPoint hρ q).comp ⟨Subtype.val, continuous_subtype_val⟩
    have hec : e.comp (f i) = (inducedClass L.char i.1).comp c :=
      ContinuousMap.ext (hfe i)
    have hkinj : Injective (e.comp (f i)) := fun x y h => Subtype.ext
      ((i.2.2 i.1).2 x.2 y.2 ((hfe i x).symm.trans (h.trans (hfe i y))))
    have hc : IsOpenEmbedding c :=
      ((L.isLocalDiffeomorph_capPoint hρ q).isLocalHomeomorph.comp
        i.2.1.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
        fun x y h => hkinj (by
          rw [hec]
          exact congrArg (inducedClass L.char i.1) h)
    have hkl : IsLocalHomeomorph (e.comp (f i)) := by
      rw [hec]
      exact (isLocalHomeomorph_inducedClass i.1).comp hc.isLocalHomeomorph
    have hcY : MapsOrientation c (pullbackOrientation (e.comp (f i)) L.capOrientation)
        (pullbackOrientation incl fun z x => IsLocalCycleAt oP z x) := by
      rw [← pullbackOrientation_inducedOrientation hOY hkeep i.1]
      exact mapsOrientation_pullbackOrientation_of_comp_eq hc.injective hc.isOpenMap
        fun x => (congrFun (congrArg DFunLike.coe hec) x).symm
    refine mapsOrientation_pullbackOrientation_self hcap hkinj z w
      (hcY.reflect hc (hcap.pullback hkl) hOY ?_)
    refine (mapsOrientation_pullbackOrientation_self hOP hincl.injective).reflect hincl hOY hOP ?_
    rw [← singularChainPush_comp]
    have hd := (L.isLocalDiffeomorph_capPoint hρ q w.1).contMDiffAt.mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have hv : MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : C.Punctured → L.Square)
        (L.capPoint hρ q w.1) := (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    refine hz.push hfin (incl.comp c) (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := w))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4)) ?_ ?_
      fun w' h => hc.injective (Subtype.ext h)
    · exact MDifferentiableAt.comp (g := (Subtype.val : C.Punctured → L.Square)) w hv
        (hd.comp w (hval i w))
    exact Orientation.PreservesAt.comp (g := (Subtype.val : C.Punctured → L.Square))
      (Orientation.restrictOpens_preserves oP _ _)
      (Orientation.PreservesAt.comp (g := L.capPoint hρ q) (L.preserves_capPoint hρ q w.1)
        (Orientation.restrictOpens_preserves oB _ w) hd (hval i w)) hv (hd.comp w (hval i w))

end Leg

end CassonGordon

end
