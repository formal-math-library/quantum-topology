/-
The triangle identity on the evaluation.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect
import Canon.Lemmas.ConformalNet.Dual.TriangleFusion
import Canon.Lemmas.ConformalNet.Dual.TriangleSecond
import Canon.Lemmas.ConformalNet.Dual.TriangleTurned
import Canon.Lemmas.ConformalNet.Dual.TriangleVertical
import Canon.Lemmas.ConformalNet.TrivialNet
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves

/-!
# The triangle identity on the evaluation

A unit whose space is a corner of a standard space of the algebra of the inner arcs, cutting out
of the glued folded circles a copy of the vacuum, and the counit satisfy the triangle identity on
the evaluation; turned upside down they satisfy it for the other adjunction.

## Main results

* `ConformalNet.Net.IsEvaluation.satisfiesTriangle_of_corner`: the two triangle identities.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

namespace Net.IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {F₁ : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft T) r s F₁)
  (hA : A.IsConformal) (C : CircleRep A)
  (hu : UnitsStandard (TensorUnit.unitRight T) (TensorUnit.unitLeft T))

/-- **The triangle identity on the evaluation.** If the space of the unit `η` is the corner of `e`
in a standard space of the boundary algebra and that corner is a vacuum copy in the glued folded
circles, then `η` and the counit satisfy it, and turned upside down that of the other
adjunction. -/
theorem satisfiesTriangle_of_corner (hC : C.IsVacuum) (hfin : A.IsFinite) (hT : T.IsConformal)
    (hF₁ : F₁.IsDefect) (G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C))
    {M : VonNeumannAlgebra G₀.space} {Gc : BicolouredNet trivial trivial} (hGc : Gc.IsDefect)
    {θ : ∀ I, M.toStarSubalgebra →ₗ[ℂ] (Gc.alg I).Elements}
    {θ' : ∀ I, (Gc.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φG : BicolouredNet.Fusion s r Gc)
    (hθ : ∀ I, IsOrientedHom (M := ⟨G₀.space, M⟩) (I.positive = true) (θ I))
    (hθ' : ∀ I, IsOrientedHom (N := ⟨G₀.space, M⟩) (I.positive = true) (θ' I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x)
    (hmap : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, Gc.map f (θ I x) = θ J x)
    (hfirst : ∀ x, G₀.ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x)
      (θ' _ (φG.left standard x)).1)
    (hsecond : ∀ y, G₀.ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
      (θ' _ (φG.right standard y)).1)
    (hgen : M.IsGeneratedBy (Set.range (fun x => (θ' _ (φG.left standard x)).1) ∪
      Set.range fun y => (θ' _ (φG.right standard y)).1))
    {φF : BicolouredNet.Fusion r s F₁}
    (hl : ∀ x, tp.iso standard (φF.left standard x) =
      leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hrt : ∀ y, tp.iso standard (φF.right standard y) =
      rightFactor _ (s.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y))
    (η : Sector (BicolouredNet.identity trivial) Gc) {e : M.toStarSubalgebra} (he : e * e = e)
    (Sₘ : StandardForm M) (W₀ : η.space →ₗᵢ[ℂ] Sₘ.space)
    (hW₀ : ∀ v, Sₘ.rep e v = v ↔ v ∈ Set.range W₀)
    (hW₀r : ∀ m w, W₀ ((η.toBimodule.right (θ standard m)).unop w) =
      (Sₘ.right m).unop (W₀ w))
    (Jc : C.space →ₗᵢ[ℂ] G₀.space)
    (hJc : ∀ v, (e.1 : G₀.space →L[ℂ] G₀.space) v = v ↔ v ∈ Set.range Jc)
    (hW₁ : ∀ g : Interval.Emb outerArc upperHalf, (∀ t, (g t : ℝ) = 3 * ((t : ℝ) - 2)) →
      ∀ y (S : G₀.space →L[ℂ] G₀.space),
        G₀.ActsOnFirst (C.act outerArc outerArc_length y) S →
          ∀ v, S (Jc v) = Jc (C.act upperHalf upperHalf_length (A.map g y) v))
    (hW₂ : ∀ g : Interval.Emb outerArc lowerHalf, (∀ t, (g t : ℝ) = 3 * (t : ℝ) - 4) →
      ∀ y (S : G₀.space →L[ℂ] G₀.space),
        G₀.ActsOnSecond (C.act outerArc outerArc_length y) S →
          ∀ v, S (Jc v) = Jc (C.act lowerHalf lowerHalf_length (A.map g y) v)) :
    BicolouredNet.SatisfiesTriangle φF φG η (counitSector hr hs tp hA C hu) ∧
      ∀ (i : η.space ≃ₗᵢ⋆[ℂ] η.space) (hi : ∀ v, i (i v) = v)
        (j : C.space ≃ₗᵢ⋆[ℂ] C.space) (hj : ∀ v, j (j v) = v),
        BicolouredNet.SatisfiesTriangle' φG φF ((counitSector hr hs tp hA C hu).turned (j := j) hj)
          (η.turned hi) := by
  let H := hr.vacuumSector hA C
  have hH : H.IsVacuum := hr.isVacuum_vacuumSector hA C hC
  have hK : (hs.vacuumSector hA C).IsVacuum := hs.isVacuum_vacuumSector hA C hC
  have hV : ∃ K : Sector r r, K.IsVacuum := ⟨H, hH⟩
  have hD : r.IsDefect := hr.isDefect hA
  obtain ⟨Q, tpQ, c₀, b, hc₁, hc₂, hb₁, hb₂, hb₃, hass⟩ :=
    exists_triangleFusion hA hr hs hH hK G₀ φG hθ hθ' h₁ h₂ hmap hfirst hsecond tp φF hl hrt
  obtain ⟨tpX, U₁, U, htpX, hU₁, hfus₁⟩ :=
    hr.exists_triangleFirst tpQ c₀ hc₁ hc₂ isConformal_trivial hD hV H η
  obtain ⟨U₂, hU₂⟩ := exists_triangleSecond hr hs tp hA C hu hT hD hV hfin hC G₀ φG hθ' h₁ h₂
    hmap hfirst hsecond hgen tpQ b hb₁ hb₂ hb₃
  obtain ⟨Φ, hΦ⟩ := Sector.exists_isLeftCollapse
  obtain ⟨Φ', hΦ'⟩ := Sector.exists_isRightCollapse
  have hid' : ∀ x : ℝ, x ≤ 0 → Φ' (x - 1 / 3) = x := fun x hx => by
    obtain ⟨-, -, ε, hε, -, hhi⟩ := hΦ'
    have h := hhi (1 / 3 - x) (by linarith)
    simp only [neg_sub] at h
    linarith
  have := separableSpace_gluing hA hr hs hH hK G₀
  obtain ⟨V, S, α, β, hV₁, hV₂, hα, hβ, hTα, hTβ⟩ := exists_triangleVertical hr hs tp hA C hu
    hC hT hD hV G₀ φG hθ hθ' h₁ h₂ hfirst hsecond hgen tpQ b hb₁ hb₂ hb₃ hU₂ htpX hU₁
    (isPadCollapse_of_isLeftCollapse hΦ) (isPadCollapse_of_isRightCollapse hΦ') hid' he Sₘ W₀ hW₀
    hW₀r Jc hJc hW₁ hW₂
  have hV₀ : Sector.IsVerticalFusion (U₁.congrLower (DefectIso.refl Q)) U₂ V := hV₁
  have hid := isConformal_trivial.isDefect_identity
  have h₁' := hfus₁.isHorizontalFusion hT isConformal_trivial hD hid hD hGc
  have h₂' := hU₂.isHorizontalFusion hT isConformal_trivial hF₁ hD hT.isDefect_identity hD
  have hld := BicolouredNet.isLeftIdentity_collapsed hT hD hV hH hΦ
  have hra := BicolouredNet.isRightIdentity_collapsed isConformal_trivial hD hV hH hΦ'
  exact ⟨⟨_, _, _, _, _, b, c₀, _, _, H, U₁, U₂, V, _, _, hass, hH, h₁', h₂', hV₀, hld, hra, hV₂⟩,
    fun i hi j hj => BicolouredNet.satisfiesTriangle'_turned hass hH h₁' h₂' hV₀ hld hra hV₂ hβ hα
      hTβ hTα hi hj⟩

end Net.IsEvaluation

end ConformalNet
