/-
Tests for the Hennings invariant of framed links and of 3-manifolds.
-/
import Canon.Hennings.Invariant
import Canon.Hennings.Reading.Sanity
import Canon.Hennings.Bead.Sanity
import Canon.Diagram.SelfWrithe.Sanity
import Canon.Kirby.BlowUp.Sanity
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Hennings.Bracket
import Canon.Lemmas.Hennings.BracketPresentation
import Canon.Lemmas.Hennings.Examples
import Canon.Lemmas.Hennings.Commutative
import Canon.Lemmas.Hennings.ConsKnot
import Canon.Lemmas.Hennings.CurlBasePoint
import Canon.Lemmas.Hennings.CyclicThree
import Canon.Lemmas.Hennings.ToricBracket
import Canon.Lemmas.Hopf.NicholsTwoRibbon
import Canon.Lemmas.Hopf.SweedlerIntegral
import Canon.Lemmas.Hopf.SweedlerRibbon
import Canon.Lemmas.Hopf.UnimodularOfCentral
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Kirby.CurlDisc
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.ClaspedCircles
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Tests for the Hennings invariant

Throughout, `H` is a finite-dimensional ribbon Hopf algebra with universal R-matrix
`∑ j, s j ⊗ t j`, ribbon element `v`, balancing element `G` and a right integral `λ` with
`λ(v) λ(v⁻¹) ≠ 0`.  Write `T_λ` for the bead sum of a diagram and `b₊`, `b₋` for the numbers of
positive and of negative eigenvalues of the linking matrix.

## Values of framed links, `Hennings.IsLinkValue`

* The framed link without components has exactly the value `1`.  The unknot with framing `0` has
  the value `λ(1)`; with framing `1` or `-1` it has the value `1` of the empty link, the scalar of
  its diagram being `λ(v)` or `λ(v⁻¹)`.  The Hopf link with both framings `0`, which presents the
  3-sphere, has the value `1` if `H` is factorizable.
* A curl of writhe `1` or `-1` put beside a link does not change the value, so the first Kirby
  move keeps the values.  Isotopic framed links with the same framings have the same values.
* The values depend on the R-matrix as a tensor only, and they scale with the integral by the
  power of the number of zero eigenvalues of the linking matrix.
* The integral `0` gives no value, nor does a wrong ribbon or balancing element or a Hopf algebra of
  infinite dimension.  When the fourth power of the antipode is the identity, a value forces `H` to
  be unimodular, and so does uniqueness of the value of the unknot with framing `1` in general; over
  a unimodular Hopf algebra the bead sum does not depend on the base points.  Sweedler's Hopf
  algebra, which is not unimodular, gives no value at all.
* For the ground field, for commutative Hopf algebras with `G = 1` and for the double of the group
  of order two all values of a knot or of a link are determined without reference to the diagram.
  In the group algebra of `ℤ/3`, where `λ(v) ≠ λ(v⁻¹)`, a knot with framing `2` has no value but
  `λ(v⁻¹) / λ(v)`, which tells a crossing from its mirror image and the two eigenvalue counts
  apart.  Nichols' Hopf algebra `E(2)` gives values with a balancing element other than `1`.

## Values of manifolds, `Hennings.IsValue`

* The 3-sphere has the value `1`, through the empty link and through the unknots with framing
  `1` and `-1`; the manifold `S¹ × S²` has the value `λ(1)`, which is `0` for `E(2)`.
* For the ground field with the integral `id` every manifold has no value but `1`.
* The values are carried along orientation-preserving diffeomorphisms.  Only compact connected
  manifolds of dimension `3` have a value, and the orientation of the manifold is read.
-/

namespace Hennings

open scoped Manifold ContDiff
open Metric Diagram HopfAlgebra TensorProduct Real

/-- The figure eight with one positive crossing, read from the parameter `π`: it passes under
the crossing first and then over it. -/
theorem isRotationalGaussCode_curlDiagram_pi :
    IsRotationalGaussCode Knot.curlDiagram (fun _ => π) (fun _ : Fin 1 => true) (fun _ => 0)
      (fun _ => [(0, false, -1), (0, true, 1)]) := by
  have hpi := pi_pos
  have hθ : Knot.curlAngle π = π / 2 := by
    have h : (⟨2 * cos (2 * π), sin π⟩ : ℂ) = ((2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [Knot.curlAngle, h, Complex.arg_ofReal_of_nonneg (by norm_num), add_zero]
  have h5 : 5 * π / 2 = π / 2 + 2 * π := by ring
  refine ⟨fun _ => Knot.curlAngle, fun _ => 0, fun _ => [3 * π / 2, 5 * π / 2], fun i => ?_,
    Function.injective_of_subsingleton _, ?_, fun i => ?_, fun c => ?_⟩
  · refine ⟨⟨Knot.continuous_curlAngle, Knot.deriv_curlDiagram_eq_smul i⟩, ?_, ?_, ?_⟩
    · show 0 ≤ Knot.curlAngle π
      rw [hθ]
      positivity
    · show Knot.curlAngle π < 2 * π
      rw [hθ]
      linarith
    · show Knot.curlAngle (π + 2 * π) - Knot.curlAngle π = 2 * π * ((0 : ℤ) : ℝ)
      rw [Knot.curlAngle_add_two_pi]
      simp
  · rw [Knot.crossings_curlDiagram]
    ext p
    simp
  · obtain rfl := Subsingleton.elim 0 i
    refine ⟨?_, fun u => ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      linarith
    · rw [Knot.crossings_curlDiagram]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨by linarith, by linarith, Knot.curlDiagram_three_pi_div_two⟩
        · exact ⟨by linarith, by linarith,
            by rw [h5, Knot.curlDiagram.periodic 0, Knot.curlDiagram_pi_div_two]⟩
      · rintro ⟨h0, h1, h2⟩
        rcases lt_or_ge u (2 * π) with h | h
        · rcases (Knot.curlDiagram_eq_zero_iff (by linarith) h).1 h2 with rfl | rfl
          · linarith
          · exact Or.inl rfl
        · have h2' : Knot.curlDiagram 0 (u - 2 * π) = 0 := by
            rwa [← Knot.curlDiagram.periodic 0 (u - 2 * π), sub_add_cancel]
          rcases (Knot.curlDiagram_eq_zero_iff (by linarith) (by linarith)).1 h2' with h3 | h3
          · exact Or.inr (by linarith)
          · linarith
    · refine List.Forall₂.cons ⟨Knot.curlDiagram_three_pi_div_two, ?_, ?_⟩
        (List.Forall₂.cons ⟨?_, ?_, ?_⟩ List.Forall₂.nil)
      · simp [Knot.curlDiagram_not_isOver_three_pi_div_two]
      · exact Knot.floor_curlAngle_three_pi_div_two.symm
      · rw [h5, Knot.curlDiagram.periodic 0, Knot.curlDiagram_pi_div_two]
      · rw [h5, Knot.curlDiagram.isOver_periodic 0]
        simp [Knot.curlDiagram_isOver_pi_div_two]
      · show (1 : ℤ) = ⌊Knot.curlAngle (5 * π / 2) / π⌋
        rw [h5, Knot.curlAngle_add_two_pi]
        exact Knot.floor_curlAngle_pi_div_two.symm
  · obtain rfl := Subsingleton.elim 0 c
    simp [Knot.localWrithe_curlDiagram]

/-! ## Values of framed links -/

section General

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {ι : Type*} [Fintype ι] (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H) (v : H)
  (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
  (hG : (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
  (hlam : Hopf.IsRightIntegralOn k lam) (hne : lam v * lam (Ring.inverse v) ≠ 0)

include hv hG hlam hne

/-- Value. The framed link without components has exactly one value, `1`: its diagram is empty,
the bead sum of the empty code is the empty product and the linking matrix has no eigenvalue. -/
theorem isLinkValue_empty_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (z : k) :
    IsLinkValue lam G s t v L z ↔ z = 1 := by
  have hp := Matrix.posInertia_add_negInertia_le
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ))
  rw [Fintype.card_fin] at hp
  have hp0 : ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia = 0 := by
    omega
  have hn0 : ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia = 0 := by
    omega
  constructor
  · rintro ⟨-, -, -, ⟨K, D, b, m, pos, W, code, -, -, -, hread, rfl⟩, -⟩
    obtain rfl := (isRotationalGaussCode_empty_iff D b pos W code).1 hread
    rw [bracket_empty, hp0, hn0]
    simp
  · rintro rfl
    refine ⟨inferInstance, hv, hG, ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i _ => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, 0,
      fun c => c.elim0, fun i => i.elim0, fun i => i.elim0, Knot.Link.isotopic_of_zero _ _,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0,
      (isRotationalGaussCode_empty_iff _ _ _ _ _).2 rfl, ?_⟩, hlam, hne⟩
    rw [bracket_empty, hp0, hn0]
    simp

/-! ### The framed unknots -/

/-- Value. The unknot with framing `0` has the value `λ(1)`: its round diagram has no crossing,
Whitney degree `1` and blackboard framing `0`, and there is no normalising factor. -/
theorem isLinkValue_unknot_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = 0) :
    IsLinkValue lam G s t v L (lam 1) := by
  refine ⟨inferInstance, hv, hG, ⟨Knot.unknot, roundCircle, fun _ => 0, 0, fun c => c.elim0,
    fun _ => 1, fun _ => [], hL, roundCircle_isProjectionOf_unknot, fun i => ?_,
    (isRotationalGaussCode_roundCircle_iff roundCircle (roundCircle_apply 0) _ _ _ _).2
      ⟨rfl, rfl, rfl⟩, ?_⟩, hlam, hne⟩
  · obtain rfl := Subsingleton.elim 0 i
    rw [PlaneDiagram.selfWrithe_roundCircle roundCircle (roundCircle_apply 0), hf]
  · rw [bracket_round_circle, posInertia_linkingMatrix_fin_one, negInertia_linkingMatrix_fin_one,
      hf]
    simp

/-- Value. The unknot with framing `1` has the value `1` of the empty link: the figure eight with
one positive crossing has the scalar `λ(v)`, and the normalisation divides by `λ(v)` for the
positive eigenvalue. -/
theorem isLinkValue_unknot_one
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = 1) :
    IsLinkValue lam G s t v L 1 := by
  refine ⟨inferInstance, hv, hG, ⟨Knot.curl, Knot.curlDiagram, fun _ => 0, 1, fun _ => true,
    fun _ => 0, fun _ => [(0, true, 1), (0, false, -1)],
    hL.trans Knot.curl_isotopic_unknot.symm.toSphere,
    PlaneDiagram.isProjectionOf_ofLink Knot.curl _ _ _, fun i => ?_,
    isRotationalGaussCode_figureEight Knot.curlDiagram (Knot.curlDiagram_apply 0)
      Knot.curlDiagram_isOver_pi_div_two, ?_⟩, hlam, hne⟩
  · obtain rfl := Subsingleton.elim 0 i
    rw [PlaneDiagram.selfWrithe_curlDiagram Knot.curlDiagram (Knot.curlDiagram_apply 0)
      Knot.curlDiagram_isOver_pi_div_two, hf]
  · rw [bracket_curl_pos G lam s t hv hG rfl, posInertia_linkingMatrix_fin_one,
      negInertia_linkingMatrix_fin_one, hf]
    simp [left_ne_zero_of_mul hne]

/-- Value. The unknot with framing `-1` has the value `1` of the empty link: the negative curl
has the scalar `λ(v⁻¹)`, and the normalisation divides by `λ(v⁻¹)` for the negative eigenvalue. -/
theorem isLinkValue_unknot_neg_one
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = -1) :
    IsLinkValue lam G s t v L 1 := by
  have hiso : Knot.unknot.IsotopicB Knot.curl.mirror := by
    have h := Knot.curl_isotopic_unknot.mirror
    rw [Knot.mirror_unknot_eq] at h
    exact h.symm
  refine ⟨inferInstance, hv, hG, ⟨Knot.curl.mirror, Knot.curlDiagram.mirror, fun _ => 0, 1,
    fun _ => false, fun _ => 0, fun _ => [(0, false, 1), (0, true, -1)], hL.trans hiso.toSphere,
    (PlaneDiagram.isProjectionOf_ofLink Knot.curl _ _ _).mirror, fun i => ?_,
    isRotationalGaussCode_figureEight_mirror Knot.curlDiagram.mirror (Knot.curlDiagram_apply 0)
      (fun h => h.2 Knot.curlDiagram_isOver_pi_div_two), ?_⟩, hlam, hne⟩
  · obtain rfl := Subsingleton.elim 0 i
    rw [PlaneDiagram.selfWrithe_mirror_curlDiagram Knot.curlDiagram.mirror
      (Knot.curlDiagram_apply 0) (fun h => h.2 Knot.curlDiagram_isOver_pi_div_two), hf]
  · rw [bracket_curl_neg G lam s t hv hG rfl, posInertia_linkingMatrix_fin_one,
      negInertia_linkingMatrix_fin_one, hf]
    simp [right_ne_zero_of_mul hne]

/-- Example. The round unknot of the 3-sphere with the framing `0`, `1` or `-1` is a framed
link, and it has the values `λ(1)`, `1` and `1`. -/
theorem isLinkValue_unknot_toSphere :
    IsLinkValue lam G s t v
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (lam 1) ∧
    IsLinkValue lam G s t v
      (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 ∧
    IsLinkValue lam G s t v
      (⟨Knot.unknot.toSphere, fun _ => -1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 :=
  ⟨isLinkValue_unknot_zero lam G s t v hv hG hlam hne _ (Knot.Link.IsotopicB.refl _) rfl,
    isLinkValue_unknot_one lam G s t v hv hG hlam hne _ (Knot.Link.IsotopicB.refl _) rfl,
    isLinkValue_unknot_neg_one lam G s t v hv hG hlam hne _ (Knot.Link.IsotopicB.refl _) rfl⟩

/-! ### The Hopf link -/

/-- Value. The Hopf link with both framings `0` has the value `1` as soon as the scalar of its
diagram on two clasped circles is `λ(v⁻¹) λ(v)`: neither circle crosses itself, so the
blackboard framings are `0`, and the linking matrix, with the entry `-1` off the diagonal, has
one positive and one negative eigenvalue. -/
theorem isLinkValue_hopfLink_of_bracket
    (hT : bracket lam G s t ![true, true] ![1, 1]
      ![[(0, false, 0), (1, true, 2)], [(0, true, 1), (1, false, 1)]] =
        lam (Ring.inverse v) * lam v)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : L.toLink.IsotopicB Knot.hopfLink.toSphere) (hf : ∀ i, L.framing i = 0) :
    IsLinkValue lam G s t v L 1 := by
  have hW : (fun _ => 1 : Fin 2 → ℤ) = ![1, 1] := by
    funext i
    fin_cases i <;> rfl
  have hl : L.toLink.sphereLinkingNumber 0 1 = -1 := by
    rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hL,
      Knot.Link.linkingNumber_hopfLink (by decide)]
  obtain ⟨hp, hn⟩ := posInertia_negInertia_linkingMatrix_fin_two L hf (by rw [hl]; decide)
  refine ⟨inferInstance, hv, hG, ⟨PlaneExample.claspedLink, PlaneExample.claspedCircles,
    fun _ => 0, 2, ![true, true], fun _ => 1,
    ![[(0, false, 0), (1, true, 2)], [(0, true, 1), (1, false, 1)]],
    hL.trans PlaneExample.claspedLink_isotopic_hopfLink.symm.toSphere,
    PlaneExample.claspedCircles_isProjectionOf, fun i => ?_,
    isRotationalGaussCode_claspedCircles _ PlaneExample.claspedCircles_apply
      PlaneExample.claspedCircles_isOver.1 PlaneExample.claspedCircles_isOver.2, ?_⟩, hlam, hne⟩
  · rw [hf, PlaneDiagram.selfWrithe_eq_zero_of_injective _ i
      (PlaneExample.sameParam_of_overlapping PlaneExample.claspedCircles_apply i)]
  · rw [hW, hT, hp, hn, pow_one, pow_one]
    have := left_ne_zero_of_mul hne
    have := right_ne_zero_of_mul hne
    field_simp

/-- Value. The Hopf link with both framings `0` presents the 3-sphere.  If `H` is factorizable
it has the value `1` of the empty link: each of its two crossings puts one leg of the R-matrix
on each circle, and the two normalising factors cancel the scalar `λ(v⁻¹) λ(v)`. -/
theorem isLinkValue_hopfLink (hF : Hopf.IsFactorizable k (∑ j, s j ⊗ₜ[k] t j))
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : L.toLink.IsotopicB Knot.hopfLink.toSphere) (hf : ∀ i, L.framing i = 0) :
    IsLinkValue lam G s t v L 1 :=
  isLinkValue_hopfLink_of_bracket lam G s t v hv hG hlam hne
    (bracket_hopf_link G lam s t hv hF hlam hG rfl) L hL hf

/-- Example. The standard Hopf link with the framings `0` is a framed link of the 3-sphere, and
if `H` is factorizable it has the value `1`. -/
theorem isLinkValue_hopfLink_toSphere (hF : Hopf.IsFactorizable k (∑ j, s j ⊗ₜ[k] t j)) :
    IsLinkValue lam G s t v
      (⟨Knot.hopfLink.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) 1 :=
  isLinkValue_hopfLink lam G s t v hv hG hlam hne hF _ (Knot.Link.IsotopicB.refl _) fun _ => rfl

/-! ### A curl beside a link -/
/-- Value. A curl put beside a link does not change the value.  Let `D` be the
vertical projection of a link `K`, and let `K'` consist of the curl
`t ↦ (cos t, sin 2t, sin t)`, moved by a vector `a`, and of the components of `K`, the vertical
projection of the moved curl not meeting `D`.  Then `K'`, with the framing `1` on the curl and
the blackboard framings of `D`, has the value that `D` gives for `K`: the scalar of
the diagram is multiplied by `λ(v)`, and the linking matrix gets one more positive eigenvalue,
for which the normalisation divides by `λ(v)`. -/
theorem isLinkValue_curl_beside {n m : ℕ} {D : PlaneDiagram n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf K)
    {b : Fin n → ℝ} {pos : Fin m → Bool} {W : Fin n → ℤ} {code : Fin n → List (Fin m × Bool × ℤ)}
    (hcode : IsRotationalGaussCode D b pos W code)
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {a : EuclideanSpace ℝ (Fin 3)}
    (h0 : ∀ t, K' 0 t = !₂[Real.cos t, Real.sin (2 * t), Real.sin t] + a)
    (hs : ∀ i, K' i.succ = K i)
    (h2 : ∀ i s t, vertProj (K' 0 s) ≠ D i t) :
    IsLinkValue lam G s t v
      (⟨K'.toSphere, Fin.cons 1 D.selfWrithe⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      ((lam v ^ ((K.toSphere.linkingMatrix D.selfWrithe).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
        (lam (Ring.inverse v) ^
          ((K.toSphere.linkingMatrix D.selfWrithe).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ *
        bracket lam G s t pos W code) := by
  have h3 : ∀ i s t, Knot.curl 0 s + a ≠ K i t := fun i s t h =>
    Fin.succ_ne_zero i (K'.injective (show K' 0 s = K' i.succ t by rw [h0, hs]; exact h)).1.symm
  obtain rfl : K' = Knot.curl.consKnot a K h3 :=
    Knot.Link.ext (Fin.cases h0 fun i t => by rw [hs, Knot.Link.consKnot_succ])
  have hE : Knot.curlDiagram.IsProjectionOf Knot.curl :=
    PlaneDiagram.isProjectionOf_ofLink Knot.curl _ _ _
  replace h2 : ∀ i s t, Knot.curlDiagram 0 s + vertProj a ≠ D i t := fun i s t h =>
    h2 i s t (by
      show vertProj (Knot.curl 0 s + a) = D i t
      rw [PlaneDiagram.vertProj_add, ← hE.1]
      exact h)
  refine ⟨inferInstance, hv, hG, ⟨Knot.curl.consKnot a K h3,
    Knot.curlDiagram.consKnot (vertProj a) D h2, Fin.cons 0 b, m + 1, Fin.cons true pos,
    Fin.cons 0 W, Fin.cons ([(0, true, 1), (0, false, -1)].map fun p => ((0 : Fin (m + 1)), p.2))
      fun i => (code i).map fun p => (p.1.succ, p.2),
    Knot.Link.IsotopicB.refl _, hE.consKnot hD a h2 h3, Fin.cases ?fr0 fun i => ?frs,
    (isRotationalGaussCode_figureEight Knot.curlDiagram (Knot.curlDiagram_apply 0)
      Knot.curlDiagram_isOver_pi_div_two).consKnot h2 hcode, ?val⟩, hlam, hne⟩
  case fr0 =>
    rw [PlaneDiagram.selfWrithe_consKnot_zero, PlaneDiagram.selfWrithe_curlDiagram
      Knot.curlDiagram (Knot.curlDiagram_apply 0) Knot.curlDiagram_isOver_pi_div_two]
    rfl
  case frs =>
    rw [PlaneDiagram.selfWrithe_consKnot_succ]
    rfl
  case val =>
    have hv0 : lam v ≠ 0 := left_ne_zero_of_mul hne
    simp only [posInertia_linkingMatrix_consKnot hE hD a h2 h3,
      negInertia_linkingMatrix_consKnot hE hD a h2 h3]
    rw [bracket_cons, bracket_curl_pos G lam s t hv hG rfl, if_pos one_pos, if_neg (by norm_num),
      zero_add, pow_add, pow_one, mul_inv]
    field_simp


/-- Value. The mirror image of a curl put beside a link does not change the value.
Let `D` be the vertical projection of a link `K`, and let `K'` consist of the curve
`t ↦ (cos t, sin 2t, -sin t)`, moved by a vector `a`, and of the components of `K`, the
vertical projection of the moved curve not meeting `D`.  Then `K'`, with the framing `-1` on the
new component and the blackboard framings of `D`, has the value that `D` gives for
`K`: the scalar of the diagram is multiplied by `λ(v⁻¹)`, and the linking matrix gets one more
negative eigenvalue, for which the normalisation divides by `λ(v⁻¹)`. -/
theorem isLinkValue_curl_mirror_beside {n m : ℕ} {D : PlaneDiagram n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf K)
    {b : Fin n → ℝ} {pos : Fin m → Bool} {W : Fin n → ℤ} {code : Fin n → List (Fin m × Bool × ℤ)}
    (hcode : IsRotationalGaussCode D b pos W code)
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {a : EuclideanSpace ℝ (Fin 3)}
    (h0 : ∀ t, K' 0 t = !₂[Real.cos t, Real.sin (2 * t), -Real.sin t] + a)
    (hs : ∀ i, K' i.succ = K i)
    (h2 : ∀ i s t, vertProj (K' 0 s) ≠ D i t) :
    IsLinkValue lam G s t v
      (⟨K'.toSphere, Fin.cons (-1) D.selfWrithe⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      ((lam v ^ ((K.toSphere.linkingMatrix D.selfWrithe).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
        (lam (Ring.inverse v) ^
          ((K.toSphere.linkingMatrix D.selfWrithe).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ *
        bracket lam G s t pos W code) := by
  have hm : ∀ t, Knot.curl.mirror 0 t = !₂[Real.cos t, Real.sin (2 * t), -Real.sin t] :=
    fun t => by
      show Knot.mirrorMap (Knot.curlCurve t) = _
      rw [Knot.mirrorMap_apply]
      rfl
  have h3 : ∀ i s t, Knot.curl.mirror 0 s + a ≠ K i t := fun i s t h =>
    Fin.succ_ne_zero i
      (K'.injective (show K' 0 s = K' i.succ t by rw [h0, hs, ← hm]; exact h)).1.symm
  obtain rfl : K' = Knot.curl.mirror.consKnot a K h3 :=
    Knot.Link.ext (Fin.cases (fun t => by rw [h0, ← hm]; rfl) fun i t => by
      rw [hs, Knot.Link.consKnot_succ])
  have hE : Knot.curlDiagram.mirror.IsProjectionOf Knot.curl.mirror :=
    (PlaneDiagram.isProjectionOf_ofLink Knot.curl _ _ _).mirror
  replace h2 : ∀ i s t, Knot.curlDiagram.mirror 0 s + vertProj a ≠ D i t := fun i s t h =>
    h2 i s t (by
      show vertProj (Knot.curl.mirror 0 s + a) = D i t
      rw [PlaneDiagram.vertProj_add, ← hE.1]
      exact h)
  refine ⟨inferInstance, hv, hG, ⟨Knot.curl.mirror.consKnot a K h3,
    Knot.curlDiagram.mirror.consKnot (vertProj a) D h2, Fin.cons 0 b, m + 1, Fin.cons false pos,
    Fin.cons 0 W, Fin.cons ([(0, false, 1), (0, true, -1)].map fun p => ((0 : Fin (m + 1)), p.2))
      fun i => (code i).map fun p => (p.1.succ, p.2),
    Knot.Link.IsotopicB.refl _, hE.consKnot hD a h2 h3, Fin.cases ?fr0 fun i => ?frs,
    (isRotationalGaussCode_figureEight_mirror Knot.curlDiagram.mirror (Knot.curlDiagram_apply 0)
      fun h => h.2 Knot.curlDiagram_isOver_pi_div_two).consKnot h2 hcode, ?val⟩, hlam, hne⟩
  case fr0 =>
    rw [PlaneDiagram.selfWrithe_consKnot_zero, PlaneDiagram.selfWrithe_mirror_curlDiagram
      Knot.curlDiagram.mirror (Knot.curlDiagram_apply 0)
      fun h => h.2 Knot.curlDiagram_isOver_pi_div_two]
    rfl
  case frs =>
    rw [PlaneDiagram.selfWrithe_consKnot_succ]
    rfl
  case val =>
    have hv1 : lam (Ring.inverse v) ≠ 0 := right_ne_zero_of_mul hne
    simp only [posInertia_linkingMatrix_consKnot hE hD a h2 h3,
      negInertia_linkingMatrix_consKnot hE hD a h2 h3]
    rw [bracket_cons, bracket_curl_neg G lam s t hv hG rfl, if_neg (by norm_num),
      if_pos (by norm_num), zero_add, pow_add, pow_one, mul_inv]
    field_simp


end General

/-! ### Isotopy, the first Kirby move and the choices -/

section Properties

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]
  {lam : H →ₗ[k] k} {G : Hˣ} {s t : ι → H} {v : H}

/-- Property. The values of a framed link depend only on its isotopy class and its framings. -/
theorem IsLinkValue.of_isotopic {n : ℕ}
    {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z : k}
    (h : IsLinkValue lam G s t v L z) (hiso : L'.toLink.IsotopicB L.toLink)
    (hfr : L'.framing = L.framing) : IsLinkValue lam G s t v L' z := by
  obtain ⟨hfin, hv, hG, ⟨K, D, b, m, pos, W, code, hK, hD, hDfr, hcode, rfl⟩, hlam⟩ := h
  exact ⟨hfin, hv, hG, ⟨K, D, b, m, pos, W, code, hiso.trans hK, hD,
    fun i => by rw [hfr, hDfr], hcode, by rw [hfr, hiso.linkingMatrix_eq]⟩, hlam⟩

/-- Property. The first Kirby move keeps the values: every value of a framed link `L` is one of
a framed link `L'` that arises by the first Kirby move from a framed link isotopic to `L` with
the framings of `L`; the new component of `L'` has the framing `1` or `-1`, as one likes.  For
the proof a curl or its mirror image is drawn apart from a diagram of `L`. -/
theorem IsLinkValue.exists_isBlowUp {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z : k}
    (h : IsLinkValue lam G s t v L z) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
      L₀.toLink.IsotopicB L.toLink ∧ L₀.framing = L.framing ∧ Kirby.IsBlowUp L₀ L' ∧
        ∑ i, L'.framing i = ∑ i, L.framing i + ε ∧ IsLinkValue lam G s t v L' z := by
  obtain ⟨hfin, hv, hG, ⟨K, D, b, m, pos, W, code, hiso, hD, hfr, hcode, rfl⟩, hlam, hne⟩ := h
  obtain ⟨a, h2, h3, h3', hup, hup'⟩ := Kirby.exists_isBlowUp_curl hD
  have hfr' : D.selfWrithe = L.framing := funext hfr
  have hmat : L.toLink.linkingMatrix L.framing = K.toSphere.linkingMatrix D.selfWrithe := by
    rw [hfr', hiso.linkingMatrix_eq]
  rw [hmat]
  rcases hε with rfl | rfl
  · refine ⟨⟨K.toSphere, L.framing⟩,
      ⟨(Knot.curl.consKnot a K h3).toSphere, Fin.cons 1 L.framing⟩, hiso.symm, rfl,
      (hup L.framing).toSphere, by simp [Fin.sum_univ_succ, add_comm], ?_⟩
    rw [← hfr']
    exact isLinkValue_curl_beside lam G s t v hv hG hlam hne hD hcode (fun _ => rfl)
      (Knot.Link.consKnot_succ _ a K h3) fun i s t h =>
        h2 i s t ((PlaneDiagram.vertProj_add _ _).symm.trans h)
  · refine ⟨⟨K.toSphere, L.framing⟩,
      ⟨(Knot.curl.mirror.consKnot a K h3').toSphere, Fin.cons (-1) L.framing⟩, hiso.symm, rfl,
      (hup' L.framing).toSphere, by simp [Fin.sum_univ_succ, add_comm], ?_⟩
    rw [← hfr']
    refine isLinkValue_curl_mirror_beside (a := a) lam G s t v hv hG hlam hne hD hcode
      (fun t => ?h0) (Knot.Link.consKnot_succ _ a K h3') fun i s t h => h2 i s t ?h2
    case h0 =>
      show Knot.mirrorMap (Knot.curlCurve t) + a = _
      rw [Knot.mirrorMap_apply]
      rfl
    case h2 =>
      have hE : Knot.curlDiagram.mirror.IsProjectionOf Knot.curl.mirror :=
        (PlaneDiagram.isProjectionOf_ofLink Knot.curl _ _ _).mirror
      rw [← h]
      show Knot.curlDiagram.mirror 0 s + vertProj a = vertProj (Knot.curl.mirror 0 s + a)
      rw [PlaneDiagram.vertProj_add, ← hE.1]

/-- Property. The way of writing the R-matrix is a harmless choice: a value for one presentation
`∑ j, s j ⊗ t j` is a value for every other presentation of the same tensor, over any index
type. -/
theorem IsLinkValue.of_sum_tmul_eq {ι' : Type*} [Fintype ι'] {s' t' : ι' → H} {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z : k}
    (h : IsLinkValue lam G s t v L z) (hst : ∑ j, s j ⊗ₜ[k] t j = ∑ j, s' j ⊗ₜ[k] t' j) :
    IsLinkValue lam G s' t' v L z := by
  obtain ⟨hfin, hv, hG, ⟨K, D, b, m, pos, W, code, hK, hD, hfr, hcode, rfl⟩, hlam⟩ := h
  exact ⟨hfin, hst ▸ hv, hst ▸ hG, ⟨K, D, b, m, pos, W, code, hK, hD, hfr, hcode,
    by rw [hcode.bracket_eq_of_sum_tmul_eq lam G hst]⟩, hlam⟩

/-- Property. The scale of the integral: with `c λ` in place of `λ`, `c ≠ 0`, a value of a framed
link with `n` components is multiplied by `c ^ n` and divided by `c` for every nonzero eigenvalue
of its linking matrix. -/
theorem IsLinkValue.smul {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z c : k}
    (h : IsLinkValue lam G s t v L z) (hc : c ≠ 0) :
    IsLinkValue (c • lam) G s t v L
      (c ^ n / (c ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        c ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) * z) := by
  obtain ⟨hfin, hv, hG, ⟨K, D, b, m, pos, W, code, hK, hD, hfr, hcode, rfl⟩, hlam, hne⟩ := h
  refine ⟨hfin, hv, hG, ⟨K, D, b, m, pos, W, code, hK, hD, hfr, hcode, ?_⟩,
    fun x => by simp [LinearMap.rTensor_smul, hlam x, smul_smul], ?_⟩
  · have hb : bracket (c • lam) G s t pos W code = c ^ n * bracket lam G s t pos W code := by
      simp [bracket, Finset.prod_mul_distrib, Finset.mul_sum]
    rw [hb]
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_pow, mul_inv, div_eq_mul_inv]
    ring
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero hc (left_ne_zero_of_mul hne))
      (mul_ne_zero hc (right_ne_zero_of_mul hne))

/-- Property (unimodularity). When the fourth power of the antipode is the identity, a value
exists only over a unimodular Hopf algebra: otherwise a right integral vanishes at every central
element, and `λ(v) ≠ 0`. -/
theorem IsLinkValue.isUnimodular_of_antipode_pow_four {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z : k}
    (h : IsLinkValue lam G s t v L z)
    (hS : ∀ x : H, antipode k (antipode k (antipode k (antipode k x))) = x) :
    Hopf.IsUnimodular k H := by
  obtain ⟨hfin, hv, -, -, hlam, hne⟩ := h
  have := hfin
  exact Hopf.isUnimodular_of_rightIntegralOn_central_ne_zero hS hlam hv.central
    (left_ne_zero_of_mul hne)

/-- Property (unimodularity). The relation gives back the setting of Hennings wherever it is
single-valued: if the unknot with framing `1` has no value but `1`, then `H` is unimodular.
The curl with its base point between the two passages has the scalar `λ(G² v)`, which is `λ(v)`
only over a unimodular Hopf algebra. -/
theorem IsLinkValue.isUnimodular_of_unique {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z : k}
    (h : IsLinkValue lam G s t v L z)
    (hU : ∀ z', IsLinkValue lam G s t v
      (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) z' → z' = 1) :
    Hopf.IsUnimodular k H := by
  obtain ⟨hfin, hv, hG, -, hlam, hne⟩ := h
  have := hfin
  refine isUnimodular_of_bracket_curl_pos_rotate G lam s t hv hG rfl hlam
    (left_ne_zero_of_mul hne) ?_
  have hz := hU _ ⟨hfin, hv, hG, ⟨Knot.curl, Knot.curlDiagram, fun _ => π, 1, fun _ => true,
    fun _ => 0, fun _ => [(0, false, -1), (0, true, 1)],
    Knot.curl_isotopic_unknot.symm.toSphere, PlaneDiagram.isProjectionOf_ofLink Knot.curl _ _ _,
    fun i => by
      obtain rfl := Subsingleton.elim 0 i
      exact PlaneDiagram.selfWrithe_curlDiagram Knot.curlDiagram (Knot.curlDiagram_apply 0)
        Knot.curlDiagram_isOver_pi_div_two,
    isRotationalGaussCode_curlDiagram_pi, rfl⟩, hlam, hne⟩
  rw [posInertia_linkingMatrix_fin_one, negInertia_linkingMatrix_fin_one, if_pos one_pos,
    if_neg (by norm_num), pow_one, pow_zero, inv_one, mul_one,
    inv_mul_eq_one₀ (left_ne_zero_of_mul hne)] at hz
  exact hz.symm

/-- Property (base point). In the setting of a value over a unimodular Hopf algebra the bead sum
of a code does not depend on the base point of a component `i`: it is the same when the first
passage `(c, o, h)` of the component is met last instead, after the full rotation of the tangent,
that is with `h + 2 W i` half-turns, and when `a` full turns are added to the angle of the tangent
along the component.  This rests on `S² x = G x G⁻¹` and on `λ(x y) = λ(S²(y) x)`, and it fixes
the exponent `1 - W i` of `G`. -/
theorem IsLinkValue.bracket_eq_of_rotate {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z : k}
    (h : IsLinkValue lam G s t v L z) (hU : Hopf.IsUnimodular k H) {n' m : ℕ}
    (pos : Fin m → Bool) (W : Fin n' → ℤ) (code : Fin n' → List (Fin m × Bool × ℤ)) (i : Fin n') :
    (∀ (c : Fin m) (o : Bool) (h' : ℤ) (l : List (Fin m × Bool × ℤ)), code i = (c, o, h') :: l →
        bracket lam G s t pos W (Function.update code i (l ++ [(c, o, h' + 2 * W i)])) =
          bracket lam G s t pos W code) ∧
      ∀ a : ℤ, bracket lam G s t pos W
          (Function.update code i ((code i).map fun q => (q.1, q.2.1, q.2.2 + 2 * a))) =
        bracket lam G s t pos W code := by
  obtain ⟨hfin, hv, hG, -, hlam, -⟩ := h
  have := hfin
  have hp : Hopf.IsPivotalElem k (G : H) := hG ▸ hv.isPivotalElem_balancingElement
  have hT : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x) :=
    fun x y => hlam.mul_comm hU x y
  exact ⟨fun c o h' l hcode => bracket_rotate_code G s t pos lam hp hT W code i c o h' l hcode,
    fun a => bracket_add_full_turns G s t pos lam hp hT W code i a⟩

end Properties

/-! ### The ground field -/

section Field

variable {k : Type*} [Field k]

/-- Uniqueness. The ground field `k`, as a Hopf algebra over itself, with `R = 1 ⊗ 1`, `v = 1`,
`G = 1` and the right integral `c · id`, is a ribbon Hopf algebra.  There the algorithm does not
see the diagram: every value of a framed link with `n` components is `c ^ n` divided by `c` for
every positive and for every negative eigenvalue of its linking matrix. -/
theorem IsLinkValue.eq_of_field {c : k} {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z : k}
    (h : IsLinkValue (c • (LinearMap.id : k →ₗ[k] k)) 1 (fun _ : Fin 1 => (1 : k))
      (fun _ => 1) 1 L z) :
    z = (c ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
      (c ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ * c ^ n := by
  obtain ⟨-, -, -, ⟨K, D, b, m, pos, W, code, -, -, -, -, rfl⟩, -⟩ := h
  rw [bracket_one]
  simp

/-- Value. For the ground field with the integral `c · id`, `c ≠ 0`, the unknot with framing `0`
has exactly one value, `c`, and with framing `1` or `-1` exactly one value, `1`. -/
theorem isLinkValue_field_unknot_iff {c : k} (hc : c ≠ 0)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (z : k) :
    (L.framing 0 = 0 →
        (IsLinkValue (c • (LinearMap.id : k →ₗ[k] k)) 1 (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1
          L z ↔ z = c)) ∧
      ((L.framing 0 = 1 ∨ L.framing 0 = -1) →
        (IsLinkValue (c • (LinearMap.id : k →ₗ[k] k)) 1 (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1
          L z ↔ z = 1)) := by
  refine ⟨fun hf => ⟨fun h => ?_, fun hz => ?_⟩, fun hf => ⟨fun h => ?_, fun hz => ?_⟩⟩
  · rw [h.eq_of_field, posInertia_linkingMatrix_fin_one, negInertia_linkingMatrix_fin_one, hf]
    simp
  · rw [hz]
    simpa using isLinkValue_unknot_zero (c • (LinearMap.id : k →ₗ[k] k)) 1
      (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1 (isRibbonElement_field k)
      (by rw [balancingElement_field]; rfl) (isRightIntegralOn_smul_id k c) (by simp [hc]) L hL hf
  · rw [h.eq_of_field, posInertia_linkingMatrix_fin_one, negInertia_linkingMatrix_fin_one]
    rcases hf with hf | hf <;> simp [hf, hc]
  · rw [hz]
    rcases hf with hf | hf
    · exact isLinkValue_unknot_one (c • (LinearMap.id : k →ₗ[k] k)) 1
        (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1 (isRibbonElement_field k)
        (by rw [balancingElement_field]; rfl) (isRightIntegralOn_smul_id k c) (by simp [hc]) L hL hf
    · exact isLinkValue_unknot_neg_one (c • (LinearMap.id : k →ₗ[k] k)) 1
        (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1 (isRibbonElement_field k)
        (by rw [balancingElement_field]; rfl) (isRightIntegralOn_smul_id k c) (by simp [hc]) L hL hf

/-- Non-example. The isotopy class is read: for the ground field with the integral `c · id`,
`c² ≠ 1`, the value `1` of the Hopf link with both framings `0` is no value of the trivial link
with two components and the same framings, whose linking matrix has no nonzero eigenvalue. -/
theorem not_isLinkValue_field_unlink {c : k} (hc : c ^ 2 ≠ 1)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : L.toLink.IsotopicB (Knot.unlink 2).toSphere) (hf : ∀ i, L.framing i = 0) :
    ¬ IsLinkValue (c • (LinearMap.id : k →ₗ[k] k)) 1 (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1
      L 1 := fun h => by
  have hA : (L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal (fun _ => (0 : ℝ)) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Knot.Link.linkingMatrix_apply_self, hf]
    · simp [Knot.Link.linkingMatrix_apply_of_ne _ _ hij, Matrix.diagonal_apply_ne _ hij,
        Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hL, Knot.Link.linkingNumber_unlink]
  have h1 := h.eq_of_field
  rw [hA, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal] at h1
  simp at h1
  exact hc h1.symm

/-- Non-example. A value needs the balancing element: for the ground field of characteristic
not two, with `R = 1 ⊗ 1` and `v = 1`, the unit `-1` in place of `G = 1` gives no value. -/
theorem not_isLinkValue_field_neg_one [NeZero (2 : k)] {c : k} {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : k) :
    ¬ IsLinkValue (c • (LinearMap.id : k →ₗ[k] k)) (-1) (fun _ : Fin 1 => (1 : k)) (fun _ => 1)
      1 L z := fun h => by
  have h1 := h.2.2.1
  rw [balancingElement_field] at h1
  have h2 : (2 : k) = 0 := by
    have h3 : (-1 : k) = 1 := by simpa using h1
    linear_combination -h3
  exact NeZero.ne (2 : k) h2

/-- Non-example. A value needs a ribbon element: for the ground field with `R = 1 ⊗ 1`, the
element `2` in place of `v = 1` gives no value, since its counit is `2` and not `1`. -/
theorem not_isLinkValue_field_two {c : k} {G : kˣ} {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : k) :
    ¬ IsLinkValue (c • (LinearMap.id : k →ₗ[k] k)) G (fun _ : Fin 1 => (1 : k)) (fun _ => 1)
      2 L z := fun h => by
  have h1 := h.2.1.counit_eq
  have h2 : (2 : k) = 1 := by simpa using h1
  have h3 : (1 : k) = 0 := by linear_combination h2
  exact one_ne_zero h3

/-- Non-example. The integral must not vanish at `v` or at `v⁻¹`: for the ground field with the
integral `0` no scalar is a value of any framed link, not even of the link without components. -/
theorem not_isLinkValue_field_zero {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : k) :
    ¬ IsLinkValue (0 : k →ₗ[k] k) 1 (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1 L z :=
  fun h => h.2.2.2.2.2 (by simp)

end Field

/-- Non-example. The Hopf algebra must have finite dimension: the group algebra of `ℤ`, with
`R = 1 ⊗ 1`, `v = 1`, `G = 1` and the right integral that reads the coefficient of the unit,
gives no value of any framed link, not even of the link without components. -/
theorem not_isLinkValue_groupAlgebra_int {k : Type*} [Field k] {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : k) :
    ¬ IsLinkValue (Hopf.coeffOne k (Multiplicative ℤ)) 1 (fun _ : Fin 1 => 1) (fun _ => 1) 1 L z :=
  fun h => by
    have := h.1
    have := Module.Finite.finite_basis (MonoidAlgebra.basis (Multiplicative ℤ) k)
    exact not_finite (Multiplicative ℤ)

/-! ### Commutative Hopf algebras: the values of a framed knot -/

section Commutative

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]
  {lam : H →ₗ[k] k} {s t : ι → H} {v : H}

/-- Uniqueness. In a commutative Hopf algebra whose balancing element is `G = 1`, every value of
a framed knot is determined by its framing `f`: whatever the diagram, the base point and the
order in which the beads are met, every crossing contributes `v` or `v⁻¹` according to its sign,
and the value is `λ(v)^(-b₊) λ(v⁻¹)^(-b₋) λ(v ^ f)`. -/
theorem IsLinkValue.eq_of_comm
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {z : k}
    (h : IsLinkValue lam 1 s t v L z) :
    z = (lam v ^ (if 0 < L.framing 0 then 1 else 0))⁻¹ *
      (lam (Ring.inverse v) ^ (if L.framing 0 < 0 then 1 else 0))⁻¹ *
      lam (v ^ (L.framing 0).toNat * Ring.inverse v ^ (-L.framing 0).toNat) := by
  obtain ⟨-, hv, hG, ⟨K, D, b, m, pos, W, code, -, -, hfr, hread, rfl⟩, -⟩ := h
  have hvu : v = Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j) := by
    rw [Units.val_one, Hopf.balancingElement] at hG
    calc v = Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j) * Ring.inverse v * v := by
          rw [← hG, one_mul]
      _ = Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j) := by
          rw [mul_assoc, Ring.inverse_mul_cancel _ hv.isUnit_ribbon, mul_one]
  have hSu : antipode k (Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j)) =
      Hopf.drinfeldElement k (∑ j, s j ⊗ₜ[k] t j) := by
    rw [← hvu]
    exact hv.antipode_eq
  rw [hread.bracket_knot_of_comm s t lam hv.toIsUniversalRMatrix hSu, hfr 0, ← hvu,
    posInertia_linkingMatrix_fin_one, negInertia_linkingMatrix_fin_one]

/-- Uniqueness. In a commutative ribbon Hopf algebra of finite dimension with `G = 1` and a right
integral `λ` with `λ(v) λ(v⁻¹) ≠ 0`, the unknot with the framing `1` or `-1` has exactly one
value, `1`: the value of the empty link, as the first Kirby move demands, whatever the diagram
of the unknot. -/
theorem isLinkValue_comm_unknot_iff [Module.Finite k H]
    (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hG : ((1 : Hˣ) : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hlam : Hopf.IsRightIntegralOn k lam) (hne : lam v * lam (Ring.inverse v) ≠ 0)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = 1 ∨ L.framing 0 = -1)
    (z : k) : IsLinkValue lam 1 s t v L z ↔ z = 1 := by
  have hv0 : lam v ≠ 0 := left_ne_zero_of_mul hne
  have hv1 : lam (Ring.inverse v) ≠ 0 := right_ne_zero_of_mul hne
  constructor
  · intro h
    rw [h.eq_of_comm]
    rcases hf with hf | hf
    · simp [hf, hv0]
    · simp [hf, hv1]
  · rintro rfl
    rcases hf with hf | hf
    · exact isLinkValue_unknot_one lam 1 s t v hv hG hlam hne L hL hf
    · exact isLinkValue_unknot_neg_one lam 1 s t v hv hG hlam hne L hL hf

end Commutative

/-! ### The double of the group of order two -/

section Toric

variable {𝕜 : Type*} [Field 𝕜] [Invertible (2 : 𝕜)]

/-- The integral of the double of the group of order two does not vanish on the ribbon element
and on its inverse. -/
theorem coeffOne_toricRibbon_mul_ne_zero :
    Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) (toricRibbon 𝕜) *
      Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) (Ring.inverse (toricRibbon 𝕜)) ≠ 0 := by
  rw [inverse_toricRibbon, coeffOne_toricRibbon]
  exact mul_ne_zero (isUnit_of_invertible (⅟2 : 𝕜)).ne_zero (isUnit_of_invertible (⅟2 : 𝕜)).ne_zero

/-- Uniqueness, with an R-matrix that is not `1 ⊗ 1`.  The double of the group of order two is
the group algebra of `ℤ/2 × ℤ/2` with generators `a`, `b`, the R-matrix
`½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` written with four pairs of legs, the ribbon element
`v = ½ (1 + b + a - b a)`, the balancing element `1` and the right integral `λ` that reads the
coefficient of the unit; here `v² = 1`, `λ(1) = 1` and `λ(v) = λ(v⁻¹) = ½`.  Every value of a
framed knot is determined by its framing `f`: it is `1` if `f = 0` or `f` is odd, and `2`
otherwise. -/
theorem IsLinkValue.eq_of_toric
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {z : 𝕜}
    (h : IsLinkValue (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (toricLeft 𝕜) (toricRight 𝕜)
      (toricRibbon 𝕜) L z) :
    z = if L.framing 0 = 0 ∨ Odd (L.framing 0) then 1 else 2 := by
  have hpow : ∀ N : ℕ, toricRibbon 𝕜 ^ N = if Even N then 1 else toricRibbon 𝕜 := by
    intro N
    rcases Nat.even_or_odd' N with ⟨r, rfl | rfl⟩
    · rw [if_pos (even_two_mul r), pow_mul, pow_two, toricRibbon_mul_self, one_pow]
    · rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one r)), pow_succ, pow_mul, pow_two,
        toricRibbon_mul_self, one_pow, one_mul]
  have hval : Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) (toricRibbon 𝕜 ^ (L.framing 0).toNat *
      Ring.inverse (toricRibbon 𝕜) ^ (-L.framing 0).toNat) =
      if Even (L.framing 0) then 1 else ⅟2 := by
    rw [inverse_toricRibbon, ← pow_add, Int.toNat_add_toNat_neg_eq_natAbs, hpow]
    by_cases hE : Even (L.framing 0)
    · rw [if_pos (Int.natAbs_even.2 hE), if_pos hE, coeffOne_toric_one]
    · rw [if_neg (fun h' => hE (Int.natAbs_even.1 h')), if_neg hE, coeffOne_toricRibbon]
  rw [h.eq_of_comm, hval, inverse_toricRibbon, coeffOne_toricRibbon]
  rcases lt_trichotomy (L.framing 0) 0 with hlt | heq | hgt
  · rw [if_neg (not_lt.2 hlt.le), if_pos hlt]
    by_cases hE : Even (L.framing 0)
    · have hO : ¬ Odd (L.framing 0) := Int.not_odd_iff_even.2 hE
      simp [hE, hO, hlt.ne]
    · have hO : Odd (L.framing 0) := Int.not_even_iff_odd.1 hE
      simp [hE, hO]
  · simp [heq]
  · rw [if_pos hgt, if_neg (not_lt.2 hgt.le)]
    by_cases hE : Even (L.framing 0)
    · have hO : ¬ Odd (L.framing 0) := Int.not_odd_iff_even.2 hE
      simp [hE, hO, hgt.ne']
    · have hO : Odd (L.framing 0) := Int.not_even_iff_odd.1 hE
      simp [hE, hO]

/-- The balancing element of the double of the group of order two is `1`. -/
theorem coe_one_eq_balancingElement_toric :
    ((1 : (MonoidAlgebra 𝕜 (ℤˣ × ℤˣ))ˣ) : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ)) =
      Hopf.balancingElement 𝕜 (∑ j, toricLeft 𝕜 j ⊗ₜ[𝕜] toricRight 𝕜 j) (toricRibbon 𝕜) := by
  rw [balancingElement_toric]
  rfl

/-- Uniqueness. In the double of the group of order two the unknot with the framing `0`, `1`
or `-1` has exactly one value, `1`: the value does not depend on the diagram, and the framings
`1` and `-1`, which present the 3-sphere, give the value of the empty link. -/
theorem isLinkValue_toric_unknot_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere)
    (hf : L.framing 0 = 0 ∨ L.framing 0 = 1 ∨ L.framing 0 = -1) (z : 𝕜) :
    IsLinkValue (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (toricLeft 𝕜) (toricRight 𝕜) (toricRibbon 𝕜)
      L z ↔ z = 1 := by
  constructor
  · intro h
    rw [h.eq_of_toric]
    rcases hf with hf | hf | hf <;> simp [hf]
  · rintro rfl
    rcases hf with hf | hf | hf
    · simpa [coeffOne_toric_one] using isLinkValue_unknot_zero (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1
        (toricLeft 𝕜) (toricRight 𝕜) (toricRibbon 𝕜) (isRibbonElement_toric 𝕜)
        coe_one_eq_balancingElement_toric Hopf.isRightIntegralOn_coeffOne
        coeffOne_toricRibbon_mul_ne_zero L hL hf
    · exact (isLinkValue_comm_unknot_iff (isRibbonElement_toric 𝕜)
        coe_one_eq_balancingElement_toric Hopf.isRightIntegralOn_coeffOne
        coeffOne_toricRibbon_mul_ne_zero L hL (Or.inl hf) 1).2 rfl
    · exact (isLinkValue_comm_unknot_iff (isRibbonElement_toric 𝕜)
        coe_one_eq_balancingElement_toric Hopf.isRightIntegralOn_coeffOne
        coeffOne_toricRibbon_mul_ne_zero L hL (Or.inr hf) 1).2 rfl

/-- Non-example. The framing matters: in the double of the group of order two the value `1` of
the unknot with the framing `1` is not one of a knot with the framing `2`. -/
theorem not_isLinkValue_toric_two
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hf : L.framing 0 = 2) :
    ¬ IsLinkValue (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (toricLeft 𝕜) (toricRight 𝕜) (toricRibbon 𝕜)
      L 1 := by
  intro h
  have h1 := h.eq_of_toric
  rw [hf] at h1
  norm_num at h1
  have h2 : (1 : 𝕜) = 0 := by linear_combination -h1
  exact one_ne_zero h2

/-- Uniqueness, for framed links with any number of components.  In the double of the group of
order two every value of a framed link `L` with `n` components is determined by the linking
matrix `A` of `L`: it is `2 ^ (b₊ + b₋) · 4⁻ⁿ ∑ (-1) ^ (∑ Aᵢⱼ)`, where the outer sum is over all
pairs `e`, `d` of sets of components and the exponent is the sum of the `Aᵢⱼ` over `i` in `e`
and `j` in `d`.  So the value depends neither on the diagram nor on the base points. -/
theorem IsLinkValue.eq_of_toric_link {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {z : 𝕜}
    (h : IsLinkValue (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (toricLeft 𝕜) (toricRight 𝕜) (toricRibbon 𝕜)
      L z) :
    z = (⅟2 ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
      (⅟2 ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ *
      ((⅟2 * ⅟2) ^ n * ∑ e : Fin n → Bool, ∑ d : Fin n → Bool, ∏ i, ∏ j,
        if e i ∧ d j ∧ Odd (L.toLink.linkingMatrix L.framing i j) then (-1 : 𝕜) else 1) := by
  obtain ⟨-, -, -, ⟨K, D, b, m, pos, W, code, hiso, hproj, hfr, hread, rfl⟩, -⟩ := h
  rw [hread.bracket_toric (𝕜 := 𝕜) hproj, inverse_toricRibbon, coeffOne_toricRibbon]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Knot.Link.linkingMatrix_apply_self, hfr]
  · rw [if_neg hij, Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso]

/-- Value, with crossings between two components.  In the double of the group of order two,
which is factorizable, the Hopf link with both framings `0` has exactly one value, `1`, whatever
the diagram and the base points: each of its two crossings puts one leg of the R-matrix on each
component, the scalar of the diagram is `¼`, and the normalisation divides by `λ(v) λ(v⁻¹)`. -/
theorem isLinkValue_toric_hopfLink_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : L.toLink.IsotopicB Knot.hopfLink.toSphere) (hf : ∀ i, L.framing i = 0) (z : 𝕜) :
    IsLinkValue (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (toricLeft 𝕜) (toricRight 𝕜) (toricRibbon 𝕜)
      L z ↔ z = 1 := by
  constructor
  · intro h
    have hl : L.toLink.sphereLinkingNumber 0 1 = -1 := by
      rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hL,
        Knot.Link.linkingNumber_hopfLink (by decide)]
    obtain ⟨hp, hn⟩ := posInertia_negInertia_linkingMatrix_fin_two L hf (by rw [hl]; decide)
    have h01 : L.toLink.linkingMatrix L.framing 0 1 = -1 := by
      rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide), hl]
    have h10 : L.toLink.linkingMatrix L.framing 1 0 = -1 := by
      rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide),
        Knot.Link.sphereLinkingNumber_symm, hl]
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
    have h2 : (2 : 𝕜) ≠ 0 := (isUnit_of_invertible (2 : 𝕜)).ne_zero
    rw [h.eq_of_toric_link, hp, hn, huniv]
    simp [Fin.prod_univ_two, hf, h01, h10, invOf_eq_inv]
    field_simp
    norm_num
  · rintro rfl
    exact isLinkValue_hopfLink (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (toricLeft 𝕜) (toricRight 𝕜)
      (toricRibbon 𝕜) (isRibbonElement_toric 𝕜) coe_one_eq_balancingElement_toric
      Hopf.isRightIntegralOn_coeffOne coeffOne_toricRibbon_mul_ne_zero (isFactorizable_toric 𝕜)
      L hL hf

/-- Non-example. The scalar `¼` of the diagram of the Hopf link is not its value: over a field in
which `3 ≠ 0` it is no value of the Hopf link with both framings `0`. -/
theorem not_isLinkValue_toric_hopfLink (h3 : (3 : 𝕜) ≠ 0)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : L.toLink.IsotopicB Knot.hopfLink.toSphere) (hf : ∀ i, L.framing i = 0) :
    ¬ IsLinkValue (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (toricLeft 𝕜) (toricRight 𝕜) (toricRibbon 𝕜)
      L (⅟2 * ⅟2) := fun h => by
  have h1 := (isLinkValue_toric_hopfLink_iff L hL hf _).1 h
  have h2 : (2 : 𝕜) * 2 * (⅟2 * ⅟2) = 1 := by
    rw [mul_mul_mul_comm, mul_invOf_self, one_mul]
  rw [h1, mul_one] at h2
  exact h3 (by linear_combination h2)

end Toric

/-! ### The group algebra of `ℤ/3` -/

section CyclicThree

variable {K : Type*} [Field K] [Invertible (3 : K)] {ζ : K}

/-- Uniqueness, where `λ(v)` and `λ(v⁻¹)` differ.  The group algebra of `ℤ/3` with generator
`g`, the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a primitive cube root of unity `ζ` written with
nine pairs of legs, the ribbon element `v = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`, the balancing
element `1` and the right integral `λ` that reads the coefficient of the unit, is a commutative
ribbon Hopf algebra with `λ(v) = ⅓ (1 + 2 ζ²)` and `λ(v⁻¹) = ⅓ (1 + 2 ζ)`, two different
scalars when `2 ≠ 0`.  There the unknot with the framing `1` or `-1` has exactly one value, `1`:
a diagram with blackboard framing `1` has the scalar `λ(v)` and one with `-1` the scalar
`λ(v⁻¹)`, so the two crossings and the two counts of eigenvalues are matched. -/
theorem isLinkValue_cyclicThree_unknot_iff (hζ : ζ ^ 2 + ζ + 1 = 0)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = 1 ∨ L.framing 0 = -1)
    (z : K) :
    IsLinkValue (Hopf.coeffOne K (Multiplicative (ZMod 3))) 1 (cyclicLeft K ζ) (cyclicRight K)
      (cyclicRibbon K ζ) L z ↔ z = 1 :=
  isLinkValue_comm_unknot_iff (isRibbonElement_cyclic hζ)
    (by rw [balancingElement_cyclic hζ]; rfl) Hopf.isRightIntegralOn_coeffOne
    (coeffOne_cyclicRibbon_mul_ne_zero hζ) L hL hf z

/-- Uniqueness. In the group algebra of `ℤ/3` every value of a knot with framing `2` is
`λ(v⁻¹) / λ(v)`, since `v² = v⁻¹`, and every value of a knot with framing `-2` is
`λ(v) / λ(v⁻¹)`; neither is `1` when `2 ≠ 0`. -/
theorem IsLinkValue.mul_eq_of_cyclicThree_two (hζ : ζ ^ 2 + ζ + 1 = 0)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {z : K}
    (h : IsLinkValue (Hopf.coeffOne K (Multiplicative (ZMod 3))) 1 (cyclicLeft K ζ)
      (cyclicRight K) (cyclicRibbon K ζ) L z) :
    (L.framing 0 = 2 → z * (⅟3 * (1 + 2 * ζ ^ 2)) = ⅟3 * (1 + 2 * ζ)) ∧
      (L.framing 0 = -2 → z * (⅟3 * (1 + 2 * ζ)) = ⅟3 * (1 + 2 * ζ ^ 2)) := by
  obtain ⟨hne1, hne2⟩ := mul_ne_zero_iff.1 (coeffOne_cyclicRibbon_mul_ne_zero hζ)
  have hv3 : cyclicRibbon K ζ ^ 2 = Ring.inverse (cyclicRibbon K ζ) := by
    rw [inverse_cyclicRibbon hζ, pow_two]
    exact (Hopf.CyclicThree.ribbon_mul hζ (Hopf.CyclicThree.gen_pow_three K)).2.1
  have hw2 : Ring.inverse (cyclicRibbon K ζ) ^ 2 = cyclicRibbon K ζ := by
    rw [← hv3, ← pow_mul]
    calc cyclicRibbon K ζ ^ (2 * 2) = cyclicRibbon K ζ ^ 2 * cyclicRibbon K ζ * cyclicRibbon K ζ :=
          by rw [pow_succ, pow_succ]
      _ = _ := by
          rw [hv3, Ring.inverse_mul_cancel _ (isRibbonElement_cyclic hζ).isUnit_ribbon, one_mul]
  rw [← coeffOne_cyclicRibbon, ← coeffOne_inverse_cyclicRibbon hζ]
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · rw [h.eq_of_comm, hf]
    simp [hv3]
    field_simp
  · rw [h.eq_of_comm, hf]
    simp [hw2]
    field_simp

end CyclicThree

/-! ### Nichols' Hopf algebra `E(2)` -/

section NicholsTwo

open Hopf

variable {k : Type*} [Field k]

/-- Example. Nichols' Hopf algebra `E(2)` of dimension `8`, generated by `c`, `x`, `y`, is in
the setting of the invariant: with the R-matrix `R_s`, `s ≠ 0`, written with the eight pairs
of legs `h • rLegFst s j`, `rLegSnd j`, where `2 h = 1`, the ribbon element `v = 1 - s xy`, the
balancing element `c` and the right integral `λ` that reads the coordinate along `xy`, for
which `λ(v) = -s` and `λ(v⁻¹) = s`. -/
theorem nicholsTwo_setting {h s : k} (hh : 2 * h = 1) (hs : s ≠ 0) :
    IsRibbonElement k (∑ j, (h • NicholsTwo.rLegFst s j) ⊗ₜ[k] NicholsTwo.rLegSnd j)
        ((1 : NicholsTwo k) - s • NicholsTwo.xy) ∧
      ((NicholsTwo.cUnit : (NicholsTwo k)ˣ) : NicholsTwo k) =
        balancingElement k (∑ j, (h • NicholsTwo.rLegFst s j) ⊗ₜ[k] NicholsTwo.rLegSnd j)
          ((1 : NicholsTwo k) - s • NicholsTwo.xy) ∧
      IsRightIntegralOn k (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) ∧
      (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) (1 - s • NicholsTwo.xy) *
        (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k)
          (Ring.inverse (1 - s • NicholsTwo.xy)) ≠ 0 := by
  have hinv : Ring.inverse ((1 : NicholsTwo k) - s • NicholsTwo.xy) = 1 + s • NicholsTwo.xy :=
    Ring.inverse_unit (⟨1 - s • NicholsTwo.xy, 1 + s • NicholsTwo.xy,
      by rw [NicholsTwo.one_sub_smul_xy_mul, NicholsTwo.one_add_smul_xy_mul_one_sub],
      NicholsTwo.one_add_smul_xy_mul_one_sub s⟩ : (NicholsTwo k)ˣ)
  rw [← NicholsTwo.rMatrix_eq_sum, hinv]
  exact ⟨NicholsTwo.isRibbonElement_rMatrix hh s, (NicholsTwo.balancingElement_rMatrix hh s).symm,
    NicholsTwo.lid_rTensor_coeffXYLin_comul, by simp [hs]⟩

/-- Value, in a Hopf algebra that is neither commutative nor cocommutative nor semisimple.  For
Nichols' Hopf algebra `E(2)` with the R-matrix `R_s`, `s ≠ 0`, the ribbon element `v = 1 - s xy`,
the balancing element `c`, which is not `1`, and the integral `λ` that reads the coordinate along
`xy`, the unknot with framing `0` has the value `λ(1) = 0`, and with framing `1` or `-1` the value
`1`: the scalars `-s` and `s` of the two curls are divided by `λ(v) = -s` and `λ(v⁻¹) = s`. -/
theorem isLinkValue_nicholsTwo_unknot {h s : k} (hh : 2 * h = 1) (hs : s ≠ 0) :
    IsLinkValue (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) NicholsTwo.cUnit
        (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd (1 - s • NicholsTwo.xy)
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 0 ∧
      IsLinkValue (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) NicholsTwo.cUnit
        (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd (1 - s • NicholsTwo.xy)
        (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 ∧
      IsLinkValue (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) NicholsTwo.cUnit
        (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd (1 - s • NicholsTwo.xy)
        (⟨Knot.unknot.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 := by
  obtain ⟨hv, hG, hlam, hne⟩ := nicholsTwo_setting hh hs
  simpa using isLinkValue_unknot_toSphere (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k)
    NicholsTwo.cUnit (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd
    (1 - s • NicholsTwo.xy) hv hG hlam hne

/-- Non-example. In `E(2)` the balancing element is `c`, and the relation asks for it: with
`G = 1` in its place no scalar is a value of any framed link. -/
theorem not_isLinkValue_nicholsTwo_one {h s : k} (hh : 2 * h = 1) {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : k) :
    ¬ IsLinkValue (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) 1
      (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd (1 - s • NicholsTwo.xy) L z := by
  rintro ⟨-, -, hG, -⟩
  rw [← NicholsTwo.rMatrix_eq_sum, NicholsTwo.balancingElement_rMatrix hh s] at hG
  have h1 := congrArg NicholsTwo.coeffOne hG
  simp at h1

/-- Value, with crossings between two components, in a Hopf algebra that is not factorizable.
For `E(2)` the Hopf link with both framings `0`, which presents the 3-sphere, has the value `1`:
over the 64 pairs of indices `a`, `b` of its two crossings, the words `S² t_b · S s_a` of the
first circle and `S² s_b · S t_a` of the second, where `S² z = c z c`, add up to the scalar
`-4 h² s² = -s² = λ(v⁻¹) λ(v)`, which the two normalising factors cancel. -/
theorem isLinkValue_nicholsTwo_hopfLink {h s : k} (hh : 2 * h = 1) (hs : s ≠ 0)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : L.toLink.IsotopicB Knot.hopfLink.toSphere) (hf : ∀ i, L.framing i = 0) :
    IsLinkValue (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) NicholsTwo.cUnit
      (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd (1 - s • NicholsTwo.xy) L 1 := by
  obtain ⟨hv, hG, hlam, hne⟩ := nicholsTwo_setting hh hs
  have hinv : Ring.inverse ((1 : NicholsTwo k) - s • NicholsTwo.xy) = 1 + s • NicholsTwo.xy :=
    Ring.inverse_unit (⟨1 - s • NicholsTwo.xy, 1 + s • NicholsTwo.xy,
      by rw [NicholsTwo.one_sub_smul_xy_mul, NicholsTwo.one_add_smul_xy_mul_one_sub],
      NicholsTwo.one_add_smul_xy_mul_one_sub s⟩ : (NicholsTwo k)ˣ)
  have hT : bracket (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) NicholsTwo.cUnit
      (fun j => h • NicholsTwo.rLegFst s j) NicholsTwo.rLegSnd ![true, true] ![1, 1]
      ![[(0, false, 0), (1, true, 2)], [(0, true, 1), (1, false, 1)]] =
        (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) (Ring.inverse (1 - s • NicholsTwo.xy)) *
          (NicholsTwo.coeffXYLin : NicholsTwo k →ₗ[k] k) (1 - s • NicholsTwo.xy) := by
    rw [hinv, bracket, ← (finTwoArrowEquiv (Fin 8)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, word, bead, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_self, zpow_zero, Units.val_one, one_mul,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true, Bool.false_eq_true, if_false,
      antipodePow_zero, antipodePow_one, antipodePow_two, NicholsTwo.coe_cUnit,
      NicholsTwo.coe_cUnit_inv]
    simp only [Fin.sum_univ_eight, NicholsTwo.rLegFst, NicholsTwo.rLegSnd]
    simp
    linear_combination (-(2 * h * s ^ 2) - s ^ 2) * hh
  exact isLinkValue_hopfLink_of_bracket _ _ _ _ _ hv hG hlam hne hT L hL hf

end NicholsTwo

/-! ### Sweedler's Hopf algebra -/

section Sweedler

open Hopf

variable {k : Type*} [Field k]

/-- Non-example. Sweedler's Hopf algebra of dimension `4`, generated by `g` and `x`, with the
triangular R-matrix `R_a` written with the eight pairs of legs `h • rLegFst a j`, `rLegSnd j`,
where `2 h = 1`, is a ribbon Hopf algebra, with ribbon element `1` and balancing element `g`,
and the coordinate along `g x` is a right integral on it.  It is not unimodular: `x + g x` is a
left integral in it and not a right one.  So it is outside the setting, the integral vanishing
at every ribbon element: whatever `λ`, `G` and `v` are, no scalar is a value of any framed
link. -/
theorem not_isLinkValue_sweedler {h : k} (hh : 2 * h = 1) (a : k) :
    IsRibbonElement k (∑ j, (h • Sweedler.rLegFst a j) ⊗ₜ[k] Sweedler.rLegSnd j) 1 ∧
      ((Sweedler.gUnit : (Sweedler k)ˣ) : Sweedler k) =
        balancingElement k (∑ j, (h • Sweedler.rLegFst a j) ⊗ₜ[k] Sweedler.rLegSnd j) 1 ∧
      IsRightIntegralOn k (Sweedler.coeffGXLin : Sweedler k →ₗ[k] k) ∧
      ¬ IsUnimodular k (Sweedler k) ∧
      ∀ (lam : Sweedler k →ₗ[k] k) (G : (Sweedler k)ˣ) (v : Sweedler k) (n : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : k),
        ¬ IsLinkValue lam G (fun j => h • Sweedler.rLegFst a j) Sweedler.rLegSnd v L z := by
  have h2 : (2 : k) ≠ 0 := fun h0 => by simp [h0] at hh
  have hgg : (Sweedler.g : Sweedler k) * Sweedler.g = 1 := by ext <;> simp
  have hU : ¬ IsUnimodular k (Sweedler k) := fun hU => Sweedler.x_add_gx_mul_g_ne h2
    ((hU _).1 Sweedler.mul_x_add_gx Sweedler.g)
  refine ⟨?_, ?_, Sweedler.lid_rTensor_coeffGXLin_comul, hU, fun lam G v n L z hz =>
    hU (hz.isUnimodular_of_antipode_pow_four fun y => ?_)⟩
  · rw [← Sweedler.rMatrix_eq_sum]
    exact isRibbonElement_one_iff.mpr (Sweedler.isTriangular_rMatrix hh a)
  · rw [← Sweedler.rMatrix_eq_sum, balancingElement_one, Sweedler.drinfeldElement_rMatrix hh a]
    rfl
  · rw [Sweedler.antipode_antipode, Sweedler.antipode_antipode]
    simp only [mul_assoc, hgg, mul_one]
    rw [← mul_assoc, hgg, one_mul]

end Sweedler

/-! ## Values of manifolds -/

section Manifold

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]
  (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H) (v : H)

/-- The unknot of the 3-sphere with framing `1` or `-1` is a surgery presentation of the
3-sphere. -/
theorem isSurgery_unknot_toSphere {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Kirby.IsSurgery
      (⟨Knot.unknot.toSphere, fun _ => ε⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  exact Kirby.isSurgery_greatCircle hε

section Setting

variable [Module.Finite k H] (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
  (hG : (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
  (hlam : Hopf.IsRightIntegralOn k lam) (hne : lam v * lam (Ring.inverse v) ≠ 0)

include hv hG hlam hne

/-- Value. The 3-sphere with its standard orientation has the value `1`: it is the result of
surgery on the framed link without components. -/
theorem isValue_sphere :
    IsValue lam G s t v (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      1 :=
  ⟨0, ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun i => i.elim0⟩, Kirby.isSurgery_sphere_of_fin_zero _,
    (isLinkValue_empty_iff lam G s t v hv hG hlam hne _ 1).2 rfl⟩

/-- Value. The 3-sphere is also presented by the unknot with framing `1` and by the unknot with
framing `-1`; both presentations give the value `1` again, as the first Kirby move demands:
the scalar `λ(v)` of the first is divided by `λ(v)` for the positive eigenvalue of its linking
matrix, the scalar `λ(v⁻¹)` of the second by `λ(v⁻¹)` for the negative one. -/
theorem isValue_sphere_of_unknot :
    (∃ L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      L.framing 0 = 1 ∧
      Kirby.IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      IsLinkValue lam G s t v L 1) ∧
    ∃ L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      L.framing 0 = -1 ∧
      Kirby.IsSurgery L (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      IsLinkValue lam G s t v L 1 :=
  ⟨⟨_, rfl, isSurgery_unknot_toSphere (Or.inl rfl),
    isLinkValue_unknot_one lam G s t v hv hG hlam hne _ (Knot.Link.IsotopicB.refl _) rfl⟩,
    ⟨_, rfl, isSurgery_unknot_toSphere (Or.inr rfl),
    isLinkValue_unknot_neg_one lam G s t v hv hG hlam hne _ (Knot.Link.IsotopicB.refl _) rfl⟩⟩

/-- Value, with a linking matrix that has an eigenvalue. Every oriented manifold obtained by
surgery on the unknot with framing `1` or `-1` has the value `1`: the linking matrix is `(1)` or
`(-1)`, the bead sum of the curl is `λ(v)` or `λ(v⁻¹)`, and the factor `λ(v)⁻¹` for the positive
eigenvalue, or `λ(v⁻¹)⁻¹` for the negative one, cancels it. -/
theorem isValue_of_isSurgery_unknot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hM : Kirby.IsSurgery
      (⟨Knot.unknot.toSphere, fun _ => ε⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsValue lam G s t v M o 1 := by
  rcases hε with rfl | rfl
  · exact ⟨1, _, hM,
      isLinkValue_unknot_one lam G s t v hv hG hlam hne _ (Knot.Link.IsotopicB.refl _) rfl⟩
  · exact ⟨1, _, hM,
      isLinkValue_unknot_neg_one lam G s t v hv hG hlam hne _ (Knot.Link.IsotopicB.refl _) rfl⟩

/-- Value. The product `S¹ × S²` of the circle and the 2-sphere, presented by the unknot with
framing `0`, has the value `λ(1)`. -/
theorem isValue_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsValue lam G s t v (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o (lam 1) := by
  refine ⟨1, ⟨Knot.unknot.toSphere, fun _ => 0⟩, ?_,
    isLinkValue_unknot_zero lam G s t v hv hG hlam hne _ (Knot.Link.IsotopicB.refl _) rfl⟩
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  exact Kirby.isSurgery_greatCircle_zero o

end Setting

/-- Example. For the ground field with `R = 1 ⊗ 1`, `v = 1`, `G = 1` and the integral `c · id`,
`c ≠ 0`, the 3-sphere has the value `1`. -/
theorem isValue_sphere_field {k : Type*} [Field k] {c : k} (hc : c ≠ 0) :
    IsValue (c • (LinearMap.id : k →ₗ[k] k)) 1 (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 :=
  isValue_sphere (c • (LinearMap.id : k →ₗ[k] k)) 1 (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1
    (isRibbonElement_field k) (by rw [balancingElement_field]; rfl)
    (isRightIntegralOn_smul_id k c) (by simp [hc])

/-- Value, for a Hopf algebra that is not semisimple.  With the data of Nichols' Hopf algebra
`E(2)`, the R-matrix `R_s`, `s ≠ 0`, the ribbon element `1 - s xy`, the balancing element `c`
and the integral that reads the coordinate along `xy`, the 3-sphere has the value `1`, and the
product `S¹ × S²` of the circle and the 2-sphere has the value `λ(1) = 0`: the invariant of
Hennings vanishes on it, as it does for every Hopf algebra that is not semisimple. -/
theorem isValue_nicholsTwo {k : Type*} [Field k] {h s : k} (hh : 2 * h = 1) (hs : s ≠ 0)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsValue (Hopf.NicholsTwo.coeffXYLin : Hopf.NicholsTwo k →ₗ[k] k) Hopf.NicholsTwo.cUnit
        (fun j => h • Hopf.NicholsTwo.rLegFst s j) Hopf.NicholsTwo.rLegSnd
        (1 - s • Hopf.NicholsTwo.xy)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 ∧
      IsValue (Hopf.NicholsTwo.coeffXYLin : Hopf.NicholsTwo k →ₗ[k] k) Hopf.NicholsTwo.cUnit
        (fun j => h • Hopf.NicholsTwo.rLegFst s j) Hopf.NicholsTwo.rLegSnd
        (1 - s • Hopf.NicholsTwo.xy)
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o 0 := by
  obtain ⟨hv, hG, hlam, hne⟩ := nicholsTwo_setting hh hs
  refine ⟨isValue_sphere _ _ _ _ _ hv hG hlam hne, ?_⟩
  simpa using isValue_circle_prod_sphere
    (Hopf.NicholsTwo.coeffXYLin : Hopf.NicholsTwo k →ₗ[k] k) Hopf.NicholsTwo.cUnit
    (fun j => h • Hopf.NicholsTwo.rLegFst s j) Hopf.NicholsTwo.rLegSnd
    (1 - s • Hopf.NicholsTwo.xy) hv hG hlam hne o

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Property. The values are carried along orientation-preserving diffeomorphisms. -/
theorem IsValue.of_diffeomorphic {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H'' : Type*} [TopologicalSpace H''] {I' : ModelWithCorners ℝ E' H''} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H'' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} {z : k} (h : IsValue lam G s t v M o z)
    (hd : o.Diffeomorphic o') : IsValue lam G s t v M' o' z := by
  obtain ⟨n, L, hL, hz⟩ := h
  exact ⟨n, L, hL.of_diffeomorphic hd, hz⟩

/-- Uniqueness. For the ground field with `R = 1 ⊗ 1`, `v = 1`, `G = 1` and the integral `id`,
every value of every oriented manifold is `1`: this invariant is trivial, and no other scalar
is a value. -/
theorem IsValue.eq_one_of_field {z : k}
    (h : IsValue (LinearMap.id : k →ₗ[k] k) 1 (fun _ : Fin 1 => (1 : k)) (fun _ => 1) 1 M o z) :
    z = 1 := by
  obtain ⟨n, L, -, ⟨-, -, -, ⟨K, D, b, m, pos, W, code, -, -, -, -, rfl⟩, -⟩⟩ := h
  rw [bracket_one]
  simp

variable {lam G s t v}

/-- Property. A manifold that has a value of the Hennings invariant is compact. -/
theorem IsValue.compactSpace {z : k} (h : IsValue lam G s t v M o z) : CompactSpace M := by
  obtain ⟨n, L, hL, -⟩ := h
  exact hL.compactSpace

/-- Property. A manifold that has a value of the Hennings invariant is connected. -/
theorem IsValue.connectedSpace {z : k} (h : IsValue lam G s t v M o z) : ConnectedSpace M := by
  obtain ⟨n, L, hL, -⟩ := h
  exact hL.connectedSpace

/-- Property. A manifold that has a value of the Hennings invariant has dimension `3`. -/
theorem IsValue.finrank_eq {z : k} (h : IsValue lam G s t v M o z) : Module.finrank ℝ E = 3 := by
  obtain ⟨n, L, hL, -⟩ := h
  exact hL.finrank_eq

/-- Non-example. Over Sweedler's Hopf algebra of dimension `4` with the R-matrix `R_a`, which
is a ribbon Hopf algebra and is not unimodular, no manifold has a value, whatever `λ`, `G` and
`v` are. -/
theorem not_isValue_sweedler {h : k} (hh : 2 * h = 1) (a : k)
    (lam : Hopf.Sweedler k →ₗ[k] k) (G : (Hopf.Sweedler k)ˣ) (v : Hopf.Sweedler k) (z : k) :
    ¬ IsValue lam G (fun j => h • Hopf.Sweedler.rLegFst a j) Hopf.Sweedler.rLegSnd v M o z :=
  fun ⟨n, L, _, hz⟩ => (not_isLinkValue_sweedler hh a).2.2.2.2 lam G v n L z hz

variable (lam G s t v)

/-- Non-example. The space `ℝ³`, which is not compact, has no value: it is not the result of
surgery on a framed link. -/
theorem not_isValue_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (z : k) :
    ¬ IsValue lam G s t v (EuclideanSpace ℝ (Fin 3)) o z := fun h =>
  not_compactSpace_iff.2 inferInstance h.compactSpace

/-- Non-example. The 2-sphere has no value: the invariant is one of 3-manifolds. -/
theorem not_isValue_sphere_two
    (o : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (z : k) :
    ¬ IsValue lam G s t v (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o z := fun h => by
  have h3 := h.finrank_eq
  rw [finrank_euclideanSpace_fin] at h3
  omega

end Manifold

/-! ### The orientation of the manifold -/

section Orientation

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]
  {lam : H →ₗ[k] k} {G : Hˣ} {s t : ι → H} {v : H}

/-- Property. The orientation is read: a value of the lens space `L(4, 1)` with its orientation
is the value of a framed link on which surgery gives the lens space with this
orientation and does not give it with the opposite one. -/
theorem IsValue.exists_isSurgery_and_not_isSurgery_neg_lens {z : k}
    (h : IsValue lam G s t v (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) z) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
          (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
        ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
          (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
        IsLinkValue lam G s t v L z := by
  obtain ⟨n, L, hL, hz⟩ := h
  refine ⟨n, L, hL, fun hL' => ?_, hz⟩
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ :=
    Kirby.SurgerySanity.exists_homeomorph_preservesAt_neg _ _ _ hL hL'
  exact Kirby.SurgerySanity.not_preservesAt_neg_lens e x
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hor x hx)

/-- Value. A value of the unknot with framing `-4` is a value of the lens space
`L(4, 1)` with its orientation. -/
theorem IsLinkValue.isValue_lens {z : k}
    (h : IsLinkValue lam G s t v
      (⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) z) :
    IsValue lam G s t v (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) z :=
  ⟨1, _, Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens, h⟩

/-- Value. A value of the unknot with framing `4` is a value of the lens space
`L(4, 1)` with the opposite orientation. -/
theorem IsLinkValue.isValue_lens_neg {z : k}
    (h : IsLinkValue lam G s t v
      (⟨Knot.SphereTube.greatCircle, fun _ => 4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) z) :
    IsValue lam G s t v (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) z :=
  ⟨1, _, Kirby.SurgerySanity.isSurgery_greatCircle_four_lens_neg, h⟩

end Orientation

end Hennings
