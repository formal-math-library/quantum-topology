/-
Tests for the lasagna algebras of `gl₂` Khovanov–Rozansky homology.
-/
import Canon.BarNatan.GradedHomology.Sanity
import Canon.BarNatan.Movie.Sanity
import Canon.ClarkMorrisonWalker.Presentation.Sanity
import Canon.FoamCategories.Lasagna.LasagnaAlgebra.Sanity
import Canon.Lasagna.HomologyClass
import Canon.Lasagna.KhovanovTheory
import Canon.Lasagna.KhovanovTheory.Witnesses.FrobeniusReading
import Canon.Lemmas.BarNatan.CrossinglessOver
import Canon.Lemmas.Lasagna.DiagramRenamed
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.FoamReading
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Lasagna.ZeroTheory
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapDegree
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelDiagrams
import Canon.Models.LasagnaBall.Radial
import Canon.Models.StatementNotions.DotSlide.Cut
import Canon.Models.StatementNotions.DotSlide.DiscFill
import Canon.Models.StatementNotions.Neck.Relation
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Tests for `Lasagna.khRTwoPart`, `Lasagna.IsVerticalMirror` and `Lasagna.Theory.IsKhRTwo`

* `KhR₂` of the empty link is the integers in bidegree `(0, 0)`, of the unframed unknot in
  `(0, ±1)`, and the negative Hopf link, the mirror image of the positive one, of writhe `-2`,
  has the extreme groups `(2, -4)` and `(0, 2)`; over a flat ring coefficients are extended.
* Every link with regular vertical projection has its mirror image with vertical framing, and a
  circle at height `1` gives a link at height `-1`.
* The shell over the reversed cap, a split diagram of two circles, a sphere with a dot and a flat
  disc with two dots exist: the clauses on diagrams have surfaces to speak of.  A dot raises the
  quantum degree by two.  Split diagrams keep clear of the hyperplane between their two halves.
* In a theory of `gl₂` Khovanov–Rozansky homology, over any ring, the unknot is free of rank one in
  the bidegrees `(0, ±1)` and zero in the others, so neither the theory whose modules all vanish nor
  the one with modules of rank one everywhere is any.  The flat disc is the unit, a sphere without
  dots is zero, with one dot it is the empty surface, and two dots are zero.  Over a field of
  characteristic zero a tube is the sum of two discs with a dot on either.
* Over the field with two elements a graded lasagna algebra exists in which the unknot has the
  Frobenius algebra of dual numbers and the empty surface is not zero.
* Over a field the products of classes of two links span the homology of their split union, and a
  product vanishes only if a factor does.
* Two such theories agree on the links of diagrams, and by the same isomorphisms, up to signs, on
  the shells of presented cobordisms.
* Every link with regular vertical projection has a product cobordism in a shell that is not
  mirrored.  The algebra of `gl₂` foam homology has the isomorphisms with the homology of foams; by
  them the unknot framed `1` has one line in each of the bidegrees `(0, -2)` and `(0, 0)`, and two
  theories agree, with no sign left free, on the shells of cobordisms with a movie of foams.
-/

noncomputable section

namespace Lasagna

namespace KhovanovTheorySanity

open scoped Manifold ContDiff DirectSum TensorProduct
open Metric BarNatan

open BarNatan.KhovanovHomologySanity (unlink)

variable (so : StateOrders)

/-- `KhR₂` of the empty link: the integers in bidegree `(0, 0)`. -/
theorem khRTwoPart_empty :
    Nonempty (khRTwoPart so (unlink 0) (0, 0) ≃ₗ[ℤ] ℤ) ∧
      ∀ p, p ≠ (0, 0) → khRTwoPart so (unlink 0) p = ⊥ := by
  obtain ⟨-, h, h'⟩ := GradedHomologySanity.khovanovHomologyPart_empty Fin.instLinearOrder
    (so (unlink 0))
  have e : ∀ p : ℤ × ℤ, khRTwoPart so (unlink 0) p = khovanovHomologyPart (unlink 0)
      Fin.instLinearOrder (so (unlink 0)) p.1 (-p.2) := fun p => by
    unfold khRTwoPart
    congr 1
    rw [show (unlink _).numNegative = 0 from rfl, show (unlink _).numPositive = 0 from rfl]
    simp
  refine ⟨?_, fun p hp => ?_⟩
  · rw [e]; simpa using h
  · rw [e]
    refine h' _ _ fun h => hp ?_
    simp [Prod.ext_iff] at h ⊢
    exact h

/-- `KhR₂` of the unframed unknot: rank one in the bidegrees `(0, 1)` and `(0, -1)`. -/
theorem khRTwoPart_circle :
    Nonempty (khRTwoPart so (unlink 1) (0, 1) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khRTwoPart so (unlink 1) (0, -1) ≃ₗ[ℤ] ℤ) ∧
      ∀ p, p ≠ (0, 1) → p ≠ (0, -1) → khRTwoPart so (unlink 1) p = ⊥ := by
  obtain ⟨h₁, h₂, h'⟩ := GradedHomologySanity.khovanovHomologyPart_circle Fin.instLinearOrder
    (so (unlink 1))
  have e : ∀ p : ℤ × ℤ, khRTwoPart so (unlink 1) p = khovanovHomologyPart (unlink 1)
      Fin.instLinearOrder (so (unlink 1)) p.1 (-p.2) := fun p => by
    unfold khRTwoPart
    congr 1
    rw [show (unlink _).numNegative = 0 from rfl, show (unlink _).numPositive = 0 from rfl]
    simp
  refine ⟨?_, ?_, fun p hp hp' => ?_⟩
  · rw [e]; simpa using h₂
  · rw [e]; simpa using h₁
  · rw [e]
    refine h' _ _ (fun h => hp' ?_) fun h => hp ?_
    all_goals
      simp [Prod.ext_iff] at h ⊢
      omega

/-- `KhR₂` of the negative Hopf link with blackboard framing, given by the diagram of the positive
one: writhe `-2`, the top group in bidegree `(2, -4)`, the bottom one in `(0, 2)`, and nothing
beyond them. -/
theorem khRTwoPart_hopfLink :
    khRTwoPart so (hopfLink true) (2, -4) ≠ ⊥ ∧ khRTwoPart so (hopfLink true) (0, 2) ≠ ⊥ ∧
      (∀ q < -4, khRTwoPart so (hopfLink true) (2, q) = ⊥) ∧
      ∀ q > 2, khRTwoPart so (hopfLink true) (0, q) = ⊥ := by
  obtain ⟨t, t'⟩ := GradedHomologySanity.khovanovHomologyPart_hopfLink_true_top
    Fin.instLinearOrder (so (hopfLink true))
  obtain ⟨b, b'⟩ := GradedHomologySanity.khovanovHomologyPart_hopfLink_true_bottom
    Fin.instLinearOrder (so (hopfLink true))
  have e : ∀ h q : ℤ, khRTwoPart so (hopfLink true) (h, q) = khovanovHomologyPart (hopfLink true)
      Fin.instLinearOrder (so (hopfLink true)) h (2 - q) := fun h q => by
    unfold khRTwoPart
    congr 1
    rw [hopfLink_numPositive.1, hopfLink_numPositive.2.1]
    push_cast
    ring
  refine ⟨?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [e]; exact t
  · rw [e]; exact b
  · rw [e]; exact t' _ (by omega)
  · rw [e]; exact b' _ (by omega)

/-- Over a flat ring, so over the integers and over a field of characteristic zero, the module of a
diagram and a bidegree is the integral group with coefficients extended. -/
theorem nonempty_khRTwoPartOver_equiv (k : Type) [CommRing k] [Module.Flat ℤ k]
    (D : OrientedTangleDiagram []) (p : ℤ × ℤ) :
    Nonempty ((khRTwoPart so D p).baseChange k ≃ₗ[k] khRTwoPartOver k so D p) :=
  ⟨khRTwoPartBaseChange k so D p⟩

/-- The integral group and the module over the integers vanish together. -/
theorem khRTwoPartOver_eq_bot_iff (D : OrientedTangleDiagram []) (p : ℤ × ℤ) :
    khRTwoPartOver ℤ so D p = ⊥ ↔ khRTwoPart so D p = ⊥ := by
  let e := khRTwoPartBaseChange ℤ so D p
  refine ⟨fun h => (Submodule.eq_bot_iff _).2 fun x hx => ?_,
    fun h => (Submodule.eq_bot_iff _).2 fun y hy => ?_⟩
  · have h0 : e ⟨(1 : ℤ) ⊗ₜ[ℤ] x, Submodule.tmul_mem_baseChange_of_mem 1 hx⟩ = 0 :=
      Subtype.ext ((Submodule.mem_bot ℤ).1 (h.le (Subtype.prop _)))
    have h1 := congrArg (TensorProduct.lid ℤ _) (congrArg Subtype.val (e.map_eq_zero_iff.1 h0))
    simpa using h1
  · have hb : (khRTwoPart so D p).baseChange ℤ = ⊥ := by rw [h, Submodule.baseChange_bot]
    exact congrArg Subtype.val (e.symm.map_eq_zero_iff.1
      (Subtype.ext ((Submodule.mem_bot ℤ).1 (hb.le (e.symm ⟨y, hy⟩).2))))

/-- The values of the negative Hopf link over the integers, read off `khRTwoPartOver`. -/
theorem khRTwoPartOver_hopfLink :
    khRTwoPartOver ℤ so (hopfLink true) (2, -4) ≠ ⊥ ∧
      khRTwoPartOver ℤ so (hopfLink true) (0, 2) ≠ ⊥ ∧
      (∀ q < -4, khRTwoPartOver ℤ so (hopfLink true) (2, q) = ⊥) ∧
      ∀ q > 2, khRTwoPartOver ℤ so (hopfLink true) (0, q) = ⊥ := by
  have h (p : ℤ × ℤ) := khRTwoPartOver_eq_bot_iff so (hopfLink true) p
  obtain ⟨h₁, h₂, h₃, h₄⟩ := khRTwoPart_hopfLink so
  exact ⟨fun e => h₁ ((h _).1 e), fun e => h₂ ((h _).1 e), fun q hq => (h _).2 (h₃ q hq),
    fun q hq => (h _).2 (h₄ q hq)⟩

section mirror

/-- The field of a vertical framing along a curve, as vectors of the sphere. -/
def verticalField (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨c t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩

theorem contMDiff_verticalField {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (verticalField c) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ fun t =>
      (⟨c t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
    fun t => Bundle.contMDiffAt_totalSpace.2
      ⟨hc.contMDiff t, by simpa using contMDiffAt_const⟩
  exact (Knot.contMDiff_stereoInv.contMDiff_tangentMap le_rfl).comp h

/-- A link whose vertical projection is regular has a mirror image with vertical framing. -/
theorem exists_isVerticalMirror {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, deriv (L i) t 0 ≠ 0 ∨ deriv (L i) t 1 ≠ 0) :
    ∃ K, IsVerticalMirror K L := by
  have hc : ∀ i, ContDiff ℝ ∞ (L.mirror i) := fun i => L.mirror.contDiff i
  refine ⟨{ tangents := _, framing := _, exists_parametrization' :=
    ⟨n, L.mirror.toSphere, fun i t => verticalField (L.mirror i) t,
      fun i => contMDiff_verticalField (hc i),
      fun i t => congrArg (fun x => tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
        (⟨x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ :
          TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) (L.mirror.periodic' i t),
      fun i t => rfl, fun i t a h => ?_, rfl, rfl⟩ }, rfl, rfl⟩
  have hd : deriv (L.mirror i) t = Knot.mirrorMap (deriv (L i) t) :=
    ((Knot.mirrorMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt
      |>.comp_hasDerivAt t ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.mirror.toSphere i) t (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L.mirror i t) (deriv (L.mirror i) t) := by
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.stereoInv ∘ L.mirror i) t (1 : ℝ) = _
    rw [mfderiv_comp t (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      ((hc i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  have hv := (Bundle.TotalSpace.mk.injEq ..).mp h
  replace hv := eq_of_heq hv.2
  change mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L.mirror i t) (EuclideanSpace.single 2 1) = _ at hv
  replace hv := Knot.mfderiv_stereoInv_injective (L.mirror i t)
    (hv.trans ((congrArg (a • ·) hm).trans (map_smul _ a _).symm))
  replace hv : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = a • Knot.mirrorMap (deriv (L i) t) :=
    hv.trans (congrArg (a • ·) hd)
  rw [Knot.mirrorMap_apply] at hv
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hv
  simp at h0 h1 h2
  rcases hL i t with h | h
  · rcases h0 with h0 | h0 <;> simp_all
  · rcases h1 with h1 | h1 <;> simp_all

/-- The link of a frame of a diagram has a mirror image with vertical framing. -/
theorem exists_isVerticalMirror_frame {X : Σ P : _root_.Diagram.PD, P.Orientation}
    (F : Knot.Frame X) : ∃ K, IsVerticalMirror K F.link := by
  refine exists_isVerticalMirror F.link fun i t => ?_
  by_contra h
  push Not at h
  refine F.diagram.deriv_ne_zero i t ?_
  have e : (F.diagram i : ℝ → EuclideanSpace ℝ (Fin 2)) = fun s => !₂[F.link i s 0, F.link i s 1] :=
    funext fun s => (F.isProjectionOf.1 i s).trans rfl
  have hd := (F.link.contDiff i).differentiable (by simp) t
  rw [e]
  ext j
  have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    (((F.diagram.contDiff i).differentiable (by simp) t).hasDerivAt)).deriv
  simp only [e] at hj
  fin_cases j <;> simp [Function.comp_def] at hj ⊢ <;> rw [← hj]
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).deriv.trans h.1
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).deriv.trans h.2

/-- The circle at height `1`. -/
def highCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos t, Real.sin t, 1]

theorem contDiff_highCurve : ContDiff ℝ ∞ highCurve := by
  unfold highCurve
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem deriv_highCurve (t : ℝ) :
    deriv highCurve t 0 = -Real.sin t ∧ deriv highCurve t 1 = Real.cos t := by
  have h := contDiff_highCurve.differentiable (by simp) t
  constructor
  · refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      h.hasDerivAt).deriv).symm.trans ?_
    simp [highCurve, Function.comp_def]
  · refine (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      h.hasDerivAt).deriv).symm.trans ?_
    simp [highCurve, Function.comp_def]

theorem highCurve_injective {s t : ℝ} (h : highCurve s = highCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hc : Real.cos s = Real.cos t := by
    simpa [highCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have hs : Real.sin s = Real.sin t := by
    simpa [highCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by linarith⟩

/-- The round circle at height `1`, as a link. -/
def highCircle : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => highCurve) (fun _ => contDiff_highCurve)
    (fun _ t => by simp [highCurve])
    (fun _ t h => by
      obtain ⟨h0, h1⟩ := deriv_highCurve t
      rw [h] at h0 h1
      simp at h0 h1
      have := Real.sin_sq_add_cos_sq t
      rw [h0, ← h1] at this
      norm_num at this)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, highCurve_injective h⟩)

/-- The vertical mirror of a link at height `1` exists and lies below the equatorial plane, and
its framing is vertical. -/
theorem isVerticalMirror_height_one :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, (∀ t, L 0 t 2 = 1) ∧
      ∃ K, IsVerticalMirror K L ∧ K.carrier.Nonempty ∧
        (∀ p ∈ K.carrier, (p : EuclideanSpace ℝ (Fin 4)) 2 < 0) ∧
        ∀ t, tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
          ⟨L.mirror 0 t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ ∈ K.framing := by
  obtain ⟨K, hK⟩ := exists_isVerticalMirror highCircle fun i t => by
    obtain ⟨h0, h1⟩ := deriv_highCurve t
    show deriv highCurve t 0 ≠ 0 ∨ deriv highCurve t 1 ≠ 0
    rw [h0, h1]
    by_contra h
    push Not at h
    have := Real.sin_sq_add_cos_sq t
    simp [neg_eq_zero.1 h.1, h.2] at this
  refine ⟨highCircle, fun t => show highCurve t 2 = 1 by simp [highCurve], K, hK, ?_,
    fun p hp => ?_, fun t => ?_⟩
  · refine ⟨highCircle.mirror.toSphere 0 0, ?_⟩
    refine ⟨⟨_, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (highCircle.mirror.toSphere 0) 0 (1 : ℝ)⟩, ?_,
      rfl⟩
    rw [hK.1]
    exact ⟨0, 0, 1, one_pos, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := hp
    rw [hK.1] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    show (Knot.stereoInv (Knot.mirrorMap (highCurve t)) : EuclideanSpace ℝ (Fin 4)) 2 < 0
    rw [Knot.stereoInv_apply, Knot.mirrorMap_apply]
    simp [highCurve]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · rw [hK.2]
    exact ⟨0, t, rfl⟩

/-- The vertical mirror of the unit circle is directed along the mirrored circle. -/
theorem isVerticalMirror_unknot_direction :
    ∃ K, IsVerticalMirror K Knot.unknot ∧
      ∀ t, (⟨Knot.unknot.mirror.toSphere 0 t,
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot.mirror.toSphere 0) t (1 : ℝ)⟩ :
            TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ K.tangents := by
  obtain ⟨K, hK⟩ := exists_isVerticalMirror Knot.unknot fun i t => by
    show deriv Knot.unknotCurve t 0 ≠ 0 ∨ deriv Knot.unknotCurve t 1 ≠ 0
    rw [(Knot.hasDerivAt_unknotCurve t).deriv]
    by_contra h
    push Not at h
    have := Real.sin_sq_add_cos_sq t
    simp at h
    simp [h.1, h.2] at this
  refine ⟨K, hK, fun t => ?_⟩
  rw [hK.1]
  exact ⟨0, t, 1, one_pos, by rw [one_smul]⟩

end mirror

section shapes

/-- The shell runs from radius `1/2` at height `0` to the unit sphere at height `1`, and mirrors:
the point one unit above the origin goes below the equatorial plane. -/
theorem shellPoint_values :
    (∀ x, ‖shellPoint (x, 0)‖ = 1 / 2 ∧ ‖shellPoint (x, 1)‖ = 1) ∧
      shellPoint (!₂[0, 0, 1], 1) 2 = -1 := by
  have h : ∀ x, ‖(Knot.stereoInv (Knot.mirrorMap x) : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    fun x => mem_sphere_zero_iff_norm.1 (Knot.stereoInv (Knot.mirrorMap x)).2
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · simp [shellPoint, norm_smul, h]
  · norm_num [shellPoint, norm_smul, h]
  · simp only [shellPoint, Knot.stereoInv_apply, Knot.mirrorMap_apply, Knot.norm_sq_eq_sum_three]
    norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The centres are `(±1/2, 0, 0, 0)`, and each hemisphere is on the side of its centre. -/
theorem splitCentre_values :
    splitCentre true = !₂[1 / 2, 0, 0, 0] ∧ splitCentre false = !₂[-(1 / 2), 0, 0, 0] ∧
      InSplitHemisphere true !₂[1, 0, 0, 0] ∧ InSplitHemisphere false !₂[-1, 0, 0, 0] ∧
      ¬ InSplitHemisphere true !₂[-1, 0, 0, 0] ∧ ¬ InSplitHemisphere false !₂[1, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [splitCentre]
  · ext i; fin_cases i <;> simp [splitCentre]
  all_goals simp [InSplitHemisphere, splitCentre, EuclideanSpace.inner_single_left]

/-- The segment on the side of the first axis runs from the inner sphere at `3/4` to the outer one
at `1`, and no further in either direction. -/
theorem splitRay_values :
    !₂[3 / 4, 0, 0, 0] ∈ splitRay true !₂[1, 0, 0, 0] ∧
      !₂[1, 0, 0, 0] ∈ splitRay true !₂[1, 0, 0, 0] ∧
      !₂[1 / 2, 0, 0, 0] ∉ splitRay true !₂[1, 0, 0, 0] ∧
      !₂[2, 0, 0, 0] ∉ splitRay true !₂[1, 0, 0, 0] := by
  have hn : ∀ a : ℝ, ‖(!₂[a, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = |a| := fun a => by
    rw [show (!₂[a, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 a by
      ext i; fin_cases i <;> simp, PiLp.norm_single, Real.norm_eq_abs]
  refine ⟨⟨by rw [hn]; norm_num, 1 / 4, le_rfl, ?_⟩, ⟨by rw [hn]; norm_num, 1 / 2, by norm_num, ?_⟩,
    ?_, fun h => ?_⟩
  · ext i; fin_cases i <;> norm_num [splitCentre]
  · ext i; fin_cases i <;> norm_num [splitCentre]
  · rintro ⟨-, t, ht, h⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    simp [splitCentre] at h0
    linarith
  · have := h.1
    rw [hn] at this
    norm_num at this

/-- The cobordism without points between empty links. -/
def emptyCobordism : Knot.LinkCobordism
    (Knot.Link.ofContDiff (F := EuclideanSpace ℝ (Fin 3)) (n := 0) Fin.elim0 (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0)
    (Knot.Link.ofContDiff (F := EuclideanSpace ℝ (Fin 3)) (n := 0) Fin.elim0 (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0) where
  carrier := ∅
  coframe _ := (0, 0)
  exists_chart' _ h := h.elim
  isCompact' := by simp
  bottom' := ⟨1, one_pos, fun _ _ => ⟨fun _ => by simp [Knot.Link.carrier], fun i => i.elim0⟩⟩
  top' := ⟨1, one_pos, fun _ _ => ⟨fun _ => by simp [Knot.Link.carrier], fun i => i.elim0⟩⟩

/-- A diagram without surface whose balls are given. -/
def ballsDiagram {ι : Type} [Finite ι] (b : ι → Ball (Manifold.Orientation.euclidean 4))
    (hb : Pairwise fun i j => Disjoint (b i).image (b j).image)
    (hs : ∀ i, (b i).image ⊆ Metric.ball 0 1) :
    Diagram (fun _ : ι => SphereLink.empty) SphereLink.empty where
  ball := b
  surface := Surface.empty
  disjoint' := hb
  inter_image' i := by simp [Surface.empty]
  crosses' i := ⟨by simp [Surface.empty], fun v hv => hv.elim,
    by simp [OrientedFramedLink.empty]⟩
  image_subset' := hs
  carrier_subset' := Set.empty_subset _
  crosses_standard' := ⟨by simp [Surface.empty], fun v hv => hv.elim,
    by simp [OrientedFramedLink.empty]⟩
  boundary_eq' := by simp [Surface.empty]

theorem image_affine_subset (c : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr : 0 < r)
    (h : ‖c‖ + r < 1) : (Ball.affine c r hr).image ⊆ Metric.ball 0 1 := by
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have := mem_closedBall_zero_iff.1 hp
  nlinarith

/-- The empty shell: the empty cobordism in the shell outside the ball of radius `1/2`. -/
theorem exists_isShellOf :
    ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (S : Knot.LinkCobordism L L)
      (E : Diagram (fun _ : Unit => SphereLink.empty) SphereLink.empty),
      E.IsShellOf S ∧ (E.ball ()).toFun !₂[1, 0, 0, 0] = !₂[1 / 2, 0, 0, 0] := by
  refine ⟨_, emptyCobordism, ballsDiagram (fun _ => Ball.affine 0 (1 / 2) (by norm_num))
    (fun i j h => (h rfl).elim) (fun _ => image_affine_subset 0 _ (by norm_num)),
    ⟨fun p _ => zero_add _, by simp [ballsDiagram, Surface.empty, emptyCobordism,
      Knot.LinkCobordism.surface]⟩, ?_⟩
  ext i
  fin_cases i <;> simp [ballsDiagram, Ball.affine]

/-- The split diagram of two empty links. -/
theorem exists_isSplit : ∃ E : Diagram (fun _ : Bool => SphereLink.empty) SphereLink.empty,
    E.IsSplit ∧ (E.ball true).toFun !₂[1, 0, 0, 0] = !₂[3 / 4, 0, 0, 0] := by
  have hn : ∀ b, ‖splitCentre b‖ = 1 / 2 := fun b => by cases b <;> simp [splitCentre]
  refine ⟨ballsDiagram (fun b => Ball.affine (splitCentre b) (1 / 4) (by norm_num)) ?_
    (fun b => image_affine_subset _ _ (by rw [hn]; norm_num)),
    ⟨fun b p _ => rfl, fun b p hp => by simp at hp, by simp [ballsDiagram, Surface.empty]⟩, ?_⟩
  · intro a b hab
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have hp' := abs_le.1 ((PiLp.norm_apply_le p 0).trans (mem_closedBall_zero_iff.1 hp))
    have hq' := abs_le.1 ((PiLp.norm_apply_le q 0).trans (mem_closedBall_zero_iff.1 hq))
    cases a <;> cases b <;> simp [splitCentre, Ball.affine] at h0 hab ⊢ <;> linarith
  · ext i
    fin_cases i <;> norm_num [ballsDiagram, Ball.affine, splitCentre]

/-- A split diagram keeps clear of the middle: its balls lie outside the slab `|x₀| < 1/4`, its
surface and the output link outside the slab `|x₀| ≤ 1/2` between the two centres. -/
theorem lt_abs_of_isSplit {L : Bool → SphereLink} {T : SphereLink} {E : Diagram L T}
    (hE : E.IsSplit) :
    (∀ b, ∀ x ∈ (E.ball b).image, 1 / 4 ≤ |x 0|) ∧ (∀ x ∈ E.surface.carrier, 1 / 2 < |x 0|) ∧
      ∀ p ∈ T.carrier, 1 / 2 < |(p : EuclideanSpace ℝ (Fin 4)) 0| := by
  obtain ⟨hb, hL, hS⟩ := hE
  have hs : ∀ x ∈ E.surface.carrier, 1 / 2 < |x 0| := fun x hx => by
    rw [hS] at hx
    obtain ⟨b, p, hp, -, t, ht, rfl⟩ := hx
    have h := hL b p hp
    cases b <;> simp [InSplitHemisphere, splitCentre, EuclideanSpace.inner_single_left] at h ⊢
    · rw [abs_of_neg] <;> nlinarith
    · rw [abs_of_pos] <;> nlinarith
  refine ⟨fun b x hx => ?_, hs, fun p hp => hs _ (E.crosses_standard'.1.ge ⟨p, hp, rfl⟩).1⟩
  obtain ⟨p, hp, rfl⟩ := hx
  have h := abs_le.1 ((PiLp.norm_apply_le p 0).trans (mem_closedBall_zero_iff.1 hp))
  rw [hb b p hp]
  cases b <;> simp [splitCentre]
  · rw [abs_of_neg] <;> linarith
  · rw [abs_of_pos] <;> linarith

end shapes

section dots

/-- The disc of the dots is the flat disc that the round unknot bounds. -/
theorem dotDisc_eq_flatDisc : dotDisc = flatDisc := rfl

/-- The round sphere with one dot is a cap. -/
theorem hasDots_sphere_iff_isCap (E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink) :
    E.HasDots {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} ↔ E.IsCap := by
  refine and_congr ⟨fun h => h (), fun h _ => h⟩ ?_
  rw [show (⋃ i, (E.ball i).toFun '' Metric.ball 0 1) = (E.ball ()).toFun '' Metric.ball 0 1 from
    iSup_unique _]

/-- There is a sphere with one dot. -/
theorem exists_hasDots_sphere :
    ∃ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
      E.HasDots {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} := by
  obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
  exact ⟨E, (hasDots_sphere_iff_isCap E).2 hE⟩

/-- The cone over the round unknot is a flat annulus. -/
theorem mem_cone_roundUnknot {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin 4)} :
    (∃ p ∈ roundUnknot.carrier, ∃ t ∈ Set.Icc r 1, x = t • (p : EuclideanSpace ℝ (Fin 4))) ↔
      x ∈ dotDisc ∧ r ≤ ‖x‖ := by
  rw [CapDiagram.carrier_roundUnknot]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, t, ht, rfl⟩
    have h1 : ‖((Knot.SphereTube.greatCircle 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 (Subtype.prop _)
    have hn : ‖t • ((Knot.SphereTube.greatCircle 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))‖ = t := by
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (hr.le.trans ht.1)]
    refine ⟨⟨hn.trans_le ht.2, ?_, ?_⟩, ht.1.trans_eq hn.symm⟩ <;>
      simp [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
  · rintro ⟨⟨h1, h2, h3⟩, hx⟩
    have hx0 : 0 < ‖x‖ := hr.trans_le hx
    let z : ℂ := ⟨x 0, x 1⟩
    have hz : ‖z‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
      simp [Fin.sum_univ_four, h2, h3, z, sq]
    refine ⟨_, ⟨z.arg, rfl⟩, ‖x‖, ⟨hx, h1⟩, ?_⟩
    rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
    have hc := Complex.norm_mul_cos_arg z
    have hs := Complex.norm_mul_sin_arg z
    rw [hz] at hc hs
    ext i
    fin_cases i <;> simp [hc, hs, h2, h3, z]

/-- The product of the round unknot over the ball of radius `1/2`, with a dot. -/
theorem exists_dotted_radial :
    ∃ (R : Diagram (fun _ : Unit => roundUnknot) roundUnknot)
      (G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => roundUnknot) roundUnknot),
      R.IsRadial ∧ R.IsDottedOn G ∧
      ∀ x ∈ flatDisc, (⟨(G.ball none).toFun x,
        fderiv ℝ (G.ball none).toFun x (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ R.surface.normal := by
  obtain ⟨R, hR, hball⟩ :=
    Diagram.exists_isRadial roundUnknot (r := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨r, hr, hr1, hb, hc, -⟩ := id hR
  obtain rfl : r = 1 / 2 := by
    have hmem : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0)
      ((hb _ hmem).symm.trans (hball _ hmem))
    simpa using h
  have hp : ‖EuclideanSpace.single (0 : Fin 4) (3 / 4 : ℝ)‖ = 3 / 4 := by simp
  obtain ⟨G, hG, -, -, hGn⟩ := R.exists_isDottedOn (p := EuclideanSpace.single 0 (3 / 4))
    (hc ▸ (mem_cone_roundUnknot hr).2 ⟨⟨by rw [hp]; norm_num, by simp, by simp⟩,
      by rw [hp]; norm_num⟩) (fun h => by
      rw [R.boundary_eq'] at h
      rcases h with ⟨q, -, e⟩ | h
      · have := mem_sphere_zero_iff_norm.1 q.2
        rw [show (q : EuclideanSpace ℝ (Fin 4)) = _ from e, hp] at this
        norm_num at this
      · obtain ⟨i, q, -, e⟩ := Set.mem_iUnion.1 h
        have h1 := mem_sphere_zero_iff_norm.1 q.2
        have h2 := congrArg norm ((hball q (sphere_subset_closedBall q.2)).symm.trans e)
        rw [hp, norm_smul, h1] at h2
        norm_num at h2) isOpen_univ trivial
  exact ⟨R, G, hR, hG, hGn⟩

/-- The product of the round unknot with a dot is the flat disc with two dots, framed along
`e₂`. -/
theorem hasDots_of_dotted_radial {R : Diagram (fun _ : Unit => roundUnknot) roundUnknot}
    {G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => roundUnknot) roundUnknot}
    (hR : R.IsRadial) (hG : R.IsDottedOn G) {E : Diagram (fun _ : Bool => roundUnknot) roundUnknot}
    (h₀ : E.ball false = G.ball none) (h₁ : E.ball true = G.ball (some ()))
    (hE : E.surface = G.surface) :
    E.HasDots dotDisc ∧
      ∀ n ∈ E.surface.normal, ∃ a : ℝ, 0 < a ∧ n.snd = EuclideanSpace.single 2 a := by
  obtain ⟨r, hr, hr1, hb, hc, hn⟩ := hR
  have hcar : R.surface.carrier = {x | x ∈ dotDisc ∧ r ≤ ‖x‖} := by
    rw [hc]
    exact Set.ext fun x => mem_cone_roundUnknot hr
  have hb₁ : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (G.ball (some ())).toFun p = r • p := fun p hp => (hG.ball_eq () hp).trans (hb p hp)
  have hsmall : ∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ ≤ r → ∃ p ∈ closedBall
      (0 : EuclideanSpace ℝ (Fin 4)) 1, x = r • p ∧ ‖p‖ = r⁻¹ * ‖x‖ := fun x hx => by
    have h1 : ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    refine ⟨r⁻¹ • x, ?_, (smul_inv_smul₀ hr.ne' x).symm, h1⟩
    rw [mem_closedBall_zero_iff, h1, inv_mul_le_iff₀ hr, mul_one]
    exact hx
  have hfar : ∀ x ∈ (G.ball none).toFun '' closedBall 0 1, r ≤ ‖x‖ := fun x hx => by
    by_contra h
    obtain ⟨p, hp, rfl, -⟩ := hsmall x (not_le.1 h).le
    exact Set.disjoint_left.1 (G.disjoint' (show (none : Option Unit) ≠ some () by simp)) hx
      ⟨p, hp, hb₁ p hp⟩
  refine ⟨⟨fun i => ?_, ?_⟩, fun n hn' => ?_⟩
  · cases i
    · rw [h₀, ← (show _ = (G.ball none).toFun '' dotDisc from hG.inter), hcar]
      exact Set.ext fun x => and_congr_right fun hx => ⟨fun h => ⟨h, hfar x hx⟩, fun h => h.1⟩
    · rw [h₁]
      ext x
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, h⟩
        rw [hb₁ p hp] at h
        refine ⟨p, ⟨mem_closedBall_zero_iff.1 hp, ?_, ?_⟩, rfl⟩
        · simpa [hr.ne'] using h.2.1
        · simpa [hr.ne'] using h.2.2
      · rintro ⟨p, hp, rfl⟩
        have hp' := mem_closedBall_zero_iff.2 hp.1
        refine ⟨⟨p, hp', rfl⟩, ?_⟩
        rw [hb₁ p hp']
        refine ⟨?_, by simp [hp.2.1], by simp [hp.2.2]⟩
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_one₀ hr1.le (norm_nonneg _) hp.1
  · rw [hE, hG.carrier, hcar]
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion, Bool.exists_bool, h₀, h₁]
    refine ⟨fun h => ⟨h.1.1, fun h' => h'.elim h.2 ?_⟩,
      fun h => ⟨⟨h.1, ?_⟩, fun h' => h.2 (Or.inl h')⟩⟩
    · rintro ⟨p, hp, rfl⟩
      have h2 : r ≤ ‖(G.ball (some ())).toFun p‖ := h.1.2
      rw [hb₁ p (ball_subset_closedBall hp), norm_smul, Real.norm_of_nonneg hr.le] at h2
      have := mem_ball_zero_iff.1 hp
      nlinarith
    · by_contra hx
      obtain ⟨p, hp, rfl, hn'⟩ := hsmall x (not_le.1 hx).le
      refine h.2 (Or.inr ⟨p, ?_, hb₁ p hp⟩)
      rw [mem_ball_zero_iff, hn', inv_mul_lt_iff₀ hr, mul_one]
      exact not_le.1 hx
  · rw [hE, hG.normal, hn] at hn'
    obtain ⟨⟨v, ⟨s, rfl⟩, t, ht, rfl⟩, -⟩ := hn'
    rw [FlatDisc.tangentMap_coe_coreField]
    refine ⟨t, hr.trans_le ht.1, ?_⟩
    have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) => t • q)
        (t • ContinuousLinearMap.id ℝ _) (FlatDisc.plane !₂[Real.cos s, Real.sin s]) :=
      (hasFDerivAt_id _).const_smul t
    show mfderiv (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => t • q) _ FlatDisc.normalVector = _
    rw [mfderiv_eq_fderiv, hd.fderiv]
    show t • FlatDisc.normalVector = EuclideanSpace.single 2 t
    ext i
    fin_cases i <;> simp [FlatDisc.normalVector]

/-- The two balls of a flat disc, the dot first. -/
def dotFirst : Bool ≃ Option Unit where
  toFun b := bif b then some () else none
  invFun o := o.isSome
  left_inv b := by cases b <;> rfl
  right_inv o := by rcases o with _ | ⟨⟩ <;> rfl

/-- The clause on two dots is not void: there is a flat disc with two dots, framed along `e₂`. -/
theorem exists_hasDots_disc : ∃ E : Diagram (fun _ : Bool => roundUnknot) roundUnknot,
    E.HasDots dotDisc ∧
      ∀ n ∈ E.surface.normal, ∃ a : ℝ, 0 < a ∧ n.snd = EuclideanSpace.single 2 a := by
  obtain ⟨R, G, hR, hG, -⟩ := exists_dotted_radial
  obtain ⟨E, hb, hE⟩ := G.exists_relabel dotFirst (L' := fun _ => roundUnknot) fun b => by
    cases b <;> rfl
  exact ⟨E, hasDots_of_dotted_radial hR hG (hb false) (hb true) hE⟩

/-- **A dot raises the quantum degree by two.**  Every interior point of a surface carries a dot, an
input ball whose label `X` has the bidegree `(0, 1)`. -/
theorem exists_isDottedOn_degree {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
    (E : Diagram L T) {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ E.surface.carrier)
    (hpb : p ∉ E.surface.boundary) :
    ∃ G : Diagram (fun b : Option ι => b.elim roundUnknot L) T,
      E.IsDottedOn G ∧ (G.ball none).toFun 0 = p ∧
      ∀ d : ι → ℤ × ℤ, (G.surface.degree 2 fun b : Option ι => b.elim (0, 1) d) =
        E.surface.degree 2 d + (0, 2) := by
  obtain ⟨G, hG, -, h0, hGn⟩ := E.exists_isDottedOn hp hpb isOpen_univ trivial
  obtain ⟨V, hc, hf, hn⟩ := exists_flatDiscDiagram
  refine ⟨G, hG, h0, fun d => ?_⟩
  have h := ShiftedTheory.eulerCharacteristic_insertion V G (DotSlide.withEmpty E)
    (DotSlide.isInsertion_disc hG hGn hc hf hn)
  rw [hc, DotSlide.eulerCharacteristic_flatDisc] at h
  have h' : AlgebraicTopology.eulerCharacteristic E.surface.carrier =
    AlgebraicTopology.eulerCharacteristic G.surface.carrier + 1 := h
  ext
  · simp [Surface.degree, Fintype.sum_option]
  · simp only [Surface.degree, Fintype.sum_option, h']
    simp
    ring

end dots

section theory

/-- The plane diagram without curves. -/
def emptyPlane : _root_.Diagram.PlaneDiagram 0 where
  toFun := Fin.elim0
  contDiff' i := i.elim0
  periodic' i := i.elim0
  deriv_ne_zero' i := i.elim0
  transversal' i := i.elim0
  no_triple' i := i.elim0
  IsOver := Fin.elim0
  isOver_periodic' i := i.elim0
  isOver_crossing' i := i.elim0
  isOver_xor' i := i.elim0

/-- The link without components. -/
def emptyLink : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 :=
  Knot.Link.ofContDiff Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    fun i => i.elim0

/-- The frame of the empty diagram. -/
def emptyFrame : Knot.Frame (unlink 0).toCode where
  n := 0
  link := emptyLink
  diagram := emptyPlane
  isProjectionOf := ⟨fun i => i.elim0, fun i => i.elim0⟩
  comp d := d.1.elim0
  par d := d.1.elim0
  isMarking := by
    have : IsEmpty {i : Fin 0 // ∀ t, emptyPlane i t ∉ emptyPlane.crossings} :=
      ⟨fun i => i.1.elim0⟩
    refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
      fun d => d.1.elim0, ?_⟩
    · rw [_root_.Diagram.PlaneDiagram.crossings_of_isEmpty]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
    · rw [Nat.card_of_isEmpty]; rfl
  loop :=
    have : IsEmpty (Fin (unlink 0).toCode.1.loops) := ⟨fun l => Fin.elim0 l⟩
    have : IsEmpty {i : Fin 0 // ∀ t, emptyPlane i t ∉ emptyPlane.crossings} :=
      ⟨fun i => i.1.elim0⟩
    Equiv.equivOfIsEmpty _ _

theorem isPlaneRecord_emptyFrame : (unlink 0).IsPlaneRecord emptyFrame := by
  refine ⟨fun _ => Set.univ, fun a b _ => ?_, fun r => ⟨0, by simp [emptyFrame], ?_⟩,
    fun q _ => Set.mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, trivial⟩, ?_, fun c => c.elim0, fun l => l.elim0⟩
  · exact Subsingleton.elim (α := Fin 1) a b
  · simp [emptyFrame, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  · intro h
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2)) h

theorem isVerticalMirror_emptyFrame : IsVerticalMirror emptySphereLink emptyFrame.link :=
  ⟨(Set.eq_empty_iff_forall_notMem.2 fun _ h => h.choose.elim0).symm,
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => h.choose.elim0).symm⟩

variable {k : Type} [CommRing k] {A B : Theory.{0} k 2}

/-- An algebra with isomorphisms to Khovanov homology has a class on the empty link, so the one
whose modules all vanish has none. -/
theorem nontrivial_space_empty [Nontrivial k] (e : A.KhovanovReading so) :
    Nontrivial (A.space emptySphereLink (0, 0)) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h₁ : khRTwoPartOver k so (unlink 0) (0, 0) = ⊤ := by
    refine Eq.trans ?_ (khovanovHomologyPartOver_of_crossingless k (unlink 0) rfl rfl
      Fin.instLinearOrder (so (unlink 0))).1
    unfold khRTwoPartOver
    congr 1
  have h₂ : Subsingleton (khRTwoPartOver k so (unlink 0) (0, 0)) :=
    (e (unlink 0) emptyFrame isPlaneRecord_emptyFrame _ isVerticalMirror_emptyFrame
      (0, 0)).symm.toEquiv.subsingleton
  rw [h₁] at h₂
  have h₃ := intCast_eq_zero_of_zsmul_id_homology_eq_zero k (X := unlink 0) rfl
    Fin.instLinearOrder (so (unlink 0)) (n := 1) (by
      rw [one_zsmul]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => congrArg Subtype.val
        (h₂.elim ⟨x, trivial⟩ ⟨0, trivial⟩)))
  exact one_ne_zero (Int.cast_one.symm.trans h₃)

/-- In every theory of `gl₂` Khovanov–Rozansky homology over a flat ring the empty link has rank
one in bidegree `(0, 0)`. -/
theorem space_empty [Module.Flat ℤ k] (hA : A.IsKhRTwo) :
    Nonempty (A.space emptySphereLink (0, 0) ≃ₗ[k] k) := by
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, -⟩ := hA.shellLaw so
  obtain ⟨h, ⟨f⟩, -⟩ := GradedHomologySanity.khovanovHomologyPart_empty Fin.instLinearOrder
    (so (unlink 0))
  have hp : khRTwoPart so (unlink 0) (0, 0) = ⊤ := by
    rw [← h]
    unfold khRTwoPart
    congr 1
  let e₀ := e (unlink 0) emptyFrame isPlaneRecord_emptyFrame _ isVerticalMirror_emptyFrame (0, 0)
  let g' : ((khRTwoPart so (unlink 0) (0, 0)).baseChange k) ≃ₗ[k] k := ?_
  exact ⟨e₀.trans g'⟩
  let g : khTotal so (unlink 0) 0 ≃ₗ[ℤ] ℤ := AddEquiv.toIntLinearEquiv
    { toFun := fun x => f ⟨x, h ▸ Submodule.mem_top⟩
      invFun := fun n => ((f.symm n : _) : khTotal so (unlink 0) 0)
      left_inv := fun x => by simp
      right_inv := fun n => by simp
      map_add' := fun x y => f.toAddEquiv.map_add ⟨x, h ▸ Submodule.mem_top⟩
        ⟨y, h ▸ Submodule.mem_top⟩ }
  rw [hp, Submodule.baseChange_top]
  let g₁ : k ⊗[ℤ] khTotal so (unlink 0) 0 ≃ₗ[k] k ⊗[ℤ] ℤ := g.baseChange ℤ k _ _
  let g₂ : k ⊗[ℤ] ℤ ≃ₗ[k] k := TensorProduct.AlgebraTensorModule.rid ℤ k k
  exact Submodule.topEquiv.trans (g₁.trans g₂)

/-- The oriented record of one circle without crossings. -/
abbrev circleRecord : OrientedTangleDiagram [] := (BarNatan.MovieSanity.islandCircle true).frame

/-- The unknot in the plane shows the record of one circle. -/
theorem exists_frame_circleRecord :
    ∃ F : Knot.Frame circleRecord.toCode, circleRecord.IsPlaneRecord F ∧ F.n = 1 := by
  let Y := circleRecord
  have hc : Y.numCrossings = 0 ∧ Y.arcs.loops = 1 ∧ Y.regions = 2 := by decide +kernel
  have hs : ∀ l, Y.sides l = s(Y.base none, Y.left l) ∧ Y.left l ≠ Y.base none := by
    decide +kernel
  obtain ⟨hn, hl, hr⟩ := hc
  obtain ⟨c, p, m⟩ := _root_.Diagram.PD.presents_of_numCrossings_eq_zero Y.toCode.1 Y.toCode.2
    _root_.Diagram.Example.roundPlane hn hl _root_.Diagram.Example.roundPlane_crossings
  let F : Knot.Frame Y.toCode := ⟨1, Knot.unknot, _,
    _root_.Diagram.Example.roundPlane_isProjectionOf_unknot, c, p, m,
    (finCongr m.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  exact ⟨F, (OrientedTangleDiagram.isPlaneRecord_iff _ _).2
    (ClarkMorrisonWalker.PresentationTest.isRelabelling_round Y F (fun _ _ => rfl) hn hl hr
      (fun l => (hs l).1) fun l => (hs l).2), rfl⟩

/-- The isomorphisms with Khovanov homology give an unknot groups in the bidegrees `(0, ±1)` alone,
as its Frobenius algebra has them. -/
theorem exists_space_unknot [Nontrivial k] [Module.Flat ℤ k] (e : A.KhovanovReading so) :
    ∃ K : SphereLink, Nontrivial (A.space K (0, 1)) ∧ Nontrivial (A.space K (0, -1)) ∧
      ∀ p, p ≠ (0, 1) → p ≠ (0, -1) → Subsingleton (A.space K p) := by
  obtain ⟨F, hF, -⟩ := exists_frame_circleRecord
  obtain ⟨K, hK⟩ := exists_isVerticalMirror_frame F
  let e' (p : ℤ × ℤ) := (e _ F hF K hK p).trans (khRTwoPartBaseChange k so circleRecord p).symm
  have hc : circleRecord.numCrossings = 0 ∧ circleRecord.arcs.loops = 1 ∧
      circleRecord.numNegative = 0 ∧ circleRecord.numPositive = 0 := by decide +kernel
  obtain ⟨hn, hl, hm, hp₀⟩ := hc
  have hpart : ∀ h q, khRTwoPart so circleRecord (h, q) = khovanovHomologyPart circleRecord
      Fin.instLinearOrder (so circleRecord) h (-q) := fun h q => by
    unfold khRTwoPart
    rw [hm, hp₀]
    simp
  obtain ⟨f, hf⟩ := GradedHomologySanity.exists_linearEquiv_khovanovHomologyPart_of_crossingless
    circleRecord hn Fin.instLinearOrder (so circleRecord)
  classical
  have hne : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → Nontrivial (A.space K (0, ε)) := by
    intro ε hε
    let S : Finset (Fin circleRecord.arcs.loops) := if ε = 1 then Finset.univ else ∅
    have hx : f.symm (Pi.single S 1) ∈ khRTwoPart so circleRecord (0, ε) := by
      rw [hpart]
      refine (hf _ _).2 fun T hT => ?_
      obtain rfl : T = S := by
        by_contra h
        simp [h] at hT
      rcases hε with rfl | rfl <;> simp [S, hl]
    have : Nontrivial ((khRTwoPart so circleRecord (0, ε)).baseChange k) := by
      refine ⟨⟨⟨(1 : k) ⊗ₜ[ℤ] f.symm (Pi.single S 1),
        Submodule.tmul_mem_baseChange_of_mem 1 hx⟩, 0, fun h => ?_⟩⟩
      have h1 := congrArg (fun t => TensorProduct.AlgebraTensorModule.rid ℤ k k
        (((LinearMap.proj S).comp f.toLinearMap).baseChange k t)) (congrArg Subtype.val h)
      simp at h1
    exact (e' (0, ε)).toEquiv.nontrivial
  refine ⟨K, hne 1 (Or.inl rfl), hne (-1) (Or.inr rfl), fun p hp hp' => ?_⟩
  obtain ⟨h, q⟩ := p
  have hbot : khRTwoPart so circleRecord (h, q) = ⊥ := by
    rw [hpart]
    by_cases hh : h = 0
    · subst hh
      refine eq_bot_iff.2 fun x hx =>
        (Submodule.mem_bot ℤ).2 (f.map_eq_zero_iff.1 (funext fun S => ?_))
      by_contra hS
      have h3 := (hf _ x).1 hx S hS
      have hle : S.card ≤ 1 := by
        have := Finset.card_le_univ S
        rw [Fintype.card_fin] at this
        omega
      rcases (show q = 1 ∨ q = -1 by omega) with rfl | rfl
      · exact hp rfl
      · exact hp' rfl
    · exact GradedHomologySanity.khovanovHomologyPart_eq_bot_of_crossingless _ hn _ _ _ _ hh
  have : Subsingleton ((khRTwoPart so circleRecord (h, q)).baseChange k) := by
    rw [hbot, Submodule.baseChange_bot]
    infer_instance
  exact (e' (h, q)).toEquiv.subsingleton

/-- An element of the dual numbers is a combination of `1` and `ε`. -/
theorem dualNumber_eq (z : DualNumber k) :
    z = z.fst • (1 : DualNumber k) + z.snd • DualNumber.eps := by
  ext <;> simp

/-- The homology of the unknot has a basis of classes `x₀`, of bidegree `(0, -1)`, and `x₁`, of
bidegree `(0, 1)`. -/
theorem exists_basis_unknot (hA : A.IsKhRTwo) :
    ∃ (x₀ : A.space roundUnknot (0, -1)) (x₁ : A.space roundUnknot (0, 1)),
      (∀ r : k, r • x₀ = 0 → r = 0) ∧ (∀ r : k, r • x₁ = 0 → r = 0) ∧
      ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), ∃ a b : k,
        DirectSum.of (fun p => A.space roundUnknot p) p y =
          a • DirectSum.of (fun p => A.space roundUnknot p) (0, -1) x₀ +
            b • DirectSum.of (fun p => A.space roundUnknot p) (0, 1) x₁ := by
  obtain ⟨w, ⟨x₀, h₀⟩, ⟨x₁, h₁⟩, -⟩ := hA.2.2.1 _ DeathMovie.isVerticalMirror_roundUnknot
  let v : DualNumber k ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space roundUnknot p := w
  replace h₀ : v.symm (DirectSum.lof k _ (fun p => A.space roundUnknot p) (0, -1) x₀) = 1 := h₀
  replace h₁ : v.symm (DirectSum.lof k _ (fun p => A.space roundUnknot p) (0, 1) x₁) =
    DualNumber.eps := h₁
  refine ⟨x₀, x₁, fun r hr => ?_, fun r hr => ?_, fun p y => ?_⟩
  · have h : r • (1 : DualNumber k) = 0 := by
      rw [← h₀, ← map_smul, ← map_smul, hr, map_zero, map_zero]
    simpa using congrArg TrivSqZeroExt.fst h
  · have h : r • (DualNumber.eps : DualNumber k) = 0 := by
      rw [← h₁, ← map_smul, ← map_smul, hr, map_zero, map_zero]
    simpa using congrArg TrivSqZeroExt.snd h
  · let z : DualNumber k := v.symm (DirectSum.lof k _ (fun p => A.space roundUnknot p) p y)
    refine ⟨z.fst, z.snd, v.symm.injective ?_⟩
    simp only [← DirectSum.lof_eq_of k, map_add, map_smul, h₀, h₁]
    exact dualNumber_eq z

/-- **The unknot.**  Over every ring its homology is free of rank one in the bidegrees `(0, 1)`
and `(0, -1)` and zero in the others. -/
theorem space_unknot (hA : A.IsKhRTwo) :
    Nonempty (A.space roundUnknot (0, 1) ≃ₗ[k] k) ∧
      Nonempty (A.space roundUnknot (0, -1) ≃ₗ[k] k) ∧
      ∀ p, p ≠ (0, 1) → p ≠ (0, -1) → Subsingleton (A.space roundUnknot p) := by
  classical
  obtain ⟨x₀, x₁, h₀, h₁, h⟩ := exists_basis_unknot hA
  have hp : ∀ p (y : A.space roundUnknot p), ∃ a b : k, y =
      a • (DirectSum.of (fun p => A.space roundUnknot p) (0, -1) x₀ p) +
        b • (DirectSum.of (fun p => A.space roundUnknot p) (0, 1) x₁ p) := fun p y => by
    obtain ⟨a, b, e⟩ := h p y
    refine ⟨a, b, ?_⟩
    have := congrArg (fun f : ⨁ p, A.space roundUnknot p => f p) e
    simpa [DirectSum.of_eq_same, DirectSum.smul_apply] using this
  refine ⟨⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ x₁)
    ⟨(injective_iff_map_eq_zero _).2 h₁, fun y => ?_⟩).symm⟩,
    ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ x₀)
      ⟨(injective_iff_map_eq_zero _).2 h₀, fun y => ?_⟩).symm⟩,
    fun p hp₁ hp₀ => subsingleton_of_forall_eq 0 fun y => ?_⟩
  · obtain ⟨a, b, e⟩ := hp _ y
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), smul_zero, zero_add] at e
    exact ⟨b, e.symm⟩
  · obtain ⟨a, b, e⟩ := hp _ y
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), smul_zero, add_zero] at e
    exact ⟨a, e.symm⟩
  · obtain ⟨a, b, e⟩ := hp _ y
    rw [DirectSum.of_eq_of_ne _ _ _ hp₀, DirectSum.of_eq_of_ne _ _ _ hp₁, smul_zero,
      smul_zero, add_zero] at e
    exact e

/-- **The unit.**  Over every ring the flat disc without dots is the class `1` of the unknot. -/
theorem disc_eq_one {v : KhovanovB.frobeniusAlgebra k ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space roundUnknot p}
    (hv : Theory.IsFrobeniusReading v)
    {V : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hc : V.surface.carrier = flatDisc) (hf : V.surface.frames = FlatDisc.discFrames)
    (hn : V.surface.normal = Set.range FlatDisc.discField) :
    v (1 : DualNumber k) = DirectSum.of (fun p => A.space roundUnknot p) _
        (A.evaluate V (fun e => e.elim) fun e => e.elim) := by
  obtain ⟨⟨x, hx⟩, -, hmul, -⟩ := hv
  obtain ⟨R, G, hR, hG, hGn⟩ := exists_dotted_radial
  let : LinearOrder (Option Unit) := optionOrder Unit
  obtain ⟨E, hb, hE, hval⟩ := A.exists_renamed G dotFirst (L' := fun _ => roundUnknot) fun b => by
    cases b <;> rfl
  obtain ⟨hd, hnor⟩ := hasDots_of_dotted_radial hR hG (hb false) (hb true) hE
  have h₁ := A.of_evaluate_eq_of_disc hG hGn hc hf hn (fun _ => (0, -1)) fun _ => x
  rw [A.evaluate_radial' R hR] at h₁
  let q := V.surface.degree 2 fun e : Empty => (e.elim : ℤ × ℤ)
  let d : Bool → ℤ × ℤ := fun b => match b with
    | false => q
    | true => (0, -1)
  let w : ∀ b, A.space roundUnknot (d b) := fun b => match b with
    | false => A.evaluate V (fun e => e.elim) fun e => e.elim
    | true => x
  have h₂ := hmul E hd hnor d w
  have h₃ := (hval _ _ d w (fun b => by cases b <;> rfl) (fun b => by cases b <;> rfl)
    fun i j hij _ => by
      obtain rfl : j = true := by revert hij; cases i <;> cases j <;> decide
      exact ⟨0, mul_zero _⟩).trans h₁
  have h₄ : v.symm (DirectSum.of (fun p => A.space roundUnknot p) _ (A.evaluate E d w)) =
      (1 : DualNumber k) := (congrArg v.symm h₃).trans hx
  have h₅ : v.symm (DirectSum.of (fun p => A.space roundUnknot p) _
      (A.evaluate V (fun e => e.elim) fun e => e.elim)) = (1 : DualNumber k) := by
    have h : v.symm (DirectSum.of (fun p => A.space roundUnknot p) _ (w false)) *
        v.symm (DirectSum.of (fun p => A.space roundUnknot p) _ (w true)) = (1 : DualNumber k) :=
      h₂.symm.trans h₄
    have hx' : v.symm (DirectSum.of (fun p => A.space roundUnknot p) (d true) (w true)) =
      (1 : DualNumber k) := hx
    exact (mul_one (M := DualNumber k) _).symm.trans ((congrArg
      (v.symm (DirectSum.of (fun p => A.space roundUnknot p) _ (w false)) * ·) hx').symm.trans h)
  exact (v.symm_apply_eq.1 h₅).symm

/-- **The sphere without dots** is zero: it is the counit of `1`. -/
theorem evaluate_sphere_eq_zero (hA : A.IsKhRTwo)
    {Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink}
    (hZ : Z.surface.carrier = {x | ‖x‖ = 1 / 2 ∧ x 3 = 0}) :
    A.evaluate Z (fun e => e.elim) (fun e => e.elim) = 0 := by
  obtain ⟨v, hv⟩ := hA.2.2.1 _ DeathMovie.isVerticalMirror_roundUnknot
  obtain ⟨V, hc, hf, hn⟩ := exists_flatDiscDiagram
  have hp : EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ) ∈ Z.surface.carrier := by
    rw [hZ]
    simp
  have hpb : EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ) ∉ Z.surface.boundary := by
    rw [Z.boundary_eq']
    simp
  obtain ⟨G, hG, -, -, hGn⟩ := Z.exists_isDottedOn hp hpb isOpen_univ trivial
  let : LinearOrder (Option Empty) := optionOrder Empty
  obtain ⟨E, hb, hE, hval⟩ := A.exists_renamed G (Equiv.ofUnique Unit (Option Empty))
    (L' := fun _ => roundUnknot) fun _ => rfl
  have hdots : E.HasDots {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hb, ← hZ]
      exact hG.inter
    · rw [hE, hG.carrier, hZ, show (⋃ i, (E.ball i).toFun '' Metric.ball 0 1) =
        (E.ball ()).toFun '' Metric.ball 0 1 from iSup_unique _, hb]
      rfl
  have h := (hval _ _ (fun _ => V.surface.degree 2 fun e : Empty => e.elim)
    (fun _ => A.evaluate V (fun e => e.elim) fun e => e.elim) (fun _ => rfl) (fun _ => HEq.rfl)
    fun i j h => (h.ne (Subsingleton.elim i j)).elim).trans
      (A.of_evaluate_eq_of_disc hG hGn hc hf hn (fun e => e.elim) fun e => e.elim)
  have h₁ : v.symm (DirectSum.of (fun p => A.space roundUnknot p) _
      (A.evaluate V (fun e => e.elim) fun e => e.elim)) = (1 : DualNumber k) :=
    (v.symm_apply_eq.2 (disc_eq_one hv hc hf hn).symm)
  have h₂ := hv.2.2.2 _ E Diagram.noBalls hdots Diagram.noBalls_carrier _
    (A.evaluate V (fun e => e.elim) fun e => e.elim)
  refine DirectSum.of_injective (β := fun q => A.space emptySphereLink q) _
    (((h.symm.trans h₂).trans ?_).trans (map_zero _).symm)
  exact (congrArg (Coalgebra.counit (R := k) (A := KhovanovB.frobeniusAlgebra k) · • _)
    h₁).trans (zero_smul k _)

/-- **The Frobenius algebra of the unknot occurs.**  In a lasagna algebra over the field with two
elements, whose empty surface is not zero, the homology of the round unknot is read as the dual
numbers, the discs and spheres with dots as their product and counit. -/
theorem exists_isFrobeniusReading :
    ∃ (A : Theory.{0} (ZMod 2) 2)
      (v : KhovanovB.frobeniusAlgebra (ZMod 2) ≃ₗ[ZMod 2] ⨁ p : ℤ × ℤ, A.space roundUnknot p)
      (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink),
      Theory.IsFrobeniusReading v ∧ Z.surface.carrier = ∅ ∧
        A.evaluate Z (fun e => e.elim) (fun e => e.elim) ≠ 0 :=
  ⟨gradedColourTheory, unknotReading, Diagram.noBalls, isFrobeniusReading_unknotReading,
    Diagram.noBalls_carrier, colourEvaluation_ne_zero _ Diagram.noBalls_carrier⟩

/-- A lasagna algebra whose modules all vanish is no theory of `gl₂` Khovanov–Rozansky
homology. -/
theorem not_isKhRTwo_of_subsingleton [Nontrivial k] (h : ∀ K p, Subsingleton (A.space K p)) :
    ¬ A.IsKhRTwo := fun hA => by
  obtain ⟨e⟩ := (space_unknot hA).1
  have := h roundUnknot (0, 1)
  exact one_ne_zero (e.symm.injective (Subsingleton.elim (e.symm 1) (e.symm 0)))

/-- The zero theory is none of `gl₂` Khovanov–Rozansky homology. -/
theorem not_isKhRTwo_zeroTheory [Nontrivial k] : ¬ (zeroTheory k 2).IsKhRTwo :=
  not_isKhRTwo_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)

/-- An algebra with modules of rank one in all bidegrees, in which diagrams multiply, is none
either: it is too large on the unknot. -/
theorem not_isKhRTwo_shiftedTheory [Nontrivial k] :
    ¬ (ShiftedTheory.shiftedTheory k 2).IsKhRTwo := fun hA =>
  one_ne_zero (@Subsingleton.elim k ((space_unknot hA).2.2 (0, 3) (by decide) (by decide)) 1 0)

/-- **Two dots** on a surface are zero, as `X² = 0`. -/
theorem exists_isDot_mul_self (hA : A.IsKhRTwo) :
    ∃ x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1), A.IsDot x ∧
      ∀ E : Diagram (fun _ : Bool => roundUnknot) roundUnknot, E.HasDots dotDisc →
        (∀ n ∈ E.surface.normal, ∃ a : ℝ, 0 < a ∧ n.snd = EuclideanSpace.single 2 a) →
        A.evaluate E (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) (fun _ => x) = 0 := by
  obtain ⟨v, -, ⟨x, hx⟩, hmul, h⟩ := hA.2.2.1 _ DeathMovie.isVerticalMirror_roundUnknot
  refine ⟨x, fun E hE Z hZ => ?_, fun E hE hn => ?_⟩
  · refine (h _ E Z ((hasDots_sphere_iff_isCap E).2 hE) hZ (0, 1) x).trans ?_
    rw [hx]
    exact one_smul k _
  · refine DirectSum.of_injective (β := fun p => A.space roundUnknot p) _ (v.symm.injective
      ((hmul E hE hn _ fun _ => x).trans ?_))
    rw [hx, map_zero, map_zero]
    exact DualNumber.eps_mul_eps

/-- Over a field monoidality is an isomorphism on all links. -/
theorem totalEvaluate_bijective {k : Type} [Field k] {A : Theory.{0} k 2} (hA : A.IsKhRTwo)
    {L : Bool → SphereLink} {T : SphereLink} (E : Diagram L T) (hE : E.IsSplit) :
    Function.Bijective (A.totalEvaluate E) :=
  hA.2.2.2 L T E hE fun _ _ => inferInstance

/-- **Classes of a split union.**  Over a field the product of two classes that are not zero is
not zero, and the products span the homology of the split union. -/
theorem evaluate_isSplit_ne_zero {k : Type} [Field k] {A : Theory.{0} k 2} (hA : A.IsKhRTwo)
    {L : Bool → SphereLink} {T : SphereLink} {E : Diagram L T} (hE : E.IsSplit) :
    (∀ (d : Bool → ℤ × ℤ) (x : ∀ b, A.space (L b) (d b)), (∀ b, x b ≠ 0) →
      A.evaluate E d x ≠ 0) ∧
    Submodule.span k {y | ∃ d x, y = DirectSum.of (fun q => A.space T q) _ (A.evaluate E d x)} =
      ⊤ := by
  have h := totalEvaluate_bijective hA E hE
  have htotal (d : Bool → ℤ × ℤ) (x : ∀ b, A.space (L b) (d b)) :
      A.totalEvaluate E (DirectSum.of (fun d : Bool → ℤ × ℤ => ⨂[k] b, A.space (L b) (d b)) d
        (PiTensorProduct.tprod k x)) =
        DirectSum.of (fun q => A.space T q) _ (A.evaluate E d x) := by
    rw [← DirectSum.lof_eq_of k, Theory.totalEvaluate, DirectSum.toModule_lof,
      LinearMap.comp_apply, PiTensorProduct.lift.tprod, DirectSum.lof_eq_of]
  refine ⟨fun d x hx h₀ => ?_, Submodule.eq_top_iff'.2 fun y => ?_⟩
  · choose f hf using fun b => not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k (x b)).1
      (hx b))
    have h₁ := DirectSum.of_injective _ (((map_eq_zero_iff _ h.1).1 ((htotal d x).trans
      (by rw [h₀, map_zero]))).trans (map_zero _).symm)
    have h₂ := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k Bool k).compLinearMap
      f)) h₁
    rw [PiTensorProduct.lift.tprod, map_zero, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply] at h₂
    exact Finset.prod_ne_zero_iff.2 (fun b _ => hf b) h₂
  · obtain ⟨z, rfl⟩ := h.2 y
    induction z using DirectSum.induction_on with
    | zero => exact (map_zero (A.totalEvaluate E)).symm ▸ zero_mem _
    | of d x =>
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r x =>
        rw [← DirectSum.lof_eq_of k, map_smul, map_smul, DirectSum.lof_eq_of, htotal]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, x, rfl⟩)
      | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- **The Hopf link.**  Over the integers the negative Hopf link, of writhe `-2`, has the extreme
groups `(2, -4)` and `(0, 2)`. -/
theorem space_hopfLink {A : Theory.{0} ℤ 2} (hA : A.IsKhRTwo)
    (F : Knot.Frame (hopfLink true).toCode) (hF : (hopfLink true).IsPlaneRecord F) (K : SphereLink)
    (hK : IsVerticalMirror K F.link) :
    Nontrivial (A.space K (2, -4)) ∧ Nontrivial (A.space K (0, 2)) ∧
      (∀ q < -4, Subsingleton (A.space K (2, q))) ∧ ∀ q > 2, Subsingleton (A.space K (0, q)) := by
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, -⟩ := hA.2.1 so
  obtain ⟨h₁, h₂, h₃, h₄⟩ := khRTwoPartOver_hopfLink so
  have ht (p : ℤ × ℤ) (h : khRTwoPartOver ℤ so (hopfLink true) p ≠ ⊥) : Nontrivial (A.space K p) :=
    have := Submodule.nontrivial_iff_ne_bot.2 h
    (e _ F hF K hK p).toEquiv.nontrivial
  have hs (p : ℤ × ℤ) (h : khRTwoPartOver ℤ so (hopfLink true) p = ⊥) :
      Subsingleton (A.space K p) :=
    have := Submodule.subsingleton_iff_eq_bot.2 h
    (e _ F hF K hK p).toEquiv.subsingleton
  exact ⟨ht _ h₁, ht _ h₂, fun q hq => hs _ (h₃ q hq), fun q hq => hs _ (h₄ q hq)⟩

/-- The predicate leaves no freedom in the groups: two theories of `gl₂` Khovanov–Rozansky homology
agree on the mirror image of the link of every diagram. -/
theorem nonempty_space_equiv (hA : A.IsKhRTwo) (hB : B.IsKhRTwo) (D : OrientedTangleDiagram [])
    (F : Knot.Frame D.toCode) (hF : D.IsPlaneRecord F) (K : SphereLink)
    (hK : IsVerticalMirror K F.link) (p : ℤ × ℤ) :
    Nonempty (A.space K p ≃ₗ[k] B.space K p) := by
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, -⟩ := hA.2.1 so
  obtain ⟨e', -⟩ := hB.2.1 so
  exact ⟨(e D F hF K hK p).trans (e' D F hF K hK p).symm⟩

/-- The predicate leaves no freedom in the maps but signs: one family of isomorphisms between two
such theories carries the value of every shell of a presented cobordism to plus or minus the
other value. -/
theorem exists_equiv_evaluate_shell (hA : A.IsKhRTwo) (hB : B.IsKhRTwo) :
    ∃ Φ : ∀ (D : OrientedTangleDiagram []) (F : Knot.Frame D.toCode), D.IsPlaneRecord F →
        ∀ K : SphereLink, IsVerticalMirror K F.link → ∀ p, A.space K p ≃ₗ[k] B.space K p,
      ∀ (D D' : OrientedTangleDiagram []) (F : Knot.Frame D.toCode) (F' : Knot.Frame D'.toCode)
        (hF : D.IsPlaneRecord F) (hF' : D'.IsPlaneRecord F') (K K' : SphereLink)
        (hK : IsVerticalMirror K F.link) (hK' : IsVerticalMirror K' F'.link)
        (S S' : Knot.LinkCobordism F.link F'.link) (m : Movie D D')
        (J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z))
        (E : Diagram (fun _ : Unit => K) K'),
        m.HasPlaneFrames J → m.toKnot.Represents F J F' S' → S'.IsotopicB S → E.IsShellOf S →
        ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ p (x : A.space K p),
          B.evaluate E (fun _ => p) (fun _ => Φ D F hF K hK p x) =
            s • Φ D' F' hF' K' hK' _ (A.evaluate E (fun _ => p) fun _ => x) := by
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, he⟩ := hA.2.1 so
  obtain ⟨e', he'⟩ := hB.2.1 so
  refine ⟨fun D F hF K hK p => (e D F hF K hK p).trans (e' D F hF K hK p).symm,
    fun D D' F F' hF hF' K K' hK hK' S S' m J E hm hr hi hE => ?_⟩
  obtain ⟨s, hs, h⟩ := he D D' F F' hF hF' K K' hK hK' S S' m J E hm hr hi hE
  obtain ⟨s', hs', h'⟩ := he' D D' F F' hF hF' K K' hK hK' S S' m J E hm hr hi hE
  refine ⟨s' * s, by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp,
    fun p x => (e' D' F' hF' K' hK' _).injective (Subtype.ext ?_)⟩
  refine DirectSum.of_injective (β := fun h => khTotalOver k so D' h)
    (E.surface.degree 2 fun _ => p).1 ?_
  have hx := h p x
  have hy := h' p ((e' D F hF K hK p).symm (e D F hF K hK p x))
  rw [LinearEquiv.apply_symm_apply] at hy
  simp only [← DirectSum.lof_eq_of k] at hx hy
  simp only [LinearEquiv.trans_apply, map_smul, LinearEquiv.apply_symm_apply,
    Submodule.coe_smul, ← DirectSum.lof_eq_of k, hx, hy, smul_smul, mul_assoc]
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  rw [hss, mul_one]

/-- The clause on cobordisms speaks of a diagram with a surface: the death of an unknot in a
shell, which is the shell over the reversed cap. -/
theorem exists_isShellOf_cap : ∃ D : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
    D.IsShellOf Knot.capCobordism.reverse := by
  have : ∀ p, Subsingleton ((zeroTheory ℚ 2).space emptySphereLink p) :=
    fun _ => inferInstanceAs (Subsingleton PUnit)
  obtain ⟨D, hD, -⟩ := Theory.exists_deathShell (A := zeroTheory ℚ 2)
    fun p y => ⟨0, by rw [Subsingleton.elim y 0, map_zero, zero_smul]⟩
  exact ⟨D, hD⟩

/-- The clause on monoidality speaks of links: a split diagram of two circles. -/
theorem exists_isSplit_circles : ∃ (L : Bool → SphereLink) (T : SphereLink) (E : Diagram L T),
    E.IsSplit ∧ ∀ b, (L b).carrier.Nonempty := by
  obtain ⟨E, hE, -⟩ := FoldModel.exists_splitDiagram
  refine ⟨_, _, E, hE, fun b => ?_⟩
  obtain ⟨p, hp, -⟩ := (FoldModel.sideCircle b).carrier_link.ge
    (show (FoldModel.sideCircle b).point 0 0 ∈ _ from ⟨0, 0, rfl⟩)
  exact ⟨p, hp⟩

/-- Outside bidegree `(0, 0)` the empty link has nothing. -/
theorem space_empty_eq_zero {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) :
    ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), p ≠ (0, 0) → y = 0 :=
  (Theory.exists_isDot_and_spans_of_isKhRTwo hA).2

/-- **Values of cobordisms.**  A sphere, cut open as a cap, gives zero on the classes below the
dot, and with the dot a value that is not zero. -/
theorem evaluate_cap_values {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) (E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink)
    (hE : E.IsCap) :
    (∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), p.2 < 1 →
      A.evaluate E (fun _ => p) (fun _ => y) = 0) ∧
    ∃ x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1), A.IsDot x ∧
      A.evaluate E (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) (fun _ => x) ≠ 0 := by
  refine ⟨fun p y hp => (Theory.isNeckCutting_of_isKhRTwo hA).evaluate_cap_eq_zero hE
    (by simpa using hp) y, ?_⟩
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  refine ⟨x, hx, fun h => Theory.unitClass_ne_zero_of_isKhRTwo hA ?_⟩
  rw [← A.of_evaluate_noBalls Diagram.noBalls Diagram.noBalls_carrier,
    ← hx E hE Diagram.noBalls Diagram.noBalls_carrier, h, map_zero]

open Lasagna.TubeNeck StatementNotions in
/-- **Comultiplication.**  A tube between two circles is the sum of the two pairs of discs with a
dot on one of them, as `Δ(1) = 1 ⊗ X + X ⊗ 1`. -/
theorem exists_tube_eq_add {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) :
    letI := optionOrder Empty
    ∃ (W S : Diagram (fun e : Empty => (e.elim : SphereLink)) FoldModel.neckLink)
      (G : Bool → Diagram dotLinks FoldModel.neckLink),
      IsTubeModel W ∧ IsDiscsModel S ∧
      (∀ b, S.IsDottedOn (G b) ∧ ((G b).ball none).toFun 0 = tipPoint b) ∧
      DirectSum.of (fun q => A.space FoldModel.neckLink q) _
          (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim) =
        DirectSum.of (fun q => A.space FoldModel.neckLink q) _
            (A.evaluate (G true) dotDegree (dotLabel x)) +
          DirectSum.of (fun q => A.space FoldModel.neckLink q) _
            (A.evaluate (G false) dotDegree (dotLabel x)) := by
  obtain ⟨W, S, -, -, -, hW, hS, -⟩ := exists_models
  choose G hG _ htip _ using fun b => S.exists_isDottedOn (hS.1.superset (tipPoint_mem b))
    (tipPoint_notMem_boundary b S) isOpen_univ trivial
  exact ⟨W, S, G, hW, hS, fun b => ⟨hG b, htip b⟩,
    of_evaluate_tubeModel hA.hasUnlinkValues hx hW hS hG htip⟩

end theory

section foam

open FoamCat Knot

variable {k : Type} [CommRing k] {A B : Theory.{0} k 2}

/-- A link with regular vertical projection has a vertically framed copy in the sphere, and the
radial diagram over the copy is the product cobordism put in a shell, not mirrored. -/
theorem exists_isUprightShellOf {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, deriv (L i) t 0 ≠ 0 ∨ deriv (L i) t 1 ≠ 0) :
    ∃ (K : SphereLink) (D : Diagram (fun _ : Unit => K) K), IsVerticalMirror K L.mirror ∧
      D.IsRadial ∧ D.IsUprightShellOf (LinkCobordism.cylinder L) := by
  obtain ⟨K, hK⟩ := exists_isVerticalMirror L.mirror fun i t => by
    have hd : deriv (L.mirror i) t = mirrorMap (deriv (L i) t) :=
      ((mirrorMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt
        |>.comp_hasDerivAt t ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    rw [hd, mirrorMap_apply]
    simpa using hL i t
  obtain ⟨D, hD, hb⟩ := Diagram.exists_isRadial K (r := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨K, D, hK, hD, isUprightShellOf_iff.2 (LasagnaAlgebraSanity.isOrientedShellOver_of_isRadial
    L (isVerticalMirror_mirror_iff.1 hK).1 D hD hb)⟩

/-- **The unknot framed `1`**: its diagram has a line of foam homology in the degrees of the
bidegrees `(0, -2)` and `(0, 0)`, and these are the bidegrees of its modules in every algebra with
the isomorphisms.  So the framing lowers the quantum degree. -/
theorem exists_space_curl : ∃ K, IsVerticalMirror K DrawnExamples.curl.link.mirror ∧
    ∀ (k : Type) [Field k] (p : ℤ × ℤ),
      Module.finrank k (KhR.part 2 k DrawnExamples.curl.diagram
        (foamDegree DrawnExamples.curl p)) = (if p = (0, -2) ∨ p = (0, 0) then 1 else 0) ∧
      ∀ A : Theory.{0} k 2, A.FoamReading →
        Module.finrank k (A.space K p) = if p = (0, -2) ∨ p = (0, 0) then 1 else 0 := by
  obtain ⟨K, hK, h⟩ := LasagnaAlgebraSanity.exists_space_curl
  refine ⟨K, isVerticalMirror_mirror_iff.2 hK, fun k _ p => ?_⟩
  have hp : (∃ i < (2 : ℕ), p = (0, 2 * (i : ℤ) + 2 - 2 * (2 : ℕ))) ↔
      p = (0, -2) ∨ p = (0, 0) := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> norm_num
    · rintro (rfl | rfl)
      exacts [⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩]
  have h2 : Module.finrank k (KhR.part 2 k DrawnExamples.curl.diagram
      (foamDegree DrawnExamples.curl p)) = if p = (0, -2) ∨ p = (0, 0) then 1 else 0 := by
    rw [foamDegree_eq_framedDegree, (h 2 le_rfl k p).1]
    exact if_congr hp rfl rfl
  exact ⟨h2, fun A e => (e _ K (isVerticalMirror_mirror_iff.2 hK) p).finrank_eq.trans h2⟩

/-- The algebra of foam homology has the isomorphisms of the first clause. -/
theorem exists_isFunctorial_of_isFoamKhRAlgebra (hA : IsFoamKhRAlgebra A) :
    ∃ e : A.FoamReading, e.IsFunctorial :=
  exists_foamReading hA

/-- The predicate leaves no freedom in the maps, not even a sign: one family of isomorphisms
between two such theories carries the value of every shell of a cobordism with a movie to the other
value. -/
theorem exists_equiv_evaluate_uprightShell (hA : A.IsKhRTwo) (hB : B.IsKhRTwo) :
    ∃ Φ : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalMirror K X.link.mirror →
        ∀ p, A.space K p ≃ₗ[k] B.space K p,
      ∀ (X Y : DrawnLink) (K K' : SphereLink) (hK : IsVerticalMirror K X.link.mirror)
        (hK' : IsVerticalMirror K' Y.link.mirror) (S : LinkCobordism X.link Y.link)
        (f : KhR 2 k X.diagram →ₗ[k] KhR 2 k Y.diagram) (E : Diagram (fun _ : Unit => K) K'),
        E.IsUprightShellOf S → IsMovieMap 2 k X Y S f → ∀ p (x : A.space K p),
          B.evaluate E (fun _ => p) (fun _ => Φ X K hK p x) =
            Φ Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x) := by
  obtain ⟨e, he⟩ := hA.1
  obtain ⟨e', he'⟩ := hB.1
  refine ⟨fun X K hK p => (e X K hK p).trans (e' X K hK p).symm,
    fun X Y K K' hK hK' S f E hE hf p x => (e' Y K' hK' _).injective (Subtype.ext ?_)⟩
  rw [he' X Y K K' hK hK' S f E hE hf p, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, he X Y K K' hK hK' S f E hE hf p]

end foam

end KhovanovTheorySanity

end Lasagna

end
