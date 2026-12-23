/-
Tubes about a figure-eight knot and the surgeries along them, seen in the other part of the library.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingOfGluingMaps
import Canon.Bridge.Proofs.Hyperbolic.FigureEightComplement
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Lemmas.Knot.TubeProduct
import Canon.Knot.FigureEight
import Canon.Knot.Framing
import Canon.Manifold3.DehnSurgery

/-!
# Surgery on the figure-eight knot in the two parts of the library

A tube of a knot of the 3-sphere gives a tube `S¹ × D²` with the same core and the same exterior,
Seifert framed when the tube is zero-framed; a Dehn surgery along it is a filling of that exterior.
For a figure-eight knot the complement is the orbit space of the figure-eight group, so the
classification of the fillings of its truncated core applies.

## Main results

* `Knot.Tube.isTube_solidTorusMap`
* `Knot.Tube.IsZeroFramed.isSeifertFramed`
* `Manifold3.IsDehnSurgery.isDehnFilling_solidTorusMap`
* `Hyperbolic.isHyperbolicThreeManifold_figureEightFilling_iff`
-/

noncomputable section

open scoped Manifold
open Set Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The `i`-th solid torus of a tube, read on `S¹ × D²`, is a tube of the other part of the library. -/
theorem isTube_solidTorusMap (T : Tube L) (i : Fin n) :
    Canon.IsTube fun x : Canon.SolidTorus => T.solidTorusMap i x.swap := by
  refine ⟨T.circleMap i ∘ Prod.map AddCircle.homeomorphCircle'.symm id,
    (T.isOpenEmbedding_circleMap i).comp
      (AddCircle.homeomorphCircle'.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id), fun x => ?_⟩
  obtain ⟨z, w⟩ := x
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have h : AddCircle.homeomorphCircle'.symm (Circle.exp t) = (t : AddCircle (2 * Real.pi)) := by
    rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
  show T.solidTorusMap i (w, Circle.exp t) = _
  rw [Function.comp_apply, Prod.map_apply, id, h, circleMap_coe, T.solidTorusMap_exp]

/-- The core of the solid torus is the component of the link. -/
theorem tubeCore_solidTorusMap (T : Tube L) (i : Fin n) :
    Canon.tubeCore (fun x : Canon.SolidTorus => T.solidTorusMap i x.swap) = range (L i) := by
  have h : (fun x : Canon.SolidTorus => T.solidTorusMap i x.swap) ∘ Canon.SolidTorus.core ∘
      Circle.exp = L i := funext fun t => (T.solidTorusMap_exp i _ t).trans (T.core i t)
  rw [Canon.tubeCore, ← h, ← Function.comp_assoc, Circle.exp_surjective.range_comp]

/-- The exterior of the tube of a knot is the exterior of its solid torus. -/
theorem exterior_eq_knotExterior {L : Link (𝓡 3) M 1} (T : Tube L) :
    T.exterior = Canon.knotExterior fun x : Canon.SolidTorus => T.solidTorusMap 0 x.swap := by
  ext y
  simp only [exterior, openTube, Canon.tubeExterior, mem_compl_iff, mem_iUnion, mem_image,
    not_exists, not_and]
  constructor
  · intro h _ x hx e
    exact h 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ))
      ⟨mem_univ _, mem_ball_zero_iff.2 (show ‖(x.2 : ℂ)‖ < 1 from hx)⟩ e
  · rintro h i ⟨t, w⟩ ⟨-, hw⟩ e
    refine h () (Circle.exp t, ⟨w, Metric.ball_subset_closedBall hw⟩)
      (show ‖w‖ < 1 from mem_ball_zero_iff.1 hw) ?_
    rw [← e, Subsingleton.elim i 0]
    exact T.solidTorusMap_exp 0 _ t

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Two loops of subspaces that are equal sets, with the same points, are null-homologous
together. -/
theorem abelianization_fromPath_eq_one_of_set_eq {A B : Set M} (hAB : A = B) {a : A} {b : B}
    (p : Path a a) (q : Path b b) (hpq : ∀ t, (p t : M) = q t)
    (hp : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = 1 := by
  subst hAB
  obtain rfl : a = b := Subtype.ext (by simpa using hpq 0)
  obtain rfl : p = q := Path.ext (funext fun t => Subtype.ext (hpq t))
  exact hp

/-- The solid torus of a zero-framed tube of a knot is Seifert framed. -/
theorem IsZeroFramed.isSeifertFramed {L : Link (𝓡 3) M 1} {T : Tube L} (hT : T.IsZeroFramed) :
    Canon.IsSeifertFramed fun x : Canon.SolidTorus => T.solidTorusMap 0 x.swap := by
  refine ⟨T.isTube_solidTorusMap 0, congrArg Additive.ofMul ?_⟩
  refine abelianization_fromPath_eq_one_of_set_eq (congrArg compl (T.tubeCore_solidTorusMap 0).symm)
    (T.parallelLoop 0) (Canon.circlePath.map
      ((T.isTube_solidTorusMap 0).longitudeLoop).continuous) (fun s => ?_) (hT 0)
  show T 0 (2 * Real.pi * s, 1) = T.solidTorusMap 0 (⟨((1 : Circle) : ℂ), _⟩, Circle.exp _)
  rw [T.solidTorusMap_exp, Circle.coe_one]

end Knot.Tube

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1} {T : Knot.Tube L}

/-- A Dehn surgery on a knot with coefficient `p / q` is a filling of the exterior of the solid
torus of the tube along the slope `p μ + q λ`. -/
theorem IsDehnSurgery.isDehnFilling_solidTorusMap {p q : ℤ} (hpq : IsCoprime p q) {W : Type*}
    [TopologicalSpace W] (hW : IsDehnSurgery T (fun _ => p) (fun _ => q) W) :
    Canon.IsDehnFilling (fun _ : Unit => ⇑(T.isTube_solidTorusMap 0).exteriorTorusMap)
      (fun _ => Canon.Slope.ofCoprime p q hpq) W := by
  obtain ⟨c, hc, -, -, j, g, hj, hgc, hdisj, hcov, hinter, hbd, hmer⟩ := hW
  set e := (T.isTube_solidTorusMap 0).exteriorTorusMap
  set E := Homeomorph.setCongr T.exterior_eq_knotExterior.symm
  have hE : range (j ∘ E) = range j := E.surjective.range_comp j
  have hT : (j ∘ E) '' range e = j '' (Subtype.val ⁻¹' T.boundaryTorus 0) := by
    rw [image_comp]
    refine congrArg _ (Subset.antisymm ?_ fun x hx => ?_)
    · rintro _ ⟨_, ⟨⟨z, w⟩, rfl⟩, rfl⟩
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe w⟩
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, htw⟩ := hx
      refine ⟨_, ⟨(Circle.exp t, ⟨w, hw⟩), rfl⟩, Subtype.ext ?_⟩
      exact (T.solidTorusMap_exp 0 _ t).trans htw
  have hg : IsDehnFillingGluing (j ∘ E) (fun _ : Unit => g 0) (fun _ => range e)
      (fun _ u => e (Canon.torusCurve p q u)) := by
    refine ⟨hj.comp E.isClosedEmbedding, fun _ => hgc 0,
      fun i k h => absurd (Subsingleton.elim i k) h, ?_, fun _ => ?_, fun _ => ?_, fun _ u => ?_⟩
    · rw [hE, iUnion_const, ← hcov, show (⋃ i, range (g i)) = range (g 0) from
        Subset.antisymm (iUnion_subset fun i => Subsingleton.elim i 0 ▸ Subset.rfl)
          (subset_iUnion (fun i => range (g i)) 0)]
    · rw [hE, hinter 0, hT]
    · rw [hbd 0, hT]
    · show g 0 _ = j (E (e (Canon.torusCurve p q u)))
      rw [hmer 0 u]
      refine congrArg j (Subtype.ext ?_)
      rw [hc 0 u]
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      show T 0 (q * Complex.arg (Circle.exp θ : ℂ), _) =
        T.solidTorusMap 0 (⟨((Circle.exp θ ^ p : Circle) : ℂ), _⟩, Circle.exp θ ^ q)
      rw [T.apply_int_mul_arg_exp, ← Circle.exp_zsmul θ q, T.solidTorusMap_exp, zsmul_eq_mul]
  have he : IsEmbedding e := ((T.isTube_solidTorusMap 0).isEmbedding.comp
    ((Continuous.isClosedEmbedding Canon.SolidTorus.continuous_boundaryMap
      Canon.SolidTorus.boundaryMap_injective).isEmbedding)).codRestrict _ _
  exact ⟨_, _, hg.isDehnFillingBy (fun _ => he) (fun _ => rfl) (fun _ _ => rfl)
    fun _ => Canon.Slope.ofCoprime_isRepresentedBy hpq rfl⟩

end Manifold3

namespace Hyperbolic

open Canon Canon.UpperHalfSpace3.FigureEight Canon.UpperHalfSpace3.FigureEight.Surgery

/-- A filling of the exterior of a Seifert-framed tube, whose interior is the figure-eight orbit
space, along `p μ + q λ` is a hyperbolic manifold exactly when `(|p|, |q|)` is not exceptional. -/
theorem isHyperbolicThreeManifold_figureEightFilling_iff {τ : SolidTorus → SphereThree}
    (hτ : IsTube τ) (hS : IsSeifertFramed τ)
    (φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ OrbitSpace) {p q : ℤ} (hpq : IsCoprime p q)
    {N : Type} [TopologicalSpace N]
    (hN : Canon.IsDehnFilling (fun _ : Unit => ⇑hτ.exteriorTorusMap)
      (fun _ => Slope.ofCoprime p q hpq) N) :
    IsHyperbolicThreeManifold N ↔ ¬(p.natAbs ≤ 4 ∧ q.natAbs ≤ 1) := by
  obtain ⟨hT2, -, p', q', h, hp, hq, k, ρ, θ, V, hk, hρ, hθ, hV, hVc, hVρ, hside, hfr, hunion,
    hinter, htorus, G, hG0, hGV, y, hG1⟩ := exists_cuspSide hτ hS φ hpq hN
  let γ : C(Circle, V) := ⟨fun z => ⟨G (0, z), hGV _⟩,
    (G.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hnull : γ.Nullhomotopic := ⟨⟨y, hG1 1 ▸ hGV (1, 1)⟩, ⟨{
    toFun := fun x => ⟨G x, hGV x⟩
    continuous_toFun := G.continuous.subtype_mk _
    map_zero_left := fun z => rfl
    map_one_left := fun z => Subtype.ext (hG1 z) }⟩⟩
  obtain ⟨f, hf, hfV, φ', hfφ, hs⟩ := exists_solidTorus_of_null_slope Smoothing.handleStraightens
    hρ hθ hV hVc.isPreconnected hVρ hside hfr h γ hG0 hnull
  have hcore := isDehnFilling_of_solidTorus hk hunion hinter htorus hf.isEmbedding hfV hfφ hs
  have hmain := isDehnFilling_of_abs_eq hpq (by rcases hp with rfl | rfl <;> simp)
    (by rcases hq with rfl | rfl <;> simp) hcore
  refine ⟨fun hhyp hexc => not_isHyperbolicThreeManifold_of_exceptional
    isHoroballTruncationBy_truncatedCore hpq hexc.1 hexc.2 hmain hhyp, fun hexc => ?_⟩
  obtain ⟨hq0, h5, h4⟩ : q ≠ 0 ∧ (|q| = 1 → 5 ≤ |p|) ∧ |p| ≠ 4 * |q| := by
    simp only [Int.abs_eq_natAbs]
    refine ⟨fun h0 => ?_, fun h1 => by omega, fun h' => ?_⟩
    · subst h0
      rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq) with rfl | rfl <;> simp at hexc
    · have h1 : q.natAbs = 1 := Nat.eq_one_of_dvd_coprimes (Int.isCoprime_iff_gcd_eq_one.1 hpq)
        ⟨4, by omega⟩ dvd_rfl
      omega
  obtain ⟨D, H₀, k', T, u, hE, heq⟩ := exists_isDevelopedEnds hpq hq0 h4 h5
  exact isHyperbolicThreeManifold_of_isDevelopedEnds hpq hmain hE heq

end Hyperbolic

end
