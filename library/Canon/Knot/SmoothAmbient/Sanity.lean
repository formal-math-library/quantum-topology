/-
Tests for smooth ambient isotopy of maps.
-/
import Canon.Knot.SmoothAmbient
import Canon.Knot.Ambient
import Canon.Knot.FigureEight
import Canon.Knot.Standard
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TrefoilGroup
import Canon.Lemmas.Knot.AmbientWitnesses
import Canon.Lemmas.Knot.FigureEightMirror
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Skein.AmbientIsotopyStages
import Canon.Lemmas.Manifold.TwoOriginLine
import Canon.Lemmas.Manifold.CubeLine
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for `Knot.SmoothAmbientIsotopic`

In a Hausdorff smooth manifold smooth ambient isotopy is an equivalence relation, and only the
diffeomorphisms with parameter in `[0, 1]` matter; a map is smoothly ambient isotopic to itself
exactly when its target is a Hausdorff smooth manifold, so nothing is related in the line with two
origins, which is not Hausdorff, nor in the line with the charts `x` and `x ^ 3`, which are not
smoothly compatible. In a normed space the relation unfolds to a smooth map `ℝ × F → F` whose
slices are bijections with smooth inverses. Examples: a map and its image under a homothety of positive ratio followed by
a translation; the plane circle run in its two directions. Non-examples: the plane circle and the
same circle run twice; the identity of the line and the reflection; the identity of the line and
the cube map. Smoothly ambient isotopic maps have ambient isotopic images. For links in a
finite-dimensional normed space, smooth ambient isotopy is the same relation as isotopy through
links, and the same as ambient equivalence, where an orientation-preserving diffeomorphism of the
space carries one link to the other up to orientation-preserving changes of the parameters; for
arbitrary maps it is equivalence under the orientation-preserving diffeomorphisms of the space. In
particular the trefoils `((u + cos 3t) cos 2t, (u + cos 3t) sin 2t, sin 3t)`, `u > 1`, are
smoothly ambient isotopic to each other, none of them to the plane circle nor to the singular
curve with `u = 1`, and the figure-eight knot is smoothly ambient isotopic to its mirror image.
A map whose image is moved onto a subset by an ambient isotopy with compact support is smoothly
ambient isotopic to a map onto that subset; two parallel lines of the plane show that smooth
ambient isotopy does not give back the compact support.
-/

namespace Knot

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {X : Type*}

/-! ### General properties -/

/-- In a Hausdorff smooth manifold `M`, smooth ambient isotopy is an equivalence relation on the
maps from `X` to `M`. -/
theorem smoothAmbientIsotopic_equivalence [IsManifold I ∞ M] [T2Space M] :
    Equivalence (SmoothAmbientIsotopic I (M := M) (X := X)) := by
  refine ⟨fun f => ⟨inferInstance, inferInstance, fun _ => Diffeomorph.refl I M ∞, contMDiff_snd,
    rfl, rfl⟩, ?_, ?_⟩
  · rintro f g ⟨-, -, ψ, hψ, h0, rfl⟩
    refine ⟨inferInstance, inferInstance, fun t => (ψ 1).symm.trans (ψ (1 - t)), ?_, ?_, ?_⟩
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => 1 - p.1 :=
        (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => (ψ 1).symm p.2 :=
        (ψ 1).symm.contMDiff.comp contMDiff_snd
      exact hψ.comp (h1.prodMk h2)
    · ext x
      simp
    · funext x
      simp [h0]
  · rintro f g k ⟨-, -, ψ, hψ, h0, rfl⟩ ⟨-, -, θ, hθ, θ0, rfl⟩
    refine ⟨inferInstance, inferInstance, fun t => (ψ t).trans (θ t), ?_, ?_, ?_⟩
    · exact hθ.comp (contMDiff_fst.prodMk hψ)
    · ext x
      simp [h0, θ0]
    · funext x
      simp

/-- A map `f` into a charted space `M` is smoothly ambient isotopic to itself exactly when `M` is
a Hausdorff smooth manifold: the relation holds only in such manifolds, and there the constant
family at the identity moves `f` to itself. -/
theorem smoothAmbientIsotopic_self_iff (f : X → M) :
    SmoothAmbientIsotopic I f f ↔ IsManifold I ∞ M ∧ T2Space M := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_⟩
  rintro ⟨hM, hT⟩
  exact ⟨hM, hT, fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, rfl, rfl⟩

/-- The line with two origins is a smooth manifold short of the Hausdorff axiom, so its identity
map is not smoothly ambient isotopic to itself. -/
theorem not_smoothAmbientIsotopic_id_twoOriginLine :
    ¬ SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (id : TwoOriginLine → TwoOriginLine)
      id :=
  fun h => TwoOriginLine.not_t2Space h.2.1

/-- The line with the two charts `x` and `x ^ 3` is a Hausdorff space whose charts are not
smoothly compatible, so its identity map is not smoothly ambient isotopic to itself. -/
theorem not_smoothAmbientIsotopic_id_cubeLine :
    ¬ SmoothAmbientIsotopic 𝓘(ℝ, ℝ) (id : CubeLine → CubeLine) id :=
  fun h => CubeLine.not_isManifold h.1

/-- Smoothly ambient isotopic maps differ by a diffeomorphism of the ambient manifold. -/
theorem exists_diffeomorph_of_smoothAmbientIsotopic {f g : X → M}
    (h : SmoothAmbientIsotopic I f g) : ∃ e : M ≃ₘ⟮I, I⟯ M, e ∘ f = g := by
  obtain ⟨-, -, ψ, -, -, h1⟩ := h
  exact ⟨ψ 1, h1⟩

/-- Smoothly ambient isotopic maps identify the same pairs of points of their source. -/
theorem apply_eq_iff_of_smoothAmbientIsotopic {f g : X → M} (h : SmoothAmbientIsotopic I f g)
    (x y : X) : g x = g y ↔ f x = f y := by
  obtain ⟨-, -, ψ, -, -, rfl⟩ := h
  exact (ψ 1).injective.eq_iff

/-- Only the diffeomorphisms with parameter between `0` and `1` matter: in a Hausdorff smooth
manifold `M`, two maps `f` and `g` are smoothly ambient isotopic exactly when there are
diffeomorphisms `ψ t` of `M` with `ψ 0` the identity and `ψ 1 ∘ f = g` that form a smooth family
on `[0, 1] × M`. -/
theorem smoothAmbientIsotopic_iff_contMDiffOn_Icc [IsManifold I ∞ M] [T2Space M] (f g : X → M) :
    SmoothAmbientIsotopic I f g ↔ ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ ψ 1 ∘ f = g := by
  constructor
  · rintro ⟨-, -, ψ, hψ, h0, h1⟩
    exact ⟨ψ, hψ.contMDiffOn, h0, h1⟩
  · rintro ⟨ψ, hψ, h0, h1⟩
    refine ⟨inferInstance, inferInstance, fun t => ψ (Real.smoothTransition t), ?_, ?_, ?_⟩
    · have hσ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          fun p : ℝ × M => (Real.smoothTransition p.1, p.2) :=
        (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
      exact hψ.comp_contMDiff hσ fun p =>
        ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, Set.mem_univ _⟩
    · simpa using h0
    · simpa using h1

/-- The images of smoothly ambient isotopic maps are ambient isotopic subsets. -/
theorem ambientIsotopic_range_of_smoothAmbientIsotopic {f g : X → M}
    (h : SmoothAmbientIsotopic I f g) : AmbientIsotopic (Set.range f) (Set.range g) := by
  obtain ⟨-, -, ψ, hψ, h0, rfl⟩ := h
  refine ⟨fun t => (ψ t).toHomeomorph, ?_, ?_, ?_⟩
  · exact hψ.continuous.comp (continuous_subtype_val.prodMap continuous_id)
  · ext x
    simp [h0]
  · rw [Set.range_comp]
    rfl

/-! ### Normed spaces -/

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a normed space `F`, such as `ℝ³`, two maps `f` and `g` are smoothly ambient isotopic if and
only if there is a smooth map `Ψ : ℝ × F → F` such that every `Ψ (t, ·)` is a bijection of `F`
with a smooth inverse, `Ψ (0, ·)` is the identity and `Ψ (1, f x) = g x` for all `x`. -/
theorem smoothAmbientIsotopic_iff_contDiff (f g : X → F) :
    SmoothAmbientIsotopic 𝓘(ℝ, F) f g ↔
      ∃ Ψ : ℝ → F → F, ContDiff ℝ ∞ (fun p : ℝ × F => Ψ p.1 p.2) ∧
        (∀ t, ∃ Φ : F → F, ContDiff ℝ ∞ Φ ∧ Function.LeftInverse Φ (Ψ t) ∧
          Function.RightInverse Φ (Ψ t)) ∧
        (∀ x, Ψ 0 x = x) ∧ ∀ x, Ψ 1 (f x) = g x := by
  have key : ∀ Ψ : ℝ → F → F, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      (fun p : ℝ × F => Ψ p.1 p.2) ↔ ContDiff ℝ ∞ (fun p : ℝ × F => Ψ p.1 p.2) := by
    intro Ψ
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff
  constructor
  · rintro ⟨-, -, ψ, hψ, h0, h1⟩
    refine ⟨fun t => ψ t, (key fun t => ψ t).1 hψ, fun t =>
      ⟨(ψ t).symm, (ψ t).symm.contMDiff.contDiff, (ψ t).left_inv, (ψ t).right_inv⟩,
      fun x => by simp [h0], fun x => congrFun h1 x⟩
  · rintro ⟨Ψ, hΨ, hinv, h0, h1⟩
    choose Φ hΦ hl hr using hinv
    have hΨt : ∀ t, ContDiff ℝ ∞ (Ψ t) := fun t =>
      hΨ.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨inferInstance, inferInstance,
      fun t => ⟨⟨Ψ t, Φ t, hl t, hr t⟩, (hΨt t).contMDiff, (hΦ t).contMDiff⟩,
      (key Ψ).2 hΨ, ?_, funext h1⟩
    ext x
    exact h0 x

/-- A homothety of positive ratio followed by a translation moves every map by a smooth ambient
isotopy. -/
theorem smoothAmbientIsotopic_smul_add (f : X → F) {c : ℝ} (hc : 0 < c) (a : F) :
    SmoothAmbientIsotopic 𝓘(ℝ, F) f (fun x => c • f x + a) := by
  rw [smoothAmbientIsotopic_iff_contDiff]
  refine ⟨fun t y => Real.exp (t * Real.log c) • y + t • a, ?_, fun t => ?_, fun y => ?_,
    fun x => ?_⟩
  · exact ((Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const)).smul contDiff_snd).add
      (contDiff_fst.smul contDiff_const)
  · refine ⟨fun y => Real.exp (-(t * Real.log c)) • (y - t • a), ?_, fun y => ?_, fun y => ?_⟩
    · exact contDiff_const.smul (contDiff_id.sub contDiff_const)
    · simp only [add_sub_cancel_right, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_smul]
    · simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
        sub_add_cancel]
  · simp
  · simp [Real.exp_log hc]

/-- A smooth family of linear automorphisms of `F` that starts at the identity moves every map by
a smooth ambient isotopy. -/
theorem smoothAmbientIsotopic_of_linear_family (A : ℝ → F ≃L[ℝ] F)
    (hA : ContDiff ℝ ∞ fun p : ℝ × F => A p.1 p.2) (h0 : A 0 = ContinuousLinearEquiv.refl ℝ F)
    (f : X → F) : SmoothAmbientIsotopic 𝓘(ℝ, F) f (fun x => A 1 (f x)) := by
  rw [smoothAmbientIsotopic_iff_contDiff]
  exact ⟨fun t => A t, hA, fun t => ⟨(A t).symm, (A t).symm.contDiff, (A t).symm_apply_apply,
    (A t).apply_symm_apply⟩, fun y => by simp [h0], fun x => rfl⟩

end NormedSpace

/-! ### Examples and non-examples -/

/-- The plane circle `t ↦ (cos t, sin t, 0)` is smoothly ambient isotopic to the same circle run
in the opposite direction: rotate the space by a half turn about the first coordinate axis. -/
theorem smoothAmbientIsotopic_unknotCurve_reverse :
    SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun t : ℝ => !₂[Real.cos t, Real.sin t, 0])
      (fun t : ℝ => !₂[Real.cos (-t), Real.sin (-t), 0]) := by
  change SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) unknotCurve
    (fun t => unknotCurve (-t))
  have hg : (fun t => unknotCurve (-t)) = fun t => rotX (1 * Real.pi) (unknotCurve t) := by
    funext t
    ext i
    fin_cases i <;> simp [unknotCurve, rotX_apply]
  rw [hg]
  exact smoothAmbientIsotopic_of_linear_family (fun u => rotX (u * Real.pi))
    (contDiff_rotX_comp (contDiff_fst.mul contDiff_const) contDiff_snd)
    (by simp [rotX_zero]) unknotCurve

/-- The plane circle `t ↦ (cos t, sin t, 0)` is not smoothly ambient isotopic to the same circle
run twice: the second map takes equal values at `0` and `π`, the first does not. -/
theorem not_smoothAmbientIsotopic_unknotCurve_double :
    ¬ SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun t : ℝ => !₂[Real.cos t, Real.sin t, 0])
      (fun t : ℝ => !₂[Real.cos (2 * t), Real.sin (2 * t), 0]) := by
  change ¬ SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) unknotCurve
    (fun t => unknotCurve (2 * t))
  intro h
  have h1 := (apply_eq_iff_of_smoothAmbientIsotopic _ h 0 Real.pi).1
    (by simp [unknotCurve])
  have h2 := congrFun (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p.ofLp) h1) 0
  simp [unknotCurve] at h2
  linarith

/-- The identity of the real line is not smoothly ambient isotopic to the reflection `x ↦ -x`:
a family of diffeomorphisms of the line that starts at the identity consists of increasing maps. -/
theorem not_smoothAmbientIsotopic_id_neg :
    ¬ SmoothAmbientIsotopic 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (fun x => -x) := by
  rintro ⟨-, -, ψ, hψ, h0, h1⟩
  have hmono := AmbientWitness.strictMono_of_isotopy_real (fun t => (ψ t).toHomeomorph)
    (hψ.continuous.comp (continuous_subtype_val.prodMap continuous_id))
    (by ext x; simp [h0])
  have h01 : (ψ 1) 0 < (ψ 1) 1 := hmono zero_lt_one
  have e0 : (ψ 1) 0 = -0 := congrFun h1 0
  have e1 : (ψ 1) 1 = -1 := congrFun h1 1
  rw [e0, e1] at h01
  norm_num at h01

/-- The identity of the real line is not smoothly ambient isotopic to the cube map `x ↦ x ^ 3`,
which is a smooth bijection of the line whose inverse is not differentiable at `0`. -/
theorem not_smoothAmbientIsotopic_id_cube :
    ¬ SmoothAmbientIsotopic 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (fun x => x ^ 3) := by
  rintro ⟨-, -, ψ, -, -, h1⟩
  have hφ : DifferentiableAt ℝ (ψ 1).symm 0 :=
    ((ψ 1).symm.contMDiff.contDiff.differentiable (by simp)).differentiableAt
  have hcube : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  have hcomp : HasDerivAt ((ψ 1).symm ∘ fun x : ℝ => x ^ 3) (deriv (ψ 1).symm 0 * 0) 0 := by
    have h3 : HasDerivAt (ψ 1).symm (deriv (ψ 1).symm 0) ((0 : ℝ) ^ 3) := by
      rw [zero_pow (by norm_num)]
      exact hφ.hasDerivAt
    exact HasDerivAt.comp (h := fun x : ℝ => x ^ 3) (0 : ℝ) h3 hcube
  have hid : (ψ 1).symm ∘ (fun x : ℝ => x ^ 3) = id := by
    funext x
    have hx : (ψ 1) x = x ^ 3 := congrFun h1 x
    simp [← hx]
  rw [hid] at hcomp
  have := hcomp.unique (hasDerivAt_id 0)
  simp at this

/-! ### Links -/

/-- If a smooth ambient isotopy of a manifold carries the link `L` to the link `L'`, parameter by
parameter, then `L` and `L'` are isotopic through links. -/
theorem isotopic_of_smoothAmbientIsotopic {n : ℕ} (L L' : Link I M n)
    (h : SmoothAmbientIsotopic I (fun p : Fin n × ℝ => L p.1 p.2)
      (fun p : Fin n × ℝ => L' p.1 p.2)) : L.IsotopicB L' := by
  have := L.isManifold
  have := L.t2Space
  obtain ⟨-, -, ψ, hψ, h0, h1⟩ := h
  refine ⟨fun u => L.mapDiffeo (ψ u), fun i => ?_, ?_, ?_⟩
  · have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
        fun p : ℝ × ℝ => (p.1, L i p.2) :=
      contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd)
    exact hψ.comp h
  · ext i t
    simp [h0]
  · ext i t
    exact congrFun h1 (i, t)

/-- For links in a finite-dimensional normed space, such as knots in `ℝ³`, smooth ambient isotopy
is the same relation as isotopy through links. -/
theorem smoothAmbientIsotopic_iff_isotopic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ} (L L' : Link 𝓘(ℝ, F) F n) :
    SmoothAmbientIsotopic 𝓘(ℝ, F) (fun p : Fin n × ℝ => L p.1 p.2)
      (fun p : Fin n × ℝ => L' p.1 p.2) ↔ L.IsotopicB L' := by
  refine ⟨isotopic_of_smoothAmbientIsotopic _ L L', ?_⟩
  rintro ⟨G, hG, rfl, rfl⟩
  obtain ⟨ψ, hψ, h0, h1, -⟩ := exists_diffeomorph_family_of_curveFamily
    (F := fun u i t => G u i t) (fun i => Link.contMDiff_prod_iff_contDiff.1 (hG i))
    (fun u i => (G u).periodic i) (fun u i t => (G u).deriv_ne_zero i t)
    (fun u _ _ _ _ h => (G u).injective h) 0 1
  refine ⟨inferInstance, inferInstance, ψ, ?_, h0, funext fun p => h1 p.1 p.2⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hψ.contMDiff

/-- Turning the parametrizing circles of a link in a finite-dimensional normed space by an angle
`c` gives a smoothly ambient isotopic link: the relation compares parametrized curves, but a
rotation of the parameter is absorbed by an isotopy of the ambient space. -/
theorem smoothAmbientIsotopic_comp_add_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ} (L : Link 𝓘(ℝ, F) F n) (c : ℝ) :
    SmoothAmbientIsotopic 𝓘(ℝ, F) (fun p : Fin n × ℝ => L p.1 p.2)
      (fun p : Fin n × ℝ => L p.1 (p.2 + c)) := by
  obtain ⟨ψ, hψ, h0, h1, -⟩ := exists_diffeomorph_family_of_curveFamily
    (F := fun u i t => L i (t + u * c))
    (fun i => (L.contDiff i).comp (contDiff_snd.add (contDiff_fst.mul contDiff_const)))
    (fun u i t => by
      have h := L.periodic i (t + u * c)
      have e : t + 2 * Real.pi + u * c = t + u * c + 2 * Real.pi := by ring
      change L i (t + 2 * Real.pi + u * c) = L i (t + u * c)
      rw [e, h])
    (fun u i t => by
      have h : deriv (fun s => L i (s + u * c)) t = deriv (L i) (t + u * c) :=
        deriv_comp_add_const _ _ _
      rw [h]
      exact L.deriv_ne_zero i _)
    (fun u i j s t h => by
      obtain ⟨rfl, k, hk⟩ := L.injective h
      exact ⟨rfl, k, by linarith⟩) 0 1
  refine ⟨inferInstance, inferInstance, ψ, ?_, h0, funext fun p => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hψ.contMDiff
  · have h := h1 p.1 p.2
    simpa using h

/-- The trefoils `t ↦ ((u + cos 3t) cos 2t, (u + cos 3t) sin 2t, sin 3t)` with `u > 1` are all
smoothly ambient isotopic to the trefoil with `u = 2`: the family is an isotopy through knots, and
it extends to a smooth ambient isotopy. -/
theorem smoothAmbientIsotopic_trefoilFamily {u : ℝ} (hu : 1 < u) :
    SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun t : ℝ => !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)])
      (fun t : ℝ => !₂[(u + Real.cos (3 * t)) * Real.cos (2 * t),
        (u + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) := by
  change SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) trefoilCurve (trefoilFamily u)
  have hmem : ∀ v ∈ Set.Icc (0 : ℝ) 1, 1 < 2 + v * (u - 2) := by
    intro v hv
    have h1 : 0 ≤ v * (u - 1) := mul_nonneg hv.1 (sub_nonneg.2 hu.le)
    rcases hv.2.lt_or_eq with h | rfl
    · linarith
    · linarith
  have hiso : (Link.ofContDiff (fun _ : Fin 1 => trefoilFamily 2)
      (fun _ => contDiff_trefoilFamily 2)
      (fun _ => periodic_trefoilFamily 2) (fun _ => deriv_trefoilFamily_ne_zero (by norm_num))
      (fun _ _ _ _ h => ⟨Subsingleton.elim _ _,
        trefoilFamily_injective (by norm_num) h⟩)).IsotopicB
      (Link.ofContDiff (fun _ : Fin 1 => trefoilFamily u) (fun _ => contDiff_trefoilFamily u)
        (fun _ => periodic_trefoilFamily u) (fun _ => deriv_trefoilFamily_ne_zero hu)
        (fun _ _ _ _ h => ⟨Subsingleton.elim _ _, trefoilFamily_injective hu h⟩)) := by
    refine Link.isotopic_of_curveFamily _ _ (fun v _ => trefoilFamily (2 + v * (u - 2))) ?_ ?_ ?_ ?_
      ?_ ?_
    · intro _
      have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 + p.1 * (u - 2), p.2) :=
        (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
      exact contDiff_trefoilFamily_uncurry.comp h
    · intro v _ _
      exact periodic_trefoilFamily _
    · intro v hv _ t
      exact deriv_trefoilFamily_ne_zero (hmem v hv) t
    · intro v hv _ _ s t h
      exact ⟨Subsingleton.elim _ _, trefoilFamily_injective (hmem v hv) h⟩
    · intro _ t
      simp
    · intro _ t
      simp
  obtain ⟨-, -, ψ, hψ, h0, h1⟩ := (smoothAmbientIsotopic_iff_isotopic _ _).2 hiso
  exact ⟨inferInstance, inferInstance, ψ, hψ, h0, funext fun t => congrFun h1 (0, t)⟩

/-- The curve `t ↦ ((1 + cos 3t) cos 2t, (1 + cos 3t) sin 2t, sin 3t)`, the limit for `u = 1` of
the trefoils, is not smoothly ambient isotopic to any of them: it passes through the origin at
`t = π / 3` and again at `t = π`, while the trefoils have no double point. -/
theorem not_smoothAmbientIsotopic_trefoilFamily_one {u : ℝ} (hu : 1 < u) :
    ¬ SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun t : ℝ => !₂[(u + Real.cos (3 * t)) * Real.cos (2 * t),
        (u + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)])
      (fun t : ℝ => !₂[(1 + Real.cos (3 * t)) * Real.cos (2 * t),
        (1 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) := by
  change ¬ SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (trefoilFamily u)
    (trefoilFamily 1)
  intro h
  have h1 := (apply_eq_iff_of_smoothAmbientIsotopic _ h (Real.pi / 3) Real.pi).1
    (trefoilFamily_one_pi_div_three.trans trefoilFamily_one_pi.symm)
  obtain ⟨k, hk⟩ := trefoilFamily_injective hu h1
  have hpi := Real.pi_pos
  have h2 : (k : ℝ) * 2 = 1 / 3 - 1 := by
    have : (k : ℝ) * 2 * Real.pi = (1 / 3 - 1) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi.ne' this
  have h3 : ((3 * k + 1 : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  have h4 : (3 * k + 1 : ℤ) = 0 := by exact_mod_cast h3
  omega

/-- The figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` is smoothly
ambient isotopic to its mirror image in the plane `z = 0`: an explicit family of knots joins the
two, and it extends to a smooth ambient isotopy of `ℝ³`. -/
theorem smoothAmbientIsotopic_figureEight_mirror :
    SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun t : ℝ => !₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
        (2 + Real.cos (2 * t)) * Real.sin (3 * t), Real.sin (4 * t)])
      (fun t : ℝ => !₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
        (2 + Real.cos (2 * t)) * Real.sin (3 * t), -Real.sin (4 * t)]) := by
  obtain ⟨-, -, ψ, hψ, h0, h1⟩ :=
    (smoothAmbientIsotopic_iff_isotopic _ _).2 figureEight_isotopic_mirror
  refine ⟨inferInstance, inferInstance, ψ, hψ, h0, funext fun t => ?_⟩
  have h := congrFun h1 (0, t)
  have e : (figureEight.mirror 0 t : EuclideanSpace ℝ (Fin 3)) =
      !₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t), (2 + Real.cos (2 * t)) * Real.sin (3 * t),
        -Real.sin (4 * t)] := by
    ext i
    fin_cases i <;> rfl
  exact h.trans e

/-- Smooth ambient isotopy is ambient equivalence: for links in a finite-dimensional normed space,
the parametrizations are smoothly ambient isotopic exactly when an orientation-preserving
diffeomorphism `ψ` of the space (its Jacobian determinant is positive) and orientation-preserving
diffeomorphisms `φ i` of the circles (smooth maps of the line with positive derivative that
commute with the translation by `2π`) make the squares `ψ ∘ L i = L' i ∘ φ i` commute. -/
theorem smoothAmbientIsotopic_iff_ambientEquivalent {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ} (L L' : Link 𝓘(ℝ, F) F n) :
    SmoothAmbientIsotopic 𝓘(ℝ, F) (fun p : Fin n × ℝ => L p.1 p.2)
        (fun p : Fin n × ℝ => L' p.1 p.2) ↔
      ∃ (φ : Fin n → ℝ → ℝ) (ψ : F ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F),
        (∀ i, ContDiff ℝ ∞ (φ i)) ∧ (∀ i t, 0 < deriv (φ i) t) ∧
        (∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
        (∀ x, 0 < (fderiv ℝ ψ x).det) ∧ ∀ i t, ψ (L i t) = L' i (φ i t) :=
  (smoothAmbientIsotopic_iff_isotopic L L').trans Link.isotopic_iff_exists_diffeomorph

/-- For arbitrary maps into a finite-dimensional normed space `F`, smooth ambient isotopy is
equivalence under the orientation-preserving diffeomorphisms of `F`: the maps `f` and `g` are
smoothly ambient isotopic exactly when `g = ψ ∘ f` for a diffeomorphism `ψ` of `F` whose Jacobian
determinant is positive at every point.  The last member of a smooth family starting at the
identity is such a diffeomorphism, and every such diffeomorphism is joined to the identity by a
smooth family of diffeomorphisms. -/
theorem smoothAmbientIsotopic_iff_exists_diffeomorph {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f g : X → F) :
    SmoothAmbientIsotopic 𝓘(ℝ, F) f g ↔
      ∃ ψ : F ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F, (∀ x, 0 < (fderiv ℝ ψ x).det) ∧ ψ ∘ f = g := by
  have key : ∀ Ψ : ℝ → F → F, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      (fun p : ℝ × F => Ψ p.1 p.2) ↔ ContDiff ℝ ∞ (fun p : ℝ × F => Ψ p.1 p.2) := by
    intro Ψ
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff
  constructor
  · rintro ⟨-, -, ψ, hψ, h0, h1⟩
    exact ⟨ψ 1, fun x =>
      SmoothPerturbation.det_fderiv_pos_of_family ((key fun t => ψ t).1 hψ) h0 1 x, h1⟩
  · rintro ⟨ψ, hdet, rfl⟩
    obtain ⟨G, hG, hGs, hG0, hG1⟩ := Surface.Plane.exists_smooth_isotopy_refl ψ.toHomeomorph
      ψ.contMDiff.contDiff ψ.symm.contMDiff.contDiff fun z => hdet z
    refine ⟨inferInstance, inferInstance, fun t => ⟨(G (1 - t)).toEquiv, (hG (1 - t)).1.contMDiff,
      (hG (1 - t)).2.1.contMDiff⟩, ?_, ?_, ?_⟩
    · refine (key fun t => G (1 - t)).2 ?_
      have h : ContDiff ℝ ∞ fun p : ℝ × F => (1 - p.1, p.2) :=
        (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
      exact hGs.comp h
    · ext x
      change G (1 - 0) x = x
      rw [sub_zero, hG1]
      rfl
    · funext x
      change G (1 - 1) (f x) = ψ (f x)
      rw [sub_self, hG0]
      rfl

/-- The trefoil is knotted: the trefoil `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`
is not smoothly ambient isotopic to the plane circle, since no homeomorphism of `ℝ³` maps its
image onto the circle. -/
theorem not_smoothAmbientIsotopic_trefoilCurve_unknotCurve :
    ¬ SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun t : ℝ => !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)])
      (fun t : ℝ => !₂[Real.cos t, Real.sin t, 0]) := by
  change ¬ SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) trefoilCurve unknotCurve
  rintro ⟨-, -, ψ, -, -, h1⟩
  refine not_exists_homeomorph_image_range_trefoilCurve ⟨(ψ 1).toHomeomorph, ?_⟩
  rw [← h1, Set.range_comp]
  rfl

/-! ### Comparison with ambient isotopy of subsets with compact support -/

/-- If the image of a map `f` into a Hausdorff smooth manifold is ambient isotopic to a subset `T`
through diffeomorphisms with compact support, in the sense of `Skein.AmbientIsotopic`, then `f` is
smoothly ambient isotopic to a map with image `T`. -/
theorem exists_smoothAmbientIsotopic_of_skein_ambientIsotopic [IsManifold I ∞ M] [T2Space M]
    {f : X → M} {T : Set M}
    (h : Skein.AmbientIsotopic I (Set.range f) T) :
    ∃ g : X → M, SmoothAmbientIsotopic I f g ∧ Set.range g = T := by
  obtain ⟨ψ, hψ, h0, -, h1⟩ := h.exists_diffeomorph_family
  exact ⟨ψ 1 ∘ f, ⟨inferInstance, inferInstance, ψ, hψ, h0, rfl⟩, by rw [Set.range_comp, h1]⟩

/-- The converse fails, smooth ambient isotopy asking for no compact support: the lines
`x ↦ (x, 0)` and `x ↦ (x, 1)` of the plane are smoothly ambient isotopic, by translations, but
their images are not ambient isotopic through diffeomorphisms with compact support. -/
theorem smoothAmbientIsotopic_lines_and_not_skein_ambientIsotopic :
    SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)))
        (fun x : ℝ => (!₂[x, 1] : EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Set.range fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)))
        (Set.range fun x : ℝ => (!₂[x, 1] : EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, Skein.not_ambientIsotopic_range_horizontal_lines⟩
  have h := smoothAmbientIsotopic_smul_add
    (fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) one_pos
    (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  have e : (fun x : ℝ => (1 : ℝ) • (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[0, 1]) =
      fun x : ℝ => (!₂[x, 1] : EuclideanSpace ℝ (Fin 2)) := by
    funext x
    ext i
    fin_cases i <;> simp
  rw [e] at h
  exact h

end Knot
