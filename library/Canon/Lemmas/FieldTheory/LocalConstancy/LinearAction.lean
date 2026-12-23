/-
Linear functionals of a theory with homotopically trivial translations on nested balls.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.Integral
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearTerms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear functionals on nested balls

An action of translations on linear functionals with compact support, smooth on test kernels,
whose infinitesimal generators are null homotopic by maps that do not enlarge supports, is
homologically trivial: the homotopy is the integral of the translated homotopy.  So the complexes
of linear functionals on nested balls have the same cohomology.

## Main results

* `BVTheory.IsTrivialisedAction`: the hypotheses.
* `BVTheory.IsTrivialisedAction.isTranslationTrivial`: translations along the axes.
* `BVTheory.IsTrivialisedAction.exists_homologous_ball`,
  `BVTheory.IsTrivialisedAction.exists_boundary_ball`: the comparison of balls.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {A : FieldOp E}

variable (E) in
/-- The linear functionals of degree `p` with compact support, on the whole space. -/
abbrev linearTerms (p : ℤ) : Submodule ℝ (Functional E 1) :=
  observableTerms E 1 (univ : Set (EuclideanSpace ℝ (Fin n))) p

variable {T : EuclideanSpace ℝ (Fin n) → (p : ℤ) → linearTerms E p →ₗ[ℝ] linearTerms E p}
  {η : Fin n → (p : ℤ) → linearTerms E p →ₗ[ℝ] linearTerms E (p - 1)}

/-- The differential of linear functionals of degree `p` on the whole space. -/
def linearTermsDifferential (hA : IsFieldOperator 1 A) (p : ℤ) :
    linearTerms E p →ₗ[ℝ] linearTerms E (p + 1) :=
  (opDerivationSmooth A).restrict fun _ h => opDerivationSmooth_mem hA h rfl

/-- An action of translations on linear functionals with null homotopic generators: it moves
supports with it and is a chain map, the homotopies keep supports, and on test kernels the
derivative along an axis is the translate of `d η + η d`. -/
structure IsTrivialisedAction (hA : IsFieldOperator 1 A)
    (T : EuclideanSpace ℝ (Fin n) → (p : ℤ) → linearTerms E p →ₗ[ℝ] linearTerms E p)
    (η : Fin n → (p : ℤ) → linearTerms E p →ₗ[ℝ] linearTerms E (p - 1)) : Prop where
  map_zero : ∀ p F, T 0 p F = F
  map_mem : ∀ x p (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → ∀ F : linearTerms E p,
    (F : Functional E 1) ∈ observableTerms E 1 U p →
      (T x p F : Functional E 1) ∈ observableTerms E 1 ((fun y => y + x) '' U) p
  homotopy_mem : ∀ i p (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → ∀ F : linearTerms E p,
    (F : Functional E 1) ∈ observableTerms E 1 U p →
      (η i p F : Functional E 1) ∈ observableTerms E 1 U (p - 1)
  map_d : ∀ x p F, T x (p + 1) (linearTermsDifferential hA p F) =
    linearTermsDifferential hA p (T x p F)
  hasDerivAt : ∀ i p (F : linearTerms E p) (s : Kernel E 1), IsTestKernel s → ∀ t : ℝ,
    HasDerivAt (fun r : ℝ => (T (r • EuclideanSpace.single i 1) p F : Functional E 1) s)
      ((T (t • EuclideanSpace.single i 1) p
        ⟨opDerivationSmooth A (η i p F : Functional E 1) +
            (η i (p + 1) (linearTermsDifferential hA p F) : Functional E 1),
          add_mem (opDerivationSmooth_mem hA (η i p F).2 (sub_add_cancel p 1))
            (by have := (η i (p + 1) (linearTermsDifferential hA p F)).2
                simpa only [add_sub_cancel_right] using this)⟩ : Functional E 1) s) t

/-- The translations along the axes of families of linear functionals. -/
def axisTranslation (T : EuclideanSpace ℝ (Fin n) → (p : ℤ) → linearTerms E p →ₗ[ℝ] linearTerms E p)
    (i : Fin n) (t : ℝ) :
    linearPart E (univ : Set (Fin n → ℝ)) →ₗ[ℝ] linearPart E (univ : Set (Fin n → ℝ)) where
  toFun a := ⟨fun q => (T (t • EuclideanSpace.single i 1) q ⟨a.1 q, a.2 q⟩ : Functional E 1),
    fun q => (T (t • EuclideanSpace.single i 1) q ⟨a.1 q, a.2 q⟩).2⟩
  map_add' a b := Subtype.ext <| funext fun q => congrArg Subtype.val
    (map_add (T (t • EuclideanSpace.single i 1) q) ⟨a.1 q, a.2 q⟩ ⟨b.1 q, b.2 q⟩)
  map_smul' c a := Subtype.ext <| funext fun q => congrArg Subtype.val
    (map_smul (T (t • EuclideanSpace.single i 1) q) c ⟨a.1 q, a.2 q⟩)

namespace IsTrivialisedAction

variable {hA : IsFieldOperator 1 A}

/-- The translate of a functional is supported in the translate of its support. -/
theorem distSupport_map_subset (h : IsTrivialisedAction hA T η) (x : EuclideanSpace ℝ (Fin n))
    {p : ℤ} (F : linearTerms E p) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (hFC : distSupport (F : Functional E 1) ⊆ univ.pi fun _ => C) :
    distSupport (T x p F : Functional E 1) ⊆ univ.pi fun _ => (fun y => y + x) '' C := by
  intro z hz i _
  by_contra hzi
  have hF : (F : Functional E 1) ∈ observableTerms E 1 ({z i - x}ᶜ) p :=
    ⟨F.2.1, ⟨C, fun y hy he => hzi ⟨y, hy, by rw [he]; exact sub_add_cancel _ _⟩, hC, hFC⟩,
      F.2.2.2⟩
  obtain ⟨D, hD, -, hDs⟩ := (h.map_mem x p _ isOpen_compl_singleton F hF).2.1
  obtain ⟨y, hy, he⟩ := hD (hDs hz i trivial)
  exact hy (eq_sub_of_add_eq he)

/-- Translations along the axes are homologically trivial on the complexes of the boxes. -/
theorem isTranslationTrivial (h : IsTrivialisedAction hA T η) :
    BoxCosheaf.IsTranslationTrivial (linearDifferential hA)
      (fun W => (linearPart E W).comap (linearPart E (univ : Set (Fin n → ℝ))).subtype)
      (axisTranslation T) := by
  have hbox : ∀ lo hi : Fin n → ℝ, IsOpen (coordPreimage (BoxCosheaf.box lo hi)) := fun lo hi =>
    (BoxCosheaf.isOpen_box lo hi).preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have hshift : ∀ (i : Fin n) (t : ℝ) (lo hi : Fin n → ℝ),
      (fun y => y + t • EuclideanSpace.single i (1 : ℝ)) '' coordPreimage (BoxCosheaf.box lo hi) ⊆
        coordPreimage (BoxCosheaf.box (update lo i (lo i + t)) (update hi i (hi i + t))) := by
    rintro i t lo hi _ ⟨y, hy, rfl⟩
    refine BoxCosheaf.mem_box.2 fun j => ?_
    have hj : lo j < y j ∧ y j < hi j := BoxCosheaf.mem_box.1 hy j
    rcases eq_or_ne j i with rfl | hji
    · simp [hj]
    · simp [hji, hj]
  refine ⟨fun i t a => Subtype.ext <| funext fun q => ?_, fun i t lo hi a ha q => ?_,
    fun i t lo hi a ha hda => ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
    have e := congrArg Subtype.val
      (h.map_d (t • EuclideanSpace.single i 1) p ⟨a.1 p, a.2 p⟩)
    have key : ∀ j, j = p → (T (t • EuclideanSpace.single i 1) j ⟨a.1 j, a.2 j⟩ : Functional E 1) =
        T (t • EuclideanSpace.single i 1) p ⟨a.1 p, a.2 p⟩ := by rintro j rfl; rfl
    have hk : (axisTranslation T i t a).1 (p + 1 - 1) =
        (T (t • EuclideanSpace.single i 1) p ⟨a.1 p, a.2 p⟩ : Functional E 1) :=
      key _ (add_sub_cancel_right p 1)
    have hd : linearTermsDifferential hA p ⟨a.1 p, a.2 p⟩ =
        ⟨(linearDifferential hA a).1 (p + 1), (linearDifferential hA a).2 (p + 1)⟩ :=
      Subtype.ext <| by simp [linearTermsDifferential, linearDifferential]
    show ((T (t • EuclideanSpace.single i 1) (p + 1)
      ⟨(linearDifferential hA a).1 (p + 1), (linearDifferential hA a).2 (p + 1)⟩ :
        linearTerms E (p + 1)) : Functional E 1) =
      opDerivationSmooth A ((axisTranslation T i t a).1 (p + 1 - 1))
    rw [hk, ← hd, e]
    rfl
  · exact observableTerms_mono (hshift i t lo hi)
      (h.map_mem _ q _ (hbox lo hi) ⟨a.1 q, a.2 q⟩ (ha q))
  · have hclosed : ∀ q, opDerivationSmooth A (a.1 q) = 0 := fun q => by
      have e := congrFun (congrArg Subtype.val hda) (q + 1)
      simpa [linearDifferential] using e
    let W := coordPreimage (BoxCosheaf.box (update lo i (min (lo i) (lo i + t)))
      (update hi i (max (hi i) (hi i + t))))
    suffices ∀ q : ℤ, ∃ H : Functional E 1, H ∈ observableTerms E 1 W (q - 1) ∧
        (T (t • EuclideanSpace.single i 1) q ⟨a.1 q, a.2 q⟩ : Functional E 1) - a.1 q =
          opDerivationSmooth A H by
      choose H hH hHe using this
      let w : ℤ → Functional E 1 := fun p => H (p + 1)
      have hw : ∀ p, w p ∈ observableTerms E 1 W p := fun p => by
        simpa [w] using hH (p + 1)
      exact ⟨⟨w, fun p => observableTerms_mono (subset_univ _) (hw p)⟩, hw, Subtype.ext <| funext
        fun q => by simpa [axisTranslation, linearDifferential, w] using hHe q⟩
    intro q
    let F : linearTerms E q := ⟨a.1 q, a.2 q⟩
    have hF : (F : Functional E 1) ∈
        observableTerms E 1 (coordPreimage (BoxCosheaf.box lo hi)) q := ha q
    have hηF := h.homotopy_mem i q _ (hbox lo hi) F hF
    obtain ⟨C, hCU, hC, hCs⟩ := hηF.2.1
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.2 + p.1 • EuclideanSpace.single i (1 : ℝ)) ''
        (uIcc 0 t ×ˢ C)
    have hS : IsCompact S := (isCompact_uIcc.prod hC).image
      (continuous_snd.add (continuous_fst.smul continuous_const))
    have hSW : S ⊆ W := by
      rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      refine BoxCosheaf.mem_box.2 fun j => ?_
      have hj : lo j < y j ∧ y j < hi j := BoxCosheaf.mem_box.1 (hCU hy) j
      rcases eq_or_ne j i with rfl | hji
      · rcases le_total 0 t with ht | ht
        · rw [uIcc_of_le ht, mem_Icc] at hr
          simp [ht]; constructor <;> linarith
        · rw [uIcc_of_ge ht, mem_Icc] at hr
          simp [ht]; constructor <;> linarith
      · simp [hji, hj]
    let G : ℝ → Functional E 1 := fun r =>
      (T (r • EuclideanSpace.single i 1) (q - 1) (η i q F) : Functional E 1)
    have hG : ∀ r ∈ uIcc 0 t, distSupport (G r) ⊆ univ.pi fun _ => S := fun r hr =>
      (h.distSupport_map_subset _ (η i q F) hC hCs).trans (pi_mono fun _ _ => by
        rintro _ ⟨y, hy, rfl⟩; exact ⟨(r, y), ⟨hr, hy⟩, rfl⟩)
    have hcont : ∀ p (F' : linearTerms E p) s, IsTestKernel s →
        Continuous fun r : ℝ => (T (r • EuclideanSpace.single i 1) p F' : Functional E 1) s :=
      fun p F' s hs => continuous_iff_continuousAt.2 fun r =>
        (h.hasDerivAt i p F' s hs r).continuousAt
    obtain ⟨H, hH, hHS, hHe⟩ := exists_isDistribution_integral (a := 0) (b := t) (G := G)
      (C := univ.pi fun _ : Fin 1 => S)
      (fun r _ => (T (r • EuclideanSpace.single i 1) (q - 1) (η i q F)).2.1)
      (isCompact_univ_pi fun _ => hS) hG fun s hs => (hcont _ _ s hs).continuousOn
    have hHmem : H ∈ observableTerms E 1 W (q - 1) := by
      refine ⟨hH, ⟨S, hSW, hS, hHS⟩, fun π s _ => by rw [Subsingleton.elim π 1, reindex_one],
        fun s hs h0 => ?_⟩
      rw [hHe s hs.1, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r _ =>
        (T (r • EuclideanSpace.single i 1) (q - 1) (η i q F)).2.2.2.2 s hs h0]
      simp
    refine ⟨H, hHmem, ?_⟩
    have hTF : (T (t • EuclideanSpace.single i 1) q F : Functional E 1) - a.1 q ∈
        linearTerms E q := sub_mem (T (t • EuclideanSpace.single i 1) q F).2 (a.2 q)
    have hdH : opDerivationSmooth A H ∈ linearTerms E q :=
      opDerivationSmooth_mem hA (observableTerms_mono (subset_univ _) hHmem) (sub_add_cancel q 1)
    refine hTF.1.ext_testKernel hdH.1 hTF.2.1.isCompact_distSupport
      hdH.2.1.isCompact_distSupport fun s hs => ?_
    have hw : IsSmoothKernel (applyAt 1 A (0 : Fin 1) (parity s)) :=
      hA.isSmoothKernel_applyAt 1 0 hs.1.parity
    have hder : ∀ r : ℝ, HasDerivAt
        (fun r : ℝ => (T (r • EuclideanSpace.single i 1) q F : Functional E 1) s)
        (G r (applyAt 1 A (0 : Fin 1) (parity s))) r := fun r => by
      convert h.hasDerivAt i q F s hs r using 1
      have e : (⟨opDerivationSmooth A (η i q F : Functional E 1) +
          (η i (q + 1) (linearTermsDifferential hA q F) : Functional E 1),
          add_mem (opDerivationSmooth_mem hA (η i q F).2 (sub_add_cancel q 1))
            (by have := (η i (q + 1) (linearTermsDifferential hA q F)).2
                simpa only [add_sub_cancel_right] using this)⟩ : linearTerms E q) =
          ⟨opDerivationSmooth A (η i q F : Functional E 1),
            opDerivationSmooth_mem hA (η i q F).2 (sub_add_cancel q 1)⟩ := Subtype.ext <| by
        have h0 : linearTermsDifferential hA q F = 0 := Subtype.ext (hclosed q)
        simp [h0]
      rw [e]
      have hd' : ∀ p (F' : linearTerms E p) q' (hq' : p + 1 = q'),
          (T (r • EuclideanSpace.single i 1) q' ⟨opDerivationSmooth A (F' : Functional E 1),
            opDerivationSmooth_mem hA F'.2 hq'⟩ : Functional E 1) =
          opDerivationSmooth A (T (r • EuclideanSpace.single i 1) p F' : Functional E 1) := by
        rintro p F' q' rfl
        exact congrArg Subtype.val (h.map_d _ p F')
      rw [hd' (q - 1) (η i q F) q (sub_add_cancel q 1), opDerivationSmooth_apply A _ hs.1]
      simp [opDerivation, G]
    rw [Pi.sub_apply, opDerivationSmooth_apply A H hs.1]
    simp only [opDerivation, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    have ht : IsTestKernel (applyAt 1 A (0 : Fin 1) (parity s)) :=
      hA.isTestKernel_applyAt 1 0 ⟨hs.1.parity,
        hs.2.mono fun x hx h0 => hx (funext fun α => by simp [parity, congrFun h0 α])⟩
    rw [hHe _ hw, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder r)
      ((hcont _ _ _ ht).intervalIntegrable 0 t), zero_smul, h.map_zero]

/-- The point set of a ball in coordinates, with a box about the centre and any of its points. -/
theorem exists_box_subset_ball (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    {x : Fin n → ℝ} (hx : x ∈ (EuclideanSpace.equiv (Fin n) ℝ) '' Metric.ball c r) :
    ∃ lo hi, x ∈ BoxCosheaf.box lo hi ∧
      (EuclideanSpace.equiv (Fin n) ℝ) c ∈ BoxCosheaf.box lo hi ∧
        BoxCosheaf.box lo hi ⊆ (EuclideanSpace.equiv (Fin n) ℝ) '' Metric.ball c r := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hlt : ‖WithLp.toLp 2 fun j => |y j - c j| + 0‖ < r := by
    rw [Metric.mem_ball, EuclideanSpace.dist_eq] at hy
    simpa [EuclideanSpace.norm_eq, Real.dist_eq] using hy
  have hc : Continuous fun δ : ℝ => ‖WithLp.toLp 2 fun j => |y j - c j| + δ‖ :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => continuous_const.add continuous_id))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.eventually (Iio_mem_nhds hlt))
  have hδ2 : ‖WithLp.toLp 2 fun j => |y j - c j| + δ / 2‖ < r :=
    hδ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith)
  refine ⟨fun j => c j - (|y j - c j| + δ / 2), fun j => c j + (|y j - c j| + δ / 2),
    BoxCosheaf.mem_box.2 fun j => ?_, BoxCosheaf.mem_box.2 fun j => ?_, fun z hz => ?_⟩
  · show _ < y j ∧ y j < _
    constructor <;> linarith [neg_abs_le (y j - c j), le_abs_self (y j - c j)]
  · show _ < c j ∧ c j < _
    constructor <;> linarith [abs_nonneg (y j - c j)]
  · refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm z, ?_, ContinuousLinearEquiv.apply_symm_apply _ z⟩
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hδ2
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    have hj := BoxCosheaf.mem_box.1 hz j
    have h0 : (0 : ℝ) ≤ |y j - c j| + δ / 2 := by positivity
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [show ((EuclideanSpace.equiv (Fin n) ℝ).symm z) j = z j from rfl]
    exact sq_le_sq' (by linarith [hj.1]) (by linarith [hj.2])

variable {c c' : EuclideanSpace ℝ (Fin n)} {r r' : ℝ}

/-- The complexes of families of linear functionals on nested balls have the same homology. -/
theorem isQuasiInclusion_ball (h : IsTrivialisedAction hA T η)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) (hr : 0 < r) (hr' : 0 < r')
    (hsub : Metric.ball c r ⊆ Metric.ball c' r') :
    BoxCosheaf.IsQuasiInclusion (linearDifferential hA)
      ((linearPart E ((EuclideanSpace.equiv (Fin n) ℝ) '' Metric.ball c r)).comap
        (linearPart E (univ : Set (Fin n → ℝ))).subtype)
      ((linearPart E ((EuclideanSpace.equiv (Fin n) ℝ) '' Metric.ball c' r')).comap
        (linearPart E (univ : Set (Fin n → ℝ))).subtype) := by
  have hop : ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      IsOpen ((EuclideanSpace.equiv (Fin n) ℝ) '' Metric.ball c r) :=
    fun c r => (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hconn : ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      IsPreconnected ((EuclideanSpace.equiv (Fin n) ℝ) '' Metric.ball c r) := fun c r =>
    (convex_ball c r).isPreconnected.image _
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.continuousOn
  exact BoxCosheaf.isQuasiInclusion_of_subset (isCompactCosheaf_linearPart hA hA2)
    h.isTranslationTrivial (hop c r) (hconn c r) ⟨c, Metric.mem_ball_self hr, rfl⟩
    (fun x hx => exists_box_subset_ball c hx) (hop c' r') (hconn c' r')
    ⟨c', Metric.mem_ball_self hr', rfl⟩ (fun x hx => exists_box_subset_ball c' hx)
    (image_mono hsub)

/-- A closed linear functional on a ball is homologous in it to one on a smaller ball. -/
theorem exists_homologous_ball (h : IsTrivialisedAction hA T η)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) (hr : 0 < r) (hr' : 0 < r')
    (hsub : Metric.ball c r ⊆ Metric.ball c' r') {p q : ℤ} (hpq : p + 1 = q) {F : Functional E 1}
    (hF : F ∈ observableTerms E 1 (Metric.ball c' r') q) (hFd : opDerivationSmooth A F = 0) :
    ∃ G ∈ observableTerms E 1 (Metric.ball c r) q, opDerivationSmooth A G = 0 ∧
      ∃ H ∈ observableTerms E 1 (Metric.ball c' r') p, F - G = opDerivationSmooth A H := by
  have hpre : ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      coordPreimage ((EuclideanSpace.equiv (Fin n) ℝ) '' Metric.ball c r) = Metric.ball c r :=
    fun c r => (EuclideanSpace.equiv (Fin n) ℝ).injective.preimage_image _
  let a : linearPart E (univ : Set (Fin n → ℝ)) := ⟨Pi.single q F, fun j => by
    rcases eq_or_ne j q with rfl | hj
    · simpa [coordPreimage] using observableTerms_mono (subset_univ _) hF
    · simp [hj]⟩
  obtain ⟨b, hb, hdb, w, hw, hab⟩ := (h.isQuasiInclusion_ball hA2 hr hr' hsub).surj a
    (fun j => by
      rw [hpre]
      rcases eq_or_ne j q with rfl | hj
      · simpa [a] using hF
      · simp [a, hj])
    (Subtype.ext <| funext fun j => by
      rcases eq_or_ne (j - 1) q with hj | hj
      · simp [linearDifferential, a, hj, hFd]
      · simp [linearDifferential, a, hj])
  refine ⟨b.1 q, by simpa [hpre] using hb q, ?_, w.1 p, by simpa [hpre] using hw p, ?_⟩
  · simpa [linearDifferential] using congrFun (congrArg Subtype.val hdb) (q + 1)
  · subst hpq
    simpa [linearDifferential, a] using congrFun (congrArg Subtype.val hab) (p + 1)

/-- A linear functional on the smaller ball which is exact on the larger one is exact on the
smaller one. -/
theorem exists_boundary_ball (h : IsTrivialisedAction hA T η)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) (hr : 0 < r) (hr' : 0 < r')
    (hsub : Metric.ball c r ⊆ Metric.ball c' r') {p q : ℤ} (hpq : p + 1 = q) {F G : Functional E 1}
    (hF : F ∈ observableTerms E 1 (Metric.ball c r) q)
    (hG : G ∈ observableTerms E 1 (Metric.ball c' r') p) (hFG : opDerivationSmooth A G = F) :
    ∃ H ∈ observableTerms E 1 (Metric.ball c r) p, opDerivationSmooth A H = F := by
  have hpre : ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      coordPreimage ((EuclideanSpace.equiv (Fin n) ℝ) '' Metric.ball c r) = Metric.ball c r :=
    fun c r => (EuclideanSpace.equiv (Fin n) ℝ).injective.preimage_image _
  let w : linearPart E (univ : Set (Fin n → ℝ)) := ⟨Pi.single p G, fun j => by
    rcases eq_or_ne j p with rfl | hj
    · simpa [coordPreimage] using observableTerms_mono (subset_univ _) hG
    · simp [hj]⟩
  have hdw : ∀ j, (linearDifferential hA w).1 j = if j = q then F else 0 := fun j => by
    by_cases hj : j = q
    · subst hj
      simp [linearDifferential, w, show j - 1 = p by omega, hFG]
    · simp [linearDifferential, w, hj, show j - 1 ≠ p by omega]
  obtain ⟨u, hu, hua⟩ := (h.isQuasiInclusion_ball hA2 hr hr' hsub).inj (linearDifferential hA w)
    (fun j => by
      rw [hpre, Submodule.coe_subtype, hdw]
      split_ifs with hj
      · exact hj ▸ hF
      · exact zero_mem _)
    ((isCompactCosheaf_linearPart hA hA2).d_d w) w
    (fun j => by
      rw [hpre]
      rcases eq_or_ne j p with rfl | hj
      · simpa [w] using hG
      · simp [w, hj])
    rfl
  refine ⟨u.1 p, by simpa [hpre] using hu p, ?_⟩
  have e := congrFun (congrArg Subtype.val hua) q
  rw [hdw, if_pos rfl] at e
  simpa [linearDifferential, show q - 1 = p by omega] using e

end IsTrivialisedAction

end BVTheory
