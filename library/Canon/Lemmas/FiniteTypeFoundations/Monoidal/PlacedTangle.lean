/-
Framed tangles in the cube and their images under horizontal maps.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.Knot.GaussLinking
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Framed tangles given in the cube

A horizontal smooth map increasing in the first coordinate carries a framed curve with a tube to
another one.  Curves in the cube with disjoint tubes and the standard ends form a framed tangle,
in the box of width and height two.

## Main results

* `FiniteTypeFoundations.fderiv_horizontalMap`.
* `FiniteTypeFoundations.IsTubeAlong.comp_horizontalMap`.
* `FiniteTypeFoundations.exists_framedTangle_of_tubes`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ}

/-- The linear part of the map of a box to the cube, as a continuous linear map. -/
def boxLinear (T : TangleB (g + f) k) : ℝ × ℝ × ℝ →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := boxToCubeLinear T
      map_add' := fun v w => space_ext
        (show 2 * (v.1 + w.1) / T.width = 2 * v.1 / T.width + 2 * w.1 / T.width by ring)
        (show v.2.1 + w.2.1 = v.2.1 + w.2.1 from rfl)
        (show 2 * (v.2.2 + w.2.2) / T.height = 2 * v.2.2 / T.height + 2 * w.2.2 / T.height by ring)
      map_smul' := fun c v => space_ext
        (show 2 * (c * v.1) / T.width = c * (2 * v.1 / T.width) by ring)
        (show c * v.2.1 = c * v.2.1 from rfl)
        (show 2 * (c * v.2.2) / T.height = c * (2 * v.2.2 / T.height) by ring) }

theorem boxLinear_apply (T : TangleB (g + f) k) (v : ℝ × ℝ × ℝ) :
    boxLinear T v = boxToCubeLinear T v := rfl

/-- The linear part of the map of a box to the cube is injective. -/
theorem boxLinear_injective (T : TangleB (g + f) k) : Function.Injective (boxLinear T) :=
  fun v w e => by
    have h0 : 2 * v.1 / T.width = 2 * w.1 / T.width := congrArg (fun p : Space => p 0) e
    have h1 : v.2.1 = w.2.1 := congrArg (fun p : Space => p 1) e
    have h2 : 2 * v.2.2 / T.height = 2 * w.2.2 / T.height := congrArg (fun p : Space => p 2) e
    have := T.width_pos.ne'
    have := T.height_pos.ne'
    field_simp at h0 h2
    exact Prod.ext (by linarith) (Prod.ext h1 (by linarith))

/-- The map of a box to the cube is affine. -/
theorem boxToCube_eq (T : TangleB (g + f) k) (q : ℝ × ℝ × ℝ) :
    boxToCube T q = boxLinear T q + !₂[-1, 0, -1] :=
  space_ext (show 2 * q.1 / T.width - 1 = 2 * q.1 / T.width + -1 by ring)
    (show q.2.1 = q.2.1 + 0 by ring)
    (show 2 * q.2.2 / T.height - 1 = 2 * q.2.2 / T.height + -1 by ring)

/-- A curve in a box becomes a curve in the cube. -/
theorem contDiff_boxToCube_comp (T : TangleB (g + f) k) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ fun t => boxToCube T (γ t) := by
  simp only [boxToCube_eq]
  exact ((boxLinear T).contDiff.comp hγ).add contDiff_const

/-- Velocities go by the linear part. -/
theorem deriv_boxToCube_comp (T : TangleB (g + f) k) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun t => boxToCube T (γ t)) t = boxLinear T (deriv γ t) := by
  simp only [boxToCube_eq]
  exact (((boxLinear T).hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiable (by norm_num) t).hasDerivAt).add_const _).deriv

/-- A horizontal map `(x, y, z) ↦ (φ (x, z), y, z)`. -/
def horizontalMap (φ : ℝ × ℝ → ℝ) (q : Space) : Space :=
  !₂[φ (q 0, q 2), q 1, q 2]

theorem contDiff_horizontalMap {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (horizontalMap φ) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hφ.comp ((contDiff_euclidean.1 contDiff_id 0).prodMk (contDiff_euclidean.1 contDiff_id 2))
  · exact contDiff_euclidean.1 contDiff_id 1
  · exact contDiff_euclidean.1 contDiff_id 2

/-- **The differential of a horizontal map** keeps the last two coordinates and stretches the
first axis by the partial derivative. -/
theorem fderiv_horizontalMap {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q v : Space) :
    fderiv ℝ (horizontalMap φ) q v 1 = v 1 ∧ fderiv ℝ (horizontalMap φ) q v 2 = v 2 ∧
      (v 2 = 0 →
        fderiv ℝ (horizontalMap φ) q v 0 = deriv (fun t => φ (t, q 2)) (q 0) * v 0) := by
  have hΦ : HasFDerivAt (horizontalMap φ) (fderiv ℝ (horizontalMap φ) q) q :=
    ((contDiff_horizontalMap hφ).differentiable (by norm_num) q).hasFDerivAt
  let p : Fin 3 → Space →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hp : ∀ i, HasFDerivAt (fun x => horizontalMap φ x i)
      ((p i).comp (fderiv ℝ (horizontalMap φ) q)) q := fun i => (p i).hasFDerivAt.comp q hΦ
  refine ⟨DFunLike.congr_fun ((hp 1).unique (p 1).hasFDerivAt) v,
    DFunLike.congr_fun ((hp 2).unique (p 2).hasFDerivAt) v, fun hv => ?_⟩
  have hd : HasFDerivAt φ (fderiv ℝ φ (q 0, q 2)) (q 0, q 2) :=
    (hφ.differentiable (by norm_num) _).hasFDerivAt
  have e := DFunLike.congr_fun
    ((hp 0).unique (hd.comp q ((p 0).hasFDerivAt.prodMk (p 2).hasFDerivAt))) v
  refine e.trans ?_
  show fderiv ℝ φ (q 0, q 2) (v 0, v 2) = _
  have h1 : HasDerivAt (fun t : ℝ => φ (t, q 2)) (fderiv ℝ φ (q 0, q 2) (1, 0)) (q 0) :=
    hd.comp_hasDerivAt (q 0) ((hasDerivAt_id' (q 0)).prodMk (hasDerivAt_const (q 0) (q 2)))
  rw [h1.deriv, hv, show ((v 0, 0) : ℝ × ℝ) = v 0 • ((1, 0) : ℝ × ℝ) by simp, map_smul,
    smul_eq_mul, mul_comm]

/-- An increasing horizontal map has injective differentials. -/
theorem fderiv_horizontalMap_injective {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {q : Space}
    (hd : deriv (fun t => φ (t, q 2)) (q 0) ≠ 0) :
    Function.Injective (fderiv ℝ (horizontalMap φ) q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨h1, h2, h0⟩ := fderiv_horizontalMap hφ q v
  rw [hv] at h1 h2 h0
  have hv2 : v 2 = 0 := h2.symm
  exact space_ext ((mul_eq_zero.1 (h0 hv2).symm).resolve_left hd) h1.symm hv2

/-- The frame at the ends is kept. -/
theorem fderiv_horizontalMap_end {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : Space) :
    fderiv ℝ (horizontalMap φ) q !₂[0, -1, 0] = !₂[0, -1, 0] := by
  obtain ⟨h1, h2, h0⟩ := fderiv_horizontalMap hφ q !₂[0, -1, 0]
  exact space_ext ((h0 rfl).trans (mul_zero _)) h1 h2

/-- **Tubes go along.**  A horizontal map carries a tube along a framed curve to a tube along its
image. -/
theorem IsTubeAlong.comp_horizontalMap {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {γ v : ℝ → Space}
    (hγ : ContDiff ℝ ∞ γ) {s : Set ℝ} {K : ℝ × ℂ → Space} (hK : IsTubeAlong γ v s K) :
    IsTubeAlong (horizontalMap φ ∘ γ) (fun t => fderiv ℝ (horizontalMap φ) (γ t) (v t)) s
      (horizontalMap φ ∘ K) := by
  have hΦ := contDiff_horizontalMap hφ
  refine ⟨hΦ.comp hK.1, fun t ht => ?_⟩
  obtain ⟨h0, c, d, hc, e⟩ := hK.2 t ht
  refine ⟨congrArg (horizontalMap φ) h0, c, d, hc, ?_⟩
  rw [fderiv_comp (t, (0 : ℂ)) (hΦ.differentiable (by norm_num) _)
      (hK.1.differentiable (by norm_num) _), ContinuousLinearMap.comp_apply, e, h0,
    map_add, map_smul, map_smul,
    fderiv_comp_deriv t (hΦ.differentiable (by norm_num) _) (hγ.differentiable (by norm_num) _)]

/-- The first coordinates of the ends lie inside. -/
theorem abs_endPoint_zero_lt (a : ArcIndex g f) (b : Bool) :
    |(endPoint a b 0 : Space) 0| < 1 ∧ (endPoint a b 0 : Space) 1 = 0 ∧
      ((endPoint a b 0 : Space) 2 = 1 ∨ (endPoint a b 0 : Space) 2 = -1) := by
  have key : ∀ {n : ℕ} (j : Fin n) (top l : Bool),
      |(footFacePoint top j l 0 : Space) 0| < 1 ∧ (footFacePoint top j l 0 : Space) 1 = 0 ∧
        ((footFacePoint top j l 0 : Space) 2 = 1 ∨ (footFacePoint top j l 0 : Space) 2 = -1) := by
    intro n j top l
    rw [coe_footFacePoint top j l (by norm_num)]
    refine ⟨abs_zero_lt_one (i := j) ?_, by simp [handlePoint], ?_⟩
    · rw [handleCoord_handlePoint, sub_self, add_zero]
      cases l <;> simp <;> norm_num [abs_lt]
    · cases top <;> simp [handlePoint, faceHeight]
  rcases a with j | j
  · rw [endPoint_inl]; exact key _ _ _
  · rw [endPoint_inr]; exact key _ _ _

/-- **Framed curves in the cube form a tangle.**  Curves with disjoint tubes, those of the arcs
ending in the standard discs, are the components of a framed tangle in the box of width and height
two, whose tubes they are. -/
theorem exists_framedTangle_of_tubes (γ v : ArcIndex g f → ℝ → Space)
    (δ u : Fin k → ℝ → Space) (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space)
    (hγ : ∀ a, ContDiff ℝ ∞ (γ a)) (hv : ∀ a, ContDiff ℝ ∞ (v a))
    (hδ : ∀ j, ContDiff ℝ ∞ (δ j)) (hu : ∀ j, ContDiff ℝ ∞ (u j))
    (hγd : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ a) t ≠ 0) (hδd : ∀ j t, deriv (δ j) t ≠ 0)
    (hvt : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, v a t ≠ c • deriv (γ a) t)
    (hut : ∀ j t, ∀ c : ℝ, u j t ≠ c • deriv (δ j) t)
    (hv0 : ∀ a, v a 0 = !₂[0, -1, 0]) (hv1 : ∀ a, v a 1 = !₂[0, -1, 0])
    (hδp : ∀ j, Function.Periodic (δ j) 1) (hup : ∀ j, Function.Periodic (u j) 1)
    (hK : ∀ a, IsTubeAlong (γ a) (v a) (Icc 0 1) (K a))
    (hJ : ∀ j, IsTubeAlong (δ j) (u j) univ (J j))
    (hend : ∀ a w, ‖w‖ ≤ 2 → K a (0, w) = (endPoint a false w : Space) ∧
      K a (1, w) = (endPoint a true w : Space))
    (hKin : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 → K a (t, w) ∈ openCube)
    (hJin : ∀ j t w, ‖w‖ ≤ 2 → J j (t, w) ∈ openCube ∧ J j (t + 1, w) = J j (t, w))
    (hKinj : InjOn (fun p : ArcIndex g f × ℝ × ℂ => K p.1 p.2)
      {p | p.2.1 ∈ Icc 0 1 ∧ ‖p.2.2‖ ≤ 2})
    (hJinj : InjOn (fun p : Fin k × ℝ × ℂ => J p.1 p.2) {p | p.2.1 ∈ Ico 0 1 ∧ ‖p.2.2‖ ≤ 2})
    (hKJ : ∀ a j t w t' w', t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 → ‖w'‖ ≤ 2 →
      K a (t, w) ≠ J j (t', w')) :
    ∃ S : FramedTangleB (g + f) k, AreTubesOf S K J ∧
      (∀ j, S.circle j = fun t => Knot.coords3 (δ j t) + (1, 0, 1)) ∧
      (∀ j, S.circleFrame j = fun t => Knot.coords3 (u j t)) ∧ S.width = 2 ∧ S.height = 2 ∧
      ∀ a, S.arc (finSumFinEquiv a) = (fun t => Knot.coords3 (γ a t) + (1, 0, 1)) ∧
        S.arcFrame (finSumFinEquiv a) = fun t => Knot.coords3 (v a t) := by
  have hsm : ∀ {c : ℝ → Space}, ContDiff ℝ ∞ c →
      ContDiff ℝ ∞ fun t => Knot.coords3 (c t) + ((1, 0, 1) : ℝ × ℝ × ℝ) :=
    fun hc => (Knot.coords3.contDiff.comp hc).add contDiff_const
  have hder : ∀ {c : ℝ → Space}, ContDiff ℝ ∞ c → ∀ t,
      deriv (fun t => Knot.coords3 (c t) + ((1, 0, 1) : ℝ × ℝ × ℝ)) t =
        Knot.coords3 (deriv c t) := fun hc t =>
    ((Knot.coords3.hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by norm_num) t).hasDerivAt).add_const _).deriv
  have hopen : ∀ {p : Space}, p ∈ openCube →
      Knot.coords3 p + ((1, 0, 1) : ℝ × ℝ × ℝ) ∈ TangleB.openBox 2 2 := fun {p} hp => by
    obtain ⟨h0, h1, h2⟩ := hp
    rw [abs_lt] at h0 h1 h2
    show 0 < p 0 + 1 ∧ p 0 + 1 < 2 ∧ -1 < p 1 + 0 ∧ p 1 + 0 < 1 ∧ 0 < p 2 + 1 ∧ p 2 + 1 < 2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hends : ∀ (a : ArcIndex g f) b,
      Knot.coords3 (endPoint a b 0 : Space) + ((1, 0, 1) : ℝ × ℝ × ℝ) ∈
      TangleB.endLines 2 2 := fun a b => by
    obtain ⟨h0, h1, h2⟩ := abs_endPoint_zero_lt a b
    rw [abs_lt] at h0
    show 0 < (endPoint a b 0 : Space) 0 + 1 ∧ (endPoint a b 0 : Space) 0 + 1 < 2 ∧
      (endPoint a b 0 : Space) 1 + 0 = 0 ∧
      ((endPoint a b 0 : Space) 2 + 1 = 0 ∨ (endPoint a b 0 : Space) 2 + 1 = 2)
    refine ⟨by linarith, by linarith, by rw [h1, add_zero], ?_⟩
    rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num
  have h20 : ‖(0 : ℂ)‖ ≤ 2 := by norm_num
  have hγK : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, γ a t = K a (t, 0) := fun a t ht => ((hK a).2 t ht).1.symm
  have hδJ : ∀ j t, δ j t = J j (t, 0) := fun j t => ((hJ j).2 t (mem_univ t)).1.symm
  have hinj : ∀ {p q : Space},
      Knot.coords3 p + ((1, 0, 1) : ℝ × ℝ × ℝ) = Knot.coords3 q + (1, 0, 1) → p = q :=
    fun h => Knot.coords3_injective (add_right_cancel h)
  let e := (finSumFinEquiv : ArcIndex g f ≃ Fin (g + f)).symm
  let S : FramedTangleB (g + f) k :=
    { width := 2
      height := 2
      width_pos := two_pos
      height_pos := two_pos
      arc := fun i t => Knot.coords3 (γ (e i) t) + (1, 0, 1)
      circle := fun j t => Knot.coords3 (δ j t) + (1, 0, 1)
      arc_contDiff := fun i => hsm (hγ _)
      circle_contDiff := fun j => hsm (hδ j)
      circle_periodic := fun j t => by simp only [hδp j t]
      arc_deriv_ne_zero := fun i t ht h => hγd (e i) t ht
        (Knot.coords3_injective ((((hder (hγ _) t).symm.trans h)).trans (map_zero _).symm))
      circle_deriv_ne_zero := fun j t h => hδd j t
        (Knot.coords3_injective ((((hder (hδ _) t).symm.trans h)).trans (map_zero _).symm))
      arc_injective := fun i i' t ht t' ht' h => by
        have h' := hinj h
        rw [hγK _ t ht, hγK _ t' ht'] at h'
        have := hKinj (x₁ := (e i, t, 0)) ⟨ht, h20⟩ (x₂ := (e i', t', 0)) ⟨ht', h20⟩ h'
        exact ⟨e.injective (congrArg Prod.fst this),
          congrArg (fun p : ArcIndex g f × ℝ × ℂ => p.2.1) this⟩
      circle_injective := fun j j' t ht t' ht' h => by
        have h' := hinj h
        rw [hδJ, hδJ] at h'
        have := hJinj (x₁ := (j, t, 0)) ⟨ht, h20⟩ (x₂ := (j', t', 0)) ⟨ht', h20⟩ h'
        exact ⟨congrArg Prod.fst this, congrArg (fun p : Fin k × ℝ × ℂ => p.2.1) this⟩
      arc_ne_circle := fun i j t ht t' h => by
        have h' := hinj h
        rw [hγK _ t ht, hδJ] at h'
        exact hKJ _ j t 0 t' 0 ht h20 h20 h'
      arc_mem_openBox := fun i t ht => hopen (by
        rw [hγK _ t (Ioo_subset_Icc_self ht)]; exact hKin _ t ht 0 h20)
      circle_mem_openBox := fun j t => hopen (by rw [hδJ]; exact (hJin j t 0 h20).1)
      arc_zero_mem := fun i => by
        rw [hγK _ 0 ⟨le_rfl, zero_le_one⟩, (hend _ 0 h20).1]; exact hends _ _
      arc_one_mem := fun i => by
        rw [hγK _ 1 ⟨zero_le_one, le_rfl⟩, (hend _ 0 h20).2]; exact hends _ _
      arcFrame := fun i t => Knot.coords3 (v (e i) t)
      circleFrame := fun j t => Knot.coords3 (u j t)
      arcFrame_not_tangent := fun i t ht c h => hvt (e i) t ht c (Knot.coords3_injective
        (by rw [map_smul, ← hder (hγ _) t]; exact h))
      arcFrame_zero := fun i => by simp only [hv0]; rfl
      arcFrame_one := fun i => by simp only [hv1]; rfl
      arcFrame_contDiff := fun i => Knot.coords3.contDiff.comp (hv _)
      circleFrame_not_tangent := fun j t c h => hut j t c (Knot.coords3_injective
        (by rw [map_smul, ← hder (hδ _) t]; exact h))
      circleFrame_periodic := fun j t => by simp only [hup j t]
      circleFrame_contDiff := fun j => Knot.coords3.contDiff.comp (hu j) }
  have hback : ∀ p : Space, boxToCube S.toTangleB (Knot.coords3 p + (1, 0, 1)) = p := fun p =>
    space_ext (show 2 * (p 0 + 1) / 2 - 1 = p 0 by ring) (show p 1 + 0 = p 1 by ring)
      (show 2 * (p 2 + 1) / 2 - 1 = p 2 by ring)
  have hbackLinear : ∀ p : Space, boxToCubeLinear S.toTangleB (Knot.coords3 p) = p := fun p =>
    space_ext (show 2 * p 0 / 2 = p 0 by ring) (show p 1 = p 1 from rfl)
      (show 2 * p 2 / 2 = p 2 by ring)
  refine ⟨S, ⟨fun a => ?_, fun j => ?_, hend, hKin, hJin, hKinj, hJinj, hKJ⟩, fun j => rfl,
    fun j => rfl, rfl, rfl, fun a => ?_⟩
  · have ha : e (finSumFinEquiv a) = a := Equiv.symm_apply_apply _ _
    simp only [S, ha] at hback hbackLinear ⊢
    simpa only [hback, hbackLinear] using hK a
  · simp only [S] at hback hbackLinear ⊢
    simpa only [hback, hbackLinear] using hJ j
  · simp only [S, show e (finSumFinEquiv a) = a from Equiv.symm_apply_apply _ _, and_self]

end FiniteTypeFoundations

end
