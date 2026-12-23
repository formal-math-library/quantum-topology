/-
The chart of a bordism around an upright square in the chart of a tetrahedron.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.Proofs.Local.RowMove
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.ShortLeg
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Upright

/-!
# Charts around upright squares

The prism over an upright square keeps the orientation of space, and when the rows are counted
from the top it reverses it.  Composed with a coordinate map that is regular at the square with
that orientation it is an orientation preserving chart around the square, seen from the front
without repetition there.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.rowFlip`: rows counted from the bottom or from the top.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_squareChart`: the chart.
* `FieldTheoryResults.Orbifold.Rigidity.mfderiv_squareChart`: its differential.
-/

open Set Filter Function RibbonGraphB DefectTQFT DefectTQFT.DualModel DGGPR DGGPR.Spanning
open scoped Manifold ContDiff Topology
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The rows of the prism counted from the bottom, or from the top. -/
def rowFlip (pos : Bool) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, if pos then x.2.1 else 1 - x.2.1, x.2.2)

/-- Counting rows is smooth. -/
theorem contDiff_rowFlip (pos : Bool) : ContDiff ℝ ∞ (rowFlip pos) := by
  unfold rowFlip
  cases pos <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

/-- The sign of the sense in which rows are counted. -/
theorem hasFDerivAt_rowFlip (pos : Bool) (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (rowFlip pos)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((outward pos • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => if pos then y.2.1 else 1 - y.2.1)
      (outward pos • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := x)).fst
    cases pos
    · simp only [Bool.false_eq_true, if_false]
      exact (h.const_sub 1).congr_fderiv (by ext <;> simp [outward])
    · simpa [outward] using h
  exact hasFDerivAt_fst.prodMk (h1.prodMk hasFDerivAt_snd.snd)

/-- **The frame of a prism over an upright square is positive**, and with the rows counted from the
top negative. -/
theorem det3_prism_rowFlip {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) (pos : Bool)
    (x : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (prism κ ∘ rowFlip pos) x (1, 0, 0))
        (fderiv ℝ (prism κ ∘ rowFlip pos) x (0, 1, 0))
        (fderiv ℝ (prism κ ∘ rowFlip pos) x (0, 0, 1)) =
      outward pos * (front 0).1 *
        ((frontView (fderiv ℝ κ ((rowFlip pos x).1, (rowFlip pos x).2.1) (1, 0))).1 *
            (frontView (fderiv ℝ κ ((rowFlip pos x).1, (rowFlip pos x).2.1) (0, 1))).2 -
          (frontView (fderiv ℝ κ ((rowFlip pos x).1, (rowFlip pos x).2.1) (0, 1))).1 *
            (frontView (fderiv ℝ κ ((rowFlip pos x).1, (rowFlip pos x).2.1) (1, 0))).2) := by
  set y := rowFlip pos x
  have h1 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1)) horizontal y := horizontal.hasFDerivAt
  have h2 : HasFDerivAt κ (fderiv ℝ κ (y.1, y.2.1)) (y.1, y.2.1) :=
    (hκ.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2 • front 0)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (front 0)) y :=
    (hasFDerivAt_snd.comp _ hasFDerivAt_snd).smul_const _
  have hp : HasFDerivAt (prism κ) _ y := (h2.comp y h1).add h3
  rw [(hp.comp x (hasFDerivAt_rowFlip pos x)).fderiv]
  obtain ⟨f1, f3⟩ := Prod.ext_iff.1 frontView_front
  simp only [frontView_apply, Prod.fst_zero, Prod.snd_zero] at f1 f3
  have e : fderiv ℝ κ (y.1, y.2.1) ((0 : ℝ), outward pos) =
      outward pos • fderiv ℝ κ (y.1, y.2.1) ((0 : ℝ), (1 : ℝ)) := by
    rw [← map_smul]
    simp
  simp [det3, horizontal_apply, frontView_apply, e, f3, eq_neg_of_add_eq_zero_right f1,
    show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
  ring

/-- The front points to the right. -/
theorem front_fst_pos : 0 < (front 0).1 := by
  simp [front, angle_eq_middle (show |(0 : ℝ)| ≤ 1 / 10 by norm_num)]

variable {κ : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Seen from the front an upright square has positive determinant. -/
theorem IsUprightSquare.frontView_det_pos (hκ : IsUprightSquare κ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    0 < (frontView (fderiv ℝ κ q (1, 0))).1 * (frontView (fderiv ℝ κ q (0, 1))).2 -
      (frontView (fderiv ℝ κ q (0, 1))).1 * (frontView (fderiv ℝ κ q (1, 0))).2 := by
  set M := frontView.comp (fderiv ℝ κ q)
  have hM : ∀ a b : ℝ, M (a, b) = a • M (1, 0) + b • M (0, 1) := fun a b => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hup : ∀ a b : ℝ, (a, b) ≠ 0 → 0 < a * (M (a, b)).1 + b * (M (a, b)).2 :=
    fun a b h => hκ.upright q hq _ h
  have h1 := hup 1 0 (by simp)
  have h2 := hup (-((M (0, 1)).1 + (M (1, 0)).2)) (2 * (M (1, 0)).1) fun e => by
    simp at h1 e
    linarith [e.2]
  simp only [hM (-_) (2 * _), Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h2
  simp only [one_mul, zero_mul, add_zero] at h1
  have h3 : 0 < 4 * (M (1, 0)).1 * (M (0, 1)).2 - ((M (0, 1)).1 + (M (1, 0)).2) ^ 2 :=
    pos_of_mul_pos_right (by linear_combination h2) h1.le
  show 0 < (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2
  linarith [sq_nonneg ((M (0, 1)).1 - (M (1, 0)).2)]

/-- The prism over an upright square carries the orientation of space to that of the sense of its
rows at the square. -/
theorem IsUprightSquare.preservesAt_prism (hκ : IsUprightSquare κ) (pos : Bool)
    {x : ℝ × ℝ × ℝ} (hx : ((rowFlip pos x).1, (rowFlip pos x).2.1) ∈ unitSquare) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (if pos then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (prism κ ∘ rowFlip pos) x := by
  have hd := det3_prism_rowFlip hκ.contDiff pos x
  have hm := mul_pos front_fst_pos (hκ.frontView_det_pos hx)
  cases pos
  · simp only [Bool.false_eq_true, if_false]
    rw [mul_assoc, show outward false = -1 from rfl, neg_one_mul] at hd
    refine (Manifold.Orientation.preservesAt_or_neg _ _ ?_).resolve_left fun h =>
      (det3_pos_of_preservesAt h).not_ge (hd.trans_le (neg_nonpos.2 hm.le))
    rw [mfderiv_eq_fderiv]
    have hinj : Injective (fderiv ℝ (prism κ ∘ rowFlip false) x) := by
      set L := fderiv ℝ (prism κ ∘ rowFlip false) x
      have hneg := injective_of_det3_pos (-L) (by
        have h : det3 ((-L) (1, 0, 0)) ((-L) (0, 1, 0)) ((-L) (0, 0, 1)) =
            -det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) := by
          simp [det3]
          ring
        rw [h, hd, neg_neg]
        exact hm)
      exact fun u v e => hneg (by simp [e])
    exact ⟨hinj, (fderiv ℝ (prism κ ∘ rowFlip false) x :
      (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ).injective_iff_surjective.1 hinj⟩
  · simp only [if_true]
    rw [mul_assoc, show outward true = 1 from rfl, one_mul] at hd
    exact preservesAt_space_of_det3_pos (hd ▸ hm)

/-- Seen from the front an upright square is a local diffeomorphism of the plane. -/
theorem IsUprightSquare.isLocalDiffeomorphAt_frontView (hκ : IsUprightSquare κ) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => frontView (κ q)) q := by
  have hc : ContDiff ℝ ∞ fun q => frontView (κ q) := frontView.contDiff.comp hκ.contDiff
  have hd : fderiv ℝ (fun q => frontView (κ q)) q = frontView.comp (fderiv ℝ κ q) :=
    (frontView.hasFDerivAt.comp q (hκ.contDiff.differentiable (by simp) q).hasFDerivAt).fderiv
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hc.contMDiff.contMDiffAt)
    ?_
  rw [mfderiv_eq_fderiv, hd]
  have hinj : Injective (frontView.comp (fderiv ℝ κ q)) :=
    (injective_iff_map_eq_zero _).2 fun z hz => by_contra fun hne => by
      have h := hκ.upright q hq z hne
      rw [show frontView (fderiv ℝ κ q z) = 0 from hz] at h
      simp at h
  exact ⟨hinj, (frontView.comp (fderiv ℝ κ q) :
    (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ).injective_iff_surjective.1 hinj⟩

section Chart

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {φ : ℝ × ℝ × ℝ → X}

/-- A local diffeomorphism is injective near the point. -/
theorem exists_injOn_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E' H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
    {f : E → Y} {p : E} (h : IsLocalDiffeomorphAt 𝓘(ℝ, E) J ∞ f p) :
    ∃ u ∈ 𝓝 p, InjOn f u := by
  obtain ⟨Φ, hp, he⟩ := h
  exact ⟨Φ.source, Φ.open_source.mem_nhds hp, fun a ha b hb e =>
    Φ.toPartialEquiv.injOn ha hb (by rw [← he ha, ← he hb]; exact e)⟩

omit [T2Space X] [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- A local diffeomorphism is one at all near points. -/
theorem eventually_isLocalDiffeomorphAt {p : ℝ × ℝ × ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ p) :
    ∀ᶠ y in 𝓝 p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ y := by
  obtain ⟨Φ, hp, he⟩ := h
  filter_upwards [Φ.open_source.mem_nhds hp] with y hy
  exact ⟨Φ, hy, he⟩

/-- **The chart around an upright square** in coordinates regular at it. -/
theorem exists_squareChart (hκ : IsUprightSquare κ) (pos : Bool)
    (hinj : InjOn (φ ∘ κ) unitSquare)
    (hreg : ∀ q ∈ unitSquare, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ (κ q) ∧
      (if pos then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          o φ (κ q)) :
    ∃ O : Set (ℝ × ℝ × ℝ),
      IsSpaceChart o (fun x => φ (prism κ (rowFlip pos x))) O ∧
      (∀ q ∈ unitSquare, (q.1, q.2, (0 : ℝ)) ∈ O) ∧
      (∀ x ∈ O,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ (prism κ (rowFlip pos x)) ∧
        (if pos then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            o φ (prism κ (rowFlip pos x))) ∧
      InjOn φ ((fun x => prism κ (rowFlip pos x)) '' O) ∧
      ∀ x ∈ O, ∀ q ∈ unitSquare, frontView (prism κ (rowFlip pos x)) = frontView (κ q) →
        q = ((rowFlip pos x).1, (rowFlip pos x).2.1) := by
  set σ := if pos then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
    else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation with hσ
  set P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := prism κ ∘ rowFlip pos with hPdef
  have hPs : ContDiff ℝ ∞ P := (contDiff_prism hκ.contDiff).comp (contDiff_rowFlip pos)
  set K := (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) '' unitSquare
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKq : ∀ x ∈ K, ((rowFlip pos x).1, (rowFlip pos x).2.1) ∈ unitSquare ∧
      P x = κ ((rowFlip pos x).1, (rowFlip pos x).2.1) := by
    rintro _ ⟨q, ⟨ha, hb⟩, rfl⟩
    refine ⟨⟨ha, ?_⟩, by simp [hPdef, prism, rowFlip]⟩
    cases pos <;> simp only [rowFlip, Bool.false_eq_true, if_false, if_true]
    · exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · exact hb
  -- the points where everything is regular
  set S := {x | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ (P x) ∧
    σ.PreservesAt o φ (P x) ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt σ P x} with hS
  set U := interior S
  have hU : IsOpen U := isOpen_interior
  have hKU : K ⊆ U := fun x hx => by
    obtain ⟨hq, hPx⟩ := hKq x hx
    obtain ⟨h1, h2⟩ := hreg _ hq
    rw [← hPx] at h1 h2
    refine mem_interior_iff_mem_nhds.2 ((hPs.continuous.continuousAt.eventually
      ((eventually_isLocalDiffeomorphAt h1).and
        (h2.eventually (h1.contMDiffAt.of_le (by simp))))).and
      ((hκ.preservesAt_prism pos hq).eventually
        (hPs.contMDiff.contMDiffAt.of_le (by simp))) |>.mono fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩)
  have hU' : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ (P x) ∧
      σ.PreservesAt o φ (P x) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt σ P x :=
    fun x hx => (interior_subset hx : x ∈ S)
  have hχs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (φ ∘ P) U := fun x hx =>
    ((hU' x hx).1.contMDiffAt.comp x hPs.contMDiff.contMDiffAt).contMDiffWithinAt
  have hχp : ∀ x ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o (φ ∘ P) x := fun x hx => (hU' x hx).2.1.comp (hU' x hx).2.2
    ((hU' x hx).1.contMDiffAt.mdifferentiableAt (by simp))
    (hPs.differentiable (by simp) x).mdifferentiableAt
  have hχi : InjOn (φ ∘ P) K := fun x hx y hy e => by
    obtain ⟨hqx, hPx⟩ := hKq x hx
    obtain ⟨hqy, hPy⟩ := hKq y hy
    rw [comp_apply, comp_apply, hPx, hPy] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hinj hqx hqy e)
    obtain ⟨q, -, rfl⟩ := hx
    obtain ⟨q', -, rfl⟩ := hy
    cases pos <;> simp [rowFlip] at e1 e2 <;> simp [e1, e2]
  obtain ⟨V, hV, hVi⟩ := hχi.exists_mem_nhdsSet hK
    (fun x hx => (hχs.continuousOn.continuousAt (hU.mem_nhds (hKU hx))))
    fun x hx => exists_injOn_nhds ((hχp x (hKU hx)).isLocalDiffeomorphAt
      BoundarylessManifold.isInteriorPoint (by
        filter_upwards [hU.mem_nhds (hKU hx)] with y hy using hχs.contMDiffAt (hU.mem_nhds hy)))
  -- the front view
  have hfK : InjOn (fun q => frontView (κ q)) unitSquare := hκ.injOn
  obtain ⟨W, hW, hWi⟩ := hfK.exists_mem_nhdsSet (isCompact_Icc.prod isCompact_Icc)
    (fun q _ => (frontView.continuous.comp hκ.contDiff.continuous).continuousAt) fun q hq =>
      exists_injOn_nhds (hκ.isLocalDiffeomorphAt_frontView hq)
  obtain ⟨W', hWo, hSW, hWW⟩ := mem_nhdsSet_iff_exists.1 hW
  obtain ⟨V', hVo, hKV, hVV⟩ := mem_nhdsSet_iff_exists.1 hV
  set O := U ∩ V' ∩ (fun x => ((rowFlip pos x).1, (rowFlip pos x).2.1)) ⁻¹' W'
  have hOo : IsOpen O := (hU.inter hVo).inter (hWo.preimage
    ((contDiff_rowFlip pos).continuous.fst.prodMk (contDiff_rowFlip pos).continuous.snd.fst))
  refine ⟨O, ⟨hOo, hχs.mono fun x hx => hx.1.1, fun x hx y hy e => hVi (hVV hx.1.2) (hVV hy.1.2) e,
    fun x hx => hχp x hx.1.1⟩, fun q hq => ?_, fun x hx => ⟨(hU' x hx.1.1).1, (hU' x hx.1.1).2.1⟩,
    ?_, fun x hx q hq e => ?_⟩
  · have hm : (q.1, q.2, (0 : ℝ)) ∈ K := ⟨q, hq, rfl⟩
    exact ⟨⟨hKU hm, hKV hm⟩, hSW (hKq _ hm).1⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    show P x = P y
    rw [show x = y from hVi (hVV hx.1.2) (hVV hy.1.2) e]
  · rw [frontView_prism] at e
    exact hWi (hWW (hSW hq)) (hWW hx.2) e.symm

omit [T2Space X] [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- The differential of the chart around a square. -/
theorem mfderiv_squareChart (hκ : ContDiff ℝ ∞ κ) (pos : Bool) {x : ℝ × ℝ × ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ (prism κ (rowFlip pos x)))
    (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (fun x => φ (prism κ (rowFlip pos x))) x v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (prism κ (rowFlip pos x))
        (fderiv ℝ (prism κ ∘ rowFlip pos) x v) := by
  rw [show (fun x => φ (prism κ (rowFlip pos x))) = φ ∘ (prism κ ∘ rowFlip pos) from rfl,
    mfderiv_comp x (h.contMDiffAt.mdifferentiableAt (by simp))
      (((contDiff_prism hκ).comp (contDiff_rowFlip pos)).differentiable (by simp)
        x).mdifferentiableAt,
    mfderiv_eq_fderiv]
  rfl

end Chart

end FieldTheoryResults.Orbifold.Rigidity

end
