import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Curves
import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Transfer
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightArcs

/-!
# A straight slice and its target

A graph shows a straight slice in a slab and a picture of the same slice with the same straight
ends is the target. The strands of both are smooth graphs over the heights where they are not
horizontal, and a pair of such graphs with an increasing change of height gives a displacement of a
piece of a strand, which is zero near the faces.

## Main definitions

* `RibbonSkein.OtherBridge.SliceTarget`: the graph, the target and their straight ends.
* `RibbonSkein.OtherBridge.strandDisp`: the displacement of a graph onto another one.
* `RibbonSkein.OtherBridge.IsGraphPair`: graphs of one strand in the graph and in the target.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding columnBox IsFramedLeft
  coord IsSlice IsStraightRow openColumn)
open SliceIndex

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M} {T : ClosedEmbeddedRibbonGraph
      κ Coupon I M}
  {x : SlicedTangle.Slice κ Coupon} {a b η : ℝ} {Q : SpacePicture κ Coupon}

omit [FiniteDimensional ℝ E] in
/-- What a graph shows in a slab is a part of what it shows flattened. -/
theorem slabPicture_eq_restrict :
    slabPicture φ T a b = (flatten (spacePicture φ T)).restrict (columnBox a b) :=
  Prod.ext (Set.ext fun _ => ⟨fun ⟨d, hd, e⟩ => e ▸ ⟨⟨d, hd.1, rfl⟩, hd.2⟩,
    fun ⟨⟨d, hd, e⟩, hm⟩ => e ▸ ⟨d, ⟨hd, by subst e; exact hm⟩, rfl⟩⟩) rfl

variable (φ T x a b η Q) in
/-- A graph that shows a straight slice, all its coupons in the slab included, and a picture of the
slice with the same straight ends, whose directions at the ports of coupons are vertical. -/
structure SliceTarget : Prop where
  embedded : ∃ o : ManifoldOrientation I M, IsPositiveEmbedding o φ
  shown : IsStraightSlice φ T x a b
  coupons_shown : CouponsShown φ T (columnBox a b)
  slice : IsSlice Q x a b
  inside : ∀ z ∈ Q.points, |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Icc a b
  arcs : HasArcs Q univ
  eta_pos : 0 < η
  eta_lt : 2 * η < b - a
  low : IsStraightRow Q x.src (fun j => nestPlace j) a (a + η)
  high : IsStraightRow Q x.tgt (fun j => nestPlace j) (b - η) b
  low' : IsNestRow φ T x.src a (a + η)
  high' : IsNestRow φ T x.tgt (b - η) b
  upright : ∀ c ∈ Q.coupons, ∀ p : c.2.Port, ∀ d ∈ Q.ribbons, ∀ h,
    d.framed.proj = c.1 ⟨c.2.portPoint p, h⟩ →
      coord 0 d.direction = 0 ∧ coord 2 d.direction = 0

namespace SliceTarget

variable (S : SliceTarget φ T x a b η Q)
include S

/-- The target lies in the column. -/
theorem restrict_target : Q.restrict (columnBox a b) = Q := by
  have h : ∀ z ∈ Q.points, z ∈ columnBox a b := fun z hz =>
    ⟨(S.inside z hz).1.le, (S.inside z hz).2.1.le, (S.inside z hz).2.2⟩
  exact Prod.ext (Set.ext fun d => ⟨And.left, fun hd => ⟨hd, h _ (Or.inl ⟨d, hd, rfl⟩)⟩⟩)
    (Set.ext fun c => ⟨And.left, fun hc => ⟨hc, ⟨0, left_mem_Icc.2 zero_le_one⟩,
      h _ (Or.inr (mem_iUnion₂.2 ⟨c, hc, _, rfl⟩))⟩⟩)

/-- A narrower pair of ends will do. -/
theorem mono {η' : ℝ} (hη : 0 < η') (hle : η' ≤ η) : SliceTarget φ T x a b η' Q where
  embedded := S.embedded
  shown := S.shown
  coupons_shown := S.coupons_shown
  slice := S.slice
  inside := S.inside
  arcs := S.arcs
  eta_pos := hη
  eta_lt := lt_of_le_of_lt (by linarith) S.eta_lt
  low := S.low.mono le_rfl (by linarith)
  high := S.high.mono (by linarith) le_rfl
  low' := (isNestRow_iff_slab le_rfl (by linarith)).2 (IsStraightRow.mono S.low' le_rfl (by
      linarith))
  high' := (isNestRow_iff_slab (by linarith) le_rfl).2
    (IsStraightRow.mono S.high' (by linarith) le_rfl)
  upright := S.upright

/-- What the graph shows, flattened, has arcs. -/
theorem arcs_graph [T2Space M] : HasArcs (flatten (spacePicture φ T)) univ := by
  obtain ⟨o, ho⟩ := S.embedded
  exact hasArcs_flatten_spacePicture ho T

end SliceTarget

/-- In a straight row the direction is vertical and not zero. -/
theorem coord_one_ne_zero_of_row {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)}
    {pl : Fin s.length → ℝ} {a' b' : ℝ} (h : IsStraightRow P s pl a' b')
    {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hd : d ∈ P.ribbons)
    (hbox : d.framed.proj ∈ columnBox a' b') :
    coord 1 d.direction ≠ 0 := by
  obtain ⟨j, -, -, hl, -, h0, -⟩ := h.straight d hd hbox
  intro h1
  have := hl.2
  rw [h0, h1] at this
  simp at this

/-- The displacement over the height that takes a graph to another one at the heights `g`, cut off
horizontally by `ψ`. -/
def strandDisp (ψ g : ℝ → ℝ) (P Q : ℝ → (EuclideanSpace ℝ (Fin 3))) (h : ℝ) :
    (EuclideanSpace ℝ (Fin 3)) :=
  (g h - h) • ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) + ψ h • (Q
      (g h) - P h - (g h - h)
      • ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))))

variable {ψ g : ℝ → ℝ} {P R : ℝ → (EuclideanSpace ℝ (Fin 3))}

/-- The displacement is smooth. -/
theorem contDiff_strandDisp (hψ : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g) (hP : ContDiff ℝ ∞ P)
    (hR : ContDiff ℝ ∞ R) : ContDiff ℝ ∞ (strandDisp ψ g P R) := by
  unfold strandDisp
  fun_prop

/-- The displacement changes the height by the change of height. -/
theorem strandDisp_height (hP : ∀ y, P y 1 = y) (hR : ∀ y, R y 1 = y) (h : ℝ) :
    strandDisp ψ g P R h 1 = g h - h := by
  simp [strandDisp, hP, hR]

/-- The displacement takes the graph to the other one. -/
theorem add_strandDisp {u : ℝ} (h : ψ u = 1 ∨ R (g u) = P u + (g u - u)
    • ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3))))) :
    P u + strandDisp ψ g P R u = R (g u) := by
  rcases h with h | h
  · rw [strandDisp, h, one_smul]
    abel
  · rw [strandDisp, h]
    simp

/-- Along the height the displacement does not turn back. -/
theorem deriv_strandDisp_height (hψ : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g)
    (hPs : ContDiff ℝ ∞ P) (hRs : ContDiff ℝ ∞ R) (hP : ∀ y, P y 1 = y) (hR : ∀ y, R y 1 = y)
    (h : ℝ) : deriv (strandDisp ψ g P R) h 1 = deriv g h - 1 := by
  have hd := ((contDiff_strandDisp hψ hg hPs hRs).differentiable (by simp) h).hasDerivAt
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt h hd
  refine h1.unique ?_
  refine ((hg.differentiable (by simp) h).hasDerivAt.sub (hasDerivAt_id h)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y => strandDisp_height hP hR y

/-- Where the height is kept and the graphs are equal nothing is displaced. -/
theorem strandDisp_eq_zero {u : ℝ} (hg : g u = u) (h : R u = P u) : strandDisp ψ g P R u = 0 := by
  simp [strandDisp, hg, h]

/-- Outside the cut-off, where the height is kept, nothing is displaced. -/
theorem strandDisp_eq_zero_of_cutoff {u : ℝ} (hg : g u = u) (hψ : ψ u = 0) :
    strandDisp ψ g P R u = 0 := by
  simp [strandDisp, hg, hψ]

/-- A smooth map that vanishes on an interval with inner points has no derivative there. -/
theorem deriv_eq_zero_of_eqOn {f : ℝ → (EuclideanSpace ℝ (Fin 3))} (hf : ContDiff ℝ ∞ f) {c d u : ℝ}
    (hcd : c < d)
    (hu : u ∈ Icc c d) (h : EqOn f 0 (Icc c d)) : deriv f u = 0 :=
  (uniqueDiffOn_Icc hcd u hu).eq_deriv _ (hf.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const u (Icc c d) (0 : (EuclideanSpace ℝ (Fin 3)))).congr (fun t ht => h ht)
        (h hu))

/-- A cut-off that is one between the straight ends and zero near and beyond the faces. -/
theorem exists_slab_cutoff (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ u ∈ Icc (a + η) (b - η), ψ u = 1) ∧
      (∀ u, u ≤ a + η / 2 → ψ u = 0) ∧ ∀ u, b - η / 2 ≤ u → ψ u = 0 := by
  refine ⟨fun u => Real.smoothTransition ((u - a - η / 2) / (η / 2)) *
    Real.smoothTransition ((b - η / 2 - u) / (η / 2)),
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)), fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · simp only
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul] <;>
      rw [le_div_iff₀ (by linarith)] <;> linarith [hu.1, hu.2]
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos (x := (b - η / 2 - u) / (η / 2)), mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

variable (φ T a b Q) in
/-- Between the heights `u` and `v` the curve `γ` of the graph and, between their images under `g`,
the curve `δ` of the target are the graphs `P` and `R`, along which the ribbons run. -/
structure IsGraphPair (γ δ : ℝ → (EuclideanSpace ℝ (Fin 3))) (g : ℝ → ℝ) (u v : ℝ) (P R : ℝ →
    (EuclideanSpace ℝ (Fin 3))) : Prop where
  smooth_source : ContDiff ℝ ∞ P
  smooth_target : ContDiff ℝ ∞ R
  height_source : ∀ y, P y 1 = y
  height_target : ∀ y, R y 1 = y
  eq_source : EqOn P γ (Icc u v)
  eq_target : EqOn R δ (Icc (g u) (g v))
  tangent_source : ∀ d ∈ (slabPicture φ T a b).ribbons, ∀ y ∈ Icc u v, d.framed.proj = γ y →
    ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : (EuclideanSpace ℝ (Fin 3))) = r • deriv P y
  tangent_target : ∀ d ∈ Q.ribbons, ∀ y ∈ Icc (g u) (g v), d.framed.proj = δ y →
    ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : (EuclideanSpace ℝ (Fin 3))) = r • deriv R y

variable {k : ℕ} {lo hi lo' hi' : Fin k → ℝ} {e : Fin k → TangleEnd κ}
  {γ δ : SliceIndex x k → ℝ → (EuclideanSpace ℝ (Fin 3))}

/-- **Pairs of graphs.** A strand of the slice has graphs in the graph and in the target between
heights whose ends are, where they are ends of the strand, not horizontal in either. -/
theorem SliceTarget.exists_graphPair [T2Space M] (S : SliceTarget φ T x a b η Q)
    (hγ : IsSliceCurves (slabPicture φ T a b) x a b lo hi e γ)
    (hδ : IsSliceCurves Q x a b lo' hi' e δ) {g : ℝ → ℝ} (i : SliceIndex x k) {u v : ℝ}
    (huv : u < v) (hu : bound a lo i ≤ u) (hv : v ≤ bound b hi i) (hg : g u < g v)
    (hu' : bound a lo' i ≤ g u) (hv' : g v ≤ bound b hi' i)
    (hne : ∀ y ∈ Icc u v, y = bound a lo i ∨ y = bound b hi i →
      ∀ d ∈ (slabPicture φ T a b).ribbons, d.framed.proj = γ i y → coord 1 d.direction ≠ 0)
    (hne' : ∀ y ∈ Icc (g u) (g v), y = bound a lo' i ∨ y = bound b hi' i →
      ∀ d ∈ Q.ribbons, d.framed.proj = δ i y → coord 1 d.direction ≠ 0) :
    ∃ P R, IsGraphPair φ T a b Q (γ i) (δ i) g u v P R := by
  rw [slabPicture_eq_restrict] at hγ hne
  have hmem : ∀ y ∈ Icc u v, γ i y ∈ columnBox a b := fun y hy => by
    have : γ i y ∈ ((flatten (spacePicture φ T)).restrict (columnBox a b)).ribbonSet :=
      hγ.covered ▸ mem_iUnion.2 ⟨i, y, ⟨hu.trans hy.1, hy.2.trans hv⟩, rfl⟩
    rw [Canon.Skein.RibbonTangle.restrict_ribbonSet] at this
    exact this.2
  obtain ⟨P, hP, hP1, hPe, hPt⟩ := hγ.exists_graph S.arcs_graph i huv hu hv
    fun y hy h d hd he => hne y hy h d ⟨hd, he ▸ hmem y hy⟩ he
  obtain ⟨R, hR, hR1, hRe, hRt⟩ :=
    ((SliceTarget.restrict_target (φ := φ) (T := T) (η := η) S).symm ▸ hδ : IsSliceCurves
        (Q.restrict (columnBox a b)) x a b lo' hi' e δ)
      |>.exists_graph S.arcs i hg hu' hv' hne'
  exact ⟨P, R, hP, hR, hP1, hR1, hPe, hRe,
    fun d hd y hy he => hPt d ((slabPicture_eq_restrict (φ := φ) (T := T) (a := a) (b := b)) ▸ hd :
      d ∈ ((flatten (spacePicture φ T)).restrict (columnBox a b)).ribbons).1 y hy he,
    hRt⟩

/-- The curves of two pictures of the slice agree in the common straight rows. -/
theorem SliceTarget.eq_of_band (S : SliceTarget φ T x a b η Q)
    (hγ : IsSliceCurves (slabPicture φ T a b) x a b lo hi e γ)
    (hδ : IsSliceCurves Q x a b lo' hi' e δ) {y : ℝ} (hy : y ∈ Icc a (a + η) ∪ Icc (b - η) b)
    (hS : ∀ i : SliceIndex x k,
      y ∈ Icc (bound a lo i) (bound b hi i) ↔ y ∈ Icc (bound a lo' i) (bound b hi' i))
    (hmid : ∀ u v : Fin k, u ≠ v → y ∈ Icc (lo u) (hi u) → y ∈ Icc (lo v) (hi v) →
      0 < (γ (.inr (.inl u)) y 0 - γ (.inr (.inl v)) y 0) *
        (δ (.inr (.inl u)) y 0 - δ (.inr (.inl v)) y 0))
    {i : SliceIndex x k} (hi₀ : y ∈ Icc (bound a lo i) (bound b hi i)) : γ i y = δ i y := by
  have hbox : ∀ z ∈ (slabPicture φ T a b).ribbonSet ∪ Q.ribbonSet, z 1 = y →
      |z 0| ≤ 1 ∧ |z 2| ≤ 1 := by
    rintro z (hz | hz) -
    · exact ⟨(S.shown.inside z (Or.inl hz)).1.le, (S.shown.inside z (Or.inl hz)).2.1.le⟩
    · exact ⟨(S.inside z (Or.inl hz)).1.le, (S.inside z (Or.inl hz)).2.1.le⟩
  rcases hy with hy | hy
  · exact hγ.eq_of_straightRow hδ hy
      ((isNestRow_iff_slab le_rfl (by linarith [S.eta_pos, S.eta_lt])).1 S.low') S.low hbox hS hmid
          hi₀
  · exact hγ.eq_of_straightRow hδ hy
      ((isNestRow_iff_slab (by linarith [S.eta_pos, S.eta_lt]) le_rfl).1 S.high') S.high hbox hS
          hmid hi₀

namespace IsGraphPair

variable {γ δ : ℝ → (EuclideanSpace ℝ (Fin 3))} {u v : ℝ}

omit [FiniteDimensional ℝ E] in
/-- **Signs along a pair.** The vertical component of a moved direction is scaled by the derivative
of the change of height. -/
theorem vertical_direction (h : IsGraphPair φ T a b Q γ δ g u v P R) (hψ : ContDiff ℝ ∞ ψ)
    (hg : ContDiff ℝ ∞ g) (y : ℝ) (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ((show (EuclideanSpace ℝ (Fin 3)) from d.direction.2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
        d.direction.2 •
      deriv (strandDisp ψ g P R) y) 1 = deriv g y * coord 1 d.direction := by
  rw [PiLp.add_apply, PiLp.smul_apply, deriv_strandDisp_height hψ hg h.smooth_source
    h.smooth_target h.height_source h.height_target, smul_eq_mul]
  show coord 1 d.direction + coord 1 d.direction * (deriv g y - 1) = _
  ring

end IsGraphPair

end RibbonSkein.OtherBridge
