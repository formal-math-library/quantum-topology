/-
Loops carried along by slides of discs.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.FreeCut
import Canon.DefectTQFT.Proofs.FRS.Mark.Loops
import Canon.DefectTQFT.Proofs.FRS.Mark.SlabFigures
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.RingPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.StemCut

/-!
# Loops carried along

A slide of a disc which takes the point of radius `ρ` and angle `t` to radius `s ρ` and angle
`t + g ρ` carries a looped network to a looped one, if `g` is constant over the loop.  A loop also
serves in a wider ring and at an equal angle.

## Main results

* `DefectTQFT.FRS.IsLooped.slide`: the carried loop.
* `DefectTQFT.FRS.IsLooped.widen`: the loop in a wider ring.
* `DefectTQFT.FRS.IsLooped.congr_angle`: the loop at an equal angle.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe v u

namespace DefectTQFT

namespace Net

/-- A curve which is turned about the centre and moved along the rays by a factor depending on the
distance circles the centre in the sense of the curve. -/
theorem inner_deriv_slide {c : Plane} {z : ℝ → Plane} {f : ℝ → ℝ} {δ u : ℝ}
    (hz : DifferentiableAt ℝ z u) (hne : z u ≠ c)
    (hf : DifferentiableAt ℝ f (dist (z u) c)) :
    ⟪deriv (fun t => c + f (dist (z t) c) • turn δ (z t - c)) u,
        turn (Real.pi / 2) (f (dist (z u) c) • turn δ (z u - c))⟫ =
      f (dist (z u) c) ^ 2 * ⟪deriv z u, turn (Real.pi / 2) (z u - c)⟫ := by
  let L : Plane →ₗ[ℝ] Plane :=
    { toFun := turn δ
      map_add' := fun v w => by ext i; fin_cases i <;> simp [turn] <;> ring
      map_smul' := fun a v => by ext i; fin_cases i <;> simp [turn] <;> ring }
  have hT : HasDerivAt (fun t => turn δ (z t - c)) (turn δ (deriv z u)) u :=
    (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt
      (f := fun t => z t - c) u (hz.hasDerivAt.sub_const c)
  have hF : HasDerivAt (fun t => f (dist (z t) c)) _ u :=
    (hf.comp u (hz.dist ℝ (differentiableAt_const c) hne)).hasDerivAt
  rw [((hF.fun_smul hT).const_add c).deriv]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial]
  simp [turn, Real.cos_pi_div_two, Real.sin_pi_div_two]
  linear_combination f (dist (z u) c) ^ 2 *
    (deriv z u 1 * (z u 0 - c 0) - deriv z u 0 * (z u 1 - c 1)) * Real.sin_sq_add_cos_sq δ

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {W : Disc X}

/-- The points of a closed ring. -/
theorem Disc.mem_closedRing_iff (hoff : W.radius < W.centre 0) {a b : ℝ} (hb : b ≤ W.radius)
    {x : X} : x ∈ W.coord.symm '' (closedBall W.centre b \ ball W.centre a) ↔
      x ∈ W.chart.source ∧ dist (W.coord x) W.centre ∈ Icc a b := by
  refine ⟨?_, fun ⟨hs, hd⟩ => ⟨W.coord x, ⟨mem_closedBall.2 hd.2,
    fun h => hd.1.not_gt (mem_ball.1 h)⟩, W.coord.left_inv (by rwa [W.coord_source])⟩⟩
  rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
  obtain ⟨t, ht⟩ := exists_polar_eq W.centre p
  rw [← ht]
  obtain ⟨h1, h2⟩ := Disc.polar_point hoff ⟨dist_nonneg, (mem_closedBall.1 hp).trans hb⟩ t
  refine ⟨h1.1, ?_⟩
  rw [h2, ht]
  exact ⟨not_lt.1 fun h => hp' (mem_ball.2 h), mem_closedBall.1 hp⟩

end Net

namespace FRS

open _root_.DefectTQFT.Net (polar)

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N K : Network X} {Z : Net.Disc X.carrier} {α σ q Q : ℝ}

/-- A loop across a radius is one across the same radius given by another angle. -/
theorem IsLooped.congr_angle (h : IsLooped D N K Z α σ q Q) {α' : ℝ}
    (he : Net.dir α' = Net.dir α) : IsLooped D N K Z α' σ q Q := by
  have hp : ∀ ρ, polar Z.centre ρ α' = polar Z.centre ρ α := fun ρ => by
    rw [Net.polar, Net.polar, he]
  have hc : Real.cos α' = Real.cos α := congrArg (fun v : Net.Plane => v 0) he
  have hs : Real.sin α' = Real.sin α := congrArg (fun v : Net.Plane => v 1) he
  have hslit : Z.slitRegion α' q Q = Z.slitRegion α q Q := by
    simp [Net.Disc.slitRegion, Net.slitSet, Net.slitFrame, Net.turn, Real.cos_add, Real.sin_add,
      hc, hs]
  refine ⟨h.region, h.agree, h.planar, ?_, hslit ▸ h.connected⟩
  obtain ⟨d, hd, honce, harc, hhead⟩ := h.crossing
  exact ⟨d, hd, fun ρ hρ => by rw [hp]; exact honce ρ hρ, by rw [hp]; exact harc,
    by rw [hp]; exact hhead⟩

/-- **A loop in a wider ring.**  Where the network is one radius other than that of the loop, the
loop serves in the wider ring. -/
theorem IsLooped.widen (h : IsLooped D N K Z α σ q Q) (hoff : Z.radius < Z.centre 0) {r β : ℝ}
    (hr : 0 ≤ r) (hrq : r ≤ q) (hQ : Q ≤ Z.radius)
    (hN : N.IsPlanarIn (Z.openRing r Q)) (hpos : ∀ x ∈ Z.openRing r Q, 0 < D.height x)
    (hdir : Net.dir α ≠ Net.dir β)
    (hline : ∀ ρ ∈ Ioo r Q, ∀ φ,
      Z.coord.symm (polar Z.centre ρ φ) ∈ N.trace ↔ Net.dir φ = Net.dir β) :
    IsLooped D N K Z α σ r Q := by
  have hK : K.IsPlanarIn (Z.openRing r Q) :=
    h.planar _ (Z.isOpen_openRing _ _) r hrq (fun x hx hd => ⟨fun hm => hm.2.1,
      fun hm => ⟨hx, hm, hd⟩⟩) hN
  obtain ⟨a, b, hqa, hab, hbQ, hag⟩ := h.agree
  obtain ⟨d, hd, honce, harc, hhead⟩ := h.crossing
  have hI : ∀ {ρ}, ρ ∈ Ioo r Q → ρ ∈ Icc 0 Z.radius := fun hρ =>
    ⟨hr.trans hρ.1.le, hρ.2.le.trans hQ⟩
  -- inside the loop the network is the radius
  have hin : ∀ ρ ∈ Ioo r a, ∀ φ,
      Z.coord.symm (polar Z.centre ρ φ) ∈ K.trace ↔ Net.dir φ = Net.dir β := by
    intro ρ hρ φ
    have hρ' : ρ ∈ Ioo r Q := ⟨hρ.1, by linarith [hρ.2]⟩
    obtain ⟨hm, hdist⟩ := Net.Disc.polar_mem_openRing (a := r) (b := Q) hoff (hI hρ') φ
    rw [hag.mem_trace_iff hK hN (hm.2 hρ') (fun hS => ?_) (hpos _ (hm.2 hρ')), hline ρ hρ' φ]
    have h1 := ((Net.Disc.mem_closedRing_iff hoff (hbQ.le.trans hQ)).1 hS).2.1
    rw [hdist] at h1
    exact hρ.2.not_ge h1
  refine ⟨h.region, ⟨a, b, hrq.trans_lt hqa, hab, hbQ, hag⟩,
    fun U hU ρ hρ => h.planar U hU ρ (hρ.trans hrq),
    ⟨d, ⟨hrq.trans_lt hd.1, hd.2⟩, fun ρ hρ => ?_, harc, hhead⟩, ?_⟩
  · rcases lt_or_ge q ρ with hqρ | hρq
    · exact honce ρ ⟨hqρ, hρ.2⟩
    · exact iff_of_false (fun hm => hdir ((hin ρ ⟨hρ.1, hρq.trans_lt hqa⟩ α).1 hm))
        fun e => hρq.not_gt (e ▸ hd.1)
  · -- the two parts of the slit ring meet on the radius
    obtain ⟨ρ₀, hρ₀⟩ := exists_between hqa
    have hρ₀' : ρ₀ ∈ Ioo r Q := ⟨hrq.trans_lt hρ₀.1, by linarith [hρ₀.2]⟩
    set S := (fun ρ => Z.coord.symm (polar Z.centre ρ β)) '' Ioc r ρ₀
    have hseg : _root_.IsPreconnected S :=
      Net.Disc.isPreconnected_radial hoff isPreconnected_Ioc
        (fun ρ hρ => hI ⟨hρ.1, hρ.2.trans_lt hρ₀'.2⟩) β
    have hSK : S ⊆ K.trace ∩ Z.slitRegion α r Q := by
      rintro _ ⟨ρ, hρ, rfl⟩
      have hρ' : ρ ∈ Ioo r Q := ⟨hρ.1, hρ.2.trans_lt hρ₀'.2⟩
      refine ⟨(hin ρ ⟨hρ.1, hρ.2.trans_lt hρ₀.2⟩ β).2 rfl,
        (Net.Disc.mem_slitRegion_iff hoff hQ hr
          ((Net.Disc.polar_mem_openRing hoff (hI hρ') β).1.2 hρ')).2 fun ρ' hρ'' e => hdir ?_⟩
      have e' := congrArg Z.coord e
      rw [Net.Disc.coord_polar hoff (hI hρ'), Net.Disc.coord_polar hoff (hI hρ'')] at e'
      have hρe : ρ = ρ' := by
        have h1 := congrArg (fun p => dist p Z.centre) e'
        simpa [Net.dist_polar, abs_of_nonneg (hI hρ').1, abs_of_nonneg (hI hρ'').1] using h1
      subst hρe
      exact (smul_right_injective _ (hr.trans_lt hρ'.1).ne' (add_left_cancel e')).symm
    have hmeet : Z.coord.symm (polar Z.centre ρ₀ β) ∈ K.trace ∩ Z.slitRegion α q Q := by
      obtain ⟨h1, h2⟩ := hSK (mem_image_of_mem _ ⟨hρ₀'.1, le_rfl⟩)
      refine ⟨h1, h2.1, ⟨?_, h2.2.1.2⟩, h2.2.2⟩
      rw [(Net.Disc.polar_mem_openRing (a := r) (b := Q) hoff (hI hρ₀') β).2]
      exact hρ₀.1
    have heq : K.trace ∩ Z.slitRegion α r Q = S ∪ (K.trace ∩ Z.slitRegion α q Q) := by
      refine Subset.antisymm (fun x hx => ?_) (union_subset hSK fun x hx => ⟨hx.1, hx.2.1,
        ⟨hrq.trans_lt hx.2.2.1.1, hx.2.2.1.2⟩, hx.2.2.2⟩)
      rcases lt_or_ge q (dist (Z.coord x) Z.centre) with hqx | hxq
      · exact Or.inr ⟨hx.1, hx.2.1, ⟨hqx, hx.2.2.1.2⟩, hx.2.2.2⟩
      · refine Or.inl ⟨dist (Z.coord x) Z.centre, ⟨hx.2.2.1.1, hxq.trans hρ₀.1.le⟩, ?_⟩
        obtain ⟨φ, hφ⟩ := Net.Disc.exists_polar_eq_of_mem_openRing
          (Z.slitRegion_subset_openRing α r Q hx.2)
        have hdirx := (hin _ ⟨hx.2.2.1.1, hxq.trans_lt hqa⟩ φ).1 (by rw [hφ]; exact hx.1)
        conv_rhs => rw [← hφ]
        simp only [Net.polar, hdirx]
    show _root_.IsPreconnected (K.trace ∩ Z.slitRegion α r Q)
    rw [heq]
    exact hseg.union _ (mem_image_of_mem _ ⟨hρ₀'.1, le_rfl⟩) hmeet h.connected

/-- **A carried loop.**  The slide takes the point of radius `ρ` and angle `t` to the point of
radius `s ρ` and angle `t + g ρ`; the ribbons are in the slice where it moves, and the carried
network agrees with `N₁` off a ring. -/
theorem IsLooped.slide {N₁ : Network X} {Z' : Net.Disc X.carrier} {q' Q' : ℝ}
    (h : IsLooped D N K Z α σ q Q) (hoff : Z.radius < Z.centre 0) (hch : Z'.chart = Z.chart)
    (hce : Z'.centre = Z.centre) (hoff' : Z'.radius < Z'.centre 0) (hq : 0 ≤ q) (hQ : Q ≤ Z.radius)
    (hQ' : Q' ≤ Z'.radius) (hpos : ∀ x ∈ Z.openRing q Q, 0 < D.height x)
    (hN : N.IsPlanarIn (Z.openRing q Q))
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀)
    (hb₀ : ∀ x ∈ ψ.support, b₀ ^ 2 < D.height x) {V : Set X.carrier} (hV : IsOpen V)
    (hψV : ψ.support ⊆ V)
    (hflat : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, (N.strand r u).1 ∈ V → (N.strand r u).2 = 0)
    {s g : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hsm : StrictMono s) (hs0 : s 0 = 0) (hsq : s q = q')
    (hsQ : s Q = Q')
    (hψ : ∀ ρ ∈ Icc 0 Q, ∀ t, ψ.toFun 1 (Z.coord.symm (polar Z.centre ρ t)) =
      Z.coord.symm (polar Z.centre (s ρ) (t + g ρ)))
    {δ a b a₁ b₁ a' b' : ℝ}
    (hag : Network.AgreeOn D.height K N
      (Z.coord.symm '' (closedBall Z.centre b \ ball Z.centre a))ᶜ)
    (hqa : q < a) (ha₁ : a₁ < a) (hb₁ : b < b₁) (hbQ : b < Q)
    (hg : ∀ ρ ∈ Ioo a₁ b₁, g ρ = δ)
    (hqa' : q' < a') (ha'b' : a' < b') (hbQ' : b' < Q') (ha' : a' ≤ s a) (hb' : s b ≤ b')
    (hag₁ : Network.AgreeOn D.height (N.slabMotion ψ ha₀ hab₀).moved N₁
      (Z.coord.symm '' (closedBall Z.centre b' \ ball Z.centre a'))ᶜ)
    (hback : ∀ U, IsOpen U → ∀ ρ ≤ q', (∀ x ∈ Z.chart.source, dist (Z.coord x) Z.centre < Q' →
      (x ∈ U ↔ ρ < dist (Z.coord x) Z.centre)) → N₁.IsPlanarIn U →
        N.IsPlanarIn (ψ.toFun 1 ⁻¹' U))
    (hmiss₀ : ∀ ρ ∈ Ioo q Q, Z.coord.symm (polar Z.centre ρ α) ∉ N.trace)
    (hmiss : ∀ ρ ∈ Ioo q Q, Z.coord.symm (polar Z.centre ρ (α + δ - g ρ)) ∉ N.trace) :
    IsLooped D N₁ (K.slabMotion ψ ha₀ hab₀).moved Z' (α + δ) σ q' Q' := by
  have hco : Z'.coord = Z.coord := by rw [Net.Disc.coord, Net.Disc.coord, hch]
  have hring : ∀ u₁ u₂, Z'.openRing u₁ u₂ = Z.openRing u₁ u₂ := fun u₁ u₂ => by
    rw [Net.Disc.openRing, Net.Disc.openRing, hch, hco, hce]
  set c := Z.centre with hc
  have hab' : b' ≤ Z'.radius := hbQ'.le.trans hQ'
  have hI : ∀ {ρ}, ρ ∈ Ioo q Q → ρ ∈ Icc 0 Q := fun hρ => ⟨hq.trans hρ.1.le, hρ.2.le⟩
  have hsI : ∀ {ρ}, ρ ∈ Icc 0 Q → s ρ ∈ Icc 0 Z'.radius := fun hρ =>
    ⟨hs0 ▸ hsm.monotone hρ.1, (hsm.monotone hρ.2).trans (hsQ ▸ hQ')⟩
  have hpol : ∀ {ρ}, ρ ∈ Icc 0 Z'.radius → ∀ t,
      Z.coord.symm (polar c ρ t) ∈ Z.chart.source ∧
        Z.coord (Z.coord.symm (polar c ρ t)) = polar c ρ t := fun {ρ} hρ t => by
    obtain ⟨h1, h2⟩ := Net.Disc.polar_point hoff' hρ t
    rw [hce, hco] at h1 h2
    exact ⟨hch ▸ h1.1, h2⟩
  have hQ0 : 0 ≤ Q := by
    have h1 : q' < Q' := hqa'.trans (ha'b'.trans hbQ')
    rw [← hsq, ← hsQ, hsm.lt_iff_lt] at h1
    exact hq.trans h1.le
  have hivt : ∀ {ρ' u}, 0 ≤ u → ρ' ∈ Icc 0 (s u) → ∃ ρ ∈ Icc 0 u, s ρ = ρ' := fun {ρ' u} hu hρ' =>
    intermediate_value_Icc hu hs.continuous.continuousOn (by rwa [hs0])
  -- where the points go
  have hto : ∀ x ∈ Z.chart.source, dist (Z.coord x) c ≤ Q → ∀ t,
      polar c (dist (Z.coord x) c) t = Z.coord x → ψ.toFun 1 x ∈ Z.chart.source ∧
        Z.coord (ψ.toFun 1 x) = polar c (s (dist (Z.coord x) c)) (t + g (dist (Z.coord x) c)) ∧
        dist (Z.coord (ψ.toFun 1 x)) c = s (dist (Z.coord x) c) := by
    intro x hx hd t ht
    have hρ : dist (Z.coord x) c ∈ Icc 0 Q := ⟨dist_nonneg, hd⟩
    have e := hψ _ hρ t
    rw [ht, Z.coord.left_inv (by rwa [Z.coord_source])] at e
    obtain ⟨h1, h2⟩ := hpol (hsI hρ) (t + g (dist (Z.coord x) c))
    rw [e, h2, Net.dist_polar, abs_of_nonneg (hsI hρ).1]
    exact ⟨h1, rfl, rfl⟩
  have hdist : ∀ x ∈ Z.chart.source, dist (Z.coord x) c ≤ Q → ψ.toFun 1 x ∈ Z.chart.source ∧
      dist (Z.coord (ψ.toFun 1 x)) c = s (dist (Z.coord x) c) := fun x hx hd => by
    obtain ⟨t, ht⟩ := Net.exists_polar_eq c (Z.coord x)
    exact ⟨(hto x hx hd t ht).1, (hto x hx hd t ht).2.2⟩
  have hfrom : ∀ x, ψ.toFun 1 x ∈ Z.chart.source → dist (Z.coord (ψ.toFun 1 x)) c ≤ Q' →
      x ∈ Z.chart.source ∧ dist (Z.coord x) c ≤ Q := fun x hx hd => by
    obtain ⟨t, ht⟩ := Net.exists_polar_eq c (Z.coord (ψ.toFun 1 x))
    obtain ⟨ρ, hρ, hρe⟩ := hivt hQ0 ⟨dist_nonneg, hsQ.symm ▸ hd⟩
    have e : ψ.toFun 1 (Z.coord.symm (polar c ρ (t - g ρ))) = ψ.toFun 1 x := by
      rw [hψ ρ hρ, sub_add_cancel, hρe, ht, Z.coord.left_inv (by rwa [Z.coord_source])]
    rw [← (ψ.diffeo 1).injective e]
    obtain ⟨h1, h2⟩ := Net.Disc.polar_point hoff ⟨hρ.1, hρ.2.trans hQ⟩ (t - g ρ)
    exact ⟨h1.1, by rw [h2, Net.dist_polar, abs_of_nonneg hρ.1]; exact hρ.2⟩
  have hmem : ∀ {x : X.carrier} {u₁ u₂ : ℝ},
      x ∈ Z.openRing u₁ u₂ ↔ x ∈ Z.chart.source ∧ u₁ < dist (Z.coord x) c ∧
        dist (Z.coord x) c < u₂ := Iff.rfl
  have hringiff : ∀ x, ψ.toFun 1 x ∈ Z.openRing q' Q' ↔ x ∈ Z.openRing q Q := fun x => by
    constructor
    · intro hx
      obtain ⟨h1, h2⟩ := hfrom x hx.1 hx.2.2.le
      have h3 := (hdist x h1 h2).2
      have hx' := (hmem.1 hx).2
      rw [h3, ← hsq, ← hsQ, hsm.lt_iff_lt, hsm.lt_iff_lt] at hx'
      exact hmem.2 ⟨h1, hx'⟩
    · intro hx
      obtain ⟨h1, h2⟩ := hdist x hx.1 hx.2.2.le
      refine hmem.2 ⟨h1, ?_⟩
      rw [h2, ← hsq, ← hsQ, hsm.lt_iff_lt, hsm.lt_iff_lt]
      exact (hmem.1 hx).2
  -- the planar ring and the slice
  set S := Z.coord.symm '' (closedBall c b \ ball c a)
  have hS : ∀ {x}, x ∈ S ↔ x ∈ Z.chart.source ∧ dist (Z.coord x) c ∈ Icc a b :=
    Net.Disc.mem_closedRing_iff hoff (hbQ.le.trans hQ)
  have hSring : ∀ {x}, x ∈ S → x ∈ Z.openRing q Q := fun {x} hx =>
    ⟨(hS.1 hx).1, hqa.trans_le (hS.1 hx).2.1, (hS.1 hx).2.2.trans_lt hbQ⟩
  set S' := Z.coord.symm '' (closedBall c b' \ ball c a')
  have hS' : ∀ {x}, x ∈ S' ↔ x ∈ Z.chart.source ∧ dist (Z.coord x) c ∈ Icc a' b' := fun {x} => by
    have := Net.Disc.mem_closedRing_iff (W := Z') (a := a') (x := x) hoff' hab'
    rwa [hch, hco, hce] at this
  have hK : K.IsPlanarIn (Z.openRing q Q) :=
    h.planar _ (Z.isOpen_openRing _ _) q le_rfl
      (fun x hx hd => ⟨fun hm => hm.2.1, fun hm => ⟨hx, hm, hd⟩⟩) hN
  have hflatK : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, (K.strand r u).1 ∈ V → (K.strand r u).2 = 0 := by
    refine h.region.slice_of_figure hV fun w hw hx => ?_
    by_cases hwS : w.1.1 ∈ S
    · obtain ⟨i, u, hu, -, _, -, _, -, _, rfl⟩ := hw
      exact hK.slice i u hu (hSring hwS)
    · obtain ⟨i, u, hu, -, _, -, _, -, _, e⟩ := ((Set.ext_iff.1 hag.1 w).1 ⟨hw, hwS⟩).1
      have e1 : w.1 = N.strand i u := congrArg Sigma.fst e
      rw [e1] at hx ⊢
      exact hflat i u hu hx
  set Φ := slabLift ψ (heightCutoff a₀ b₀) (contDiff_heightCutoff a₀ b₀) 1
  set K₁ := (K.slabMotion ψ ha₀ hab₀).moved with hK₁
  have hflat' : ∀ {M : Network X}, (∀ r, ∀ u ∈ Icc (0 : ℝ) 1, (M.strand r u).1 ∈ V →
      (M.strand r u).2 = 0) → ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, (M.strand r u).1 ∈ ψ.support →
        (M.strand r u).2 = 0 := fun hM r u hu hx => hM r u hu (hψV hx)
  have hstr : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1,
      K₁.strand r u = (ψ.toFun 1 (K.strand r u).1, (K.strand r u).2) := fun r u hu =>
    K.slabMotion_strand_of_slice ψ ha₀ hab₀ (hflat' hflatK) r hu
  have htr : ∀ x, ψ.toFun 1 x ∈ K₁.trace ↔ x ∈ K.trace := fun x => by
    rw [hK₁, K.trace_slabMotion ψ ha₀ hab₀ (hflat' hflatK),
      Function.Injective.mem_set_image (f := ψ.toFun 1) (ψ.diffeo 1).injective]
  have hK₁ring : K₁.IsPlanarIn (Z.openRing q' Q') :=
    hK.slabMotion ψ ha₀ hab₀ hringiff fun r u hu hx => by
      rw [hstr r u hu] at hx ⊢
      exact hK.slice r u hu ((hringiff _).1 hx)
  -- the crossing
  obtain ⟨d, hd, honce, harc, r₀, u₀, hu₀, hru₀, hhead⟩ := h.crossing
  have hcut : ∀ ρ ∈ Ioo q Q, ρ ∉ Icc a b → ∀ t,
      Z.coord.symm (polar c ρ t) ∈ K.trace ↔ Z.coord.symm (polar c ρ t) ∈ N.trace :=
    fun ρ hρ hn t => by
    obtain ⟨hm, hdist'⟩ := Net.Disc.polar_mem_openRing (a := q) (b := Q) hoff
      ⟨(hI hρ).1, (hI hρ).2.trans hQ⟩ t
    refine hag.mem_trace_iff hK hN (hm.2 hρ) (fun hx => hn ?_) (hpos _ (hm.2 hρ))
    rw [← hdist']
    exact (hS.1 hx).2
  have hdab : d ∈ Icc a b := by_contra fun hn =>
    hmiss₀ d hd ((hcut d hd hn α).1 ((honce d hd).2 rfl))
  have hd₁ : d ∈ Ioo a₁ b₁ := ⟨ha₁.trans_le hdab.1, hdab.2.trans_lt hb₁⟩
  have hcurve : ∀ ρ ∈ Ioo q Q,
      Z.coord.symm (polar c ρ (α + δ - g ρ)) ∈ K.trace ↔ ρ = d := fun ρ hρ => by
    by_cases hρab : ρ ∈ Icc a b
    · rw [hg ρ ⟨ha₁.trans_le hρab.1, hρab.2.trans_lt hb₁⟩, add_sub_cancel_right]
      exact honce ρ hρ
    · rw [hcut ρ hρ hρab]
      exact iff_of_false (hmiss ρ hρ) fun e => hρab (e ▸ hdab)
  set x₀ := Z.coord.symm (polar c d α) with hx₀
  obtain ⟨hx₀ring, hx₀d⟩ := Net.Disc.polar_mem_openRing (a := q) (b := Q) hoff
    ⟨(hI hd).1, (hI hd).2.trans hQ⟩ α
  replace hx₀ring := hx₀ring.2 hd
  have hy₀ : ψ.toFun 1 x₀ = Z.coord.symm (polar c (s d) (α + δ)) := by
    rw [hψ d (hI hd), hg d hd₁]
  have hsd : s d ∈ Ioo q' Q' := ⟨hsq ▸ hsm hd.1, hsQ ▸ hsm hd.2⟩
  have hpt : Z'.coord.symm (polar Z'.centre (s d) (α + δ)) = ψ.toFun 1 x₀ := by
    rw [hco, hce, hy₀]
  -- agreement
  have hbase : ∀ {M : Network X}, (∀ r, ∀ u ∈ Icc (0 : ℝ) 1, (M.strand r u).1 ∈ V →
      (M.strand r u).2 = 0) → ∀ w ∈ M.strandFigure D.height,
        (Φ w.1).1 = ψ.toFun 1 w.1.1 := fun hM w hw => by
    obtain ⟨i, u, hu, -, _, -, _, -, _, rfl⟩ := hw
    show ψ.toFun (1 * heightCutoff a₀ b₀ _) _ = _
    by_cases hm : (Network.strand _ i u).1 ∈ ψ.support
    · rw [hM i u hu (hψV hm), heightCutoff_of_abs_le ha₀.le hab₀ (by simpa using ha₀.le),
        _root_.one_mul]
    · rw [ψ.fixed _ _ hm, ψ.fixed _ _ hm]
  have hbasec : ∀ {M : Network X}, ∀ w ∈ M.couponFigure, ∀ q₀,
      (Φ (w.1 q₀)).1 = ψ.toFun 1 (w.1 q₀).1 := by
    rintro M w ⟨e, -, ρ, hρ, -⟩ q₀
    rw [hρ q₀]
    show ψ.toFun (1 * heightCutoff a₀ b₀ 0) _ = _
    rw [heightCutoff_of_abs_le ha₀.le hab₀ (by simpa using ha₀.le), _root_.one_mul]
  have hSS' : ∀ x, ψ.toFun 1 x ∉ S' → x ∉ S := fun x hx hxS => hx (hS'.2 (by
    obtain ⟨h1, h2⟩ := hdist x (hS.1 hxS).1 ((hS.1 hxS).2.2.trans hbQ.le)
    refine ⟨h1, ?_⟩
    rw [h2]
    exact ⟨ha'.trans (hsm.monotone (hS.1 hxS).2.1), (hsm.monotone (hS.1 hxS).2.2).trans hb'⟩))
  have hagS : Network.AgreeOn D.height K₁ (N.slabMotion ψ ha₀ hab₀).moved S'ᶜ := by
    rw [hK₁]
    refine ⟨?_, ?_⟩
    · rw [K.strandFigure_slabMotion ψ ha₀ hab₀ hb₀, N.strandFigure_slabMotion ψ ha₀ hab₀ hb₀]
      refine Set.ext fun w => ⟨?_, ?_⟩
      · rintro ⟨⟨w', hw', rfl⟩, hx⟩
        refine ⟨mem_image_of_mem _ ((Set.ext_iff.1 hag.1 w').1 ⟨hw', hSS' _ ?_⟩).1, hx⟩
        rw [← hbase hflatK w' hw']
        exact hx
      · rintro ⟨⟨w', hw', rfl⟩, hx⟩
        refine ⟨mem_image_of_mem _ ((Set.ext_iff.1 hag.1 w').2 ⟨hw', hSS' _ ?_⟩).1, hx⟩
        rw [← hbase hflat w' hw']
        exact hx
    · rw [(K.slabMotion ψ ha₀ hab₀).couponFigure_moved,
        (N.slabMotion ψ ha₀ hab₀).couponFigure_moved]
      refine Set.ext fun w => ⟨?_, ?_⟩
      · rintro ⟨⟨w', hw', rfl⟩, q₀, hq₀⟩
        refine ⟨mem_image_of_mem _ ((Set.ext_iff.1 hag.2 w').1 ⟨hw', q₀, hSS' _ ?_⟩).1, q₀, hq₀⟩
        rw [← hbasec w' hw' q₀]
        exact hq₀
      · rintro ⟨⟨w', hw', rfl⟩, q₀, hq₀⟩
        refine ⟨mem_image_of_mem _ ((Set.ext_iff.1 hag.2 w').2 ⟨hw', q₀, hSS' _ ?_⟩).1, q₀, hq₀⟩
        rw [← hbasec w' hw' q₀]
        exact hq₀
  refine ⟨Network.isInRegion_slabMotion h.region ψ ha₀ hab₀ hb₀,
    ⟨a', b', hqa', ha'b', hbQ', ?_⟩, ?_, ⟨s d, hsd, fun ρ hρ => ?_, ?_, ?_⟩, ?_⟩
  · rw [hco, hce]
    exact hagS.trans hag₁
  · -- planar parts
    intro U hU ρ hρ hcond hUN
    rw [hch, hco, hce] at hcond
    obtain ⟨ρ', hρ'q, hρ'⟩ : ∃ ρ' ≤ q, ∀ y, 0 ≤ y → (ρ < s y ↔ ρ' < y) := by
      rcases lt_or_ge ρ 0 with h0 | h0
      · exact ⟨min ρ q, min_le_right _ _, fun y hy => iff_of_true
          (h0.trans_le (hs0 ▸ hsm.monotone hy)) ((min_le_left _ _).trans_lt (h0.trans_le hy))⟩
      · obtain ⟨ρ', hρ', he⟩ := hivt hq ⟨h0, hsq.symm ▸ hρ⟩
        exact ⟨ρ', hρ'.2, fun y _ => he ▸ hsm.lt_iff_lt⟩
    have hT : K.IsPlanarIn (ψ.toFun 1 ⁻¹' U) :=
      h.planar _ (hU.preimage (ψ.contMDiff 1).continuous) ρ' hρ'q (fun x hx hxd => by
        obtain ⟨h1, h2⟩ := hdist x hx hxd.le
        rw [mem_preimage, hcond _ h1 (h2.trans_lt (hsQ ▸ hsm hxd)), h2, hρ' _ dist_nonneg])
        (hback U hU ρ hρ hcond hUN)
    exact hT.slabMotion ψ ha₀ hab₀ (fun x => Iff.rfl) fun r u hu hx => by
      rw [hstr r u hu] at hx ⊢
      exact hT.slice r u hu hx
  · -- one point on the radius
    obtain ⟨ρ₀, hρ₀, rfl⟩ := hivt hQ0
      ⟨(hs0 ▸ hsm.monotone hq : (0 : ℝ) ≤ s q).trans (hsq.le.trans hρ.1.le),
        hρ.2.le.trans_eq hsQ.symm⟩
    have hρ₀' : ρ₀ ∈ Ioo q Q :=
      ⟨hsm.lt_iff_lt.1 (hsq.trans_lt hρ.1), hsm.lt_iff_lt.1 (hρ.2.trans_eq hsQ.symm)⟩
    have e : Z'.coord.symm (polar Z'.centre (s ρ₀) (α + δ)) =
        ψ.toFun 1 (Z.coord.symm (polar c ρ₀ (α + δ - g ρ₀))) := by
      rw [hψ ρ₀ hρ₀, sub_add_cancel, hco, hce]
    rw [e, htr, hcurve ρ₀ hρ₀', hsm.injective.eq_iff]
  · -- an arc
    rw [hpt]
    obtain ⟨hy1, hy3⟩ := hdist x₀ hx₀ring.1 hx₀ring.2.2.le
    rw [hx₀d] at hy3
    exact
      { mem := ⟨hch ▸ hy1, by
          rw [mem_preimage, mem_ball, hco, hce, hy3]
          exact hsd.2.trans_le hQ'⟩
        ne_centre := fun he => by
          rw [hco, hce] at he
          rw [he, dist_self] at hy3
          have := hsm (hq.trans_lt hd.1)
          rw [hs0] at this
          exact this.ne hy3
        planar := ⟨_, Z.isOpen_openRing q' Q', (hringiff x₀).2 hx₀ring, hK₁ring⟩
        ends := fun i hi => harc.ends i ((ψ.diffeo 1).injective (by
          rw [hstr i.1 _ (by cases i.2 <;> simp [RibbonGraphB.level])] at hi
          exact hi))
        coupon := by
          rintro i ⟨p, hp, he⟩
          exact harc.coupon i ⟨p, hp, (ψ.diffeo 1).injective he⟩
        germ := by
          have hev := ((ψ.contMDiff_inv 1).continuous.tendsto (ψ.toFun 1 x₀)).eventually
            (show ∀ᶠ y in 𝓝 (ψ.invFun 1 (ψ.toFun 1 x₀)), y ∈ Z.openRing q Q ∧
              (y ∈ K.trace ↔ dist (Z.coord y) c = dist (Z.coord x₀) c) by
              rw [ψ.left_inv]
              exact ((Z.isOpen_openRing _ _).eventually_mem hx₀ring).and harc.germ)
          filter_upwards [hev] with y hy
          obtain ⟨-, hd'⟩ := hdist _ hy.1.1 hy.1.2.2.le
          have := htr (ψ.invFun 1 y)
          rw [ψ.right_inv] at hd' this
          rw [hco, hce, this, hy.2, hd', hy3, hx₀d, hsm.injective.eq_iff] }
  · -- the sense
    rw [hpt]
    refine ⟨r₀, u₀, hu₀, ?_, ?_⟩
    · rw [hstr r₀ u₀ (Ioo_subset_Icc_self hu₀)]
      show ψ.toFun 1 _ = _
      rw [hru₀]
    have hmid : x₀ ∈ Z.chart.source ∩ Z.coord ⁻¹' {p | dist p c ∈ Ioo (max q a₁) (min Q b₁)} := by
      refine ⟨hx₀ring.1, ?_⟩
      show dist _ _ ∈ Ioo _ _
      rw [hx₀d]
      exact ⟨max_lt hd.1 hd₁.1, lt_min hd.2 hd₁.2⟩
    have hev : ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 ∧
        (K.strand r₀ u).1 ∈ Z.openRing (max q a₁) (min Q b₁) :=
      Filter.Eventually.and (Icc_mem_nhds hu₀.1 hu₀.2)
        (((K.continuousOn_fst_strand r₀).continuousAt (Icc_mem_nhds hu₀.1 hu₀.2)).eventually_mem
          ((Z.isOpen_openRing _ _).mem_nhds (mem_of_eq_of_mem hru₀ hmid)))
    set f : ℝ → ℝ := fun ρ => s ρ / ρ with hf
    have hstr' : ∀ᶠ u in 𝓝 u₀, Z.coord (K₁.strand r₀ u).1 = c +
        f (dist (Z.coord (K.strand r₀ u).1) c) • Net.turn δ (Z.coord (K.strand r₀ u).1 - c) := by
      filter_upwards [hev] with u hu
      rw [hstr r₀ u hu.1]
      show Z.coord (ψ.toFun 1 (K.strand r₀ u).1) = _
      obtain ⟨h1, h2, h3⟩ := hmem.1 hu.2
      set ρ := dist (Z.coord (K.strand r₀ u).1) c
      have hρ0 : 0 < ρ := hq.trans_lt ((le_max_left _ _).trans_lt h2)
      obtain ⟨t, ht⟩ := Net.exists_polar_eq c (Z.coord (K.strand r₀ u).1)
      rw [(hto _ h1 (h3.le.trans (min_le_left _ _)) t ht).2.1]
      conv_rhs => arg 2; arg 2; rw [← ht]
      rw [hg ρ ⟨(le_max_right _ _).trans_lt h2, h3.trans_le (min_le_right _ _)⟩, Net.polar,
        Net.polar, add_sub_cancel_left, Net.turn_smul_dir, smul_smul, hf, div_mul_cancel₀ _ hρ0.ne']
    have hd0 : 0 < d := hq.trans_lt hd.1
    have hfd : DifferentiableAt ℝ f (dist (Z.coord (K.strand r₀ u₀).1) c) := by
      rw [hru₀, hx₀d]
      exact (hs.differentiable (by simp) d).div differentiableAt_id hd0.ne'
    have hz : DifferentiableAt ℝ (fun u => Z.coord (K.strand r₀ u).1) u₀ :=
      (((Z.chart.contMDiffAt_extend Z.chart_mem (mem_of_eq_of_mem hru₀ hx₀ring).1).comp u₀
        ((K.contMDiffOn_fst_strand r₀).contMDiffAt
          (Icc_mem_nhds hu₀.1 hu₀.2))).contDiffAt.differentiableAt (by simp))
    have hne : Z.coord (K.strand r₀ u₀).1 ≠ c := fun he => by
      rw [hru₀] at he
      rw [he, dist_self] at hx₀d
      exact hd0.ne hx₀d
    change 0 < σ * _
    change 0 < σ * Z.heading (fun u => (K.strand r₀ u).1) u₀ at hhead
    have hkey : Z'.heading (fun u => (K₁.strand r₀ u).1) u₀ =
        f d ^ 2 * Z.heading (fun u => (K.strand r₀ u).1) u₀ := by
      rw [Net.Disc.heading, Net.Disc.heading, hco, hce,
        show (Z.coord ∘ fun u => (K₁.strand r₀ u).1) = fun u => Z.coord (K₁.strand r₀ u).1 from rfl,
        Filter.EventuallyEq.deriv_eq hstr', hstr'.self_of_nhds, add_sub_cancel_left,
        Net.inner_deriv_slide hz hne hfd, hru₀, hx₀d]
      rfl
    rw [hkey, mul_left_comm]
    refine mul_pos (pow_pos (div_pos ?_ hd0) 2) hhead
    have := hsm hd0
    rwa [hs0] at this
  · -- connected without the crossing
    show _root_.IsPreconnected (K₁.trace ∩ Z'.slitRegion (α + δ) q' Q')
    have hq'0 : 0 ≤ q' := hsq ▸ hs0 ▸ hsm.monotone hq
    have hout : ∀ x ∈ Z.openRing q Q, x ∈ K.trace →
        ((x ∈ Z.slitRegion α q Q ↔ x ≠ x₀) ∧
          (ψ.toFun 1 x ∈ Z'.slitRegion (α + δ) q' Q' ↔ x ≠ x₀)) := by
      intro x hx hxt
      refine ⟨?_, ?_⟩
      · rw [Z.mem_slitRegion_iff hoff hQ hq hx]
        refine ⟨fun h' e => h' d hd e, fun h' ρ hρ e => ?_⟩
        obtain rfl := (honce ρ hρ).1 (e ▸ hxt)
        exact h' e
      · rw [Z'.mem_slitRegion_iff hoff' hQ' hq'0 (by rw [hring]; exact (hringiff x).2 hx)]
        refine ⟨fun h' e => h' (s d) hsd (by rw [hpt, e]), fun h' ρ hρ e => ?_⟩
        obtain ⟨ρ₀, hρ₀, rfl⟩ := hivt hQ0
          ⟨hq'0.trans hρ.1.le, hρ.2.le.trans_eq hsQ.symm⟩
        have hρ₀' : ρ₀ ∈ Ioo q Q :=
          ⟨hsm.lt_iff_lt.1 (hsq.trans_lt hρ.1), hsm.lt_iff_lt.1 (hρ.2.trans_eq hsQ.symm)⟩
        have e' : x = Z.coord.symm (polar c ρ₀ (α + δ - g ρ₀)) := (ψ.diffeo 1).injective (by
          show ψ.toFun 1 x = ψ.toFun 1 _
          rw [e, hψ ρ₀ hρ₀, sub_add_cancel, hco, hce])
        obtain rfl := (hcurve ρ₀ hρ₀').1 (e' ▸ hxt)
        rw [hg ρ₀ hd₁, add_sub_cancel_right] at e'
        exact h' e'
    have himg : K₁.trace ∩ Z'.slitRegion (α + δ) q' Q' =
        ψ.toFun 1 '' (K.trace ∩ Z.slitRegion α q Q) := by
      ext y
      constructor
      · rintro ⟨hy, hys⟩
        obtain ⟨x, rfl⟩ : ∃ x, ψ.toFun 1 x = y := ⟨_, ψ.right_inv 1 y⟩
        have hx : x ∈ Z.openRing q Q := (hringiff x).1 (by
          rw [← hring]
          exact Z'.slitRegion_subset_openRing _ _ _ hys)
        obtain ⟨e1, e2⟩ := hout x hx ((htr x).1 hy)
        exact mem_image_of_mem _ ⟨(htr x).1 hy, e1.2 (e2.1 hys)⟩
      · rintro ⟨x, ⟨hxt, hxs⟩, rfl⟩
        obtain ⟨e1, e2⟩ := hout x (Z.slitRegion_subset_openRing _ _ _ hxs) hxt
        exact ⟨(htr x).2 hxt, e2.2 (e1.1 hxs)⟩
    rw [himg]
    exact h.connected.image _ (ψ.contMDiff 1).continuous.continuousOn

end FRS

end DefectTQFT

end
