/-
The second Reidemeister move at a tangency of the projection of an isotopy.
-/
import Canon.Lemmas.Diagram.EventBranches
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Reidemeister.Smooth.LocalTangency

/-!
# The second Reidemeister move at a tangency

Let `F` be a smooth family of links in `ℝ³` whose vertical projection has, at the time `e`, a
nondegenerate tangency of two branches over the point `x` of the plane
(`Diagram.IsTangencyTime`).  For times `s < e < t` near `e` the diagram of `F s` and the diagram
of the hybrid link, which is `F t` near `x` and `F s` away from `x`, differ by a second
Reidemeister move in a round disc about `x`: one of the two branches is pushed over the other.

* `Diagram.IsTangencyTime.symm`: a tangency is symmetric in its two branches.
* `Diagram.IsTangencyTime.exists_addsBigon`: the statement with the disc, when the first branch
  is the upper one.
* `Diagram.IsTangencyTime.exists_isOmega2`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Diagram

variable {n : ℕ}

/-- A nondegenerate tangency of a family of closed plane curves is symmetric in its two
branches. -/
theorem IsTangencyTime.symm {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ} {i j : Fin n}
    {s t : ℝ} (h : IsTangencyTime c e i j s t) : IsTangencyTime c e j i t s := by
  have hsymm : ∀ {k l : Fin n} {r r' : ℝ}, SameParam k l r r' → SameParam l k r' r := by
    rintro k l r r' ⟨rfl, m, hm⟩
    exact ⟨rfl, -m, by push_cast; linarith⟩
  refine ⟨fun h1 => h.not_sameParam (hsymm h1), h.eq.symm, ?_, ?_, h.deriv_ne_zero, ?_, h.no_triple⟩
  · rw [planeDet_swap, h.planeDet_eq_zero, neg_zero]
  · -- the system of the swapped tangency is the old one after a linear change of the unknowns
    set g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun x =>
      (c x.1 i x.2.1 - c x.1 j x.2.2, planeDet (deriv (c x.1 i) x.2.1) (deriv (c x.1 j) x.2.2))
      with hg
    set S : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) with hS
    have hgd : DifferentiableAt ℝ g (e, s, t) := by
      by_contra hnd
      have h0 := h.injective_fderiv
      rw [fderiv_zero_of_not_differentiableAt hnd] at h0
      have h1 : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) = 0 := h0 (by simp)
      simp at h1
    have hfun : (fun x : ℝ × ℝ × ℝ => (c x.1 j x.2.1 - c x.1 i x.2.2,
        planeDet (deriv (c x.1 j) x.2.1) (deriv (c x.1 i) x.2.2))) = fun x => -g (S x) := by
      funext x
      simp only [hg, hS, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
        ContinuousLinearEquiv.prodComm_apply, Prod.swap, Prod.neg_mk, neg_sub]
      rw [planeDet_swap]
    have hSx : S (e, t, s) = (e, s, t) := rfl
    have hder : HasFDerivAt (fun x => -g (S x))
        (-((fderiv ℝ g (e, s, t)).comp (S : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ))) (e, t, s) := by
      have h1 : HasFDerivAt g (fderiv ℝ g (e, s, t)) (S (e, t, s)) := by
        rw [hSx]
        exact hgd.hasFDerivAt
      exact (h1.comp (e, t, s) S.hasFDerivAt).neg
    rw [hfun, hder.fderiv]
    intro v v' hvv'
    have h1 : fderiv ℝ g (e, s, t) (S v) = fderiv ℝ g (e, s, t) (S v') := by
      have := congrArg Neg.neg hvv'
      simpa using this
    exact S.injective (h.injective_fderiv h1)
  · intro k l r r' h1 h2 h3
    rcases h.sameParam_of_planeDet_eq_zero k l r r' h1 h2 h3 with h4 | h4
    · exact Or.inr h4
    · exact Or.inl h4

/-- An arc on which a curve of a diagram is injective has no double point. -/
theorem PlaneDiagram.arcSelfMeet_eq_empty_of_injOn {D : PlaneDiagram n} {i : Fin n} {a b : ℝ}
    {K : Set ℝ} (h : InjOn (D i) K) (hK : Icc a b ⊆ K) : D.arcSelfMeet i a b = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact absurd (h (hK h1) (hK h2) h4) h3.ne

open PlaneDiagram in
/-- **The second Reidemeister move at a tangency, upper branch first.**  Let the vertical
projection of the smooth family `F` of links have a nondegenerate tangency at the time `e`, the
point of the first branch lying above the point of the second.  Then for all small radii `ρ`,
every bump function `χ` of radius `ρ` at the point of tangency and all times `s < e < t` close
enough to `e`, the diagram of `F s` and the diagram of the hybrid link
`τ ↦ F (s + (t - s) * χ (π (F e l τ))) l τ` differ by a bigon in a round disc about that point of
radius at least `2 ρ`, provided the overcrossings of the two diagrams agree away from the disc of
radius `ρ`. -/
theorem IsTangencyTime.exists_addsBigon
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {i j : Fin n} {s₀ t₀ : ℝ}
    (he : IsTangencyTime (fun u i t => vertProj (F u i t)) e i j s₀ t₀)
    (hh : F e j t₀ 2 < F e i s₀ 2) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (F e i s₀)) ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D H : PlaneDiagram n),
        (∀ l τ, G l τ = F (s + (t - s) * χ (vertProj (F e l τ))) l τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ l τ, vertProj (F e l τ) ∉ Metric.ball (vertProj (F e i s₀)) ρ →
          (H.IsOver l τ ↔ D.IsOver l τ)) →
        ∃ R a b a' b' p q, 2 * ρ ≤ R ∧
          (D.AddsBigon H (vertProj (F e i s₀)) R i j a b a' b' p q ∨
            H.AddsBigon D (vertProj (F e i s₀)) R i j a b a' b' p q) := by
  classical
  set c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u l t => vertProj (F u l t) with hc
  set x : EuclideanSpace ℝ (Fin 2) := c e i s₀ with hx
  have hxj : c e j t₀ = x := he.eq.symm
  have hper : ∀ u l, Function.Periodic (F u l) (2 * Real.pi) := fun u l => (F u).periodic l
  have hcs : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2 := fun l =>
    vertProjL.contDiff.comp (hF l)
  have hcu : ∀ u l, ContDiff ℝ ∞ (c u l) := fun u l =>
    (hcs l).comp (contDiff_const.prodMk contDiff_id)
  have hc1 : ∀ l, ContDiff ℝ 1 (c e l) := fun l => (hcu e l).of_le (by norm_cast)
  have hcper : ∀ l, Function.Periodic (c e l) (2 * Real.pi) := fun l t => by
    simp only [hc]
    rw [hper e l t]
  -- the two branches
  set κ : Bool → Fin n := fun β => bif β then j else i with hκ
  set τ : Bool → ℝ := fun β => bif β then t₀ else s₀ with hτ
  have hτx : ∀ β, c e (κ β) (τ β) = x := by
    intro β
    cases β
    · rfl
    · exact hxj
  have honly : ∀ l t, c e l t = x → ∃ β, SameParam (κ β) l (τ β) t := by
    intro l t hlt
    rcases he.no_triple i j l s₀ t₀ t he.eq (hxj.trans hlt.symm) with h1 | h1 | h1
    · exact absurd h1 he.not_sameParam
    · exact ⟨true, h1⟩
    · exact ⟨false, h1⟩
  -- the scales of the radial motion and of injectivity, and the local picture of the tangency
  obtain ⟨w₁, hw₁, hrad₁⟩ := exists_pos_forall_mul_inner_pos (hc1 i) (he.deriv_ne_zero i s₀)
  obtain ⟨w₂, hw₂, hrad₂⟩ := exists_pos_forall_mul_inner_pos (hc1 j) (he.deriv_ne_zero j t₀)
  obtain ⟨w₃, hw₃, ε₃, hε₃, hinj₁⟩ := exists_pos_injOn_of_close (hc1 i) (he.deriv_ne_zero i s₀)
  obtain ⟨w₄, hw₄, ε₄, hε₄, hinj₂⟩ := exists_pos_injOn_of_close (hc1 j) (he.deriv_ne_zero j t₀)
  obtain ⟨w, hw, hww, δ₀, hδ₀, σ, hσ, hL0, hL1, hL2⟩ :=
    Reidemeister.Smooth.exists_local_tangency (c₁ := fun u a => c u i a)
      (c₂ := fun u b => c u j b) (hcs i) (hcs j) he.eq (he.deriv_ne_zero i s₀)
      (he.deriv_ne_zero j t₀) he.planeDet_eq_zero he.injective_fderiv
      (min (min w₁ w₂) (min w₃ w₄)) (lt_min (lt_min hw₁ hw₂) (lt_min hw₃ hw₄))
  have hww₁ : w ≤ w₁ := hww.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hww₂ : w ≤ w₂ := hww.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hww₃ : w ≤ w₃ := hww.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hww₄ : w ≤ w₄ := hww.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrad : ∀ β t, |t - τ β| ≤ w → t ≠ τ β →
      0 < (t - τ β) * inner ℝ (c e (κ β) t - x) (deriv (c e (κ β)) t) := by
    intro β t ht hne
    cases β
    · exact hrad₁ t (ht.trans hww₁) hne
    · have h1 := hrad₂ t (ht.trans hww₂) hne
      rwa [hxj] at h1
  -- the disc
  obtain ⟨R, hR, εA, hεA, hA⟩ := exists_disc_arcs (γ := c e) hc1 hcper hτx honly hw hrad
  refine ⟨R / 2, by positivity, fun ρ hρ hρR χ hχ => ?_⟩
  -- parameters near the tangency are mapped into the disc where the bump is `1`, and there the
  -- first branch stays above the second
  obtain ⟨η₁, hη₁, hη₁'⟩ : ∃ η > 0, ∀ a, |a - s₀| < η → dist (c e i a) x < ρ / 2 := by
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hcu e i).continuous.continuousAt (x := s₀)) (ρ / 2) (by positivity)
    exact ⟨ν, hν, fun a ha => hν' (by rwa [Real.dist_eq])⟩
  obtain ⟨η₂, hη₂, hη₂'⟩ : ∃ η > 0, ∀ b, |b - t₀| < η → dist (c e j b) x < ρ / 2 := by
    obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
      ((hcu e j).continuous.continuousAt (x := t₀)) (ρ / 2) (by positivity)
    refine ⟨ν, hν, fun b hb => ?_⟩
    have h1 := hν' (x := b) (by rwa [Real.dist_eq])
    rwa [hxj] at h1
  obtain ⟨η₃, hη₃, hη₃'⟩ : ∃ η > 0, ∀ u a b, |u - e| < η → |a - s₀| < η → |b - t₀| < η →
      F u j b 2 < F u i a 2 := by
    have hcont : Continuous fun z : ℝ × ℝ × ℝ => F z.1 i z.2.1 2 - F z.1 j z.2.2 2 := by
      have h1 : Continuous fun z : ℝ × ℝ × ℝ => F z.1 i z.2.1 :=
        (hF i).continuous.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.1))
      have h2 : Continuous fun z : ℝ × ℝ × ℝ => F z.1 j z.2.2 :=
        (hF j).continuous.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2))
      exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp h1).sub
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp h2)
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hcont) (e, s₀, t₀)
      (show (0 : ℝ) < F e i s₀ 2 - F e j t₀ 2 from sub_pos.2 hh)
    refine ⟨η, hη, fun u a b hu ha hb => ?_⟩
    have h1 : (u, a, b) ∈ Metric.ball ((e, s₀, t₀) : ℝ × ℝ × ℝ) η := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hu (max_lt ha hb)
    exact sub_pos.1 (hball h1)
  set η := min (min η₁ η₂) η₃ with hηdef
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) hη₃
  have hηη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hηη₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hηη₃ : η ≤ η₃ := min_le_right _ _
  obtain ⟨εC, hεC, hC⟩ := exists_pos_forall_near_of_close (γ₁ := c e i) (γ₂ := c e j)
    (isCompact_Icc (a := s₀ - w) (b := s₀ + w)) (isCompact_Icc (a := t₀ - w) (b := t₀ + w))
    (hcu e i).continuous.continuousOn (hcu e j).continuous.continuousOn hL0 hη
  -- closeness of the curves at nearby times and of the hybrid curves to the curves at `e`
  set ε := min (min εA (R / 2)) (min (min ε₃ ε₄) εC) with hεdef
  have hε : 0 < ε := lt_min (lt_min hεA (by positivity)) (lt_min (lt_min hε₃ hε₄) hεC)
  have hεεA : ε ≤ εA := (min_le_left _ _).trans (min_le_left _ _)
  have hεR : ε ≤ R / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεε₃ : ε ≤ ε₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₄ : ε ≤ ε₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεεC : ε ≤ εC := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_freeze_close (F := fun u l => F u l) hF hper hχ.contDiff e 0 hε)
  refine ⟨min (min δ₁ δ₀) η₃, lt_min (lt_min hδ₁ hδ₀) hη₃,
    fun s t hs hse het ht G D H hG hD hH hover => ?_⟩
  have hδδ₁ : min (min δ₁ δ₀) η₃ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₀ : min (min δ₁ δ₀) η₃ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδη₃ : min (min δ₁ δ₀) η₃ ≤ η₃ := min_le_right _ _
  have hsabs : |s - e| < min (min δ₁ δ₀) η₃ := by
    rw [abs_lt]
    constructor <;> linarith
  have htabs : |t - e| < min (min δ₁ δ₀) η₃ := by
    rw [abs_lt]
    constructor <;> linarith
  have key : ∀ s' t', |s' - e| < δ₁ → |t' - e| < δ₁ → ∀ l τ',
      dist (vertProj (freeze (fun u l => F u l) e χ l ((s', t', 0), τ'))) (c e l τ') < ε ∧
        dist (deriv (fun y => vertProj (freeze (fun u l => F u l) e χ l ((s', t', 0), y))) τ')
          (deriv (c e l) τ') < ε := by
    intro s' t' hs' ht'
    refine hball ?_
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self]
    exact max_lt hs' (max_lt ht' hδ₁)
  have hDf : ∀ l, D l = fun y => vertProj (freeze (fun u l => F u l) e χ l ((s, s, 0), y)) :=
    fun l => funext fun y => by
      rw [hD.1]
      simp [freeze]
  have hHf : ∀ l, H l = fun y => vertProj (freeze (fun u l => F u l) e χ l ((s, t, 0), y)) :=
    fun l => funext fun y => by
      rw [hH.1, hG, freeze_zero]
  have hTf : ∀ l, c t l = fun y => vertProj (freeze (fun u l => F u l) e χ l ((t, t, 0), y)) :=
    fun l => funext fun y => by
      simp [freeze, hc]
  have hDc : ∀ l τ', dist (D l τ') (c e l τ') < ε ∧
      dist (deriv (D l) τ') (deriv (c e l) τ') < ε := by
    intro l τ'
    rw [hDf l]
    exact key s s (hsabs.trans_le hδδ₁) (hsabs.trans_le hδδ₁) l τ'
  have hHc : ∀ l τ', dist (H l τ') (c e l τ') < ε ∧
      dist (deriv (H l) τ') (deriv (c e l) τ') < ε := by
    intro l τ'
    rw [hHf l]
    exact key s t (hsabs.trans_le hδδ₁) (htabs.trans_le hδδ₁) l τ'
  have hTc : ∀ l τ', dist (c t l τ') (c e l τ') < ε := by
    intro l τ'
    rw [hTf l]
    exact (key t t (htabs.trans_le hδδ₁) (htabs.trans_le hδδ₁) l τ').1
  have hDdiff : ∀ l, Differentiable ℝ (D l) := fun l => (D.contDiff l).differentiable (by simp)
  have hHdiff : ∀ l, Differentiable ℝ (H l) := fun l => (H.contDiff l).differentiable (by simp)
  -- the arcs of the diagram of `F s` in the disc
  obtain ⟨hlocD, a, b, hab⟩ := hA D hDdiff fun l τ' =>
    ⟨(hDc l τ').1.le.trans hεεA, (hDc l τ').2.le.trans hεεA⟩
  have hsub₁ : Icc (a false) (b false) ⊆ Icc (s₀ - w) (s₀ + w) :=
    Icc_subset_Icc (hab false).1.1.le (hab false).2.1.2.le
  have hsub₂ : Icc (a true) (b true) ⊆ Icc (t₀ - w) (t₀ + w) :=
    Icc_subset_Icc (hab true).1.1.le (hab true).2.1.2.le
  have hMD : D.MeetsDisc x R
      (fun l u => OnArc i (a false) (b false) l u ∨ OnArc j (a true) (b true) l u)
      (fun l u => InArc i (a false) (b false) l u ∨ InArc j (a true) (b true) l u) := by
    have h1 := D.meetsDisc_of_boxes x R κ (fun β => τ β - w) (fun β => τ β + w) a b
      (fun β => Icc_subset_Icc (hab β).1.1.le (hab β).2.1.2.le) (fun β t ht => (hab β).2.2 t ht)
      (fun l u hlu => by
        by_contra h2
        obtain ⟨β, hβ⟩ := hlocD l u (not_lt.1 h2)
        exact hlu β hβ)
    exact ⟨fun l u => (h1.1 l u).trans Bool.exists_bool,
      fun l u => (h1.2 l u).trans Bool.exists_bool⟩
  -- away from the small disc the hybrid is the curve at the time `s`; over it both curves are
  -- inside the disc of the move
  have hdich : ∀ l u, (c e l u ∉ Metric.ball x ρ ∧ H l u = D l u) ∨
      (dist (H l u) x < R ∧ dist (D l u) x < R) := by
    intro l u
    by_cases hmem : c e l u ∈ Metric.ball x ρ
    · right
      rw [Metric.mem_ball] at hmem
      constructor
      · have h1 := dist_triangle (H l u) (c e l u) x
        linarith [(hHc l u).1]
      · have h1 := dist_triangle (D l u) (c e l u) x
        linarith [(hDc l u).1]
    · left
      refine ⟨hmem, ?_⟩
      rw [hH.1, hG, hD.1, hχ.eq_zero _ hmem, mul_zero, add_zero]
  have hMH : H.MeetsDisc x R
      (fun l u => OnArc i (a false) (b false) l u ∨ OnArc j (a true) (b true) l u)
      (fun l u => InArc i (a false) (b false) l u ∨ InArc j (a true) (b true) l u) := by
    refine ⟨fun l u => ?_, fun l u => ?_⟩
    · rw [← hMD.1 l u, Metric.mem_closedBall, Metric.mem_closedBall]
      rcases hdich l u with ⟨-, h1⟩ | ⟨h1, h2⟩
      · rw [h1]
      · exact ⟨fun _ => h2.le, fun _ => h1.le⟩
    · rw [← hMD.2 l u, Metric.mem_ball, Metric.mem_ball]
      rcases hdich l u with ⟨-, h1⟩ | ⟨h1, h2⟩
      · rw [h1]
      · exact ⟨fun _ => h2, fun _ => h1⟩
  have hoff : ∀ l u, ¬ (InArc i (a false) (b false) l u ∨ InArc j (a true) (b true) l u) →
      H l u = D l u ∧ (H.IsOver l u ↔ D.IsOver l u) := by
    intro l u hO
    have h1 : ¬ dist (D l u) x < R := fun h2 => hO ((hMD.2 l u).1 (Metric.mem_ball.2 h2))
    rcases hdich l u with ⟨h2, h3⟩ | ⟨-, h3⟩
    · exact ⟨h3, hover l u h2⟩
    · exact absurd h3 h1
  -- the arcs have no double points
  have hDinj₁ : InjOn (D i) (Icc (s₀ - w) (s₀ + w)) :=
    (hinj₁ (D i) fun t' _ => ⟨(hDdiff i).differentiableAt, (hDc i t').2.le.trans hεε₃⟩).mono
      (Icc_subset_Icc (by linarith) (by linarith))
  have hDinj₂ : InjOn (D j) (Icc (t₀ - w) (t₀ + w)) :=
    (hinj₂ (D j) fun t' _ => ⟨(hDdiff j).differentiableAt, (hDc j t').2.le.trans hεε₄⟩).mono
      (Icc_subset_Icc (by linarith) (by linarith))
  have hHinj₁ : InjOn (H i) (Icc (s₀ - w) (s₀ + w)) :=
    (hinj₁ (H i) fun t' _ => ⟨(hHdiff i).differentiableAt, (hHc i t').2.le.trans hεε₃⟩).mono
      (Icc_subset_Icc (by linarith) (by linarith))
  have hHinj₂ : InjOn (H j) (Icc (t₀ - w) (t₀ + w)) :=
    (hinj₂ (H j) fun t' _ => ⟨(hHdiff j).differentiableAt, (hHc j t').2.le.trans hεε₄⟩).mono
      (Icc_subset_Icc (by linarith) (by linarith))
  -- common points of the two boxes are near the tangency
  have hnear : ∀ P₁ P₂ : ℝ → EuclideanSpace ℝ (Fin 2), (∀ a', dist (P₁ a') (c e i a') < ε) →
      (∀ b', dist (P₂ b') (c e j b') < ε) → ∀ a' ∈ Icc (s₀ - w) (s₀ + w),
      ∀ b' ∈ Icc (t₀ - w) (t₀ + w), P₁ a' = P₂ b' → |a' - s₀| < η ∧ |b' - t₀| < η :=
    fun P₁ P₂ h1 h2 => hC P₁ P₂ (fun a' _ => (h1 a').le.trans hεεC)
      (fun b' _ => (h2 b').le.trans hεεC)
  have hχ₁ : ∀ a', |a' - s₀| < η → χ (c e i a') = 1 := fun a' ha' =>
    hχ.eq_one _ (Metric.mem_closedBall.2 (hη₁' a' (ha'.trans_le hηη₁)).le)
  have hχ₂ : ∀ b', |b' - t₀| < η → χ (c e j b') = 1 := fun b' hb' =>
    hχ.eq_one _ (Metric.mem_closedBall.2 (hη₂' b' (hb'.trans_le hηη₂)).le)
  have hG₁ : ∀ a', |a' - s₀| < η → G i a' = F t i a' := by
    intro a' ha'
    rw [hG, hχ₁ a' ha', mul_one, add_sub_cancel]
  have hG₂ : ∀ b', |b' - t₀| < η → G j b' = F t j b' := by
    intro b' hb'
    rw [hG, hχ₂ b' hb', mul_one, add_sub_cancel]
  have hH₁ : ∀ a', |a' - s₀| < η → H i a' = c t i a' := fun a' ha' => by
    rw [hH.1, hG₁ a' ha']
  have hH₂ : ∀ b', |b' - t₀| < η → H j b' = c t j b' := fun b' hb' => by
    rw [hH.1, hG₂ b' hb']
  have hin₁ : ∀ a' ∈ Icc (s₀ - w) (s₀ + w), |a' - s₀| < η → a' ∈ Icc (a false) (b false) := by
    intro a' ha' hn
    have h1 := dist_triangle (D i a') (c e i a') x
    have h2 : dist (D i a') x < R := by
      linarith [(hDc i a').1, hη₁' a' (hn.trans_le hηη₁)]
    exact Ioo_subset_Icc_self ((((hab false).2.2 a' ha').2).1 h2)
  have hin₂ : ∀ b' ∈ Icc (t₀ - w) (t₀ + w), |b' - t₀| < η → b' ∈ Icc (a true) (b true) := by
    intro b' hb' hn
    have h1 := dist_triangle (D j b') (c e j b') x
    have h2 : dist (D j b') x < R := by
      linarith [(hDc j b').1, hη₂' b' (hn.trans_le hηη₂)]
    exact Ioo_subset_Icc_self ((((hab true).2.2 b' hb').2).1 h2)
  -- the common points of the two arcs are those of the curves at the times `s` and `t`
  have hDmeet : ∀ z : ℝ × ℝ, z ∈ D.arcMeet i (a false) (b false) j (a true) (b true) ↔
      z.1 ∈ Icc (s₀ - w) (s₀ + w) ∧ z.2 ∈ Icc (t₀ - w) (t₀ + w) ∧ c s i z.1 = c s j z.2 := by
    intro z
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨hsub₁ h1, hsub₂ h2, ?_⟩
      rw [hD.1, hD.1] at h3
      exact h3
    · rintro ⟨h1, h2, h3⟩
      have h3' : D i z.1 = D j z.2 := by
        rw [hD.1, hD.1]
        exact h3
      obtain ⟨n1, n2⟩ := hnear (D i) (D j) (fun a' => (hDc i a').1) (fun b' => (hDc j b').1)
        z.1 h1 z.2 h2 h3'
      exact ⟨hin₁ z.1 h1 n1, hin₂ z.2 h2 n2, h3'⟩
  have hHmeet : ∀ z : ℝ × ℝ, z ∈ H.arcMeet i (a false) (b false) j (a true) (b true) ↔
      z.1 ∈ Icc (s₀ - w) (s₀ + w) ∧ z.2 ∈ Icc (t₀ - w) (t₀ + w) ∧ c t i z.1 = c t j z.2 := by
    intro z
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨n1, n2⟩ := hnear (H i) (H j) (fun a' => (hHc i a').1) (fun b' => (hHc j b').1)
        z.1 (hsub₁ h1) z.2 (hsub₂ h2) h3
      refine ⟨hsub₁ h1, hsub₂ h2, ?_⟩
      rw [← hH₁ z.1 n1, ← hH₂ z.2 n2]
      exact h3
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨n1, n2⟩ := hnear (c t i) (c t j) (hTc i) (hTc j) z.1 h1 z.2 h2 h3
      refine ⟨hin₁ z.1 h1 n1, hin₂ z.2 h2 n2, ?_⟩
      rw [hH₁ z.1 n1, hH₂ z.2 n2]
      exact h3
  -- at these points the first arc is the upper one
  have hns : ∀ (u : ℝ) (a' b' : ℝ), F u j b' 2 < F u i a' 2 → ¬ SameParam i j a' b' := by
    rintro u a' b' hlt ⟨rfl, k, hk⟩
    have h1 : F u i a' = F u i b' := by
      have h2 := ((F u).periodic i).int_mul k b'
      rw [show a' = b' + k * (2 * Real.pi) by linarith]
      exact h2
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  have hHover : ∀ a' ∈ Icc (s₀ - w) (s₀ + w), ∀ b' ∈ Icc (t₀ - w) (t₀ + w),
      c t i a' = c t j b' → H.IsOver i a' := by
    intro a' h1 b' h2 h3
    obtain ⟨n1, n2⟩ := hnear (c t i) (c t j) (hTc i) (hTc j) a' h1 b' h2 h3
    have hlt : F t j b' 2 < F t i a' 2 :=
      hη₃' t a' b' (htabs.trans_le hδη₃) (n1.trans_le hηη₃) (n2.trans_le hηη₃)
    have hHeq : H i a' = H j b' := by
      rw [hH₁ a' n1, hH₂ b' n2]
      exact h3
    rw [hH.2 i j a' b' hHeq (hns t a' b' hlt), hG₁ a' n1, hG₂ b' n2]
    exact hlt
  have hDover : ∀ a' ∈ Icc (s₀ - w) (s₀ + w), ∀ b' ∈ Icc (t₀ - w) (t₀ + w),
      c s i a' = c s j b' → D.IsOver i a' := by
    intro a' h1 b' h2 h3
    have hDeq : D i a' = D j b' := by
      rw [hD.1, hD.1]
      exact h3
    obtain ⟨n1, n2⟩ := hnear (D i) (D j) (fun a' => (hDc i a').1) (fun b' => (hDc j b').1)
      a' h1 b' h2 hDeq
    have hlt : F s j b' 2 < F s i a' 2 :=
      hη₃' s a' b' (hsabs.trans_le hδη₃) (n1.trans_le hηη₃) (n2.trans_le hηη₃)
    rw [hD.2 i j a' b' hDeq (hns s a' b' hlt)]
    exact hlt
  have hIoo₁ : ∀ {a'}, a' ∈ Ioo (s₀ - w) s₀ ∨ a' ∈ Ioo s₀ (s₀ + w) →
      a' ∈ Icc (s₀ - w) (s₀ + w) := by
    rintro a' (h | h)
    · exact ⟨h.1.le, by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], h.2.le⟩
  -- the two cases: the crossings are born, or they die
  rcases hσ with rfl | rfl
  · have hnone := hL1 s (by linarith) (by linarith)
    obtain ⟨a₁, b₁, a₂, b₂, ha₁, ha₂, hb₁, hb₂, e₁, e₂, -, huniq⟩ :=
      hL2 t (by linarith) (by linarith)
    refine ⟨R, a false, b false, a true, b true, (a₁, b₁), (a₂, b₂), by linarith, Or.inl
      ⟨⟨hoff, hMD, hMH⟩,
      arcSelfMeet_eq_empty_of_injOn hDinj₁ hsub₁, arcSelfMeet_eq_empty_of_injOn hDinj₂ hsub₂, ?_,
      arcSelfMeet_eq_empty_of_injOn hHinj₁ hsub₁, arcSelfMeet_eq_empty_of_injOn hHinj₂ hsub₂, ?_,
      ha₁.2.trans ha₂.1, hHover a₁ (hIoo₁ (Or.inl ha₁)) b₁ (Ioo_subset_Icc_self hb₁) e₁,
      hHover a₂ (hIoo₁ (Or.inr ha₂)) b₂ (Ioo_subset_Icc_self hb₂) e₂⟩⟩
    · refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨h1, h2, h3⟩ := (hDmeet z).1 hz
      exact hnone z.1 h1 z.2 h2 h3
    · ext z
      rw [hHmeet z]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases huniq z.1 h1 z.2 h2 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · exact Or.inl (Prod.ext h4 h5)
        · exact Or.inr (Prod.ext h4 h5)
      · rintro (rfl | rfl)
        · exact ⟨hIoo₁ (Or.inl ha₁), Ioo_subset_Icc_self hb₁, e₁⟩
        · exact ⟨hIoo₁ (Or.inr ha₂), Ioo_subset_Icc_self hb₂, e₂⟩
  · have hnone := hL1 t (by linarith) (by linarith)
    obtain ⟨a₁, b₁, a₂, b₂, ha₁, ha₂, hb₁, hb₂, e₁, e₂, -, huniq⟩ :=
      hL2 s (by linarith) (by linarith)
    refine ⟨R, a false, b false, a true, b true, (a₁, b₁), (a₂, b₂), by linarith, Or.inr
      ⟨⟨fun l u hO => ⟨(hoff l u hO).1.symm, (hoff l u hO).2.symm⟩, hMH, hMD⟩,
      arcSelfMeet_eq_empty_of_injOn hHinj₁ hsub₁, arcSelfMeet_eq_empty_of_injOn hHinj₂ hsub₂, ?_,
      arcSelfMeet_eq_empty_of_injOn hDinj₁ hsub₁, arcSelfMeet_eq_empty_of_injOn hDinj₂ hsub₂, ?_,
      ha₁.2.trans ha₂.1, hDover a₁ (hIoo₁ (Or.inl ha₁)) b₁ (Ioo_subset_Icc_self hb₁) e₁,
      hDover a₂ (hIoo₁ (Or.inr ha₂)) b₂ (Ioo_subset_Icc_self hb₂) e₂⟩⟩
    · refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨h1, h2, h3⟩ := (hHmeet z).1 hz
      exact hnone z.1 h1 z.2 h2 h3
    · ext z
      rw [hDmeet z]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases huniq z.1 h1 z.2 h2 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · exact Or.inl (Prod.ext h4 h5)
        · exact Or.inr (Prod.ext h4 h5)
      · rintro (rfl | rfl)
        · exact ⟨hIoo₁ (Or.inl ha₁), Ioo_subset_Icc_self hb₁, e₁⟩
        · exact ⟨hIoo₁ (Or.inr ha₂), Ioo_subset_Icc_self hb₂, e₂⟩

/-- **The second Reidemeister move at a tangency.**  Let the vertical projection of the smooth
family `F` of links have a nondegenerate tangency at the time `e` over the point `x` of the
plane.  Then for all small radii `ρ`, every bump function `χ` of radius `ρ` at `x` and all times
`s < e < t` close enough to `e`, the diagram of `F s` and the diagram of the hybrid link
`τ ↦ F (s + (t - s) * χ (π (F e l τ))) l τ`, which is `F t` near `x` and `F s` away from `x`,
differ by a second Reidemeister move, provided the overcrossings of the two diagrams agree away
from the disc of radius `ρ` about `x`. -/
theorem IsTangencyTime.exists_isOmega2
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {i j : Fin n} {s₀ t₀ : ℝ}
    (he : IsTangencyTime (fun u i t => vertProj (F u i t)) e i j s₀ t₀) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (F e i s₀)) ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D H : PlaneDiagram n),
        (∀ l τ, G l τ = F (s + (t - s) * χ (vertProj (F e l τ))) l τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ l τ, vertProj (F e l τ) ∉ Metric.ball (vertProj (F e i s₀)) ρ →
          (H.IsOver l τ ↔ D.IsOver l τ)) →
        D.IsOmega2 H := by
  -- the two points of the link over the tangency lie at different heights
  have hne : F e i s₀ 2 ≠ F e j t₀ 2 := fun heq =>
    he.not_sameParam ((F e).injective (eq_of_vertProj_eq_of_apply_two_eq he.eq heq))
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨ρ₀, hρ₀, h⟩ := he.symm.exists_addsBigon F hF h
    have hx : vertProj (F e i s₀) = vertProj (F e j t₀) := he.eq
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    rw [hx] at hχ ⊢
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
    obtain ⟨R, a, b, a', b', p, q, -, hk⟩ := h s t h1 h2 h3 h4 G D H hG hD hH hover
    exact hk.imp (fun hk => ⟨_, R, j, i, a, b, a', b', p, q, hk⟩) fun hk =>
      ⟨_, R, j, i, a, b, a', b', p, q, hk⟩
  · obtain ⟨ρ₀, hρ₀, h⟩ := he.exists_addsBigon F hF h
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
    obtain ⟨R, a, b, a', b', p, q, -, hk⟩ := h s t h1 h2 h3 h4 G D H hG hD hH hover
    exact hk.imp (fun hk => ⟨_, R, i, j, a, b, a', b', p, q, hk⟩) fun hk =>
      ⟨_, R, i, j, a, b, a', b', p, q, hk⟩

end Diagram
