/-
Pieces of planar networks with one event are planar networks with one event.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Piece
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Oriented
import Canon.Lemmas.DefectTQFT.FRS.Slicing.TurnWord
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Section
import Canon.Lemmas.RibbonGraph.EvalLaws.ReparamCurve

/-!
# Pieces with one event

Between two heights with one horizontal point at most and no coupon, or with one coupon and no
horizontal point, a piece of a planar network, run in its directions, is again a planar network,
without coupons and with at most one turn, or with one coupon and without horizontal points.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsPiece.exists_turn_upright`,
  `DefectTQFT.FrobeniusNetwork.IsPiece.exists_coupon_upright`: upright pieces of any colours.
* `DefectTQFT.FrobeniusNetwork.IsPiece.exists_turn_network`,
  `DefectTQFT.FrobeniusNetwork.IsPiece.exists_coupon_network`: the two kinds of pieces.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.Diagram.InCentrePlane

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- The velocity of a ribbon in the plane of the centres is parallel to it. -/
theorem deriv_strand_fst (hD : D.InCentrePlane) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (deriv (D.strand r) s).1 = 0 := by
  have hd : DifferentiableAt ℝ (D.strand r) s := (D.strand_contDiff r).differentiable (by simp) s
  have h1 : HasDerivWithinAt (fun s => (D.strand r s).1) (deriv (D.strand r) s).1 (Icc 0 1) s :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      hd.hasDerivAt).hasDerivWithinAt
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h1
    ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (1 / 2 : ℝ)).congr (fun x hx => (hD r x hx).1)
      (hD r s hs).1)

end RibbonGraphB.Diagram.InCentrePlane

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y B B' : Boundary C} {T : Diagram X Y} {D : Diagram B B'} {a b : ℝ}

/-- The only horizontal point of the ribbons between the heights is inside and nondegenerate. -/
def HasOneHorizontalBetween (D : Diagram B B') (a b : ℝ) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b → (deriv (D.strand r) s).2.2 = 0 →
    (D.strand r s).2.2 ∈ Ioo a b ∧ iteratedDeriv 2 (fun s => (D.strand r s).2.2) s ≠ 0 ∧
    ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand r' s').2.2 ∈ Icc a b →
      (deriv (D.strand r') s').2.2 = 0 → r' = r ∧ s' = s

/-- Between the heights there is one event at most: one horizontal point and no coupon, or one
coupon and no horizontal point. -/
def IsSlicedBetween (D : Diagram B B') (a b : ℝ) : Prop :=
  ((∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b) ∧ HasOneHorizontalBetween D a b) ∨
  ((∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b → (deriv (D.strand r) s).2.2 ≠ 0) ∧
    ∃ c, (∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Ioo a b) ∧
      ∀ c', ∀ q ∈ unitSquare, (D.plaque c' q).2.2 ∈ Icc a b → c' = c)

theorem scaleHeight_injective (hab : a < b) : Function.Injective (scaleHeight a b) :=
  fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (scaleTrace_injective hab h2)

/-- A piece lies in the plane of the centres. -/
theorem IsPiece.inCentrePlane (h : IsPiece T D a b) (hD : D.InCentrePlane) :
    T.InCentrePlane := by
  intro r s hs
  obtain ⟨r', s', hs', -, e, -, -, y, hy, w, hf⟩ := h.exists_point r hs
  refine ⟨by rw [e]; exact (hD r' s' hs').1, ?_⟩
  rw [hf, slabDeriv_apply]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hD.deriv_strand_fst r' hs', mul_zero,
    add_zero]
  exact mul_pos hy (hD r' s' hs').2

/-- A horizontal point of a piece comes from one of the diagram. -/
theorem IsPiece.exists_horizontal (h : IsPiece T D a b) (hab : a < b)
    (r : Fin T.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h0 : (deriv (T.strand r) s).2.2 = 0) :
    ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, (D.strand r' s').2.2 ∈ Icc a b ∧
      T.strand r s = scaleHeight a b (D.strand r' s') ∧ (deriv (D.strand r') s').2.2 = 0 := by
  obtain ⟨r', s', hs', hmem, e, -, ⟨x, hx, hv⟩, -⟩ := h.exists_point r hs
  refine ⟨r', s', hs', hmem, e, ?_⟩
  have hz := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
  simp only [Prod.smul_snd, smul_eq_mul, h0, mul_zero, slabDeriv_apply] at hz
  refine ((mul_eq_zero.1 ((mul_eq_zero.1 hz.symm).resolve_left
    (mul_ne_zero hx.ne' (outward_ne_zero _))))).resolve_left ?_
  exact inv_ne_zero (sub_pos.2 hab).ne'

/-- An annulus has two horizontal points in one period. -/
theorem exists_two_horizontal {r : Fin T.graph.ribbons} (hr : T.graph.annular r = true) :
    ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, (deriv (T.strand r) s₁).2.2 = 0 ∧
      (deriv (T.strand r) s₂).2.2 = 0 ∧ T.strand r s₁ ≠ T.strand r s₂ := by
  have hd : Differentiable ℝ (T.strand r) := (T.strand_contDiff r).differentiable (by simp)
  have hper := (T.annular_periodic r hr).1
  have hz : ∀ u, deriv (fun s => (T.strand r s).2.2) u = (deriv (T.strand r) u).2.2 := fun u =>
    (TangleB.Curve.deriv_snd_snd (hd u)).symm
  have hcont : Continuous fun s => (T.strand r s).2.2 := hd.continuous.snd.snd
  obtain ⟨c₁, hc₁, h₁⟩ := exists_deriv_eq_zero (f := fun s => (T.strand r s).2.2) zero_lt_one
    hcont.continuousOn (by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hper 0).symm)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_deriv_eq_zero (f := fun s => (T.strand r s).2.2)
    (lt_add_one c₁) hcont.continuousOn (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hper c₁).symm)
  rw [hz] at h₁ h₂
  have hd' : Function.Periodic (deriv (T.strand r)) 1 := fun x => by
    rw [← deriv_comp_add_const, show (fun x => T.strand r (x + 1)) = T.strand r from funext hper]
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, |c₁ - u| ≠ 0 → |c₁ - u| < 1 → T.strand r c₁ ≠ T.strand r u := by
    intro u hu h0 h1 e
    rcases (T.strand_injective r r c₁ u (Ioo_subset_Icc_self hc₁) hu e).2 with e' | ⟨-, e'⟩
    · exact h0 (by simp [e'])
    · exact h1.ne e'
  rcases le_or_gt c₂ 1 with h | h
  · refine ⟨c₁, Ioo_subset_Icc_self hc₁, c₂, ⟨by linarith [hc₁.1, hc₂.1], h⟩, h₁, h₂,
      hne c₂ ⟨by linarith [hc₁.1, hc₂.1], h⟩ ?_ ?_⟩
    · exact abs_ne_zero.2 (by linarith [hc₂.1])
    · rw [abs_lt]
      constructor <;> linarith [hc₁.1, hc₁.2, hc₂.1, hc₂.2]
  · have hu : c₂ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hc₁.2, hc₂.2]⟩
    refine ⟨c₁, Ioo_subset_Icc_self hc₁, c₂ - 1, hu, h₁, ?_, hne _ hu ?_ ?_⟩
    · rw [hd'.sub_eq]
      exact h₂
    · exact abs_ne_zero.2 (by linarith [hc₂.2])
    · rw [abs_lt]
      constructor <;> linarith [hc₁.1, hc₁.2, hc₂.1, hc₂.2]

/-- A piece with one horizontal point at most has no annulus. -/
theorem IsPiece.annular_eq_false (h : IsPiece T D a b) (hab : a < b)
    (hone : HasOneHorizontalBetween D a b) (r : Fin T.graph.ribbons) :
    T.graph.annular r = false := by
  by_contra hr
  obtain ⟨s₁, hs₁, s₂, hs₂, h₁, h₂, hne⟩ := exists_two_horizontal (by simpa using hr)
  obtain ⟨r₁, u₁, hu₁, hm₁, e₁, hz₁⟩ := h.exists_horizontal hab r hs₁ h₁
  obtain ⟨r₂, u₂, hu₂, hm₂, e₂, hz₂⟩ := h.exists_horizontal hab r hs₂ h₂
  obtain ⟨rfl, rfl⟩ := (hone r₁ u₁ hu₁ hm₁ hz₁).2.2 r₂ u₂ hu₂ hm₂ hz₂
  exact hne (e₁.trans e₂.symm)

/-- Nondegenerate horizontal points stay nondegenerate in a piece. -/
theorem IsPiece.iteratedDeriv_ne_zero (h : IsPiece T D a b) (hab : a < b)
    (hann : ∀ r, D.graph.annular r = false) (r : Fin T.graph.ribbons) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {r' : Fin D.graph.ribbons} {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : T.strand r s = scaleHeight a b (D.strand r' s'))
    (h0 : (deriv (D.strand r') s').2.2 = 0)
    (h2 : iteratedDeriv 2 (fun s => (D.strand r' s).2.2) s' ≠ 0) :
    iteratedDeriv 2 (fun s => (T.strand r s).2.2) s ≠ 0 := by
  classical
  set ba : ℝ := b - a with hba'
  have hba : ba ≠ 0 := (sub_pos.2 hab).ne'
  set unscale : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, p.2.1, a + ba * p.2.2) with hun
  have hunc : ContDiff ℝ ∞ unscale :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.add
      (contDiff_const.mul contDiff_snd.snd)))
  have hus : ∀ p, unscale (scaleHeight a b p) = p := fun p => by
    simp only [hun, scaleHeight]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show a + ba * ((p.2.2 - a) / (b - a)) = p.2.2
    rw [hba']
    field_simp [hba' ▸ hba]
    ring
  have hinj : InjOn (D.strand r') (Icc 0 1) := fun u hu v hv e => by
    rcases (D.strand_injective r' r' u v hu hv e).2 with e' | ⟨e', -⟩
    · exact e'
    · simp [hann] at e'
  obtain ⟨σ, hσ, hσγ⟩ := ArcInverse.exists_contDiff_leftInverse (D.strand_contDiff r') hinj
    fun t ht => by simpa using (D.framing_independent r' t ht).ne_zero 0
  set φ : ℝ → ℝ := fun u => σ (unscale (T.strand r u)) with hφ
  have hφc : ContDiff ℝ ∞ φ := hσ.comp (hunc.comp (T.strand_contDiff r))
  -- nearby points of the piece come from the same ribbon
  have hother : ∀ᶠ u in 𝓝 s, u ∈ Icc (0 : ℝ) 1 ∧ ∀ ρ, ∀ v ∈ Icc (0 : ℝ) 1,
      unscale (T.strand r u) = D.strand ρ v → ρ = r' := by
    have hKc : IsClosed (⋃ ρ ∈ {ρ | ρ ≠ r'}, D.strand ρ '' Icc 0 1) :=
      ((toFinite _).isClosed_biUnion fun ρ _ =>
        (isCompact_Icc.image (D.strand_contDiff ρ).continuous).isClosed)
    have hp : unscale (T.strand r s) ∈ (⋃ ρ ∈ {ρ | ρ ≠ r'}, D.strand ρ '' Icc 0 1)ᶜ := by
      rw [e, hus]
      simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
      intro ρ hρ v hv e'
      exact hρ (D.strand_injective ρ r' v s' hv hs' e').1
    filter_upwards [Icc_mem_nhds hs.1 hs.2,
      (hunc.comp (T.strand_contDiff r)).continuous.continuousAt (hKc.isOpen_compl.mem_nhds hp)]
      with u hu hu'
    refine ⟨hu, fun ρ v hv e' => by_contra fun hne => hu' ?_⟩
    exact mem_biUnion (show ρ ∈ {ρ | ρ ≠ r'} from hne) ⟨v, hv, e'.symm⟩
  have hloc : (fun u => (T.strand r u).2.2) =ᶠ[𝓝 s]
      fun u => ((D.strand r' (φ u)).2.2 - a) / ba := by
    filter_upwards [hother] with u hu
    obtain ⟨ρ, v, hv, -, ev, -⟩ := h.exists_point r hu.1
    obtain rfl := hu.2 ρ v hv (by rw [ev, hus])
    rw [show φ u = v by rw [hφ]; simp only [ev, hus, hσγ v hv]]
    rw [ev]
    rfl
  have hφs : φ s = s' := by
    rw [hφ]
    simp only [e, hus, hσγ s' hs']
  have hne : deriv φ s ≠ 0 := by
    intro hz
    have hDd : Differentiable ℝ (D.strand r') := (D.strand_contDiff r').differentiable (by simp)
    have hTd : Differentiable ℝ (T.strand r) := (T.strand_contDiff r).differentiable (by simp)
    have hl : T.strand r =ᶠ[𝓝 s] fun u => scaleHeight a b (D.strand r' (φ u)) := by
      filter_upwards [hother] with u hu
      obtain ⟨ρ, v, hv, -, ev, -⟩ := h.exists_point r hu.1
      obtain rfl := hu.2 ρ v hv (by rw [ev, hus])
      rw [show φ u = v by rw [hφ]; simp only [ev, hus, hσγ v hv]]
      exact ev
    refine (T.framing_independent r s (Ioo_subset_Icc_self hs)).ne_zero 0 ?_
    show deriv (T.strand r) s = 0
    have hcomp : HasDerivAt (fun u => D.strand r' (φ u))
        (deriv φ s • deriv (D.strand r') (φ s)) s :=
      (hDd (φ s)).hasDerivAt.scomp s ((hφc.differentiable (by simp)) s).hasDerivAt
    rw [hz, zero_smul] at hcomp
    have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hcomp
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hcomp
    have h3 := ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hcomp).sub_const
        a).div_const (b - a)
    have := h1.prodMk (h2.prodMk h3)
    simp only [map_zero, zero_div] at this
    exact (this.congr_of_eventuallyEq hl).deriv
  rw [(hloc.iteratedDeriv_eq 2), iteratedDeriv_eq_iterate]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [iteratedDeriv_eq_iterate] at h2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h2
  set f : ℝ → ℝ := fun v => (D.strand r' v).2.2 with hf
  have hfc : ContDiff ℝ ∞ f := (D.strand_contDiff r').snd.snd
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hfc).2
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφc).2
  have e1 : deriv (fun u => (f (φ u) - a) / ba) = fun u => deriv f (φ u) * deriv φ u / ba :=
    funext fun u => ((((hfc.differentiable (by simp) (φ u)).hasDerivAt.comp u
      (hφc.differentiable (by simp) u).hasDerivAt).sub_const a).div_const ba).deriv
  have hfd : deriv f s' = 0 := by
    rw [hf, ← TangleB.Curve.deriv_snd_snd ((D.strand_contDiff r').differentiable (by simp) s')]
    exact h0
  have hd : HasDerivAt (fun u => deriv f (φ u) * deriv φ u / ba)
      ((deriv (deriv f) (φ s) * deriv φ s * deriv φ s +
        deriv f (φ s) * deriv (deriv φ) s) / ba) s :=
    ((((hf'.differentiable (by simp) (φ s)).hasDerivAt.comp s
      (hφc.differentiable (by simp) s).hasDerivAt)).mul
        (hφ'.differentiable (by simp) s).hasDerivAt).div_const ba
  rw [e1, hd.deriv]
  simp only [hφs, hfd, zero_mul, add_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 hne) hne) hba

/-- **An upright piece without coupons and with one horizontal point at most.** -/
theorem IsPiece.exists_turn_upright (h : IsPiece T D a b)
    (hplane : ∀ T' : Diagram X Y, IsPiece T' D a b → T'.InCentrePlane)
    (hannD : ∀ r, D.graph.annular r = false) (hab : a < b)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b)
    (hone : HasOneHorizontalBetween D a b) :
    ∃ T' : Diagram X Y, T'.figure = T.figure ∧ (∀ r, T'.graph.dir r = true) ∧
      IsUprightDiagram T' ∧ T'.graph.coupons = 0 ∧ T'.HasAtMostOneTurn := by
  obtain ⟨T', hfig, hdir⟩ := T.exists_dir_eq_true
  have h' : IsPiece T' D a b := by rw [IsPiece, hfig]; exact h
  have h0 : T'.graph.coupons = 0 := by
    by_contra hne
    obtain ⟨c', ⟨q, hq, hmem⟩, -⟩ := h'.exists_coupon ⟨0, Nat.pos_of_ne_zero hne⟩
    exact hc c' q hq hmem
  have hann := h'.annular_eq_false hab hone
  have hnoc : IsEmpty (Fin T'.graph.coupons) := by rw [h0]; exact Fin.isEmpty
  refine ⟨T', hfig, hdir,
    { annular := hann
      ends := fun _ _ c => isEmptyElim c
      inPlane := hplane T' h'
      upright := fun c => isEmptyElim c
      legs_ne := fun c => isEmptyElim c }, h0, ?_⟩
  intro r t ht hflat
  -- the course runs the ribbon backwards
  have hcd : ∀ ρ u, (deriv (T'.course ρ) u).2.2 = -(deriv (T'.strand ρ) (1 - u)).2.2 := by
    intro ρ u
    rw [T'.deriv_course, hdir]
    simp [outward, dirParam, toBoxL]
  have hs : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hcd, neg_eq_zero] at hflat
  obtain ⟨r', s', hs', hmem, e, hz⟩ := h'.exists_horizontal hab r hs hflat
  obtain ⟨hin, hnd, huniq⟩ := hone r' s' hs' hmem hz
  have htin : t ∈ Ioo (0 : ℝ) 1 := by
    have hfree : ∀ b' : Fin T'.graph.ribbons × Bool, T'.graph.IsFree b' := fun b' =>
      ⟨hann _, fun c _ => isEmptyElim c⟩
    have hne : ∀ eb : Bool, 1 - t ≠ level eb := fun eb he => by
      obtain ⟨top, _, -, -, -, h1, -⟩ := T'.free_end (r, eb) (hfree _)
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (e.symm.trans ((congrArg _ he).trans h1))
      simp only [scaleHeight] at h3
      rw [div_eq_iff (sub_pos.2 hab).ne'] at h3
      cases top <;> simp [level] at h3 <;> linarith [hin.1, hin.2]
    refine ⟨ht.1.lt_of_ne fun h0' => hne true (by simp [level, ← h0']),
      ht.2.lt_of_ne fun h1' => hne false (by simp [level, h1'])⟩
  refine ⟨htin, ?_, ?_⟩
  · have hfn : (fun τ => (T'.course r τ).2.2) = fun τ => (fun s => (T'.strand r s).2.2) (1 - τ) :=
      funext fun τ => by simp [Diagram.course, hdir, dirParam, toBox]
    rw [hfn, iteratedDeriv_comp_const_sub 2 (fun s => (T'.strand r s).2.2) (1 : ℝ)]
    simpa using h'.iteratedDeriv_ne_zero hab hannD r
      ⟨by linarith [htin.2], by linarith [htin.1]⟩ hs' e hz hnd
  · intro r₂ t₂ ht₂ hflat₂
    rw [hcd, neg_eq_zero] at hflat₂
    have hs₂ : 1 - t₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    obtain ⟨r₃, s₃, hs₃, hmem₃, e₃, hz₃⟩ := h'.exists_horizontal hab r₂ hs₂ hflat₂
    obtain ⟨rfl, rfl⟩ := huniq r₃ s₃ hs₃ hmem₃ hz₃
    obtain ⟨rfl, h2 | ⟨h2, -⟩⟩ := T'.strand_injective r₂ r _ _ hs₂ hs (e₃.trans e.symm)
    · exact ⟨rfl, by linarith⟩
    · simp [hann] at h2

/-- The derivative of an upright rectangle on the unit square. -/
theorem fderiv_plaque_upright {E : Diagram X Y} {c : Fin E.graph.coupons} {l r lo hi : ℝ}
    (he : ∀ q ∈ unitSquare, E.plaque c q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    fderiv ℝ (E.plaque c) q v = (0, (r - l) * v.1, (hi - lo) * v.2) := by
  have hU : UniqueDiffWithinAt ℝ unitSquare q :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have h : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), l + (r - l) * q.1, lo + (hi - lo) * q.2))
      _ q :=
    (hasFDerivAt_const ((1 : ℝ) / 2) q).prodMk
      (((h1.const_mul (r - l)).const_add l).prodMk ((h2.const_mul (hi - lo)).const_add lo))
  rw [← ((E.plaque_contDiff c).differentiable (by simp) q).fderivWithin hU,
    fderivWithin_congr (fun q hq => he q hq) (he q hq), h.differentiableAt.fderivWithin hU,
    h.fderiv]
  rfl

/-- The height of the velocity of a leg of an upright coupon, taken from the leg outwards. -/
theorem outward_mul_deriv_pos {E : Diagram X Y} {c : Fin E.graph.coupons} {l r lo hi : ℝ}
    (hlh : lo < hi)
    (he : ∀ q ∈ unitSquare, E.plaque c q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    {ρ : Fin E.graph.ribbons} {e top : Bool} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : IsLegAt (E.strand ρ) (E.framing ρ) (E.plaque c) e top x) :
    0 < outward top * (-outward e * (deriv (E.strand ρ) (level e)).2.2) := by
  obtain ⟨-, ⟨u, w, hw, hv⟩, -⟩ := h
  have hq : (x, level top) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  have hz := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
  simp only [fderiv_plaque_upright he hq, Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero,
    mul_one, zero_add] at hz
  rw [hz]
  have : 0 < hi - lo := sub_pos.2 hlh
  cases top <;> simp [outward] <;> positivity

/-- The legs of a coupon of a piece are those of the coupon it comes from, on the same bases. -/
theorem IsPiece.legs_points (h' : IsPiece T D a b) (hab : a < b) {c₀ : Fin D.graph.coupons}
    (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo a b) {c : Fin T.graph.coupons}
    (hcp : ∀ q ∈ unitSquare, T.plaque c q = scaleHeight a b (D.plaque c₀ q)) (top : Bool) :
    List.Forall₂ (fun p p' => T.strand p.1 (level p.2) = scaleHeight a b (D.strand p'.1 (level p'.2)) ∧
        T.colouring.ribbon p.1 = D.colouring.ribbon p'.1)
      (T.graph.legs c top) (D.graph.legs c₀ top) := by
  obtain ⟨xs, hxs, hxs01, hF⟩ := T.legs_attached c top
  obtain ⟨ys, hys, hys01, hG⟩ := D.legs_attached c₀ top
  have hlev : ∀ {z : ℝ}, z ∈ Ioo (0 : ℝ) 1 → (z, level top) ∈ unitSquare := fun hz =>
    ⟨Ioo_subset_Icc_self hz, by cases top <;> simp [level]⟩
  have hsub : ∀ x ∈ xs, x ∈ ys := by
    intro x hx
    obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
    have hl := hF.get (i := n) (by rw [hF.length_eq]; exact n.2) n.2
    obtain ⟨p, hp⟩ : ∃ p, p = (T.graph.legs c top).get ⟨n, by rw [hF.length_eq]; exact n.2⟩ :=
      ⟨_, rfl⟩
    rw [← hp, Fin.eta, hn] at hl
    obtain ⟨r', s', hs', -, e, -⟩ := h'.exists_point p.1 (s := level p.2)
      (by cases p.2 <;> simp [level])
    have e' : D.strand r' s' = D.plaque c₀ (x, level top) :=
      scaleHeight_injective hab (e.symm.trans (hl.1.trans (hcp _ (hlev (hxs01 x hx)))))
    obtain ⟨eb, top', hmem, rfl, htop⟩ :=
      D.strand_plaque r' c₀ s' _ hs' (hlev (hxs01 x hx)) e'
    obtain rfl : top' = top := by cases top <;> cases top' <;> simp [level] at htop ⊢
    obtain ⟨m, hm⟩ := List.mem_iff_get.1 hmem
    have hg := hG.get (i := m) m.2 (by rw [← hG.length_eq]; exact m.2)
    rw [Fin.eta, hm] at hg
    obtain ⟨y, hy⟩ : ∃ y, y = ys.get ⟨m, by rw [← hG.length_eq]; exact m.2⟩ := ⟨_, rfl⟩
    rw [← hy] at hg
    have hyy : y ∈ ys := hy ▸ List.get_mem _ _
    have := (D.plaque_injective c₀ c₀ _ _ (hlev (hys01 y hyy)) (hlev (hxs01 x hx))
      (hg.1.symm.trans e')).2
    exact (Prod.mk.inj this).1 ▸ hyy
  have hsup : ∀ y ∈ ys, y ∈ xs := by
    intro y hy
    obtain ⟨n, hn⟩ := List.mem_iff_get.1 hy
    have hl := hG.get (i := n) (by rw [hG.length_eq]; exact n.2) n.2
    obtain ⟨p, hp⟩ : ∃ p, p = (D.graph.legs c₀ top).get ⟨n, by rw [hG.length_eq]; exact n.2⟩ :=
      ⟨_, rfl⟩
    rw [← hp, Fin.eta, hn] at hl
    obtain ⟨ρ, s, hs, e, -⟩ := h'.exists_of_point p.1 (s' := level p.2)
      (by cases p.2 <;> simp [level])
      (by rw [hl.1]; exact Ioo_subset_Icc_self (hin _ (hlev (hys01 y hy))))
    have e' : T.strand ρ s = T.plaque c (y, level top) := by
      rw [e, hl.1, hcp _ (hlev (hys01 y hy))]
    obtain ⟨eb, top', hmem, rfl, htop⟩ := T.strand_plaque ρ c s _ hs (hlev (hys01 y hy)) e'
    obtain rfl : top' = top := by cases top <;> cases top' <;> simp [level] at htop ⊢
    obtain ⟨m, hm⟩ := List.mem_iff_get.1 hmem
    have hg := hF.get (i := m) m.2 (by rw [← hF.length_eq]; exact m.2)
    rw [Fin.eta, hm] at hg
    obtain ⟨x, hx⟩ : ∃ x, x = xs.get ⟨m, by rw [← hF.length_eq]; exact m.2⟩ := ⟨_, rfl⟩
    rw [← hx] at hg
    have hxx : x ∈ xs := hx ▸ List.get_mem _ _
    have := (T.plaque_injective c c _ _ (hlev (hxs01 x hxx)) (hlev (hys01 y hy))
      (hg.1.symm.trans e')).2
    exact (Prod.mk.inj this).1 ▸ hxx
  obtain rfl : xs = ys := List.Pairwise.eq_of_mem_iff hxs.pairwise hys.pairwise
    fun x => ⟨hsub x, hsup x⟩
  refine List.forall₂_iff_get.2 ⟨hF.length_eq.trans hG.length_eq.symm, fun i hi hi' => ?_⟩
  have hi'' : i < xs.length := hF.length_eq ▸ hi
  have e : T.strand _ _ = scaleHeight a b (D.strand _ _) :=
    ((hF.get hi hi'').1.trans (hcp _ (hlev (hxs01 _ (List.getElem_mem hi''))))).trans
      (congrArg (scaleHeight a b) (hG.get hi' hi'').1).symm
  refine ⟨e, ?_⟩
  obtain ⟨r', s', hs', -, e', hc', -⟩ := h'.exists_point ((T.graph.legs c top).get ⟨i, hi⟩).1
    (s := level ((T.graph.legs c top).get ⟨i, hi⟩).2)
    (by cases ((T.graph.legs c top).get ⟨i, hi⟩).2 <;> simp [level])
  rw [hc', (D.strand_injective r' _ s' _ hs'
    (by cases ((D.graph.legs c₀ top).get ⟨i, hi'⟩).2 <;> simp [level])
    (scaleHeight_injective hab (e'.symm.trans e))).1]

/-- The legs of a coupon of a piece, run in their directions, are those of the coupon it comes
from, on the same bases and in the same ends. -/
theorem IsPiece.legs_coupon (h' : IsPiece T D a b) (hab : a < b)
    (hdir : ∀ r, T.graph.dir r = true) {c₀ : Fin D.graph.coupons}
    (hends : ∀ r e top, (r, e) ∈ D.graph.legs c₀ top → e = !top ∧ D.graph.dir r = true)
    (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo a b) {c : Fin T.graph.coupons}
    (hcp : ∀ q ∈ unitSquare, T.plaque c q = scaleHeight a b (D.plaque c₀ q)) {l r lo hi lo' hi' : ℝ}
    (hlh : lo < hi) (hlh' : lo' < hi')
    (hup : ∀ q ∈ unitSquare, D.plaque c₀ q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    (hup' : ∀ q ∈ unitSquare, T.plaque c q = (1 / 2, l + (r - l) * q.1, lo' + (hi' - lo') * q.2))
    (top : Bool) :
    List.Forall₂ (fun p p' => T.strand p.1 (level p.2) = scaleHeight a b (D.strand p'.1 (level p'.2)) ∧
        T.colouring.ribbon p.1 = D.colouring.ribbon p'.1)
      (T.graph.legs c top) (D.graph.legs c₀ top) ∧
      ∀ p ∈ T.graph.legs c top, p.2 = !top := by
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨xs, hxs, hxs01, hF⟩ := T.legs_attached c top
  obtain ⟨ys, hys, hys01, hG⟩ := D.legs_attached c₀ top
  have hlev : ∀ {z : ℝ}, z ∈ Ioo (0 : ℝ) 1 → (z, level top) ∈ unitSquare := fun hz =>
    ⟨Ioo_subset_Icc_self hz, by cases top <;> simp [level]⟩
  refine ⟨h'.legs_points hab hin hcp top, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hp
  have hn' : n.1 < xs.length := by rw [← hF.length_eq]; exact n.2
  have hl := hF.get (i := n) n.2 hn'
  rw [Fin.eta, hn] at hl
  have hx : xs.get ⟨n, hn'⟩ ∈ xs := List.get_mem _ _
  have hpos := outward_mul_deriv_pos hlh' hup' (hxs01 _ hx) hl
  -- the tangent of the piece points as that of the coupon
  obtain ⟨r', s', hs', -, e, -, ⟨x', hx', hv⟩, -⟩ := h'.exists_point p.1 (s := level p.2)
    (by cases p.2 <;> simp [level])
  have e' : D.strand r' s' = D.plaque c₀ (xs.get ⟨n, hn'⟩, level top) :=
    scaleHeight_injective hab (e.symm.trans (hl.1.trans (hcp _ (hlev (hxs01 _ hx)))))
  obtain ⟨eb, top', hmem, rfl, htop⟩ :=
    D.strand_plaque r' c₀ s' _ hs' (hlev (hxs01 _ hx)) e'
  obtain rfl : top' = top := by cases top <;> cases top' <;> simp [level] at htop ⊢
  obtain ⟨m, hm⟩ := List.mem_iff_get.1 hmem
  have hm' : m.1 < ys.length := by rw [← hG.length_eq]; exact m.2
  have hg := hG.get (i := m) m.2 hm'
  rw [Fin.eta, hm] at hg
  have hy : ys.get ⟨m, hm'⟩ ∈ ys := List.get_mem _ _
  have hposD := outward_mul_deriv_pos hlh hup (hys01 _ hy) hg
  have heb : eb = !top' := (hends r' eb top' hmem).1
  rw [heb] at hposD
  have hz := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
  simp only [hdir, (hends r' eb top' hmem).2, Prod.smul_snd, smul_eq_mul, slabDeriv_apply,
    outward, if_true, one_mul, mul_one, heb] at hz
  rw [hz] at hpos
  have hk : 0 < x' * (b - a)⁻¹ := mul_pos hx' (inv_pos.2 hba)
  obtain ⟨ρ, pe⟩ := p
  cases top' <;> cases pe <;> simp [outward] at hpos hposD ⊢ <;> nlinarith

/-- **An upright piece with one coupon and without horizontal points.** -/
theorem IsPiece.exists_coupon_upright (h : IsPiece T D a b)
    (hplane : ∀ T' : Diagram X Y, IsPiece T' D a b → T'.InCentrePlane) (hab : a < b)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {c₀ : Fin D.graph.coupons} (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo a b)
    (honly : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc a b → c = c₀)
    (hends : ∀ r e top, (r, e) ∈ D.graph.legs c₀ top → e = !top ∧ D.graph.dir r = true)
    (hrect : ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ q ∈ unitSquare, D.plaque c₀ q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    (hne₀ : ∃ top, D.graph.legs c₀ top ≠ []) :
    ∃ T' : Diagram X Y, T'.figure = T.figure ∧ (∀ r, T'.graph.dir r = true) ∧
      IsUprightDiagram T' ∧ T'.graph.coupons = 1 ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (T'.strand r) s).2.2 ≠ 0) ∧
      ∀ c, Arrow.mk (T'.colouring.coupon c) = Arrow.mk (D.colouring.coupon c₀) ∧
        (∀ q ∈ unitSquare, T'.plaque c q = scaleHeight a b (D.plaque c₀ q)) ∧
        ∀ top, List.Forall₂ (fun p p' =>
            T'.strand p.1 (level p.2) = scaleHeight a b (D.strand p'.1 (level p'.2)) ∧
              T'.colouring.ribbon p.1 = D.colouring.ribbon p'.1)
          (T'.graph.legs c top) (D.graph.legs c₀ top) := by
  obtain ⟨T', hfig, hdir⟩ := T.exists_dir_eq_true
  have h' : IsPiece T' D a b := by rw [IsPiece, hfig]; exact h
  have hba : 0 < b - a := sub_pos.2 hab
  have hmono' : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (T'.strand r) s).2.2 ≠ 0 := fun r s hs h0 => by
    obtain ⟨r', s', hs', hmem, -, hz⟩ := h'.exists_horizontal hab r hs h0
    exact hmono r' s' hs' hmem hz
  have hann : ∀ r, T'.graph.annular r = false := fun r => by
    by_contra hr
    obtain ⟨s₁, hs₁, -, -, h₁, -⟩ := exists_two_horizontal (by simpa using hr)
    exact hmono' r s₁ hs₁ h₁
  have hcp : ∀ c, (∀ q ∈ unitSquare, T'.plaque c q = scaleHeight a b (D.plaque c₀ q)) ∧
      Arrow.mk (T'.colouring.coupon c) = Arrow.mk (D.colouring.coupon c₀) := fun c => by
    obtain ⟨c', ⟨q, hq, hmem⟩, e1, e2⟩ := h'.exists_coupon c
    obtain rfl := honly c' q hq hmem
    exact ⟨e1, e2⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by constructor <;> simp
  have h1 : T'.graph.coupons = 1 := by
    obtain ⟨c, -⟩ := h'.exists_of_coupon c₀ h00 (Ioo_subset_Icc_self (hin _ h00))
    have hall : ∀ c₁ c₂ : Fin T'.graph.coupons, c₁ = c₂ := fun c₁ c₂ =>
      (T'.plaque_injective c₁ c₂ _ _ h00 h00
        (((hcp c₁).1 _ h00).trans ((hcp c₂).1 _ h00).symm)).1
    have : Unique (Fin T'.graph.coupons) := ⟨⟨c⟩, fun c' => hall c' c⟩
    have := Fintype.card_unique (α := Fin T'.graph.coupons)
    rwa [Fintype.card_fin] at this
  obtain ⟨l, r, lo, hi, hlr, hlh, hup⟩ := hrect
  have hup' : ∀ c, ∀ q ∈ unitSquare, T'.plaque c q =
      (1 / 2, l + (r - l) * q.1,
        (lo - a) / (b - a) + ((hi - a) / (b - a) - (lo - a) / (b - a)) * q.2) := by
    intro c q hq
    rw [(hcp c).1 q hq, hup q hq, scaleHeight]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (lo + (hi - lo) * q.2 - a) / (b - a) = _
    field_simp
    ring
  have hlh' : (lo - a) / (b - a) < (hi - a) / (b - a) :=
    div_lt_div_of_pos_right (by linarith) hba
  -- the legs on a base correspond to those of the coupon
  have hlegs : ∀ c top, List.Forall₂ (fun p p' =>
        T'.strand p.1 (level p.2) = scaleHeight a b (D.strand p'.1 (level p'.2)) ∧
          T'.colouring.ribbon p.1 = D.colouring.ribbon p'.1)
      (T'.graph.legs c top) (D.graph.legs c₀ top) ∧
      ∀ p ∈ T'.graph.legs c top, p.2 = !top := fun c =>
    h'.legs_coupon hab hdir hends hin (hcp c).1 hlh hlh' hup (hup' c)
  refine ⟨T', hfig, hdir,
    { annular := hann
      ends := fun r e c top hm => (hlegs c top).2 (r, e) hm
      inPlane := hplane T' h'
      upright := fun c => ⟨l, r, _, _, hlr, hlh', hup' c⟩
      legs_ne := fun c => ?_ }, h1, hmono',
    fun c => ⟨(hcp c).2, (hcp c).1, fun top => (hlegs c top).1⟩⟩
  obtain ⟨top, hne⟩ := hne₀
  exact ⟨top, fun h0 => hne (List.length_eq_zero_iff.1 (by
    rw [← (hlegs c top).1.length_eq, h0]; rfl))⟩

variable (A : C) [FrobeniusObj A]

/-- **A piece without coupons and with one horizontal point at most.** -/
theorem IsPiece.exists_turn_network (h : IsPiece T D a b) (hD : IsPlanarNetwork A D) (hab : a < b)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b)
    (hone : HasOneHorizontalBetween D a b) :
    ∃ T' : Diagram X Y, T'.figure = T.figure ∧ IsPlanarNetwork A T' ∧ T'.graph.coupons = 0 ∧
      T'.HasAtMostOneTurn := by
  obtain ⟨T', hfig, hdir, hu, h0, hturn⟩ := h.exists_turn_upright (fun _ h' => h'.inCentrePlane hD.inPlane) hD.annular hab hc hone
  have h' : IsPiece T' D a b := by rw [IsPiece, hfig]; exact h
  have : IsEmpty (Fin T'.graph.coupons) := by rw [h0]; exact Fin.isEmpty
  refine ⟨T', hfig, ⟨hu.annular, fun r => ?_, fun r _ _ _ _ => hdir r, hu.inPlane,
    fun c => isEmptyElim c, fun c => isEmptyElim c⟩, h0, hturn⟩
  obtain ⟨r', -, -, -, -, e, -⟩ := h'.exists_point r (left_mem_Icc.2 zero_le_one)
  rw [e, hD.colour]

/-- **A piece with one coupon and without horizontal points.** -/
theorem IsPiece.exists_coupon_network (h : IsPiece T D a b) (hD : IsPlanarNetwork A D) (hab : a < b)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {c₀ : Fin D.graph.coupons} (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo a b)
    (honly : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc a b → c = c₀) :
    ∃ T' : Diagram X Y, T'.figure = T.figure ∧ IsPlanarNetwork A T' ∧ T'.graph.coupons = 1 ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (T'.strand r) s).2.2 ≠ 0 := by
  obtain ⟨T', hfig, hdir, hu, h1, hmono', hc'⟩ :=
    h.exists_coupon_upright (fun _ h' => h'.inCentrePlane hD.inPlane) hab hmono hin honly
      (fun r e top hm => ⟨hD.isUpright.ends r e c₀ top hm, hD.dir r e c₀ top hm⟩) (hD.upright c₀)
      (hD.isUpright.legs_ne c₀)
  have h' : IsPiece T' D a b := by rw [IsPiece, hfig]; exact h
  refine ⟨T', hfig, ⟨hu.annular, fun r => ?_, fun r _ _ _ _ => hdir r, hu.inPlane, hu.upright,
      fun c => ?_⟩,
    h1, hmono'⟩
  · obtain ⟨r', -, -, -, -, e, -⟩ := h'.exists_point r (left_mem_Icc.2 zero_le_one)
    rw [e, hD.colour]
  obtain ⟨harr, -, hl⟩ := hc' c
  have hlt := (hl true).length_eq
  have hlf := (hl false).length_eq
  have het : ∀ p ∈ T'.graph.legs c true, p.2 = !true := fun p hp => hu.ends p.1 p.2 c true hp
  have hef : ∀ p ∈ T'.graph.legs c false, p.2 = !false := fun p hp => hu.ends p.1 p.2 c false hp
  have hnil : ∀ {L : List (Fin T'.graph.ribbons × Bool)}, L.length = 0 → L = [] := fun h =>
    List.length_eq_zero_iff.1 h
  rcases hD.coupon c₀ with ⟨n, rs, hn, h₁, h₂, h₃⟩ | ⟨_, _, h₁, h₂, h₃⟩ <;>
    rw [h₁] at hlf <;> rw [h₂] at hlt
  · refine Or.inl ⟨n, (T'.graph.legs c true).map Prod.fst, by simpa [hn] using hlt, hnil hlf, ?_,
      harr.trans h₃⟩
    rw [List.map_map]
    exact (List.map_id _).symm.trans
      (List.map_congr_left fun p hp => Prod.ext rfl (het p hp :))
  · obtain ⟨⟨u, eu⟩, ⟨v, ev⟩, hl⟩ := List.length_eq_two.1 hlf
    simp only [hl, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Bool.not_false] at hef
    obtain ⟨rfl, rfl⟩ := hef
    exact Or.inr ⟨u, v, hl, hnil hlt, harr.trans h₃⟩

end DefectTQFT.FrobeniusNetwork

end
