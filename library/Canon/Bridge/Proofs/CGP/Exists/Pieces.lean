import Canon.Bridge.Proofs.CGP.Exists.SingleStep
import Canon.RibbonGraph.Boundary

/-!
# Closed ribbon graphs in a vector space as curves and squares

The pieces of a closed ribbon graph in a vector space, given as points and vectors that agree with
those of the graph on the parameter domains and are differentiable on all parameters, satisfy the
conditions of a graph with ordinary derivatives.

## Main definitions

* `Canon.ClosedEmbeddedRibbonGraph.IsPieces`: the conditions.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.isPieces_of_hasPieces`
* `Canon.ClosedEmbeddedRibbonGraph.attached_of_endpoint`: in a continuous family of pieces every
  arc stays at its place.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Canon.ClosedEmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cores `x` with vectors `v` and the squares `y` form a closed graph with the labels of
`T`. -/
structure IsPieces (T : ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E) (x v : T.1.Strand → ℝ → E)
    (y : Fin T.1.numCoupons → ℝ × ℝ → E) : Prop where
  independent : ∀ e, ∀ t ∈ T.1.domain e, LinearIndependent ℝ ![deriv (x e) t, v e t]
  periodic : ∀ i, Function.Periodic (x (.inl i)) 1 ∧ Function.Periodic (v (.inl i)) 1
  injective : ∀ e e', ∀ t ∈ T.1.domain e, ∀ t' ∈ T.1.domain e', x e t = x e' t' →
    e = e' ∧ (t = t' ∨ e.isLeft = true ∧ ∃ k : ℤ, t' = t + k)
  immersion : ∀ c, ∀ p ∈ RibbonGraphB.unitSquare, Function.Injective (fderiv ℝ (y c) p)
  coupon_injective : ∀ c c', ∀ p ∈ RibbonGraphB.unitSquare, ∀ p' ∈ RibbonGraphB.unitSquare,
    y c p = y c' p' → c = c' ∧ p = p'
  loop_notMem : ∀ i t c, ∀ p ∈ RibbonGraphB.unitSquare, x (.inl i) t ≠ y c p
  edge_notMem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c, ∀ p ∈ RibbonGraphB.unitSquare,
    x (.inr i) t ≠ y c p
  attached : ∀ i (b : Fin 2), ∃ (c : _) (p : (T.1.label c).Port),
    x (.inr i) (b : ℕ) = y c ((T.1.label c).portPoint p) ∧
      ∃ a e : ℝ, 0 < (if ((T.1.label c).portEnd p).2 then a else -a) ∧ a * e < 0 ∧
        deriv (x (.inr i)) (b : ℕ) = a • fderiv ℝ (y c) ((T.1.label c).portPoint p) (0, 1) ∧
        v (.inr i) (b : ℕ) = e • fderiv ℝ (y c) ((T.1.label c).portPoint p) (1, 0)

/-- The pieces attach their arcs as `T` does. -/
def IsAttachedAs (T : ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E) (x v : T.1.Strand → ℝ → E)
    (y : Fin T.1.numCoupons → ℝ × ℝ → E) : Prop :=
  ∀ i (b : Fin 2) c (p : (T.1.label c).Port), T.1.endpoint (i, b) = Sum.inl ⟨c, p⟩ →
    x (.inr i) (b : ℕ) = y c ((T.1.label c).portPoint p) ∧
      ∃ a e : ℝ, 0 < (if ((T.1.label c).portEnd p).2 then a else -a) ∧ a * e < 0 ∧
        deriv (x (.inr i)) (b : ℕ) = a • fderiv ℝ (y c) ((T.1.label c).portPoint p) (0, 1) ∧
        v (.inr i) (b : ℕ) = e • fderiv ℝ (y c) ((T.1.label c).portPoint p) (1, 0)

/-- The places of a label are different points of the square. -/
theorem portPoint_injective (a : CouponLabel κ Coupon) : Function.Injective a.portPoint := by
  rintro (i | i) (j | j) h <;> simp only [CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr,
    Prod.ext_iff, div_left_inj' (show ((a.bottom.length : ℝ) + 1) ≠ 0 by positivity),
    div_left_inj' (show ((a.top.length : ℝ) + 1) ≠ 0 by positivity)] at h
  · exact congrArg _ (Fin.ext (by exact_mod_cast add_right_cancel h.1))
  · exact absurd h.2 zero_ne_one
  · exact absurd h.2 one_ne_zero
  · exact congrArg _ (Fin.ext (by exact_mod_cast add_right_cancel h.1))

/-- A place lies in the square. -/
theorem portPoint_mem (a : CouponLabel κ Coupon) (q : a.Port) :
    a.portPoint q ∈ RibbonGraphB.unitSquare := by
  have key : ∀ {n : ℕ} (j : Fin n), (((j : ℕ) + 1 : ℝ) / (n + 1)) ∈ Icc (0 : ℝ) 1 :=
    fun {n} j => ⟨by positivity, by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : (j : ℕ) + 1 ≤ n + 1)⟩
  rcases q with j | j <;>
    exact ⟨key j, by simp [CouponLabel.portPoint]⟩

omit [FiniteDimensional ℝ E] in
/-- **In a continuous family of pieces every arc stays at its place.** -/
theorem attached_of_endpoint {T : ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E}
    {x v : T.1.Strand → ℝ × ℝ → E} {y : Fin T.1.numCoupons → ℝ × (ℝ × ℝ) → E}
    (hx : ∀ e, Continuous (x e)) (hy : ∀ c, Continuous (y c))
    (h : ∀ t, T.IsPieces (fun e s => x e (t, s)) (fun e s => v e (t, s)) fun c p => y c (t, p))
    (hx0 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, x (.inr i) (0, s) = (T.1.edge i s).proj)
    (hy0 : ∀ c, ∀ p ∈ RibbonGraphB.unitSquare, y c (0, p) = T.1.coupon c p) (t : ℝ) :
    T.IsAttachedAs (fun e s => x e (t, s)) (fun e s => v e (t, s)) fun c p => y c (t, p) := by
  intro i b c p hend
  set A : (Σ c, (T.1.label c).Port) → Set ℝ := fun z =>
    {t | x (.inr i) (t, (b : ℕ)) = y z.1 (t, (T.1.label z.1).portPoint z.2)} with hA
  have hdisj : ∀ z z', ∀ t ∈ A z, t ∈ A z' → z = z' := by
    rintro ⟨c, p⟩ ⟨c', p'⟩ t ht ht'
    obtain ⟨rfl, e⟩ := (h t).coupon_injective c c' _ (portPoint_mem _ p) _ (portPoint_mem _ p')
      (ht.symm.trans ht')
    exact congrArg (Sigma.mk c) (portPoint_injective _ e)
  have hcl : ∀ z, IsClosed (A z) := fun z => isClosed_eq
    ((hx _).comp (continuous_id.prodMk continuous_const))
    ((hy _).comp (continuous_id.prodMk continuous_const))
  have hzero : (0 : ℝ) ∈ A ⟨c, p⟩ := by
    show x (.inr i) (0, (b : ℕ)) = y c (0, (T.1.label c).portPoint p)
    rw [hx0 i _ (by fin_cases b <;> simp), hy0 c _ (portPoint_mem _ p)]
    exact (T.1.attached i b c p hend).2.2.1
  have hopen : IsOpen (A ⟨c, p⟩) := by
    have e : A ⟨c, p⟩ = (⋃ z ∈ {z | z ≠ (⟨c, p⟩ : Σ c, (T.1.label c).Port)}, A z)ᶜ := by
      ext t
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun ht z hz ht' => hz (hdisj _ _ t ht' ht), fun hne => ?_⟩
      obtain ⟨c', p', hp', -⟩ := (h t).attached i b
      by_cases hz : (⟨c', p'⟩ : Σ c, (T.1.label c).Port) = ⟨c, p⟩
      · exact hz ▸ (hp' : t ∈ A ⟨c', p'⟩)
      · exact absurd (hp' : t ∈ A ⟨c', p'⟩) (hne _ hz)
    rw [e]
    exact ((toFinite _).isClosed_biUnion fun z _ => hcl z).isOpen_compl
  have hall : A ⟨c, p⟩ = univ := IsClopen.eq_univ ⟨hcl _, hopen⟩ ⟨0, hzero⟩
  obtain ⟨c', p', hp', rest⟩ := (h t).attached i b
  obtain ⟨rfl, e⟩ := Sigma.mk.inj (hdisj ⟨c', p'⟩ ⟨c, p⟩ t hp' (hall.symm ▸ mem_univ t))
  obtain rfl := eq_of_heq e
  exact ⟨hp', rest⟩

/-- A place of a label is one of an equal label. -/
theorem exists_port {lab lab' : CouponLabel κ Coupon} (h : lab' = lab) (p : lab'.Port) :
    ∃ q : lab.Port, lab.portPoint q = lab'.portPoint p ∧ lab.portEnd q = lab'.portEnd p := by
  subst h
  exact ⟨p, rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Maps of the plane that agree on the square have one derivative there. -/
theorem fderiv_eq_of_eqOn {f g : ℝ × ℝ → E} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : EqOn f g RibbonGraphB.unitSquare) {p : ℝ × ℝ} (hp : p ∈ RibbonGraphB.unitSquare) :
    fderiv ℝ f p = fderiv ℝ g p := by
  have hu : UniqueDiffWithinAt ℝ RibbonGraphB.unitSquare p :=
    (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) p hp
  rw [← (hf p).fderivWithin hu, ← (hg p).fderivWithin hu]
  exact fderivWithin_congr h (h hp)

omit [FiniteDimensional ℝ E] in
/-- **Pieces of a closed graph, with their values on the parameter domains.** -/
theorem isPieces_of_hasPieces {S T : ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) E}
    {loop : Fin T.1.numLoops → ℝ → TangentBundle 𝓘(ℝ, E) E}
    {edge : Fin T.1.numEdges → ℝ → TangentBundle 𝓘(ℝ, E) E}
    {coupon : Fin T.1.numCoupons → ℝ × ℝ → E} (h : S.1.HasPieces T.1 loop edge coupon)
    {x v : T.1.Strand → ℝ → E} {y : Fin T.1.numCoupons → ℝ × ℝ → E}
    (hx : ∀ e, Differentiable ℝ (x e)) (hy : ∀ c, Differentiable ℝ (y c))
    (hl : ∀ i t, x (.inl i) t = (loop i t).proj ∧ v (.inl i) t = ((loop i t).2 : E))
    (he : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      x (.inr i) t = (edge i t).proj ∧ v (.inr i) t = ((edge i t).2 : E))
    (hc : ∀ c, EqOn (y c) (coupon c) RibbonGraphB.unitSquare) : T.IsPieces x v y := by
  obtain ⟨eL, eE, eC, -, -, cc, hL, hE, hC⟩ := h
  have hsq : Icc (0 : ℝ × ℝ) 1 = RibbonGraphB.unitSquare := Icc_prod_eq 0 1
  have xl : ∀ i, x (.inl i) = fun t => (S.1.loop (eL i) t).proj := fun i =>
    funext fun t => by rw [(hl i t).1, hL]
  have vl : ∀ i, v (.inl i) = fun t => ((S.1.loop (eL i) t).2 : E) := fun i =>
    funext fun t => by rw [(hl i t).2, hL]
  have xe : ∀ i, EqOn (x (.inr i)) (fun t => (S.1.edge (eE i) t).proj) (Icc 0 1) := fun i t ht => by
    rw [(he i t ht).1, ← hE i t ht]
  have ve : ∀ i, EqOn (v (.inr i)) (fun t => ((S.1.edge (eE i) t).2 : E)) (Icc 0 1) :=
    fun i t ht => by rw [(he i t ht).2, ← hE i t ht]
  have yc : ∀ c, EqOn (y c) (S.1.coupon (eC c)) RibbonGraphB.unitSquare := fun c p hp => by
    rw [hc c hp, ← hC c p (hsq.symm ▸ hp)]
  have dy : ∀ c, ∀ p ∈ RibbonGraphB.unitSquare,
      fderiv ℝ (y c) p = fderiv ℝ (S.1.coupon (eC c)) p := fun c p hp =>
    fderiv_eq_of_eqOn (hy c)
      ((contMDiff_iff_contDiff.1 (S.1.smooth_coupon _)).differentiable (by simp)) (yc c) hp
  have dx : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (x (.inr i)) t =
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) (fun u => (S.1.edge (eE i) u).proj) (Icc 0 1) t (1 : ℝ) : E) := by
    intro i t ht
    rw [mfderivWithin_eq_fderivWithin, ← fderivWithin_congr (xe i) (xe i ht),
      (hx _ t).fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact (fderiv_apply_one_eq_deriv).symm
  refine ⟨?_, fun i => ⟨fun t => ?_, fun t => ?_⟩, ?_, fun c p hp => ?_,
    fun c c' p hp p' hp' h' => ?_, fun i t c p hp h' => ?_, fun i t ht c p hp h' => ?_,
    fun i b => ?_⟩
  · rintro (i | i) t ht
    · have h' := S.1.isFramedLinkBand.independent (eL i) t
      unfold curveVelocity at h'
      rw [mfderiv_eq_fderiv] at h'
      rw [xl, vl, ← fderiv_apply_one_eq_deriv]
      exact h'
    · rw [dx i t ht, ve i ht]
      exact S.1.independent_edge (eE i) t ht
  · rw [xl]
    exact congrArg (fun z : TangentBundle 𝓘(ℝ, E) E => z.proj)
      (S.1.isFramedLinkBand.periodic (eL i) t)
  · rw [vl]
    exact congrArg (fun z : TangentBundle 𝓘(ℝ, E) E => (z.2 : E))
      (S.1.isFramedLinkBand.periodic (eL i) t)
  · rintro (i | i) (j | j) t ht t' ht' h'
    · rw [xl, xl] at h'
      obtain ⟨e, hk⟩ := S.1.isFramedLinkBand.injective _ _ _ _ h'
      exact ⟨congrArg _ (eL.injective e), Or.inr ⟨rfl, hk⟩⟩
    · rw [xl, xe j ht'] at h'
      exact absurd h' (S.1.loop_ne_edge _ _ _ t' ht')
    · rw [xl, xe i ht] at h'
      exact absurd h'.symm (S.1.loop_ne_edge _ _ _ t ht)
    · rw [xe i ht, xe j ht'] at h'
      have e := S.1.injOn_edge (x₁ := (eE i, t)) ht (x₂ := (eE j, t')) ht' h'
      exact ⟨congrArg _ (eE.injective (congrArg Prod.fst e :)), Or.inl (congrArg Prod.snd e :)⟩
  · rw [dy c p hp]
    have h' := S.1.immersed_coupon (eC c) p (hsq.symm ▸ hp)
    unfold differential at h'
    rwa [mfderiv_eq_fderiv] at h'
  · rw [yc c hp, yc c' hp'] at h'
    have e := S.1.injOn_coupon (x₁ := (eC c, p)) (hsq.symm ▸ hp) (x₂ := (eC c', p'))
      (hsq.symm ▸ hp') h'
    exact ⟨eC.injective (congrArg Prod.fst e :), (congrArg Prod.snd e :)⟩
  · rw [xl, yc c hp] at h'
    exact S.1.loop_notMem_coupon _ _ _ ⟨p, hsq.symm ▸ hp, h'.symm⟩
  · rw [xe i (Ioo_subset_Icc_self ht), yc c hp] at h'
    exact S.1.edge_notMem_coupon _ t ht _ ⟨p, hsq.symm ▸ hp, h'.symm⟩
  · have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    rcases hend : S.1.endpoint (eE i, b) with ⟨c', p'⟩ | e
    · obtain ⟨-, -, hpt, a, e, ha, hae, hvel, hfr⟩ := S.1.attached _ _ _ _ hend
      obtain ⟨c, rfl⟩ := eC.surjective c'
      obtain ⟨q, hq, hqe⟩ := exists_port (cc c) p'
      have hmem := portPoint_mem (T.1.label c) q
      refine ⟨c, q, ?_, a, e, by rwa [hqe], hae, ?_, ?_⟩
      · rw [xe i hb, yc c hmem, hq]
        exact hpt
      · rw [dx i _ hb, dy c _ hmem, hq]
        unfold differential at hvel
        rwa [mfderiv_eq_fderiv] at hvel
      · rw [ve i hb, dy c _ hmem, hq]
        unfold differential at hfr
        rwa [mfderiv_eq_fderiv] at hfr
    · exact (Fin.cast S.2 e).elim0

end Canon.ClosedEmbeddedRibbonGraph

end
