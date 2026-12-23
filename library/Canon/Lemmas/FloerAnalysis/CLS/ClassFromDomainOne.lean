/-
Classes of Whitney disks with prescribed jumps, for one curve in each family.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.CLS.CompactSupport
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.Surface.TypeCompact

/-!
# Classes with prescribed jumps for one curve in each family

With one entry the symmetric product is the surface, of genus at most one, and its loops
commute.  So two paths are homotopic once no additive invariant of paths tells them apart.  On a
closed surface no such invariant sees boundary paths whose passages are the jumps of a function,
so they bound a Whitney disk, and the function differs from the domain of its class by a constant.

## Main results

* `FloerAnalysis.homotopic_of_forall_invariant`: paths in a space with commuting loops.
* `FloerAnalysis.isArrangement_sum_elim`: two crossing families are in general position.
* `FloerAnalysis.sum_curvePath_eq_zero_of_jumps`: boundary paths of a function with jumps.
* `FloerAnalysis.exists_isDomain_add_of_smallGenus`: the class of a function with given jumps,
  up to a constant.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real

universe u

/-- In a path-connected space with commuting loops two paths with equal values of all additive
invariants of paths are homotopic. -/
theorem homotopic_of_forall_invariant {S : Type u} [TopologicalSpace S] [PathConnectedSpace S]
    (hS : ∀ (o : S) (p q : FundamentalGroup S o), p * q = q * p) {x y : S} (P Q : Path x y)
    (h : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ ⦃p q : S⦄, Path p q → G),
      IsPathInvariant Θ → Θ P = Θ Q) : P.Homotopic Q := by
  let _ : CommGroup (FundamentalGroup S x) :=
    { (inferInstance : Group (FundamentalGroup S x)) with mul_comm := hS x }
  have hinv : IsPathInvariant fun ⦃p q : S⦄ (γ : Path p q) => PathHomotopy.value x γ :=
    ⟨PathHomotopy.value_trans x, fun hγ => by
      rw [PathHomotopy.value, PathHomotopy.value, Path.Homotopic.Quotient.eq.2 hγ]⟩
  have h1 := congrArg (fun v => Abelianization.lift (MonoidHom.id _) (Additive.toMul v))
    (h _ _ hinv)
  simp only [PathHomotopy.value, toMul_ofMul, Abelianization.lift_apply_of,
    MonoidHom.id_apply] at h1
  replace h1 : ((PathHomotopy.ray x x).trans (.mk P)).trans (PathHomotopy.ray x y).symm =
      ((PathHomotopy.ray x x).trans (.mk Q)).trans (PathHomotopy.ray x y).symm := h1
  have h2 := congrArg (fun γ => ((PathHomotopy.ray x x).symm.trans γ).trans
    (PathHomotopy.ray x y)) h1
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h2
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at h2
  exact Path.Homotopic.Quotient.exact h2

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b : Fin 1 → Circle → S} {x y : SymmetricProductSpace S 1}

omit [RiemannSurface S] [Nonempty S] in
/-- With one entry, boundary angles that no additive invariant of paths of a closed surface of
genus at most one sees are those of a Whitney disk. -/
theorem exists_isWhitneyDisk_one {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : g ≤ 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) {s t s' t' : Fin 1 → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x)
    (h : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ ⦃p q : S⦄, Path p q → G), IsPathInvariant Θ →
      (∑ k, Θ (curvePath (a k) (ha.continuous k) (s k) (t k))) +
        ∑ k, Θ (curvePath (b k) (hb.continuous k) (s' k) (t' k)) = 0) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S 1),
      IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u ∧
      IsBoundaryLift a u (-(π / 2)) (π / 2) (fun k τ => s k + (τ / π + 1 / 2) * (t k - s k)) ∧
      IsBoundaryLift b u (π / 2) (3 * π / 2)
        (fun k τ => s' k + (τ / π - 1 / 2) * (t' k - s' k)) := by
  have : ConnectedSpace S := hS.connectedSpace
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hinj : ∀ p p' : Fin 1 → S, SymmetricProductSpace.mk p = SymmetricProductSpace.mk p' →
      p 0 = p' 0 := fun p p' e => by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e
    exact congrArg p (Subsingleton.elim _ _)
  have hconst : ∀ p : Fin 1 → S, (fun _ => p 0) = p :=
    fun p => funext fun k => congrArg p (Subsingleton.elim _ _)
  have hst : a 0 (Circle.exp (s 0)) = b 0 (Circle.exp (t' 0)) := hinj _ _ (hs.trans ht'.symm)
  have hts : a 0 (Circle.exp (t 0)) = b 0 (Circle.exp (s' 0)) := hinj _ _ (ht.trans hs'.symm)
  set P := curvePath (a 0) (ha.continuous 0) (s 0) (t 0) with hP
  set Q := ((curvePath (b 0) (hb.continuous 0) (s' 0) (t' 0)).symm).cast hst hts with hQ
  have hPQ : P.Homotopic Q := homotopic_of_forall_invariant
    (fun o => SmallGenus.mul_comm_fundamentalGroup hS hg o) P Q fun G _ Θ hΘ => by
      have h1 := h G Θ hΘ
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at h1
      rw [eq_neg_of_add_eq_zero_left h1, ← hΘ.symm]
      exact IsPathInvariant.congr Θ _ _ fun r => rfl
  let f : C(S, SymmetricProductSpace S 1) :=
    ⟨fun z => SymmetricProductSpace.mk fun _ => z,
      SymmetricProductSpace.mk.continuous.comp (continuous_pi fun _ => continuous_id)⟩
  have hfx : x = f (a 0 (Circle.exp (s 0))) :=
    hs.symm.trans (congrArg _ (hconst fun k => a k (Circle.exp (s k))).symm)
  have hfy : y = f (a 0 (Circle.exp (t 0))) :=
    ht.symm.trans (congrArg _ (hconst fun k => a k (Circle.exp (t k))).symm)
  subst hfx hfy
  obtain ⟨H⟩ := (hPQ.map f).symm
  obtain ⟨u, hu, hbd, -⟩ := exists_isWhitneyDisk_of_homotopic
    (Tα := torus (range ∘ a)) (Tβ := torus (range ∘ b))
    (fun r => ⟨fun _ => P r, fun k => ⟨_, congrArg (fun i => a i _) (Subsingleton.elim k 0)⟩, rfl⟩)
    (fun r => ⟨fun _ => Q r, fun k => ⟨_, congrArg (fun i => b i _) (Subsingleton.elim k 0)⟩, rfl⟩)
    H
  refine ⟨u, hu, ⟨fun k => by fun_prop, fun τ hτ => ?_⟩,
    ⟨fun k => by fun_prop, fun τ hτ => ?_⟩⟩
  · have h1 : τ / π + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, div_add_div _ _ Real.pi_ne_zero two_ne_zero, le_div_iff₀ (by positivity),
        div_le_one (by positivity)]
      constructor <;> nlinarith [hτ.1, hτ.2, Real.pi_pos]
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 1) : ℂ) := by
      rw [coe_strip_right]
      congr 3
      field_simp
      ring
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).1]
    refine congrArg _ (funext fun k => ?_)
    obtain rfl := Subsingleton.elim k 0
    refine congrArg (a 0) (congrArg Circle.exp ?_)
    ring
  · have h1 : 3 / 2 - τ / π ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, sub_nonneg, div_le_iff₀ Real.pi_pos, sub_le_iff_le_add, ← sub_le_iff_le_add',
        le_div_iff₀ Real.pi_pos]
      constructor <;> linarith [hτ.1, hτ.2]
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 0) : ℂ) := by
      rw [coe_strip_left]
      congr 3
      field_simp
      ring
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).2]
    refine congrArg _ (funext fun k => ?_)
    obtain rfl := Subsingleton.elim k 0
    refine congrArg (b 0) (congrArg Circle.exp ?_)
    simp only [unitInterval.coe_symm_eq]
    ring

omit [Nonempty S] in
/-- Two crossing families of closed curves are in general position. -/
theorem isArrangement_sum_elim {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) : IsArrangement (Sum.elim a b) := by
  have hfin := finite_curves_inter ha hb hab
  have hsub : ∀ (c : Fin d → Circle → S) (k : Fin d), range (c k) ⊆ ⋃ j, range (c j) :=
    fun c k => subset_iUnion (fun j => range (c j)) k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (k | k)
    exacts [ha.injective k, hb.injective k]
  · rintro (k | k)
    exacts [ha.contMDiff k, hb.contMDiff k]
  · rintro (k | k)
    exacts [ha.velocity_ne_zero k, hb.velocity_ne_zero k]
  · rintro (i | i) (j | j) hij
    · exact finite_empty.subset (ha.disjoint fun e => hij (congrArg Sum.inl e)).inter_eq.subset
    · exact hfin.subset (inter_subset_inter (hsub a i) (hsub b j))
    · exact hfin.subset (inter_comm _ _ ▸ inter_subset_inter (hsub a j) (hsub b i))
    · exact finite_empty.subset (hb.disjoint fun e => hij (congrArg Sum.inr e)).inter_eq.subset

omit [Nonempty S] in
/-- On a compact surface, boundary paths whose passages are the jumps of a function are invisible
to the additive invariants of paths. -/
theorem sum_curvePath_eq_zero_of_jumps [CompactSpace S] {d : ℕ} {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {f : S → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    {s t s' t' : Fin d → ℝ}
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k)))
    {G : Type*} [AddCommGroup G] {Θ : ∀ ⦃p q : S⦄, Path p q → G} (hΘ : IsPathInvariant Θ) :
    (∑ k, Θ (curvePath (a k) (ha.continuous k) (s k) (t k))) +
      ∑ k, Θ (curvePath (b k) (hb.continuous k) (s' k) (t' k)) = 0 := by
  have hg := isArrangement_sum_elim ha hb hab
  have hoff : ∀ p, p ∉ ⋃ i, range (Sum.elim a b i) → p ∈ offCurves (range ∘ a) (range ∘ b) := by
    rintro p hp (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [hp (mem_iUnion.2 ⟨Sum.inl k, hk⟩), hp (mem_iUnion.2 ⟨Sum.inr k, hk⟩)]
  have h := hg.sum_curvePath_eq_zero hΘ (f := f) (fun p hp => hf p (hoff p hp))
    isClosed_closure.isCompact (s := Sum.elim s s') (t := Sum.elim t t') ?_
  · rw [Fintype.sum_sum_type] at h
    exact h
  · rintro (k | k) θ hθ - -
    exacts [hja k θ fun j => hθ (Sum.inr j) Sum.inr_ne_inl,
      hjb k θ fun j => hθ (Sum.inl j) Sum.inl_ne_inr]

/-- With one curve in each family on a closed surface of genus at most one, a function that
jumps by the passages of boundary angles is, up to a constant, the domain of a class. -/
theorem exists_isDomain_add_of_smallGenus {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : g ≤ 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {s t s' t' : Fin 1 → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x)
    {f : S → ℤ} (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k))) :
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) (c : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ fun p => f p + c := by
  have : ConnectedSpace S := hS.connectedSpace
  have : CompactSpace S := hS.compactSpace
  obtain ⟨u, hu, hva, hvb⟩ := exists_isWhitneyDisk_one hS hg ha hb hs ht hs' ht'
    fun G _ Θ hΘ => sum_curvePath_eq_zero_of_jumps ha hb hab hf hja hjb hΘ
  obtain ⟨dom, hdom⟩ := exists_isDomain (a := range ∘ a) (b := range ∘ b) (Quot.mk _ ⟨u, hu⟩)
  have hw := fun w hwa hwb => hasWindingAt_of_isDomain hu hdom (w := w) hwa hwb
  have h0 : -(π / 2) / π + 1 / 2 = 0 := by field_simp; ring
  have h1 : π / 2 / π + 1 / 2 = 1 := by field_simp; ring
  have h0' : π / 2 / π - 1 / 2 = 0 := by field_simp; ring
  have h1' : 3 * π / 2 / π - 1 / 2 = 1 := by field_simp; ring
  have hdiff : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ q ∈ offCurves (range ∘ a) (range ∘ b),
      dom p - f p = dom q - f q := fun p hp q hq => by
    refine eq_of_forall_hasJump_zero (f := dom - f) ha hb hab (fun r hr => ?_) (fun k θ hk => ?_)
      (fun k θ hk => ?_) hp hq
    · filter_upwards [hf r hr, hdom.eventually_eq ha hb hr] with z h1 h2
      simp [h1, h2]
    · have := (hasJump_lower ha hb hu hva hw k θ hk).sub (hja k θ hk)
      simpa only [h0, h1, zero_mul, one_mul, add_zero, add_sub_cancel, sub_self] using this
    · have := (hasJump_upper ha hb hu hvb hw k θ hk).sub (hjb k θ hk)
      simpa only [h0', h1', zero_mul, one_mul, add_zero, add_sub_cancel, sub_self] using this
  obtain ⟨c, hc⟩ : ∃ c, ∀ p ∈ offCurves (range ∘ a) (range ∘ b), dom p = f p + c := by
    rcases eq_empty_or_nonempty (offCurves (range ∘ a) (range ∘ b)) with he | ⟨o, ho⟩
    · exact ⟨0, fun p hp => absurd hp (he ▸ notMem_empty p)⟩
    · exact ⟨dom o - f o, fun p hp => by linarith [hdiff p hp o ho]⟩
  exact ⟨_, c, hdom.congr hc⟩

end FloerAnalysis
