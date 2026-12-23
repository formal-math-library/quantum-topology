import Canon.Geometry.Manifold.MorseTheory.Compactification
import Canon.Geometry.Manifold.MorseTheory.ZPath.Sanity
import Canon.Lemmas.ComplementaryLemmas.ZPath.Steps
import Canon.Lemmas.ComplementaryLemmas.ZPath.ZeroSection

namespace CompactificationSanity

open Set Filter Bundle Manifold CategoryTheory Limits OnePoint TopCat
open scoped Manifold Topology
open ZPathSanity (T continuous_mk' continuous_snd' ξ1 ξC sigmoid_mem_D sigmoid_mem_A)

noncomputable section

/-- The fiberwise space `ℝ × ℝ → ℝ`, `(a, b) ↦ a`. -/
def prodOver : Over (TopCat.of ℝ) :=
  Over.mk (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(ℝ × ℝ, ℝ)))

/-- The fibre of `ℝ × ℝ → ℝ` over `s` is the line `{s} × ℝ`. -/
theorem overFiber_prodOver (s : ℝ) (p : ℝ × ℝ) : p ∈ overFiber prodOver s ↔ p.1 = s :=
  Iff.rfl

/-- Fibres over distinct points are disjoint. -/
theorem overFiber_disjoint (Y : Over (TopCat.of ℝ)) {s t : ℝ} (hst : s ≠ t) :
    Disjoint (overFiber Y s) (overFiber Y t) :=
  Set.disjoint_left.2 fun y (hs : Y.hom y = s) (ht : Y.hom y = t) ↦ hst (hs.symm.trans ht)

/-- The identity fiberwise space `Bool → Bool`. -/
def idBool : Over (TopCat.of Bool) := Over.mk (𝟙 _)

/-- The one-point fiberwise space over `true`. -/
def ptTrue : Over (TopCat.of Bool) :=
  Over.mk (TopCat.ofHom ⟨fun _ : PUnit.{1} ↦ true, continuous_const⟩)

/-- `Bool ×_Bool Bool` (along the identities) is the diagonal: it has two points, not four. -/
theorem card_fiberwiseProd_idBool : Nat.card (fiberwiseProd idBool idBool).left = 2 := by
  have e := (TopCat.homeoOfIso (pullbackIsoProdSubtype idBool.hom idBool.hom)).toEquiv
  refine (Nat.card_congr e).trans ?_
  have e2 : {p : Bool × Bool // idBool.hom p.1 = idBool.hom p.2} ≃ Bool :=
    { toFun := fun p ↦ p.1.1
      invFun := fun b ↦ ⟨(b, b), rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2)
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e2).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

/-- Every point of `Bool ×_Bool pt` lies over `true`, the image of the point. -/
theorem fiberwiseProd_hom_ptTrue (z : (fiberwiseProd idBool ptTrue).left) :
    (fiberwiseProd idBool ptTrue).hom z = true := by
  exact ConcreteCategory.congr_hom (pullback.condition (f := idBool.hom) (g := ptTrue.hom)) z

lemma affine_of_hasDerivAt {g : ℝ → ℝ} {c : ℝ} (hg : ∀ t, HasDerivAt g c t) (t : ℝ) :
    g t = g 0 + c * t := by
  have hu : ∀ t, HasDerivAt (fun t ↦ g t - c * t) 0 t := fun t ↦
    ((hg t).sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun t ↦ (hu t).differentiableAt) (fun t ↦ (hu t).deriv) t 0
  simp only [mul_zero, sub_zero] at this
  linarith

/-- For `ξ = 1` (`Φ^t(w) = w - t`), `((b, 1), (b, 0)) ∈ M₂(ξ)` with `T = 1`. -/
theorem mem_verticalFlowLineSpace_one (b : ℝ) :
    ((⟨b, 1⟩ : T), (⟨b, 0⟩ : T)) ∈ verticalFlowLineSpace ξ1 := by
  refine ⟨rfl, fun t ↦ 1 - t, ?_, show (1 : ℝ) - 0 = 1 by norm_num, 1, one_pos, ?_⟩
  · intro t
    simpa [ξ1] using (hasDerivAt_id' t).const_sub 1
  · show (⟨b, 1 - 1⟩ : T) = ⟨b, 0⟩
    rw [sub_self]

/-- For `ξ = 1`, `((b, 0), (b, 1)) ∉ M₂(ξ)`: the flow of `-ξ` goes down, `T > 0`. -/
theorem not_mem_verticalFlowLineSpace_one (b : ℝ) :
    ((⟨b, 0⟩ : T), (⟨b, 1⟩ : T)) ∉ verticalFlowLineSpace ξ1 := by
  rintro ⟨-, γ, hγ, h0, τ, hτ, hy⟩
  have hd : ∀ t, HasDerivAt γ (-1) t := fun t ↦ by simpa [ξ1] using hγ t
  have h1 : γ τ = 1 := congrArg (fun x : T ↦ x.2) hy
  have h0' : γ 0 = 0 := h0
  have := affine_of_hasDerivAt hd τ
  linarith

/-- Degenerate case `ξ = 0`: every point is critical and `((b, 0), (b, 0)) ∈ M₂(0)`. -/
theorem diag_mem_verticalFlowLineSpace_zero (b : ℝ) :
    ((⟨b, 0⟩ : T), (⟨b, 0⟩ : T)) ∈ verticalFlowLineSpace (fun _ : T ↦ (0 : ℝ)) := by
  refine ⟨rfl, fun _ ↦ 0, ?_, rfl, 1, one_pos, rfl⟩
  intro t
  simpa using hasDerivAt_const t (0 : ℝ)

/-- `E^∞` for the trivial line bundle. -/
abbrev Tinf := TotalSpace (OnePoint ℝ) fun b : ℝ ↦ OnePoint (Bundle.Trivial ℝ ℝ b)

/-- `((0, 0), (0, ∞)) ∈ Δ̂_E`: a point and the point at infinity of its fibre. -/
theorem mem_extendedDiagonal_infty :
    ((⟨0, ((0 : ℝ) : OnePoint ℝ)⟩ : Tinf), (⟨0, ∞⟩ : Tinf)) ∈
      extendedDiagonal ℝ (Bundle.Trivial ℝ ℝ) :=
  ⟨rfl, Or.inr (Or.inr rfl)⟩

/-- `((0, ∞), (1, ∞)) ∉ Δ̂_E`: infinity points of different fibres are not paired. -/
theorem not_mem_extendedDiagonal_infty_infty :
    ((⟨0, ∞⟩ : Tinf), (⟨1, ∞⟩ : Tinf)) ∉ extendedDiagonal ℝ (Bundle.Trivial ℝ ℝ) :=
  fun h ↦ zero_ne_one h.1

/-- `((0, 0), (0, 1)) ∉ Δ̂_E`: two distinct finite points of one fibre. -/
theorem not_mem_extendedDiagonal_finite :
    ((⟨0, ((0 : ℝ) : OnePoint ℝ)⟩ : Tinf), (⟨0, ((1 : ℝ) : OnePoint ℝ)⟩ : Tinf)) ∉
      extendedDiagonal ℝ (Bundle.Trivial ℝ ℝ) := by
  rintro ⟨-, h | h | h⟩
  · have h' : (⟨0, ((0 : ℝ) : OnePoint ℝ)⟩ : Tinf) = ⟨0, ((1 : ℝ) : OnePoint ℝ)⟩ := h
    have : ((0 : ℝ) : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := eq_of_heq (TotalSpace.mk.inj h').2
    exact zero_ne_one (OnePoint.coe_injective this)
  · exact OnePoint.coe_ne_infty (0 : ℝ) h
  · exact OnePoint.coe_ne_infty (1 : ℝ) h

lemma mem_zero_ξC {x : T} : ξC x = 0 ↔ x.2 = 0 ∨ x.2 = 1 := by
  show x.2 ^ 2 - x.2 = 0 ↔ _
  constructor
  · intro h
    have : x.2 * (x.2 - 1) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

lemma pathComponentIn_ξC_subset (x : T) :
    pathComponentIn {y : T | ξC y = 0} x ⊆ {y | y.2 = x.2} := by
  intro y hy
  obtain ⟨γ, hγ⟩ := hy
  have hg : Continuous fun t ↦ (γ t).2 := continuous_snd'.comp γ.continuous
  have h01 : ∀ t, (γ t).2 = 0 ∨ (γ t).2 = 1 := fun t ↦ mem_zero_ξC.1 (hγ t)
  have hx : (γ 0).2 = x.2 := by rw [γ.source]
  have hy' : (γ 1).2 = y.2 := by rw [γ.target]
  have key : ∀ a b : unitInterval, (γ a).2 = 0 → (γ b).2 = 1 → False := fun a b ha hb ↦ by
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hg
      (show (1 / 2 : ℝ) ∈ Icc (γ a).2 (γ b).2 by rw [ha, hb]; norm_num)
    have ht' : (γ t).2 = 1 / 2 := ht
    rcases h01 t with h | h <;> rw [h] at ht' <;> norm_num at ht'
  show y.2 = x.2
  rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1
  · exact hy'.symm.trans (h1.trans (h0.symm.trans hx))
  · exact (key 0 1 h0 h1).elim
  · exact (key 1 0 h1 h0).elim
  · exact hy'.symm.trans (h1.trans (h0.symm.trans hx))

/-- Degenerate case: a nowhere-vanishing field has no critical components, `C(1) = ∅`. -/
theorem criticalComponents_one : criticalComponents ξ1 = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ ↦ one_ne_zero h

/-- For `ξ = w² - w`, the maximum locus `{w = 0}` is a path component of `Σ(ξ)`. -/
theorem zeroLocus_mem_criticalComponents : {x : T | x.2 = 0} ∈ criticalComponents ξC := by
  refine ⟨⟨0, 0⟩, mem_zero_ξC.2 (Or.inl rfl),
    Subset.antisymm (fun y hy ↦ ?_) (pathComponentIn_ξC_subset _)⟩
  have hP : IsPathConnected (range fun b : ℝ ↦ (⟨b, 0⟩ : T)) :=
    isPathConnected_range (continuous_mk'.comp (continuous_id.prodMk continuous_const))
  obtain ⟨b, w⟩ := y
  change w = 0 at hy
  subst hy
  refine (hP.joinedIn _ ⟨0, rfl⟩ _ ⟨b, rfl⟩).mono ?_
  rintro _ ⟨c, rfl⟩
  exact mem_zero_ξC.2 (Or.inl rfl)

/-- For `ξ = w² - w`, the critical set `Σ(ξ) = {w = 0} ∪ {w = 1}` is not itself in `C(ξ)`. -/
theorem criticalSet_not_mem_criticalComponents : {x : T | ξC x = 0} ∉ criticalComponents ξC := by
  rintro ⟨x, -, hx⟩
  have h0 : (⟨0, 0⟩ : T) ∈ pathComponentIn {y : T | ξC y = 0} x := by
    rw [← hx]; exact mem_zero_ξC.2 (Or.inl rfl)
  have h1 : (⟨0, 1⟩ : T) ∈ pathComponentIn {y : T | ξC y = 0} x := by
    rw [← hx]; exact mem_zero_ξC.2 (Or.inr rfl)
  have e0 : (0 : ℝ) = x.2 := pathComponentIn_ξC_subset x h0
  have e1 : (1 : ℝ) = x.2 := pathComponentIn_ξC_subset x h1
  exact zero_ne_one (e0.trans e1.symm)

lemma tendsto_mk (b : ℝ) {l : Filter ℝ} {γ : ℝ → ℝ} {w : ℝ} (h : Tendsto γ l (𝓝 w)) :
    Tendsto (fun t ↦ (⟨b, γ t⟩ : T)) l (𝓝 ⟨b, w⟩) :=
  ((continuous_mk'.comp (continuous_const.prodMk continuous_id)).tendsto w).comp h

/-- `ξ = w²` (not gradient-like): `-ξ` has the incomplete trajectories `1/(t + 1)`, `1/(t - 1)`. -/
def ξQ : T → ℝ := fun x ↦ x.2 ^ 2

/-- The incoming curve `1/(t + 1)` on `[0, ∞)`. -/
def γin : ℝ → ℝ := fun t ↦ (t + 1)⁻¹

/-- The outgoing curve `1/(t - 1)` on `(-∞, 0]`. -/
def γout : ℝ → ℝ := fun t ↦ (t - 1)⁻¹

lemma pathComponentIn_zeroLine : pathComponentIn {y : T | y.2 = 0} ⟨0, 0⟩ = {y | y.2 = 0} := by
  refine Subset.antisymm pathComponentIn_subset fun y hy ↦ ?_
  have hP : IsPathConnected (range fun b : ℝ ↦ (⟨b, 0⟩ : T)) :=
    isPathConnected_range (continuous_mk'.comp (continuous_id.prodMk continuous_const))
  obtain ⟨b, w⟩ := y
  change w = 0 at hy
  subst hy
  refine (hP.joinedIn _ ⟨0, rfl⟩ _ ⟨b, rfl⟩).mono ?_
  rintro _ ⟨c, rfl⟩
  rfl

/-- The once-broken flow-line of `ξ = w²` from `(0, 1)` through the critical locus `{w = 0}` to
`(0, -1)`; its two pieces exist only on the half-lines `[0, ∞)`, `(-∞, 0]`. -/
def brokenQ : BrokenFlowLine ξQ (⟨0, 1⟩ : T) ⟨0, -1⟩ 1 where
  curve := ![γin, γout]
  locus := fun _ ↦ {x | x.2 = 0}
  one_le := le_rfl
  ne h := by
    have : (1 : ℝ) = -1 := congrArg (fun x : T ↦ x.2) h
    norm_num at this
  regular := ⟨by show (1 : ℝ) ^ 2 ≠ 0; norm_num, by show (-1 : ℝ) ^ 2 ≠ 0; norm_num⟩
  integral := by
    intro i
    fin_cases i
    · intro t ht
      have ht' : 0 ≤ t := by simpa using ht
      have hne : t + 1 ≠ 0 := by linarith
      exact (((hasDerivAt_id' t).add_const 1).inv hne).hasDerivWithinAt.congr_deriv
        (show -1 / (t + 1) ^ 2 = -((t + 1)⁻¹ ^ 2) by rw [inv_pow]; ring)
    · intro t ht
      have ht' : t ≤ 0 := by simpa using ht
      have hne : t - 1 ≠ 0 := by linarith
      exact (((hasDerivAt_id' t).sub_const 1).inv hne).hasDerivWithinAt.congr_deriv
        (show -1 / (t - 1) ^ 2 = -((t - 1)⁻¹ ^ 2) by rw [inv_pow]; ring)
  start := by
    show (⟨0, (0 + 1 : ℝ)⁻¹⟩ : T) = ⟨0, 1⟩
    norm_num
  finish := by
    show (⟨0, (0 - 1 : ℝ)⁻¹⟩ : T) = ⟨0, -1⟩
    norm_num
  locus_mem _ := by
    have hset : {y : T | ξQ y = 0} = {y | y.2 = 0} :=
      Set.ext fun y ↦ show y.2 ^ 2 = 0 ↔ y.2 = 0 from pow_eq_zero_iff two_ne_zero
    refine ⟨⟨0, 0⟩, show (0 : ℝ) ^ 2 = 0 by norm_num, ?_⟩
    rw [hset, pathComponentIn_zeroLine]
  locus_injective := Function.injective_of_subsingleton _
  limit := by
    intro i
    fin_cases i
    refine ⟨⟨0, 0⟩, rfl, ?_, ?_⟩
    · exact tendsto_mk 0
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
    · exact tendsto_mk 0 ((tendsto_inv_atBot_zero.comp
        (tendsto_atBot_add_const_right _ (-1) tendsto_id)).congr fun t ↦ by
          simp [γout, sub_eq_add_neg])

/-- `ξ = w²` has a once-broken flow-line from `(0, 1)` to `(0, -1)` through `{w = 0}`. -/
theorem brokenFlowLine_sq : Nonempty (BrokenFlowLine ξQ (⟨0, 1⟩ : T) ⟨0, -1⟩ 1) :=
  ⟨brokenQ⟩

/-- A nowhere-vanishing field has no broken flow-lines: they break at critical loci. -/
theorem isEmpty_brokenFlowLine_one (x y : T) (r : ℕ) : IsEmpty (BrokenFlowLine ξ1 x y r) :=
  ⟨fun c ↦ by
    obtain ⟨z, hz, -⟩ := c.locus_mem ⟨0, c.one_le⟩
    exact one_ne_zero hz⟩

/-- Degenerate case `r = 0`: there are no `0`-times broken flow-lines (unbroken ones are `M₂`). -/
theorem isEmpty_brokenFlowLine_zero (ξ : T → ℝ) (x y : T) : IsEmpty (BrokenFlowLine ξ x y 0) :=
  ⟨fun c ↦ absurd c.one_le (by norm_num)⟩

section Saddle

open Complex

/-- The trivial plane bundle `ℝ × ℂ → ℝ`. -/
abbrev S := TotalSpace ℂ (Bundle.Trivial ℝ ℂ)

lemma continuous_mkS : Continuous fun p : ℝ × ℂ ↦ (⟨p.1, p.2⟩ : S) :=
  (Bundle.Trivial.homeomorphProd ℝ ℂ).symm.continuous

lemma tendsto_mkS (b : ℝ) {l : Filter ℝ} {γ : ℝ → ℂ} {w : ℂ} (h : Tendsto γ l (𝓝 w)) :
    Tendsto (fun t ↦ (⟨b, γ t⟩ : S)) l (𝓝 ⟨b, w⟩) :=
  ((continuous_mkS.comp (continuous_const.prodMk continuous_id)).tendsto w).comp h

/-- The saddle field `ξ(w) = (w₁ - 1) + (1 - w₂) i`, the gradient of
`((w₁ - 1)² - (w₂ - 1)²) / 2`. -/
def ξSaddle : S → ℂ := fun x ↦ ((x.2.re - 1 : ℝ) : ℂ) + ((1 - x.2.im : ℝ) : ℂ) * I

/-- The incoming piece `t ↦ (1 + e^{-t}) + i` on `[0, ∞)`, along the stable line. -/
def γStable : ℝ → ℂ := fun t ↦ ((1 + Real.exp (-t) : ℝ) : ℂ) + I

/-- The outgoing piece `t ↦ 1 + (1 + e^t) i` on `(-∞, 0]`, along the unstable line. -/
def γUnstable : ℝ → ℂ := fun t ↦ 1 + ((1 + Real.exp t : ℝ) : ℂ) * I

lemma ξSaddle_eq_zero_iff (y : S) : ξSaddle y = 0 ↔ y.2 = 1 + I := by
  simp only [ξSaddle, Complex.ext_iff]
  simp
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨by linarith, by linarith⟩

lemma pathComponentIn_saddleLine :
    pathComponentIn {y : S | y.2 = 1 + I} ⟨1, 1 + I⟩ = {y | y.2 = 1 + I} := by
  refine Subset.antisymm pathComponentIn_subset fun y hy ↦ ?_
  have hP : IsPathConnected (range fun b : ℝ ↦ (⟨b, 1 + I⟩ : S)) :=
    isPathConnected_range (continuous_mkS.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (1 + I : ℂ))))
  obtain ⟨b, w⟩ := y
  change w = 1 + I at hy
  subst hy
  refine (hP.joinedIn _ ⟨1, rfl⟩ _ ⟨b, rfl⟩).mono ?_
  rintro _ ⟨c, rfl⟩
  rfl

/-- The once-broken flow-line of the saddle field over `b = 1`, from `2 + i` into the saddle
locus `{w = 1 + i}` and out to `1 + 2i`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.6, p. 23 (broken flow-lines through a critical locus). -/
def brokenSaddle : BrokenFlowLine ξSaddle (⟨1, 2 + I⟩ : S) ⟨1, 1 + 2 * I⟩ 1 where
  curve := ![γStable, γUnstable]
  locus := fun _ ↦ {x | x.2 = 1 + I}
  one_le := le_rfl
  ne h := by
    have : (2 + I : ℂ).re = (1 + 2 * I : ℂ).re := congrArg (fun x : S ↦ x.2.re) h
    norm_num at this
  regular := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Complex.re h
      simp [ξSaddle] at this
      norm_num at this
    · have := congrArg Complex.im h
      simp [ξSaddle] at this
      norm_num at this
  integral := by
    intro i
    fin_cases i
    · intro t _
      have h₁ : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (-Real.exp (-t)) t :=
        ((hasDerivAt_neg' t).exp.const_add 1).congr_deriv (mul_neg_one _)
      refine (h₁.ofReal_comp.add_const I).hasDerivWithinAt.congr_deriv ?_
      apply Complex.ext <;> simp [ξSaddle, γStable, fiberPoint, -Complex.ofReal_exp]
    · intro t _
      have h₂ : HasDerivAt (fun t ↦ 1 + Real.exp t) (Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_add 1
      refine ((h₂.ofReal_comp.mul_const I).const_add 1).hasDerivWithinAt.congr_deriv ?_
      apply Complex.ext <;> simp [ξSaddle, γUnstable, fiberPoint, -Complex.ofReal_exp]
  start := by
    show (⟨1, γStable 0⟩ : S) = ⟨1, 2 + I⟩
    congr 1
    apply Complex.ext <;> norm_num [γStable]
  finish := by
    show (⟨1, γUnstable 0⟩ : S) = ⟨1, 1 + 2 * I⟩
    congr 1
    apply Complex.ext <;> norm_num [γUnstable]
  locus_mem _ := by
    refine ⟨⟨1, 1 + I⟩, (ξSaddle_eq_zero_iff _).2 rfl, ?_⟩
    rw [Set.ext ξSaddle_eq_zero_iff, pathComponentIn_saddleLine]
  locus_injective := Function.injective_of_subsingleton _
  limit := by
    intro i
    fin_cases i
    refine ⟨⟨1, 1 + I⟩, rfl, ?_, ?_⟩
    · refine tendsto_mkS 1 (γ := γStable) ?_
      have h : Tendsto γStable atTop (𝓝 (((1 + 0 : ℝ) : ℂ) + I)) :=
        ((continuous_ofReal.tendsto _).comp
          (Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1)).add_const I
      rwa [add_zero, ofReal_one] at h
    · refine tendsto_mkS 1 (γ := γUnstable) ?_
      have h : Tendsto γUnstable atBot (𝓝 (1 + ((1 + 0 : ℝ) : ℂ) * I)) :=
        (((continuous_ofReal.tendsto _).comp
          (Real.tendsto_exp_atBot.const_add 1)).mul_const I).const_add 1
      rwa [add_zero, ofReal_one, one_mul] at h

/-- The saddle field has a once-broken flow-line from `2 + i` to `1 + 2i` over `b = 1`. -/
theorem brokenFlowLine_saddle :
    Nonempty (BrokenFlowLine ξSaddle (⟨1, 2 + I⟩ : S) ⟨1, 1 + 2 * I⟩ 1) :=
  ⟨brokenSaddle⟩

end Saddle

/-- The critical loci of the cubic, by decreasing value: `p₁ = {w = 0}`, `p₂ = {w = 1}`. -/
def pC : Fin 2 → Set T := ![{x | x.2 = 0}, {x | x.2 = 1}]

lemma const_mem (b c : ℝ) (hc : c ^ 2 - c = 0) {p : Set T} (hp : (⟨b, c⟩ : T) ∈ p) :
    (⟨b, c⟩ : T) ∈ ascendingManifold ξC p ∧ (⟨b, c⟩ : T) ∈ descendingManifold ξC p := by
  have hγ : IsVerticalTrajectory ξC b fun _ ↦ c := by
    intro t
    exact (hasDerivAt_const t c).congr_deriv (by show (0 : ℝ) = -(c ^ 2 - c); rw [hc, neg_zero])
  exact ⟨⟨fun _ ↦ c, hγ, rfl, _, hp, tendsto_const_nhds⟩,
    ⟨fun _ ↦ c, hγ, rfl, _, hp, tendsto_const_nhds⟩⟩

/-- `(b, σ(0))` lies in the entry `A_{p₂}(ξ_b)` of `X⁰deg(b)`. -/
theorem sigmoid_mem_ascendingRow (b : ℝ) :
    (⟨b, Real.sigmoid 0⟩ : T) ∈ ascendingRow ξC pC b 1 :=
  ⟨sigmoid_mem_A b 0 rfl, rfl⟩

/-- `(1, σ(0))` is not in the entry `A_{p₂}(ξ_0)` of `X⁰deg(0)`: it lies over `1`. -/
theorem not_mem_ascendingRow_other_fibre :
    (⟨1, Real.sigmoid 0⟩ : T) ∉ ascendingRow ξC pC 0 1 :=
  fun h ↦ one_ne_zero h.2

/-- The diagonal entries of `Ω⁰deg(s)` are empty. -/
theorem isEmpty_trajectoryMatrix_diag (s : ℝ) (i : Fin 2) :
    IsEmpty (trajectoryMatrix ξC pC s i i) :=
  ⟨fun m ↦ m.2.1 rfl⟩

/-- The entry `M'_{p₁p₂}(ξ_b)` of `Ω⁰deg(b)` is nonempty (the logistic trajectory). -/
theorem trajectoryMatrix_nonempty (b : ℝ) : Nonempty (trajectoryMatrix ξC pC b 0 1) :=
  ⟨⟨Quot.mk _ ⟨⟨b, Real.sigmoid 0⟩, sigmoid_mem_D b 0 rfl, sigmoid_mem_A b 0 rfl⟩,
    zero_ne_one, rfl⟩⟩

/-- The stratum `⋃_s X⁰deg(s) Ω⁰deg(s) Y⁰deg(s)` contains `A_{p₁} × M'_{p₁p₂} × D_{p₂}` over `b`. -/
theorem matrixStratum_one_nonempty (b : ℝ) : Nonempty (matrixStratum ξC pC 1) :=
  ⟨⟨b, id, ⟨⟨b, 0⟩, (const_mem b 0 (by norm_num) (p := pC 0) rfl).1, rfl⟩,
    fun l ↦ by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      exact ⟨Quot.mk _ ⟨⟨b, Real.sigmoid 0⟩, sigmoid_mem_D b 0 rfl, sigmoid_mem_A b 0 rfl⟩,
        by decide, rfl⟩,
    ⟨⟨b, 1⟩, (const_mem b 1 (by norm_num) (p := pC 1) rfl).2, rfl⟩⟩⟩

/-- `ξ = -w`: the flow of `-ξ` is `Φ^t(w) = e^t w`. -/
def ξExp : T → ℝ := fun x ↦ -x.2

/-- `ξ = w`: the flow of `-ξ` is `Φ^t(w) = e^{-t} w`. -/
def ξDecay : T → ℝ := fun x ↦ x.2

lemma expTraj (b : ℝ) : IsVerticalTrajectory ξExp b Real.exp := by
  intro t
  show HasDerivAt Real.exp (-(-(Real.exp t))) t
  rw [neg_neg]
  exact Real.hasDerivAt_exp t

lemma decayTraj (b : ℝ) : IsVerticalTrajectory ξDecay b fun t ↦ Real.exp (-t) := by
  intro t
  exact ((hasDerivAt_neg' t).exp).congr_deriv (mul_neg_one _)

lemma eq_exp_of_traj {b : ℝ} {γ : ℝ → ℝ} (hγ : IsVerticalTrajectory ξExp b γ) (h0 : γ 0 = 1)
    (t : ℝ) : γ t = Real.exp t := by
  have hd : ∀ t, HasDerivAt γ (γ t) t := fun t ↦ (hγ t).congr_deriv (neg_neg _)
  have hu : ∀ t, HasDerivAt (fun t ↦ γ t * Real.exp (-t)) 0 t := fun t ↦ by
    exact ((hd t).mul ((hasDerivAt_neg' t).exp)).congr_deriv
      (show γ t * Real.exp (-t) + γ t * (Real.exp (-t) * -1) = 0 by ring)
  have := is_const_of_deriv_eq_zero (fun t ↦ (hu t).differentiableAt) (fun t ↦ (hu t).deriv) t 0
  simp only [neg_zero, Real.exp_zero, mul_one, h0] at this
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  calc γ t = γ t * Real.exp (-t) * Real.exp t := by rw [mul_assoc, he, mul_one]
    _ = Real.exp t := by rw [this, one_mul]

/-- For `ξ = -w`, `(b, 1) ∈ A_∞(ξ)`: `e^t → ∞` as `t → ∞`. -/
theorem mem_ascendingInfinity_exp (b : ℝ) : (⟨b, 1⟩ : T) ∈ ascendingInfinity ξExp :=
  ⟨Real.exp, expTraj b, Real.exp_zero, Real.tendsto_exp_atTop.mono_right atTop_le_cocompact⟩

/-- For `ξ = -w`, `(b, 1) ∉ D_∞(ξ)`: its backward trajectory `e^t` tends to `0`, not to `∞`. -/
theorem not_mem_descendingInfinity_exp (b : ℝ) : (⟨b, 1⟩ : T) ∉ descendingInfinity ξExp := by
  rintro ⟨γ, hγ, h0, hlim⟩
  have hK : (Icc (-1 : ℝ) 1)ᶜ ∈ cocompact ℝ := isCompact_Icc.compl_mem_cocompact
  obtain ⟨t, ht, hle⟩ := ((hlim.eventually_mem hK).and (eventually_le_atBot (0 : ℝ))).exists
  rw [eq_exp_of_traj hγ h0 t] at ht
  exact ht ⟨by linarith [Real.exp_pos t], Real.exp_le_one_iff.2 hle⟩

/-- For `ξ = -w`, `M'_{p∞}(ξ)` is nonempty for the source `p = {w = 0}`. -/
theorem trajectorySpaceToInfinity_nonempty (b : ℝ) :
    Nonempty (TrajectorySpaceToInfinity ξExp {x : T | x.2 = 0}) :=
  ⟨Quot.mk _ ⟨⟨b, 1⟩, ⟨Real.exp, expTraj b, Real.exp_zero, ⟨b, 0⟩, rfl,
    tendsto_mk b Real.tendsto_exp_atBot⟩, mem_ascendingInfinity_exp b⟩⟩

/-- For `ξ = w`, `M'_{∞q}(ξ)` is nonempty for the sink `q = {w = 0}`. -/
theorem trajectorySpaceFromInfinity_nonempty (b : ℝ) :
    Nonempty (TrajectorySpaceFromInfinity ξDecay {x : T | x.2 = 0}) :=
  ⟨Quot.mk _ ⟨⟨b, 1⟩, ⟨fun t ↦ Real.exp (-t), decayTraj b, show Real.exp (-0) = 1 by simp,
    (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).mono_right atTop_le_cocompact⟩,
    ⟨fun t ↦ Real.exp (-t), decayTraj b, show Real.exp (-0) = 1 by simp, ⟨b, 0⟩, rfl,
      tendsto_mk b Real.tendsto_exp_neg_atTop_nhds_zero⟩⟩⟩

section ZPathSpace

open ComplementaryLemmas.ZPath

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] {J : ModelWithCorners ℝ EB HB}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {h : B → ℝ} {η : (b : B) → TangentSpace J b}
  {x y : TotalSpace F E}

/-- Two Z-paths with the same ends give the same point of the space of Z-paths exactly if they
differ by reparametrisations of their segments and by constant segments at the ends. -/
theorem zPathSpace_mk_eq_iff (γ γ' : ZPath J f ξ h η x y) :
    ZPathSpace.mk J γ = ZPathSpace.mk J γ' ↔ SamePath γ γ' := by
  have key : Equivalence fun γ γ' : ZPath J f ξ h η x y ↦
      ∃ e : {i // (γ.seg i).lo < (γ.seg i).hi} ≃o {i // (γ'.seg i).lo < (γ'.seg i).hi},
        ∀ i : {i // (γ.seg i).lo < (γ.seg i).hi}, (γ.seg i).Reparam (γ'.seg (e i)) :=
    ⟨fun γ ↦ steps_iff_samePath.2 (.equivalent (equivalent_refl γ)),
      fun h ↦ steps_iff_samePath.2 (steps_iff_samePath.1 h).symm,
      fun h h' ↦ steps_iff_samePath.2 ((steps_iff_samePath.1 h).trans (steps_iff_samePath.1 h'))⟩
  rw [← steps_iff_samePath, ← key.quot_mk_eq_iff]
  exact ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ Sigma.ext rfl (heq_of_eq h)⟩

/-- A path that leaves its starting point along a critical locus is in the space once: a first
segment of length zero in front of it makes no new point. -/
theorem zPathSpace_mk_delay (γ : ZPath J f ξ h η x y) (hv : γ.vertical ⟨0, γ.pos⟩ = false) :
    ZPathSpace.mk J (delay γ hv) = ZPathSpace.mk J γ :=
  (zPathSpace_mk_eq_iff _ _).2 (samePath_delay γ hv)

/-- Each point of the space of Z-paths is given by exactly one Z-path without constant segments, up
to reparametrisation. -/
theorem exists_isReduced_mk_eq (c : ZPathSpace J f ξ h η) :
    ∃ γ : ZPath J f ξ h η c.ends.1 c.ends.2, IsReduced γ ∧ ZPathSpace.mk J γ = c ∧
      ∀ γ' : ZPath J f ξ h η c.ends.1 c.ends.2, IsReduced γ' → ZPathSpace.mk J γ' = c →
        γ.Equivalent γ' := by
  obtain ⟨⟨x, y⟩, c⟩ := c
  induction c using Quot.ind with
  | mk γ =>
    refine ⟨reduce γ, isReduced_reduce γ, (zPathSpace_mk_eq_iff _ _).2 (samePath_reduce γ).symm,
      fun γ' hγ' h ↦ ?_⟩
    have h1 := samePath_iff.1 ((zPathSpace_mk_eq_iff γ' γ).1 h)
    exact equivalent_symm (equivalent_trans (equivalent_symm (reduce_equivalent_self hγ')) h1)

end ZPathSpace

section Cubic

open ZPathSanity (hB ηB fC mem_cs_cubic isBaseFlowLine_neg)

/-- The segment that runs down the fibre over `b` from the maximum `0` to the minimum `1` of the
cubic. -/
def fall (b : ℝ) : PathSegment T := ⟨0, 1, fun t ↦ ⟨b, t⟩⟩

/-- The segment `t ↦ (-t, c)` on `[0, 1]`. -/
def glide (c : ℝ) : PathSegment T := ⟨0, 1, fun t ↦ ⟨-t, c⟩⟩

lemma isFlowLine_fall (b : ℝ) : (fall b).IsFlowLine ξC := by
  refine ⟨⟨⟨zero_le_one, ?_, fun s _ t _ h ↦ congrArg (fun x : T ↦ x.2) h⟩, b, fun _ _ ↦ rfl⟩,
    ComplementaryLemmas.PathSegment.isRegular_of_hasDerivAt contDiff_id (fun t _ ↦ hasDerivAt_id t)
      fun _ _ _ ↦ one_ne_zero, fun t ht ↦ ?_⟩
  · exact (continuous_mk'.comp (continuous_const.prodMk continuous_id)).continuousOn
  · have h0 : 0 < t := ht.1
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    refine ⟨1 / (t * (1 - t)), by positivity, (hasDerivAt_id' t).congr_deriv ?_⟩
    show (1 : ℝ) = -(1 / (t * (1 - t)) * (t ^ 2 - t))
    field_simp
    ring

lemma isHorizontal_glide {c : ℝ} (hc : c = 0 ∨ c = 1) : (glide c).IsHorizontal fC := by
  refine ⟨⟨zero_le_one, ?_, fun s _ t _ h ↦ ?_⟩, _, ⟨⟨0, c⟩, (mem_cs_cubic _).2 hc, rfl⟩,
    fun t _ ↦ ?_⟩
  · exact (continuous_mk'.comp (continuous_neg.prodMk continuous_const)).continuousOn
  · exact neg_injective (congrArg (fun x : T ↦ x.proj) h)
  · exact (isPreconnected_range (continuous_mk'.comp
      (continuous_id.prodMk continuous_const))).subset_connectedComponentIn ⟨0, rfl⟩
      (range_subset_iff.2 fun b ↦ (mem_cs_cubic _).2 hc) ⟨-t, rfl⟩

lemma isDescending_fall (b : ℝ) : (fall b).IsDescending fC hB true := by
  show (1 : ℝ) ^ 3 / 3 - 1 ^ 2 / 2 ≤ 0 ^ 3 / 3 - 0 ^ 2 / 2
  norm_num

lemma isDescending_glide (c : ℝ) : (glide c).IsDescending fC hB false := by
  show -(1 : ℝ) ≤ -0
  norm_num

/-- Down the fibre first, then along the minima. -/
def fallGlide : ZPath 𝓘(ℝ) fC ξC hB ηB ⟨0, 0⟩ ⟨-1, 1⟩ where
  n := 2
  seg := ![fall 0, glide 1]
  vertical := ![true, false]
  pos := two_pos
  descending := Fin.forall_fin_two.2 ⟨isDescending_fall 0, isDescending_glide 1⟩
  start := by intro i hi; fin_cases i <;> simp_all [fall]
  finish := by intro i hi; fin_cases i <;> simp_all [glide]
  chain := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [fall, glide]
  alternate := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  flowLine := Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨isFlowLine_fall 0, fun h ↦ absurd rfl h⟩,
    fun h ↦ absurd h (by decide)⟩
  horizontal := Fin.forall_fin_two.2 ⟨fun h ↦ absurd h (by decide),
    fun _ ↦ ⟨isHorizontal_glide (.inr rfl), zero_lt_one, isBaseFlowLine_neg⟩⟩
  single := fun _ h ↦ absurd h (by norm_num)

/-- Along the maxima first, then down the fibre. -/
def glideFall : ZPath 𝓘(ℝ) fC ξC hB ηB ⟨0, 0⟩ ⟨-1, 1⟩ where
  n := 2
  seg := ![glide 0, fall (-1)]
  vertical := ![false, true]
  pos := two_pos
  descending := Fin.forall_fin_two.2 ⟨isDescending_glide 0, isDescending_fall (-1)⟩
  start := by intro i hi; fin_cases i <;> simp_all [glide]
  finish := by intro i hi; fin_cases i <;> simp_all [fall]
  chain := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [fall, glide]
  alternate := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  flowLine := Fin.forall_fin_two.2 ⟨fun h ↦ absurd h (by decide),
    fun _ ↦ ⟨isFlowLine_fall (-1), fun _ h ↦ absurd rfl h⟩⟩
  horizontal := Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨isHorizontal_glide (.inl rfl), zero_lt_one,
    isBaseFlowLine_neg⟩, fun h ↦ absurd h (by decide)⟩
  single := fun _ h ↦ absurd h (by norm_num)

/-- Different ways between the same points are different points of the space of Z-paths: the first
way starts with a segment over `0`, and both segments of the second pass over `-1`. -/
theorem zPathSpace_mk_fallGlide_ne :
    ZPathSpace.mk 𝓘(ℝ) fallGlide ≠ ZPathSpace.mk 𝓘(ℝ) glideFall := by
  intro h
  obtain ⟨e, he⟩ := ComplementaryLemmas.ZPath.steps_iff_samePath.2 ((zPathSpace_mk_eq_iff _ _).1 h)
  have key : ∀ j : Fin 2, (glideFall.seg j).lo = 0 ∧ (glideFall.seg j).hi = 1 ∧
      ((glideFall.seg j).toFun 1).proj = -1 :=
    Fin.forall_fin_two.2 ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨φ, -, -, hφ⟩ := he ⟨(0 : Fin 2), zero_lt_one⟩
  obtain ⟨h0, h1, h2⟩ := key (e ⟨(0 : Fin 2), zero_lt_one⟩).1
  have h3 := congrArg (fun x : T ↦ x.proj) (hφ 1 ⟨by rw [h0]; exact zero_le_one, h1.ge⟩)
  have h4 : (0 : ℝ) = -1 := h3.symm.trans h2
  norm_num at h4

end Cubic

section Square

open ComplementaryLemmas.ZPath ComplementaryLemmas.ZPath.ZeroSection

/-- For `f = w²` exactly one Z-path leads from the zero section over `0` to its point over `-1`. -/
theorem existsUnique_zPathsFrom :
    ∃! c, c ∈ zPathsFrom 𝓘(ℝ) (fun x : Line ↦ x.2 ^ 2) (fun x ↦ 2 * x.2) (fun b ↦ b)
      (fun _ ↦ (1 : ℝ)) {x | x.2 = 0} 0 ∧ c.ends.2 = ⟨-1, 0⟩ := by
  refine ⟨ZPathSpace.mk 𝓘(ℝ) (slide fun _ ↦ mem_fiberwiseCriticalSet_sq.2), ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨⟨⟨a, b⟩, y⟩, c⟩ ⟨⟨h1, h2⟩, h3⟩
  obtain rfl : a = 0 := h2
  obtain rfl : b = (0 : ℝ) := h1
  obtain rfl : y = ⟨-1, 0⟩ := h3
  induction c using Quot.ind with
  | mk γ => exact (zPathSpace_mk_eq_iff γ _).2 (samePath_sq _ _ rfl rfl)

/-- For `f = w²` exactly one inverse Z-path leads from the point of the zero section over `-1` to
the zero section over `0`. -/
theorem existsUnique_inverseZPathsTo :
    ∃! c, c ∈ inverseZPathsTo 𝓘(ℝ) (fun x : Line ↦ x.2 ^ 2) (fun x ↦ 2 * x.2) (fun b ↦ b)
      (fun _ ↦ (1 : ℝ)) {x | x.2 = 0} 0 ∧ c.ends.2 = ⟨-1, 0⟩ := by
  refine ⟨ZPathSpace.mk 𝓘(ℝ) (slide fun _ ↦ mem_fiberwiseCriticalSet_neg_sq.2), ⟨⟨rfl, rfl⟩, rfl⟩,
    ?_⟩
  rintro ⟨⟨⟨a, b⟩, y⟩, c⟩ ⟨⟨h1, h2⟩, h3⟩
  obtain rfl : a = 0 := h2
  obtain rfl : b = (0 : ℝ) := h1
  obtain rfl : y = ⟨-1, 0⟩ := h3
  induction c using Quot.ind with
  | mk γ => exact (zPathSpace_mk_eq_iff γ _).2 (samePath_neg_sq _ _ rfl rfl)

/-- The inverse Z-path that runs down the fibre over `0` from `1` to the minimum of `w²`, as a
Z-path of `-w²`, which runs from `0` to `1`. -/
def rise : ZPath 𝓘(ℝ) (fun x : Line ↦ -(x.2 ^ 2)) (fun x ↦ -(2 * x.2)) (fun b ↦ b)
    (fun _ ↦ (1 : ℝ)) ⟨0, 0⟩ ⟨0, 1⟩ where
  n := 1
  seg _ := ⟨0, 1, fun t ↦ ⟨0, t⟩⟩
  vertical _ := true
  pos := one_pos
  descending _ := by
    show -((1 : ℝ) ^ 2) ≤ -(0 ^ 2)
    norm_num
  start _ _ := rfl
  finish _ _ := rfl
  chain i j hij := by omega
  alternate i j hij := by omega
  flowLine i _ := by
    refine ⟨⟨⟨⟨zero_le_one, ?_, fun s _ t _ h ↦ congrArg (fun x : Line ↦ x.2) h⟩, 0, fun _ _ ↦ rfl⟩,
      ComplementaryLemmas.PathSegment.isRegular_of_hasDerivAt contDiff_id (fun t _ ↦ hasDerivAt_id t)
        fun _ _ _ ↦ one_ne_zero,
      fun t ht ↦ ⟨1 / (2 * t), one_div_pos.2 (mul_pos two_pos ht.1), ?_⟩⟩, fun h ↦ by omega⟩
    · exact (continuous_mk'.comp (continuous_const.prodMk continuous_id)).continuousOn
    · refine (hasDerivAt_id' t).congr_deriv ?_
      show (1 : ℝ) = -(1 / (2 * t) * -(2 * t))
      have : t ≠ 0 := ht.1.ne'
      field_simp
  horizontal _ h := absurd h (by decide)
  single _ _ := zero_lt_one

/-- An inverse Z-path runs down to the minimum: one leads from the point `1` of the fibre over `0`
to the minimum `0` of `w²` on that fibre. -/
theorem exists_inverseZPathsTo_rise :
    ∃ c ∈ inverseZPathsTo 𝓘(ℝ) (fun x : Line ↦ x.2 ^ 2) (fun x ↦ 2 * x.2) (fun b ↦ b)
      (fun _ ↦ (1 : ℝ)) {x | x.2 = 0} 0, c.ends.2 = ⟨0, 1⟩ :=
  ⟨ZPathSpace.mk 𝓘(ℝ) rise, ⟨rfl, rfl⟩, rfl⟩

end Square

end

end CompactificationSanity
