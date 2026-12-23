/-
The pairing of two series along a seam is unique.
-/
import Canon.FieldTheory.BVBFV.SeriesSeamPairing
import Canon.Lemmas.FieldTheory.BVBFV.OrientationReversal
import Canon.Lemmas.FurtherNotions.BVBFV.OuterParts
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contractible

/-!
# Uniqueness of the pairing along a seam

The kernels of the dependence on fields on the seam are determined almost everywhere, so the
Gaussian integral over these fields is unique.  A formal functional of the fields of a glued
manifold is determined by its values on fields of the one piece followed by fields of the other.

## Main results

* `BVBFV.IsSeamIntegral.eq`, `BVBFV.IsSeriesSeamPairing.eq`: uniqueness.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Formal

variable {W : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Permuted entries change a formal functional by a unit. -/
theorem eq_zero_of_perm {F : List W.Point → R} (hF : F ∈ formalFunctionals W R)
    {l l' : List W.Point} (h : l.Perm l') (pre : List W.Point) (h0 : F (pre ++ l) = 0) :
    F (pre ++ l') = 0 := by
  induction h generalizing pre with
  | nil => exact h0
  | cons x _ ih => simpa using ih (pre ++ [x]) (by simpa using h0)
  | swap x y l => rw [hF.2.2, h0, mul_zero]
  | trans _ _ ih ih' => exact ih' pre (ih pre h0)

/-- **A formal functional is determined by its values on the lists whose entries are first of one
and then of another kind**, if every vector is of one of the kinds or a sum of two of them. -/
theorem eq_zero_of_kinds {F : List W.Point → R} (hF : F ∈ formalFunctionals W R)
    {p p' : W.Point → Prop}
    (hp : ∀ x : W.Point, p x ∨ p' x ∨
      ∃ v v' : W.space x.1, x.2 = v + v' ∧ p ⟨x.1, v⟩ ∧ p' ⟨x.1, v'⟩)
    (h : ∀ l l', (∀ x ∈ l, p x) → (∀ x ∈ l', p' x) → F (l ++ l') = 0) : F = 0 := by
  classical
  have h1 : ∀ l : List W.Point, (∀ x ∈ l, p x ∨ p' x) → F l = 0 := fun l hl =>
    eq_zero_of_perm hF (List.filter_append_perm (p ·) l) [] <|
      h (l.filter (p ·)) (l.filter fun x => !decide (p x))
        (fun x hx => by simpa using (List.mem_filter.1 hx).2) fun x hx => by
          obtain ⟨hx, hx'⟩ := List.mem_filter.1 hx
          exact (hl x hx).resolve_left (by simpa using hx')
  have h2 : ∀ l pre : List W.Point, (∀ x ∈ pre, p x ∨ p' x) → F (pre ++ l) = 0 := by
    intro l
    induction l with
    | nil => exact fun pre hpre => by simpa using h1 pre hpre
    | cons x l ih =>
      intro pre hpre
      have hx : ∀ y, p y ∨ p' y → F (pre ++ y :: l) = 0 := fun y hy => by
        simpa using ih (pre ++ [y]) fun z hz => (List.mem_append.1 hz).elim (hpre z)
          fun hz => List.mem_singleton.1 hz ▸ hy
      obtain hx' | hx' | ⟨v, v', he, hv, hv'⟩ := hp x
      · exact hx x (Or.inl hx')
      · exact hx x (Or.inr hx')
      · rw [show x = ⟨x.1, v + v'⟩ from Sigma.ext rfl (heq_of_eq he), hF.1, hx _ (Or.inl hv),
          hx _ (Or.inr hv'), add_zero]
  exact funext fun l => h2 l [] (by simp)

end Formal

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}

section Unique

variable {k : ℕ} {ι ρ ρ₁ ρ₂ : Type} {deg : ρ → ℕ} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

/-- The real and the imaginary part of a complex form. -/
def SeamForm.parts (κ : SeamForm G k) : SeamKernel G k :=
  ⟨κ.1, fun y => Complex.reCLM.compContinuousAlternatingMap (κ.2 y),
    fun y => Complex.imCLM.compContinuousAlternatingMap (κ.2 y)⟩

theorem seamIntegrand_value (κ : SeamForm G k)
    (fs : (Fin k → G.S) → List (HomForm (PowerVector n k))) :
    seamIntegrand G (fun y => κ.value (fs y) y) = kernelIntegrand G fs κ.parts := rfl

theorem seamIntegrand_mulValue (κ κ' : SeamForm G k) :
    seamIntegrand G (fun y => κ.mulValue κ' y) = kernelProduct G κ.parts κ'.parts := rfl

/-- The homogeneity of a complex form is that of its parts. -/
theorem isBlockHomogeneous_parts {κ : SeamForm G k} {p : Fin k → ℕ}
    (h : ∀ y (c : Fin k → ℝ) w, κ.2 y (fun b r => c r • w b r) = (∏ r, c r ^ p r) • κ.2 y w) :
    IsBlockHomogeneous G κ.parts p := fun y c w =>
  ⟨(congrArg Complex.re (h y c w)).trans (by rw [Complex.real_smul, Complex.re_ofReal_mul]; rfl),
    (congrArg Complex.im (h y c w)).trans (by rw [Complex.real_smul, Complex.im_ofReal_mul]; rfl)⟩

/-- **Two kernels of the same dependence on fields on the seam agree almost everywhere** in
products with other forms. -/
theorem IsSeamKernel.ae_eq {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    (hj : ∀ {q : ℕ} {θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ},
      Manifold.IsSmoothForm (𝓡 n) θ →
        ∃ β : formsOn P (range j) q, Manifold.pullback (𝓡 n) (𝓡 n) j β.1 = θ)
    (hP : range j ⊆ bif inA then P.aPart else P.aPartᶜ)
    {f : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    {a : List (compositeSpace n P.N ι ρ P.aPart deg).Point}
    {κ κ' : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamForm G k}
    (hκ : IsSeamKernel G j inA f a κ) (hκ' : IsSeamKernel G j inA f a κ') (i : Fin k → ι)
    (p : Fin k → Fin (n + 1)) (K : ℕ) (e : ℤ) (c : Fin 0 → M.M) (e' : Fin k → G.S) :
    ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e')),
      ∀ (pre post : List (HomForm (PowerVector n k))) (N : ℕ) (w : Fin N → PowerVector n k),
        wedgeValue (pre ++ ⟨(κ k i p K e).1,
            (κ k i p K e).parts.2.1 (configurationBoundaryPoint e' u)⟩ :: post) w =
          wedgeValue (pre ++ ⟨(κ' k i p K e).1,
            (κ' k i p K e).parts.2.1 (configurationBoundaryPoint e' u)⟩ :: post) w ∧
        wedgeValue (pre ++ ⟨(κ k i p K e).1,
            (κ k i p K e).parts.2.2 (configurationBoundaryPoint e' u)⟩ :: post) w =
          wedgeValue (pre ++ ⟨(κ' k i p K e).1,
            (κ' k i p K e).parts.2.2 (configurationBoundaryPoint e' u)⟩ :: post) w := by
  refine ae_wedgeValue_eq_of_integral_eq (q := fun r => (p r : ℕ))
    (fun r => Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (p r).isLt))
    (isBlockHomogeneous_parts (hκ k i p K e).1) (isBlockHomogeneous_parts (hκ' k i p K e).1)
    (fun θ hθ => ?_) c e'
  choose β hβ using fun r => hj (hθ r)
  have h1 := (hκ k i p K e).2 (fun r => ⟨(β r).1, (β r).2.1, fun y hy => (β r).2.2 y
    fun h => hy (hP h)⟩) fun r z hz => (β r).2.2 z hz
  have h2 := (hκ' k i p K e).2 (fun r => ⟨(β r).1, (β r).2.1, fun y hy => (β r).2.2 y
    fun h => hy (hP h)⟩) fun r z hz => (β r).2.2 z hz
  simp only [seamIntegrand_value, hβ, isConfigurationIntegrable_neg,
    configurationIntegral_neg] at h1 h2
  exact ⟨h1.1, h2.1, mul_left_cancel₀ (pow_ne_zero k (by norm_num)) (h1.2.symm.trans h2.2)⟩

/-- A product with a zero form is zero. -/
theorem mulValue_eq_zero {κ κ' : SeamForm G k} (h : κ.2 = 0) {N : ℕ} (y : Fin k → G.S)
    (w : Fin N → PowerVector n k) : κ.mulValue κ' y w = 0 := by
  have h0 : ∀ L : ℂ →L[ℝ] ℝ, L.compContinuousAlternatingMap (κ.2 y) = 0 := fun L => by
    rw [h]
    exact ContinuousAlternatingMap.ext fun _ => map_zero L
  simp only [SeamForm.mulValue, SeamForm.value, h0]
  rw [wedgeValue_eq_zero_of_mem (q := κ.1) (by simp),
    wedgeValue_eq_zero_of_mem (q := κ.1) (by simp)]
  simp

variable [Fintype ι]

variable (G) in
/-- The coefficient of `λ ^ K ħ ^ e` of the Gaussian integral, from at most `m` pairs of fields and
powers of `ħ` between `-m` and `m`. -/
def seamCoeff (κ₂ κ₁ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamForm G k)
    (d : ℤ) (K : ℕ) (e : ℤ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), Complex.I ^ k / (k.factorial : ℂ) *
    ∑ i, ∑ K₂ ∈ Finset.range (K + 1), ∑ e₂ ∈ Finset.Icc (-m : ℤ) m,
      configurationIntegral M.orientation (-G.seamOrientation) (contractionIntegrand G
        (fun q => κ₂ k i q K₂ e₂) (fun q => κ₁ k i q (K - K₂) (e - e₂ - k)) d)

/-- A larger bound gives the same coefficient. -/
theorem seamCoeff_eq_of_le {κ₂ κ₁ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamForm G k}
    {d : ℤ} {K : ℕ} {e : ℤ} {m m' : ℕ}
    (hm : ∀ k i q, ∀ K' ≤ K, ∀ e : ℤ, m < k ∨ m < |e| → (κ₂ k i q K' e).2 = 0) (h : m ≤ m') :
    seamCoeff G κ₂ κ₁ d K e m = seamCoeff G κ₂ κ₁ d K e m' := by
  have h0 : ∀ k (i : Fin k → ι), ∀ K₂ ∈ Finset.range (K + 1), ∀ e₂ : ℤ, m < k ∨ m < |e₂| →
      configurationIntegral M.orientation (-G.seamOrientation) (contractionIntegrand G
        (fun q => κ₂ k i q K₂ e₂) (fun q => κ₁ k i q (K - K₂) (e - e₂ - k)) d) = 0 := by
    intro k i K₂ hK e₂ he
    have : contractionIntegrand G (fun q => κ₂ k i q K₂ e₂)
        (fun q => κ₁ k i q (K - K₂) (e - e₂ - k)) d = fun _ _ _ => 0 := by
      funext z y w
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [mulValue_eq_zero (hm k i _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK)) e₂ he),
        smul_zero]
    rw [this]
    exact Supplements.configurationIntegral_zero
  have h1 : seamCoeff G κ₂ κ₁ d K e m =
      ∑ k ∈ Finset.range (m + 1), Complex.I ^ k / (k.factorial : ℂ) *
        ∑ i, ∑ K₂ ∈ Finset.range (K + 1), ∑ e₂ ∈ Finset.Icc (-m' : ℤ) m',
          configurationIntegral M.orientation (-G.seamOrientation) (contractionIntegrand G
            (fun q => κ₂ k i q K₂ e₂) (fun q => κ₁ k i q (K - K₂) (e - e₂ - k)) d) := by
    refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun K₂ hK => Finset.sum_subset
        (Finset.Icc_subset_Icc (by omega) (by omega)) fun e₂ _ he₂ => h0 k i K₂ hK e₂ (Or.inr ?_))
    rw [Finset.mem_Icc, ← abs_le] at he₂
    exact not_le.1 he₂
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun K₂ hK => Finset.sum_eq_zero fun e₂ _ =>
      h0 k i K₂ hK e₂ (Or.inl ?_))
  simpa [Nat.lt_succ_iff] using hk

/-- **The Gaussian integral over the fields on the seam is unique.** -/
theorem IsSeamIntegral.eq {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    {a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    {c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point} {w w' : StateRing}
    (h : IsSeamIntegral G Ψ₂ Ψ₁ a c w) (h' : IsSeamIntegral G Ψ₂ Ψ₁ a c w') : w = w' := by
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  obtain ⟨κ₂, κ₁, hκ₂, hκ₁, hF, hw⟩ := h
  obtain ⟨κ₂', κ₁', hκ₂', hκ₁', hF', hw'⟩ := h'
  obtain ⟨m, hm, he⟩ := hw K
  obtain ⟨m', hm', he'⟩ := hw' K
  refine (he e).trans (Eq.trans ?_ (he' e).symm)
  refine (seamCoeff_eq_of_le hm (le_max_left m m')).trans (Eq.trans ?_
    (seamCoeff_eq_of_le hm' (le_max_right m m')).symm)
  refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun K₂ _ => Finset.sum_congr rfl fun e₂ _ => ?_)
  refine (Supplements.configurationIntegral_congr_integrand
    (iff_of_true (hF k i K₂ e₂ _ _).1 (hF' k i K₂ e₂ _ _).1) fun x y => ?_).2
  filter_upwards [eventually_all.2 fun q : Fin k → Fin (n + 1) =>
      hκ₂.ae_eq (inA := false) G.exists_formsOn_seam₁ G.seam₁_spec.2.2.2.2 hκ₂' i q K₂ e₂ x y,
    eventually_all.2 fun q : Fin k → Fin (n + 1) =>
      hκ₁.ae_eq (inA := true) G.exists_formsOn_seam₂ G.seam₂_spec.2.2.2.2 hκ₁' i
        (fun r => (q r).rev) (K - K₂) (e - e₂ - k) x y]
    with u hu hu'
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun q _ => congrArg (_ • ·) ?_)
  have h1 := fun post N w => hu q [] post N w
  have h2 := fun pre N w => hu' q pre [] N w
  simp only [List.nil_append] at h1
  show (_ + Complex.I * _ : ℂ) + Complex.I * (_ + Complex.I * _ : ℂ) =
    (_ + Complex.I * _ : ℂ) + Complex.I * (_ + Complex.I * _ : ℂ)
  refine congrArg₂ (fun x y : ℂ => x + Complex.I * y)
    (congrArg₂ (fun x y : ℝ => (x + Complex.I * y : ℂ)) ?_ ?_)
    (congrArg₂ (fun x y : ℝ => (x + Complex.I * y : ℂ)) ?_ ?_)
  · exact ((h1 _ _ _).1).trans (h2 [_] _ _).1
  · exact ((h1 _ _ _).1).trans (h2 [_] _ _).2
  · exact ((h1 _ _ _).2).trans (h2 [_] _ _).1
  · exact ((h1 _ _ _).2).trans (h2 [_] _ _).2

omit [Fintype ι] in
/-- Fields on the boundaries of the pieces give a field on the boundary of the glued manifold. -/
theorem pullback_outer_mem (inA : Bool) {q : ℕ}
    (α₂ : sideForms n M₂.N (bif inA then M₂.aPart else M₂.aPartᶜ) q)
    (α₁ : sideForms n M₁.N (bif inA then M₁.aPart else M₁.aPartᶜ) q) :
    Manifold.pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₂.1 α₁.1) ∈
      sideForms n M.N (bif inA then M.aPart else M.aPartᶜ) q := by
  refine ⟨(FurtherNotions.GluedState.isSmoothForm_sumForm α₂.2.1 α₁.2.1).pullback G.outer_spec.1,
    fun y hy => Manifold.BoundaryKernel.pullback_eq_zero_apply ?_⟩
  rcases ho : G.outer y with w | w
  · refine α₂.2.2 w fun hw => hy ?_
    cases inA
    · exact fun hy' => hw (G.outer_aPart_left y w ho hy')
    · rw [Bool.cond_true, G.outer_spec.2.2.2.2, mem_preimage, ho]
      exact Or.inl ⟨w, hw, rfl⟩
  · refine α₁.2.2 w fun hw => hy ?_
    cases inA
    · exact fun hy' => hw (G.outer_aPart_right y w ho hy')
    · rw [Bool.cond_true, G.outer_spec.2.2.2.2, mem_preimage, ho]
      exact Or.inr ⟨w, hw, rfl⟩

omit [Fintype ι] in
/-- **Every variable of the glued state is one of the pieces' or a sum of two.** -/
theorem isOuterVariable_cases
    (x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point) :
    (∃ v, IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G x (Sum.inl v)) ∨
      (∃ v, IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G x (Sum.inr v)) ∨
      ∃ v v' : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).space x.1,
        x.2 = v + v' ∧
        (∃ u, IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G ⟨x.1, v⟩ (Sum.inl u)) ∧
        ∃ u, IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G ⟨x.1, v'⟩ (Sum.inr u) := by
  obtain ⟨⟨inA, i, r | r⟩ | ⟨inA, I, q⟩, t⟩ := x
  · exact Or.inl ⟨⟨Sum.inl (inA, i, r), t⟩, rfl⟩
  · exact Or.inr (Or.inl ⟨⟨Sum.inl (inA, i, r), t⟩, rfl⟩)
  refine Or.inr (Or.inr ?_)
  obtain ⟨α₂, α₁, h0, hα⟩ : ∃ (α₂ : sideForms n M₂.N (bif inA then M₂.aPart else M₂.aPartᶜ) q)
      (α₁ : sideForms n M₁.N (bif inA then M₁.aPart else M₁.aPartᶜ) q),
      (∀ s, α₂.1 (G.seam₁ s) = 0 ∧ α₁.1 (G.seam₂ s) = 0) ∧
        (show sideForms n M.N (bif inA then M.aPart else M.aPartᶜ) q from t).1 =
          Manifold.pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₂.1 α₁.1) := by
    cases inA
    · exact ⟨_, _, G.restrict_spec G.outer_bPart_left G.outer_bPart_right t⟩
    · exact ⟨_, _, G.restrict_spec G.outer_aPart_left G.outer_aPart_right t⟩
  refine ⟨⟨_, pullback_outer_mem (G := G) inA α₂ 0⟩, ⟨_, pullback_outer_mem (G := G) inA 0 α₁⟩,
    Subtype.ext ?_, ⟨⟨Sum.inr (inA, I, q), α₂⟩, fun s => (h0 s).1, _, rfl, rfl⟩,
    ⟨⟨Sum.inr (inA, I, q), α₁⟩, fun s => (h0 s).2, _, rfl, rfl⟩⟩
  refine hα.trans (Eq.trans (congrArg _ ?_) (Manifold.pullback_add _ _ _))
  funext y
  rcases y with y | y
  · exact (add_zero (M := EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) (α₂.1 y)).symm
  · exact (zero_add (M := EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) (α₁.1 y)).symm

theorem exists_forall₂ {α β : Type*} {r : α → β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, r x y) → ∃ m, List.Forall₂ r l m
  | [], _ => ⟨[], .nil⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨m, hm⟩ := exists_forall₂ fun z hz => h z (List.mem_cons_of_mem x hz)
    exact ⟨y :: m, .cons hy hm⟩

/-- **The pairing of two functionals along the seam is unique.** -/
theorem IsSeriesSeamPairing.eq
    {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    {Ψ Ψ' : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}
    (h : IsSeriesSeamPairing G Ψ₂ Ψ₁ Ψ) (h' : IsSeriesSeamPairing G Ψ₂ Ψ₁ Ψ') : Ψ = Ψ' := by
  refine sub_eq_zero.1 (eq_zero_of_kinds (Submodule.sub_mem _ h.1 h'.1)
    (isOuterVariable_cases (G := G)) fun l l' hl hl' => sub_eq_zero.2 ?_)
  obtain ⟨a, ha⟩ := exists_forall₂ hl
  obtain ⟨c, hc⟩ := exists_forall₂ hl'
  have hac : List.Forall₂ (IsOuterVariable G) (l ++ l') (a.map Sum.inl ++ c.map Sum.inr) :=
    List.rel_append (List.forall₂_map_right_iff.2 ha) (List.forall₂_map_right_iff.2 hc)
  exact (h.2 _ a c hac).eq (h'.2 _ a c hac)

end Unique

end BVBFV
