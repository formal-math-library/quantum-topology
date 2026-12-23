/-
The loop operators in a table of lenses, modulo the value at the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Generation
import Canon.Lemmas.FloerAnalysis.SURG.Plus.PairIndex

/-!
# Loop operators of lenses

In a table of lenses a positive class of index one without the basepoint has one lens as domain,
and it leads from an upper crossing to the lower one of that band.  So modulo the value `U` at
the basepoint a loop operator raises the number of lower crossings, and it sends `y` to the flip
of `y` in the band whose two lenses the loop tells apart, when every lens is counted oddly.

## Main definitions

* `FloerAnalysis.Isotopy.LensTable.IsFlip`: one tuple is the other with one band flipped.
* `FloerAnalysis.Isotopy.LensTable.lensValue`: the value of a functional on a lens.
* `FloerAnalysis.Isotopy.LensTable.IsLensPair`: what is used of the discs.

## Main results

* `FloerAnalysis.Isotopy.LensTable.exists_single_of_index_one`,
  `FloerAnalysis.Isotopy.LensTable.eq_zero_of_index_nonpos`: domains that are zero at the marked
  points.
* `FloerAnalysis.Isotopy.LensTable.IsLensPair.discSum_eq_zero`: the top is a cycle.
* `FloerAnalysis.Isotopy.LensTable.IsLensPair.generates`: the top generates its sector.
* `FloerAnalysis.Isotopy.LensTable.IsLensPair.eq_top_of_dvd`: so does a vector one at the top.
-/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen Disc exponent existsUnique_mult exponent_apply)
open FloerAnalysis.Weighted
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FloerAnalysis.Isotopy.LensTable

section Points

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Set S}
  {W : Set S} {ι C : Type*} (T : RegionTable a b W (ι × Bool) C) (e : ι × Bool → C)

open scoped Classical in
/-- `x` is `y` with the upper crossing of the band `i` replaced by the lower one. -/
def IsFlip (y x : SymmetricProductSpace S d) (i : ι) : Prop :=
  ∀ c, (SymmetricProductSpace.points x).count (T.crossing c : S) +
      (if c = e (i, true) then 1 else 0) =
    (SymmetricProductSpace.points y).count (T.crossing c : S) +
      if c = e (i, false) then 1 else 0

variable {T e}

/-- The flip in a band is unique. -/
theorem IsFlip.points_eq {y x x' : SymmetricProductSpace S d} {i : ι}
    (h : IsFlip T e y x i) (h' : IsFlip T e y x' i)
    (hx : ∀ p ∈ SymmetricProductSpace.points x, ∃ c, (T.crossing c : S) = p)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', ∃ c, (T.crossing c : S) = p) :
    SymmetricProductSpace.points x = SymmetricProductSpace.points x' := by
  classical
  refine Multiset.ext' fun p => ?_
  by_cases hp : ∃ c, (T.crossing c : S) = p
  · obtain ⟨c, rfl⟩ := hp
    have := h c
    have := h' c
    omega
  · rw [Multiset.count_eq_zero.2 fun hm => hp (hx p hm),
      Multiset.count_eq_zero.2 fun hm => hp (hx' p hm)]

open scoped Classical in
/-- The lower crossings of a flip are one more. -/
theorem IsFlip.lowerCount_eq [Fintype ι] (hinj : Injective e) {y x : SymmetricProductSpace S d}
    {i : ι} (h : IsFlip T e y x i) : lowerCount T e x = lowerCount T e y + 1 := by
  have h1 : ∀ j, (SymmetricProductSpace.points x).count (T.crossing (e (j, false)) : S) =
      (SymmetricProductSpace.points y).count (T.crossing (e (j, false)) : S) +
        if j = i then 1 else 0 := fun j => by
    have := h (e (j, false))
    simp only [hinj.eq_iff, Prod.mk.injEq, and_true] at this
    simpa using this
  simp [lowerCount, h1, Finset.sum_add_distrib]

omit [ChartedSpace ℂ S] in
/-- A tuple is determined by its points. -/
theorem eq_of_points_eq {x y : SymmetricProductSpace S d}
    (h : SymmetricProductSpace.points x = SymmetricProductSpace.points y) : x = y :=
  Sym.coe_injective h

/-- The exponent of a lens at the points. -/
def lensExponent {l : ℕ} (T : RegionTable a b W (ι × Bool) C) (w : Fin l → S) (n : ι × Bool) :
    Fin l →₀ ℕ :=
  open Classical in Finsupp.equivFunOnFinite.symm fun k => if w k ∈ T.region n then 1 else 0

open scoped Classical in
/-- The entries of the exponent of a lens. -/
theorem lensExponent_apply {l : ℕ} (T : RegionTable a b W (ι × Bool) C) (w : Fin l → S)
    (n : ι × Bool) (k : Fin l) :
    lensExponent T w n k = if w k ∈ T.region n then 1 else 0 := by
  simp [lensExponent]

/-- The value of a functional on a lens. -/
def lensValue {R : Type*} [AddCommMonoid R] {l : ℕ} (T : RegionTable a b W (ι × Bool) C)
    (w : Fin l → S) (a' : Fin l → R) (n : ι × Bool) : R :=
  open Classical in ∑ k, if w k ∈ T.region n then a' k else 0

end Points

section Domains

variable {D : PointedDiagram} {W : Set D.Surface} {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) W (ι × Bool) C} {e : ι × Bool → C}
  (hinj : Injective e)
  (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
  (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
  (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1)
  {y x : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 x.1}
  {μ : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
  {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
  (hW : ∀ p ∈ W, f p = 0)
  (hnn : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p)

include hinj he hne hk hchoice hμ hf hW hnn

open scoped Classical in
/-- **A non-negative domain that is zero at the marked points** consists of lenses, the sum of the
two values of a band is the change there, and the index is the sum of all values. -/
theorem exists_lensValues : ∃ v : ι × Bool → ℤ, (∀ n, 0 ≤ v n) ∧
    EqOn f (T.spread v) (offCurves (range ∘ D.lower) (range ∘ D.upper)) ∧
    (∀ c, T.quarterValue v c 0 - T.quarterValue v c 1 + T.quarterValue v c 2 -
        T.quarterValue v c 3 =
      ((SymmetricProductSpace.points y.1).count (T.crossing c : D.Surface) : ℤ) -
        (SymmetricProductSpace.points x.1).count (T.crossing c : D.Surface)) ∧
    μ = ∑ i, pairValue v i := by
  have hca := fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed
  have hcb := fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed
  have hconst : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ p ∈ connectedComponentIn
        (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, f p = f z :=
    fun z hz p hp => hf.eq_of_mem_connectedComponentIn hca hcb hz hp
  have heq := T.eqOn_spread hconst hW
  set v := fun n => regionValue f (T.region n) with hv
  have hcor := hasCorners_of_add_const (n := 0) (g := T.spread v)
    (hf.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses)
    fun p hp => by simpa using heq hp
  have halt := fun c => DomainBoundary.HasCorners.alternatingSum_eq hcor (T.spread_constant v)
    (T.crossing c).2 one_ne_zero (T.straightening c) (T.axes c)
  simp only [T.alternatingSum_eq] at halt
  refine ⟨v, fun n => ?_, heq, fun c => by linarith [halt c], ?_⟩
  · obtain ⟨p, hp⟩ := T.region_nonempty n
    have hpo := RegionTable.mem_offCurves (T.region_mem n) hp
    rw [← T.spread_apply v hp, ← heq hpo]
    exact hnn p hpo
  have hband : ∀ i, pairValue v i =
      ((SymmetricProductSpace.points x.1).count (T.crossing (e (i, false)) : D.Surface) : ℤ) -
        (SymmetricProductSpace.points y.1).count (T.crossing (e (i, false)) : D.Surface) :=
    fun i => by
    have h' := halt (e (i, false))
    rw [(quarterValue_sums he v (i, false)).1] at h'
    simp only [Bool.false_eq_true, if_false] at h'
    linarith
  have h := maslovIndex_eq_lowerCount (n := 0) hinj he hne hk (hchoice y) (hchoice x) hμ hf hW
  simp only [lowerCount, Nat.cast_sum, mul_zero, add_zero, ← Finset.sum_sub_distrib] at h
  simp only [hband]
  exact h

/-- **With index at most zero it is zero.** -/
theorem eq_zero_of_index_nonpos (hμ0 : μ ≤ 0) :
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = 0 := by
  obtain ⟨v, hvnn, heq, -, hsum⟩ := exists_lensValues hinj he hne hk hchoice hμ hf hW hnn
  have hz : v = 0 := funext fun ⟨i, s⟩ => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => add_nonneg (hvnn (j, true))
      (hvnn (j, false))).1 (le_antisymm (hsum ▸ hμ0) (Finset.sum_nonneg fun j _ =>
        add_nonneg (hvnn (j, true)) (hvnn (j, false)))) i (Finset.mem_univ i)
    have := hvnn (i, true)
    have := hvnn (i, false)
    cases s <;> simp only [Pi.zero_apply] <;> omega
  intro p hp
  rw [heq hp, RegionTable.spread]
  split_ifs <;> simp [hz]

open scoped Classical in
/-- **With index one it is one lens**, to the flip in its band. -/
theorem exists_single_of_index_one (hμ1 : μ = 1) : ∃ i s,
    EqOn f (T.spread (Pi.single (i, s) 1)) (offCurves (range ∘ D.lower) (range ∘ D.upper)) ∧
      IsFlip T e y.1 x.1 i := by
  obtain ⟨v, hvnn, heq, halt, hsum⟩ := exists_lensValues hinj he hne hk hchoice hμ hf hW hnn
  rw [hμ1] at hsum
  have hpnn : ∀ i, 0 ≤ pairValue v i := fun i => add_nonneg (hvnn _) (hvnn _)
  obtain ⟨i, hi⟩ : ∃ i, pairValue v i ≠ 0 := by
    by_contra! h0
    simp [h0] at hsum
  have hothers : ∀ j, j ≠ i → pairValue v j = 0 := fun j hj => by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      fun k _ _ => hpnn k
    rw [Finset.sum_pair hj.symm, ← hsum] at this
    have := hpnn i
    have := hpnn j
    omega
  have hone : pairValue v i = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hj => hothers j hj)
      fun hne => absurd (Finset.mem_univ i) hne] at hsum
    exact hsum.symm
  obtain ⟨s, hs⟩ : ∃ s, v = Pi.single (i, s) 1 := by
    refine ⟨decide (v (i, true) = 1), funext fun ⟨j, r⟩ => ?_⟩
    by_cases hj : j = i
    · subst hj
      have := hvnn (j, true)
      have := hvnn (j, false)
      simp only [pairValue] at hone
      by_cases h1 : v (j, true) = 1 <;> cases r <;> simp [h1] <;> omega
    · have hz := hothers j hj
      have := hvnn (j, true)
      have := hvnn (j, false)
      simp only [pairValue] at hz
      rw [Pi.single_eq_of_ne fun he => hj (congrArg Prod.fst he)]
      cases r <;> omega
  refine ⟨i, s, hs ▸ heq, fun c => ?_⟩
  by_cases hc : c ∈ range e
  · obtain ⟨⟨j, r⟩, rfl⟩ := hc
    simp only [hinj.eq_iff, Prod.mk.injEq]
    have h' := halt (e (j, r))
    rw [(quarterValue_sums he v (j, r)).1] at h'
    by_cases hj : j = i
    · subst hj
      rw [hone] at h'
      cases r <;> simp at h' ⊢ <;> omega
    · rw [hothers j hj, mul_zero] at h'
      simp only [hj, false_and, if_false, add_zero]
      omega
  · have h' := halt c
    simp only [RegionTable.quarterValue, hne c hc, Option.elim_none, sub_self,
      add_zero] at h'
    rw [if_neg fun he => hc ⟨_, he.symm⟩, if_neg fun he => hc ⟨_, he.symm⟩]
    omega

end Domains

variable {D : PointedDiagram} {W : Set D.Surface} {ι C : Type*} [Fintype ι]

open scoped Classical in
/-- What is used of the discs of a table of lenses: one basepoint, the marked points see one
value, finitely many discs of non-zero weight, all of them non-negative, and each lens from a
tuple to its flip is counted oddly. -/
structure IsLensPair (T : RegionTable (range ∘ D.lower) (range ∘ D.upper) W (ι × Bool) C)
    (e : ι × Bool → C) {Λ : Type*} [CommRing Λ] {l : ℕ} (u : Fin l → Λ) (w : Fin l → D.Surface)
    (i₀ : Fin l) (J : ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q) : Prop where
  /-- The bands are distinct. -/
  injective : Injective e
  /-- The quarters at the crossings of the bands. -/
  quarter : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1)
  /-- The other crossings see no lens. -/
  quarter_other : ∀ c ∉ range e, ∀ j, T.quarter c j = none
  /-- One basepoint. -/
  k_eq : D.k = 1
  /-- Every generator takes one crossing in every band. -/
  choice : ∀ x : D.Generator, IsBandChoice T e x.1
  /-- A domain has one value at the marked points. -/
  flat : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → ∀ p ∈ W, f p = f (w i₀)
  /-- The first point is a marked point. -/
  base_mem : w i₀ ∈ W
  /-- The points are off the curves. -/
  off : ∀ k, w k ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)
  /-- The first value is the one at the basepoint and nilpotent. -/
  nilpotent : IsNilpotent (u i₀)
  /-- The others are one. -/
  value_one : ∀ k, k ≠ i₀ → u k = 1
  /-- Finitely many discs have a non-zero weight. -/
  finite : ∀ x y, (support (discWeight u D.lower D.upper w J (x := x) (y := y))).Finite
  /-- The discs are non-negative. -/
  nonneg : ∀ (x y : D.Generator) (t : Disc D.lower D.upper J x y) f,
    IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 f →
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p
  /-- The lenses are counted oddly. -/
  odd : ∀ (y x : D.Generator) i s, IsFlip T e y.1 x.1 i →
    Odd (Nat.card {t : Disc D.lower D.upper J y x //
      IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single (i, s) 1))})

variable {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) W (ι × Bool) C} {e : ι × Bool → C}
  {Λ : Type*} [CommRing Λ] {l : ℕ} {u : Fin l → Λ} {w : Fin l → D.Surface} {i₀ : Fin l}
  {J : ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}

namespace IsLensPair

omit [Fintype ι] in
/-- The weights are the powers of the value at the basepoint. -/
theorem weight_eq (h : IsLensPair T e u w i₀ J) (x : Fin l →₀ ℕ) :
    weight u x = u i₀ ^ x i₀ :=
  Finset.prod_eq_single i₀ (fun k _ hk => by rw [h.value_one k hk, one_pow])
    fun hne => absurd (Finset.mem_univ i₀) hne

open scoped Classical in
/-- **A disc without the basepoint is one lens**, to the flip in its band. -/
theorem exists_lens (h : IsLensPair T e u w i₀ J) {y x : D.Generator}
    (t : Disc D.lower D.upper J y x) (ht : exponent D.lower D.upper w t.1.1 i₀ = 0) :
    ∃ i s, IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single (i, s) 1)) ∧
      IsFlip T e y.1 x.1 i := by
  obtain ⟨f, hf⟩ := exists_isDomain t.1.1
  have hnn := h.nonneg y x t f hf
  have hf0 : f (w i₀) = 0 := by
    have he := exponent_apply (α := D.lower) (β := D.upper) (w := w) h.off
      ((hf _ (h.off i₀) _).2 rfl)
    rw [ht] at he
    have := hnn _ (h.off i₀)
    omega
  obtain ⟨i, s, heq, hflip⟩ := exists_single_of_index_one h.injective h.quarter h.quarter_other
    h.k_eq h.choice t.1.2 hf (fun p hp => (h.flat y x _ f hf p hp).trans hf0) hnn rfl
  exact ⟨i, s, fun p hp n => heq hp ▸ hf p hp n, hflip⟩

open scoped Classical in
/-- **A sum over the discs**, of a function of their exponents that vanishes beyond the lenses, is
the sum of its values on the lenses to the flips. -/
theorem map_finsum_discs (h : IsLensPair T e u w i₀ J) [Algebra (ZMod 2) Λ] {R : Type*}
    [CommRing R] (π : Λ →+* R) (g : (Fin l →₀ ℕ) → Λ) (y x : D.Generator)
    (hfin : (support fun t : Disc D.lower D.upper J y x =>
      g (exponent D.lower D.upper w t.1.1)).Finite)
    (hg : ∀ t : Disc D.lower D.upper J y x, exponent D.lower D.upper w t.1.1 i₀ ≠ 0 →
      π (g (exponent D.lower D.upper w t.1.1)) = 0) :
    π (∑ᶠ t : Disc D.lower D.upper J y x, g (exponent D.lower D.upper w t.1.1)) =
      ∑ i, if IsFlip T e y.1 x.1 i then ∑ s, π (g (lensExponent T w (i, s))) else 0 := by
  set E := fun t : Disc D.lower D.upper J y x => exponent D.lower D.upper w t.1.1
  set P := fun (n : ι × Bool) (t : Disc D.lower D.upper J y x) =>
    IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single n 1)) ∧
      IsFlip T e y.1 x.1 n.1
  -- the image of a summand
  have hval : ∀ t, π (g (E t)) = ∑ n, if P n t then π (g (lensExponent T w n)) else 0 := fun t => by
    by_cases h0 : E t i₀ = 0
    swap
    · rw [hg t h0]
      refine (Finset.sum_eq_zero fun n _ => if_neg fun hn => h0 ?_).symm
      rw [show E t = exponent D.lower D.upper w t.1.1 from rfl,
        exponent_apply h.off ((hn.1 _ (h.off i₀) _).2 rfl),
        T.spread_eq_zero _ h.base_mem (mem_connectedComponentIn (h.off i₀))]
      rfl
    obtain ⟨i, s, hdom, hflip⟩ := h.exists_lens t h0
    have huniq : ∀ n, P n t → n = (i, s) := fun n hn => by
      obtain ⟨p, hp⟩ := T.region_nonempty n
      have hpo := RegionTable.mem_offCurves (T.region_mem n) hp
      have h1 := (hn.1 p hpo _).2 rfl
      rw [hdom p hpo, T.spread_apply _ hp, T.spread_apply _ hp, Pi.single_eq_same] at h1
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at h1
      exact one_ne_zero h1
    rw [Finset.sum_eq_single (i, s) (fun n _ hn => if_neg fun hP => hn (huniq n hP))
      fun hne => absurd (Finset.mem_univ _) hne, if_pos ⟨hdom, hflip⟩]
    refine congrArg (π ∘ g) (Finsupp.ext fun k => ?_)
    rw [show E t = exponent D.lower D.upper w t.1.1 from rfl,
      exponent_apply h.off ((hdom _ (h.off k) _).2 rfl), lensExponent_apply, RegionTable.spread]
    split_ifs with hk hk' hk'
    · rw [T.region_eq hk.choose_spec hk', Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne fun he => hk' (by rw [← he]; exact hk.choose_spec)]
      rfl
    · exact absurd ⟨_, hk'⟩ hk
    · rfl
  rw [show π (∑ᶠ t, g (E t)) = ∑ᶠ t, π (g (E t)) from π.toAddMonoidHom.map_finsum hfin,
    finsum_congr hval]
  have hsub : ∀ n, (support fun t => if P n t then π (g (lensExponent T w n)) else 0) ⊆
      {t | P n t} := fun n t ht => by
    by_contra hP
    exact ht (if_neg hP)
  have hcard : ∀ n, {t | P n t}.Finite ∧
      ({t | P n t}.ncard : ZMod 2) = if IsFlip T e y.1 x.1 n.1 then 1 else 0 := fun n => by
    by_cases hn : IsFlip T e y.1 x.1 n.1
    · have hset : {t : Disc D.lower D.upper J y x | P n t} = {t |
          IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single n 1))} :=
        Set.ext fun t => ⟨fun ht => ht.1, fun ht => ⟨ht, hn⟩⟩
      have hodd := h.odd y x n.1 n.2 hn
      rw [hset, if_pos hn]
      refine ⟨Set.finite_of_ncard_ne_zero ?_, ZMod.natCast_eq_one_iff_odd.2 ?_⟩
      · rw [← Nat.card_coe_set_eq]; exact hodd.pos.ne'
      · rw [← Nat.card_coe_set_eq]; exact hodd
    · have hset : {t : Disc D.lower D.upper J y x | P n t} = ∅ :=
        eq_empty_of_forall_notMem fun t ht => hn ht.2
      simp [hset, hn]
  rw [finsum_sum_comm _ _ fun n _ => (hcard n).1.subset (hsub n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ s, (∑ᶠ t, if P (i, s) t then π (g (lensExponent T w (i, s))) else 0) =
      if IsFlip T e y.1 x.1 i then π (g (lensExponent T w (i, s))) else 0 := fun s => by
    obtain ⟨hf', hc⟩ := hcard (i, s)
    rw [finsum_eq_sum_of_support_subset _ (s := hf'.toFinset) (by simpa using hsub (i, s)),
      Finset.sum_congr rfl fun t ht => if_pos (show P (i, s) t from hf'.mem_toFinset.1 ht),
      Finset.sum_const, ← ncard_eq_toFinset_card _ hf', nsmul_eq_mul,
      ← map_natCast (π.comp (algebraMap (ZMod 2) Λ)), hc]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun s _ => key s]
  split_ifs with hi <;> simp

open scoped Classical in
/-- **A loop operator modulo the value at the basepoint.** -/
theorem dvd_loopOperator_sub (h : IsLensPair T e u w i₀ J) [Algebra (ZMod 2) Λ] (a : Fin l → Λ)
    (y x : D.Generator) :
    u i₀ ∣ loopOperator u D.lower D.upper w J a y x -
      ∑ i, if IsFlip T e y.1 x.1 i then ∑ s, lensValue T w a (i, s) else 0 := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  set π := Ideal.Quotient.mk (Ideal.span {u i₀}) with hπ
  have hfin : (support fun t : Disc D.lower D.upper J y x =>
      derivedWeight u a (exponent D.lower D.upper w t.1.1)).Finite :=
    (h.finite y x).subset fun t ht h0 => ht (by
      simp only [derivedWeight]
      rw [show weight u (exponent D.lower D.upper w t.1.1) = 0 from h0, zero_mul])
  rw [loopOperator, Matrix.of_apply, h.map_finsum_discs π (derivedWeight u a) y x hfin fun t h0 => by
    rw [derivedWeight, h.weight_eq, map_mul, map_pow, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton_self _), zero_pow h0, zero_mul], map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => congrArg π ?_
    rw [derivedWeight, h.weight_eq, lensExponent_apply, if_neg fun hm =>
      Set.disjoint_left.1 (T.disjoint_marked (i, s)) hm h.base_mem, pow_zero, one_mul, lensValue]
    exact Finset.sum_congr rfl fun k _ => by rw [lensExponent_apply]; split_ifs <;> simp
  · rw [map_zero]

open scoped Classical in
/-- **A tuple of upper crossings is a cycle** in every multiplicity. -/
theorem discSum_eq_zero (h : IsLensPair T e u w i₀ J) [Algebra (ZMod 2) Λ] {top : D.Generator}
    (h0 : lowerCount T e top.1 = 0) (y : D.Generator) :
    discSum u D.lower D.upper w J top y = 0 := by
  have hbase : ∀ t : Disc D.lower D.upper J top y, exponent D.lower D.upper w t.1.1 i₀ = 0 :=
    fun t => by
    obtain ⟨f, hf⟩ := exists_isDomain t.1.1
    have hn := h.nonneg top y t f hf _ (h.off i₀)
    have hμ := maslovIndex_eq_lowerCount h.injective h.quarter h.quarter_other h.k_eq
      (h.choice top) (h.choice y) t.1.2 hf (h.flat top y _ f hf)
    rw [exponent_apply h.off ((hf _ (h.off i₀) _).2 rfl)]
    omega
  refine (h.map_finsum_discs (RingHom.id Λ) (weight u) top y (h.finite top y)
    fun t hne => absurd (hbase t) hne).trans (Finset.sum_eq_zero fun i _ => ?_)
  split_ifs
  · have h2 : ∀ z : Λ, z + z = 0 := fun z => ZModModule.add_self z
    simp only [RingHom.id_apply, h.weight_eq, lensExponent_apply, Fintype.sum_bool,
      if_neg fun hm => Set.disjoint_left.1 (T.disjoint_marked _) hm h.base_mem, pow_zero]
    exact h2 1
  · rfl

open scoped Classical in
/-- **A loop that tells the lenses of its band apart flips that band** modulo the value at the
basepoint. -/
theorem dvd_loopOperator_sub_flip (h : IsLensPair T e u w i₀ J) [Algebra (ZMod 2) Λ]
    {a : ι → Fin l → Λ} (ha : ∀ i j, ∑ s, lensValue T w (a i) (j, s) = if j = i then 1 else 0)
    (i : ι) (y x : D.Generator) :
    u i₀ ∣ loopOperator u D.lower D.upper w J (a i) y x - if IsFlip T e y.1 x.1 i then 1 else 0 := by
  have key := h.dvd_loopOperator_sub (a i) y x
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ha i j, if_neg hj, ite_self])
    fun hne => absurd (Finset.mem_univ i) hne, ha i i, if_pos rfl] at key
  exact key

open scoped Classical in
/-- **The top generates its sector** when the classes do not leave it, every lower crossing there
can be flipped up within it and the `i`-th loop tells the two lenses of its band apart. -/
theorem generates (h : IsLensPair T e u w i₀ J) [Algebra (ZMod 2) Λ]
    [Fintype (Gen D.lower D.upper)] [DecidableEq (Gen D.lower D.upper)] {a : ι → Fin l → Λ}
    (ha : ∀ i j, ∑ s, lensValue T w (a i) (j, s) = if j = i then 1 else 0) {X : Set D.Generator}
    (hclosed : ∀ x ∈ X, ∀ y : D.Generator,
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) → y ∈ X)
    {top : D.Generator} (htop : top ∈ X) (hmin : ∀ x ∈ X, lowerCount T e x.1 = 0 → x = top)
    (hgen : ∀ x ∈ X, ∀ i,
      (SymmetricProductSpace.points x.1).count (T.crossing (e (i, false)) : D.Surface) ≠ 0 →
        ∃ y ∈ X, IsFlip T e y.1 x.1 i) :
    Surgery.Plus.Generates (fun i => loopOperator u D.lower D.upper w J (a i)) {top} X := by
  refine Surgery.Plus.generates_of_flips h.nilpotent (fun x => lowerCount T e x.1) htop
    (fun i x hx y hy => ?_) (fun i y _ x hle => ?_) fun x hx hne => ?_
  · have : IsEmpty (Disc D.lower D.upper J x y) := ⟨fun t => hy (hclosed x hx y ⟨t.1.1⟩)⟩
    exact finsum_of_isEmpty _
  · have := h.dvd_loopOperator_sub_flip ha i y x
    rwa [if_neg fun hf => by have := hf.lowerCount_eq h.injective; omega, sub_zero] at this
  · obtain ⟨i, hi⟩ : ∃ i, (SymmetricProductSpace.points x.1).count
        (T.crossing (e (i, false)) : D.Surface) ≠ 0 := by
      by_contra! h0
      exact hne (hmin x hx (Finset.sum_eq_zero fun i _ => h0 i))
    obtain ⟨y, hy, hflip⟩ := hgen x hx i hi
    refine ⟨i, y, hy, hflip.lowerCount_eq h.injective, fun x' => ?_⟩
    have he : IsFlip T e y.1 x'.1 i ↔ x' = x := ⟨fun hf => Subtype.ext
      (eq_of_points_eq (hf.points_eq hflip (h.choice x').1 (h.choice x).1)), fun e => e ▸ hflip⟩
    simpa only [he] using h.dvd_loopOperator_sub_flip ha i y x'

open scoped Classical in
/-- **A vector that is one at the top generates** when the top is the only tuple of upper
crossings, every lower crossing can be flipped up and the loops tell their lenses apart. -/
theorem eq_top_of_dvd (h : IsLensPair T e u w i₀ J) [Algebra (ZMod 2) Λ]
    [Fintype (Gen D.lower D.upper)] [DecidableEq (Gen D.lower D.upper)] {a : ι → Fin l → Λ}
    (ha : ∀ i j, ∑ s, lensValue T w (a i) (j, s) = if j = i then 1 else 0) {top : D.Generator}
    (htop : lowerCount T e top.1 = 0) (hmin : ∀ x : D.Generator, lowerCount T e x.1 = 0 → x = top)
    (hgen : ∀ (x : D.Generator) i,
      (SymmetricProductSpace.points x.1).count (T.crossing (e (i, false)) : D.Surface) ≠ 0 →
        ∃ y : D.Generator, IsFlip T e y.1 x.1 i)
    {p : Submodule Λ (Gen D.lower D.upper → Λ)} {v : Gen D.lower D.upper → Λ} (hv : v ∈ p)
    (hlead : u i₀ ∣ v top - 1)
    (hinv : ∀ i, ∀ z ∈ p, z ᵥ* loopOperator u D.lower D.upper w J (a i) ∈ p) : p = ⊤ := by
  refine Surgery.Plus.eq_top_of_flips_of_dvd h.nilpotent (fun x => lowerCount T e x.1) htop hmin
    (fun i y x hle => ?_) (fun x hx => ?_) hv hlead hinv
  · have := h.dvd_loopOperator_sub_flip ha i y x
    rwa [if_neg fun hf => by have := hf.lowerCount_eq h.injective; omega, sub_zero] at this
  · obtain ⟨i, hi⟩ : ∃ i, (SymmetricProductSpace.points x.1).count
        (T.crossing (e (i, false)) : D.Surface) ≠ 0 := by
      by_contra! h0
      exact hx (hmin x (Finset.sum_eq_zero fun i _ => h0 i))
    obtain ⟨y, hflip⟩ := hgen x i hi
    refine ⟨i, y, hflip.lowerCount_eq h.injective, fun x' => ?_⟩
    have he : IsFlip T e y.1 x'.1 i ↔ x' = x := ⟨fun hf => Subtype.ext
      (eq_of_points_eq (hf.points_eq hflip (h.choice x').1 (h.choice x).1)), fun e => e ▸ hflip⟩
    simpa only [he] using h.dvd_loopOperator_sub_flip ha i y x'

end IsLensPair

end FloerAnalysis.Isotopy.LensTable
