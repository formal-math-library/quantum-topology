import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.GoodPositive
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.States
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Face

/-!
# Peeling on the `A`-space

A good function of non-negative hole degree has a multiple in the span of the functions of the
curves of that degree as soon as every such function has, in some chart, a strict extreme
monomial, and any point of the `X`-space without negative hole sum has, with any two points of
the `A`-space, a chart in which it is stable. One step of the peeling keeps the Newton polytope
in the first chart and removes one of its lattice points, so the peeling stops.

## Main definitions

* `ConjectureProofs.FGDuality.SpanA.StrictStates`: the states of a point lower a weight or do
  not move the exponent.
* `ConjectureProofs.FGDuality.SpanA.IsPeelable`: a function has a strict extreme monomial.
* `ConjectureProofs.FGDuality.SpanA.HasCommonStableCharts`: the stable charts that are used.

## Main results

* `ConjectureProofs.FGDuality.SpanA.exists_peel`: one step of the peeling.
* `ConjectureProofs.FGDuality.SpanA.exists_zsmul_mem_span`: a multiple lies in the span.
-/

namespace ConjectureProofs.FGDuality.SpanA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IXStates

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- Every generator of the states of the point with coordinates `m` lowers the weight at `v` or
does not move the exponent. -/
def StrictStates (v m : E → ℤ) : Prop :=
  ∀ n ∈ stateGens (XTropicalPoint.ofCoord m : XTropicalPoint Γ),
    pairing v (stateShift Γ n) < 0 ∨ stateShift Γ n = 0

/-- In some chart the function has a single monomial of largest weight at some `v`, and the
states of the point with the coordinates of its exponent are strict at `v`. -/
def IsPeelable (f : FractionRing (MvPolynomial E ℤ)) : Prop :=
  ∃ (w : List E) (v m : E → ℤ) (P : LPoly E), evalLP (aAtlas Γ w) P = f ∧ IsUniqueTop v P m ∧
    StrictStates (flips Γ w) v m

/-- A point of the `X`-space without negative hole sum and two points of the `A`-space have a
common chart in which both pairs satisfy the segment criterion. -/
def HasCommonStableCharts : Prop :=
  ∀ x v t : E → ℤ, (∀ p, 0 ≤ (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p) →
    ∃ u : List E,
      RightLeftNonpos (flips Γ u) (tropXChart Γ x u) (shear (flips Γ u) (tropAChart Γ v u)) ∧
      RightLeftNonpos (flips Γ u) (tropXChart Γ x u) (shear (flips Γ u) (tropAChart Γ t u))

/-- The functions of the curves of the points of hole degree `D`. -/
noncomputable def curveSpan (D : Γ.Hole → ℤ) : Submodule ℤ (FractionRing (MvPolynomial E ℤ)) :=
  Submodule.span ℤ ((fun l : XTropicalPoint Γ => l.curveValue coord) '' {l | l.holeSum = D})

section Charts

omit [Fintype E] in
/-- Every coordinate vector of a chart is the image of one of the first chart. -/
theorem exists_tropAChart_eq (w : List E) (v : E → ℤ) : ∃ v₀, tropAChart Γ v₀ w = v := by
  induction w generalizing Γ with
  | nil => exact ⟨v, rfl⟩
  | cons k w ih =>
    obtain ⟨u, rfl⟩ := ih (Γ.flip k)
    refine ⟨tropAFlip (Γ.flip k) k u, ?_⟩
    have h := tropAFlip_tropAFlip (Γ.flip k) k u
    rw [(sameUpToEnds_flip_flip Γ k).tropAFlip_eq k] at h
    show tropAChart (Γ.flip k) (tropAFlip Γ k _) w = _
    rw [h]

omit [Fintype E] in
/-- Every coordinate vector of a chart of the `X`-space is the image of one of the first
chart. -/
theorem exists_tropXChart_eq (w : List E) (m : E → ℤ) : ∃ x, tropXChart Γ x w = m := by
  induction w generalizing Γ with
  | nil => exact ⟨m, rfl⟩
  | cons k w ih =>
    obtain ⟨u, rfl⟩ := ih (Γ.flip k)
    refine ⟨tropXFlip (Γ.flip k) k u, ?_⟩
    have h := tropXFlip_tropXFlip (Γ.flip k) k u
    rw [(sameUpToEnds_flip_flip Γ k).tropXFlip_eq k] at h
    show tropXChart (Γ.flip k) (tropXFlip Γ k _) w = _
    rw [h]

variable {Γ}

/-- The exponents of a homogeneous function in every chart have its degree. -/
theorem chartDegree_eq_of_mem_support {D : Γ.Hole → ℤ} {f : FractionRing (MvPolynomial E ℤ)}
    (hD : IsHomogeneous Γ D f)
    {w : List E} {P : LPoly E} (hP : evalLP (aAtlas Γ w) P = f) {m : E → ℤ}
    (hm : m ∈ P.coeff.support) : chartDegree Γ w m = D := by
  classical
  by_contra hne
  set S := P.coeff.support.filter (fun m => chartDegree Γ w m ≠ D)
  have h0 : evalLP (aAtlas Γ w) (∑ i ∈ S, AddMonoidAlgebra.single i (P.coeff i)) = 0 := by
    rw [evalLP_sum_single]
    exact sum_filter_degree_ne_eq_zero Γ w P D (hP ▸ hD)
  have hS := evalLP_injective (algebraicIndependent_aAtlas Γ w)
    (h0.trans (evalLP_zero _).symm)
  have hc := congrArg (fun R : LPoly E => R.coeff m) hS
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.zero_apply, Finsupp.single_apply,
    Finset.sum_ite_eq'] at hc
  rw [if_pos (Finset.mem_filter.2 ⟨hm, hne⟩)] at hc
  exact Finsupp.mem_support_iff.1 hm hc

/-- The coordinates of a point in a chart have its degree. -/
theorem chartDegree_tropXChart (x : E → ℤ) (w : List E) :
    chartDegree Γ w (tropXChart Γ x w) = (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum := by
  funext p
  exact IXFlip.holeSum_chart Γ x w p

variable (Γ)

/-- The hole sums of a point in a chart are not negative when those in the first chart are not. -/
theorem holeSum_tropXChart_nonneg {x : E → ℤ}
    (hx : ∀ p, 0 ≤ (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p) (w : List E)
    (q : (flips Γ w).Hole) :
    0 ≤ (XTropicalPoint.ofCoord (tropXChart Γ x w) : XTropicalPoint (flips Γ w)).holeSum q := by
  obtain ⟨p, rfl⟩ := (flipsHole Γ w).surjective q
  rw [IXFlip.holeSum_chart]
  exact hx p

/-- The polynomial of the function of the curves of a point in any chart. -/
theorem evalLP_ixPoly_chart {x : E → ℤ}
    (hx : ∀ p, 0 ≤ (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p) (w : List E) :
    evalLP (aAtlas Γ w) (ixPoly (XTropicalPoint.ofCoord (tropXChart Γ x w) :
      XTropicalPoint (flips Γ w))) =
      (XTropicalPoint.ofCoord x : XTropicalPoint Γ).curveValue coord := by
  rw [evalLP_ixPoly _ _ (holeSum_tropXChart_nonneg Γ hx w) (aAtlas_ne_zero Γ w)]
  exact IXFlip.curveValue_chart Γ x (fun e => .coord e) w

/-- The function of the curves of a point without negative hole sum is a good Laurent
polynomial. -/
theorem curveValue_mem_goodLaurent {x : E → ℤ}
    (hx : ∀ p, 0 ≤ (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p) :
    (XTropicalPoint.ofCoord x : XTropicalPoint Γ).curveValue coord ∈ goodLaurent (aAtlas Γ) :=
  (mem_goodLaurent_aAtlas_iff Γ).2 fun w => ⟨_, evalLP_ixPoly_chart Γ hx w⟩

end Charts

section Top

variable {Γ} {v m : E → ℤ}

/-- Strictness extends from the generators to all states. -/
theorem StrictStates.of_mem (h : StrictStates Γ v m) {n : E → ℕ}
    (hn : n ∈ states (XTropicalPoint.ofCoord m : XTropicalPoint Γ)) :
    pairing v (stateShift Γ n) < 0 ∨ stateShift Γ n = 0 := by
  induction hn using AddSubmonoid.closure_induction with
  | mem x hx => exact h x hx
  | zero => right; simp [stateShift]
  | add a b _ _ ha hb =>
    have hab : stateShift Γ (a + b) = stateShift Γ a + stateShift Γ b := by
      simp [stateShift, add_smul, Finset.sum_add_distrib]
    rw [hab, pairing_add_right]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left; omega
    · left; rw [hb, pairing_zero_right]; omega
    · left; rw [ha, pairing_zero_right]; omega
    · right; rw [ha, hb, add_zero]

/-- With strict states the coordinate monomial is the only one of largest weight. -/
theorem StrictStates.isUniqueTop (h : StrictStates Γ v m) :
    IsUniqueTop v (ixPoly (XTropicalPoint.ofCoord m : XTropicalPoint Γ)) m := by
  refine ⟨?_, fun n hn hne => ?_⟩
  · have : 1 ≤ (ixPoly (XTropicalPoint.ofCoord m : XTropicalPoint Γ)).coeff m :=
      one_le_coeff_ixPoly _
    omega
  · obtain ⟨c, hc, rfl⟩ := exists_state_of_mem_support _ hn
    rcases h.of_mem hc with h' | h'
    · rw [pairing_add_right]
      show pairing v m + _ < _
      omega
    · exact absurd (by rw [h', add_zero]; rfl) hne

end Top

section Polytope

/-- The lattice points of the Newton polytope of `P`: the exponents whose weight at every point
is at most every bound of the weights of `P`. -/
def polytope (P : LPoly E) : Set (E → ℤ) :=
  {m | ∀ (t : E → ℤ) (s : ℤ), (∀ n ∈ P.coeff.support, pairing t n ≤ s) → pairing t m ≤ s}

omit [DecidableEq E] in
/-- An exponent of `P` lies in its polytope. -/
theorem mem_polytope_of_mem_support {P : LPoly E} {m : E → ℤ} (hm : m ∈ P.coeff.support) :
    m ∈ polytope P := fun _ _ h => h m hm

omit [DecidableEq E] in
/-- The polytope has finitely many lattice points. -/
theorem polytope_finite (P : LPoly E) : (polytope P).Finite := by
  classical
  set B : E → ℤ := fun e => ∑ n ∈ P.coeff.support, |n e|
  refine (Set.Finite.pi' fun e => Set.finite_Icc (-B e) (B e)).subset fun m hm e => ?_
  have hB : ∀ n ∈ P.coeff.support, |n e| ≤ B e := fun n hn =>
    Finset.single_le_sum (f := fun n : E → ℤ => |n e|) (fun n _ => abs_nonneg _) hn
  have h1 := hm (Pi.single e 1) (B e) fun n hn => by
    simp only [pairing, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact (le_abs_self _).trans (hB n hn)
  have h2 := hm (Pi.single e (-1)) (B e) fun n hn => by
    simp only [pairing, Pi.single_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact (neg_le_abs _).trans (hB n hn)
  simp only [pairing, Pi.single_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h1 h2
  exact ⟨by omega, h1⟩

omit [Fintype E] [DecidableEq E] in
/-- The exponents of a combination are exponents of one of the two polynomials. -/
theorem mem_support_smul_sub {a b : ℤ} {P Q : LPoly E} {n : E → ℤ}
    (hn : n ∈ (a • P - b • Q).coeff.support) :
    n ∈ P.coeff.support ∨ n ∈ Q.coeff.support := by
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
    Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hn ⊢
  by_contra h
  push Not at h
  rw [h.1, h.2] at hn
  simp at hn

end Polytope

/-- The value of an integer combination of two polynomials. -/
theorem evalLP_smul_sub (w : List E) (a b : ℤ) (P Q : LPoly E) :
    evalLP (aAtlas Γ w) (a • P - b • Q) =
      a • evalLP (aAtlas Γ w) P - b • evalLP (aAtlas Γ w) Q := by
  simp only [← evalHom_apply _ (aAtlas_ne_zero Γ w), map_sub, map_zsmul]

variable {Γ}

/-- **One step of the peeling.** A peelable good function `f` and the function of the curves of
a point `x` of its degree have a combination with a smaller polytope in the first chart. -/
theorem exists_peel (hST : HasCommonStableCharts Γ) {D : Γ.Hole → ℤ} (hD : ∀ p, 0 ≤ D p)
    {f : FractionRing (MvPolynomial E ℤ)} (hf : f ∈ goodLaurent (aAtlas Γ))
    (hfD : IsHomogeneous Γ D f)
    (hpeel : IsPeelable Γ f) {P₀ : LPoly E} (hP₀ : evalLP (aAtlas Γ []) P₀ = f) :
    ∃ (x : E → ℤ) (κ c : ℤ) (R₀ : LPoly E), 0 < κ ∧
      (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum = D ∧
      evalLP (aAtlas Γ []) R₀ =
        κ • f - c • (XTropicalPoint.ofCoord x : XTropicalPoint Γ).curveValue coord ∧
      polytope R₀ ⊂ polytope P₀ := by
  obtain ⟨w, v, m, P, hP, htop, hstrict⟩ := hpeel
  obtain ⟨x, rfl⟩ := exists_tropXChart_eq Γ w m
  obtain ⟨v₀, rfl⟩ := exists_tropAChart_eq Γ w v
  have hxD : (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum = D := by
    rw [← chartDegree_tropXChart x w]
    exact chartDegree_eq_of_mem_support hfD hP (Finsupp.mem_support_iff.2 htop.1)
  have hx : ∀ p, 0 ≤ (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p := fun p => by
    rw [hxD]; exact hD p
  set g := (XTropicalPoint.ofCoord x : XTropicalPoint Γ).curveValue
    (coord : E → FractionRing (MvPolynomial E ℤ)) with hg
  have hgood : g ∈ goodLaurent (aAtlas Γ) := curveValue_mem_goodLaurent Γ hx
  set μ := tropXChart Γ x w
  set ν := tropAChart Γ v₀ w
  set Q : List E → LPoly E := fun u =>
    ixPoly (XTropicalPoint.ofCoord (tropXChart Γ x u) : XTropicalPoint (flips Γ u))
  have hQ : ∀ u, evalLP (aAtlas Γ u) (Q u) = g := evalLP_ixPoly_chart Γ hx
  have hQtop : IsUniqueTop ν (Q w) μ := hstrict.isUniqueTop
  set κ := (Q w).coeff μ
  set c := P.coeff μ
  set T := pairing ν μ
  have hκ : 0 < κ := by
    have : 1 ≤ κ := one_le_coeff_ixPoly _
    omega
  set r := κ • f - c • g with hr
  have hrgood : r ∈ goodLaurent (aAtlas Γ) :=
    sub_mem (zsmul_mem hf κ) (zsmul_mem hgood c)
  set R₀ := κ • P₀ - c • Q []
  have hR₀ : evalLP (aAtlas Γ []) R₀ = r := by rw [evalLP_smul_sub, hP₀, hQ]
  have hRw : ∀ n ∈ (κ • P - c • Q w).coeff.support, pairing ν n ≤ T - 1 := by
    intro n hn
    rcases eq_or_ne n μ with rfl | hne
    · simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
        Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hn
      exact absurd (by show κ * c - c * κ = 0; ring) hn
    · rcases mem_support_smul_sub hn with h | h
      · have := htop.2 n h hne; omega
      · have := hQtop.2 n h hne; omega
  have hR₀v : ∀ n ∈ R₀.coeff.support, pairing v₀ n ≤ T - 1 :=
    (forall_pairing_le_aAtlas Γ (w := []) (u := w) hrgood hR₀
      (Q := κ • P - c • Q w) (by rw [List.nil_append, evalLP_smul_sub, hP, hQ])).2 hRw
  have hbox : ∀ (t : E → ℤ) (s : ℤ), (∀ n ∈ P₀.coeff.support, pairing t n ≤ s) →
      ∀ n ∈ (Q []).coeff.support, pairing t n ≤ s := by
    intro t s hs
    obtain ⟨u, huv, hut⟩ := hST x v₀ t hx
    obtain ⟨Pu, hPu⟩ := exists_evalLP_aAtlas Γ hf u
    have hTu : pairing (tropAChart Γ v₀ u) (tropXChart Γ x u) = T := by
      have h1 := isTopWeight_ixPoly
        (XTropicalPoint.ofCoord (tropXChart Γ x u) : XTropicalPoint (flips Γ u)) huv
      have h2 := (isTopWeight_aAtlas Γ (w := []) (u := u) (v := v₀) hgood (hQ [])
        (Q := Q u) (hQ u)).2 h1
      have h3 := (isTopWeight_aAtlas Γ (w := []) (u := w) (v := v₀) hgood (hQ [])
        (Q := Q w) (hQ w)).2 hQtop.isTopWeight
      exact h2.unique h3
    have hmem : tropXChart Γ x u ∈ Pu.coeff.support := by
      have hR := (forall_pairing_le_aAtlas Γ (w := []) (u := u) hrgood hR₀
        (Q := κ • Pu - c • Q u) (by rw [List.nil_append, evalLP_smul_sub, hPu, hQ])).1 hR₀v
      by_contra hnot
      rw [Finsupp.notMem_support_iff] at hnot
      have h1 : 1 ≤ (Q u).coeff (tropXChart Γ x u) := one_le_coeff_ixPoly _
      have hc0 : c ≠ 0 := htop.1
      have hin : tropXChart Γ x u ∈ (κ • Pu - c • Q u).coeff.support := by
        simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub,
          AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hnot,
          mul_zero, zero_sub, neg_ne_zero]
        exact mul_ne_zero hc0 (by omega)
      have h2 : pairing (tropAChart Γ v₀ u) (tropXChart Γ x u) ≤ T - 1 := hR _ hin
      omega
    have hPt : pairing (tropAChart Γ t u) (tropXChart Γ x u) ≤ s :=
      (forall_pairing_le_aAtlas Γ (w := []) (u := u) hf hP₀ (Q := Pu) hPu).1 hs _ hmem
    exact (forall_pairing_le_aAtlas Γ (w := []) (u := u) hgood (hQ []) (Q := Q u) (hQ u)).2
      fun n hn => (IXStates.pairing_le _ hut hn).trans hPt
  refine ⟨x, κ, c, R₀, hκ, hxD, hR₀, ?_, fun hle => ?_⟩
  · intro n hn t s hs
    refine hn t s fun k hk => ?_
    rcases mem_support_smul_sub hk with h | h
    exacts [hs k h, hbox t s hs k h]
  · obtain ⟨n, hn, hnv⟩ : ∃ n ∈ P₀.coeff.support, T ≤ pairing v₀ n := by
      by_contra hlt
      push Not at hlt
      have : pairing ν μ ≤ T - 1 := (forall_pairing_le_aAtlas Γ (w := []) (u := w) (v := v₀)
        (t := T - 1) hf hP₀ (Q := P) hP).1 (fun k hk => by have := hlt k hk; omega) μ
          (Finsupp.mem_support_iff.2 htop.1)
      omega
    have := hle (mem_polytope_of_mem_support hn) v₀ (T - 1) hR₀v
    omega

/-- **A multiple of a good function of non-negative degree lies in the span of the functions of
the curves of its degree**, given extreme monomials and stable charts. -/
theorem exists_zsmul_mem_span (hST : HasCommonStableCharts Γ) {D : Γ.Hole → ℤ}
    (hD : ∀ p, 0 ≤ D p)
    (hEX : ∀ f ∈ goodLaurent (aAtlas Γ), IsHomogeneous Γ D f → f ≠ 0 → IsPeelable Γ f)
    {f : FractionRing (MvPolynomial E ℤ)} (hf : f ∈ goodLaurent (aAtlas Γ))
    (hfD : IsHomogeneous Γ D f) :
    ∃ N : ℤ, 0 < N ∧ N • f ∈ curveSpan Γ D := by
  obtain ⟨P₀, hP₀⟩ := exists_evalLP_aAtlas Γ hf []
  induction hn : (polytope P₀).ncard using Nat.strong_induction_on generalizing f P₀ with
  | _ n ih =>
    subst hn
    rcases eq_or_ne f 0 with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨x, κ, c, R₀, hκ, hxD, hR₀, hlt⟩ :=
      exists_peel hST hD hf hfD (hEX f hf hfD hne) hP₀
    have hx : ∀ p, 0 ≤ (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p := fun p => by
      rw [hxD]; exact hD p
    set g := (XTropicalPoint.ofCoord x : XTropicalPoint Γ).curveValue
      (coord : E → FractionRing (MvPolynomial E ℤ)) with hg
    have hgD : IsHomogeneous Γ D g := by
      have h := (isGraded_curveValue (XTropicalPoint.ofCoord x : XTropicalPoint Γ)).homogeneous
      rwa [hxD, show (fun p => |D p|) = D from funext fun p => abs_of_nonneg (hD p)] at h
    have hmul : ∀ (a : ℤ) {h : FractionRing (MvPolynomial E ℤ)}, IsHomogeneous Γ D h →
        IsHomogeneous Γ D (a • h) :=
      fun a h hh v => by rw [map_zsmul, hh v, mul_smul_comm]
    have hrD : IsHomogeneous Γ D (κ • f - c • g) := by
      rw [sub_eq_add_neg]
      exact (hmul κ hfD).add (hmul c hgD).neg
    obtain ⟨N, hN, hNr⟩ := ih _ (Set.ncard_lt_ncard hlt (polytope_finite P₀))
      (sub_mem (zsmul_mem hf κ) (zsmul_mem (curveValue_mem_goodLaurent Γ hx) c)) hrD R₀ hR₀ rfl
    refine ⟨N * κ, mul_pos hN hκ, ?_⟩
    have hsum : (N * κ) • f = N • (κ • f - c • g) + (N * c) • g := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [hsum]
    exact add_mem hNr (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hxD, rfl⟩))

end ConjectureProofs.FGDuality.SpanA
