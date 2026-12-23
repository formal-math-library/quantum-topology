import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.FlipOrbits
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IAStates.Traces

/-!
# The map `I_A` in one chart as a Laurent polynomial

The value of the canonical function of an `A`-point with coordinates `a` is a Laurent polynomial
with non-negative coefficients whose exponents are `a` minus the states: a state is a sum of
segments and of whole curves, each class of parallel curves taken completely or not at all.

## Main results

* `evalLP_iaPoly`, `iaPoly_coeff_coord`, `le_coord_of_mem_support`.
* `exists_state_of_mem_support`: the exponents.
* `isTopWeight_iaPoly`: a weight that is non-negative on segments is largest at `a`.
* `pairing_shear_nonpos`, `pairing_shear_eq_zero`: the velocity lemma with its equality case.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ)

/-- The multiplicities of the edges on all the parallel curves of the curve through a strand. -/
noncomputable def curveCount (s : (E × Bool) × ℕ) : E →₀ ℕ :=
  l.mult s • ((l.route s).map fun d => Finsupp.single d.1 1).sum

/-- The curves parallel to the curve through a strand, read as one closed run of strands. -/
theorem curveCount_eq_strandCount {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    curveCount l s = strandCount l s (l.mult s * (l.route s).length) ∧
      l.next^[l.mult s * (l.route s).length] s = s := by
  obtain ⟨h, -, hr⟩ := next_iterate_length_route l hs
  refine ⟨?_, iterate_mul_eq_self l h _⟩
  rw [strandCount_mul l h, curveCount]
  congr 1
  conv_lhs => rw [hr, List.map_map]
  exact (List.sum_toFinset _ List.nodup_range).symm.trans (by rw [List.toFinset_range]; rfl)

/-- The shear has weight zero on the parallel curves. -/
theorem curveCount_shear_eq_zero {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    edgeWeight (shear Γ l.coord) (curveCount l s) = 0 := by
  obtain ⟨h1, h2⟩ := curveCount_eq_strandCount l hs
  rw [h1]
  exact period_shear_eq_zero l h2

/-- A weight that is non-negative on segments is non-negative on the parallel curves. -/
theorem curveCount_nonneg {v : E → ℤ} (hv : LeftRightNonneg Γ (shear Γ l.coord) v)
    {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : 0 ≤ edgeWeight v (curveCount l s) := by
  obtain ⟨h1, h2⟩ := curveCount_eq_strandCount l hs
  rw [h1]
  exact period_nonneg l hv hs h2

/-- A state: a sum of segments plus the curves of some of the classes. -/
def IsState (c : E →₀ ℕ) : Prop :=
  ∃ g ∈ segments l, ∃ R ⊆ l.strands, Set.InjOn (fun s => routeClass (l.route s)) R ∧
    c = g + ∑ s ∈ R, curveCount l s

/-- The trace along the parallel curves through a strand, as a polynomial in the inverses of
the coordinates. -/
noncomputable def tracePoly (s : (E × Bool) × ℕ) : MvPolynomial E ℕ :=
  (transportPoly l s (l.mult s * (l.route s).length)).trace

/-- The value of the polynomial of the parallel curves is the trace of their monodromy. -/
theorem invEval_tracePoly {K : Type*} [Field K] (x : E → K) {s : (E × Bool) × ℕ}
    (hs : s ∈ l.strands) :
    invEval x (tracePoly l s) =
      Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s) := by
  obtain ⟨h, hpos, hr⟩ := next_iterate_length_route l hs
  have h1 : l.route s ++ (l.route s).take 1 =
      (List.range ((l.route s).length + 1)).map fun i => (l.next^[i] s).1 := by
    rw [List.range_succ, List.map_append, ← hr, List.map_singleton, h]
    congr 1
    obtain ⟨r, hr'⟩ := route_eq_cons l hs
    rw [hr']
    rfl
  rw [tracePoly, transportPoly_mul l h, loopMatrix, h1, map_transportPoly,
    AddMonoidHom.map_trace (invEval x)]
  exact congrArg Matrix.trace
    (map_pow (invEval x).mapMatrix (transportPoly l s (l.route s).length) (l.mult s))

/-- The exponents of the polynomial of the parallel curves. -/
theorem mem_support_tracePoly {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) {c : E →₀ ℕ}
    (hc : c ∈ (tracePoly l s).support) : c ∈ segments l ∨ c = curveCount l s := by
  obtain ⟨h1, h2⟩ := curveCount_eq_strandCount l hs
  rw [h1]
  exact mem_support_trace_transportPoly l hs h2 hc

/-- The constant term of the polynomial of the parallel curves is one. -/
theorem constantCoeff_tracePoly {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    MvPolynomial.constantCoeff (tracePoly l s) = 1 := by
  obtain ⟨-, hpos, -⟩ := next_iterate_length_route l hs
  have hm : 0 < l.mult s := Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm hpos).ne'
  obtain ⟨h1, -, h3⟩ := constantCoeff_transportPoly l s n
  rw [tracePoly, hn, Matrix.trace_fin_two, map_add, h1, h3, add_zero]

/-- One strand of each class of parallel curves. -/
noncomputable def classStrands : Finset ((E × Bool) × ℕ) :=
  (l.strands.image fun s => routeClass (l.route s)).attach.image fun c =>
    (Finset.mem_image.1 c.2).choose

/-- The chosen strands are strands. -/
theorem classStrands_subset : classStrands l ⊆ l.strands := fun s hs => by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs
  exact (Finset.mem_image.1 c.2).choose_spec.1

/-- The chosen strands have different classes. -/
theorem classStrands_injOn :
    Set.InjOn (fun s => routeClass (l.route s)) (classStrands l) := by
  intro s hs t ht h
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
  obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
  have h' : c = c' := Subtype.ext <| (Finset.mem_image.1 c.2).choose_spec.2.symm.trans
    (h.trans (Finset.mem_image.1 c'.2).choose_spec.2)
  subst h'
  rfl

/-- Every class has a chosen strand. -/
theorem exists_mem_classStrands {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    ∃ t ∈ classStrands l, routeClass (l.route t) = routeClass (l.route s) := by
  have hc : routeClass (l.route s) ∈ l.strands.image fun s => routeClass (l.route s) :=
    Finset.mem_image.2 ⟨s, hs, rfl⟩
  exact ⟨_, Finset.mem_image.2 ⟨⟨_, hc⟩, Finset.mem_attach _ _, rfl⟩,
    (Finset.mem_image.1 hc).choose_spec.2⟩

/-- The polynomial of all the curves in the inverses of the coordinates. -/
noncomputable def iaStates : MvPolynomial E ℕ :=
  ∏ s ∈ classStrands l, tracePoly l s

/-- The value is the monomial of the coordinates times the value of the polynomial of the
curves. -/
theorem value_eq_monomial_mul_iaStates {K : Type*} [Field K] (x : E → K) (hx : ∀ e, x e ≠ 0) :
    l.value x = (∏ e, x e ^ l.coord e) * invEval x (iaStates l) := by
  classical
  unfold ATropicalPoint.value iaStates
  rw [map_prod]
  congr 1
  symm
  refine Finset.prod_bij (fun s _ => (routeClass (l.route s),
      Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s)))
    (fun s hs => Finset.mem_image.2 ⟨s, classStrands_subset l hs, rfl⟩)
    (fun s hs t ht h => classStrands_injOn l hs ht (congrArg Prod.fst h)) (fun p hp => ?_)
    (fun s hs => invEval_tracePoly l x (classStrands_subset l hs))
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨t, ht, hts⟩ := exists_mem_classStrands l hs
  obtain ⟨h1, h2⟩ :=
    mult_trace_eq_of_routeClass_eq l x hx (classStrands_subset l ht) hs hts
  exact ⟨t, ht, Prod.ext hts (by rw [h1]; exact h2 _)⟩

/-- The exponents of the polynomial of the curves are states. -/
theorem isState_of_mem_support_iaStates {c : E →₀ ℕ} (hc : c ∈ (iaStates l).support) :
    IsState l c := by
  classical
  have key : ∀ T ⊆ classStrands l, ∀ c ∈ (∏ s ∈ T, tracePoly l s).support,
      ∃ g ∈ segments l, ∃ R ⊆ T, c = g + ∑ s ∈ R, curveCount l s := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ c hc
      refine ⟨0, zero_mem _, ∅, subset_rfl, ?_⟩
      simpa using hc
    | insert s T hsT ih =>
      intro hT c hc
      rw [Finset.prod_insert hsT] at hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hc)
      obtain ⟨g, hg, R, hR, rfl⟩ :=
        ih (fun t ht => hT (Finset.mem_insert_of_mem ht)) c₂ hc₂
      rcases mem_support_tracePoly l (classStrands_subset l (hT (Finset.mem_insert_self s T))) hc₁
        with h | rfl
      · exact ⟨c₁ + g, add_mem h hg, R, hR.trans (Finset.subset_insert s T), by rw [add_assoc]⟩
      · refine ⟨g, hg, insert s R, Finset.insert_subset_insert s hR, ?_⟩
        rw [Finset.sum_insert fun h => hsT (hR h)]
        abel
  obtain ⟨g, hg, R, hR, rfl⟩ := key _ subset_rfl c hc
  exact ⟨g, hg, R, hR.trans (classStrands_subset l),
    (classStrands_injOn l).mono (Finset.coe_subset.2 hR), rfl⟩

/-- The constant term of the polynomial of the curves is one. -/
theorem constantCoeff_iaStates : MvPolynomial.constantCoeff (iaStates l) = 1 := by
  rw [iaStates, map_prod]
  exact Finset.prod_eq_one fun s hs => constantCoeff_tracePoly l (classStrands_subset l hs)

/-- The exponent that a state gives in the canonical function. -/
def stateExponent (c : E →₀ ℕ) : E → ℤ :=
  fun e => l.coord e - (c e : ℤ)

/-- Different states give different exponents. -/
theorem stateExponent_injective : Function.Injective (stateExponent l) := fun c c' h =>
  Finsupp.ext fun e => by
    have := congrFun h e
    simp only [stateExponent] at this
    omega

/-- The Laurent polynomial of the canonical function in the chart of the graph. -/
noncomputable def iaPoly : LPoly E :=
  AddMonoidAlgebra.ofCoeff (∑ c ∈ (iaStates l).support,
    Finsupp.single (stateExponent l c) ((MvPolynomial.coeff c (iaStates l) : ℕ) : ℤ))

/-- The coefficients of the Laurent polynomial are those of the polynomial of the curves. -/
theorem iaPoly_coeff (c : E →₀ ℕ) :
    (iaPoly l).coeff (stateExponent l c) = ((MvPolynomial.coeff c (iaStates l) : ℕ) : ℤ) := by
  classical
  simp only [iaPoly, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.finsetSum_apply,
    Finsupp.single_apply, (stateExponent_injective l).eq_iff, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h]
    rfl

/-- Every exponent comes from a state. -/
theorem exists_of_mem_support_iaPoly {m : E → ℤ} (hm : m ∈ (iaPoly l).coeff.support) :
    ∃ c ∈ (iaStates l).support, stateExponent l c = m := by
  classical
  obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hm)
  exact ⟨c, hc, (Finset.mem_singleton.1 (Finsupp.support_single_subset h)).symm⟩

/-- **`I_A` in one chart is the value of the Laurent polynomial.** -/
theorem evalLP_iaPoly {K : Type*} [Field K] (x : E → K) (hx : ∀ e, x e ≠ 0) :
    evalLP x (iaPoly l) = l.value x := by
  rw [value_eq_monomial_mul_iaStates l x hx, evalLP, iaPoly, AddMonoidAlgebra.coeff_ofCoeff,
    ← Finsupp.sum_finsetSum_index (fun m => by simp) (fun m c c' => by push_cast; ring)]
  rw [invEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  simp only [stateExponent, zpow_sub₀ (hx _), zpow_natCast, inv_pow, Finset.prod_div_distrib,
    Finset.prod_inv_distrib, eq_natCast, Int.cast_natCast]
  ring

/-- The canonical function in the coordinates of the chart of the graph. -/
theorem canonicalA_eq_evalLP_iaPoly : canonicalA Γ l = evalLP coord (iaPoly l) :=
  (evalLP_iaPoly l coord fun e => (IsPositiveIn.coord e).ne_zero_of_coord).symm

/-- **The coefficient at the coordinates is one.** -/
theorem iaPoly_coeff_coord : (iaPoly l).coeff l.coord = 1 := by
  have h : stateExponent l 0 = l.coord := by
    funext e
    simp [stateExponent]
  rw [← h, iaPoly_coeff]
  exact_mod_cast constantCoeff_iaStates l

/-- The coordinates are an exponent. -/
theorem coord_mem_support : l.coord ∈ (iaPoly l).coeff.support :=
  Finsupp.mem_support_iff.2 (by rw [iaPoly_coeff_coord]; exact one_ne_zero)

/-- **The exponents are the coordinates minus the states.** -/
theorem exists_state_of_mem_support {m : E → ℤ} (hm : m ∈ (iaPoly l).coeff.support) :
    ∃ c, IsState l c ∧ ∀ e, m e = l.coord e - (c e : ℤ) := by
  obtain ⟨c, hc, rfl⟩ := exists_of_mem_support_iaPoly l hm
  exact ⟨c, isState_of_mem_support_iaStates l hc, fun e => rfl⟩

/-- Every exponent lies below the coordinates. -/
theorem le_coord_of_mem_support {m : E → ℤ} (hm : m ∈ (iaPoly l).coeff.support) (e : E) :
    m e ≤ l.coord e := by
  obtain ⟨c, -, rfl⟩ := exists_of_mem_support_iaPoly l hm
  simp [stateExponent]

omit [DecidableEq E] in
/-- The weight of an exponent that comes from a state. -/
theorem pairing_eq_sub_edgeWeight {v m a : E → ℤ} {c : E →₀ ℕ}
    (h : ∀ e, m e = a e - (c e : ℤ)) : pairing v m = pairing v a - edgeWeight v c := by
  have hm : m = a - fun e => (c e : ℤ) := funext h
  rw [hm, pairing_sub_right]
  rfl

/-- **A weight that is non-negative on segments is largest at the coordinates.** -/
theorem pairing_le_of_leftRightNonneg {v : E → ℤ}
    (hv : LeftRightNonneg Γ (shear Γ l.coord) v) {m : E → ℤ}
    (hm : m ∈ (iaPoly l).coeff.support) : pairing v m ≤ pairing v l.coord := by
  obtain ⟨c, ⟨g, hg, R, hR, -, rfl⟩, h⟩ := exists_state_of_mem_support l hm
  rw [pairing_eq_sub_edgeWeight h, map_add, map_sum]
  have h1 := segments_nonneg l hv hg
  have h2 := Finset.sum_nonneg fun s (hs : s ∈ R) => curveCount_nonneg l hv (hR hs)
  omega

/-- The top weight at a vector that is non-negative on segments. -/
theorem isTopWeight_iaPoly {v : E → ℤ} (hv : LeftRightNonneg Γ (shear Γ l.coord) v) :
    IsTopWeight v (iaPoly l) (pairing v l.coord) :=
  ⟨fun _ hm => pairing_le_of_leftRightNonneg l hv hm, l.coord, coord_mem_support l, rfl⟩

/-- **Velocity lemma.** No exponent has positive weight at the shear of the point. -/
theorem pairing_shear_nonpos {m : E → ℤ} (hm : m ∈ (iaPoly l).coeff.support) :
    pairing (shear Γ l.coord) m ≤ 0 := by
  obtain ⟨c, ⟨g, hg, R, hR, -, rfl⟩, h⟩ := exists_state_of_mem_support l hm
  rw [pairing_eq_sub_edgeWeight h, pairing_comm, pairing_shear_self, map_add, map_sum,
    Finset.sum_eq_zero fun s hs => curveCount_shear_eq_zero l (hR hs)]
  have := (segments_shear_pos l hg).1
  omega

/-- **Velocity lemma, equality case.** The exponents of weight zero at the shear are the
coordinates minus some whole classes of parallel curves. -/
theorem pairing_shear_eq_zero {m : E → ℤ} (hm : m ∈ (iaPoly l).coeff.support)
    (h0 : pairing (shear Γ l.coord) m = 0) :
    ∃ R ⊆ l.strands, Set.InjOn (fun s => routeClass (l.route s)) R ∧
      ∀ e, m e = l.coord e - ∑ s ∈ R, (curveCount l s e : ℤ) := by
  obtain ⟨c, ⟨g, hg, R, hR, hinj, rfl⟩, h⟩ := exists_state_of_mem_support l hm
  rw [pairing_eq_sub_edgeWeight h, pairing_comm, pairing_shear_self, map_add, map_sum,
    Finset.sum_eq_zero fun s hs => curveCount_shear_eq_zero l (hR hs)] at h0
  refine ⟨R, hR, hinj, fun e => ?_⟩
  rw [h e, (segments_shear_pos l hg).2 (by omega), zero_add, Finsupp.finsetSum_apply]
  push_cast
  rfl

end ConjectureProofs.FGDuality.IA
