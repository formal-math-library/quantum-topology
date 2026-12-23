/-
The hidden faces of BF theory vanish.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenBubble
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder

/-!
# The hidden faces of BF theory

A vertex of BF theory has one `B`, so in a subgraph collapsing at an interior point each vertex is
the `B`-end of at most one edge.  For three or more vertices each fibre integral vanishes; for two
vertices with two edges the contributions cancel when the vertices exchange their roles.  This
holds for every propagator which is smooth on the blown-up two-point space.

## Main definitions

* `BVBFV.collapseEdges`: the pairs of vertices of the edges, `A`-end first.

## Main results

* `BVBFV.hiddenFacesVanish_bf`: **the hidden faces of BF theory vanish.**
* `BVBFV.hiddenFacesVanish_bf_gaugeData`: they vanish for every gauge fixing.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A constant factor of degree zero comes out of a product. -/
theorem wedgeValue_constant_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (l : List (HomForm E)) {N : ℕ} (w : Fin N → E) :
    wedgeValue (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c⟩ :: l) w =
      c * wedgeValue l w := by
  by_cases hN : degreeSum l = N
  · subst hN
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue l (degreeSum l)
    rw [wedgeValue_cons _ l rfl (Nat.zero_add _)]
    have key : ∀ σ : Equiv.Perm (Fin (0 + degreeSum l)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c)
            (w ∘ Fin.cast (Nat.zero_add _) ∘ σ ∘ Fin.castAdd (degreeSum l)) *
          wedgeValue l (w ∘ Fin.cast (Nat.zero_add _) ∘ σ ∘ Fin.natAdd 0)) =
        c * wedgeValue l w := by
      intro σ
      set ρ := (finCongr (Nat.zero_add (degreeSum l))).permCongr σ with hρ
      have hw : w ∘ Fin.cast (Nat.zero_add _) ∘ σ ∘ Fin.natAdd 0 = w ∘ ρ := by
        funext i
        simp [ρ]
      have hsign : Equiv.Perm.sign ρ = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr _ _
      rw [ContinuousAlternatingMap.constOfIsEmpty_apply, hw, ← hΩ, ← hΩ, Ω.map_perm, hsign,
        Units.smul_def, zsmul_eq_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp only [Nat.zero_add]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]
  · rw [wedgeValue_of_degree_ne _ hN w, mul_zero,
      wedgeValue_of_degree_ne _ (show degreeSum (_ :: l) ≠ N by simpa [degreeSum] using hN) w]

/-- Constant factors of degree zero come out of a product. -/
theorem wedgeValue_constants_append {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : J → ℝ) (L : List J) (l : List (HomForm E)) {N : ℕ} (w : Fin N → E) :
    wedgeValue ((L.map fun v =>
        (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (c v)⟩ : HomForm E)) ++ l) w =
      (L.map c).prod * wedgeValue l w := by
  induction L generalizing N with
  | nil => simp
  | cons v L ih =>
    rw [List.map_cons, List.cons_append, wedgeValue_constant_cons, ih]
    simp [mul_assoc]

variable {n j : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}
  {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {b : Module.Basis ι ℝ 𝔤}

/-- The structure constant of a monomial of BF theory. -/
def bfConstant (b : Module.Basis ι ℝ 𝔤) (t : ι × ι × ι) : ℝ :=
  2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1

/-- The vertices of the edges of a collapsing subgraph, `A`-end first, in the order of the
`A`-ends. -/
def collapseEdges {k : ℕ} (τ : Fin k → (Interaction.bf n P.M b).Monomial)
    (Q : HalfEdge (Interaction.bf n P.M b) G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge (Interaction.bf n P.M b) G τ ([] : List (G.variables ι).Point))) :
    List (Fin k × Fin k) :=
  (insertionList (Interaction.bf n P.M b) G τ ([] : List (G.variables ι).Point)).filterMap fun h =>
    match Q h, h.field with
    | some h', Sum.inl _ => some (bfVertex h, bfVertex h')
    | _, _ => none

variable {k : ℕ} {τ : Fin k → (Interaction.bf n P.M b).Monomial}
  {Q : HalfEdge (Interaction.bf n P.M b) G τ ([] : List (G.variables ι).Point) →
    Option (HalfEdge (Interaction.bf n P.M b) G τ ([] : List (G.variables ι).Point))}

/-- An edge goes from an `A` to the `B` of another vertex. -/
theorem exists_of_collapseEdges (hQ : IsJoining (Interaction.bf n P.M b) G τ [] Q)
    {h : HalfEdge (Interaction.bf n P.M b) G τ ([] : List (G.variables ι).Point)}
    {e : Fin k × Fin k}
    (he : (match Q h, h.field with
      | some h', Sum.inl _ => some (bfVertex h, bfVertex h')
      | _, _ => none) = some e) :
    e.1 ≠ e.2 ∧ Q (bfSlot e.2 0) = some h := by
  obtain ⟨v, p, rfl⟩ := exists_eq_bfSlot h
  obtain ⟨i, hi⟩ := exists_field_bfSlot (G := G) τ v p
  rcases hv : Q (bfSlot v p) with _ | g
  · rw [hv] at he; simp at he
  obtain ⟨w, p', rfl⟩ := exists_eq_bfSlot g
  rw [hv, hi] at he
  obtain ⟨hs, hne, hp⟩ := joined_bfSlot hQ hv
  by_cases hp0 : p = 0
  · subst hp0; simp at he
  rw [if_neg hp0] at he
  have hp' : p' = 0 := by by_contra h'; exact hp0 (hp.2 h')
  subst hp'
  obtain rfl : e = (v, w) := (Option.some.inj he).symm
  exact ⟨hne, hs⟩

/-- No edge starts and ends at one vertex. -/
theorem collapseEdges_loopless (hQ : IsJoining (Interaction.bf n P.M b) G τ [] Q) :
    ∀ e ∈ collapseEdges τ Q, e.1 ≠ e.2 := fun e he => by
  obtain ⟨h, -, he⟩ := List.mem_filterMap.1 he
  exact (exists_of_collapseEdges hQ he).1

/-- Each vertex is the `B`-end of at most one edge. -/
theorem collapseEdges_nodup_snd (hQ : IsJoining (Interaction.bf n P.M b) G τ [] Q) :
    ((collapseEdges τ Q).map Prod.snd).Nodup := by
  rw [collapseEdges, List.map_filterMap]
  refine nodup_insertionList.filterMap fun h h' w hw hw' => ?_
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨e', he', hee⟩ := Option.map_eq_some_iff.1 hw'
  have h1 := (exists_of_collapseEdges hQ he).2
  have h2 := (exists_of_collapseEdges hQ he').2
  rw [hee, h1, Option.some.injEq] at h2
  exact h2

/-- The edges of a loop of two vertices. -/
theorem collapseEdges_bfLoop {τ : Fin 2 → (Interaction.bf n P.M b).Monomial} (a : Fin 2 → Fin 2) :
    collapseEdges τ (bfLoop (G := G) τ a) = [(0, 1), (1, 0)] := by
  rcases Fin.exists_fin_two.1 ⟨a 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.1 ⟨a 1, rfl⟩ with h1 | h1 <;>
      rw [funext (Fin.forall_fin_two.2 ⟨h0, h1⟩ : ∀ u, a u = ![_, _] u)] <;>
      rfl

/-- The fibre integral of a collapse of BF theory: the constants times the integral of the limit
forms of the edges. -/
theorem hiddenFaceIntegral_bf {x : P.M}
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hlim : ∀ (ε : ℝ) (u : ConfigurationVector n j 1) (c d : Fin (j + 2)),
      interiorRelative ε u c ≠ interiorRelative ε u d →
      Tendsto (fun t =>
        (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
          from G.eta (interiorPoints x ε t (0, u) c, interiorPoints x ε t (0, u) d)
          ).compContinuousLinearMap
          ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
            mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z c)
              (0, u)).prod
          (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
            mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z d)
              (0, u))))
        (𝓝[>] 0)
        (𝓝 ((α (interiorRelative ε u d - interiorRelative ε u c)).compContinuousLinearMap
          (interiorEdgeDeriv c d))))
    {τ : Fin (j + 2) → (Interaction.bf n P.M b).Monomial}
    {Q : HalfEdge (Interaction.bf n P.M b) G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge (Interaction.bf n P.M b) G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining (Interaction.bf n P.M b) G τ [] Q)
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceIntegral (Interaction.bf n P.M b) G τ Q x v =
      ((List.finRange (j + 2)).map fun w => bfConstant b (τ w)).prod *
        ((∫ u in interiorDomain 1, interiorFaceValue α 1 (collapseEdges τ Q) v u) -
          ∫ u in interiorDomain (-1), interiorFaceValue α (-1) (collapseEdges τ Q) v u) := by
  classical
  set es := collapseEdges τ Q with hes
  let η : ℝ → ℝ → ConfigurationVector n j 1 → Fin (j + 2) × Fin (j + 2) →
      InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ := fun ε t u e =>
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
      from G.eta (interiorPoints x ε t (0, u) e.1, interiorPoints x ε t (0, u) e.2)
      ).compContinuousLinearMap
      ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z e.1)
          (0, u)).prod
      (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z e.2) (0, u)))
  have hfactor : ∀ (ε t : ℝ) (u : ConfigurationVector n j 1),
      ((internalFactors (Interaction.bf n P.M b) G τ ([] : List (G.variables ι).Point) Q
        (interiorPoints x ε t (0, u)) (fun c => c.elim0)).map fun f =>
        (⟨f.1.1, f.1.2.compContinuousLinearMap
          ((ContinuousLinearMap.pi fun w =>
            (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z w)
                (0, u))).prod 0)⟩ : HomForm (InteriorSpace n j))) =
      ((List.finRange (j + 2)).map fun w =>
        (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (InteriorSpace n j) (Fin 0)
          (bfConstant b (τ w))⟩ : HomForm (InteriorSpace n j))) ++
        es.map fun e => ⟨n, η ε t u e⟩ := by
    intro ε t u
    rw [internalFactors, List.map_append]
    congr 1
    · rw [vertexFactors, List.map_append, List.map_map]
      refine (List.append_nil _).trans (List.map_congr_left fun w _ => ?_)
      refine Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun z => ?_))
      rfl
    · rw [hes, collapseEdges, List.map_filterMap, List.map_filterMap]
      refine List.filterMap_congr fun h _ => ?_
      obtain ⟨w, p, rfl⟩ := exists_eq_bfSlot h
      rcases Q (bfSlot w p) with _ | g
      · rfl
      · obtain ⟨w', p', rfl⟩ := exists_eq_bfSlot g
        rcases (bfSlot (b := b) (G := G) (τ := τ) w p).field with i | i <;> rfl
  have hconv : ∀ (ε : ℝ), ∀ u ∈ interiorDomain (n := n) (j := j) ε,
      Filter.limUnder (nhdsWithin 0 (Set.Ioi 0))
          (fun t => hiddenFaceIntegrand (Interaction.bf n P.M b) G τ Q x ε v t u) =
        ((List.finRange (j + 2)).map fun w => bfConstant b (τ w)).prod *
          interiorFaceValue α ε es v u := by
    intro ε u (hu : Function.Injective (interiorRelative ε u))
    refine Tendsto.limUnder_eq ?_
    have hval : ∀ t, hiddenFaceIntegrand (Interaction.bf n P.M b) G τ Q x ε v t u =
        ((List.finRange (j + 2)).map fun w => bfConstant b (τ w)).prod *
          wedgeValue (es.map fun e => (⟨n, η ε t u e⟩ : HomForm (InteriorSpace n j)))
            (Fin.append (fun i => ((v i, 0) : InteriorSpace n j))
              fun i => (0, interiorFrame n j i)) := fun t => by
      rw [← wedgeValue_constants_append, ← hfactor]
      rfl
    simp only [hval]
    refine Tendsto.const_mul _ ?_
    let A : ℝ → Fin (j + 2) × Fin (j + 2) → InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ := fun t e =>
      if e ∈ es then η ε t u e else 0
    let A₀ : Fin (j + 2) × Fin (j + 2) → InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ := fun e =>
      if e ∈ es then (α (interiorRelative ε u e.2 - interiorRelative ε u e.1)
        ).compContinuousLinearMap (interiorEdgeDeriv e.1 e.2) else 0
    have hA : Tendsto A (𝓝[>] 0) (𝓝 A₀) := by
      refine tendsto_pi_nhds.2 fun e => ?_
      by_cases he : e ∈ es
      · simp only [A, A₀, if_pos he]
        exact hlim ε u e.1 e.2 (hu.ne (collapseEdges_loopless hQ e he))
      · simp only [A, A₀, if_neg he]
        exact tendsto_const_nhds
    have hcont := continuousOn_wedgeValue (V := InteriorSpace n j) (s := univ) es (fun _ => n)
      (fun B : Fin (j + 2) × Fin (j + 2) → InteriorSpace n j [⋀^Fin n]→L[ℝ] ℝ => B)
      (fun e _ => (continuous_apply e).continuousOn)
      (fun _ => Fin.append (fun i => ((v i, 0) : InteriorSpace n j))
        fun i => (0, interiorFrame n j i)) continuousOn_const
    have hlim' := ((continuousOn_univ.1 hcont).tendsto A₀).comp hA
    have h1 : ∀ t, es.map (fun e => (⟨n, η ε t u e⟩ : HomForm (InteriorSpace n j))) =
        es.map fun e => ⟨n, A t e⟩ := fun t =>
      List.map_congr_left fun e he => by simp only [A, if_pos he]
    have h2 : es.map (interiorEdgeForm α ε u) = es.map fun e => ⟨n, A₀ e⟩ :=
      List.map_congr_left fun e he => by
        simp only [A₀]
        rw [if_pos he]
        rfl
    rw [interiorFaceValue, h2]
    simp only [h1]
    exact hlim'
  have hm : ∀ ε : ℝ, MeasurableSet (interiorDomain (n := n) (j := j) ε) := fun ε => by
    have : interiorDomain (n := n) (j := j) ε = ⋂ e : {e : Fin (j + 2) × Fin (j + 2) // e.1 ≠ e.2},
        {u | interiorRelative ε u e.1.1 = interiorRelative ε u e.1.2}ᶜ := by
      ext u
      simp only [interiorDomain, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      exact ⟨fun h e he => e.2 (h he), fun h c d hcd => not_not.1 fun hne => h ⟨(c, d), hne⟩ hcd⟩
    rw [this]
    have hc : ∀ c, Continuous fun u : ConfigurationVector n j 1 => interiorRelative ε u c :=
      fun c => continuous_iff_continuousAt.2 fun u =>
        (hasFDerivAt_interiorRelative ε u c).continuousAt
    exact MeasurableSet.iInter fun e => ((isClosed_eq (hc _) (hc _)).measurableSet).compl
  rw [hiddenFaceIntegral, setIntegral_congr_fun (hm 1) (hconv 1),
    setIntegral_congr_fun (hm (-1)) (hconv (-1)), integral_const_mul, integral_const_mul, mul_sub]

variable [DecidableEq ι]

open Classical in
/-- **The hidden faces of BF theory vanish**, whatever the smooth propagator. -/
theorem hiddenFacesVanish_bf (hη : IsSmoothOnTwoPoints P G.eta) (b : Module.Basis ι ℝ 𝔤) :
    HiddenFacesVanish (Interaction.bf n P.M b) G := by
  intro j w x hx q v
  obtain ⟨α, hα, hlim⟩ := exists_interiorEdgeLimit P hη hx
  by_cases hj : 1 ≤ j
  · refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ =>
      Finset.sum_eq_zero fun σ _ => ?_
    have hJ := (Finset.mem_filter.1 hQ).2.1
    have h0 : hiddenFaceIntegral (Interaction.bf n P.M b) G τ Q x v = 0 := by
      rw [hiddenFaceIntegral_bf (hlim j) hJ,
        integral_interiorFaceValue_eq_zero hα hj one_ne_zero (collapseEdges_loopless hJ)
          (collapseEdges_nodup_snd hJ),
        integral_interiorFaceValue_eq_zero hα hj (neg_ne_zero.2 one_ne_zero)
          (collapseEdges_loopless hJ) (collapseEdges_nodup_snd hJ), sub_zero, mul_zero]
    split_ifs
    · simp [h0, hbarMonomial]
    · rfl
  obtain rfl : j = 0 := by omega
  -- two vertices: the terms with exchanged roles cancel
  let V := Interaction.bf n P.M b
  let T : (Fin 2 → V.Monomial) × (Fin 2 → Fin 2) → LaurentPolynomial ℂ := fun z =>
    if IsJoining V G z.1 ([] : List (G.variables ι).Point) (bfLoop z.1 z.2) then
      ∑ s : Fin 2 → Fin w.length,
        if Function.Bijective s ∧
            ∀ u, w.get (s u) = (bfSlot (b := b) (G := G) (τ := z.1) u (z.2 u).rev.succ).field then
          hbarMonomial
            (((-1) ^ (n + 1) * Complex.I) ^ 2 *
              (((sortingSign (bfLoopOrder n z.2 fun u => (s u).1) : ℤˣ) : ℤ) : ℂ) *
              (hiddenFaceIntegral V G z.1 (bfLoop z.1 z.2) x v : ℂ)) 2
        else 0
    else 0
  have hT : hiddenFaceTotal V G 0 w x v = ∑ z, T z := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hinj : Function.Injective fun a => bfLoop (b := b) (G := G) τ a := fun a a' h => by
      funext u
      have hval : ∀ c : Fin 2 → Fin 2, bfLoop (b := b) (G := G) τ c (bfSlot u.rev 0) =
          some (bfSlot u.rev.rev (c u.rev.rev).succ) := fun c => rfl
      have h' := congrFun h (bfSlot u.rev 0)
      simp only [hval, Option.some.injEq, Fin.rev_rev, bfSlot_inj, Fin.succ_inj, true_and] at h'
      exact h'
    have hset : (Finset.univ.filter fun Q => IsJoining V G τ ([] : List (G.variables ι).Point) Q ∧
        (1 ≤ 0 ∨ 2 ≤ internalEdgeCount V G τ [] Q)) =
      (Finset.univ.filter fun a => IsJoining V G τ ([] : List (G.variables ι).Point)
        (bfLoop τ a)).map ⟨_, hinj⟩ := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hJ, h | h⟩
        · omega
        · obtain ⟨a, rfl⟩ := exists_eq_bfLoop τ hJ h
          exact ⟨a, hJ, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨ha, Or.inr (internalEdgeCount_bfLoop τ a).ge⟩
    rw [hset, Finset.sum_map, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hJ : IsJoining V G τ ([] : List (G.variables ι).Point) (bfLoop τ a)
    swap
    · simp only [T, if_neg hJ]
    simp only [T, if_pos hJ]
    let e : Fin 2 ≃ {h // bfLoop (b := b) (G := G) τ a h = none} :=
      Equiv.ofBijective (fun u => ⟨bfSlot u (a u).rev.succ, (bfLoop_eq_none_iff τ a _).2 ⟨u, rfl⟩⟩)
        ⟨fun u u' h => (bfSlot_inj.1 (congrArg Subtype.val h)).1, fun h => by
          obtain ⟨u, hu⟩ := (bfLoop_eq_none_iff τ a _).1 h.2
          exact ⟨u, Subtype.ext hu.symm⟩⟩
    refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
    have hs : ∀ u, (e.symm.arrowCongr (Equiv.refl _)) σ u = σ (e u) := fun u => rfl
    have hiff : (Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field) ↔
        (Function.Bijective (σ ∘ e) ∧ ∀ u, w.get ((σ ∘ e) u) =
          (bfSlot (b := b) (G := G) (τ := τ) u (a u).rev.succ).field) :=
      and_congr (Function.Bijective.of_comp_iff σ e.bijective).symm
        ⟨fun h u => h (e u), fun h c => by
          obtain ⟨u, rfl⟩ := e.surjective c
          exact h u⟩
    refine if_congr hiff ?_ rfl
    simp only [Function.Embedding.coeFn_mk]
    rw [internalEdgeCount_bfLoop, actionOrder_bfLoop]
    congr 6
    congr 1
    funext u
    rw [dif_pos ((bfLoop_eq_none_iff τ a _).2 ⟨u, rfl⟩), hs]
    rfl
  let Φ : ((Fin 2 → V.Monomial) × (Fin 2 → Fin 2)) ≃ (Fin 2 → V.Monomial) × (Fin 2 → Fin 2) :=
    (Fin.revPerm.arrowCongr (Equiv.refl _)).prodCongr (Fin.revPerm.arrowCongr (Equiv.refl _))
  have hΦ : ∀ z, T (Φ z) = -T z := by
    rintro ⟨τ, a⟩
    have hΦe : Φ (τ, a) = (τ ∘ Fin.rev, a ∘ Fin.rev) := rfl
    rw [hΦe]
    have hfield : ∀ u p, (bfSlot (b := b) (G := G) (τ := τ ∘ Fin.rev) u p).field =
        (bfSlot (b := b) (G := G) (τ := τ) u.rev p).field := fun u p => rfl
    have hrev : ∀ (τ' : Fin 2 → V.Monomial) (a' : Fin 2 → Fin 2) u p u' p',
        bfLoop (b := b) (G := G) (τ' ∘ Fin.rev) (a' ∘ Fin.rev) (bfSlot u p) =
            some (bfSlot u' p') ↔
          bfLoop (b := b) (G := G) τ' a' (bfSlot u.rev p) = some (bfSlot u'.rev p') := by
      intro τ' a' u p u' p'
      simp only [bfLoop, bfSlot, Sum.elim_inl, Function.comp_apply, Fin.rev_rev]
      split_ifs <;>
        simp [Sigma.ext_iff, Fin.rev_eq_iff]
    have hval : ∀ τ' a', IsJoining V G τ' ([] : List (G.variables ι).Point) (bfLoop τ' a') →
        IsJoining V G (τ' ∘ Fin.rev) ([] : List (G.variables ι).Point)
          (bfLoop (τ' ∘ Fin.rev) (a' ∘ Fin.rev)) := by
      intro τ' a' hJ h h' hh
      obtain ⟨u, p, rfl⟩ := exists_eq_bfSlot h
      obtain ⟨u', p', rfl⟩ := exists_eq_bfSlot h'
      obtain ⟨hb, hc, hne⟩ := hJ _ _ ((hrev τ' a' u p u' p').1 hh)
      refine ⟨(hrev τ' a' u' p' u p).2 hb, hc, ?_⟩
      intro g g' hg hg'
      cases hg; cases hg'
      exact fun h => hne _ _ rfl rfl (congrArg Fin.rev h)
    by_cases hJ : IsJoining V G τ ([] : List (G.variables ι).Point) (bfLoop τ a)
    swap
    · simp only [T, if_neg hJ, neg_zero]
      refine if_neg fun hJ' => hJ ?_
      have h := hval _ _ hJ'
      rwa [show (τ ∘ Fin.rev) ∘ Fin.rev = τ from funext fun u => congrArg τ u.rev_rev,
        show (a ∘ Fin.rev) ∘ Fin.rev = a from funext fun u => congrArg a u.rev_rev] at h
    have hJ' := hval _ _ hJ
    have hint : hiddenFaceIntegral V G (τ ∘ Fin.rev) (bfLoop (τ ∘ Fin.rev) (a ∘ Fin.rev)) x v =
        hiddenFaceIntegral V G τ (bfLoop τ a) x v := by
      rw [hiddenFaceIntegral_bf (hlim 0) hJ', hiddenFaceIntegral_bf (hlim 0) hJ,
        collapseEdges_bfLoop, collapseEdges_bfLoop]
      simp [List.finRange, mul_comm]
    simp only [T, if_pos hJ, if_pos hJ', hint, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl _)) _ _ fun s => ?_
    have hse : (Fin.revPerm.arrowCongr (Equiv.refl _)) s = s ∘ Fin.rev := rfl
    rw [hse]
    have hiff : (Function.Bijective s ∧ ∀ u, w.get (s u) =
        (bfSlot (b := b) (G := G) (τ := τ ∘ Fin.rev) u ((a ∘ Fin.rev) u).rev.succ).field) ↔
        (Function.Bijective (s ∘ Fin.rev) ∧ ∀ u, w.get ((s ∘ Fin.rev) u) =
          (bfSlot (b := b) (G := G) (τ := τ) u (a u).rev.succ).field) := by
      refine and_congr (Function.Bijective.of_comp_iff s Fin.rev_bijective).symm
        ⟨fun h u => ?_, fun h u => ?_⟩
      · simpa [hfield] using h u.rev
      · simpa [hfield] using h u.rev
    by_cases hc : Function.Bijective s ∧ ∀ u, w.get (s u) =
        (bfSlot (b := b) (G := G) (τ := τ ∘ Fin.rev) u ((a ∘ Fin.rev) u).rev.succ).field
    · rw [if_pos hc, if_pos (hiff.1 hc)]
      have hs : (s 0).1 ≠ (s 1).1 := fun h => absurd (hc.1.1 (Fin.ext h)) (by decide)
      have hsign := sortingSign_bfLoop_rev n a (s := fun u => (s u.rev).1) (by simpa using hs.symm)
      simp only [Function.comp_def, Fin.rev_rev] at hsign
      simp [hbarMonomial, hsign, Function.comp_def]
    · rw [if_neg hc, if_neg (hiff.not.1 hc), neg_zero]
  have hsum := Equiv.sum_comp Φ T
  simp only [hΦ, Finset.sum_neg_distrib] at hsum
  rw [hT]
  have h2 : (2 : ℂ) • ∑ z, T z = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hsum]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The hidden faces of BF theory vanish for every gauge fixing. -/
theorem hiddenFacesVanish_bf_gaugeData {gf : GaugeFixing P} (c : ResidualBases gf)
    (b : Module.Basis ι ℝ 𝔤) : HiddenFacesVanish (Interaction.bf n P.M b) c.gaugeData :=
  hiddenFacesVanish_bf gf.isPropagator.1 b

end BVBFV
