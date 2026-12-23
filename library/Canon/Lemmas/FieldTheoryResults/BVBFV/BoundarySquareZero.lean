/-
The boundary operator of an interacting theory squares to zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Probe.Forms
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SquareKernel
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.StateSymmetry
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.Lemmas.FieldTheoryResults.BVBFV.SquareOnProbe
import Canon.Lemmas.FieldTheoryResults.BVBFV.WordValue

/-!
# `Ω ∘ Ω = 0` on functionals of composite boundary fields

For a theory with master equation, without loops and with vanishing hidden faces, `Ω ∘ Ω` kills
every state with test coordinates.  By induction on the list of boundary fields its kernel kills
these states as functionals of one further composite field, and these separate the words: the
kernel is zero on all functionals symmetric in the letters.

## Main results

* `FieldTheoryResults.BVBFV.coeff_squareValue_eq_zero`: the kernel of the square vanishes.
* `FieldTheoryResults.BVBFV.boundaryOperator_boundaryOperator_eq_zero`: the square is zero.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

section Divisions

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] {p : W.Point → Prop} {a : R}

/-- If only the division at `A | B` of `A ++ B` is not divisible by `a`, where `B` are the marked
entries, the sum over the divisions is congruent to it. -/
theorem dvd_splitSum_append_sub {A B : List W.Point} (hB : ∀ x ∈ B, p x)
    {Φ : List W.Point → List W.Point → R} (h₁ : ∀ S T, (∃ x ∈ S, p x) → a ∣ Φ S T)
    (h₂ : ∀ S T, S.Sublist A → S ≠ A → a ∣ Φ S T) :
    a ∣ splitSum Φ (A ++ B) - Φ A B := by
  induction A generalizing Φ with
  | nil =>
    clear h₂
    rw [List.nil_append]
    induction B generalizing Φ with
    | nil => simp
    | cons x B ih =>
      have hx : p x := hB x List.mem_cons_self
      have hfirst : a ∣ splitSum (fun S T => Φ (x :: S) T) B := by
        refine List.dvd_sum fun y hy => ?_
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
        exact dvd_mul_of_dvd_right (h₁ _ _ ⟨x, List.mem_cons_self, hx⟩) _
      have hsecond := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
        (Φ := fun S T => koszulSign R (W.degree x.1) (W.listDegree S) * Φ S (x :: T))
        fun S T hS => dvd_mul_of_dvd_right (h₁ S _ hS) _
      rw [splitSum_cons, show Φ [] (x :: B) =
        koszulSign R (W.degree x.1) (W.listDegree []) * Φ [] (x :: B) by
          simp [GradedSpace.listDegree, koszulSign], add_sub_assoc]
      exact dvd_add hfirst hsecond
  | cons x A ih =>
    rw [List.cons_append, splitSum_cons]
    have hfirst := ih (Φ := fun S T => Φ (x :: S) T)
      (fun S T ⟨y, hy, hp⟩ => h₁ _ _ ⟨y, List.mem_cons_of_mem _ hy, hp⟩)
      fun S T hS hne => h₂ _ _ (hS.cons_cons x) fun e => hne (List.cons.inj e).2
    have hlen : ∀ S : List W.Point, S.Sublist A → S ≠ x :: A := fun S hS e => by
      have := hS.length_le
      rw [e] at this
      simp at this
    have hlast : a ∣ koszulSign R (W.degree x.1) (W.listDegree A) * Φ A (x :: B) :=
      dvd_mul_of_dvd_right
        (h₂ A _ (List.sublist_cons_self x A) (hlen A (List.Sublist.refl A))) _
    have hsecond := ih
      (Φ := fun S T => koszulSign R (W.degree x.1) (W.listDegree S) * Φ S (x :: T))
      (fun S T hS => dvd_mul_of_dvd_right (h₁ S _ hS) _)
      fun S T hS _ => dvd_mul_of_dvd_right (h₂ S _ (hS.cons x) (hlen S hS)) _
    rw [add_sub_right_comm]
    exact dvd_add hfirst ((dvd_sub_left hlast).1 hsecond)

end Divisions

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}
  (hn : n ≠ 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V c.gaugeData)

/-- The data of the composite boundary fields of a gauge fixing. -/
abbrev fieldData : GaugeData n P.M P.N :=
  c.gaugeData.boundaryData gf.propagator

section Probe

variable {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}

variable (V) in
/-- The state with test coordinates `L` as a functional of the composite boundary fields. -/
def testState (L : List ((probeData c inA hp β).variables ι).Point) :
    List ((fieldData c).variables ι).Point → StateRing := fun m =>
  feynmanState V (probeData c inA hp β) P.orientation P.boundaryOrientation
    (m.map (boundaryInclusion (probeData c inA hp β) (probeData c inA hp β).eta) ++ L)

variable (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))

omit [Fintype ι] [DecidableEq ι] in
include hβ in
/-- The state with test coordinates is formal in the composite fields. -/
theorem testState_mem (L : List ((probeData c inA hp β).variables ι).Point) :
    testState c V L ∈ formalFunctionals ((fieldData c).variables ι) StateRing ∧
      IsWordSymmetric (fieldData c) (testState c V L) := by
  have hG := isStokesGaugeData_probeData c (inA := inA) (hp := hp) hβ
  exact ⟨mem_formalFunctionals_inclusion_append _
      (feynmanState_mem_formalFunctionals hG.deg_le (feynmanStateConverges_probeData c hβ V)) L,
    isWordSymmetric_inclusion_append _
      (isWordSymmetric_feynmanState V _ hG.deg_le P.orientation P.boundaryOrientation) L⟩

include hn hcme hV hhidden hβ in
/-- If the kernel vanishes on the proper sublists it kills the states with test coordinates. -/
theorem coeff_squareValue_testState {K : ℕ}
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
    {U : List ((fieldData c).variables ι).Point}
    (ih : ∀ U' : List ((fieldData c).variables ι).Point, U'.Sublist U → U' ≠ U →
      ∀ g ∈ formalFunctionals ((fieldData c).variables ι) StateRing,
        IsWordSymmetric (fieldData c) g → ∀ i ≤ K, PowerSeries.coeff i
          (squareValue (fieldData c) P.isClopen_aPart V P.boundaryOrientation K U' g) = 0)
    {L : List ((probeData c inA hp β).variables ι).Point}
    (hL : ∀ x ∈ L, CompositeIndex.block? x.1 = none) {i : ℕ} (hi : i ≤ K) :
    PowerSeries.coeff i (squareValue (fieldData c) P.isClopen_aPart V P.boundaryOrientation K U
      (testState c V L)) = 0 := by
  have hG := isStokesGaugeData_probeData c (inA := inA) (hp := hp) hβ
  have hψ : feynmanState V (probeData c inA hp β) P.orientation P.boundaryOrientation ∈
      formalFunctionals ((probeData c inA hp β).variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (feynmanStateConverges_probeData c hβ V)
  let incl := boundaryInclusion (ι := ι) (probeData c inA hp β) (probeData c inA hp β).eta
  let Φ : List ((probeData c inA hp β).variables ι).Point →
      List ((probeData c inA hp β).variables ι).Point → StateRing := fun S T =>
    squareValue (probeData c inA hp β) P.isClopen_aPart V P.boundaryOrientation K S fun m =>
      feynmanState V (probeData c inA hp β) P.orientation P.boundaryOrientation (m ++ T)
  have hpow : ∀ {f : StateRing}, (∀ i ≤ K, PowerSeries.coeff i f = 0) →
      (PowerSeries.X : StateRing) ^ (K + 1) ∣ f := fun h =>
    PowerSeries.X_pow_dvd_iff.2 fun i hi => h i (Nat.le_of_lt_succ hi)
  have hdvd := dvd_splitSum_append_sub (a := (PowerSeries.X : StateRing) ^ (K + 1))
    (A := U.map incl) (B := L) (Φ := Φ)
    (p := fun x : ((probeData c inA hp β).variables ι).Point => CompositeIndex.block? x.1 = none) hL
    (fun S T hS => by
      simp only [Φ, dvd_zero,
        squareValue_eq_zero_of_mem V (probeData c inA hp β) P.isClopen_aPart _ K hS])
    (fun S T hS hne => ?_)
  · have htop : (PowerSeries.X : StateRing) ^ (K + 1) ∣ splitSum Φ (U.map incl ++ L) :=
      hpow fun j hj => by
        rw [← coeff_boundaryOperator_boundaryOperator (probeData c inA hp β) P.isClopen_aPart V hn
          P.boundaryOrientation hψ hj]
        exact coeff_boundaryOperator_boundaryOperator_probeData c hn hcme hV hhidden hβ hβ0 j _
    have h := PowerSeries.X_pow_dvd_iff.1 ((dvd_sub_right htop).1 hdvd) i (Nat.lt_succ_of_le hi)
    have e := squareValue_inclusion V (probeData c inA hp β) P.isClopen_aPart
      P.boundaryOrientation K U
      fun m => feynmanState V (probeData c inA hp β) P.orientation P.boundaryOrientation (m ++ L)
    simp only [Φ] at h
    rw [e] at h
    exact h
  · obtain ⟨U', hU', rfl⟩ := List.sublist_map_iff.1 hS
    refine hpow fun j hj => ?_
    simp only [Φ]
    rw [squareValue_inclusion V (probeData c inA hp β) P.isClopen_aPart _ K U']
    exact ih U' hU' (fun e => hne (e ▸ rfl)) _
      (mem_formalFunctionals_inclusion_append (probeData c inA hp β) hψ T)
      (isWordSymmetric_inclusion_append (probeData c inA hp β)
        (isWordSymmetric_feynmanState V (probeData c inA hp β) hG.deg_le P.orientation
            P.boundaryOrientation) T) j hj

end Probe

omit [Fintype ι] [DecidableEq ι] in
/-- A word with a letter twice is not seen if its fields are odd. -/
theorem eq_zero_of_not_nodup {g : List ((fieldData c).variables ι).Point → StateRing}
    (hg : IsWordSymmetric (fieldData c) g) {inA : Bool} {R : {I : List ι // I ≠ []}} {q : ℕ}
    (hodd : Odd (if inA then (n : ℤ) - 1 else 1)) (hR : ¬R.1.Nodup)
    (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q) :
    g [wordPoint (G := fieldData c) inA R q α] = 0 := by
  obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.2 hR
  obtain ⟨t, ht⟩ : ∃ t, R.1.Perm (x :: x :: t) := by
    obtain ⟨t, ht⟩ := (List.duplicate_iff_sublist.1 hx).exists_perm_append
    exact ⟨t, ht⟩
  obtain ⟨u, hu⟩ := exists_sign_wordPoint (G := fieldData c) (R := ⟨x :: x :: t, by simp⟩) ht inA
  rw [hu q α g hg]
  refine mul_eq_zero_of_right _ ?_
  have h := hg [] [] inA [] t x x q α
  simp only [List.nil_append] at h
  rw [show koszulSign StateRing (if inA then (n : ℤ) - 1 else 1)
    (if inA then (n : ℤ) - 1 else 1) = -1 by
      rw [koszulSign, Int.negOnePow_odd _ (hodd.mul hodd)]; simp, neg_one_mul] at h
  have h2 := add_eq_zero_iff_eq_neg.2 h
  rw [← two_smul ℝ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

include hn hcme hV hhidden in
/-- The constants have a probe that the kernel kills. -/
theorem exists_constantProbe {K : ℕ} {U : List ((fieldData c).variables ι).Point}
    (ih : ∀ U' : List ((fieldData c).variables ι).Point, U'.Sublist U → U' ≠ U →
      ∀ g ∈ formalFunctionals ((fieldData c).variables ι) StateRing,
        IsWordSymmetric (fieldData c) g → ∀ i ≤ K, PowerSeries.coeff i
          (squareValue (fieldData c) P.isClopen_aPart V P.boundaryOrientation K U' g) = 0)
    {p : List (StateRing × List ((fieldData c).variables ι).Point)}
    (hpv : ∀ g, squareValue (fieldData c) P.isClopen_aPart V P.boundaryOrientation K U g =
      listKernelValue p g) :
    ∃ ψ ∈ formalFunctionals ((fieldData c).variables ι) StateRing,
      IsWordSymmetric (fieldData c) ψ ∧ PowerSeries.coeff 0 (ψ []) ≠ 0 ∧
      (∀ inA J q α, PowerSeries.coeff 0 (ψ [wordPoint (G := fieldData c) inA J q α]) = 0) ∧
      ∀ j ≤ K, PowerSeries.coeff j (listKernelValue p ψ) = 0 := by
  have hβ : ∀ t : Fin 0, Manifold.IsSmoothForm (𝓡∂ (n + 1))
      ((fun t => t.elim0 : ∀ t : Fin 0, (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (Fin.elim0 t)]→L[ℝ] ℝ) t) := fun t => t.elim0
  refine ⟨testState c V (inA := fun _ => true) (hp := fun t => t.elim0)
    (β := fun t : Fin 0 => t.elim0) [], (testState_mem c hβ []).1, (testState_mem c hβ []).2,
    ?_, fun inA J q α => ?_, fun j hj => ?_⟩
  · exact (coeff_zero_feynmanState_empty P.orientation P.boundaryOrientation).trans_ne one_ne_zero
  · exact coeff_zero_eq_zero_of_not_perm c true (fun t => t.elim0) (fun t => t.elim0)
      (Fin.elim0 : Fin 0 → ι) α fun h => J.2 h.2.eq_nil
  · rw [← hpv]
    exact coeff_squareValue_testState c hn hcme hV hhidden hβ (fun t => t.elim0) ih
      (fun x hx => absurd hx List.not_mem_nil) hj

include hn hcme hV hhidden in
/-- The words have probes that the kernel kills and that separate their forms. -/
theorem eq_zero_of_wordProbes {K : ℕ} {U : List ((fieldData c).variables ι).Point}
    (ih : ∀ U' : List ((fieldData c).variables ι).Point, U'.Sublist U → U' ≠ U →
      ∀ g ∈ formalFunctionals ((fieldData c).variables ι) StateRing,
        IsWordSymmetric (fieldData c) g → ∀ i ≤ K, PowerSeries.coeff i
          (squareValue (fieldData c) P.isClopen_aPart V P.boundaryOrientation K U' g) = 0)
    {p : List (StateRing × List ((fieldData c).variables ι).Point)}
    (hpv : ∀ g, squareValue (fieldData c) P.isClopen_aPart V P.boundaryOrientation K U g =
      listKernelValue p g)
    (inA : Bool) (R : {I : List ι // I ≠ []}) (q : ℕ) :
    (∀ g ∈ formalFunctionals ((fieldData c).variables ι) StateRing,
      IsWordSymmetric (fieldData c) g → ∀ α,
        g [wordPoint (G := fieldData c) inA R q α] = 0) ∨
      ∀ v : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q,
        (∀ L ψ, IsProbe (fieldData c) inA R q L ψ →
          (∀ j ≤ K, PowerSeries.coeff j (listKernelValue p ψ) = 0) → L v = 0) → v = 0 := by
  by_cases hR : Even (if inA then (n : ℤ) - 1 else 1) ∨ R.1.Nodup
  swap
  · rw [not_or, Int.not_even_iff_odd] at hR
    exact .inl fun g _ hg α => eq_zero_of_not_nodup c hg hR.1 hR.2 α
  refine .inr fun v hv => ?_
  by_cases hq : q ≤ n
  swap
  · refine Subtype.ext (funext fun y => ?_)
    exact ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin n))
      (by rw [finrank_euclideanSpace_fin]; omega) _
  obtain ⟨r, R', hR'⟩ : ∃ r, ∃ R' : Fin (r + 1) → ι, R.1 = List.ofFn R' := by
    obtain ⟨_ | ⟨a, l⟩, hl⟩ := R
    · exact absurd rfl hl
    · exact ⟨l.length, (a :: l).get, (List.ofFn_get _).symm⟩
  have hinj : Even (if inA then (n : ℤ) - 1 else 1) ∨ Function.Injective R' :=
    hR.imp_right fun h => List.nodup_ofFn.1 (hR' ▸ h)
  have hs : IsClopen (bif inA then P.aPart else P.aPartᶜ) := by
    cases inA
    · exact P.isClopen_aPart.compl
    · exact P.isClopen_aPart
  have hqd : q + (n - q) = n := by omega
  refine Subtype.ext (P.eq_zero_of_forall_partProbe_prod hs hqd r v.2 fun f hf β hβ hβ0 => ?_)
  have hd : n - q ≤ n := Nat.sub_le n q
  have hsm := isSmoothForm_wordTestForm (fun i => (hf i).1) hβ
  set Λ := testList c inA (wordTestDegree_le (n - q) r hd) (wordTestForm f β) R'
  have hΛ := block_testList c inA (wordTestDegree_le (n - q) r hd) (wordTestForm f β) R'
  obtain ⟨hψ, hψw⟩ := testState_mem c (V := V) hsm Λ
  obtain ⟨w, hw0, hval⟩ := exists_coeff_zero_wordList c inA hd f β R' hR' (V := V)
    (fun i => (hf i).1) hβ hqd hinj
  let J := fun α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q =>
    Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms (J := 𝓡 n) α.1
      fun y => (∏ i, f i (P.incl y)) • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β y)
  have hJ : ∀ α, PowerSeries.coeff 0
      (testState c V Λ [wordPoint (G := fieldData c) inA R q α]) = J α • w := hval
  let L : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q →ₗ[ℝ] ℝ :=
    { toFun := J
      map_add' := fun α α' => by
        refine smul_left_injective ℝ hw0 ((hJ (α + α')).symm.trans ?_)
        exact ((congrArg _ (hψ.1 [] [] (Sum.inr (inA, R, q)) α α')).trans (map_add _ _ _)).trans
          ((congrArg₂ (· + ·) (hJ α) (hJ α')).trans (add_smul _ _ _).symm)
      map_smul' := fun a α => by
        refine smul_left_injective ℝ hw0 ((hJ (a • α)).symm.trans ?_)
        exact ((congrArg _ (hψ.2.1 [] [] (Sum.inr (inA, R, q)) a α)).trans
          (LinearMap.map_smul_of_tower _ a _)).trans
            ((congrArg (a • ·) (hJ α)).trans (smul_assoc _ _ _).symm) }
  refine hv L (testState c V Λ) ⟨hψ, hψw, ?_, ⟨w, hw0, hJ⟩, fun inA' S q' α hne => ?_⟩
    fun j hj => ?_
  · refine coeff_zero_eq_zero_of_residual _ _ ?_ hΛ
    simp [Λ, testList]
  · by_cases hperm : inA' = inA ∧ S.1.Perm R.1
    · refine coeff_zero_eq_zero_of_degree c inA _ _ R' α ?_
      rw [sum_wordTestDegree]
      have : q' ≠ q := fun e => hne ⟨hperm.1, hperm.2, e⟩
      omega
    · exact coeff_zero_eq_zero_of_not_perm c inA _ _ R' α (hR' ▸ hperm)
  · rw [← hpv]
    refine coeff_squareValue_testState c hn hcme hV hhidden hsm (fun t y hy => ?_) ih hΛ hj
    have hy' : y ∉ (bif inA then P.aPart else P.aPartᶜ) := hy
    exact pullback_wordTestForm (fun i => (hf i).2 y hy') (hβ0 y hy') t

include hn hcme hV hhidden in
/-- **The kernel of the square vanishes** without residual fields. -/
theorem coeff_squareValue_eq_zero {K : ℕ} (U : List ((fieldData c).variables ι).Point)
    {g : List ((fieldData c).variables ι).Point → StateRing}
    (hg : g ∈ formalFunctionals ((fieldData c).variables ι) StateRing)
    (hw : IsWordSymmetric (fieldData c) g) {i : ℕ} (hi : i ≤ K) :
    PowerSeries.coeff i
      (squareValue (fieldData c) P.isClopen_aPart V P.boundaryOrientation K U g) = 0 := by
  induction hlen : U.length using Nat.strong_induction_on generalizing U g i with
  | _ k ihk =>
  subst hlen
  have ih : ∀ U' : List ((fieldData c).variables ι).Point, U'.Sublist U → U' ≠ U →
      ∀ g ∈ formalFunctionals ((fieldData c).variables ι) StateRing,
        IsWordSymmetric (fieldData c) g → ∀ i ≤ K, PowerSeries.coeff i
          (squareValue (fieldData c) P.isClopen_aPart V P.boundaryOrientation K U' g) = 0 :=
    fun U' hU' hne g hg hw i hi =>
      ihk _ (hU'.length_le.lt_of_ne fun e => hne (hU'.eq_of_length e)) U' hg hw hi rfl
  obtain ⟨p, hp, hpv⟩ :=
    exists_combination_squareValue V (fieldData c) P.isClopen_aPart P.boundaryOrientation K U
  rw [hpv]
  exact coeff_listKernelValue_eq_zero_of_probes p hp
    (exists_constantProbe c hn hcme hV hhidden ih hpv)
    (eq_zero_of_wordProbes c hn hcme hV hhidden ih hpv) g hg hw hi

include hn hcme hV hhidden in
/-- **The boundary operator squares to zero** on the formal functionals of composite boundary
fields symmetric in their letters. -/
theorem boundaryOperator_boundaryOperator_eq_zero
    {F : List ((fieldData c).variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((fieldData c).variables ι) StateRing)
    (hFw : IsWordSymmetric (fieldData c) F) :
    boundaryOperator V (fieldData c) P.boundaryOrientation
      (boundaryOperator V (fieldData c) P.boundaryOrientation F) = 0 :=
  funext fun l => PowerSeries.ext fun j =>
    (coeff_boundaryOperator_boundaryOperator_eq_zero V (fieldData c) P.isClopen_aPart
      P.boundaryOrientation j hn
      (fun U _ hg hw _ hi => coeff_squareValue_eq_zero c hn hcme hV hhidden U hg hw hi)
      hF hFw le_rfl l).trans (map_zero _).symm

end FieldTheoryResults.BVBFV
