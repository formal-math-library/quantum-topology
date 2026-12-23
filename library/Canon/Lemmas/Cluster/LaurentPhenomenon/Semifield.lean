import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.Cluster.LaurentPhenomenon.Generic

/-!
# The Laurent phenomenon for seeds with coefficients in a semifield

A seed with coefficients in a semifield is lifted to a pattern with one more frozen label for
every exchangeable one, whose row of exponents is the identity matrix. The columns are then
independent, so the variables of the lifted seeds are Laurent polynomials, and setting the
frozen variables to `1` gives back the variables of the given seeds.

* `Cluster.SemifieldSeed.mem_laurentRing_of_reachable`: the variables of a seed reached from `S`
  are Laurent polynomials in the cluster of `S`.
-/

namespace Cluster

namespace LaurentPhenomenon

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {P : Type*} [CommGroup P] {A : Type*} [CommRing A] {K : Type*} [Field K]
  {R : CoeffRule P A} {f : A →+* K}

/-- A sequence of mutations may be followed by one more. -/
theorem Path.concat {w : List n} {k : n} {S T U : Seed n m P K} (h : Path R f w S T)
    (h' : T.IsStep R f k U) : Path R f (w ++ [k]) S U := by
  induction w generalizing S with
  | nil =>
    obtain rfl : T = S := h
    exact ⟨U, h', rfl⟩
  | cons i w ih =>
    obtain ⟨V, hV, hw⟩ := h
    exact ⟨V, hV, ih hw⟩

/-- The hypotheses on a seed are kept along a sequence of mutations. -/
theorem Path.isGood [IsDomain A] {w : List n} {S T : Seed n m P K} (h : Path R f w S T)
    (hS : S.IsGood f) : T.IsGood f := by
  induction w generalizing S with
  | nil =>
    obtain rfl : T = S := h
    exact hS
  | cons i w ih =>
    obtain ⟨V, hV, hw⟩ := h
    exact ih hw (hS.step hV)

end LaurentPhenomenon

/-- The matrix mutation in the form used by the patterns of `Cluster.LaurentPhenomenon`. -/
theorem abs_mul_add_mul_abs_ediv_two_eq (b c : ℤ) :
    (|b| * c + b * |c|) / 2 = max b 0 * max c 0 - max (-b) 0 * max (-c) 0 := by
  rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc <;>
    simp [abs_of_nonneg, abs_of_nonpos, hb, hc]
  all_goals omega

namespace SemifieldSeed

open ClusterAlgebra LaurentPhenomenon AddMonoidAlgebra FurtherTheorems.LaurentPhenomenon

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient rule of a semifield: `p ↦ p ⊕ 1` and the inclusion in the group ring. -/
noncomputable def semifieldRule (P : Type*) [CoefficientSemifield P] :
    CoeffRule P (MonoidAlgebra ℤ P) where
  h p := p + 1
  h_inv p := by
    rw [CoefficientSemifield.add_mul, mul_inv_cancel, one_mul, add_comm]
  ψ := (Units.map (MonoidAlgebra.of ℤ P)).comp toUnits.toMonoidHom
  add_ne_zero p q h := by
    have h1 := congrArg (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)) h
    simp at h1

omit [DecidableEq ι] in
/-- The variables of a seed reached from `S` are Laurent polynomials, with coefficients in the
group ring of the semifield, in the cluster of `S`. -/
theorem mem_laurentRing_of_reachable [DecidableEq ι] {S T : SemifieldSeed P F ι}
    (h : Reachable S T) (i : ι) : T.x i ∈ S.laurentRing := by
  classical
  have hinj : Function.Injective (algebraMap (MonoidAlgebra ℤ P) F) :=
    S.algebraicIndependent.algebraMap_injective
  have : IsDomain (MonoidAlgebra ℤ P) := hinj.isDomain _
  let A := MonoidAlgebra ℤ P
  let L := AddMonoidAlgebra A (ι ⊕ ι → ℤ)
  let K := FractionRing L
  let f : A →+* K := scalars ι ι A
  let R := semifieldRule P
  -- the lifted seed
  let S' : Seed ι ι P K :=
    genericSeed A ⟨S.y, fun j => Sum.elim (fun l => S.B l j) (Pi.single j 1)⟩
  have hev : S'.ev f = algebraMap L K := genericSeed_ev _
  have hgood : S'.IsGood f := by
    refine isGood_genericSeed ?_ fun c hc => ?_
    · obtain ⟨d, hd, hs⟩ := S.skewSymmetrizable
      exact Data.valid_of_skewSymmetrizable hd (fun j => S.B_self j) hs
    · funext j
      simpa [Pi.single_apply] using hc (Sum.inr j)
  -- setting the frozen variables to `1`
  let SF : Seed ι ι P F :=
    { D := S'.D
      X := Sum.elim (fun l => Units.mk0 (S.x l) (S.algebraicIndependent.ne_zero l)) 1 }
  let π : L →+* F := SF.ev (algebraMap A F)
  have hπ : ∀ r : L, π r ∈ S.laurentRing := ev_mem SF fun l => by
    rcases l with l | l
    · exact ⟨Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩
    · simp [SF, one_mem]
  have key : ∃ (w : List ι) (T' : Seed ι ι P K), Path R f w S' T' ∧ T'.D.y = T.y ∧
      (∀ j l, T'.D.col j (Sum.inl l) = T.B l j) ∧ (∀ l, T'.X (Sum.inr l) = S'.X (Sum.inr l)) ∧
      ∀ (l : ι) (r : L), algebraMap L K r = T'.X (Sum.inl l) → π r = T.x l := by
    induction h with
    | refl =>
      refine ⟨[], S', rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun l r hr => ?_⟩
      have : r = single (Pi.single (Sum.inl l) 1) 1 := IsFractionRing.injective L K hr
      rw [this, show π _ = _ from SF.ev_single_single _ _]
      rfl
    | @tail U U' _ hstep ih =>
      obtain ⟨k, rfl⟩ := hstep
      obtain ⟨w, U₁, hw, hy, hB, hfr, hx⟩ := ih
      obtain ⟨U₂, hU₂⟩ := U₁.exists_isStep R (hw.isGood hgood).injective k
      refine ⟨w ++ [k], U₂, hw.concat hU₂, ?_, ?_, fun l => ?_, fun l r hr => ?_⟩
      · funext j
        simp only [hU₂.data, Data.mut, mutate, hy, hB]
        rfl
      · intro j l
        simp only [hU₂.data, Data.mut, mutCol, mutate, matrixMutation, Matrix.of_apply, id_eq,
          Sum.inl.injEq, hB]
        by_cases hj : j = k
        · simp [hj]
        · by_cases hl : l = k
          · simp [hl, hj]
          · rw [if_neg hj, if_neg hl, if_neg (by tauto), abs_mul_add_mul_abs_ediv_two_eq]
      · rw [hU₂.others _ (by simp), hfr]
      · by_cases hl : l = k
        · subst hl
          -- Laurent polynomials for the old variables
          have hold : ∀ a, ∃ r : L, algebraMap L K r = U₁.X a ∧
              π r = Sum.elim U.x (fun _ => 1) a := by
            intro a
            obtain ⟨r, hr⟩ := hw.mem_range hgood a
            rw [hev] at hr
            rcases a with a | a
            · exact ⟨r, hr, hx a r hr⟩
            · refine ⟨single (Pi.single (Sum.inr a) 1) 1, ?_, ?_⟩
              · rw [hfr]
                rfl
              · rw [show π _ = _ from SF.ev_single_single _ _]
                simp [SF]
          choose q hq hq' using hold
          have h0 : ∀ a : A, π (single 0 a) = algebraMap A F a := fun a => by
            rw [show π _ = _ from SF.ev_single _ _ _]
            simp
          have h2 := map_mul_map hU₂ π hq hr
          simp only [h0, hq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, one_pow,
            Finset.prod_const_one, mul_one, hB, hy] at h2
          have hne : U.x l ≠ 0 := U.algebraicIndependent.ne_zero l
          change π r = Function.update U.x l (U.exchangeVariable l) l
          rw [Function.update_self]
          refine mul_left_cancel₀ hne ?_
          rw [h2, exchangeVariable]
          have hc : ∀ q : P, algebraMap A F ((R.ψ q : Aˣ) : A) = coeff q := fun q => rfl
          have hh : (coeff (R.h (U.y l)) : F) ≠ 0 := ((Group.isUnit _).map coeff).ne_zero
          have hinv : (coeff (R.h (U.y l))⁻¹ : F) = (coeff (R.h (U.y l)))⁻¹ := by
            refine eq_inv_of_mul_eq_one_left ?_
            rw [← map_mul, inv_mul_cancel, map_one]
          simp only [hc, map_mul, Units.val_mul, hinv]
          have hh' : (coeff (U.y l + 1) : F) ≠ 0 := hh
          rw [show R.h (U.y l) = U.y l + 1 from rfl]
          field_simp
        · change π r = Function.update U.x k _ l
          rw [Function.update_of_ne hl]
          exact hx l r (by rw [hr, hU₂.others _ (by simpa using hl)])
  obtain ⟨w, T', hw, -, -, -, hx⟩ := key
  obtain ⟨r, hr⟩ := hw.mem_range hgood (Sum.inl i)
  rw [hev] at hr
  exact hx i r hr ▸ hπ r

end SemifieldSeed

end Cluster
