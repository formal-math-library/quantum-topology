/-
The states of BF-like theories as exponentials of formal series in `ħ`.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.ValueProduct
import Canon.Lemmas.FieldTheoryResults.BVBFV.ConnectedState
import Canon.Lemmas.FieldTheoryResults.BVBFV.FreeTheory
import Mathlib.RingTheory.HahnSeries.HEval

/-!
# States as exponentials of series in `ħ`

If every interaction vertex has at least three fields, the connected Feynman graphs on given fields
add up to a formal series in `ħ`.  The state with the vertex variable set to one is the torsion
half-density times the exponential of these series and of the free action of the residual fields.

## Main results

* `FieldTheoryResults.BVBFV.hasWeightBound_connectedGraphSum`: the number of vertices of a connected graph is
  bounded by its power of `ħ`.
* `FieldTheoryResults.BVBFV.isSummedState_iff_exp_connectedGraphSum`: **the state as a series in `ħ`.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace QuantisationTheory.BVBFV.Union

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- Real multiples. -/
theorem SumsTo.smul {x : StateRing} {y : LaurentSeries ℂ} (r : ℝ) (h : SumsTo x y) :
    SumsTo (r • x) (algebraMap ℝ (LaurentSeries ℂ) r * y) := fun e => by
  have hr : ∀ K, (PowerSeries.coeff K (r • x)).coeff e = r • (PowerSeries.coeff K x).coeff e :=
    fun K => rfl
  refine ⟨(h e).1.subset fun K hK => right_ne_zero_of_smul ((hr K).symm.trans_ne hK), ?_⟩
  simp only [hr]
  rw [← smul_finsum, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, (h e).2]
  rfl

/-- Finite sums. -/
theorem SumsTo.sum {α : Type*} {s : Finset α} {x : α → StateRing} {y : α → LaurentSeries ℂ}
    (h : ∀ a ∈ s, SumsTo (x a) (y a)) : SumsTo (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sumsTo_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Powers. -/
theorem SumsTo.pow {x : StateRing} {y : LaurentSeries ℂ} (hx : HasOrderBound 0 x)
    (h : SumsTo x y) (m : ℕ) : HasOrderBound 0 (x ^ m) ∧ SumsTo (x ^ m) (y ^ m) := by
  induction m with
  | zero =>
    have h1 : HasOrderBound 0 (1 : StateRing) := by simpa using hasOrderBound_algebraMap 1
    exact ⟨by simpa using h1, by simpa using sumsTo_intCast 1⟩
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ⟨by simpa using ih.1.mul hx, ih.2.mul ih.1 hx h⟩

/-- **The value at one of an exponential** of a series that starts with a vertex. -/
theorem SumsTo.exp {x : StateRing} {y : LaurentSeries ℂ} (hx : HasOrderBound 0 x)
    (h0 : PowerSeries.constantCoeff x = 0) (h : SumsTo x y) :
    HasOrderBound 0 ((PowerSeries.exp (LaurentPolynomial ℂ)).subst x) ∧
      SumsTo ((PowerSeries.exp (LaurentPolynomial ℂ)).subst x)
        (PowerSeries.heval y (PowerSeries.exp ℂ)) := by
  have hx0 {m K : ℕ} (hK : K < m) : PowerSeries.coeff K (x ^ m) = 0 :=
    PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 h0) m) K hK
  have hxe {m K : ℕ} {e : ℤ} (he : 2 * e < m) : (PowerSeries.coeff K (x ^ m)).coeff e = 0 := by
    by_contra hne
    have h1 := (h.pow hx m).1 K e hne
    rw [hx0 (by omega)] at hne
    exact hne rfl
  have hye {m : ℕ} {e : ℤ} (he : 2 * e < m) : (y ^ m).coeff e = 0 := by
    rw [((h.pow hx m).2 e).2]
    exact finsum_eq_zero_of_forall_eq_zero fun K => hxe he
  have hy : 0 < y.orderTop := by
    rcases ho : y.orderTop with _ | g
    · exact WithTop.coe_lt_top 0
    · refine WithTop.coe_lt_coe.2 (lt_of_not_ge fun hg => HahnSeries.coeff_orderTop_ne ho ?_)
      simpa using hye (m := 1) (e := g) (by push_cast; omega)
  have hN {m : ℕ} {e : ℤ} (hm : m ∉ Finset.range ((2 * e).toNat + 1)) : 2 * e < m := by
    rw [Finset.mem_range] at hm
    omega
  have hL (K : ℕ) (e : ℤ) :
      (PowerSeries.coeff K ((PowerSeries.exp (LaurentPolynomial ℂ)).subst x)).coeff e =
        ∑ m ∈ Finset.range ((2 * e).toNat + 1),
          (m.factorial : ℂ)⁻¹ * (PowerSeries.coeff K (x ^ m)).coeff e := by
    have hs (m : ℕ) : (PowerSeries.coeff m (PowerSeries.exp (LaurentPolynomial ℂ)) •
        PowerSeries.coeff K (x ^ m)).coeff e =
          (m.factorial : ℂ)⁻¹ * (PowerSeries.coeff K (x ^ m)).coeff e := by
      rw [PowerSeries.coeff_exp, smul_eq_mul, ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, Algebra.smul_def]
      simp
    rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' h0),
      finsum_eq_sum_of_support_subset (s := Finset.range (K + 1)) _ fun m hm => ?_,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    · refine Finset.sum_congr_of_eq_on_inter (fun m _ hm => ?_) (fun m _ hm => ?_) fun m _ _ => hs m
      · rw [hs, hxe (hN hm), mul_zero]
      · rw [hx0 (by simpa using hm)]
        exact mul_zero _
    · rw [Finset.coe_range, Set.mem_Iio]
      by_contra hlt
      exact hm (by simp only [hx0 (show K < m by omega), smul_zero])
  have hR (e : ℤ) : (PowerSeries.heval y (PowerSeries.exp ℂ)).coeff e =
      ∑ m ∈ Finset.range ((2 * e).toNat + 1), (m.factorial : ℂ)⁻¹ * (y ^ m).coeff e := by
    rw [PowerSeries.heval_apply, HahnSeries.SummableFamily.coeff_hsum]
    simp only [HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hy]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range ((2 * e).toNat + 1)) _ fun m hm =>
      not_not.1 fun hn => hm ?_]
    · exact Finset.sum_congr rfl fun m _ => by simp
    · simp only [HahnSeries.coeff_smul, hye (hN hn), smul_zero]
  refine ⟨fun K e hK => ?_, fun e => ⟨((Finset.range ((2 * e).toNat + 1)).finite_toSet.biUnion
    fun m _ => ((h.pow hx m).2 e).1).subset fun K hK => ?_, ?_⟩⟩
  · rw [hL] at hK
    obtain ⟨m, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
    exact (h.pow hx m).1 K e (right_ne_zero_of_mul hne)
  · rw [Set.mem_ofPred_eq, hL] at hK
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
    exact Set.mem_biUnion hm (right_ne_zero_of_mul hne)
  · simp only [hL]
    rw [hR, finsum_sum_comm _ _ fun m _ => ((h.pow hx m).2 e).1.subset fun K hK =>
      right_ne_zero_of_mul hK]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [((h.pow hx m).2 e).2, mul_finsum]

/-- The value at one of the exponential of a functional. -/
theorem isValueAtOne_exponential {G : GradedSpace.{0}} {w : G.Point → ℕ}
    {F : List G.Point → StateRing} {f : List G.Point → LaurentSeries ℂ} (hb : HasWeightBound w 0 F)
    (h : IsValueAtOne F f) (hF : F [] = 0) (hf : f [] = 0) :
    HasWeightBound w 0 (exponential F hF) ∧ IsValueAtOne (exponential F hF) (exponential f hf) := by
  have hp : ∀ m, HasWeightBound w 0 (BVBFV.pow F m) ∧
      IsValueAtOne (BVBFV.pow F m) (BVBFV.pow f m) := fun m => by
    induction m with
    | zero =>
      refine ⟨hasWeightBound_one, fun l => ?_⟩
      suffices key : SumsTo (one l) (one l) from key
      rw [one, one]
      split
      exacts [by simpa using sumsTo_intCast 1, sumsTo_zero]
    | succ m ih => exact ⟨add_zero (0 : ℤ) ▸ hb.mul ih.1, isValueAtOne_mul hb ih.1 h ih.2⟩
  refine ⟨fun l => HasOrderBound.sum fun m _ => ((hp m).1 l).smul _, fun l =>
    SumsTo.sum fun m _ => ?_⟩
  rw [Algebra.smul_def (A := LaurentSeries ℂ)]
  exact SumsTo.smul _ ((hp m).2 l)

end QuantisationTheory.BVBFV.Union

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV _root_.BVBFV.FeynmanGraph Supplements QuantisationTheory.BVBFV
open QuantisationTheory.BVBFV.Union ResidualSpace

section

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W : ResidualSpace P}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- The half-edges of a graph are the two halves of each edge and one leaf for each residual
field. -/
theorem card_halfEdge {k : ℕ} {l : List (W.fields ι).Point}
    {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration) :
    Fintype.card (FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l)) =
      2 * Γ.edges.length + l.countP fun x => (CompositeIndex.block? x.1).isNone := by
  classical
  have h1 : (Finset.univ.filter fun h => (Γ.partner h).isSome).card = 2 * Γ.edges.length := by
    have hn : (Γ.edges.flatMap fun e => [e.1, e.2]).Nodup := by
      have h := W.nodup_flatMap_parts δ
      rw [flatMap_parts] at h
      refine List.Nodup.of_map (Sum.inr : _ → Γ.ActionFactor) ?_
      rw [List.map_flatMap]
      exact (List.nodup_append.1 (List.nodup_append.1 h).1).2.1
    rw [show (Finset.univ.filter fun h => (Γ.partner h).isSome) =
        (Γ.edges.flatMap fun e => [e.1, e.2]).toFinset by ext h; simp [isSome_partner_iff],
      List.toFinset_card_of_nodup hn]
    simp [mul_comm]
  have h2 : (Finset.univ.filter fun h => ¬(Γ.partner h).isSome).card =
      l.countP fun x => (CompositeIndex.block? x.1).isNone := by
    refine (Fintype.card_subtype _).symm.trans ((Fintype.card_congr ((Equiv.subtypeEquivRight
      fun h => by simp).trans δ.1)).trans ((Fintype.card_subtype _).trans ?_))
    rw [Finset.card_def, Finset.filter_val, Fin.univ_def]
    simp only [Multiset.filter_coe, Multiset.coe_card]
    conv_rhs => rw [← List.ofFn_get l, List.ofFn_eq_map, List.countP_map]
    rw [← List.countP_eq_length_filter]
    exact List.countP_congr fun a _ => by simp
  rw [← h1, ← h2, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- **The number of vertices of a connected graph is bounded by its power of `ħ`** if every
interaction vertex has at least three fields. -/
theorem hasWeightBound_connectedGraphSum (hV : ∀ t, 3 ≤ V.arity t) :
    HasWeightBound variableWeight 0 (connectedGraphSum W V) := by
  intro l K e he
  rw [connectedGraphSum, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨Γ, -, hΓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul he)
  split at hΓ
  swap
  · exact absurd rfl hΓ
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hΓ
  obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΓ
  rw [ResidualSpace.graphWeight, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hδ
  have hE := (ite_ne_right_iff.1 hδ).1
  have hc := card_halfEdge δ
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma] at hc
  simp only [Fintype.card_fin] at hc
  rw [← Nat.cast_sum] at hE
  have h3 : K * 3 ≤ ∑ v, V.arity (Γ.monomial v) := by
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun v => V.arity (Γ.monomial v)) 3
      fun v _ => hV _
  obtain ⟨r, hr⟩ : ∃ r, r = l.countP fun x => (CompositeIndex.block? x.1).isNone := ⟨_, rfl⟩
  have hw : (l.map variableWeight).sum = r + ∑ b, (boundaryWord l b).2.length :=
    hr ▸ (sum_variableWeight l).trans (congrArg _ (sum_length_blockAt W.gaugeData l).symm)
  rw [← hr] at hc
  omega

end

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {W : ResidualSpace P} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V : BFLikeTheory (n + 1) P.M (1 : ι → ℤ)}

/-- **The state as a formal series in `ħ`.**  Let `S` be the sum of the free action of the residual
fields and of the connected Feynman graphs, on given fields a formal Laurent series in `ħ`.  The
state is the torsion half-density, one factor for each field component, times `exp S`. -/
theorem isSummedState_iff_exp_connectedGraphSum (hV : ∀ t, 3 ≤ V.arity t)
    {ψ : List (W.fields ι).Point → LaurentSeries ℂ} : W.IsSummedState V ψ ↔
      ∃ z e S, W.HasTorsion (hbarMonomial z e) ∧
        IsValueAtOne (W.freeAction ι + connectedGraphSum W V) S ∧ ∀ l, ψ l =
          HahnSeries.single e z ^ Fintype.card ι * PowerSeries.heval (S []) (PowerSeries.exp ℂ) *
            exponential (fun l => if l.length = 0 then 0 else S l) rfl l := by
  have hA : HasWeightBound variableWeight 0 (W.freeAction ι + connectedGraphSum W V) := fun l =>
    HasOrderBound.add (by rw [freeAction_eq]; exact hasWeightBound_residualAction W l)
      (hasWeightBound_connectedGraphSum hV l)
  have key {S : List (W.fields ι).Point → LaurentSeries ℂ} (z : ℂ) (e : ℤ)
      (hS : IsValueAtOne (W.freeAction ι + connectedGraphSum W V) S) :
      IsValueAtOne (fun l => PowerSeries.C (hbarMonomial z e ^ Fintype.card ι) *
        (PowerSeries.exp (LaurentPolynomial ℂ)).subst (connectedGraphSum W V []) *
          exponential (fun l => if l.length = 0 then 0 else
            W.freeAction ι l + connectedGraphSum W V l) rfl l)
        fun l => HahnSeries.single e z ^ Fintype.card ι *
          PowerSeries.heval (S []) (PowerSeries.exp ℂ) *
            exponential (fun l => if l.length = 0 then 0 else S l) rfl l := by
    have h0 : (W.freeAction ι + connectedGraphSum W V) [] = connectedGraphSum W V [] :=
      (congrArg (· + _) (W.freeAction_nil ι)).trans (zero_add _)
    have h1 := SumsTo.exp (y := S []) (by simpa using hasWeightBound_connectedGraphSum hV [])
      constantCoeff_connectedGraphSum_nil (h0 ▸ hS [])
    have hb : HasWeightBound variableWeight 0 fun l => if l.length = 0 then 0 else
        W.freeAction ι l + connectedGraphSum W V l := fun l => by
      dsimp only
      split
      exacts [hasOrderBound_zero _, hA l]
    have h2 := isValueAtOne_exponential hb (f := fun l => if l.length = 0 then 0 else S l)
      (fun l => by
        show SumsTo _ _
        dsimp only
        split
        exacts [sumsTo_zero, hS l]) rfl rfl
    have h3 : IsValueAtOne (fun l => (PowerSeries.exp (LaurentPolynomial ℂ)).subst
        (connectedGraphSum W V []) * exponential (fun l => if l.length = 0 then 0 else
          W.freeAction ι l + connectedGraphSum W V l) rfl l) _ := fun l =>
      SumsTo.mul h1.1 (h2.1 l) h1.2 (h2.2 l)
    have h4 := h3.monomial_smul (z ^ Fintype.card ι) (Fintype.card ι * e)
    rw [← hbarMonomial_pow] at h4
    refine fun l => ?_
    have h5 := h4 l
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, HahnSeries.single_pow, nsmul_eq_mul] using h5
  constructor
  · rintro ⟨Ψ, hΨ, hψ⟩
    obtain ⟨T, hT, h⟩ := isState_iff_exp_connectedGraphSum.1 hΨ
    obtain ⟨z, e, rfl, -⟩ := hasTorsion_iff.1 hT
    obtain ⟨S, hS⟩ := exists_isValueAtOne hA
    obtain rfl := funext h
    exact ⟨z, e, S, hT, hS, congrFun (FreeModel.isValueAtOne_unique hψ (key z e hS))⟩
  · rintro ⟨z, e, S, hT, hS, h⟩
    obtain rfl := funext h
    exact ⟨_, isState_iff_exp_connectedGraphSum.2 ⟨_, hT, fun l => rfl⟩, key z e hS⟩

end FieldTheoryResults.BVBFV
