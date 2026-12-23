import Canon.Bridge.Proofs.WRT.StarSurgery.Chain
import Canon.Bridge.Proofs.WRT.StarSurgery.LinkingForm
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The inertia of the model link of a Seifert manifold

Completing the squares from the ends of the chains turns the linking form of the model into a sum
of squares with the quotients of successive continuants as weights and minus the Euler number
`∑ Q / P` at the centre. When no continuant and not the Euler number vanishes, the form is
non-degenerate and its signature is the sum of the signs of the chains less that of the Euler
number.

## Main definitions

* `WRT.chainPivots`: the weights of a chain.

## Main results

* `WRT.sigma_of_isSeifertModel`: the indices of inertia.
-/

noncomputable section

open Finset Canon Matrix

namespace WRT

/-- The Euler number `∑ Q / P` of the chains. -/
def starEuler (cs : List (List ℤ)) : ℚ :=
  (cs.map fun c => (chainMatrix c 1 0 : ℚ) / chainMatrix c 0 0).sum

/-- The quotients of successive continuants of a chain. -/
def chainPivots : List ℤ → List ℚ
  | [] => []
  | c :: cs => (chainMatrix (c :: cs) 0 0 : ℚ) / chainMatrix cs 0 0 :: chainPivots cs

/-- There is a weight for each component of a chain. -/
@[simp]
theorem length_chainPivots : ∀ cs : List ℤ, (chainPivots cs).length = cs.length
  | [] => rfl
  | _ :: cs => congrArg (· + 1) (length_chainPivots cs)

/-- The weights of a chain without a vanishing continuant do not vanish. -/
theorem ne_zero_of_mem_chainPivots : ∀ {cs : List ℤ},
    (∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0) → ∀ d ∈ chainPivots cs, d ≠ 0
  | [], _, d, hd => by simp [chainPivots] at hd
  | c :: cs, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact div_ne_zero (Int.cast_ne_zero.2 (h _ List.suffix_rfl))
        (Int.cast_ne_zero.2 (h _ (List.suffix_cons c cs)))
    · exact ne_zero_of_mem_chainPivots (fun t ht => h t (ht.trans (List.suffix_cons c cs))) d hd

/-- The signs of the weights of a chain add up to its sign. -/
theorem sum_sign_chainPivots : ∀ cs : List ℤ,
    ((chainPivots cs).map fun d => ((SignType.sign d : SignType) : ℤ)).sum = chainSign cs
  | [] => rfl
  | c :: cs => by
    rw [chainPivots, List.map_cons, List.sum_cons, sum_sign_chainPivots cs, chainSign]
    congr 1
    rw [div_eq_mul_inv, sign_mul, Int.sign_mul, SignType.coe_mul]
    have h : ∀ z : ℤ, ((SignType.sign (z : ℚ) : SignType) : ℤ) = z.sign := fun z => by
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · simp [sign_neg (Int.cast_lt_zero.2 hz), Int.sign_eq_neg_one_of_neg hz]
      · simp
      · simp [sign_pos (Int.cast_pos.2 hz), Int.sign_eq_one_of_pos hz]
    have hi : ∀ x : ℚ, SignType.sign x⁻¹ = SignType.sign x := fun x => by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [sign_neg hx, sign_neg (inv_lt_zero.2 hx)]
      · simp
      · rw [sign_pos hx, sign_pos (inv_pos.2 hx)]
    rw [hi, h, h]

/-- Completing the squares along a chain. -/
theorem sum_chain_eq_sum_squares (X : ℕ → ℝ) : ∀ (cs : List ℤ),
    (∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0) → ∀ prev o : ℕ,
      (((chainNodes cs prev o).zip cs).map fun p =>
          (p.2 : ℝ) * X p.1.2 ^ 2 + 2 * X p.1.1 * X p.1.2).sum =
        (((chainNodes cs prev o).zip (chainPivots cs)).map fun p =>
          (p.2 : ℝ) * (X p.1.2 + X p.1.1 / p.2) ^ 2).sum -
          (((chainMatrix cs 1 0 : ℚ) / chainMatrix cs 0 0 : ℚ) : ℝ) * X prev ^ 2
  | [], _, _, _ => by simp [chainNodes, chainMatrix]
  | c :: cs, h, prev, o => by
    obtain ⟨h₁, h₂, -, -⟩ := chainMatrix_cons c cs
    have hP := h (c :: cs) List.suffix_rfl
    simp only [chainNodes, chainPivots, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [sum_chain_eq_sum_squares X cs (fun t ht => h t (ht.trans (List.suffix_cons c cs))) o
      (o + 1)]
    have hP' : (chainMatrix cs 0 0 : ℝ) ≠ 0 :=
      Int.cast_ne_zero.2 (h cs (List.suffix_cons c cs))
    have hP'' : (c : ℝ) * chainMatrix cs 0 0 - chainMatrix cs 1 0 ≠ 0 := by
      exact_mod_cast h₁ ▸ hP
    rw [h₁, h₂]
    push_cast
    generalize (((chainNodes cs o (o + 1)).zip (chainPivots cs)).map fun p =>
      (p.2 : ℝ) * (X p.1.2 + X p.1.1 / p.2) ^ 2).sum = S
    field_simp
    ring

/-- Completing the squares in the chains at a centre. -/
theorem sum_star_eq_sum_squares (X : ℕ → ℝ) : ∀ (cs : List (List ℤ)),
    (∀ c ∈ cs, ∀ t, t <:+ c → chainMatrix t 0 0 ≠ 0) → ∀ o : ℕ,
      (((starNodes cs o).zip cs.flatten).map fun p =>
          (p.2 : ℝ) * X p.1.2 ^ 2 + 2 * X p.1.1 * X p.1.2).sum =
        (((starNodes cs o).zip (cs.map chainPivots).flatten).map fun p =>
          (p.2 : ℝ) * (X p.1.2 + X p.1.1 / p.2) ^ 2).sum - (starEuler cs : ℝ) * X 0 ^ 2
  | [], _, _ => by simp [starNodes, starEuler]
  | c :: cs, h, o => by
    simp only [starNodes, List.flatten_cons, List.map_cons, starEuler, List.sum_cons]
    rw [List.zip_append (by simp), List.zip_append (by simp), List.map_append, List.map_append,
      List.sum_append, List.sum_append,
      sum_chain_eq_sum_squares X c (h c List.mem_cons_self) 0 (o + 1),
      sum_star_eq_sum_squares X cs (fun d hd => h d (List.mem_cons_of_mem _ hd)) (o + c.length),
      starEuler, Rat.cast_add]
    ring

/-- A sum over two lists as a sum over the indices. -/
theorem sum_zip_map_eq_sum_range {α β M : Type*} [AddCommMonoid M] (g : α × β → M) (a : α) (b : β) :
    ∀ (l : List α) (m : List β), l.length = m.length →
      ((l.zip m).map g).sum = ∑ i ∈ range m.length, g (l.getD i a, m.getD i b)
  | [], [], _ => by simp
  | x :: l, y :: m, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons, sum_range_succ',
      sum_zip_map_eq_sum_range g a b l m (Nat.succ.inj h), add_comm]
    rfl

/-- A sum over a list as a sum over the indices. -/
theorem sum_range_getD {α M : Type*} [AddCommMonoid M] (g : α → M) (a : α) : ∀ l : List α,
    ∑ i ∈ range l.length, g (l.getD i a) = (l.map g).sum
  | [] => by simp
  | x :: l => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_range_getD g a l,
      add_comm]
    rfl

/-- The weights of the model, the centre first. -/
def starWeights (cs : List (List ℤ)) : List ℚ :=
  -starEuler cs :: (cs.map chainPivots).flatten

/-- There is a weight for each strand. -/
theorem length_starWeights (cs : List (List ℤ)) :
    (starWeights cs).length = seifertStrands cs 0 := by
  have h : (cs.map chainPivots).flatten.length = cs.flatten.length := by
    simp [List.length_flatten, List.map_map, Function.comp_def]
  simp only [starWeights, seifertStrands, List.length_cons, h]
  omega

/-- **The inertia of the model.** -/
theorem sigma_of_isSeifertModel {L : SpatialFramedLink} {cs : List (List ℤ)}
    {e : Fin (seifertStrands cs 0) ≃ Fin L.numComponents} (hL : L.IsSeifertModel cs 0 e)
    (ht : ∀ c ∈ cs, ∀ t, t <:+ c → chainMatrix t 0 0 ≠ 0) (hH : starEuler cs ≠ 0) :
    L.sigmaPos + L.sigmaNeg = seifertStrands cs 0 ∧
      (L.sigmaPos : ℤ) - L.sigmaNeg =
        (cs.map chainSign).sum - ((SignType.sign (starEuler cs) : SignType) : ℤ) := by
  classical
  have hn : seifertStrands cs 0 = cs.flatten.length + 1 := by simp [seifertStrands]; omega
  set w : Fin (seifertStrands cs 0) → ℚ := fun p => (starWeights cs).getD p 0 with hw
  set par : ℕ → ℕ := fun p => ((starNodes cs 0).getD (p - 1) (0, 0)).1
  have hn0 : 0 < seifertStrands cs 0 := by omega
  have hlen : ((cs.map chainPivots).flatten).length = cs.flatten.length := by
    simp [List.length_flatten, List.map_map, Function.comp_def]
  have hpar : ∀ p : ℕ, 0 < p → p < seifertStrands cs 0 → par p < p := fun p hp hpn => by
    have hi : p - 1 < (starNodes cs 0).length := by
      rw [length_starNodes]; omega
    have h := (lt_of_mem_starNodes (List.getElem_mem hi)).1
    have h2 : ((starNodes cs 0)[p - 1]).2 = p := by
      have := List.getElem_map (f := Prod.snd) (l := starNodes cs 0) (i := p - 1)
        (h := by rw [List.length_map]; exact hi)
      simp only [map_snd_starNodes, List.getElem_range'] at this
      omega
    simp only [par, List.getD_eq_getElem _ _ hi]
    omega
  have hw0 : ∀ p, w p ≠ 0 := fun p => by
    have hp : (p : ℕ) < (starWeights cs).length := by rw [length_starWeights]; exact p.2
    simp only [hw, List.getD_eq_getElem _ _ hp]
    rcases List.mem_cons.1 (List.getElem_mem hp) with h | h
    · rw [h]; exact neg_ne_zero.2 hH
    · obtain ⟨l, hl, hd⟩ := List.mem_flatten.1 h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
      exact ne_zero_of_mem_chainPivots (ht c hc) _ hd
  -- the change of variables
  let T : (Fin (seifertStrands cs 0) → ℝ) →ₗ[ℝ] Fin (seifertStrands cs 0) → ℝ :=
    { toFun := fun y p => if h : 0 < (p : ℕ) then
          y p + y ⟨par p, (hpar p h p.2).trans p.2⟩ / (w p : ℝ) else y p
      map_add' := fun y z => funext fun p => by
        simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a y => funext fun p => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    funext ⟨p, hp⟩
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      have h := congrFun hy ⟨p, hp⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at h
      split_ifs at h with h0
      · rw [ih (par p) (hpar p h0 hp) ((hpar p h0 hp).trans hp)] at h
        simpa using h
      · exact h
  let E : (Fin L.numComponents → ℝ) ≃ₗ[ℝ] Fin (seifertStrands cs 0) → ℝ :=
    (LinearEquiv.funCongrLeft ℝ ℝ e).trans (LinearEquiv.ofInjectiveEndo T hT)
  have hequiv : (IntegralForm.realForm L.linkingMatrix).Equivalent
      (QuadraticMap.weightedSumSquares ℝ fun p => (w p : ℝ)) := by
    refine ⟨⟨E, fun x => ?_⟩⟩
    set X : ℕ → ℝ := fun p => if h : p < seifertStrands cs 0 then x (e ⟨p, h⟩) else 0
    rw [realForm_linkingMatrix_of_isSeifertModel hL x X (fun a => dif_pos a.2),
      sum_star_eq_sum_squares X cs ht 0, QuadraticMap.weightedSumSquares_apply,
      sum_zip_map_eq_sum_range _ (0, 0) 0 _ _ (by simp [hlen]), hlen]
    have hXp : ∀ p (hp : p < seifertStrands cs 0), X p = x (e ⟨p, hp⟩) := fun p hp => dif_pos hp
    set G : ℕ → ℝ := fun p => if 0 < p then
      ((starWeights cs).getD p 0 : ℝ) * (X p + X (par p) / (starWeights cs).getD p 0) ^ 2
      else (-starEuler cs : ℚ) * X 0 ^ 2
    have hG : ∀ p : Fin (seifertStrands cs 0), (w p : ℝ) • (E x p * E x p) = G p := fun p => by
      show (w p : ℝ) • (T (fun q => x (e q)) p * T (fun q => x (e q)) p) = G p
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, G, smul_eq_mul]
      split_ifs with h0
      · rw [hXp _ p.2, hXp _ ((hpar p h0 p.2).trans p.2)]
        simp only [hw, Fin.eta]
        ring
      · have hp : p = ⟨0, hn0⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
        subst hp
        rw [hXp _ hn0]
        simp [hw, starWeights, sq]
    show ∑ p, (w p : ℝ) • (E x p * E x p) = _
    rw [sum_congr rfl fun p _ => hG p, Fin.sum_univ_eq_sum_range G,
      hn, sum_range_succ',
      sub_eq_add_neg]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
    · have hi' : i < (starNodes cs 0).length := by simpa using mem_range.1 hi
      have h2 : ((starNodes cs 0)[i]).2 = i + 1 := by
        have := List.getElem_map (f := Prod.snd) (l := starNodes cs 0) (i := i)
          (h := by rw [List.length_map]; exact hi')
        simp only [map_snd_starNodes, List.getElem_range'] at this
        omega
      simp [G, starWeights, par, List.getElem?_eq_getElem hi', h2]
    · simp [G]
  have hw' : ∀ p, (w p : ℝ) ≠ 0 := fun p => Rat.cast_ne_zero.2 (hw0 p)
  rw [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg, hequiv.sigPos_eq, hequiv.sigNeg_eq,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    Set.toFinset_ofPred]
  refine ⟨?_, ?_⟩
  · rw [← card_union_of_disjoint (disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1 h2), ← filter_or,
      filter_true_of_mem fun p _ => (lt_or_gt_of_ne (hw' p)).symm, card_univ, Fintype.card_fin]
  · rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    have hs : ∀ p, ((if 0 < (w p : ℝ) then 1 else 0 : ℕ) : ℤ) -
        ((if (w p : ℝ) < 0 then 1 else 0 : ℕ) : ℤ) =
          ((SignType.sign ((starWeights cs).getD p 0) : SignType) : ℤ) := fun p => by
      rcases lt_or_gt_of_ne (hw0 p) with h | h
      · rw [sign_neg h, if_neg (by exact_mod_cast h.le.not_gt), if_pos (by exact_mod_cast h)]
        simp
      · rw [sign_pos h, if_pos (by exact_mod_cast h), if_neg (by exact_mod_cast h.le.not_gt)]
        simp
    rw [sum_congr rfl fun p _ => hs p,
      Fin.sum_univ_eq_sum_range fun p =>
        ((SignType.sign ((starWeights cs).getD p 0) : SignType) : ℤ),
      hn, sum_range_succ']
    simp only [starWeights, List.getD_cons_succ, List.getD_cons_zero, Left.sign_neg,
      SignType.coe_neg]
    rw [sub_eq_add_neg]
    congr 1
    rw [← hlen, sum_range_getD (fun d : ℚ => ((SignType.sign d : SignType) : ℤ)) 0,
      List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    simpa [Function.comp_def] using sum_sign_chainPivots c

end WRT

end
