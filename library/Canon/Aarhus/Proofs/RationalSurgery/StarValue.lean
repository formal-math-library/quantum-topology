/-
The value of the Århus integral of a rational surgery on a star.
-/
import Canon.Aarhus.Proofs.RationalSurgery.TreeLink
import Canon.Aarhus.Proofs.RationalSurgery.TreeValue
import Canon.Lemmas.Aarhus.StarMatrix

/-!
# The value of a surgery on a star

A rational surgery on an unknot with `n` meridians, the unknot framed `b` and the meridians with
the coefficients `p_i / q_i`, has with `E = b - ∑ q_i / p_i ≠ 0` as value the pairing of
`Ω_0 ^ (2 - n) ∏ Ω_i`, at the centre and at the ends of the chains of the continued fractions,
with a matrix that is a multiple of `E⁻¹` of rank one plus one that is diagonal at these colours.
This is the computation of Bar-Natan and Lawrence for a Seifert fibred space.

## Main results

* `Aarhus.signedWheels_eq_of_perm`: equal factors cancel.
* `Aarhus.treeMatrix_submatrix_star`, `Aarhus.signedWheels_tree_star`: the tree of a star.
* `Aarhus.exists_isSurgery_star`, `Aarhus.firstHomologyOrder_star`: the tree and the homology.
* `Aarhus.exists_eq_starValue`: the value.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Kontsevich Matrix GradedCompletion

/-- A colour among both the wheels elements and the inverses cancels. -/
theorem signedWheels_eq_of_perm {p : ℕ} {pos neg pos' neg' : List (Colour p)}
    (h : (pos ++ neg').Perm (pos' ++ neg)) :
    signedWheels pos neg = signedWheels pos' neg' := by
  have hcancel : ∀ l : List (Colour p),
      (l.map (wheelsColour ℂ)).prod * (l.map (invWheelsColour ℂ)).prod = 1 := fun l => by
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
        ← mul_assoc _ (invWheelsColour ℂ c), (commute_coloured _ (invWheelsColour ℂ c)).eq,
        mul_assoc, ih, mul_one, wheelsColour_mul_invWheelsColour]
  have h' := List.Perm.prod_eq' (h.map (wheelsColour ℂ))
    (List.pairwise_of_forall fun _ _ => commute_coloured _ _)
  simp only [List.map_append, List.prod_append] at h'
  calc signedWheels pos neg
      = signedWheels pos neg *
          ((neg'.map (wheelsColour ℂ)).prod * (neg'.map (invWheelsColour ℂ)).prod) := by
        rw [hcancel, mul_one]
    _ = ((pos.map (wheelsColour ℂ)).prod * (neg'.map (wheelsColour ℂ)).prod) *
          ((neg.map (invWheelsColour ℂ)).prod * (neg'.map (invWheelsColour ℂ)).prod) := by
        rw [signedWheels]
        simp only [mul_assoc]
        rw [← mul_assoc (neg.map (invWheelsColour ℂ)).prod,
          (commute_coloured (neg.map (invWheelsColour ℂ)).prod _).eq, mul_assoc]
    _ = ((pos'.map (wheelsColour ℂ)).prod * (neg'.map (invWheelsColour ℂ)).prod) *
          ((neg.map (wheelsColour ℂ)).prod * (neg.map (invWheelsColour ℂ)).prod) := by
        rw [h', (commute_coloured (neg.map (invWheelsColour ℂ)).prod _).eq]
        simp only [mul_assoc]
        rw [← mul_assoc (neg.map (wheelsColour ℂ)).prod,
          (commute_coloured (neg.map (wheelsColour ℂ)).prod _).eq, mul_assoc]
    _ = signedWheels pos' neg' := by rw [hcancel, mul_one, signedWheels]

variable {n : ℕ} {l : Fin n → ℕ}

/-- The label of a vertex of a star of chains. -/
def starLabel : StarIndex l → Option (Fin n × ℕ)
  | Sum.inl _ => none
  | Sum.inr ⟨i, k⟩ => some (i, k)

/-- The neighbour towards the centre. -/
def starParent (z : (i : Fin n) × Fin (l i + 1)) : StarIndex l :=
  Fin.cases (Sum.inl ()) (fun k => Sum.inr ⟨z.1, k.castSucc⟩) z.2

/-- Labels separate vertices. -/
theorem starLabel_injective : Function.Injective (starLabel (l := l)) := by
  rintro (⟨⟩ | ⟨i, k⟩) (⟨⟩ | ⟨i', k'⟩) h
  · rfl
  · simp [starLabel] at h
  · simp [starLabel] at h
  · obtain ⟨rfl, hk⟩ : i = i' ∧ (k : ℕ) = k' := by simpa [starLabel] using h
    rw [Fin.ext hk]

/-- The label of a parent. -/
theorem starLabel_starParent (i : Fin n) (k : Fin (l i + 1)) :
    starLabel (starParent ⟨i, k⟩) = starPred (i, (k : ℕ)) := by
  induction k using Fin.cases with
  | zero => simp [starParent, starLabel, starPred]
  | succ k => simp [starParent, starLabel, starPred]

variable {N : ℕ} {par : (j : Fin N) → Fin (j.val + 1)} (e : StarIndex l ≃ Fin (N + 1))
  (he0 : e (Sum.inl ()) = 0)
  (hpar : ∀ z, ∃ j, j.succ = e (Sum.inr z) ∧ parentOf par j = e (starParent z))

include he0 hpar in
/-- Parent and child in the numbering of a star. -/
theorem exists_parent_iff (x y : StarIndex l) :
    (∃ j, j.succ = e x ∧ parentOf par j = e y) ↔ ∃ z, x = Sum.inr z ∧ starParent z = y := by
  constructor
  · rintro ⟨j, hj, hy⟩
    rcases x with ⟨⟩ | z
    · exact absurd (hj.trans he0) (Fin.succ_ne_zero j)
    · obtain ⟨j', hj', hy'⟩ := hpar z
      obtain rfl := Fin.succ_injective _ (hj'.trans hj.symm)
      exact ⟨z, rfl, e.injective (hy'.symm.trans hy)⟩
  · rintro ⟨z, rfl, rfl⟩
    exact hpar z

include he0 hpar in
/-- **The tree of a star** has its matrix. -/
theorem treeMatrix_submatrix_star (b : ℤ) (a : (i : Fin n) → Fin (l i + 1) → ℤ)
    (a' : Fin (N + 1) → ℤ) (ha' : ∀ x, a' (e x) = Sum.elim (fun _ => b) (fun z => a z.1 z.2) x) :
    (treeMatrix par a').submatrix e e = starMatrix b a := by
  classical
  ext x y
  simp only [submatrix_apply, treeMatrix, of_apply, e.injective.eq_iff, exists_or,
    exists_parent_iff e he0 hpar, ha']
  rcases x with ⟨⟩ | ⟨i, k⟩ <;> rcases y with ⟨⟩ | ⟨i', k'⟩
  · simp [starMatrix]
  · induction k' using Fin.cases <;> simp [starMatrix, starColumn, starParent]
  · induction k using Fin.cases <;> simp [starMatrix, starColumn, starParent]
  · by_cases hi : i = i'
    · subst hi
      by_cases hk : k = k'
      · subst hk
        simp [starMatrix, chain]
      · have hiff : ∀ u v : Fin (l i + 1),
            ((∃ z, (Sum.inr ⟨i, u⟩ : StarIndex l) = Sum.inr z ∧
              starParent z = Sum.inr ⟨i, v⟩) ↔ (v : ℕ) + 1 = u) := fun u v => by
          induction u using Fin.cases with
          | zero => simp [starParent]
          | succ u => simp [starParent, Fin.ext_iff, eq_comm]
        rw [if_neg (by simpa using hk)]
        simp only [hiff]
        simp only [starMatrix, fromBlocks_apply₂₂, blockDiagonal'_apply_eq, chain, of_apply,
          if_neg hk]
        exact if_congr or_comm rfl rfl
    · rw [if_neg (by simp [hi]), if_neg]
      · simp [starMatrix, blockDiagonal'_apply_ne _ _ _ hi]
      · rintro (⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩) <;> cases Sum.inr.inj hz
        · induction k using Fin.cases <;> simp_all [starParent]
        · induction k' using Fin.cases <;> simp_all [starParent]

include he0 hpar in
/-- **The wheels of a star**: two at the centre, one at every end and `n` inverses at the
centre. -/
theorem signedWheels_tree_star :
    signedWheels (treePos N) (treeNeg par) =
      signedWheels (0 :: 0 :: List.ofFn fun i => e (Sum.inr ⟨i, Fin.last (l i)⟩))
        (List.replicate n 0) := by
  refine signedWheels_eq_of_perm (Multiset.coe_eq_coe.1 ?_)
  set P : Fin (N + 1) → Multiset (Fin (N + 1)) := Fin.cases 0 fun j => {parentOf par j}
  have hP : ∀ z, P (e (Sum.inr z)) = {e (starParent z)} := fun z => by
    obtain ⟨j, hj, hy⟩ := hpar z
    rw [← hj, ← hy]
    simp [P]
  have hall : ((List.finRange (N + 1) : List _) : Multiset (Fin (N + 1))) =
      {0} + ∑ i, ((∑ k : Fin (l i), {e (Sum.inr ⟨i, k.castSucc⟩)}) +
        {e (Sum.inr ⟨i, Fin.last (l i)⟩)}) := by
    rw [show ((List.finRange (N + 1) : List _) : Multiset (Fin (N + 1))) =
        ∑ v, {v} from (Finset.sum_multiset_singleton (Finset.univ : Finset (Fin (N + 1)))).symm,
      ← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [Fintype.univ_punit, Finset.sum_singleton, Fin.sum_univ_castSucc]
    rw [show e (Sum.inl PUnit.unit) = 0 from he0]
  have hsucc : ((List.finRange N).map Fin.succ : Multiset (Fin (N + 1))) =
      ∑ i, ((∑ k : Fin (l i), {e (Sum.inr ⟨i, k.castSucc⟩)}) +
        {e (Sum.inr ⟨i, Fin.last (l i)⟩)}) := by
    refine add_left_cancel (a := ({0} : Multiset (Fin (N + 1)))) (Eq.trans ?_ hall)
    rw [List.finRange_succ, ← Multiset.cons_coe, Multiset.singleton_add]
  have hparents : ((List.finRange N).map (parentOf par) : Multiset (Fin (N + 1))) =
      ∑ i : Fin n, ({0} + ∑ k : Fin (l i), {e (Sum.inr ⟨i, k.castSucc⟩)}) := by
    have h1 : ((List.finRange N).map (parentOf par) : Multiset (Fin (N + 1))) = ∑ v, P v := by
      rw [Fin.sum_univ_succ]
      simp only [P, Fin.cases_zero, Fin.cases_succ, zero_add]
      rw [Finset.sum_eq_multiset_sum, Fin.univ_val_map, List.ofFn_eq_map, Multiset.sum_coe]
      induction List.finRange N <;> simp [← Multiset.cons_coe, ← Multiset.singleton_add, *]
    rw [h1, ← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [Fintype.univ_punit, Finset.sum_singleton, Fin.sum_univ_succ, hP]
    rw [show e (Sum.inl PUnit.unit) = 0 from he0]
    simp [P, starParent, he0]
  have hrep : ((List.replicate n 0 : List (Fin (N + 1))) : Multiset (Fin (N + 1))) =
      ∑ _i : Fin n, {0} := by
    simp [Multiset.nsmul_singleton, Multiset.coe_replicate]
  have hleaf : ((List.ofFn fun i => e (Sum.inr ⟨i, Fin.last (l i)⟩) : List _) :
      Multiset (Fin (N + 1))) = ∑ i : Fin n, {e (Sum.inr ⟨i, Fin.last (l i)⟩)} := by
    rw [List.ofFn_eq_map, ← Multiset.map_coe, ← Multiset.sum_map_singleton (Multiset.map _ _),
      Multiset.map_map]
    rfl
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, treePos, treeNeg,
    hleaf, hrep, hparents]
  rw [hall, hsucc, Finset.sum_add_distrib, Finset.sum_add_distrib]
  abel

section value

variable {H₀ : ChordDiagram.Space.Completed ℂ 2}
  (hH : ∀ d, (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
    (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
      (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
        ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)
  (hI : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (b : ℤ), ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
            ChordDiagram.Space.Completed.connectedSum (Fin.last n)
              (framedIntegral.expTheta ((b : ℂ) / 2))
              (ChordDiagram.Space.Completed.graft i (ChordDiagram.Space.Completed.connectedSum 0
                (Ring.inverse (finalFramedIntegral hump 0)) H₀) (framedLinkIntegral L)))

include hI in
/-- **Expansion of a star**: a surgery on a star with the coefficients `(b; p_i / q_i)` is the
surgery on a framed tree of the chains of the continued fractions. -/
theorem exists_isSurgery_star (b : ℤ) (p q : Fin n → ℤ) (hp : ∀ i, p i ≠ 0)
    (hpq : ∀ i, IsCoprime (p i) (q i))
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (hL : IsTreeLink (ChordDiagram.Space.Completed.connectedSum 0
      (Ring.inverse (finalFramedIntegral hump 0)) H₀) (fun _ : Fin n => 0) L)
    (T : Knot.Tube L.toSphere) (hT : T.IsZeroFramed) {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (Fin.cases b p)
      (Fin.cases 1 q) M.orientation) :
    ∃ (l : Fin n → ℕ) (a : (i : Fin n) → Fin (l i + 1) → ℤ) (N : ℕ)
      (par : (j : Fin N) → Fin (j.val + 1)) (e : StarIndex l ≃ Fin (N + 1))
      (L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (N + 1)) (a' : Fin (N + 1) → ℤ),
      (∀ i, IsChainSolvable (a i)) ∧
        (∀ i, chainState (a i) 0 0 = p i ∧ chainState (a i) 1 0 = q i ∨
          chainState (a i) 0 0 = -p i ∧ chainState (a i) 1 0 = -q i) ∧
        e (Sum.inl ()) = 0 ∧
        (∀ z, ∃ j, j.succ = e (Sum.inr z) ∧ parentOf par j = e (starParent z)) ∧
        (∀ x, a' (e x) = Sum.elim (fun _ => b) (fun z => a z.1 z.2) x) ∧
        IsTreeLink (ChordDiagram.Space.Completed.connectedSum 0
          (Ring.inverse (finalFramedIntegral hump 0)) H₀) par L₂ ∧
        Kirby.IsSurgery (Knot.IntFramedLink.toSphere ⟨L₂, a'⟩) M.carrier M.orientation := by
  classical
  choose l a hreg hfrac using fun i => exists_solvable_chain_fraction (p i) (q i) (hp i) (hpq i)
  have hes : ∀ i, contFrac (List.ofFn (a i)) =
      (chainState (a i) 0 0, chainState (a i) 1 0) := fun i => contFrac_ofFn (a i)
  obtain ⟨N, par, lbl, L₂, T₂, hL₂, hinj, h0, hran, hparN, hT₂, hM₂⟩ :=
    hasStarPresentation_of_le hI (hasStarPresentation_zero _ b (fun i => List.ofFn (a i)) p q
      (fun i => by rw [hes]; exact hfrac i) hL T hT hM) l
      (fun i => Or.inl (by simp))
  have hsur : ∀ x : StarIndex l, ∃ v, lbl v = starLabel x := by
    rintro (⟨⟩ | ⟨i, k⟩)
    · exact ⟨0, h0⟩
    · exact (hran i k).2 (Nat.lt_succ_iff.1 k.isLt)
  choose g hg using hsur
  have hbij : Function.Bijective g := by
    refine ⟨fun x y h => starLabel_injective (by rw [← hg x, ← hg y, h]), fun v => ?_⟩
    rcases hv : lbl v with - | ⟨i, k⟩
    · exact ⟨Sum.inl (), hinj ((hg _).trans hv.symm)⟩
    · exact ⟨Sum.inr ⟨i, ⟨k, Nat.lt_succ_of_le ((hran i k).1 ⟨v, hv⟩)⟩⟩,
        hinj ((hg _).trans hv.symm)⟩
  set e := Equiv.ofBijective g hbij
  have he : ∀ x, lbl (e x) = starLabel x := hg
  have he0 : e (Sum.inl ()) = 0 := hinj ((he _).trans h0.symm)
  have hpar : ∀ z, ∃ j, j.succ = e (Sum.inr z) ∧ parentOf par j = e (starParent z) := by
    rintro ⟨i, k⟩
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2
      (fun h : e (Sum.inr ⟨i, k⟩) = 0 => Sum.inr_ne_inl (e.injective (h.trans he0.symm)))
    obtain ⟨x, hx, hx'⟩ := hparN j
    refine ⟨j, hj, hinj ?_⟩
    rw [hj, he] at hx
    obtain rfl : (i, (k : ℕ)) = x := Option.some.inj hx
    rw [hx', he, starLabel_starParent]
  set a' : Fin (N + 1) → ℤ := fun v => Sum.elim (fun _ => b) (fun z => a z.1 z.2) (e.symm v)
  have ha' : ∀ x, a' (e x) = Sum.elim (fun _ => b) (fun z => a z.1 z.2) x := fun x => by
    simp [a']
  have hcoeff : ∀ v, starCoeff b (fun i => List.ofFn (a i)) l (lbl v) = (a' v, 1) := fun v => by
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [he, ha']
    rcases x with ⟨⟩ | ⟨i, k⟩
    · rfl
    · simp only [starLabel, starCoeff, Sum.elim_inr]
      have hk : (k : ℕ) < (List.ofFn (a i)).length := List.length_ofFn.symm ▸ k.isLt
      split_ifs with hkl
      · rw [List.getD_eq_getElem _ 0 hk, List.getElem_ofFn]
      · rw [List.drop_eq_getElem_cons hk, List.getElem_ofFn,
          List.drop_of_length_le (by simp; have := k.isLt; omega)]
        simp [contFrac]
  have hsurg : Kirby.IsSurgery (Knot.IntFramedLink.toSphere ⟨L₂, a'⟩) M.carrier M.orientation := by
    have h := hM₂.isSurgery_toSphere hT₂ (fun v => by rw [hcoeff])
    simpa only [hcoeff] using h
  exact ⟨l, a, N, par, e, L₂, a', hreg, hfrac, he0, hpar, ha', hL₂, hsurg⟩

/-- The determinant of an expanded star is `±E ∏ p_i`. -/
theorem natAbs_det_star {N : ℕ} {par : (j : Fin N) → Fin (j.val + 1)} (b : ℤ) {p q : Fin n → ℤ}
    (e : StarIndex l ≃ Fin (N + 1)) (he0 : e (Sum.inl ()) = 0)
    (hpar : ∀ z, ∃ j, j.succ = e (Sum.inr z) ∧ parentOf par j = e (starParent z))
    {a : (i : Fin n) → Fin (l i + 1) → ℤ} (hreg : ∀ i, IsChainSolvable (a i))
    (hfrac : ∀ i, chainState (a i) 0 0 = p i ∧ chainState (a i) 1 0 = q i ∨
      chainState (a i) 0 0 = -p i ∧ chainState (a i) 1 0 = -q i)
    {a' : Fin (N + 1) → ℤ} (ha' : ∀ x, a' (e x) = Sum.elim (fun _ => b) (fun z => a z.1 z.2) x) :
    ((treeMatrix par a').det.natAbs : ℚ) =
      |(b : ℚ) - ∑ i, (q i : ℚ) / p i| * ∏ i, |(p i : ℚ)| := by
  have h : ((treeMatrix par a').det : ℝ) =
      starFraming ℝ b a * ∏ i, (chainState (a i) 0 0 : ℝ) := by
    rw [← det_starMatrix b hreg, ← treeMatrix_submatrix_star e he0 hpar b a a' ha',
      det_submatrix_equiv_self]
  rw [starFraming_real b hreg] at h
  have habs : ∀ i, |(chainState (a i) 0 0 : ℝ)| = |(p i : ℝ)| ∧
      (chainState (a i) 1 0 : ℝ) / chainState (a i) 0 0 = (q i : ℝ) / p i := fun i => by
    rcases hfrac i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨rfl, rfl⟩
    · push_cast
      exact ⟨abs_neg _, neg_div_neg_eq _ _⟩
  have h' := congrArg (fun x : ℝ => |x|) h
  simp only [abs_mul, Finset.abs_prod, (habs _).1, (habs _).2] at h'
  generalize (treeMatrix par a').det = d at h' ⊢
  refine Rat.cast_injective (α := ℝ) ?_
  push_cast [Nat.cast_natAbs]
  exact h'

include hI in
/-- **The first homology of a surgery on a star**: of order `|E ∏ p_i|` when this is not zero. -/
theorem firstHomologyOrder_star (b : ℤ) (p q : Fin n → ℤ) (hp : ∀ i, p i ≠ 0)
    (hpq : ∀ i, IsCoprime (p i) (q i))
    (hE : (b : ℚ) - ∑ i, (q i : ℚ) / p i ≠ 0)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (hL : IsTreeLink (ChordDiagram.Space.Completed.connectedSum 0
      (Ring.inverse (finalFramedIntegral hump 0)) H₀) (fun _ : Fin n => 0) L)
    (T : Knot.Tube L.toSphere) (hT : T.IsZeroFramed) {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (Fin.cases b p)
      (Fin.cases 1 q) M.orientation) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧
      (Manifold3.firstHomologyOrder M.carrier : ℚ) =
        |(b : ℚ) - ∑ i, (q i : ℚ) / p i| * ∏ i, |(p i : ℚ)| := by
  obtain ⟨l, a, N, par, e, L₂, a', hreg, hfrac, he0, hpar, ha', hL₂, hsurg⟩ :=
    exists_isSurgery_star hI b p q hp hpq hL T hT hM
  have hd := natAbs_det_star b e he0 hpar hreg hfrac ha'
  have hlk : (Knot.IntFramedLink.toSphere ⟨L₂, a'⟩).toLink.linkingMatrix a' = treeMatrix par a' :=
    (hL₂ a').2
  have h0 : (treeMatrix par a').det ≠ 0 := fun h => by
    rw [h, Int.natAbs_zero, Nat.cast_zero, eq_comm] at hd
    exact mul_ne_zero (abs_ne_zero.2 hE)
      (Finset.prod_ne_zero_iff.2 fun i _ => abs_ne_zero.2 (Int.cast_ne_zero.2 (hp i))) hd
  have hR := isRationalHomologySphere_of_isSurgery (L := ⟨L₂, a'⟩) (hlk.symm ▸ h0) hsurg
  refine ⟨hR, ?_⟩
  rw [← (natAbs_det_linkingMatrix hR hsurg).1, ← hd]
  exact congrArg (fun A : Matrix _ _ ℤ => ((A.det.natAbs : ℕ) : ℚ)) hlk

include hH hI in
/-- **The value of a rational surgery on a star.** -/
theorem exists_eq_starValue (b : ℤ) (p q : Fin n → ℤ) (hp : ∀ i, p i ≠ 0)
    (hpq : ∀ i, IsCoprime (p i) (q i)) (hE : (b : ℚ) - ∑ i, (q i : ℚ) / p i ≠ 0)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (hL : IsTreeLink (ChordDiagram.Space.Completed.connectedSum 0
      (Ring.inverse (finalFramedIntegral hump 0)) H₀) (fun _ : Fin n => 0) L)
    (T : Knot.Tube L.toSphere) (hT : T.IsZeroFramed) {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (Fin.cases b p)
      (Fin.cases 1 q) M.orientation) {z : Space.Completed ℂ} (hz : IsValue M z) :
    ∃ (m : ℕ) (leaf : Fin n → Colour (m + 1)) (w : Colour (m + 1) → ℂ)
      (D : Matrix (Colour (m + 1)) (Colour (m + 1)) ℂ),
      Function.Injective leaf ∧ (∀ i, leaf i ≠ 0) ∧ w 0 = 1 ∧
        (∀ i, w (leaf i) ^ 2 = ((p i : ℂ) ^ 2)⁻¹) ∧ (∀ c, D 0 c = 0) ∧ (∀ c, D c 0 = 0) ∧
        (∀ i j, i ≠ j → D (leaf i) (leaf j) = 0) ∧
        z = Ring.inverse (wheelsPairing ℂ 1) *
            thetaExp ((3 * ((Real.sign ((b : ℝ) - ∑ i, (q i : ℝ) / p i) : ℝ) : ℂ) -
              ((b : ℂ) - ∑ i, (q i : ℂ) / p i) +
              ∑ i, (D (leaf i) (leaf i) -
                12 * (dedekindSum (Int.sign (p i) * q i) (p i).natAbs : ℂ))) / 48) *
            pairingSeries (((b : ℂ) - ∑ i, (q i : ℂ) / p i)⁻¹ • Matrix.vecMulVec w w + D)
              (signedWheels (0 :: 0 :: List.ofFn leaf) (List.replicate n 0)) := by
  classical
  obtain ⟨l, a, N, par, e, L₂, a', hreg, hfrac, he0, hpar, ha', hL₂, hsurg⟩ :=
    exists_isSurgery_star hI b p q hp hpq hL T hT hM
  have hS : (treeMatrix par a').submatrix e e = starMatrix b a :=
    treeMatrix_submatrix_star e he0 hpar b a a' ha'
  have hratio : ∀ i, (chainState (a i) 1 0 : ℝ) / chainState (a i) 0 0 = (q i : ℝ) / p i :=
    fun i => by
      rcases hfrac i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      push_cast
      rw [neg_div_neg_eq]
  have hEr : starFraming ℝ b a = ((b : ℚ) - ∑ i, (q i : ℚ) / p i : ℚ) := by
    rw [starFraming_real b hreg]
    simp [hratio]
  have hcast : ∀ i, (chainInverse ℝ a i).map ((↑) : ℝ → ℂ) = chainInverse ℂ a i := fun i => by
    refine (inv_eq_right_inv ?_).symm
    rw [show (chain (a i)).map (Int.cast : ℤ → ℂ) =
      Complex.ofRealHom.mapMatrix ((chain (a i)).map (Int.cast : ℤ → ℝ)) from by
        ext u v; simp, show (chainInverse ℝ a i).map ((↑) : ℝ → ℂ) =
      Complex.ofRealHom.mapMatrix (chainInverse ℝ a i) from rfl, ← map_mul,
      mul_nonsing_inv _ (isUnit_det_chain_cast hreg i), map_one]
  have hEc : starFraming ℂ b a = (b : ℂ) - ∑ i, (q i : ℂ) / p i := by
    have h := congrArg ((↑) : ℝ → ℂ) hEr
    rw [starFraming] at h
    push_cast at h
    rw [starFraming, ← h]
    simp [← hcast]
  have hEc0 : starFraming ℂ b a ≠ 0 := by
    rw [hEc]
    exact_mod_cast hE
  have hdet : (treeMatrix par a').det ≠ 0 := by
    rw [← det_submatrix_equiv_self e, hS, ← Int.cast_ne_zero (α := ℂ), det_starMatrix b hreg]
    exact mul_ne_zero hEc0
      (Finset.prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (hreg i).state_ne_zero)
  obtain ⟨hZ, hlk⟩ := hL₂ a'
  have hval := eq_treeValue hH par a' ⟨L₂, a'⟩ M z hZ hlk hdet hsurg hz
  -- trace and signature
  have htr : ∑ v, (a' v : ℂ) = (b : ℂ) + ∑ i, ∑ k, (a i k : ℂ) := by
    rw [← Equiv.sum_comp e]
    simp [ha', Fintype.sum_sum_type, Fintype.sum_sigma]
  have hsig : (((treeMatrix par a').map (Int.cast : ℤ → ℝ)).posInertia -
      ((treeMatrix par a').map (Int.cast : ℤ → ℝ)).negInertia : ℂ) =
        (((starMatrix b a).map (Int.cast : ℤ → ℝ)).signature : ℂ) := by
    rw [← hS, ← submatrix_map, signature, posInertia_submatrix_equiv, negInertia_submatrix_equiv]
    push_cast
    rfl
  have hded := congrArg ((↑) : ℝ → ℂ) (starMatrix_dedekind b hreg)
  rw [hEr] at hded
  have hdsum : ∀ i, dedekindSum (Int.sign (chainState (a i) 0 0) * chainState (a i) 1 0)
      (chainState (a i) 0 0).natAbs = dedekindSum (Int.sign (p i) * q i) (p i).natAbs := fun i => by
    rcases hfrac i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [Int.sign_neg, Int.natAbs_neg, neg_mul_neg]
  have hlast : ∀ i, ((chainInverse ℝ a i (Fin.last (l i)) (Fin.last (l i)) : ℝ) : ℂ) =
      chainInverse ℂ a i (Fin.last (l i)) (Fin.last (l i)) := fun i => by
    rw [← hcast]
    rfl
  -- the inverse of the matrix
  set v : StarIndex l → ℂ := Sum.elim (fun _ => 1) fun z => -chainInverse ℂ a z.1 z.2 0
  set Dm : Matrix (StarIndex l) (StarIndex l) ℂ :=
    fromBlocks 0 0 0 (blockDiagonal' (chainInverse ℂ a))
  have hinv : (complexTree par a')⁻¹ = (starFraming ℂ b a)⁻¹ •
      vecMulVec (v ∘ e.symm) (v ∘ e.symm) + Dm.submatrix e.symm e.symm := by
    have h1 : (complexTree par a').submatrix e e = (starMatrix b a).map (Int.cast : ℤ → ℂ) := by
      rw [← hS]
      rfl
    have h2 : (starFraming ℂ b a)⁻¹ • vecMulVec v v + Dm =
        ((starMatrix b a).map (Int.cast : ℤ → ℂ))⁻¹ := by
      rw [inv_starMatrix b hreg hEc0]
      ext x y
      rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y <;>
        simp [v, Dm, vecMulVec, starSolution, Matrix.mul_apply, add_comm]
    calc (complexTree par a')⁻¹
        = ((complexTree par a').submatrix e e)⁻¹.submatrix e.symm e.symm := by
          rw [inv_submatrix_equiv, submatrix_submatrix]
          simp
      _ = _ := by
          rw [h1, ← h2]
          ext x y
          simp [vecMulVec]
  refine ⟨N, fun i => e (Sum.inr ⟨i, Fin.last (l i)⟩), v ∘ e.symm, Dm.submatrix e.symm e.symm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact (Sigma.mk.inj (Sum.inr.inj (e.injective h))).1
  · exact fun i h => Sum.inr_ne_inl (e.injective (h.trans he0.symm))
  · simp [← he0, v]
  · intro i
    have h := congrArg ((↑) : ℝ → ℂ) ((hreg i).inv_apply).2.2.1
    push_cast at h
    have h' : chainInverse ℂ a i (Fin.last (l i)) 0 =
        (-1 : ℂ) ^ l i / (chainState (a i) 0 0 : ℂ) := by
      rw [← h, ← hcast]
      rfl
    simp only [Function.comp_apply, Equiv.symm_apply_apply, v, Sum.elim_inr, neg_sq, h', div_pow,
      ← pow_mul, pow_mul', one_pow, one_div]
    rcases hfrac i with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
  · intro c
    obtain ⟨x, rfl⟩ := e.surjective c
    rw [submatrix_apply, ← he0, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases x with ⟨⟩ | x <;> simp [Dm]
  · intro c
    obtain ⟨x, rfl⟩ := e.surjective c
    rw [submatrix_apply, ← he0, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases x with ⟨⟩ | x <;> simp [Dm]
  · intro i j hij
    simp [Dm, blockDiagonal'_apply_ne _ _ _ hij]
  · rw [hval, treeValue, signedWheels_tree_star e he0 hpar, hinv, hEc, hsig, htr]
    push_cast at hded
    simp only [hdsum, hlast] at hded
    rw [hded]
    rcases lt_trichotomy ((b : ℝ) - ∑ i, (q i : ℝ) / p i) 0 with h | h | h
    · rw [Real.sign_of_neg h, if_neg h.not_gt, if_pos h]
      simp [Dm, blockDiagonal'_apply_eq]
    · rw [h, Real.sign_zero]
      simp [Dm, blockDiagonal'_apply_eq]
    · rw [Real.sign_of_pos h, if_pos h]
      simp [Dm, blockDiagonal'_apply_eq]

end value

end Aarhus

end
