/-
Evaluation of polynomials with coefficients in a module.
-/
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.Unit

/-!
# Evaluation of polynomials with coefficients in a module

The polynomials with coefficients in `M ⊗ k = M ⊕ ε M` resolve the `k[x]`-module `M`.

## Main statements

* `ComplementaryLemmas.KoszulLine.quasiIsomorphisms_evaluation`: the evaluation at `x` of the first
  components is a quasi-isomorphism to `M`.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.KoszulLine

variable {k : Type u} [Field k]

attribute [local instance] scalarModule

theorem exists_forall_eq_zero {N : DGModule (exteriorAlgebra k)} {f : ℕ → N.carrier}
    (hf : f ∈ seriesCarrier N True) : ∃ L, ∀ i, L ≤ i → f i = 0 :=
  Submodule.iSup_induction _ (motive := fun f => ∃ L, ∀ i, L ≤ i → f i = 0) hf
    (fun _ _ hf => hf.2 trivial) ⟨0, fun _ _ => rfl⟩ fun f g ⟨L, hL⟩ ⟨L', hL'⟩ => ⟨max L L',
      fun i hi => by
        rw [Pi.add_apply, hL i (le_of_max_le_left hi), hL' i (le_of_max_le_right hi), add_zero]⟩

variable {M : DGModule (polynomialAlgebra k)}

/-- The value at `x` of the first components of a polynomial with coefficients in `M ⊕ ε M`. -/
def evaluate (f : ℕ → (tensorObj M).carrier) : M.carrier :=
  ∑ᶠ i, x k ^ i • fstPart M (f i)

theorem evaluate_eq {f : ℕ → (tensorObj M).carrier} {L : ℕ} (hL : ∀ i, L ≤ i → f i = 0) :
    evaluate f = ∑ i ∈ Finset.range L, x k ^ i • fstPart M (f i) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  refine hi ?_
  change x k ^ i • fstPart M (f i) = 0
  rw [hL i (not_lt.1 h), map_zero, smul_zero]

theorem evaluate_sub {f g : ℕ → (tensorObj M).carrier} (hf : ∃ L, ∀ i, L ≤ i → f i = 0)
    (hg : ∃ L, ∀ i, L ≤ i → g i = 0) : evaluate (f - g) = evaluate f - evaluate g := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨L', hL'⟩ := hg
  rw [evaluate_eq (L := max L L') fun i hi => hL i (le_of_max_le_left hi),
    evaluate_eq (L := max L L') fun i hi => hL' i (le_of_max_le_right hi),
    evaluate_eq (L := max L L') fun i hi => by
      rw [Pi.sub_apply, hL i (le_of_max_le_left hi), hL' i (le_of_max_le_right hi), sub_zero],
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, map_sub, smul_sub]

theorem evaluate_eq_add {f : ℕ → (tensorObj M).carrier} (hf : ∃ L, ∀ i, L ≤ i → f i = 0) :
    evaluate f = fstPart M (f 0) + x k • evaluate fun i => f (i + 1) := by
  obtain ⟨L, hL⟩ := hf
  rw [evaluate_eq (L := L + 1) fun i hi => hL i (Nat.le_of_succ_le hi),
    evaluate_eq (L := L) fun i hi => hL (i + 1) (Nat.le_succ_of_le hi), Finset.sum_range_succ',
    pow_zero, one_smul, add_comm, Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [smul_smul, pow_succ'])

theorem evaluate_zero : evaluate (0 : ℕ → (tensorObj M).carrier) = 0 :=
  evaluate_eq (L := 0) fun _ _ => rfl

theorem evaluate_constantSeries (q : (tensorObj M).carrier) :
    evaluate (constantSeries q) = fstPart M q := by
  rw [evaluate_eq_add ⟨1, fun i hi => ?_⟩]
  · exact (congrArg _ ((congrArg _ evaluate_zero).trans (smul_zero _))).trans (add_zero _)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rfl

theorem exists_seriesD_eq_zero {f : ℕ → (tensorObj M).carrier} (hf : ∃ L, ∀ i, L ≤ i → f i = 0) :
    ∃ L, ∀ i, L ≤ i → seriesD (tensorObj M) f i = 0 := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨L + 1, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hi)
  change (tensorObj M).d (f (j + 1)) - y k • f j = 0
  rw [hL _ (Nat.le_of_succ_le hi), hL _ (Nat.le_of_succ_le_succ hi), map_zero, smul_zero, sub_zero]

theorem evaluate_seriesD (L : ℕ) {f : ℕ → (tensorObj M).carrier} (hf : ∀ i, L ≤ i → f i = 0) :
    evaluate (seriesD (tensorObj M) f) = M.d (evaluate f) := by
  induction L generalizing f with
  | zero =>
    obtain rfl : f = 0 := funext fun i => hf i (Nat.zero_le i)
    rw [map_zero, evaluate_zero, map_zero]
  | succ L ih =>
    have h : ∀ i, L ≤ i → f (i + 1) = 0 := fun i hi => hf _ (Nat.succ_le_succ hi)
    rw [evaluate_eq_add (exists_seriesD_eq_zero ⟨_, hf⟩), seriesD_succ,
      evaluate_sub (exists_seriesD_eq_zero ⟨L, h⟩) ⟨1, fun i hi => ?_⟩, ih h,
      evaluate_constantSeries, fstPart_y_smul, evaluate_eq_add ⟨_, hf⟩, map_add, d_x_smul, smul_sub]
    · change fstPart M ((tensorObj M).d (f 0) - y k • (0 : (tensorObj M).carrier)) + _ = _
      rw [smul_zero, sub_zero, fstPart_d]
      abel
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rfl

theorem evaluate_mem {n : ℤ} {f : ℕ → (tensorObj M).carrier}
    (hf : f ∈ seriesDegree (tensorObj M) True n) : evaluate f ∈ M.deg n := by
  obtain ⟨L, hL⟩ := hf.2 trivial
  rw [evaluate_eq hL]
  refine sum_mem fun i _ => ?_
  have h := M.smul_mem (SetLike.pow_mem_graded i (x_mem k)) (hf.1 i).1
  rwa [show i • (-2 : ℤ) + (n + 2 * i) = n by rw [nsmul_eq_mul]; ring] at h

theorem evaluate_smul {f : ℕ → (tensorObj M).carrier} (hf : ∃ L, ∀ i, L ≤ i → f i = 0) (c : k) :
    evaluate (c • f) = c • evaluate f := by
  obtain ⟨L, hL⟩ := hf
  rw [evaluate_eq hL, evaluate_eq (L := L) fun i hi => by rw [Pi.smul_apply, hL i hi, smul_zero],
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, fstPart_smul]
  change x k ^ i • algebraMap k (polynomialAlgebra k).carrier c • fstPart M (f i) =
    algebraMap k (polynomialAlgebra k).carrier c • x k ^ i • fstPart M (f i)
  rw [smul_smul, smul_smul, Algebra.commutes]

theorem evaluate_shiftMap {f : ℕ → (tensorObj M).carrier} (hf : ∃ L, ∀ i, L ≤ i → f i = 0) :
    evaluate (shiftMap k (tensorObj M).carrier f) = x k • evaluate f := by
  refine (evaluate_eq_add (hf.imp' (· + 1) fun L hL i hi => ?_)).trans
    ((congrArg (· + _) (map_zero (fstPart M))).trans (zero_add _))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hi)
  exact hL j (Nat.le_of_succ_le_succ hi)

variable (k) in
/-- The values at `x` of the first components of polynomials with coefficients in `M ⊕ ε M`. -/
def evaluation : tensorFunctor ⋙ seriesFunctor k True ⟶ 𝟭 (DGModule (polynomialAlgebra k)) where
  app M :=
    let φ : (series (tensorObj M) True).carrier →+ M.carrier :=
      AddMonoidHom.ofMapSub (fun f => evaluate f.1) fun f g =>
        evaluate_sub (exists_forall_eq_zero f.2) (exists_forall_eq_zero g.2)
    { toLinearMap :=
        { φ with
          map_smul' := map_smul_of_x φ
            (fun c f => (congrArg evaluate (coe_smul c f)).trans
              (evaluate_smul (exists_forall_eq_zero f.2) c))
            fun f => (congrArg evaluate (coe_x_smul f)).trans
              (evaluate_shiftMap (exists_forall_eq_zero f.2)) }
      map_mem := fun hf => evaluate_mem hf
      map_d := fun f => by
        obtain ⟨L, hL⟩ := exists_forall_eq_zero f.2
        exact evaluate_seriesD L hL }
  naturality M M' φ := DGModule.hom_ext fun f => by
    obtain ⟨L, hL⟩ := exists_forall_eq_zero f.2
    refine (evaluate_eq (M := M') (L := L) fun i hi => ?_).trans
      (Eq.trans ?_ (congrArg φ.toLinearMap (evaluate_eq hL)).symm)
    · exact (congrArg (tensorFunctor.map φ).toLinearMap (hL i hi)).trans (map_zero _)
    · rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul φ.toLinearMap _ _).symm

theorem drop_mem {N : DGModule (exteriorAlgebra k)} {p : Prop} {n : ℤ} {f : ℕ → N.carrier}
    (hf : f ∈ seriesDegree N p n) (i : ℕ) :
    (fun l => f (l + i)) ∈ seriesDegree N p (n + 2 * i) := by
  refine ⟨fun l => ?_, fun h => (hf.2 h).imp fun L hL l hl => hL _ (Nat.le_add_right_of_le hl)⟩
  rw [show n + 2 * (i : ℤ) + 2 * l = n + 2 * ((l + i : ℕ) : ℤ) by push_cast; ring]
  exact hf.1 _

/-- The coefficients of a cycle, divided by a power of the variable, evaluate to a primitive. -/
theorem d_evaluate_drop {f : ℕ → (tensorObj M).carrier} (hf : ∃ L, ∀ i, L ≤ i → f i = 0)
    (h : seriesD (tensorObj M) f = 0) (i : ℕ) :
    M.d (evaluate fun l => f (l + (i + 1))) = sndPart M (f i) := by
  obtain ⟨L, hL⟩ := hf
  rw [← evaluate_seriesD L fun l hl => hL _ (Nat.le_add_right_of_le hl), ← fstPart_y_smul,
    ← evaluate_constantSeries]
  refine congrArg evaluate (sub_eq_zero.1 ?_)
  refine Eq.trans ?_ ((seriesD_succ fun l => f (l + i)).symm.trans (funext fun l => ?_))
  · simp only [zero_add, Nat.add_right_comm _ 1 i, Nat.add_assoc]
  · change (tensorObj M).d (f (l + 1 + i)) - y k • f (l + i) = 0
    rw [Nat.add_right_comm]
    exact congrFun h (l + i + 1)

/-- Evaluation is a quasi-isomorphism. -/
theorem quasiIsomorphisms_evaluation : DGModule.quasiIsomorphisms _ ((evaluation k).app M) := by
  refine fun n => ⟨fun (m : M.carrier) hm => ?_, fun f hf ⟨m, hm, hdm⟩ => ?_⟩
  · obtain ⟨hm, hdm⟩ : m ∈ M.deg n ∧ M.d m = 0 := hm
    let q : (tensorObj M).carrier := (m, (0 : M.carrier))
    have hq : q ∈ (tensorObj M).deg n := ⟨hm, zero_mem _⟩
    have hdq : (tensorObj M).d q = 0 := Prod.ext
      ((congrArg₂ (· + ·) hdm (smul_zero _)).trans (add_zero _))
      ((congrArg Neg.neg (map_zero M.d)).trans neg_zero)
    have hyq : y k • q = 0 := Prod.ext (fstPart_y_smul q) (sndPart_y_smul q)
    refine ⟨⟨constantSeries q, mem_seriesCarrier (constantSeries_mem hq)⟩,
      ⟨constantSeries_mem hq, Subtype.ext (funext fun i => ?_)⟩, 0, zero_mem _,
      (map_zero _).trans (sub_eq_zero.2 (evaluate_constantSeries q)).symm⟩
    match i with
    | 0 => exact (congrArg₂ (· - ·) hdq (smul_zero _)).trans (sub_zero _)
    | 1 => exact (congrArg₂ (· - ·) (map_zero _) hyq).trans (sub_zero _)
    | _ + 2 => exact (congrArg₂ (· - ·) (map_zero _) (smul_zero _)).trans (sub_zero _)
  · have hf' := hf.1.2 trivial
    have hdf : seriesD (tensorObj M) f.1 = 0 := congrArg Subtype.val hf.2
    let e (i : ℕ) : M.carrier := evaluate fun l => f.1 (l + i)
    have he (i : ℕ) : e i = fstPart M (f.1 i) + x k • e (i + 1) := by
      refine (evaluate_eq_add (hf'.imp fun L hL l hl => hL _ (Nat.le_add_right_of_le hl))).trans ?_
      simp only [zero_add, Nat.add_right_comm _ 1 i, Nat.add_assoc, e]
    let u : ℕ → M.carrier := fun i => Nat.casesOn i m fun _ => 0
    let G (i : ℕ) : (tensorObj M).carrier := (u i, -e (i + 1))
    have hG : G ∈ seriesDegree (tensorObj M) True (n + 1) := by
      refine ⟨fun i => ⟨?_, (M.deg _).neg_mem ?_⟩, fun _ => ?_⟩
      · cases i with
        | zero =>
          rw [Nat.cast_zero, mul_zero, add_zero]
          exact hm
        | succ i => exact zero_mem _
      · rw [show n + 1 + 2 * (i : ℤ) + 1 = n + 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
        exact evaluate_mem (drop_mem hf.1 (i + 1))
      · obtain ⟨L, hL⟩ := hf'
        refine ⟨L + 1, fun i hi => Prod.ext ?_ ?_⟩
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hi)
          rfl
        · refine (congrArg Neg.neg (evaluate_eq (L := 0) fun l _ => hL _ ?_)).trans neg_zero
          omega
    refine ⟨⟨G, mem_seriesCarrier hG⟩, hG, Subtype.ext (funext fun i => Prod.ext ?_ ?_)⟩
    · cases i with
      | zero =>
        change fstPart M ((tensorObj M).d (G 0) - y k • (0 : (tensorObj M).carrier)) =
          fstPart M (f.1 0)
        rw [smul_zero, sub_zero, fstPart_d]
        change M.d m + x k • -e 1 = _
        rw [show M.d m = e 0 from hdm, he 0, smul_neg, add_neg_cancel_right]
      | succ i =>
        change fstPart M ((tensorObj M).d (G (i + 1)) - y k • G i) = fstPart M (f.1 (i + 1))
        rw [map_sub, fstPart_d, fstPart_y_smul]
        change M.d 0 + x k • -e (i + 1 + 1) - -e (i + 1) = _
        rw [he (i + 1), map_zero, smul_neg]
        abel
    · change sndPart M ((tensorObj M).d (G i) - y k • shiftMap k (tensorObj M).carrier G i) =
        sndPart M (f.1 i)
      rw [map_sub, sndPart_d, sndPart_y_smul, sub_zero]
      change -M.d (-e (i + 1)) = _
      rw [map_neg, neg_neg]
      exact d_evaluate_drop hf' hdf i

end ComplementaryLemmas.KoszulLine
