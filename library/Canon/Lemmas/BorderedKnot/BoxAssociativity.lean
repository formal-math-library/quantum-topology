/-
The box tensor product of three bimodules does not depend on the bracketing.
-/
import Canon.Lemmas.BorderedKnot.BoxUnion
import Canon.Lemmas.BorderedKnot.Invariance.AssociativityChains

/-!
# Tensor products of three bimodules

Along an oriented arc the weight at the two ends changes by a number that the generators determine.
So when no component of a union of one-manifolds is closed, the weights at all points are bounded by
those at the outer points, and the tensor products of the bimodules that they grade are defined,
however they are bracketed.

## Main definition

* `BorderedKnot.DAOperations.OrientedArc`: the oriented arcs of a union of one-manifolds.

## Main results

* `BorderedKnot.DAOperations.box_assoc_of_acyclic`: tensor products are associative.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra Coefficients

attribute [local instance] Classical.propDecidable

/-- A boundary point of a one-manifold between the lines `j + 1` and `j`, given by the number of its
line and its position there. -/
def linePoint (j : ℕ) : ℕ ⊕ ℕ → ℕ × ℕ :=
  Sum.elim (Prod.mk (j + 1)) (Prod.mk j)

/-- The one-manifolds `W j` between the lines `j + 1` and `j`, for `j` in `J`, have an oriented arc
from `a` to `b`. -/
def OrientedArc (m : ℕ → ℕ) (S : ℕ → Finset ℕ) (W : ℕ → ℕ ⊕ ℕ → ℕ ⊕ ℕ) (J : Finset ℕ)
    (a b : ℕ × ℕ) : Prop :=
  ∃ j ∈ J, ∃ p ∈ boundaryPoints (m (j + 1)) (m j), pointSign (S (j + 1)) (S j) p = 1 ∧
    linePoint j p = a ∧ linePoint j (W j p) = b

variable {m k : ℕ → ℕ} {S : ℕ → Finset ℕ} {W : ℕ → ℕ ⊕ ℕ → ℕ ⊕ ℕ}

/-- If no component is closed, there is no endless way back along the arcs. -/
theorem OrientedArc.wellFounded {J : Finset ℕ}
    (hr : ∀ a, ¬ Relation.TransGen (OrientedArc m S W J) a a) :
    WellFounded (OrientedArc m S W J) := by
  let s := J.biUnion fun j => (boundaryPoints (m (j + 1)) (m j)).image (linePoint j)
  refine Subrelation.wf (r := InvImage (· < ·) fun a =>
    (s.filter fun b => Relation.TransGen (OrientedArc m S W J) b a).card) (fun {b a} hba => ?_)
    (InvImage.wf _ wellFounded_lt)
  obtain ⟨j, hj, p, hp, -, rfl, -⟩ := id hba
  exact Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun c _ hc => hc.tail hba, fun h =>
    hr _ (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
      ⟨j, hj, Finset.mem_image_of_mem _ hp⟩, .single hba⟩))).2⟩

/-- If no component is closed, weights that change boundedly along the arcs, and are bounded on the
incoming line and at the upward points of the outgoing one, are bounded. -/
theorem exists_bound_of_acyclic {a b : ℕ}
    (hW : ∀ j ∈ Finset.Ico a b, IsOrientedMatching (m (j + 1)) (S (j + 1)) (m j) (S j) (W j))
    (hr : ∀ x, ¬ Relation.TransGen (OrientedArc m S W (Finset.Ico a b)) x x)
    (F : Set (ℕ × ℕ → ℚ))
    (hF : ∀ j ∈ Finset.Ico a b, ∀ p ∈ boundaryPoints (m (j + 1)) (m j), ∃ R : ℚ, ∀ w ∈ F,
      w (linePoint j (W j p)) ≤ w (linePoint j p) + R)
    (hin : ∀ t ∈ Finset.Icc 1 (m a), ∃ B : ℚ, ∀ w ∈ F, w (a, t) ≤ B)
    (hout : ∀ t ∈ S b ∩ Finset.Icc 1 (m b), ∃ B : ℚ, ∀ w ∈ F, w (b, t) ≤ B) {j : ℕ}
    (hj : j ∈ Finset.Icc a b) :
    ∃ B : ℕ, ∀ w ∈ F, ∀ v : ℕ → ℕ, (∀ t, w (j, t) = v t / 2) →
      ∑ t ∈ S j ∩ Finset.Icc 1 (m j), v t ≤ B := by
  have key (x : ℕ × ℕ) : x.1 ∈ Finset.Icc a b → x.2 ∈ Finset.Icc 1 (m x.1) →
      ∃ B : ℚ, ∀ w ∈ F, w x ≤ B := by
    induction x using (OrientedArc.wellFounded hr).induction with
    | _ x ih =>
    obtain ⟨j, t⟩ := x
    intro hj ht
    rw [Finset.mem_Icc] at hj
    have hend (i : ℕ) (hi : i ∈ Finset.Ico a b) (p : ℕ ⊕ ℕ)
        (hp : p ∈ boundaryPoints (m (i + 1)) (m i)) (hs : pointSign (S (i + 1)) (S i) p = -1)
        (hpt : linePoint i p = (j, t)) : ∃ B : ℚ, ∀ w ∈ F, w (j, t) ≤ B := by
      obtain ⟨hp', hpp, -⟩ := hW i hi p hp
      obtain ⟨R, hR⟩ := hF i hi _ hp'
      rw [hpp, hpt] at hR
      have harc : OrientedArc m S W (Finset.Ico a b) (linePoint i (W i p)) (j, t) :=
        ⟨i, hi, _, hp', by rw [pointSign_partner (hW i hi) hp, hs, neg_neg], rfl, by rw [hpp, hpt]⟩
      rw [Finset.mem_Ico] at hi
      obtain ⟨B, hB⟩ := ih _ harc
        (by
          cases W i p <;> simp only [linePoint, Sum.elim_inl, Sum.elim_inr, Finset.mem_Icc] <;>
            omega)
        (by
          generalize W i p = q at hp'
          rcases q with u | u
          · exact Finset.inl_mem_disjSum.1 hp'
          · exact Finset.inr_mem_disjSum.1 hp')
      exact ⟨B + R, fun w hw => (hR w hw).trans (by linarith [hB w hw])⟩
    by_cases hs : t ∈ S j
    · rcases hj.2.eq_or_lt with rfl | hlt
      · exact hout t (Finset.mem_inter.2 ⟨hs, ht⟩)
      · exact hend j (Finset.mem_Ico.2 ⟨hj.1, hlt⟩) (Sum.inr t) (Finset.inr_mem_disjSum.2 ht)
          (if_pos hs) rfl
    · rcases hj.1.eq_or_lt with rfl | hlt
      · exact hin t ht
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        exact hend i (Finset.mem_Ico.2 ⟨by omega, by omega⟩) (Sum.inl t)
          (Finset.inl_mem_disjSum.2 ht) (if_neg hs) rfl
  choose B hB using fun t : {t // t ∈ Finset.Icc 1 (m j)} => key (j, t.1) hj t.2
  refine ⟨⌈∑ t ∈ (S j ∩ Finset.Icc 1 (m j)).attach, 2 * B ⟨t.1, (Finset.mem_inter.1 t.2).2⟩⌉₊,
    fun w hw v hv => ?_⟩
  refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil (R := ℚ) _))
  rw [Nat.cast_sum, ← Finset.sum_attach]
  refine Finset.sum_le_sum fun t _ => ?_
  have := hB ⟨t.1, (Finset.mem_inter.1 t.2).2⟩ w hw
  rw [hv] at this
  linarith

section Slice

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The halved weights that a run of steps from `h` to `h'` puts out on the line `j + 1` and reads
on the line `j` are the values of `w`. -/
def HasWeights (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (j : ℕ) (h h' : Y.Gen) (w : ℕ × ℕ → ℚ) :
    Prop :=
  ∃ steps : List Y.Step, Y.pathCoeff h steps h' ≠ 0 ∧
    (∀ t, w (j + 1, t) = inputWeight (Y.outputsOf steps) t / 2) ∧
      ∀ t, w (j, t) = inputWeight (steps.map fun s => s.1).flatten t / 2

/-- Along an arc the weights change by a number that the generators determine. -/
theorem exists_change {V : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hY : Y.IsGradedBy V) {p : ℕ ⊕ ℕ}
    (hp : p ∈ boundaryPoints m₂ m₁) (h h' : Y.Gen) :
    ∃ R : ℚ, ∀ j w, HasWeights Y j h h' w → w (linePoint j (V p)) ≤ w (linePoint j p) + R := by
  obtain ⟨hV, -, gr, -, -, hgr⟩ := hY
  refine ⟨-(pointSign S₂ S₁ p * gr h' p - pointSign S₂ S₁ p * gr h p),
    fun j w ⟨steps, hc, ho, hi⟩ => ?_⟩
  have e := eq_pointSign_mul_sub (path_balance hV hgr hp steps h h' hc)
  have hw (q : ℕ ⊕ ℕ) : Sum.elim (fun t => (inputWeight (Y.outputsOf steps) t : ℚ) / 2)
      (fun t => inputWeight (steps.map fun s => s.1).flatten t / 2) q = w (linePoint j q) := by
    rcases q with t | t <;> simp [linePoint, ho, hi]
  rw [hw, hw] at e
  linarith

/-- The weights of one operation. -/
theorem hasWeights_single {j : ℕ} {g g' : Y.Gen} {l : List (PureElement m₁ k₁ S₁)}
    {b : PureElement m₂ k₂ S₂} (hb : coeff (Y.op g l g') b ≠ 0) {w : ℕ × ℕ → ℚ}
    (ho : ∀ t, w (j + 1, t) = b.totalWeight t / 2) (hi : ∀ t, w (j, t) = inputWeight l t / 2) :
    HasWeights Y j g g' w :=
  ⟨[(l, b, g')], by simpa [pathCoeff] using hb, by simpa [outputsOf, inputWeight] using ho,
    by simpa using hi⟩

/-- The weight of an element at an upward point is bounded by its Maslov grading. -/
theorem totalWeight_le (b : PureElement m₂ k₂ S₂) {t : ℕ} (ht : t ∈ S₂ ∩ Finset.Icc 1 m₂) :
    (b.totalWeight t : ℤ) ≤ m₂ - b.maslov := by
  have h1 : b.gens.card ≤ m₂ :=
    (Finset.card_le_card (b.gens_subset.trans Finset.inter_subset_right)).trans (by simp)
  have h2 := Finset.single_le_sum (f := fun s => (b.totalWeight s : ℤ))
    (fun s _ => Int.natCast_nonneg _) ht
  simp only [PureElement.maslov]
  omega

/-- Runs of steps may be joined. -/
theorem pathCoeff_append_ne_zero {h' h'' : Y.Gen} {r : List Y.Step}
    (hr : Y.pathCoeff h' r h'' ≠ 0) :
    ∀ (s : List Y.Step) (h : Y.Gen), Y.pathCoeff h s h' ≠ 0 → Y.pathCoeff h (s ++ r) h'' ≠ 0
  | [], h, hs => by
    simp only [pathCoeff] at hs
    split_ifs at hs with e
    · exact e ▸ hr
    · exact absurd rfl hs
  | (u, b, z) :: s, h, hs => by
    simp only [pathCoeff, List.cons_append] at hs ⊢
    obtain ⟨hb, hs⟩ := mul_ne_zero_iff.1 hs
    exact mul_ne_zero hb (pathCoeff_append_ne_zero hr s z hs)

end Slice

/-- A run of steps of a tensor product comes from a run of either factor. -/
theorem exists_runs_of_box {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
    {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    (steps : List (X.box Y).Step) (p q : (X.box Y).Gen) (hc : (X.box Y).pathCoeff p steps q ≠ 0) :
    ∃ (sX : List X.Step) (sY : List Y.Step), X.pathCoeff p.1.1 sX q.1.1 ≠ 0 ∧
      Y.pathCoeff p.1.2 sY q.1.2 ≠ 0 ∧
      (sY.map fun s => s.1).flatten = (steps.map fun s => s.1).flatten ∧
      (sX.map fun s => s.1).flatten = Y.outputsOf sY ∧
      X.outputsOf sX = (X.box Y).outputsOf steps := by
  refine path_induction (Y := X.box Y) (fun p u l q => ∃ (sX : List X.Step) (sY : List Y.Step),
    X.pathCoeff p.1.1 sX q.1.1 ≠ 0 ∧ Y.pathCoeff p.1.2 sY q.1.2 ≠ 0 ∧
      (sY.map fun s => s.1).flatten = u ∧ (sX.map fun s => s.1).flatten = Y.outputsOf sY ∧
      X.outputsOf sX = l) (fun p => ⟨[], [], ?_⟩) (fun p u b z v l q hb ⟨sX, sY, h⟩ => ?_) steps p q
    hc
  · simp [pathCoeff, outputsOf]
  · obtain ⟨hX, hY, rfl, h1, rfl⟩ := h
    obtain ⟨r, rfl, hr, hx⟩ := exists_steps_of_box hb
    refine ⟨(Y.outputsOf r, b, z.1.1) :: sX, r ++ sY, ?_, pathCoeff_append_ne_zero hY _ _ hr, ?_⟩
    · simpa only [pathCoeff] using mul_ne_zero hx hX
    · simp [outputsOf, h1]

/-- When the union of the one-manifolds has no closed component, the pair is settled. -/
theorem settled_of_acyclic {i : ℕ}
    {X : DAOperations (m (i + 2)) (k (i + 2)) (S (i + 2)) (m (i + 1)) (k (i + 1)) (S (i + 1))}
    {Y : DAOperations (m (i + 1)) (k (i + 1)) (S (i + 1)) (m i) (k i) (S i)}
    (hX : X.IsGradedBy (W (i + 1))) (hY : Y.IsDABimodule) (hYW : Y.IsGradedBy (W i))
    (hr : ∀ a, ¬ Relation.TransGen (OrientedArc m S W (Finset.Ico i (i + 2))) a a) :
    Settled X Y := by
  refine settled_of_bound hY fun g h as => ?_
  choose B hB using fun z : X.Gen × Y.Gen => exists_bound_of_acyclic
    (fun j hj => by
      obtain rfl | rfl : j = i ∨ j = i + 1 := by rw [Finset.mem_Ico] at hj; omega
      exacts [hYW.1, hX.1]) hr
    {w | HasWeights X (i + 1) g z.1 w ∧ HasWeights Y i h z.2 w ∧
      (∀ t, w (i, t) = inputWeight as t / 2) ∧ ∀ t ∈ S (i + 2) ∩ Finset.Icc 1 (m (i + 2)),
        w (i + 2, t) ≤ ((m (i + 2) + 2 - (X.maslov g - X.maslov z.1 + (Y.maslov h - Y.maslov z.2) +
          (as.map PureElement.maslov).sum + as.length) : ℤ) : ℚ) / 2}
    (fun j hj p hp => by
      obtain rfl | rfl : j = i ∨ j = i + 1 := by rw [Finset.mem_Ico] at hj; omega
      · exact (exists_change hYW hp h z.2).imp fun R hR w hw => hR _ w hw.2.1
      · exact (exists_change hX hp g z.1).imp fun R hR w hw => hR _ w hw.1)
    (fun t _ => ⟨_, fun w hw => (hw.2.2.1 t).le⟩) (fun t ht => ⟨_, fun w hw => hw.2.2.2 t ht⟩)
    (j := i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  refine ⟨Finset.univ.sup B, fun g' h' steps hfl hc l hw hl hlen hne => ?_⟩
  obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
  refine (hB (g', h') (fun x => if x.1 = i + 2 then b.totalWeight x.2 / 2 else
    if x.1 = i + 1 then inputWeight (Y.outputsOf steps) x.2 / 2 else inputWeight as x.2 / 2)
    ⟨hasWeights_single hb (by simp) (by simp [hw]), ⟨steps, hc, by simp, by simp [hfl]⟩, by simp,
      fun t ht => ?_⟩ (inputWeight (Y.outputsOf steps)) (by simp)).trans
        (Finset.le_sup (Finset.mem_univ (g', h')))
  have h1 := hX.2.1 g l g' b hb
  have h2 := totalWeight_le b ht
  have h3 := path_maslov hY steps _ _ hc
  rw [hfl, show (Y.outputsOf steps).length = steps.length from List.length_map ..] at h3
  simp only [if_true]
  refine div_le_div_of_nonneg_right (?_ : ((b.totalWeight t : ℤ) : ℚ) ≤ _) two_pos.le
  exact Int.cast_le.2 (by omega)

/-- The list `l` has the weights and the Maslov grading of `l'` and is shorter by one at most, as
after a multiplication of two neighbours. -/
def IsMerged {m k : ℕ} {S : Finset ℕ} (l l' : List (PureElement m k S)) : Prop :=
  (∀ t, inputWeight l t = inputWeight l' t) ∧
    (l.map PureElement.maslov).sum = (l'.map PureElement.maslov).sum ∧ l'.length ≤ l.length + 1

/-- Every list has its own weights. -/
theorem IsMerged.refl {m k : ℕ} {S : Finset ℕ} (l : List (PureElement m k S)) : IsMerged l l :=
  ⟨fun _ => rfl, rfl, Nat.le_succ _⟩

/-- When the union of three one-manifolds has no closed component, the weights between the
bimodules are bounded. -/
theorem exists_triple_bound {X : DAOperations (m 3) (k 3) (S 3) (m 2) (k 2) (S 2)}
    {Y : DAOperations (m 2) (k 2) (S 2) (m 1) (k 1) (S 1)}
    {Z : DAOperations (m 1) (k 1) (S 1) (m 0) (k 0) (S 0)}
    (hX : X.IsGradedBy (W 2)) (hY : Y.IsDABimodule)
    (hYW : Y.IsGradedBy (W 1)) (hZ : Z.IsDABimodule) (hZW : Z.IsGradedBy (W 0))
    (hr : ∀ a, ¬ Relation.TransGen (OrientedArc m S W (Finset.range 3)) a a) (g : X.Gen) (h : Y.Gen)
    (c : Z.Gen) (as : List (PureElement (m 0) (k 0) (S 0))) :
    ∃ B : ℕ, ∀ (g' : X.Gen) (h' : Y.Gen) (c' : Z.Gen) (l : List (PureElement (m 2) (k 2) (S 2)))
      (sY : List Y.Step) (sZ : List Z.Step), (sZ.map fun s => s.1).flatten = as →
        Z.pathCoeff c sZ c' ≠ 0 → IsMerged (sY.map fun s => s.1).flatten (Z.outputsOf sZ) →
        Y.pathCoeff h sY h' ≠ 0 → IsMerged l (Y.outputsOf sY) → X.op g l g' ≠ 0 →
        ∑ t ∈ S 2 ∩ Finset.Icc 1 (m 2), inputWeight (Y.outputsOf sY) t ≤ B ∧
          ∑ t ∈ S 1 ∩ Finset.Icc 1 (m 1), inputWeight (Z.outputsOf sZ) t ≤ B := by
  rw [Finset.range_eq_Ico] at hr
  choose B hB using fun (z : X.Gen × Y.Gen × Z.Gen) (j : Fin 4) => exists_bound_of_acyclic
    (fun j hj => by
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by rw [Finset.mem_Ico] at hj; omega
      exacts [hZW.1, hYW.1, hX.1]) hr
    {w | HasWeights X 2 g z.1 w ∧ HasWeights Y 1 h z.2.1 w ∧ HasWeights Z 0 c z.2.2 w ∧
      (∀ t, w (0, t) = inputWeight as t / 2) ∧ ∀ t ∈ S 3 ∩ Finset.Icc 1 (m 3), w (3, t) ≤
        ((m 3 + 3 - (X.maslov g - X.maslov z.1 + (Y.maslov h - Y.maslov z.2.1) + (Z.maslov c -
          Z.maslov z.2.2) + (as.map PureElement.maslov).sum + as.length) : ℤ) : ℚ) / 2}
    (fun j hj p hp => by
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by rw [Finset.mem_Ico] at hj; omega
      · exact (exists_change hZW hp c z.2.2).imp fun R hR w hw => hR _ w hw.2.2.1
      · exact (exists_change hYW hp h z.2.1).imp fun R hR w hw => hR _ w hw.2.1
      · exact (exists_change hX hp g z.1).imp fun R hR w hw => hR _ w hw.1)
    (fun t _ => ⟨_, fun w hw => (hw.2.2.2.1 t).le⟩) (fun t ht => ⟨_, fun w hw => hw.2.2.2.2 t ht⟩)
    (j := j) (Finset.mem_Icc.2 ⟨j.1.zero_le, by omega⟩)
  refine ⟨Finset.univ.sup fun z => B z 2 + B z 1, fun g' h' c' l sY sZ hfl hc hm hh hl hne => ?_⟩
  obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
  have hF (j : Fin 4) := hB (g', h', c') j (fun x => if x.1 = 3 then b.totalWeight x.2 / 2 else
    if x.1 = 2 then inputWeight (Y.outputsOf sY) x.2 / 2 else
      if x.1 = 1 then inputWeight (Z.outputsOf sZ) x.2 / 2 else inputWeight as x.2 / 2)
    ⟨hasWeights_single hb (by simp) (by simp [hl.1]), ⟨sY, hh, by simp, by simp [hm.1]⟩,
      ⟨sZ, hc, by simp, by simp [hfl]⟩, by simp, fun t ht => ?_⟩
  · have h1 := Finset.le_sup (f := fun z => B z 2 + B z 1) (Finset.mem_univ (g', h', c'))
    have h2 := hF 2 (inputWeight (Y.outputsOf sY)) (by simp)
    have h3 := hF 1 (inputWeight (Z.outputsOf sZ)) (by simp)
    exact ⟨h2.trans (by omega), h3.trans (by omega)⟩
  · have h1 := hX.2.1 g l g' b hb
    have h2 := totalWeight_le b ht
    have h3 := path_maslov hY sY _ _ hh
    have h4 := path_maslov hZ sZ _ _ hc
    have h5 := hl.2
    have h6 := hm.2
    rw [hfl] at h4
    simp only [if_true]
    refine div_le_div_of_nonneg_right (?_ : ((b.totalWeight t : ℤ) : ℚ) ≤ _) two_pos.le
    exact Int.cast_le.2 (by omega)

/-- **Box tensor products are associative.**  Let `X`, `Y` and `Z` be type DA bimodules between four
lines that are graded by one-manifolds, and let the union of the three one-manifolds have no closed
component: following its oriented arcs never leads back.  Then the tensor products are defined for
both bracketings, and the two differ only by the names of their generators. -/
theorem box_assoc_of_acyclic {X : DAOperations (m 3) (k 3) (S 3) (m 2) (k 2) (S 2)}
    {Y : DAOperations (m 2) (k 2) (S 2) (m 1) (k 1) (S 1)}
    {Z : DAOperations (m 1) (k 1) (S 1) (m 0) (k 0) (S 0)}
    (hX : X.IsDABimodule) (hXW : X.IsGradedBy (W 2)) (hY : Y.IsDABimodule)
    (hYW : Y.IsGradedBy (W 1)) (hZ : Z.IsDABimodule) (hZW : Z.IsGradedBy (W 0))
    (hr : ∀ a, ¬ Relation.TransGen (OrientedArc m S W (Finset.range 3)) a a) :
    (X.IsBoxDefined Y ∧ (X.box Y).IsBoxDefined Z) ∧ (Y.IsBoxDefined Z ∧ X.IsBoxDefined (Y.box Z)) ∧
      ((X.box Y).box Z).IsRelabelledTo (X.box (Y.box Z)) := by
  have hsub {J : Finset ℕ} (hJ : J ⊆ Finset.range 3) (a : ℕ × ℕ) :
      ¬ Relation.TransGen (OrientedArc m S W J) a a := fun h =>
    hr a (Relation.TransGen.mono (fun _ _ ⟨j, hj, h⟩ => ⟨j, hJ hj, h⟩) _ _ h)
  have hXY : Settled X Y := settled_of_acyclic (i := 1) hXW hY hYW (hsub (by decide))
  have hYZ : Settled Y Z := settled_of_acyclic (i := 0) hYW hZ hZW (hsub (by decide))
  have hleft : Settled (X.box Y) Z := settled_of_bound hZ fun p c as => by
    obtain ⟨B, hB⟩ := exists_triple_bound hXW hY hYW hZ hZW hr p.1.1 p.1.2 c as
    refine ⟨B, fun q c' sZ hfl hc l hw hm hlen hne => ?_⟩
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
    obtain ⟨sY, rfl, hh, hx⟩ := exists_steps_of_box hb
    exact (hB q.1.1 q.1.2 c' _ sY sZ hfl hc ⟨hw, hm, by simpa [outputsOf] using hlen⟩ hh (.refl _)
      fun h0 => hx (by rw [h0]; rfl)).2
  have hright : Settled X (Y.box Z) := settled_of_bound (hYZ.isDABimodule_box hY hZ)
    fun g p as => by
      obtain ⟨B, hB⟩ := exists_triple_bound hXW hY hYW hZ hZW hr g p.1.1 p.1.2 as
      refine ⟨B, fun g' q steps hfl hc l hw hm hlen hne => ?_⟩
      obtain ⟨sY, sZ, hh, hc, h1, h2, h3⟩ := exists_runs_of_box steps p q hc
      rw [← h3] at hw hm ⊢
      exact (hB g' q.1.1 q.1.2 l sY sZ (h1.trans hfl) hc (h2 ▸ .refl _) hh
        ⟨hw, hm, by rw [h3]; simpa [outputsOf] using hlen⟩ hne).1
  refine ⟨⟨hXY.isBoxDefined, hleft.isBoxDefined⟩, ⟨hYZ.isBoxDefined, hright.isBoxDefined⟩,
    box_assoc hX hY hZ hXY hYZ hleft hright fun g h c as => ?_⟩
  obtain ⟨B, hB⟩ := exists_triple_bound hXW hY hYW hZ hZW hr g h c as
  obtain ⟨K, hK⟩ := Finite.exists_le fun z : Y.Gen × Z.Gen => -Y.maslov z.1 - Z.maslov z.2
  refine ⟨(Y.maslov h + Z.maslov c + (as.map PureElement.maslov).sum + as.length + B + K).toNat + 1,
    fun n hn N => spread_eq_zero fun q hq => ?_⟩
  obtain ⟨sZ, hfl, hc, hoZ⟩ := exists_steps_of_mem_iterate hq
  suffices hterm : term X.opSum Y.opSum n (g, h) q.1 = 0 by simp [thenOp, hterm]
  refine spread_eq_zero fun r hr => ?_
  obtain ⟨sY, hflY, hh, hoY⟩ := exists_steps_of_mem_iterate hr
  rw [thenOp, opSum_eq_zero fun g' => ?_, Finsupp.mapDomain_zero]
  by_contra hne
  have h1 := (hB g' r.2 q.2 r.1 sY sZ hfl hc (hflY.trans hoZ.symm ▸ .refl _) hh
    (hoY ▸ .refl _) hne).1
  have h2 := path_maslov hY sY _ _ hh
  have h3 := path_maslov hZ sZ _ _ hc
  have h4 := neg_upwardWeight_le_sum_maslov (Y.outputsOf sY)
  have h5 := hK (r.2, q.2)
  have h6 := length_of_mem_iterate Y.opSum n h q.1 r hr
  rw [hflY, ← hoZ] at h2
  rw [hfl] at h3
  rw [← hoY] at h6
  dsimp only at *
  omega

end BorderedKnot.DAOperations
