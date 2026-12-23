import Canon.Topology.SequentialColimit.Lemmas
import Mathlib.Topology.Separation.Basic

/-!
# Compact spaces in sequential unions

A space that is the union of an increasing sequence of spaces with closed points, with the topology
of the union, has the property that every compact subset lies in one of the stages.  When the
stages are included by closed embeddings, a continuous map from a compact space to the union is a
continuous map to one of the stages.

## Main results

* `ComplementaryLemmas.exists_range_subset`: the image of a compact space lies in a stage.
* `ComplementaryLemmas.isClosedEmbedding_of_isSeqUnion`: the inclusions of the stages are closed embeddings
  when those of each stage in the next are.
* `ComplementaryLemmas.exists_lift_of_isSeqUnion`: a map from a compact space factors through every late
  stage.
-/

open Function Set Topology

namespace ComplementaryLemmas

variable {X : Type*} [TopologicalSpace X] {Xs : ℕ → Type*} [∀ n, TopologicalSpace (Xs n)]
  {ι : ∀ n, Xs n → X}

/-- A subset of a union of spaces is closed when all its preimages are closed. -/
theorem isClosed_iff_of_isSeqUnion (h : IsSeqUnion Xs ι) {A : Set X} :
    IsClosed A ↔ ∀ n, IsClosed (ι n ⁻¹' A) := by
  simp only [← isOpen_compl_iff, h.isOpen_iff, preimage_compl]

/-- **Compact sets lie in a stage.**  The image of a compact space in the union of an increasing
sequence of spaces with closed points lies in one of them. -/
theorem exists_range_subset [∀ n, T1Space (Xs n)] (h : IsSeqUnion Xs ι) {K : Type*}
    [TopologicalSpace K] [CompactSpace K] {g : K → X} (hg : Continuous g) :
    ∃ n, range g ⊆ range (ι n) := by
  by_contra hcon
  simp only [not_exists, not_subset] at hcon
  choose x hxg hx using hcon
  have hcl : ∀ A ⊆ range x, IsClosed A := fun A hA => by
    refine (isClosed_iff_of_isSeqUnion h).2 fun l => Set.Finite.isClosed ?_
    refine Set.Finite.of_finite_image (f := ι l) ?_ (h.injective l).injOn
    refine ((Finset.range l).finite_toSet.image x).subset ?_
    rintro p ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hA hy
    refine ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 (lt_of_not_ge fun hil => ?_)), hi⟩
    exact hx i (h.range_mono hil ⟨y, hi.symm⟩)
  have hdisc : IsDiscrete (range x) := by
    refine ⟨discreteTopology_iff_forall_isClosed.2 fun A => ?_⟩
    refine isClosed_induced_iff.2 ⟨Subtype.val '' A, hcl _ ?_, ?_⟩
    · rintro p ⟨q, -, rfl⟩
      exact q.2
    · exact preimage_image_eq _ Subtype.val_injective
  have hfin : (range x).Finite := ((isCompact_range hg).of_isClosed_subset
    (hcl _ subset_rfl) (range_subset_iff.2 hxg)).finite hdisc
  choose k y hy using fun p : range x => h.exists_eq p.1
  have : Finite (range x) := hfin.to_subtype
  obtain ⟨N, hN⟩ := Finite.exists_le k
  exact hx N (h.range_mono (hN ⟨x N, ⟨N, rfl⟩⟩) ⟨_, hy ⟨x N, ⟨N, rfl⟩⟩⟩)

/-- The inclusion of a stage in the union is a closed embedding when the inclusion of each stage in
the next one is. -/
theorem isClosedEmbedding_of_isSeqUnion (h : IsSeqUnion Xs ι) {j : ∀ n, Xs n → Xs (n + 1)}
    (hj : ∀ n, IsClosedEmbedding (j n)) (hιj : ∀ n y, ι (n + 1) (j n y) = ι n y) (n : ℕ) :
    IsClosedEmbedding (ι n) := by
  refine .of_continuous_injective_isClosedMap (h.continuous n) (h.injective n) fun C hC => ?_
  have up : ∀ l, n ≤ l → IsClosed (ι l ⁻¹' (ι n '' C)) := fun l hl => by
    induction l, hl using Nat.le_induction with
    | base => rwa [(h.injective n).preimage_image]
    | succ l hl ih =>
      have e : ι (l + 1) ⁻¹' (ι n '' C) = j l '' (ι l ⁻¹' (ι n '' C)) := by
        ext z
        constructor
        · rintro ⟨c, hc, hz⟩
          obtain ⟨w, hw⟩ := h.range_mono hl ⟨c, rfl⟩
          exact ⟨w, ⟨c, hc, hw.symm⟩, h.injective _ (by rw [hιj, hw, hz])⟩
        · rintro ⟨w, ⟨c, hc, hw⟩, rfl⟩
          exact ⟨c, hc, by rw [hιj, hw]⟩
      exact e ▸ (hj l).isClosedMap _ ih
  have down : ∀ d l, IsClosed (ι (l + d) ⁻¹' (ι n '' C)) → IsClosed (ι l ⁻¹' (ι n '' C)) := by
    intro d
    induction d with
    | zero => exact fun _ h => h
    | succ d ih =>
      refine fun l hl => ih l ?_
      have e : ι (l + d) ⁻¹' (ι n '' C) = j (l + d) ⁻¹' (ι (l + d + 1) ⁻¹' (ι n '' C)) := by
        ext z
        simp only [mem_preimage, hιj]
      exact e ▸ IsClosed.preimage (hj _).continuous hl
  exact (isClosed_iff_of_isSeqUnion h).2 fun l => down n l (up _ (Nat.le_add_left n l))

/-- A continuous map from a compact space to the union factors through every late stage. -/
theorem exists_lift_of_isSeqUnion [∀ n, T1Space (Xs n)] (h : IsSeqUnion Xs ι)
    (hι : ∀ n, IsClosedEmbedding (ι n)) {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {g : K → X} (hg : Continuous g) :
    ∃ k, ∀ l, k ≤ l → ∃ g' : K → Xs l, Continuous g' ∧ ∀ t, ι l (g' t) = g t := by
  obtain ⟨k, hk⟩ := exists_range_subset h hg
  refine ⟨k, fun l hl => ?_⟩
  choose g' hg' using fun t => h.range_mono hl (hk ⟨t, rfl⟩)
  exact ⟨g', (hι l).isInducing.continuous_iff.2 (hg.congr fun t => (hg' t).symm), hg'⟩

/-! ### The quotient that realises a union -/

section Quotient

variable (Xs) (j : ∀ n, Xs n → Xs (n + 1))

/-- Identification of a point of a stage with its image in the next stage. -/
def StageRel (p q : Σ n, Xs n) : Prop :=
  q = ⟨p.1 + 1, j p.1 p.2⟩

/-- The union of a sequence of spaces `Xs n` along maps `j n : Xs n → Xs (n + 1)`. -/
abbrev StageUnion : Type _ :=
  Quot (StageRel Xs j)

variable {Xs j}

omit [∀ n, TopologicalSpace (Xs n)] in
/-- Along injections, points of one stage that agree in the union are equal. -/
theorem eq_of_mk_eq (hj : ∀ n, Injective (j n)) {p q : Σ n, Xs n}
    (h : (Quot.mk _ p : StageUnion Xs j) = Quot.mk _ q) (hpq : p.1 = q.1) : p = q := by
  -- the point of the stage `k + d` over a point of the stage `k`
  let up : ∀ d, (Σ n, Xs n) → Σ n, Xs n := fun d p =>
    Nat.rec p (fun _ r => ⟨r.1 + 1, j r.1 r.2⟩) d
  have up_succ : ∀ d p, up (d + 1) p = up d ⟨p.1 + 1, j p.1 p.2⟩ := fun d p => by
    induction d with
    | zero => rfl
    | succ d ih =>
      change (⟨(up (d + 1) p).1 + 1, j _ (up (d + 1) p).2⟩ : Σ n, Xs n) = _
      rw [ih]
  have up_fst : ∀ d p, (up d p).1 = p.1 + d := fun d p => by
    induction d with
    | zero => rfl
    | succ d ih => exact congrArg (· + 1) ih
  have up_inj : ∀ d p q, p.1 = q.1 → up d p = up d q → p = q := by
    intro d
    induction d with
    | zero => exact fun _ _ _ h => h
    | succ d ih =>
      rintro ⟨n, x⟩ ⟨n', y⟩ hn h
      obtain rfl : n = n' := hn
      rw [up_succ, up_succ] at h
      have h' := ih ⟨n + 1, j n x⟩ ⟨n + 1, j n y⟩ rfl h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
      rw [hj n h']
  have key : ∀ p q : Σ n, Xs n, Relation.EqvGen (StageRel Xs j) p q →
      ∃ a b, up a p = up b q := by
    intro p q hpq
    induction hpq with
    | rel p q hr => exact ⟨1, 0, hr.symm⟩
    | refl p => exact ⟨0, 0, rfl⟩
    | symm p q _ ih =>
      obtain ⟨a, b, h⟩ := ih
      exact ⟨b, a, h.symm⟩
    | trans p q r _ _ ih ih' =>
      obtain ⟨a, b, h⟩ := ih
      obtain ⟨c, d, h'⟩ := ih'
      have add : ∀ a b p, up (a + b) p = up b (up a p) := fun a b p => by
        induction b with
        | zero => rfl
        | succ b ih => exact congrArg (fun r : Σ n, Xs n => (⟨r.1 + 1, j r.1 r.2⟩ : Σ n, Xs n)) ih
      refine ⟨a + c, d + b, ?_⟩
      rw [add a c, h, ← add b c, add d b, ← h', ← add c b, Nat.add_comm b c]
  obtain ⟨a, b, hab⟩ := key p q (Quot.eqvGen_exact h)
  obtain rfl : a = b := by
    have := congrArg Sigma.fst hab
    rw [up_fst, up_fst, hpq] at this
    exact Nat.add_left_cancel this
  exact up_inj a p q hpq hab

/-- The union of a sequence of spaces along continuous injections. -/
theorem isSeqUnion_stageUnion (hj : ∀ n, Injective (j n)) (hjc : ∀ n, Continuous (j n)) :
    IsSeqUnion Xs fun n x => (Quot.mk _ ⟨n, x⟩ : StageUnion Xs j) where
  injective n x y h := by
    have := eq_of_mk_eq hj h rfl
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using this
  exists_comp n := ⟨j n, hjc n, funext fun x =>
    (Quot.sound (r := StageRel Xs j) (a := ⟨n, x⟩) rfl).symm⟩
  exists_eq x := by
    induction x using Quot.ind with
    | mk a => exact ⟨a.1, a.2, rfl⟩
  isOpen_iff U := by
    rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
    rfl

end Quotient

end ComplementaryLemmas
