import Canon.Braid.ExponentSum
import Canon.Braid.PlaneBraid
import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.ConfigurationSpace.GeometricBraidLoops
import Canon.Lemmas.ConfigurationSpace.StandardLoops
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests of geometric braids and their group

Every slice of a braid has `n` points, `1, …, n` at both ends; crossing segments are no braid;
deformation keeps the pairing of the ends and the winding of two strands, so neither one exchange
nor a full twist is trivial, while reparametrising
gives deformable braids with other carriers; stacking puts the left factor below; one strand
gives the trivial group and three do not commute; the standard picture of every word is a braid;
every pairing of the ends is realised; braids stand side by side; they are the loops of
configurations, and the half twists satisfy the braid relations and present the group.
-/

noncomputable section

namespace Braid.PlaneBraidSanity

open Function Set unitInterval

open PlaneBraid

theorem ncard_slice {n : ℕ} (β : PlaneBraid n) (t : I) :
    {z : ℂ | (z, t) ∈ β.carrier}.ncard = n := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  show (Set.range fun i => f i t).ncard = n
  rw [Set.ncard_range_of_injective (hf.injective t), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem slice_zero {n : ℕ} (β : PlaneBraid n) :
    {z : ℂ | (z, 0) ∈ β.carrier} = Set.range fun k : Fin n => ((k : ℕ) : ℂ) + 1 := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  exact hf.range_zero

theorem slice_one {n : ℕ} (β : PlaneBraid n) :
    {z : ℂ | (z, 1) ∈ β.carrier} = Set.range fun k : Fin n => ((k : ℕ) : ℂ) + 1 := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  exact hf.range_one

theorem mem_straight {n : ℕ} (z : ℂ) (t : I) :
    (z, t) ∈ (straight n).carrier ↔ ∃ k : Fin n, ((k : ℕ) : ℂ) + 1 = z :=
  Iff.rfl

/-- Two straight segments that cross are no braid. -/
theorem crossing_segments (β : PlaneBraid 2) :
    β.carrier ≠ {p : ℂ × I | p.1 = 1 + (p.2 : ℝ) ∨ p.1 = 2 - (p.2 : ℝ)} := by
  intro h
  have h' := ncard_slice β ⟨1 / 2, by constructor <;> norm_num⟩
  have e : {z : ℂ | (z, (⟨1 / 2, by constructor <;> norm_num⟩ : I)) ∈ β.carrier} = {3 / 2} := by
    rw [h]
    ext z
    norm_num
  rw [e, Set.ncard_singleton] at h'
  exact absurd h' (by norm_num)

/-- A half turn of two strands, with time running through `a`. -/
def turn (a : I → I) (i : Fin 2) (t : I) : ℂ :=
  3 / 2 + (if i = 0 then -1 else 1) * (1 / 2 * Complex.exp (Real.pi * (a t : ℝ) * Complex.I))

theorem isStrandFamily_turn {a : I → I} (ha : Continuous a) (h0 : a 0 = 0) (h1 : a 1 = 1) :
    IsStrandFamily (turn a) := by
  refine ⟨fun i => by unfold turn; fun_prop, fun t i j h => ?_, ?_, ?_⟩
  · have e := Complex.exp_ne_zero (Real.pi * (a t : ℝ) * Complex.I)
    simp only [turn] at h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact e (by linear_combination h) | exact e (by linear_combination -h)
  · ext z
    simp only [braidEnds, turn, h0, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, Set.mem_range, Fin.exists_fin_two]
    norm_num
  · ext z
    simp only [braidEnds, turn, h1, Set.Icc.coe_one, Complex.ofReal_one, mul_one,
      Complex.exp_pi_mul_I, Set.mem_range, Fin.exists_fin_two]
    norm_num
    exact or_comm

theorem isStrandFamily_exchange : IsStrandFamily (turn id) :=
  isStrandFamily_turn continuous_id rfl rfl

/-- One point standing at `2` is not the strand of a braid on one strand. -/
theorem not_isStrandFamily_shifted : ¬ IsStrandFamily fun (_ : Fin 1) (_ : I) => (2 : ℂ) := by
  intro h
  have h' : (2 : ℂ) ∈ braidEnds 1 := h.range_zero ▸ ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := h'
  fin_cases k
  norm_num at hk

/-- Strands that meet are not the strands of a braid. -/
theorem not_isStrandFamily_meeting :
    ¬ IsStrandFamily fun (i : Fin 2) (t : I) =>
      if i = 0 then 1 + ((t : ℝ) : ℂ) else 2 - ((t : ℝ) : ℂ) := by
  intro h
  refine absurd (h.injective ⟨1 / 2, by constructor <;> norm_num⟩ (a₁ := 0) (a₂ := 1) ?_)
    (by decide)
  norm_num

/-- A strand that jumps is no strand of a braid. -/
theorem not_isStrandFamily_jump :
    ¬ IsStrandFamily fun (_ : Fin 1) (t : I) => if (t : ℝ) = 1 / 2 then (0 : ℂ) else 1 := by
  intro h
  have hc := (h.continuous 0).isOpen_preimage {(1 : ℂ)}ᶜ isOpen_compl_singleton
  have e : (fun t : I => if (t : ℝ) = 1 / 2 then (0 : ℂ) else 1) ⁻¹' {(1 : ℂ)}ᶜ =
      {⟨1 / 2, by constructor <;> norm_num⟩} := by
    ext t
    by_cases ht : (t : ℝ) = 1 / 2 <;> simp [ht, Subtype.ext_iff]
  rw [e] at hc
  exact not_isOpen_singleton _ hc

/-- One exchange of two strands is not deformable to the straight braid. -/
theorem exchange_not_homotopic :
    ∃ β : PlaneBraid 2, ¬ β.Homotopic (straight 2) := by
  refine ⟨ofStrands (isStrandFamily_turn continuous_id rfl rfl), ?_⟩
  rintro ⟨g, hc, hg, h0, h1⟩
  have hconst : ∀ (t : I) (_ : ∀ s, Set.range (fun i => g i (s, t)) = braidEnds 2) (i : Fin 2)
      (s : I), g i (s, t) = g i (0, t) := fun t hr i s =>
    (isPreconnected_univ (α := I)).constant_of_mapsTo (T := braidEnds 2)
      (f := fun s => g i (s, t)) (Set.finite_range _).isDiscrete
      ((hc i).comp (by fun_prop)).continuousOn (fun x _ => hr x ▸ ⟨i, rfl⟩) (Set.mem_univ _)
      (Set.mem_univ _)
  obtain ⟨e, he⟩ := exists_perm_of_strandGraph_eq (hg 0)
    (isStrandFamily_turn continuous_id rfl rfl) h0
  obtain ⟨e', he'⟩ := exists_perm_of_strandGraph_eq (hg 1) (isStrandFamily_const (n := 2)) h1
  have a0 := hconst 0 (fun s => (hg s).range_zero) 0 1
  have a1 := hconst 1 (fun s => (hg s).range_one) 0 1
  rw [congrFun (he' 0) 0, congrFun (he 0) 0] at a0
  rw [congrFun (he' 0) 1, congrFun (he 0) 1] at a1
  simp only [turn, id, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero] at a0
  simp only [turn, id, Set.Icc.coe_one, Complex.ofReal_one, mul_one,
    Complex.exp_pi_mul_I] at a1
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h2 (e 0) with h | h <;> rcases h2 (e' 0) with h' | h' <;> rw [h, h'] at a0 a1 <;>
    revert a0 a1 <;> norm_num

/-- Two strands that go once round each other. -/
def fullTwist (i : Fin 2) (t : I) : ℂ :=
  3 / 2 + (if i = 0 then -1 else 1) * (1 / 2 * Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I))

theorem isStrandFamily_fullTwist : IsStrandFamily fullTwist := by
  refine ⟨fun i => by unfold fullTwist; fun_prop, fun t i j h => ?_, ?_, ?_⟩
  · have e := Complex.exp_ne_zero (2 * Real.pi * (t : ℝ) * Complex.I)
    simp only [fullTwist] at h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact e (by linear_combination h) | exact e (by linear_combination -h)
  all_goals
    ext z
    simp only [braidEnds, fullTwist, Set.Icc.coe_zero, Set.Icc.coe_one, Complex.ofReal_zero,
      Complex.ofReal_one, mul_zero, mul_one, zero_mul, Complex.exp_zero, Complex.exp_two_pi_mul_I,
      Set.mem_range, Fin.exists_fin_two]
    norm_num

/-- A full twist keeps the pairing of the ends and is not deformable to the straight braid: the
braid group is not the symmetric group. -/
theorem fullTwist_not_homotopic :
    ¬ (ofStrands isStrandFamily_fullTwist).Homotopic (straight 2) := by
  rintro ⟨g, hc, hg, h0, h1⟩
  obtain ⟨e, he⟩ := exists_perm_of_strandGraph_eq (hg 0) isStrandFamily_fullTwist h0
  obtain ⟨e', he'⟩ := exists_perm_of_strandGraph_eq (hg 1) (isStrandFamily_const (n := 2)) h1
  have hconst : ∀ (t : I) (_ : ∀ s, Set.range (fun i => g i (s, t)) = braidEnds 2) (i : Fin 2)
      (s : I), g i (s, t) = g i (0, t) := fun t hr i s =>
    (isPreconnected_univ (α := I)).constant_of_mapsTo (T := braidEnds 2)
      (f := fun s => g i (s, t)) (Set.finite_range _).isDiscrete
      ((hc i).comp (by fun_prop)).continuousOn (fun x _ => hr x ▸ ⟨i, rfl⟩) (Set.mem_univ _)
      (Set.mem_univ _)
  have hne : ∀ p : I × I, g 0 p - g 1 p ≠ 0 := fun p =>
    sub_ne_zero.2 fun h => absurd ((hg p.1).injective p.2 h) (by decide)
  let A : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨g 0 p - g 1 p, hne p⟩, Continuous.subtype_mk ((hc 0).sub (hc 1)) _⟩
  let a : I → C(I, {z : ℂ // z ≠ 0}) := fun v =>
    A.comp ((ContinuousMap.const I v).prodMk (ContinuousMap.id I))
  have hA : ∀ (s : I) (t : I), t = 0 ∨ t = 1 → A (s, t) = A (0, t) := by
    intro s t ht
    refine Subtype.ext (?_ : g 0 (s, t) - g 1 (s, t) = g 0 (0, t) - g 1 (0, t))
    have hr : ∀ s, Set.range (fun i => g i (s, t)) = braidEnds 2 := fun s => by
      rcases ht with rfl | rfl
      · exact (hg s).range_zero
      · exact (hg s).range_one
    rw [hconst t hr 0 s, hconst t hr 1 s]
  have hrel : (a 0).HomotopicRel (a 1) {0, 1} :=
    ⟨{ toFun := fun p => A p
       continuous_toFun := A.continuous
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl
       prop' := fun v t ht => hA v t ht }⟩
  set w := g 0 (0, 0) - g 1 (0, 0) with hw
  have hexp : ∀ t : I,
      Complex.exp (Complex.log w + 2 * Real.pi * (t : ℝ) * Complex.I) =
        g 0 (0, t) - g 1 (0, t) := by
    intro t
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hne' : e 0 ≠ e 1 := e.injective.ne (by decide)
    rw [Complex.exp_add, Complex.exp_log (hne _), congrFun (he 0) 0, congrFun (he 1) 0,
      congrFun (he 0) t, congrFun (he 1) t]
    rcases h2 (e 0) with h | h <;> rcases h2 (e 1) with h' | h' <;>
      first
        | exact absurd (h.trans h'.symm) hne'
        | (simp [h, h', fullTwist]; ring)
  have hflat : ∀ t : I, g 0 (1, t) - g 1 (1, t) = w := by
    intro t
    have h0' := congrArg Subtype.val (hA 1 0 (Or.inl rfl))
    change g 0 (1, 0) - g 1 (1, 0) = _ at h0'
    rw [congrFun (he' 0) 0, congrFun (he' 1) 0] at h0'
    rw [congrFun (he' 0) t, congrFun (he' 1) t, h0']
    rfl
  have cov := Complex.isCoveringMap_exp
  have ha : ∀ v : I, a v 0 = (⟨Complex.exp (Complex.log w), Complex.exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) := fun v => by
    refine (hA v 0 (Or.inl rfl)).trans (Subtype.ext ?_)
    exact (Complex.exp_log (hne _)).symm
  have l0 : (fun t : I => Complex.log w + 2 * Real.pi * (t : ℝ) * Complex.I) =
      cov.liftPath (a 0) (Complex.log w) (ha 0) :=
    (cov.eq_liftPath_iff (ha 0)).2
      ⟨by fun_prop, funext fun t => Subtype.ext (hexp t), by simp⟩
  have l1 : (fun _ : I => Complex.log w) = cov.liftPath (a 1) (Complex.log w) (ha 1) :=
    (cov.eq_liftPath_iff (ha 1)).2
      ⟨by fun_prop, funext fun t => Subtype.ext
        ((Complex.exp_log (hne _)).trans (hflat t).symm), rfl⟩
  have h := cov.liftPath_apply_one_eq_of_homotopicRel hrel (Complex.log w) (ha 0) (ha 1)
  rw [← congrFun l0 1, ← congrFun l1 1] at h
  simp [Complex.ext_iff, Real.pi_ne_zero] at h

theorem nontrivial_planeBraidGroup_two : Nontrivial (PlaneBraidGroup 2) := by
  obtain ⟨β, hβ⟩ := exchange_not_homotopic
  exact ⟨⟨PlaneBraidGroup.mk β, PlaneBraidGroup.mk (straight 2),
    fun h => hβ (PlaneBraidGroup.mk_eq_mk_iff.1 h)⟩⟩

theorem mk_straight (n : ℕ) : PlaneBraidGroup.mk (straight n) = 1 := rfl

theorem mk_eq_mk {n : ℕ} (β γ : PlaneBraid n) :
    PlaneBraidGroup.mk β = PlaneBraidGroup.mk γ ↔ β.Homotopic γ :=
  PlaneBraidGroup.mk_eq_mk_iff

theorem mk_mul {n : ℕ} (β γ : PlaneBraid n) :
    PlaneBraidGroup.mk β * PlaneBraidGroup.mk γ = PlaneBraidGroup.mk (β.stack γ) := rfl

theorem group_mul_eq_stack {n : ℕ} (β γ : PlaneBraid n) :
    (PlaneBraidGroup.group (n := n)).mul (PlaneBraidGroup.mk β) (PlaneBraidGroup.mk γ) =
      PlaneBraidGroup.mk (β.stack γ) := rfl

theorem group_inv_eq_reverse {n : ℕ} (β : PlaneBraid n) :
    (PlaneBraidGroup.group (n := n)).inv (PlaneBraidGroup.mk β) = PlaneBraidGroup.mk β.reverse ∧
      (PlaneBraidGroup.group (n := n)).one = PlaneBraidGroup.mk (straight n) :=
  ⟨rfl, rfl⟩

theorem one_mul_mk {n : ℕ} (β : PlaneBraid n) :
    PlaneBraidGroup.mk (straight n) * PlaneBraidGroup.mk β = PlaneBraidGroup.mk β :=
  one_mul _

theorem inv_mk_mul {n : ℕ} (β : PlaneBraid n) :
    PlaneBraidGroup.mk β.reverse * PlaneBraidGroup.mk β = PlaneBraidGroup.mk (straight n) :=
  PlaneBraidGroup.mk_eq_mk_iff.2 (homotopic_reverse_stack β)

/-- The picture of one crossing of the strands `a + 1` and `a + 2` of three. -/
theorem isStrandFamily_letter (a : Fin 2) :
    IsStrandFamily fun (k : Fin 3) (t : I) => strand [(a, true)] k ((1 : ℕ) * (t : ℝ)) + 1 :=
  ⟨fun k => ((contDiff_strand _ k).continuous.comp (by fun_prop)).add continuous_const,
    fun t k l h => strand_injective _ _ (add_right_cancel h),
    by simp only [Set.Icc.coe_zero, mul_zero, strand_zero]; rfl,
    by
      simp only [Set.Icc.coe_one, mul_one]
      rw [show ((1 : ℕ) : ℝ) = (([(a, true)] : List (Fin (3 - 1) × Bool)).length : ℝ) from rfl]
      simp only [strand_length]
      exact (strandPerm _).surjective.range_comp fun k : Fin 3 => ((k : ℕ) : ℂ) + 1⟩

/-- The crossing of the strands `a + 1` and `a + 2`. -/
def letterBraid (a : Fin 2) : PlaneBraid 3 := ofStrands (isStrandFamily_letter a)

theorem letter_zero (a : Fin 2) (k : Fin 3) :
    strand [(a, true)] k ((1 : ℕ) * ((0 : I) : ℝ)) + 1 = ((k : ℕ) : ℂ) + 1 := by
  simp [strand_zero]

theorem letter_one (a : Fin 2) (k : Fin 3) :
    strand [(a, true)] k ((1 : ℕ) * ((1 : I) : ℝ)) + 1 =
      ((strandPerm [(a, true)] k : Fin 3) : ℕ) + 1 := by
  simp only [Set.Icc.coe_one, mul_one]
  rw [show ((1 : ℕ) : ℝ) = (([(a, true)] : List (Fin (3 - 1) × Bool)).length : ℝ) from rfl,
    strand_length]

/-- The order of two crossings matters. -/
theorem not_homotopic_letters :
    ¬ Homotopic ((letterBraid 0).stack (letterBraid 1)) ((letterBraid 1).stack (letterBraid 0)) := by
  obtain ⟨e, he⟩ := exists_perm_trans (isStrandFamily_letter 0) (isStrandFamily_letter 1)
  obtain ⟨e', he'⟩ := exists_perm_trans (isStrandFamily_letter 1) (isStrandFamily_letter 0)
  rw [letterBraid, letterBraid, stack_ofStrands _ _ e he, stack_ofStrands _ _ e' he']
  rintro ⟨g, hc, hg, h0, h1⟩
  obtain ⟨p, hp⟩ := exists_perm_of_strandGraph_eq (hg 0) (isStrandFamily_join _ _ e he) h0
  obtain ⟨q, hq⟩ := exists_perm_of_strandGraph_eq (hg 1) (isStrandFamily_join _ _ e' he') h1
  have hconst : ∀ (t : I), (∀ s, Set.range (fun i => g i (s, t)) = braidEnds 3) → ∀ i,
      g i (0, t) = g i (1, t) := fun t hr i =>
    (isPreconnected_univ (α := I)).constant_of_mapsTo (T := braidEnds 3)
      (f := fun s => g i (s, t)) (Set.finite_range _).isDiscrete
      ((hc i).comp (by fun_prop)).continuousOn (fun x _ => hr x ▸ ⟨i, rfl⟩) (Set.mem_univ _)
      (Set.mem_univ _)
  have cast : ∀ a b : Fin 3, ((a : ℕ) : ℂ) + 1 = ((b : ℕ) : ℂ) + 1 → a = b := fun a b h =>
    Fin.ext (Nat.cast_injective (R := ℂ) (add_right_cancel h))
  have E : ∀ i, strandPerm [((0 : Fin 2), true)] i = e i := fun i =>
    cast _ _ ((letter_one 0 i).symm.trans ((he i).trans (letter_zero 1 _)))
  have E' : ∀ i, strandPerm [((1 : Fin 2), true)] i = e' i := fun i =>
    cast _ _ ((letter_one 1 i).symm.trans ((he' i).trans (letter_zero 0 _)))
  have a0 := hconst 0 (fun s => (hg s).range_zero) (p.symm 0)
  rw [congrFun (hp _) 0, congrFun (hq _) 0, Path.source, Path.source, letter_zero, letter_zero,
    Equiv.apply_symm_apply] at a0
  have a1 := hconst 1 (fun s => (hg s).range_one) (p.symm 0)
  rw [congrFun (hp _) 1, congrFun (hq _) 1, Path.target, Path.target, letter_one, letter_one,
    Equiv.apply_symm_apply, ← cast _ _ a0, ← E 0, ← E' 0] at a1
  exact absurd (cast _ _ a1) (by decide)

/-- Three strands do not commute. -/
theorem exists_planeBraidGroup_three_not_commute :
    ∃ x y : PlaneBraidGroup 3, x * y ≠ y * x :=
  ⟨PlaneBraidGroup.mk (letterBraid 0), PlaneBraidGroup.mk (letterBraid 1), fun h =>
    not_homotopic_letters (PlaneBraidGroup.mk_eq_mk_iff.1
      (by rwa [PlaneBraidGroup.mk_mul_mk, PlaneBraidGroup.mk_mul_mk] at h))⟩

/-- One strand gives the trivial group. -/
theorem planeBraidGroup_one_eq_one (x : PlaneBraidGroup 1) : x = 1 := by
  obtain ⟨β, rfl⟩ : ∃ β, PlaneBraidGroup.mk β = x := Quotient.exists_rep x
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  refine PlaneBraidGroup.mk_eq_mk_iff.2 ⟨fun i p => (1 - (p.1 : ℝ)) * f i p.2 + (p.1 : ℝ),
    fun i => ?_, fun s => ⟨fun i => ?_, fun _ => injective_of_subsingleton _, ?_, ?_⟩, ?_, ?_⟩
  · exact ((continuous_const.sub (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst))).mul ((hf.continuous i).comp continuous_snd)).add
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
  · exact ((continuous_const (y := 1 - ((s : ℝ) : ℂ))).mul (hf.continuous i)).add
      (continuous_const (y := ((s : ℝ) : ℂ)))
  · have h0 : f 0 0 = 1 := by
      obtain ⟨k, hk⟩ := (hf.range_zero ▸ ⟨0, rfl⟩ : f 0 0 ∈ braidEnds 1)
      simpa [Subsingleton.elim k 0] using hk.symm
    ext z
    simp [braidEnds, h0, eq_comm]
  · have h0 : f 0 1 = 1 := by
      obtain ⟨k, hk⟩ := (hf.range_one ▸ ⟨0, rfl⟩ : f 0 1 ∈ braidEnds 1)
      simpa [Subsingleton.elim k 0] using hk.symm
    ext z
    simp [braidEnds, h0, eq_comm]
  · simp [ofStrands]
  · simp [strandGraph, straight, ofStrands]

/-- One strand of the braid joins `a` at the bottom to `b` at the top. -/
def EndsAt {n : ℕ} (β : PlaneBraid n) (a b : ℂ) : Prop :=
  ∃ f : Fin n → I → ℂ, IsStrandFamily f ∧ strandGraph f = β.carrier ∧ ∃ i, f i 0 = a ∧ f i 1 = b

theorem endsAt_of_homotopic {n : ℕ} {β γ : PlaneBraid n} {a b : ℂ} (h : Homotopic β γ)
    (hb : EndsAt β a b) : EndsAt γ a b := by
  obtain ⟨g, hc, hg, h0, h1⟩ := h
  obtain ⟨f, hf, ef, i, hi, hi'⟩ := hb
  obtain ⟨p, hp⟩ := exists_perm_of_strandGraph_eq hf (hg 0) (ef.trans h0.symm)
  have hconst : ∀ t : I, (∀ s, Set.range (fun k => g k (s, t)) = braidEnds n) → ∀ k,
      g k (1, t) = g k (0, t) := fun t hr k =>
    (isPreconnected_univ (α := I)).constant_of_mapsTo (T := braidEnds n)
      (f := fun s => g k (s, t)) (Set.finite_range _).isDiscrete
      ((hc k).comp (by fun_prop)).continuousOn (fun x _ => hr x ▸ ⟨k, rfl⟩) (Set.mem_univ _)
      (Set.mem_univ _)
  refine ⟨fun k t => g k (1, t), hg 1, h1, p i, ?_, ?_⟩
  · show g (p i) (1, 0) = a
    rw [hconst 0 (fun s => (hg s).range_zero), ← congrFun (hp i) 0, hi]
  · show g (p i) (1, 1) = b
    rw [hconst 1 (fun s => (hg s).range_one), ← congrFun (hp i) 1, hi']

theorem endsAt_letters :
    EndsAt ((letterBraid 0).stack (letterBraid 1)) 1 3 := by
  obtain ⟨e, he⟩ := exists_perm_trans (isStrandFamily_letter 0) (isStrandFamily_letter 1)
  refine ⟨_, isStrandFamily_join (isStrandFamily_letter 0) (isStrandFamily_letter 1) e he,
    ?_, 0, ?_, ?_⟩
  · rw [strandGraph_join]; rfl
  · rw [Path.source, letter_zero]; norm_num
  · have E : strandPerm [((0 : Fin 2), true)] (0 : Fin 3) = e 0 := Fin.ext
      (Nat.cast_injective (R := ℂ) (add_right_cancel
        ((letter_one 0 0).symm.trans ((he 0).trans (letter_zero 1 _)))))
    rw [Path.target, letter_one, ← E, show strandPerm [((1 : Fin 2), true)]
      (strandPerm [((0 : Fin 2), true)] (0 : Fin 3)) = (2 : Fin 3) by decide]
    norm_num

/-- In a product the strand from `1` first follows the left factor, to `2`, and then the right
one, to `3`. -/
theorem mul_letters_endsAt (δ : PlaneBraid 3)
    (h : (PlaneBraidGroup.group (n := 3)).mul (PlaneBraidGroup.mk (letterBraid 0))
      (PlaneBraidGroup.mk (letterBraid 1)) = PlaneBraidGroup.mk δ) : EndsAt δ 1 3 :=
  endsAt_of_homotopic (PlaneBraidGroup.mk_eq_mk_iff.1 h) endsAt_letters

/-- The two orders of two crossings give two classes. -/
theorem mk_letters_ne : PlaneBraidGroup.mk ((letterBraid 0).stack (letterBraid 1)) ≠
    PlaneBraidGroup.mk ((letterBraid 1).stack (letterBraid 0)) :=
  fun h => not_homotopic_letters (PlaneBraidGroup.mk_eq_mk_iff.1 h)

/-- The square of a time. -/
def square : I → I := fun t => ⟨(t : ℝ) * t, mul_nonneg t.2.1 t.2.1,
  mul_le_one₀ t.2.2 t.2.1 t.2.2⟩

/-- Deformable braids need not be equal. -/
theorem homotopic_ne :
    ∃ β γ : PlaneBraid 2, β.Homotopic γ ∧ β.carrier ≠ γ.carrier := by
  have hs : IsStrandFamily (turn square) :=
    isStrandFamily_turn (by unfold square; fun_prop) (Subtype.ext (by simp [square]))
      (Subtype.ext (by simp [square]))
  refine ⟨ofStrands (isStrandFamily_turn continuous_id rfl rfl), ofStrands hs,
    homotopic_reparam (F := turn id) (a := id) (b := square) (fun i => by unfold turn; fun_prop)
      (isStrandFamily_turn continuous_id rfl rfl).injective continuous_id
      (by unfold square; fun_prop) (Subtype.ext (by simp [square]))
      (Subtype.ext (by simp [square])) _ _, fun h => ?_⟩
  have hm : (turn id 1 ⟨1 / 2, by constructor <;> norm_num⟩,
      (⟨1 / 2, by constructor <;> norm_num⟩ : I)) ∈ strandGraph (turn square) := by
    rw [show strandGraph (turn square) = (ofStrands hs).carrier from rfl, ← h]
    exact ⟨1, rfl⟩
  obtain ⟨i, hi⟩ := hm
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have e2 : Complex.exp (Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have e4 : Complex.exp (Real.pi * ((1 / 2 * (1 / 2) : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * ((1 / 2 * (1 / 2) : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  fin_cases i <;> simp only [turn, square, id, e2, e4] at hi <;>
    norm_num [Complex.ext_iff] at hi

/-- In a product the left factor fills the times up to one half. -/
theorem mem_stack_left {n : ℕ} (β γ : PlaneBraid n) (z : ℂ) :
    (z, (⟨1 / 4, by constructor <;> norm_num⟩ : I)) ∈ (β.stack γ).carrier ↔
      (z, (⟨1 / 2, by constructor <;> norm_num⟩ : I)) ∈ β.carrier := by
  have e : firstHalf ⟨1 / 4, by constructor <;> norm_num⟩ =
      (⟨1 / 2, by constructor <;> norm_num⟩ : I) := by
    rw [firstHalf, Set.projIcc_of_mem _ (by constructor <;> norm_num)]
    exact Subtype.ext (by norm_num)
  show (if _ then _ else _) ↔ _
  rw [if_pos (by norm_num), e]

theorem mem_stack_right {n : ℕ} (β γ : PlaneBraid n) (z : ℂ) :
    (z, (⟨3 / 4, by constructor <;> norm_num⟩ : I)) ∈ (β.stack γ).carrier ↔
      (z, (⟨1 / 2, by constructor <;> norm_num⟩ : I)) ∈ γ.carrier := by
  have e : secondHalf ⟨3 / 4, by constructor <;> norm_num⟩ =
      (⟨1 / 2, by constructor <;> norm_num⟩ : I) := by
    rw [secondHalf, Set.projIcc_of_mem _ (by constructor <;> norm_num)]
    exact Subtype.ext (by norm_num)
  show (if _ then _ else _) ↔ _
  rw [if_neg (by norm_num), e]

/-- The standard picture of a word, moved one step to the right and with depth as time, is a
braid. -/
theorem exists_carrier_eq_geometricBraid {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ β : PlaneBraid n, β.carrier =
      {p : ℂ × I | !₂[p.1.re - 1, p.1.im, 1 - (p.2 : ℝ)] ∈ geometricBraid w} := by
  refine ⟨ofStrands (f := fun k t => strand w k (w.length * (t : ℝ)) + 1) ⟨fun k => ?_,
    fun t k l h => strand_injective w _ (add_right_cancel h), ?_, ?_⟩, ?_⟩
  · exact ((contDiff_strand w k).continuous.comp (by fun_prop)).add continuous_const
  · simp only [Set.Icc.coe_zero, mul_zero, strand_zero]; rfl
  · simp only [Set.Icc.coe_one, mul_one, strand_length]
    exact (strandPerm w).surjective.range_comp fun k : Fin n => ((k : ℕ) : ℂ) + 1
  · ext p
    rw [Set.mem_ofPred_eq, mk_mem_geometricBraid_iff, sub_sub_cancel]
    refine ⟨fun ⟨k, hk⟩ => ⟨by linarith [p.2.2.2], by linarith [p.2.2.1], k, ?_⟩,
      fun ⟨_, _, k, hk⟩ => ⟨k, ?_⟩⟩
    · rw [← hk]
      apply Complex.ext <;> simp
    · show strand w k _ + 1 = p.1
      rw [hk]
      apply Complex.ext <;> simp

/-- The bottom point of a strand goes to any top point: these strands climb at distinct heights. -/
def permStrands {n : ℕ} (e : Equiv.Perm (Fin n)) (k : Fin n) (t : I) : ℂ :=
  ((1 - (t : ℝ) : ℝ) : ℂ) * slot k + ((t : ℝ) : ℂ) * slot (e k) +
    (((t : ℝ) * (1 - (t : ℝ)) * k : ℝ) : ℂ) * Complex.I

theorem isStrandFamily_permStrands {n : ℕ} (e : Equiv.Perm (Fin n)) :
    IsStrandFamily (permStrands e) := by
  refine ⟨fun k => by unfold permStrands; fun_prop, fun t a b h => ?_, ?_, ?_⟩
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [permStrands, slot] at hre him
    rcases him with ht | ht | ht
    · exact Fin.ext ht
    · exact Fin.ext (by simpa [ht] using hre)
    · have : (t : ℝ) = 1 := by linarith
      exact e.injective (Fin.ext (by simpa [this] using hre))
  · exact congrArg Set.range (funext fun k => by simp [permStrands, slot])
  · refine (congrArg Set.range (funext fun k => ?_)).trans
      (e.surjective.range_comp fun k : Fin n => slot k)
    simp [permStrands, slot]

/-- Every pairing of the bottom ends with the top ends is that of a braid. -/
theorem exists_braid_permuting {n : ℕ} (e : Equiv.Perm (Fin n)) :
    ∃ f : Fin n → I → ℂ, IsStrandFamily f ∧ ∀ k, f k 0 = slot k ∧ f k 1 = slot (e k) :=
  ⟨permStrands e, isStrandFamily_permStrands e, fun k =>
    ⟨by simp [permStrands, slot], by simp [permStrands, slot]⟩⟩

/-- A braid consists of `n` disjoint closed intervals, each meeting every height once. -/
theorem exists_homeomorph_arcs {n : ℕ} (β : PlaneBraid n) :
    ∃ a : (Fin n × I) ≃ₜ β.carrier, ∀ i t, ((a (i, t) : ℂ × I)).2 = t := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  let F : Fin n × I → (ofStrands hf).carrier := fun p => ⟨(f p.1 p.2, p.2), p.1, rfl⟩
  have hc : Continuous F := Continuous.subtype_mk (Continuous.prodMk
    (continuous_prod_of_discrete_left.2 fun i => hf.continuous i) continuous_snd) _
  have hb : Bijective F := by
    refine ⟨fun p q h => ?_, fun ⟨⟨z, t⟩, i, hi⟩ => ⟨(i, t), Subtype.ext (Prod.ext hi rfl)⟩⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    obtain ⟨a, t⟩ := p
    obtain ⟨b, u⟩ := q
    change t = u at e2
    subst e2
    exact Prod.ext (hf.injective t e1) rfl
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb) hc, fun _ _ => rfl⟩

/-- A braid and a closed loop beside it are no braid. -/
theorem carrier_ne_union_loop {n : ℕ} (β γ : PlaneBraid n) (z : ℂ) (t : I)
    (h : (z, t) ∉ β.carrier) : γ.carrier ≠ β.carrier ∪ {(z, t)} := by
  intro e
  have hn := ncard_slice γ t
  rw [e, show {w : ℂ | (w, t) ∈ β.carrier ∪ {(z, t)}} = insert z {w | (w, t) ∈ β.carrier} by
    ext w; simp, Set.ncard_insert_of_notMem (by simpa using h) (by
      obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
      exact Set.finite_range fun i => f i t), ncard_slice] at hn
  omega

/-- After a quarter of a counterclockwise exchange, the strand from `2` is above the real axis. -/
theorem exchange_quarter :
    ((3 / 2 + 1 / 2 * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) : ℂ),
        (⟨1 / 4, by constructor <;> norm_num⟩ : I)) ∈
      (ofStrands isStrandFamily_exchange).carrier :=
  ⟨1, by
    show turn id 1 _ = _
    simp [turn, show (Real.pi : ℂ) * (4 : ℂ)⁻¹ = (Real.pi : ℂ) / 4 from rfl]⟩

/-- The straight braid is the same in every slice. -/
theorem straight_slice {n : ℕ} (t : I) :
    {z : ℂ | (z, t) ∈ (straight n).carrier} = {z : ℂ | (z, 0) ∈ (straight n).carrier} := rfl

/-- The straight braid lies over the real line. -/
theorem straight_im {n : ℕ} (z : ℂ) (t : I) (h : (z, t) ∈ (straight n).carrier) : z.im = 0 := by
  obtain ⟨k, hk⟩ := h
  simp [← show ((k : ℕ) : ℂ) + 1 = z from hk]

/-- Taking away the last strand of a straight braid leaves a straight braid. -/
theorem straight_erase_last {n : ℕ} :
    (straight (n + 1)).carrier \ {p | p.1 = slot n} = (straight n).carrier := by
  ext ⟨z, t⟩
  simp only [Set.mem_sdiff, mem_straight, Fin.exists_fin_succ', Fin.val_castSucc, Fin.val_last,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h | h, hne⟩
    exacts [h, absurd h.symm hne]
  · exact fun ⟨k, hk⟩ => ⟨.inl ⟨k, hk⟩, fun e => by
      simp [← hk, slot] at e; omega⟩

/-- The straight braid is reversed to itself. -/
theorem straight_reverse (n : ℕ) : (straight n).reverse = straight n := rfl

/-- Squeezing the plane to the left of `m + 1/2`, keeping the points left of `m`. -/
def squeezeLeft (m : ℕ) (z : ℂ) : ℂ :=
  ⟨min z.re m + max (z.re - m) 0 / (2 * (1 + max (z.re - m) 0)), z.im⟩

/-- Squeezing the plane to the right of `m + 1/2`, keeping the points right of `m + 1`. -/
def squeezeRight (m : ℕ) (z : ℂ) : ℂ :=
  ⟨max z.re (m + 1) - max ((m + 1) - z.re) 0 / (2 * (1 + max ((m + 1) - z.re) 0)), z.im⟩

theorem injective_squeeze_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a / (2 * (1 + a)) = b / (2 * (1 + b))) : a = b := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  linarith

theorem squeeze_aux_lt {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ a / (2 * (1 + a)) ∧ a / (2 * (1 + a)) < 1 / 2 :=
  ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩

theorem squeezeLeft_lt (m : ℕ) (z : ℂ) : (squeezeLeft m z).re < m + 1 / 2 := by
  have := (squeeze_aux_lt (le_max_right (z.re - m) 0)).2
  have := min_le_right z.re (m : ℝ)
  simp only [squeezeLeft]; linarith

theorem lt_squeezeRight (m : ℕ) (z : ℂ) : (m : ℝ) + 1 / 2 < (squeezeRight m z).re := by
  have := (squeeze_aux_lt (le_max_right ((m + 1) - z.re) 0)).2
  have := le_max_right z.re ((m : ℝ) + 1)
  simp only [squeezeRight]; linarith

theorem squeezeLeft_injective (m : ℕ) : Injective (squeezeLeft m) := fun z w h => by
  obtain ⟨hr, hi⟩ := Complex.ext_iff.1 h
  refine Complex.ext ?_ hi
  simp only [squeezeLeft] at hr
  rcases le_total z.re m with hz | hz <;> rcases le_total w.re m with hw | hw
  all_goals simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, sub_nonneg, sub_nonpos,
    hz, hw, zero_div, add_zero] at hr
  · exact hr
  · have := (squeeze_aux_lt (sub_nonneg.2 hw)).1
    have h0 := injective_squeeze_aux (le_refl 0) (sub_nonneg.2 hw) (by simp; linarith)
    linarith
  · have := (squeeze_aux_lt (sub_nonneg.2 hz)).1
    have h0 := injective_squeeze_aux (le_refl 0) (sub_nonneg.2 hz) (by simp; linarith)
    linarith
  · linarith [injective_squeeze_aux (sub_nonneg.2 hz) (sub_nonneg.2 hw) (by linarith)]

theorem squeezeRight_injective (m : ℕ) : Injective (squeezeRight m) := fun z w h => by
  obtain ⟨hr, hi⟩ := Complex.ext_iff.1 h
  refine Complex.ext ?_ hi
  simp only [squeezeRight] at hr
  rcases le_total z.re (m + 1) with hz | hz <;> rcases le_total w.re (m + 1) with hw | hw
  all_goals simp only [max_eq_left, max_eq_right, sub_nonneg, sub_nonpos,
    hz, hw, zero_div, sub_zero] at hr
  · linarith [injective_squeeze_aux (sub_nonneg.2 hz) (sub_nonneg.2 hw) (by linarith)]
  · have := (squeeze_aux_lt (sub_nonneg.2 hz)).1
    have h0 := injective_squeeze_aux (le_refl 0) (sub_nonneg.2 hz) (by simp; linarith)
    linarith
  · have := (squeeze_aux_lt (sub_nonneg.2 hw)).1
    have h0 := injective_squeeze_aux (le_refl 0) (sub_nonneg.2 hw) (by simp; linarith)
    linarith
  · exact hr

theorem continuous_squeezeLeft (m : ℕ) : Continuous (squeezeLeft m) := by
  have e : squeezeLeft m = fun z : ℂ =>
      ((min z.re m + max (z.re - m) 0 / (2 * (1 + max (z.re - m) 0)) : ℝ) : ℂ) +
        (z.im : ℂ) * Complex.I := funext fun z => by
      apply Complex.ext <;> simp [squeezeLeft, -Complex.ofReal_add, -Complex.ofReal_div]
  rw [e]
  refine (Complex.continuous_ofReal.comp ?_).add (by fun_prop)
  exact (by fun_prop : Continuous fun z : ℂ => min z.re (m : ℝ)).add
    (Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity)

theorem continuous_squeezeRight (m : ℕ) : Continuous (squeezeRight m) := by
  have e : squeezeRight m = fun z : ℂ =>
      ((max z.re (m + 1) - max ((m + 1) - z.re) 0 / (2 * (1 + max ((m + 1) - z.re) 0)) : ℝ) : ℂ) +
        (z.im : ℂ) * Complex.I := funext fun z => by
      apply Complex.ext <;> simp [squeezeRight, -Complex.ofReal_sub, -Complex.ofReal_div]
  rw [e]
  refine (Complex.continuous_ofReal.comp ?_).add (by fun_prop)
  exact (by fun_prop : Continuous fun z : ℂ => max z.re ((m : ℝ) + 1)).sub
    (Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity)

theorem squeezeLeft_slot {m : ℕ} (k : Fin m) : squeezeLeft m (slot k) = slot k := by
  have h : ((k : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  have e : (slot k).re = (k : ℕ) + 1 := by simp [slot]
  apply Complex.ext
  · simp only [squeezeLeft, e, min_eq_left h, max_eq_right (sub_nonpos.2 h), zero_div, add_zero]
  · simp [squeezeLeft]

theorem squeezeRight_slot (m k : ℕ) : squeezeRight m (slot k + m) = slot (m + k) := by
  have e : (slot k + m).re = (m : ℝ) + 1 + k := by simp [slot]; ring
  have h : (m : ℝ) + 1 ≤ m + 1 + k := by simp
  apply Complex.ext
  · simp only [squeezeRight, e, max_eq_left h, max_eq_right (sub_nonpos.2 h), zero_div, sub_zero]
    simp [slot]; ring
  · simp [squeezeRight, slot]

theorem exists_fin_add {m k : ℕ} {P : Fin (m + k) → Prop} :
    (∃ i, P i) ↔ (∃ i, P (Fin.castAdd k i)) ∨ ∃ i, P (Fin.natAdd m i) := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun h => h.elim (fun ⟨i, h⟩ => ⟨_, h⟩) fun ⟨i, h⟩ => ⟨_, h⟩⟩
  induction i using Fin.addCases with
  | left i => exact .inl ⟨i, hi⟩
  | right i => exact .inr ⟨i, hi⟩

/-- A braid on `m` strands and a braid on `k` strands side by side are a braid on `m + k`. -/
theorem exists_juxtaposition {m k : ℕ} (β : PlaneBraid m) (γ : PlaneBraid k) :
    ∃ δ : PlaneBraid (m + k), ∀ z t, (z, t) ∈ δ.carrier ↔
      (∃ w, (w, t) ∈ β.carrier ∧ squeezeLeft m w = z) ∨
        ∃ w, (w, t) ∈ γ.carrier ∧ squeezeRight m (w + m) = z := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  obtain ⟨g, hg, rfl⟩ := γ.exists_eq_ofStrands
  let F : Fin (m + k) → I → ℂ := Fin.addCases (fun i t => squeezeLeft m (f i t))
    fun j t => squeezeRight m (g j t + m)
  have ends : ∀ t, Set.range (fun i => f i t) = braidEnds m →
      Set.range (fun j => g j t) = braidEnds k → Set.range (fun i => F i t) = braidEnds (m + k) := by
    intro t h h'
    ext z
    simp only [braidEnds, Set.mem_range, F, exists_fin_add, Fin.addCases_left,
      Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
    refine or_congr ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩ ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨l, hl⟩ := h.subset ⟨i, rfl⟩
      exact ⟨l, (squeezeLeft_slot l).symm.trans ((congrArg _ hl).trans hi)⟩
    · obtain ⟨l, hl⟩ := h.superset ⟨i, rfl⟩
      exact ⟨l, (congrArg _ hl).trans ((squeezeLeft_slot i).trans hi)⟩
    · obtain ⟨l, hl⟩ := h'.subset ⟨i, rfl⟩
      exact ⟨l, ((squeezeRight_slot m l).symm.trans
        ((congrArg (fun w : ℂ => squeezeRight m (w + m)) hl).trans hi))⟩
    · obtain ⟨l, hl⟩ := h'.superset ⟨i, rfl⟩
      exact ⟨l, (congrArg (fun w : ℂ => squeezeRight m (w + m)) hl).trans
        ((squeezeRight_slot m i).trans hi)⟩
  have hF : IsStrandFamily F := by
    refine ⟨fun i => ?_, fun t i j h => ?_, ends 0 hf.range_zero hg.range_zero,
      ends 1 hf.range_one hg.range_one⟩
    · induction i using Fin.addCases with
      | left i => simpa [F] using! (continuous_squeezeLeft m).comp (hf.continuous i)
      | right j =>
        simpa [F] using! (continuous_squeezeRight m).comp ((hg.continuous j).add continuous_const)
    · induction i using Fin.addCases with
      | left i => induction j using Fin.addCases with
        | left j =>
          simp only [F, Fin.addCases_left] at h
          exact congrArg _ (hf.injective t (squeezeLeft_injective m h))
        | right j =>
          simp only [F, Fin.addCases_left, Fin.addCases_right] at h
          linarith [squeezeLeft_lt m (f i t), lt_squeezeRight m (g j t + m),
            congrArg Complex.re h]
      | right i => induction j using Fin.addCases with
        | left j =>
          simp only [F, Fin.addCases_left, Fin.addCases_right] at h
          linarith [squeezeLeft_lt m (f j t), lt_squeezeRight m (g i t + m),
            congrArg Complex.re h]
        | right j =>
          simp only [F, Fin.addCases_right] at h
          exact congrArg _ (hg.injective t (add_right_cancel (squeezeRight_injective m h)))
  refine ⟨ofStrands hF, fun z t => ?_⟩
  simp [ofStrands, strandGraph, F, exists_fin_add]

/-- The exchange repeated is not deformable to the straight braid. -/
theorem exchange_stack_not_homotopic :
    ¬ Homotopic ((ofStrands isStrandFamily_exchange).stack (ofStrands isStrandFamily_exchange))
      (straight 2) := by
  intro h
  refine fullTwist_not_homotopic (Homotopic.trans ?_ h)
  obtain ⟨e, he⟩ := exists_perm_trans isStrandFamily_exchange isStrandFamily_exchange
  rw [stack_ofStrands _ _ e he]
  suffices ext' : strandGraph fullTwist =
      strandGraph fun i => ⇑(joinStrands isStrandFamily_exchange isStrandFamily_exchange e he i) by
    rw [show ofStrands isStrandFamily_fullTwist = ofStrands (isStrandFamily_join _ _ e he) from
      PlaneBraid.ext ext']
    exact Homotopic.refl _
  have he0 : e 0 = 1 := by
    have := he 0
    rcases (Fin.exists_fin_two.1 ⟨e 0, rfl⟩ : e 0 = 0 ∨ e 0 = 1) with h | h
    · rw [h] at this; norm_num [turn] at this
    · exact h
  have he1 : e 1 = 0 := by
    rcases (Fin.exists_fin_two.1 ⟨e 1, rfl⟩ : e 1 = 0 ∨ e 1 = 1) with h | h
    · exact h
    · exact absurd (e.injective (he0.trans h.symm)) (by decide)
  refine congrArg strandGraph (funext fun i => funext fun t => ?_)
  simp only [joinStrands, Path.trans_apply]
  split_ifs with ht <;> simp only [Path.coe_mk_mk] <;> fin_cases i <;>
    simp only [fullTwist, turn, id, he0, he1, Fin.zero_eta, Fin.mk_one, if_true, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, if_false, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
      Complex.ofReal_one]
  all_goals
    have key : ∀ x : ℂ, 2 * (Real.pi : ℂ) * x * Complex.I =
        Real.pi * Complex.I + Real.pi * (2 * x - 1) * Complex.I := fun x => by ring
    first
      | (simp; ring_nf; done)
      | (rw [key, Complex.exp_add, Complex.exp_pi_mul_I]; simp)

open UnorderedConfigurationSpace in
/-- The graph of a loop of configurations at `{1, …, n}` is a braid. -/
theorem exists_carrier_eq_loopGraph {n : ℕ} (γ : Path (planeBase n) (planeBase n)) :
    ∃ β : PlaneBraid n, β.carrier = loopGraph γ := by
  obtain ⟨f, hf, -, hg, hp⟩ := exists_strands γ (w₀ := orderedBase n) rfl
  exact ⟨⟨loopGraph γ, fun i => f i, ⟨fun i => (f i).continuous, hf,
    (hp 0).symm.trans (congrArg points γ.source), (hp 1).symm.trans (congrArg points γ.target)⟩,
    hg.symm⟩, rfl⟩

open UnorderedConfigurationSpace in
/-- Every braid is the graph of a loop of configurations. -/
theorem exists_loopGraph_eq_carrier {n : ℕ} (β : PlaneBraid n) :
    ∃ γ : Path (planeBase n) (planeBase n), loopGraph γ = β.carrier := by
  obtain ⟨f, hf, e⟩ := β.exists_strands
  exact ⟨strandPath (w₀ := orderedBase n) (fun i => ⟨f i, hf.continuous i⟩) hf.injective
    (fun i => hf.range_zero.subset ⟨i, rfl⟩) (fun i => hf.range_one.subset ⟨i, rfl⟩), e⟩

open UnorderedConfigurationSpace in
/-- Loops are homotopic exactly when their graphs are deformable into each other. -/
theorem homotopic_iff_of_loopGraph {n : ℕ} {γ δ : Path (planeBase n) (planeBase n)}
    {β β' : PlaneBraid n} (hβ : β.carrier = loopGraph γ) (hβ' : β'.carrier = loopGraph δ) :
    β.Homotopic β' ↔ γ.Homotopic δ := by
  refine Iff.trans ⟨?_, ?_⟩ (homotopic_iff_exists_deformation (w₀ := orderedBase n) γ δ).symm
  · rintro ⟨g, hc, hg, h0, h1⟩
    exact ⟨fun i => ⟨g i, hc i⟩, fun p => (hg p.1).injective p.2,
      fun s i => ⟨(hg s).range_zero.subset ⟨i, rfl⟩, (hg s).range_one.subset ⟨i, rfl⟩⟩,
      (h0.trans hβ).symm, (h1.trans hβ').symm⟩
  · rintro ⟨g, hg, hends, h0, h1⟩
    have hrange : ∀ f : Fin n → ℂ, Injective f → (∀ i, f i ∈ Set.range (orderedBase n).1) →
        Set.range f = braidEnds n := fun f hf h =>
      congrArg points (mk_eq_of_forall_mem (w := ⟨f, hf⟩) (w₀ := orderedBase n) h)
    exact ⟨fun i => g i, fun i => (g i).continuous, fun s => ⟨fun i => (g i).continuous.comp
      (continuous_const.prodMk continuous_id), fun t => hg _, hrange _ (hg _) fun i => (hends s i).1,
      hrange _ (hg _) fun i => (hends s i).2⟩, h0.symm.trans hβ.symm, h1.symm.trans hβ'.symm⟩

/-- The braid of a loop. -/
def braidOfLoop {n : ℕ} (γ : Path (planeBase n) (planeBase n)) : PlaneBraid n :=
  ⟨loopGraph γ, by
    obtain ⟨β, h⟩ := exists_carrier_eq_loopGraph γ
    exact h ▸ β.exists_strands⟩

/-- The braid of a concatenation is the stack, the first loop below. -/
theorem braidOfLoop_trans {n : ℕ} (γ δ : Path (planeBase n) (planeBase n)) :
    braidOfLoop (γ.trans δ) = (braidOfLoop γ).stack (braidOfLoop δ) := by
  refine PlaneBraid.ext (Set.ext fun ⟨z, t⟩ => ?_)
  show z ∈ UnorderedConfigurationSpace.points ((γ.trans δ) t) ↔
    if (t : ℝ) ≤ 1 / 2 then z ∈ UnorderedConfigurationSpace.points (γ (firstHalf t))
    else z ∈ UnorderedConfigurationSpace.points (δ (secondHalf t))
  rw [Path.trans_apply]
  split_ifs with h
  · rw [firstHalf, Set.projIcc_of_mem _ ((mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩)]
  · rw [secondHalf, Set.projIcc_of_mem _ (two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩)]

/-- The counterclockwise exchange of the strands at `j + 1` and `j + 2`. -/
def halfTwistBraid {n : ℕ} (j : Fin (n - 1)) : PlaneBraid n := braidOfLoop (halfTwistLoop j)

/-- The classes of the exchanges present the group: Artin's group maps isomorphically onto it. -/
theorem exists_artin_iso (n : ℕ) :
    ∃ Φ : BraidGroup n ≃* PlaneBraidGroup n,
      ∀ j, Φ (BraidGroup.σ j) = PlaneBraidGroup.mk (halfTwistBraid j) := by
  obtain ⟨φ, hφ, -, hσ⟩ := ConfigurationSpace.exists_hom_bijective_natTuple n
  let G : ConfigBraidGroup n →* PlaneBraidGroup n :=
    MonoidHom.mk'
      (fun a => Quotient.lift (fun γ => PlaneBraidGroup.mk (braidOfLoop γ))
        (fun γ δ h => PlaneBraidGroup.mk_eq_mk_iff.2 ((homotopic_iff_of_loopGraph rfl rfl).2 h))
        (FundamentalGroup.toPath a.unop))
      fun a b => by
        induction a using MulOpposite.rec' with
        | h a =>
        induction b using MulOpposite.rec' with
        | h b =>
        induction a using Path.Homotopic.Quotient.ind with
        | mk γ =>
        induction b using Path.Homotopic.Quotient.ind with
        | mk δ =>
        exact congrArg PlaneBraidGroup.mk (braidOfLoop_trans γ δ)
  have hG : Bijective G := by
    refine ⟨fun a b h => ?_, ?_⟩
    · induction a using MulOpposite.rec' with
      | h a =>
      induction b using MulOpposite.rec' with
      | h b =>
      induction a using Path.Homotopic.Quotient.ind with
      | mk γ =>
      induction b using Path.Homotopic.Quotient.ind with
      | mk δ =>
      exact congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2
        ((homotopic_iff_of_loopGraph rfl rfl).1 (PlaneBraidGroup.mk_eq_mk_iff.1 h)))
    · rintro ⟨β⟩
      obtain ⟨γ, hγ⟩ := exists_loopGraph_eq_carrier β
      exact ⟨MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)),
        congrArg PlaneBraidGroup.mk (PlaneBraid.ext hγ)⟩
  refine ⟨MulEquiv.ofBijective (G.comp φ) (hG.comp hφ), fun j => ?_⟩
  show G (φ (BraidGroup.σ j)) = _
  rw [hσ j (halfTwistLoop j) fun t => ⟨⟨halfTwistPoints j t, halfTwistPoints_injective j t⟩, rfl,
    fun k => by
      show halfTwistPoints j t k = _
      rw [halfTwistPoints, ConfigurationSpace.halfTurnPoint, slot, slot]
      split_ifs <;> ring⟩]
  rfl

/-- Neighbouring exchanges satisfy the braid relation. -/
theorem braid_relation {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    Homotopic (((halfTwistBraid i).stack (halfTwistBraid j)).stack (halfTwistBraid i))
      (((halfTwistBraid j).stack (halfTwistBraid i)).stack (halfTwistBraid j)) := by
  obtain ⟨Φ, hΦ⟩ := exists_artin_iso n
  have := congrArg Φ (BraidGroup.σ_braid h)
  simp only [map_mul, hΦ, PlaneBraidGroup.mk_mul_mk] at this
  exact PlaneBraidGroup.mk_eq_mk_iff.1 this

/-- Exchanges that share no strand commute. -/
theorem far_commute {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    Homotopic ((halfTwistBraid i).stack (halfTwistBraid j))
      ((halfTwistBraid j).stack (halfTwistBraid i)) := by
  obtain ⟨Φ, hΦ⟩ := exists_artin_iso n
  have := congrArg Φ (BraidGroup.σ_comm h)
  simp only [map_mul, hΦ, PlaneBraidGroup.mk_mul_mk] at this
  exact PlaneBraidGroup.mk_eq_mk_iff.1 this

/-- The group maps onto the permutations, an exchange to the transposition. -/
theorem exists_hom_perm (n : ℕ) :
    ∃ π : PlaneBraidGroup n →* Equiv.Perm (Fin n), ∀ j : Fin (n - 1),
      π (PlaneBraidGroup.mk (halfTwistBraid j)) = BraidGroup.adjSwap n j := by
  obtain ⟨Φ, hΦ⟩ := exists_artin_iso n
  refine ⟨(BraidGroup.toPerm n).comp Φ.symm.toMonoidHom, fun j => ?_⟩
  rw [← hΦ]
  simp [BraidGroup.toPerm, BraidGroup.lift_σ]

/-- An exchange has infinite order. -/
theorem halfTwist_pow_ne_one {n : ℕ} (j : Fin (n - 1)) (k : ℕ) :
    PlaneBraidGroup.mk (halfTwistBraid j) ^ (k + 1) ≠ 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_artin_iso n
  rw [← hΦ, ← map_pow, Ne, MulEquiv.map_eq_one_iff]
  intro h
  have := congrArg (fun b => Multiplicative.toAdd (BraidGroup.exponentSum n b)) h
  simp [BraidGroup.exponentSum, BraidGroup.lift_σ] at this
  omega

end Braid.PlaneBraidSanity

end
