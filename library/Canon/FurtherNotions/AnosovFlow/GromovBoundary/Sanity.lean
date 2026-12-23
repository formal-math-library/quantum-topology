/-
Tests for the Gromov boundary of a group.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov.Sanity
import Canon.Lemmas.FurtherNotions.FlowSpace.BoundaryRays
import Canon.Lemmas.FurtherNotions.FlowSpace.GromovProjection
import Canon.Lemmas.FurtherNotions.FlowSpace.IntegerLines
import Canon.Lemmas.FurtherNotions.FlowSpace.LineEnds
import Canon.Lemmas.FurtherNotions.FlowSpace.WordMetric
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests for the Gromov boundary
-/

namespace FurtherNotions.GromovBoundarySanity

open FockGoncharov FockGoncharov.AnosovSanity FlowSpace Topology
open DehnFilling (wordMetric)
open Metric.FourPoint (product)
open SimpleGraph (mulCayley)

variable {G : Type*} [Group G] {S T : Set G} {α : Type*}

/-! ### Rays and points -/

/-- The word length gives the distance in the Cayley graph. -/
theorem dist_mulCayley (hS : Subgroup.closure S = ⊤) (g h : G) :
    (mulCayley S).dist g h = wordLength S (g⁻¹ * h) := by
  rw [SimpleGraph.dist_mulCayley_eq_dist_one hS, dist_one_eq_wordLength hS]

/-- The geodesic rays are the isometric maps of the natural numbers to the Cayley graph. -/
theorem exists_ray_iff (hS : Subgroup.closure S = ⊤) (r : ℕ → G) :
    (∃ q : GeodesicRay S, q.1 = r) ↔ ∀ i j, (mulCayley S).dist (r i) (r j) = Nat.dist i j := by
  constructor
  · rintro ⟨q, rfl⟩ i j
    wlog h : i ≤ j
    · rw [SimpleGraph.dist_comm, this hS q j i (by omega), Nat.dist_comm]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [dist_mulCayley hS, q.2, Nat.dist_eq_sub_of_le h]
    omega
  · exact fun h => ⟨⟨r, fun i j => by
      rw [← dist_mulCayley hS, h, Nat.dist_eq_sub_of_le (by omega)]
      omega⟩, rfl⟩

/-- Two rays give the same point exactly if they stay at a bounded distance. -/
theorem mk_eq_mk_iff (hS : Subgroup.closure S = ⊤) (r r' : GeodesicRay S) :
    @Eq (GromovBoundary S) (Quot.mk _ r) (Quot.mk _ r') ↔
      ∃ C, ∀ n, wordLength S ((r.1 n)⁻¹ * r'.1 n) ≤ C := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have e := Quot.eqvGen_exact h
  clear h
  induction e with
  | rel _ _ h => exact h
  | refl r => exact ⟨0, fun n => by simp [wordLength_one]⟩
  | symm r r' _ ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C, fun n => (le_of_eq_of_le ?_ (wordLength_inv_le hS _)).trans (hC n)⟩
    simp
  | trans r r' r'' _ _ ih ih' =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := ih'
    refine ⟨C + C', fun n => ?_⟩
    have h := wordLength_mul_le hS ((r.1 n)⁻¹ * r'.1 n) ((r'.1 n)⁻¹ * r''.1 n)
    rw [mul_assoc, mul_inv_cancel_left] at h
    exact h.trans (Nat.add_le_add (hC n) (hC' n))

/-- The members of a ray are different. -/
theorem ray_injective (r : GeodesicRay S) : Function.Injective r.1 := by
  intro i j h
  wlog hij : i ≤ j
  · exact (this r h.symm (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have := r.2 i k
  rw [← h, inv_mul_cancel, wordLength_one] at this
  omega

/-- A finite group has no point at infinity. -/
theorem isEmpty_of_finite [Finite G] : IsEmpty (GromovBoundary S) := by
  refine ⟨fun x => ?_⟩
  induction x using Quot.ind with
  | mk r => exact not_injective_infinite_finite r.1 (ray_injective r)

/-- An infinite group with finitely many generators has a point at infinity. -/
theorem nonempty_of_infinite [Infinite G] (hf : S.Finite) (hS : Subgroup.closure S = ⊤) :
    Nonempty (GromovBoundary S) := by
  obtain ⟨l, -, hl⟩ := exists_line hf hS
  obtain ⟨r, -⟩ := (exists_ray_iff hS fun n => l n).2 fun i j => by
    rw [hl, Nat.dist]
    omega
  exact ⟨Quot.mk _ r⟩

/-- A commutative group does not move its points at infinity. -/
theorem smul_eq_self {A : Type*} [CommGroup A] {S : Set A} (a : A) (x : GromovBoundary S) :
    a • x = x :=
  IntegerLines.smul_eq_self a x

/-- The integers have two points at infinity. -/
theorem card_int : Nat.card (GromovBoundary ({gen} : Set (Multiplicative ℤ))) = 2 := by
  rw [gen, ← Nat.card_congr (Equiv.ofBijective _ IntegerLines.bijective_intEnd)]
  simp

/-- The boundary of the integers is discrete. -/
theorem discreteTopology_int :
    DiscreteTopology (GromovBoundary ({gen} : Set (Multiplicative ℤ))) :=
  IntegerLines.discreteTopology_gromovBoundary

/-! ### Free groups -/

/-- The word length in a free group is the length of the reduced word. -/
theorem wordLength_free [DecidableEq α] (g : FreeGroup α) :
    wordLength (Set.range FreeGroup.of) g = g.norm := by
  refine le_antisymm ?_ ?_
  · refine wordLength_le _ (g.toWord.map fun x => cond x.2 (FreeGroup.of x.1) (FreeGroup.of x.1)⁻¹)
      (fun x hx => ?_) ?_ |>.trans_eq (List.length_map _)
    · obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.1 hx
      cases b <;> simp
    · rw [← FreeGroup.lift_mk, FreeGroup.mk_toWord, FreeGroup.lift_of_eq_id, MonoidHom.id_apply]
  · obtain ⟨l, hl, hmem, rfl⟩ := exists_word (FreeGroup.closure_range_of α) g
    rw [← hl]
    clear hl
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx : x.norm = 1 := by
        rcases hmem x (by simp) with ⟨a, rfl⟩ | ⟨a, ha⟩
        · exact FreeGroup.norm_of a
        · rw [← FreeGroup.norm_inv_eq, ← ha, FreeGroup.norm_of]
      have := FreeGroup.norm_mul_le x l.prod
      rw [List.prod_cons, List.length_cons]
      have := ih fun y hy => hmem y (List.mem_cons_of_mem _ hy)
      omega

variable (α) in
/-- The infinite reduced words. -/
abbrev ReducedWord : Type _ :=
  {w : ℕ → α × Bool // ∀ n, (w n).1 = (w (n + 1)).1 → (w n).2 = (w (n + 1)).2}

theorem isReduced_range (w : ReducedWord α) (i j : ℕ) :
    FreeGroup.IsReduced ((List.range' i j).map w.1) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons,
        FreeGroup.isReduced_cons_cons]
      exact ⟨w.2 i, by simpa [List.range'_succ] using ih (i + 1)⟩

theorem norm_range [DecidableEq α] (w : ReducedWord α) (i j : ℕ) :
    (FreeGroup.mk ((List.range' i j).map w.1)).norm = j := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, (isReduced_range w i j).reduce_eq]
  simp

theorem mk_range_add (w : ℕ → α × Bool) (i j : ℕ) :
    FreeGroup.mk ((List.range' 0 (i + j)).map w) =
      FreeGroup.mk ((List.range' 0 i).map w) * FreeGroup.mk ((List.range' i j).map w) := by
  rw [FreeGroup.mul_mk, ← List.map_append]
  congr 2
  simpa using (List.range'_append_1 (s := 0) (m := i) (n := j)).symm

/-- The ray of an infinite reduced word. -/
def wordRay (w : ReducedWord α) : GeodesicRay (Set.range (FreeGroup.of : α → FreeGroup α)) :=
  ⟨fun n => FreeGroup.mk ((List.range' 0 n).map w.1), fun i j => by
    classical
    beta_reduce
    rw [mk_range_add, inv_mul_cancel_left, wordLength_free, norm_range]⟩

/-- A ray in a free group is the translate of the ray of an infinite reduced word, which consists of
the steps of the ray. -/
theorem exists_smul_wordRay (r : GeodesicRay (Set.range (FreeGroup.of : α → FreeGroup α))) :
    ∃ w : ReducedWord α, (∀ n, FreeGroup.mk [w.1 n] = (r.1 n)⁻¹ * r.1 (n + 1)) ∧
      r = r.1 0 • wordRay w := by
  classical
  have h : ∀ n, ∃ x : α × Bool, FreeGroup.mk [x] = (r.1 n)⁻¹ * r.1 (n + 1) := fun n => by
    have h := r.2 n 1
    rw [wordLength_free, FreeGroup.norm, List.length_eq_one_iff] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by rw [← hx, FreeGroup.mk_toWord]⟩
  choose w hw using h
  refine ⟨⟨w, fun n h1 => ?_⟩, hw, Subtype.ext (funext fun n => ?_)⟩
  · by_contra h2
    have h3 := r.2 n 2
    have h4 : FreeGroup.mk [w n] * FreeGroup.mk [w (n + 1)] = 1 := by
      rw [show w n = ((w (n + 1)).1, !(w (n + 1)).2) from Prod.ext h1 (Bool.eq_not_iff.2 h2)]
      exact inv_mul_cancel (FreeGroup.mk [w (n + 1)])
    rw [hw, hw, mul_assoc, mul_inv_cancel_left] at h4
    rw [h4, wordLength_one] at h3
    omega
  · change r.1 n = r.1 0 * FreeGroup.mk ((List.range' 0 n).map w)
    induction n with
    | zero => simp [← FreeGroup.one_eq_mk]
    | succ n ih =>
      rw [mk_range_add, ← mul_assoc, ← ih]
      simp [hw]

/-- The word that begins with the letter `x` and goes on with the word `w`, reduced. -/
def push [DecidableEq α] (x : α × Bool) (w : ReducedWord α) : ReducedWord α :=
  if h : w.1 0 = (x.1, !x.2) then ⟨fun n => w.1 (n + 1), fun n => w.2 (n + 1)⟩
  else ⟨fun n => n.casesOn x w.1, fun n => by
    cases n with
    | zero =>
      exact fun h1 => not_not.1 fun h2 => h (Prod.ext h1.symm (Bool.eq_not_iff.2 (Ne.symm h2)))
    | succ n => exact w.2 n⟩

theorem continuous_letter [TopologicalSpace α] (n : ℕ) :
    Continuous fun w : ReducedWord α => w.1 n :=
  (continuous_apply n).comp continuous_subtype_val

theorem continuous_push [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α] (x : α × Bool) :
    Continuous (push x) := by
  refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
  let F : (α × Bool) × (α × Bool) × (α × Bool) → α × Bool := fun p =>
    if p.1 = (x.1, !x.2) then p.2.1 else if n = 0 then x else p.2.2
  have hF : Continuous F := continuous_of_discreteTopology
  refine (hF.comp ((continuous_letter 0).prodMk ((continuous_letter (n + 1)).prodMk
    (continuous_letter (n - 1))))).congr fun w => ?_
  simp only [F, Function.comp, push]
  split_ifs with h1 h2
  · rfl
  · subst h2; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
    rfl

/-- The end of the ray of an infinite reduced word. -/
def wordEnd (w : ReducedWord α) : GromovBoundary (Set.range (FreeGroup.of : α → FreeGroup α)) :=
  Quot.mk _ (wordRay w)

theorem smul_wordEnd [DecidableEq α] (x : α × Bool) (w : ReducedWord α) :
    FreeGroup.mk [x] • wordEnd w = wordEnd (push x w) := by
  have hm : ∀ (v : ℕ → α × Bool) n, FreeGroup.mk ((List.range' 0 (n + 1)).map v) =
      FreeGroup.mk [v 0] * FreeGroup.mk ((List.range' 0 n).map fun k => v (k + 1)) := fun v n => by
    rw [FreeGroup.mul_mk, List.range'_succ, List.map_cons, List.singleton_append,
      List.range'_eq_map_range, List.range'_eq_map_range]
    simp [Function.comp_def, add_comm]
  refine Quot.sound ⟨1, fun n => ?_⟩
  change wordLength _ ((FreeGroup.mk [x] * (wordRay w).1 n)⁻¹ * (wordRay (push x w)).1 n) ≤ 1
  by_cases h : w.1 0 = (x.1, !x.2)
  · have : (wordRay w).1 (n + 1) = (FreeGroup.mk [x])⁻¹ * (wordRay (push x w)).1 n := by
      refine (hm w.1 n).trans ?_
      rw [h]
      simp only [push, dif_pos h]
      rfl
    rw [mul_inv_rev, mul_assoc, ← this, (wordRay w).2]
  · have : (wordRay (push x w)).1 (n + 1) = FreeGroup.mk [x] * (wordRay w).1 n := by
      refine (hm _ n).trans ?_
      simp only [push, dif_neg h]
      rfl
    rw [← this]
    refine (le_of_eq_of_le ?_ (wordLength_inv_le (FreeGroup.closure_range_of α) _)).trans_eq
      ((wordRay (push x w)).2 n 1)
    simp

/-- An element of the group moves the ends of the words by a continuous map of the words. -/
theorem exists_continuous_smul [TopologicalSpace α] [DiscreteTopology α] (g : FreeGroup α) :
    ∃ f : ReducedWord α → ReducedWord α, Continuous f ∧ ∀ w, g • wordEnd w = wordEnd (f w) := by
  classical
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨id, continuous_id, fun w => one_smul _ _⟩
  | of x => exact ⟨push (x, true), continuous_push _, smul_wordEnd _⟩
  | inv_of x _ => exact ⟨push (x, false), continuous_push _, smul_wordEnd _⟩
  | mul g h hg hh =>
    obtain ⟨f, hf, h1⟩ := hg
    obtain ⟨f', hf', h2⟩ := hh
    exact ⟨f ∘ f', hf.comp hf', fun w => by rw [mul_smul, h2, h1, Function.comp_apply]⟩

theorem wordEnd_injective : Function.Injective (wordEnd (α := α)) := by
  classical
  intro w w' h
  obtain ⟨C, hC⟩ := (mk_eq_mk_iff (FreeGroup.closure_range_of α) _ _).1 h
  by_contra hne
  have hex : ∃ k, w.1 k ≠ w'.1 k := by
    by_contra! h'
    exact hne (Subtype.ext (funext h'))
  have e : (List.range' 0 (Nat.find hex)).map w.1 = (List.range' 0 (Nat.find hex)).map w'.1 :=
    List.map_congr_left fun i hi => not_not.1 (Nat.find_min hex (by simpa using hi))
  have hk := Nat.find_spec hex
  have := hC (Nat.find hex + (C + 1))
  generalize Nat.find hex = k at *
  change wordLength _ ((FreeGroup.mk ((List.range' 0 (k + (C + 1))).map w.1))⁻¹ *
    FreeGroup.mk ((List.range' 0 (k + (C + 1))).map w'.1)) ≤ C at this
  have hr : FreeGroup.IsReduced (FreeGroup.invRev ((List.range' k (C + 1)).map w.1) ++
      (List.range' k (C + 1)).map w'.1) := by
    refine List.isChain_append.2
      ⟨FreeGroup.isReduced_iff_reduce_eq.2 ?_, isReduced_range w' _ _, ?_⟩
    · rw [FreeGroup.reduce_invRev, (isReduced_range w _ _).reduce_eq]
    · simp only [FreeGroup.invRev, List.range'_succ, List.map_cons, List.reverse_cons,
        List.getLast?_append, List.head?_cons]
      simp only [List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq]
      rintro _ rfl _ rfl h1
      exact (Bool.not_eq_iff.2 fun h2 => hk (Prod.ext h1 h2))
  rw [mk_range_add, mk_range_add, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left, FreeGroup.inv_mk,
    FreeGroup.mul_mk, wordLength_free, FreeGroup.norm, FreeGroup.toWord_mk, hr.reduce_eq] at this
  simp at this
  omega

/-- The free group on two letters moves points at infinity. -/
theorem exists_smul_ne :
    ∃ x : GromovBoundary (Set.range (FreeGroup.of : Bool → FreeGroup Bool)),
      FreeGroup.of true • x ≠ x :=
  ⟨wordEnd ⟨fun _ => (false, true), fun _ _ => rfl⟩, fun h => by
    have h1 := wordEnd_injective ((smul_wordEnd (true, true) _).symm.trans h)
    exact absurd (congrFun (congrArg Subtype.val h1) 0) (by decide)⟩

/-- The boundary of a free group is the space of the infinite reduced words. -/
theorem exists_homeomorph_free [TopologicalSpace α] [DiscreteTopology α] :
    ∃ e : {w : ℕ → α × Bool // ∀ n, (w n).1 = (w (n + 1)).1 → (w n).2 = (w (n + 1)).2} ≃ₜ
        GromovBoundary (Set.range (FreeGroup.of : α → FreeGroup α)),
      ∀ w r, (∀ n, r.1 n = FreeGroup.mk ((List.range n).map w.1)) → e w = Quot.mk _ r := by
  classical
  let _ : TopologicalSpace (FreeGroup α) := ⊥
  have _ : DiscreteTopology (FreeGroup α) := ⟨rfl⟩
  choose f hf hfw using exists_continuous_smul (α := α)
  choose s hs hsr using exists_smul_wordRay (α := α)
  have hmk : ∀ r, (Quot.mk _ r : GromovBoundary (Set.range (FreeGroup.of : α → FreeGroup α))) =
      wordEnd (f (r.1 0) (s r)) := fun r => by
    rw [← hfw]
    exact congrArg (Quot.mk _) (hsr r)
  have hc : ∀ n, Continuous fun r : GeodesicRay (Set.range (FreeGroup.of : α → FreeGroup α)) =>
      r.1 n := fun n => (continuous_apply n).comp continuous_induced_dom
  have hsc : Continuous s := by
    refine continuous_induced_rng.2 (continuous_pi fun n => continuous_discrete_rng.2 fun x => ?_)
    have h : (fun r => (s r).1 n) ⁻¹' {x} =
        (fun r => (r.1 n)⁻¹ * r.1 (n + 1)) ⁻¹' {FreeGroup.mk [x]} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hs]
      exact ⟨fun h => by rw [h], fun h => List.singleton_inj.1 (FreeGroup.reduce.sound h)⟩
    have hm : Continuous fun p : FreeGroup α × FreeGroup α => p.1⁻¹ * p.2 :=
      continuous_of_discreteTopology
    exact h ▸ (isOpen_discrete _).preimage (hm.comp ((hc n).prodMk (hc (n + 1))))
  let e := Equiv.ofBijective wordEnd ⟨wordEnd_injective (α := α), fun x => by
    induction x using Quot.ind with
    | mk r => exact ⟨_, (hmk r).symm⟩⟩
  refine ⟨⟨e, ?_, ?_⟩, fun w r h => congrArg (Quot.mk _) (Subtype.ext (funext fun n => ?_))⟩
  · refine continuous_quot_mk.comp (continuous_induced_rng.2 (continuous_pi fun n => ?_))
    induction n with
    | zero => exact continuous_const (y := (1 : FreeGroup α))
    | succ n ih =>
      refine ((continuous_of_discreteTopology
        (f := fun p : FreeGroup α × α × Bool => p.1 * FreeGroup.mk [p.2])).comp
          (ih.prodMk (continuous_letter n))).congr fun w => ?_
      change FreeGroup.mk ((List.range' 0 n).map w.1) * FreeGroup.mk [w.1 n] =
        FreeGroup.mk ((List.range' 0 (n + 1)).map w.1)
      simp [mk_range_add]
  · refine isQuotientMap_quot_mk.continuous_iff.2 (continuous_iff_continuousAt.2 fun r => ?_)
    refine (((hf (r.1 0)).comp hsc).continuousAt (x := r)).congr ?_
    filter_upwards [((isOpen_discrete {r.1 0}).preimage (hc 0)).mem_nhds rfl] with r' hr'
    refine (e.symm_apply_eq.2 ?_).symm
    rw [← Set.mem_singleton_iff.1 hr']
    exact hmk r'
  · rw [h, List.range_eq_range']
    rfl

/-! ### Word-hyperbolic groups -/

/-- The Gromov product in one generating set is bounded by a multiple of that in another. -/
theorem exists_product_le (hG : Group.IsWordHyperbolic G) (hSf : S.Finite)
    (hS : Subgroup.closure S = ⊤) (hTf : T.Finite) (hT : Subgroup.closure T = ⊤) :
    ∃ K R : ℝ, 0 < K ∧ ∀ g h : G,
      @product G (wordMetric hT) 1 g h ≤ K * (@product G (wordMetric hS) 1 g h + R) := by
  obtain ⟨K, hK⟩ := exists_wordLength_le_mul hSf hS hT
  obtain ⟨L, hL⟩ := exists_wordLength_le_mul hTf hT hS
  obtain ⟨R, hR⟩ := exists_quasigeodesic_bound hG hSf hS L (L := K) (Nat.cast_nonneg K) 0
  obtain ⟨δ, hδ⟩ := exists_isHyperbolicMetric hG hTf hT
  refine ⟨K + 1, R / 2, by positivity, fun g h => ?_⟩
  obtain ⟨n, c, rfl, rfl, hc⟩ := @IsHyperbolicMetric.exists_segment G _ (wordMetric hT) δ hδ g h
  have hc : ∀ i j, i ≤ j → j ≤ n → ((mulCayley T).dist (c i) (c j) : ℝ) = j - i :=
    fun i j hij hj => (hc i (hij.trans hj) j hj).trans (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hij))])
  have hTS : ∀ a b, ((mulCayley T).dist a b : ℝ) ≤ K * (mulCayley S).dist a b := fun a b => by
    rw [dist_mulCayley hS, dist_mulCayley hT]
    exact_mod_cast hK _
  have hST : ∀ i < n, ((mulCayley S).dist (c i) (c (i + 1)) : ℝ) ≤ L := fun i hi => by
    have h1 : ((mulCayley S).dist (c i) (c (i + 1)) : ℝ) ≤
        L * (mulCayley T).dist (c i) (c (i + 1)) := by
      rw [dist_mulCayley hS, dist_mulCayley hT]
      exact_mod_cast hL _
    rw [hc i (i + 1) (Nat.le_succ i) hi] at h1
    simpa using h1
  obtain ⟨i, hi, h1⟩ := (hR n c hST fun i j hij hj => by
    rw [add_zero, Nat.cast_sub hij, ← hc i j hij hj]
    exact hTS _ _).1 1
  have h2 : (2 * (mulCayley S).dist 1 (c i) + (mulCayley S).dist (c 0) (c n) : ℝ) ≤
      (mulCayley S).dist 1 (c 0) + (mulCayley S).dist 1 (c n) + R := by exact_mod_cast h1
  have h3 := hc 0 i (Nat.zero_le i) hi
  have h4 := hc i n hi le_rfl
  have h5 := hc 0 n (Nat.zero_le n) le_rfl
  have h6 := hTS 1 (c i)
  have h7 : ((mulCayley T).dist 1 (c 0) : ℝ) ≤ (mulCayley T).dist 1 (c i) +
      (mulCayley T).dist (c i) (c 0) := @dist_triangle G (wordMetric hT) _ _ _
  have h8 : ((mulCayley T).dist 1 (c n) : ℝ) ≤ (mulCayley T).dist 1 (c i) +
      (mulCayley T).dist (c i) (c n) := @dist_triangle G (wordMetric hT) _ _ _
  rw [SimpleGraph.dist_comm (u := c i), h3] at h7
  change ((mulCayley T).dist 1 (c 0) + (mulCayley T).dist 1 (c n) - (mulCayley T).dist (c 0) (c n) :
      ℝ) / 2 ≤ (K + 1) * (((mulCayley S).dist 1 (c 0) + (mulCayley S).dist 1 (c n) -
        (mulCayley S).dist (c 0) (c n) : ℝ) / 2 + R / 2)
  have h9 : (0 : ℝ) ≤ (mulCayley S).dist 1 (c i) := Nat.cast_nonneg _
  have h10 : (K * (mulCayley S).dist 1 (c i) : ℝ) ≤
      (K + 1) * (((mulCayley S).dist 1 (c 0) + (mulCayley S).dist 1 (c n) -
        (mulCayley S).dist (c 0) (c n) : ℝ) / 2 + R / 2) :=
    mul_le_mul (by linarith) (by linarith) h9 (by positivity)
  push_cast at h5 h7
  linarith

theorem dist_wordMetric (hS : Subgroup.closure S = ⊤) (g h : G) :
    @dist G (wordMetric hS).toDist g h = wordLength S (g⁻¹ * h) :=
  congrArg Nat.cast (dist_mulCayley hS g h)

/-- The boundary of a word-hyperbolic group is compact and metrizable. -/
theorem compactSpace_and_metrizableSpace (hG : Group.IsWordHyperbolic G) (hSf : S.Finite)
    (hS : Subgroup.closure S = ⊤) :
    CompactSpace (GromovBoundary S) ∧ TopologicalSpace.MetrizableSpace (GromovBoundary S) := by
  obtain ⟨δ, hδ⟩ := exists_isHyperbolicMetric hG hSf hS
  let _ := wordMetric hS
  obtain ⟨Z, _, _, _, _, ι, κ, hZ⟩ := hδ.exists_twinCompactification
  obtain ⟨Φ, -⟩ := hZ.exists_homeomorph hδ (dist_wordMetric hS)
  have : CompactSpace (boundary ι κ) :=
    isCompact_iff_compactSpace.1 (isClosed_closure.inter isClosed_closure).isCompact
  exact ⟨Φ.symm.compactSpace, Φ.isEmbedding.metrizableSpace⟩

/-- The boundary of a word-hyperbolic group does not depend on the finite generating set. -/
theorem exists_homeomorph_of_generators (hG : Group.IsWordHyperbolic G) (hSf : S.Finite)
    (hS : Subgroup.closure S = ⊤) (hTf : T.Finite) (hT : Subgroup.closure T = ⊤) :
    ∃ e : GromovBoundary S ≃ₜ GromovBoundary T, ∀ (g : G) x, e (g • x) = g • e x := by
  obtain ⟨δ, hδ⟩ := exists_isHyperbolicMetric hG hSf hS
  obtain ⟨δ', hδ'⟩ := exists_isHyperbolicMetric hG hTf hT
  obtain ⟨Z, _, _, _, _, ι, κ, hZ⟩ :=
    @IsHyperbolicMetric.exists_twinCompactification G _ (wordMetric hS) δ hδ
  obtain ⟨K, R, hK0, hK⟩ := exists_product_le hG hSf hS hTf hT
  obtain ⟨L, Q, hL0, hL⟩ := exists_product_le hG hTf hT hSf hS
  have hZ' : @IsTwinCompactification G Z _ (wordMetric hT) _ _ ι κ := by
    refine @IsTwinCompactification.mk G Z _ (wordMetric hT) _ _ ι κ
      (@hZ.left_mul) (@hZ.right_mul) (fun r => ?_) fun ε hε => ?_
    · obtain ⟨ε, hε, h⟩ := @hZ.le_product (L * (r + Q))
      exact ⟨ε, hε, fun g h' hgh => by
        have := (h g h' hgh).trans (hL g h')
        have := le_of_mul_le_mul_left this hL0
        linarith⟩
    · obtain ⟨r, h⟩ := @hZ.dist_lt ε hε
      refine ⟨K * (r + R), fun g h' hgh => h g h' ?_⟩
      have := le_of_mul_le_mul_left (hgh.trans (hK g h')) hK0
      linarith
  obtain ⟨Φ, hΦ, -⟩ := @IsTwinCompactification.exists_homeomorph G _ (wordMetric hS) _ _ _ _ _ _ _
    _ _ hZ hδ (dist_wordMetric hS)
  obtain ⟨Ψ, hΨ, -⟩ := @IsTwinCompactification.exists_homeomorph G _ (wordMetric hT) _ _ _ _ _ _ _
    _ _ hZ' hδ' (dist_wordMetric hT)
  refine ⟨Φ.trans Ψ.symm, fun g x => Ψ.injective (Subtype.ext ?_)⟩
  rw [hΨ]
  simp [hΦ]

end FurtherNotions.GromovBoundarySanity
