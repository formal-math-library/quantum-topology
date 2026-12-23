/-
The structure equation of a box product of bimodules of slices.
-/
import Canon.Lemmas.BorderedKnot.BoxSteps
import Canon.Lemmas.BorderedKnot.AdaptedFiniteness

/-!
# The structure equation of a box product

When from each pair of generators and each list of inputs only boundedly many steps contribute,
the box product of two bimodules is defined and satisfies the structure equation.  Operations of
bounded length give such a bound.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.Settled.isBoxDefined`: the box product is defined.
* `BorderedKnot.DAOperations.Settled.box_structure_eq`: it satisfies the structure equation.
* `BorderedKnot.DAOperations.settled_of_length`: operations of bounded length.
-/

open Finsupp Filter

namespace BorderedKnot

namespace Coefficients

variable {α β G G' : Type*} (mulA : α → α → α →₀ ZMod 2) (dA : α → α →₀ ZMod 2)
  (mulB : β → β → β →₀ ZMod 2) (dB : β → β →₀ ZMod 2)

/-- The relation is natural in the generators. -/
theorem relation_map (e : G → G') (y : G → List α → β × G →₀ ZMod 2)
    (z : G' → List α → β × G' →₀ ZMod 2)
    (h : ∀ g as, mapDomain (fun p => (p.1, e p.2)) (y g as) = z (e g) as) (g : G)
    (as : List α) :
    relation mulA dA mulB dB z (e g) as =
      mapDomain (fun p => (p.1, e p.2)) (relation mulA dA mulB dB y g as) := by
  simp only [relation, mapDomain_add, ← h, spread_mapDomain, mapDomain_spread, mapDomain_splitSum]
  congr 1
  · congr 1
    · refine spread_congr fun p _ => ?_
      simp only [onFst, ← mapDomain_comp, Function.comp_def]
    · exact spread_congr fun a _ => (h g a).symm
  · refine splitSum_congr as fun u v => ?_
    simp only [pairing, ← h, spread_mapDomain, mapDomain_spread, ← mapDomain_comp,
      Function.comp_def]

/-- A relation that holds after an injective change of generators holds before it. -/
theorem relation_eq_zero_of_map (e : G → G') (he : Function.Injective e)
    (y : G → List α → β × G →₀ ZMod 2) (z : G' → List α → β × G' →₀ ZMod 2)
    (h : ∀ g as, mapDomain (fun p => (p.1, e p.2)) (y g as) = z (e g) as)
    (hz : ∀ g as, relation mulA dA mulB dB z g as = 0) (g : G) (as : List α) :
    relation mulA dA mulB dB y g as = 0 := by
  have hinj : Function.Injective fun p : β × G => (p.1, e p.2) := fun a b ab =>
    Prod.ext (congrArg Prod.fst ab :) (he (congrArg Prod.snd ab :))
  refine Finsupp.mapDomain_injective hinj ?_
  rw [← relation_map mulA dA mulB dB e y z h, hz, mapDomain_zero]

end Coefficients

namespace DAOperations

open Coefficients SliceAlgebra

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
variable (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)

/-- From each pair of generators and each list of inputs only boundedly many steps of `Y`
contribute to the operations of `X`, also after two neighbouring outputs are multiplied. -/
def Settled : Prop :=
  ∀ g h as, ∃ N, ∀ n, N ≤ n → ∀ steps ∈ Y.stepsOf n h as, ∀ g',
    X.op g (Y.outputsOf steps) g' = 0 ∧
      ∀ l ∈ (pList mulCoef (Y.outputsOf steps)).support, X.op g l g' = 0

variable {X Y}

/-- Operations vanish when all their coefficients do. -/
theorem opSum_eq_zero {g : X.Gen} {as : List (PureElement m₂ k₂ S₂)}
    (h : ∀ g', X.op g as g' = 0) : X.opSum g as = 0 := by
  simp [opSum, h]

/-- A settled pair is finite in the sense of the calculus of coefficients. -/
theorem Settled.finiteOn (hs : Settled X Y) : FiniteOn mulCoef X.opSum Y.opSum := by
  classical
  intro g h as
  obtain ⟨N, hN⟩ := hs g h as
  filter_upwards [eventually_ge_atTop N] with n hn p hp
  rw [iterate_eq_sum_steps] at hp
  obtain ⟨steps, hsteps, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
  exact ⟨opSum_eq_zero fun g' => (hN n hn steps hsteps g').1,
    fun l hl => opSum_eq_zero fun g' => (hN n hn steps hsteps g').2 l hl⟩

open Classical in
/-- All contributing steps are among boundedly many. -/
theorem Settled.support_subset (hs : Settled X Y) (g : X.Gen) (h : Y.Gen)
    (as : List (PureElement m₁ k₁ S₁)) :
    ∃ N, ∀ q, Function.support (boxTerm X Y (g, h) as q) ⊆
      ↑((Finset.range N).biUnion fun n => Y.stepsOf n h as) := by
  obtain ⟨N, hN⟩ := hs g h as
  refine ⟨N, fun q steps hne => ?_⟩
  rw [Function.mem_support, boxTerm] at hne
  split_ifs at hne with hfl
  · have hc : Y.pathCoeff h steps q.2 ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
    have he : Y.endOf h steps = q.2 := by
      by_contra he
      exact hc (pathCoeff_eq_zero steps h q.2 he)
    have hmem := (mem_stepsOf h steps as).2 ⟨hfl, he ▸ hc⟩
    simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio, Finset.mem_coe]
    refine ⟨steps.length, ?_, hmem⟩
    by_contra hlt
    refine hne ?_
    exact smul_eq_zero_of_right _ (hN _ (not_lt.1 hlt) steps hmem q.1).1
  · exact absurd rfl hne

/-- The box product of a settled pair is defined. -/
theorem Settled.isBoxDefined (hs : Settled X Y) : X.IsBoxDefined Y := fun p as => by
  obtain ⟨N, hN⟩ := hs p.1.1 p.1.2 as
  refine ⟨N, fun bs hlen z hz x' => ?_⟩
  obtain ⟨steps, hfl, rfl, hc⟩ := exists_steps_of_multiplicity_ne_zero hz
  exact (hN _ (by simpa using hlen) steps (mem_stepsOf_of_pathCoeff_ne_zero hfl hc) x').1

open Classical in
/-- The operations of the box product as sums over the numbers of steps. -/
theorem Settled.eventually_box_op (hs : Settled X Y) (p : (X.box Y).Gen)
    (as : List (PureElement m₁ k₁ S₁)) :
    ∀ᶠ N in atTop, ∀ q : (X.box Y).Gen, toFinsupp ((X.box Y).op p as q) =
      sliceAt q.1 (∑ n ∈ Finset.range N, term X.opSum Y.opSum n p.1 as) := by
  obtain ⟨N₀, hN₀⟩ := hs.support_subset p.1.1 p.1.2 as
  filter_upwards [eventually_ge_atTop N₀] with N hN q
  rw [map_sum]
  rw [box_op_eq_finsum X p as q ((Finset.finite_toSet _).subset (hN₀ q.1)),
    finsum_eq_sum_of_support_subset _ ((hN₀ q.1).trans (Finset.coe_subset.2
    (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hN)))),
    Finset.sum_biUnion ?_, map_sum]
  · exact Finset.sum_congr rfl fun n _ => (sliceAt_term X n p.1.1 p.1.2 as q.1).symm
  · intro n _ n' _ hne
    exact Finset.disjoint_left.2 fun s h1 h2 =>
      hne ((length_of_mem_stepsOf n _ as s h1).symm.trans (length_of_mem_stepsOf n' _ as s h2))

open Classical in
/-- The outputs of steps lead from the idempotent of the first generator to that of the last. -/
theorem composable_outputsOf
    (hY : ∀ h as h', ∀ b : PureElement m₂ k₂ S₂, coeff (Y.op h as h') b ≠ 0 →
      b.left = Y.left h ∧ b.right = Y.left h') (steps : List Y.Step) :
    ∀ h, Y.pathCoeff h steps (Y.endOf h steps) ≠ 0 →
      Composable (Y.left h) (Y.outputsOf steps) (Y.left (Y.endOf h steps)) := by
  induction steps with
  | nil => intro h _; rfl
  | cons s r ih =>
    obtain ⟨u, b, z⟩ := s
    intro h hc
    simp only [pathCoeff, endOf] at hc ⊢
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hc
    obtain ⟨e1, e2⟩ := hY h u z b hb
    exact ⟨e1, e2 ▸ ih z hr⟩

/-- The end of a composable list is fixed by its start. -/
theorem composable_unique {m k : ℕ} {S : Finset ℕ} :
    ∀ {x : IdemState m k} {as : List (PureElement m k S)} {y y' : IdemState m k},
      Composable x as y → Composable x as y' → y = y'
  | _, [], _, _, h, h' => h.symm.trans h'
  | _, _ :: _, _, _, h, h' => composable_unique h.2 h'.2

open Classical in
/-- The parts of a box product are supported on pairs with one state in the middle. -/
theorem sliceAt_term_eq_zero
    (hX : ∀ g as g', X.op g as g' ≠ 0 → Composable (X.right g) as (X.right g'))
    (hY : ∀ h as h', ∀ b : PureElement m₂ k₂ S₂, coeff (Y.op h as h') b ≠ 0 →
      b.left = Y.left h ∧ b.right = Y.left h') (p : (X.box Y).Gen)
    (as : List (PureElement m₁ k₁ S₁)) (n : ℕ) (q : X.Gen × Y.Gen)
    (hq : X.right q.1 ≠ Y.left q.2) :
    sliceAt q (term X.opSum Y.opSum n p.1 as) = 0 := by
  rw [sliceAt_term X n p.1.1 p.1.2 as q, Finset.sum_eq_zero, map_zero]
  intro steps hsteps
  obtain rfl := length_of_mem_stepsOf n _ as steps hsteps
  obtain ⟨hfl, hc⟩ := (mem_stepsOf _ steps as).1 hsteps
  rw [boxTerm, if_pos hfl]
  by_cases he : Y.endOf p.1.2 steps = q.2
  · by_contra hne
    have h1 := hX p.1.1 _ q.1 fun h0 => hne (smul_eq_zero_of_right _ h0)
    have h2 := composable_outputsOf hY steps p.1.2 hc
    rw [← p.2, he] at h2
    exact hq (composable_unique h1 h2)
  · rw [pathCoeff_eq_zero steps _ _ he, zero_smul]

/-- The operations of the box product, read on all pairs of generators. -/
theorem Settled.mapDomain_box_opSum (hs : Settled X Y)
    (hX : ∀ g as g', X.op g as g' ≠ 0 → Composable (X.right g) as (X.right g'))
    (hY : ∀ h as h', ∀ b : PureElement m₂ k₂ S₂, coeff (Y.op h as h') b ≠ 0 →
      b.left = Y.left h ∧ b.right = Y.left h') (z : X.Gen × Y.Gen → List (PureElement m₁ k₁ S₁) →
      PureElement m₃ k₃ S₃ × (X.Gen × Y.Gen) →₀ ZMod 2)
    (hz : ∀ gh as, ∀ᶠ M in atTop, z gh as = ∑ n ∈ Finset.range M,
      term X.opSum Y.opSum n gh as) (p : (X.box Y).Gen) (as : List (PureElement m₁ k₁ S₁)) :
    mapDomain (fun b => (b.1, b.2.1)) ((X.box Y).opSum p as) = z p.1 as := by
  classical
  obtain ⟨M, hM, hM'⟩ := ((hs.eventually_box_op p as).and (hz p.1 as)).exists
  refine sliceAt_ext fun w => ?_
  simp only [opSum, Finsupp.mapDomain_finsetSum, ← Finsupp.mapDomain_comp, map_sum,
    Function.comp_def, sliceAt_mapDomain]
  by_cases hw : X.right w.1 = Y.left w.2
  · rw [Finset.sum_eq_single ⟨w, hw⟩]
    · rw [if_pos rfl, hM ⟨w, hw⟩, hM']
    · intro y _ hy
      exact if_neg fun (e : y.1 = w) => hy (Subtype.ext e)
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun y _ => if_neg fun (e : y.1 = w) => hw (e ▸ y.2), hM', map_sum,
      Finset.sum_eq_zero fun n _ => sliceAt_term_eq_zero hX hY p as n w hw]

/-- The box product of a settled pair satisfies the structure equation. -/
theorem Settled.box_structure_eq (hs : Settled X Y)
    (hX : ∀ g as g', X.op g as g' ≠ 0 → Composable (X.right g) as (X.right g'))
    (hY : ∀ h as h', ∀ b : PureElement m₂ k₂ S₂, coeff (Y.op h as h') b ≠ 0 →
      b.left = Y.left h ∧ b.right = Y.left h')
    (hXrel : ∀ g as g', X.relation g as g' = 0) (hYrel : ∀ h as h', Y.relation h as h' = 0)
    (p : (X.box Y).Gen) (as : List (PureElement m₁ k₁ S₁)) (q : (X.box Y).Gen) :
    (X.box Y).relation p as q = 0 := by
  classical
  have hev := fun gh as => (hs.finiteOn.eventually_term gh as)
  choose N hN using fun gh as => eventually_atTop.1 (hev gh as)
  set z : X.Gen × Y.Gen → List (PureElement m₁ k₁ S₁) →
      PureElement m₃ k₃ S₃ × (X.Gen × Y.Gen) →₀ ZMod 2 :=
    fun gh as => ∑ n ∈ Finset.range (N gh as), term X.opSum Y.opSum n gh as with hzdef
  have hz : ∀ gh as, ∀ᶠ M in atTop, z gh as = ∑ n ∈ Finset.range M,
      term X.opSum Y.opSum n gh as := fun gh as => by
    filter_upwards [eventually_ge_atTop (N gh as)] with M hM
    exact Finset.sum_subset (Finset.range_mono hM) fun n _ hn =>
      hN gh as n (by simpa using hn)
  have hrel := relation_box mulCoef diffCoef diffCoef mulCoef diffCoef
    (fun g as => (X.relation_eq_zero_iff g as).2 (hXrel g as))
    (fun h as => (Y.relation_eq_zero_iff h as).2 (hYrel h as)) hs.finiteOn z hz
  have hmap := fun p as => hs.mapDomain_box_opSum hX hY z hz p as
  refine ((X.box Y).relation_eq_zero_iff p as).1 ?_ q
  exact relation_eq_zero_of_map _ _ _ _ (G := (X.box Y).Gen) (fun g => g.1)
    (fun _ _ e => Subtype.ext e) (X.box Y).opSum z hmap hrel p as

/-- Operations of bounded length settle every pair. -/
theorem settled_of_length (L : ℕ) (hX : ∀ g as g', L < as.length → X.op g as g' = 0) :
    Settled X Y := fun g h as => by
  refine ⟨L + 2, fun n hn steps hs g' => ?_⟩
  have hlen := length_of_mem_stepsOf n h as steps hs
  have hout : (Y.outputsOf steps).length = n := by simp [outputsOf, hlen]
  refine ⟨hX g _ g' (by omega), fun l hl => hX g l g' ?_⟩
  have := pList_length mulCoef _ l hl
  omega

end DAOperations

end BorderedKnot
