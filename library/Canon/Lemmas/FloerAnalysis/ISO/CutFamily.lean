/-
Families of disjoint cuts and the linear combinations of their cut functions.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CutFunction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Families of cuts

A family of pairwise disjoint connected cuts, each with its cut function.  An integral combination
of the cut functions is continuous near a point exactly when the coefficient of the cut through
the point vanishes, and its class modulo integers is continuous everywhere.

## Main results

* `FloerAnalysis.Isotopy.CutFamily.continuousAt_combo`
* `FloerAnalysis.Isotopy.CutFamily.eq_zero_of_tendsto_combo`
-/

open Set Filter Topology

namespace FloerAnalysis.Isotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*} [Fintype ι]

/-- Pairwise disjoint, nonempty, connected cuts with their cut functions. -/
structure CutFamily (X : Type*) [TopologicalSpace X] (ι : Type*) where
  /-- The cuts. -/
  curve : ι → Set X
  /-- Their cut functions. -/
  cut : ι → X → ℝ
  isCut : ∀ i, IsCutFunction (curve i) (cut i)
  disjoint : Pairwise fun i j => Disjoint (curve i) (curve j)
  isConnected : ∀ i, IsConnected (curve i)

namespace CutFamily

variable (F : CutFamily X ι)

/-- The union of the cuts. -/
def union : Set X := ⋃ i, F.curve i

omit [Fintype ι] in
/-- Membership in the union. -/
theorem mem_union {p : X} : p ∈ F.union ↔ ∃ i, p ∈ F.curve i := by simp [union]

omit [Fintype ι] in
/-- A point lies on one cut at most. -/
theorem eq_of_mem {p : X} {i j : ι} (hi : p ∈ F.curve i) (hj : p ∈ F.curve j) : i = j := by
  by_contra h
  exact disjoint_left.1 (F.disjoint h) hi hj

/-- The union is closed. -/
theorem isClosed_union : IsClosed F.union :=
  isClosed_iUnion_of_finite fun i => (F.isCut i).isClosed

/-- The union has a dense complement. -/
theorem dense_compl_union : Dense F.unionᶜ := by
  classical
  have h : ∀ s : Finset ι, Dense (⋃ i ∈ s, F.curve i)ᶜ ∧ IsOpen (⋃ i ∈ s, F.curve i)ᶜ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert, compl_union]
      exact ⟨(F.isCut i).dense_compl.inter_of_isOpen_left ih.1 (F.isCut i).isClosed.isOpen_compl,
        (F.isCut i).isClosed.isOpen_compl.inter ih.2⟩
  simpa [union] using (h Finset.univ).1

/-- The combination of the cut functions with the coefficients `n`. -/
def combo (n : ι → ℤ) (x : X) : ℝ := ∑ i, (n i : ℝ) * F.cut i x

/-- The combination with zero coefficients. -/
@[simp] theorem combo_zero : F.combo 0 = 0 := by
  funext x
  simp [combo]

/-- Combinations depend linearly on the coefficients. -/
theorem combo_sub (n n' : ι → ℤ) (x : X) :
    F.combo (n - n') x = F.combo n x - F.combo n' x := by
  simp [combo, sub_mul, Finset.sum_sub_distrib]

/-- A combination splits off the term of one cut. -/
theorem combo_eq_add [DecidableEq ι] (n : ι → ℤ) (i : ι) (x : X) :
    F.combo n x = n i * F.cut i x + F.combo (Function.update n i 0) x := by
  unfold combo
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [← Finset.sum_erase (s := (Finset.univ : Finset ι)) (a := i)
    (f := fun k => (Function.update n i 0 k : ℝ) * F.cut k x) (by simp)]
  exact Finset.sum_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- A combination is continuous at a point whose cut has coefficient zero. -/
theorem continuousAt_combo (n : ι → ℤ) {p : X} (hp : ∀ i, p ∈ F.curve i → n i = 0) :
    ContinuousAt (F.combo n) p := by
  unfold combo
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hi : p ∈ F.curve i
  · simp only [hp i hi, Int.cast_zero, zero_mul]
    exact tendsto_const_nhds
  · exact tendsto_const_nhds.mul
      ((F.isCut i).continuousOn.continuousAt ((F.isCut i).isClosed.isOpen_compl.mem_nhds hi))

/-- A combination is continuous off the cuts. -/
theorem continuousAt_combo_of_notMem (n : ι → ℤ) {p : X} (hp : p ∉ F.union) :
    ContinuousAt (F.combo n) p :=
  F.continuousAt_combo n fun i hi => absurd (F.mem_union.2 ⟨i, hi⟩) hp

/-- A combination with a limit from the complement of the cuts and of another closed set at a
point of a cut outside that set has coefficient zero on that cut. -/
theorem eq_zero_of_tendsto_combo (n : ι → ℤ) {i : ι} {q : X} (hq : q ∈ F.curve i) {K : Set X}
    (hK : IsClosed K) (hqK : q ∉ K) {L : ℝ}
    (hL : Tendsto (F.combo n) (𝓝[(F.union ∪ K)ᶜ] q) (𝓝 L)) : n i = 0 := by
  classical
  set D := (F.union ∪ K)ᶜ with hD
  have hrest : ContinuousAt (F.combo (Function.update n i 0)) q :=
    F.continuousAt_combo _ fun j hj => by rw [F.eq_of_mem hj hq]; simp
  have hN : (K ∪ ⋃ j ∈ ({i}ᶜ : Set ι), F.curve j)ᶜ ∈ 𝓝 q := by
    refine (hK.union ((Set.toFinite _).isClosed_biUnion
      fun j _ => (F.isCut j).isClosed)).isOpen_compl.mem_nhds ?_
    rintro (h | h)
    · exact hqK h
    · obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 h
      exact hj (F.eq_of_mem hqj hq)
  obtain ⟨U, Up, Um, g, hU, hqU, hUN, -, -, -, -, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
    (F.isCut i).sides q hq _ hN
  have hsub : Up ∪ Um ⊆ D := by
    rw [hun]
    rintro x ⟨hxU, hxi⟩ (hx | hx)
    · obtain ⟨j, hj⟩ := F.mem_union.1 hx
      rcases eq_or_ne j i with rfl | hne
      · exact hxi hj
      · exact hUN hxU (Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩))
    · exact hUN hxU (Or.inl hx)
  have hUm : Um ⊆ U \ Up := fun x hx =>
    ⟨(hun.subset (Or.inr hx)).1, fun h => disjoint_left.1 hd h hx⟩
  have hgq : ContinuousAt g q := hg.continuousAt (hU.mem_nhds hqU)
  set R := F.combo (Function.update n i 0)
  have key : ∀ (V : Set X) (e : ℝ), V ⊆ D → q ∈ closure V →
      (∀ x ∈ V, F.cut i x = g x - e) → L = n i * (g q - e) + R q := by
    intro V e hVD hqV he
    have : (𝓝[V] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqV
    refine tendsto_nhds_unique (hL.mono_left (nhdsWithin_mono q hVD)) ?_
    have : Tendsto (fun x => (n i : ℝ) * (g x - e) + R x) (𝓝[V] q)
        (𝓝 (n i * (g q - e) + R q)) :=
      ((tendsto_const_nhds.mul (hgq.sub continuousAt_const)).add hrest).mono_left
        nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [F.combo_eq_add n i x, he x hx]
  have h1 := key Up 1 (subset_union_left.trans hsub) hclp fun x hx => by rw [hgp x hx]; ring
  have h0 := key Um 0 (subset_union_right.trans hsub) hclm fun x hx => by
    rw [hgm x (hUm hx)]; ring
  have : (n i : ℝ) = 0 := by linarith
  exact_mod_cast this

/-- The class modulo integers of a combination, a continuous map to the circle. -/
theorem continuous_coe_combo (n : ι → ℤ) :
    Continuous fun x => (F.combo n x : AddCircle (1 : ℝ)) := by
  have h : (fun x => (F.combo n x : AddCircle (1 : ℝ))) =
      fun x => ∑ i, n i • (F.cut i x : AddCircle (1 : ℝ)) := by
    funext x
    simp only [combo, ← zsmul_eq_mul]
    exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun i => n i • F.cut i x) Finset.univ
  rw [h]
  exact continuous_finsetSum _ fun i _ => ((F.isCut i).continuous_coe).zsmul _

/-- The family carried by a homeomorphism. -/
def comap (e : Y ≃ₜ X) : CutFamily Y ι where
  curve i := e ⁻¹' F.curve i
  cut i := F.cut i ∘ e
  isCut i := (F.isCut i).comp_homeomorph e
  disjoint _ _ h := (F.disjoint h).preimage e
  isConnected i := e.isConnected_preimage.2 (F.isConnected i)

omit [Fintype ι] in
/-- The union of the carried family. -/
theorem union_comap (e : Y ≃ₜ X) : (F.comap e).union = e ⁻¹' F.union := by
  simp [union, comap]

/-- The combinations of the carried family. -/
theorem combo_comap (e : Y ≃ₜ X) (n : ι → ℤ) (y : Y) :
    (F.comap e).combo n y = F.combo n (e y) := rfl

end CutFamily

end FloerAnalysis.Isotopy
