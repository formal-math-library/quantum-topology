import Canon.Topology.Homotopy.HCofibration
import Mathlib.Topology.Connected.PathConnected

/-!
# Maps on a union of stages

Let the space `X` be the union of an increasing sequence of subspaces, each a cofibration into the
next, with the weak topology. Maps on the stages that agree up to homotopy come from one map on `X`,
and compact sets lie in stages if points are closed.
-/

open Set Topology unitInterval

namespace ComplementaryLemmas.Stages

/-- A map on `X` whose restriction along a cofibration is homotopic to `ψ` is homotopic to a map
that restricts to `ψ`. -/
theorem exists_comp_eq {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    {i : C(A, X)} (hi : i.IsHCofibration) (φ : C(X, Y)) {ψ : C(A, Y)}
    (h : (φ.comp i).Homotopic ψ) : ∃ φ' : C(X, Y), φ'.Homotopic φ ∧ φ'.comp i = ψ := by
  obtain ⟨H⟩ := h
  obtain ⟨G, hG, hG'⟩ := hi Y φ (H.toContinuousMap.comp .prodSwap) fun a => H.apply_zero a
  refine ⟨G.comp ((ContinuousMap.id X).prodMk (.const X 1)), .symm ⟨⟨G.comp .prodSwap, hG, ?_⟩⟩, ?_⟩
  · exact fun _ => rfl
  · exact ContinuousMap.ext fun a => (hG' a 1).trans (H.apply_one a)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {B : ℕ → Set X} (hB : Monotone B)
  (hU : ∀ x, ∃ n, x ∈ B n) (hO : ∀ U : Set X, (∀ n, IsOpen ((↑) ⁻¹' U : Set (B n))) → IsOpen U)

include hB hU hO in
/-- Compact sets lie in stages. -/
theorem exists_subset [T1Space X] {K : Set X} (hK : IsCompact K) : ∃ n, K ⊆ B n := by
  by_contra! h
  choose x hxK hx using fun n => not_subset.1 (h n)
  have hfin (n : ℕ) : (B n ∩ range x).Finite := by
    refine ((finite_lt_nat n).image x).subset ?_
    rintro _ ⟨hm, m, rfl⟩
    exact ⟨m, lt_of_not_ge fun hn => hx m (hB hn hm), rfl⟩
  have hclosed (T : Set X) (hT : T ⊆ range x) : IsClosed T := by
    refine isOpen_compl_iff.1 (hO _ fun n => ?_)
    rw [preimage_compl, isOpen_compl_iff]
    have hT' : (((↑) : B n → X) ⁻¹' T).Finite :=
      Finite.of_finite_image ((hfin n).subset (by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y.2, hT hy⟩)) Subtype.val_injective.injOn
    exact hT'.isClosed
  have hdisc : DiscreteTopology (range x) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun y => ?_
    have := (hclosed (range x \ {y.1}) sdiff_subset).isOpen_compl.preimage
      (continuous_subtype_val (p := (· ∈ range x)))
    convert this using 1
    ext z
    simp [Subtype.ext_iff]
  have hcompact : IsCompact (range x) := hK.of_isClosed_subset (hclosed _ subset_rfl) (by
    rintro _ ⟨n, rfl⟩
    exact hxK n)
  have hfinite : (range x).Finite := hcompact.finite (isDiscrete_iff_discreteTopology.2 hdisc)
  choose m hm using hU
  obtain ⟨N, hN⟩ := (hfinite.image m).bddAbove
  exact hx N (hB (hN ⟨x N, mem_range_self N, rfl⟩) (hm (x N)))

/-- The inclusion of a stage in the next. -/
def incl (n : ℕ) : C(B n, B (n + 1)) := ⟨inclusion (hB n.le_succ), continuous_inclusion _⟩

include hU hO in
/-- Maps `h n` on the stages that agree up to homotopy come from one map. It can be chosen on a
nondegenerate point of the first stage within the path component of the value of `h 0`. -/
theorem exists_map (hcof : ∀ n, (incl hB n).IsHCofibration) (h : ∀ n, C(B n, Y))
    (hh : ∀ n, ((h (n + 1)).comp (incl hB n)).Homotopic (h n)) {b : B 0} (hb : IsWellPointed b)
    {y : Y} (hy : Joined (h 0 b) y) :
    ∃ f : C(X, Y), f b = y ∧
      ∀ n, (f.comp ⟨_, continuous_subtype_val⟩ : C(B n, Y)).Homotopic (h n) := by
  obtain ⟨γ⟩ := hy
  obtain ⟨f₀, hf₀, hf₀'⟩ := exists_comp_eq hb (h 0) (ψ := .const _ y)
    ⟨⟨⟨fun q => γ q.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩
  let T (n : ℕ) := {f : C(B n, Y) // f.Homotopic (h n)}
  have step (n : ℕ) (f : T n) : ∃ f' : T (n + 1), f'.1.comp (incl hB n) = f.1 := by
    obtain ⟨f', hf', hf''⟩ := exists_comp_eq (hcof n) (h (n + 1)) ((hh n).trans f.2.symm)
    exact ⟨⟨f', hf'⟩, hf''⟩
  choose next hnext using step
  let F : ∀ n, T n := Nat.rec ⟨f₀, hf₀⟩ next
  have hF (n : ℕ) (x : B n) : (F (n + 1)).1 (incl hB n x) = (F n).1 x :=
    DFunLike.congr_fun (hnext n (F n)) x
  have hFle {n m : ℕ} (hnm : n ≤ m) (x : X) (hx : x ∈ B n) :
      (F m).1 ⟨x, hB hnm hx⟩ = (F n).1 ⟨x, hx⟩ := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => exact (hF m ⟨x, hB hnm hx⟩).trans ih
  classical
  let f (x : X) : Y := (F (Nat.find (hU x))).1 ⟨x, Nat.find_spec (hU x)⟩
  have hf (n : ℕ) (x : B n) : f x = (F n).1 x := (hFle (Nat.find_min' (hU x) x.2) x _).symm
  refine ⟨⟨f, continuous_def.2 fun U hU => hO _ fun n => ?_⟩, ?_, fun n => ?_⟩
  · convert hU.preimage (F n).1.continuous using 1
    ext x
    exact iff_of_eq (congrArg (· ∈ U) (hf n x))
  · exact (hf 0 b).trans (DFunLike.congr_fun hf₀' PUnit.unit)
  · convert (F n).2 using 1
    exact ContinuousMap.ext (hf n)

end ComplementaryLemmas.Stages
