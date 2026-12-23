/-
Connected sets of tuples of values.
-/
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Constructions

/-!
# Connected sets of tuples of values

An open subset of a product with connected fibres over a preconnected set is preconnected.  So
the tuples whose entries, and the quotient of a given element by their product, lie in one set
form a preconnected set when the fibres of the last entry are connected.

## Main results

* `Goldman.CompactErgodicity.Orbit.isPreconnected_of_fibres`
* `Goldman.CompactErgodicity.Orbit.isPreconnected_setOf_prod`
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

/-- An open subset of a product with preconnected non-empty fibres over a preconnected set is
preconnected. -/
theorem isPreconnected_of_fibres {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (X × Y)} (hU : IsOpen U) {S : Set X} (hS : IsPreconnected S)
    (hUS : U ⊆ Prod.fst ⁻¹' S) (hfib : ∀ x ∈ S, IsConnected {y | (x, y) ∈ U}) :
    IsPreconnected U := by
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hcov hdisj => ?_
  have hone : ∀ x ∈ S, (∀ y, (x, y) ∈ U → (x, y) ∈ u) ∨ ∀ y, (x, y) ∈ U → (x, y) ∈ v :=
    fun x hx => isPreconnected_iff_subset_of_disjoint.1 (hfib x hx).isPreconnected
      (Prod.mk x ⁻¹' u) (Prod.mk x ⁻¹' v) (hu.preimage (by fun_prop)) (hv.preimage (by fun_prop))
      (fun y hy => hcov hy) (eq_empty_of_forall_notMem fun y hy => hdisj.subset hy)
  have hopen : ∀ w : Set (X × Y), IsOpen w → IsOpen (Prod.fst '' (U ∩ w)) := fun w hw =>
    isOpenMap_fst _ (hU.inter hw)
  rcases isPreconnected_iff_subset_of_disjoint.1 hS _ _ (hopen u hu) (hopen v hv)
    (fun x hx => by
      obtain ⟨y, hy⟩ := (hfib x hx).nonempty
      exact (hcov hy).imp (fun h => ⟨(x, y), ⟨hy, h⟩, rfl⟩) fun h => ⟨(x, y), ⟨hy, h⟩, rfl⟩)
    (eq_empty_of_forall_notMem fun x ⟨hx, hxu, hxv⟩ => by
      obtain ⟨⟨x₁, y₁⟩, h₁, rfl⟩ := hxu
      obtain ⟨⟨x₂, y₂⟩, h₂, heq⟩ := hxv
      obtain rfl : x₂ = x₁ := heq
      rcases hone x₂ hx with h | h
      · exact hdisj.subset ⟨h₂.1, h y₂ h₂.1, h₂.2⟩
      · exact hdisj.subset ⟨h₁.1, h₁.2, h y₁ h₁.1⟩) with h | h
  · refine Or.inl fun p hp => (hone p.1 (hUS hp)).elim (fun h' => h' p.2 hp) fun h' => ?_
    obtain ⟨⟨x, y⟩, hy, hxy⟩ := h (hUS hp)
    obtain rfl : x = p.1 := hxy
    exact (hdisj.subset ⟨hy.1, hy.2, h' y hy.1⟩).elim
  · refine Or.inr fun p hp => (hone p.1 (hUS hp)).elim (fun h' => ?_) fun h' => h' p.2 hp
    obtain ⟨⟨x, y⟩, hy, hxy⟩ := h (hUS hp)
    obtain rfl : x = p.1 := hxy
    exact (hdisj.subset ⟨hy.1, h' y hy.1, hy.2⟩).elim

/-- **Tuples with entries and closing entry in one set.**  If for all `a`, `k` the elements `y`
of `O` with `(a * y)⁻¹ * k` in `O` form a connected set, then the tuples with all entries and the
closing entry in `O` form a preconnected set. -/
theorem isPreconnected_setOf_prod {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] {O : Set P} (hO : IsOpen O) (hOc : IsPreconnected O)
    (h : ∀ a k : P, IsConnected (O ∩ {y | (a * y)⁻¹ * k ∈ O})) (k : P) (n : ℕ) :
    IsPreconnected {x : Fin n → P | (∀ i, x i ∈ O) ∧ (List.ofFn x).prod⁻¹ * k ∈ O} := by
  cases n with
  | zero => exact Set.Subsingleton.isPreconnected fun x _ y _ => Subsingleton.elim _ _
  | succ n =>
    have hprod : Continuous fun x : Fin n → P => (List.ofFn x).prod := by
      simp only [List.ofFn_eq_map]
      exact continuous_list_prod _ fun i _ => continuous_apply i
    set U : Set ((Fin n → P) × P) :=
      {q | (∀ i, q.1 i ∈ O) ∧ q.2 ∈ O ∧ ((List.ofFn q.1).prod * q.2)⁻¹ * k ∈ O}
    have hU : IsOpen U := by
      refine IsOpen.inter (?_ : IsOpen {q : (Fin n → P) × P | ∀ i, q.1 i ∈ O})
        ((hO.preimage continuous_snd).inter (hO.preimage ?_))
      · simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun i =>
          hO.preimage ((continuous_apply i).comp continuous_fst)
      · exact (((hprod.comp continuous_fst).mul continuous_snd).inv).mul continuous_const
    have hS : IsPreconnected {x : Fin n → P | ∀ i, x i ∈ O} := by
      have : {x : Fin n → P | ∀ i, x i ∈ O} = univ.pi fun _ => O := by ext; simp
      exact this ▸ isPreconnected_univ_pi fun _ => hOc
    have hUc := isPreconnected_of_fibres hU hS (fun q hq => hq.1) fun x hx => by
      convert h (List.ofFn x).prod k using 1
      ext y
      simp [U, show ∀ i, x i ∈ O from hx]
    convert hUc.image (fun q : (Fin n → P) × P => (Fin.snoc q.1 q.2 : Fin (n + 1) → P))
      (Continuous.finSnoc (A := fun _ : Fin (n + 1) => P) continuous_fst
        continuous_snd).continuousOn using 1
    ext z
    constructor
    · rintro ⟨hz, hzk⟩
      refine ⟨(Fin.init z, z (Fin.last n)), ⟨fun i => hz _, hz _, ?_⟩, Fin.snoc_init_self z⟩
      rw [List.ofFn_succ', List.prod_concat] at hzk
      simpa [Fin.init_def] using hzk
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
      refine ⟨fun i => ?_, ?_⟩
      · induction i using Fin.lastCases with
        | last => simpa using hy
        | cast j => simpa using hx j
      · rw [List.ofFn_succ', List.prod_concat]
        simpa using hxy

end Goldman.CompactErgodicity.Orbit
