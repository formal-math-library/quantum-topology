import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.ClassPartition
import Canon.Lemmas.KnotFloer.SurgeryFormula.SpinSplit

/-!
# The sum of the Floer groups over the `Spin^c` structures

The homology of a Heegaard diagram with analytic data depends on a set of generators. On all
generators it is the direct sum, over all `Spin^c` structures, of the groups on the generators of
one structure. This holds for every flavour and for every path of almost complex structures.
-/

open HeegaardFloer
open scoped Manifold ContDiff DirectSum Polynomial

noncomputable section

namespace Checks

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel {R G : Type*} [CommRing R] [Finite G] {c : G → G → ℤ → R}
    (f : Flavour)
    (hfin : ∀ x y, ∀ i ∈ f.levels, {k | k ∈ f.levels ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  classical
  have hconv : ∀ i ∈ f.levels, ∀ k ∈ f.levels, k + 1 ≤ i →
      k + 1 ∈ f.levels ∧ i - 1 ∈ f.levels := by
    intro i hi k hk hik
    rcases f.levels_eq with h | h | h | h <;> rw [h] at hi hk ⊢ <;>
      simp only [Set.mem_singleton_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_univ] at hi hk ⊢ <;>
      first
        | exact ⟨trivial, trivial⟩
        | omega
  have hu : ∀ (v : G × f.levels →₀ R) (y : G) (k : f.levels),
      lowerLevel R G f.levels v (y, k) =
        if h : (k : ℤ) + 1 ∈ f.levels then v (y, ⟨(k : ℤ) + 1, h⟩) else 0 := by
    intro v y k
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, Finsupp.add_apply, ha, hb]
      split_ifs <;> simp
    | single p r =>
      obtain ⟨x, i⟩ := p
      simp only [lowerLevel, Finsupp.linearCombination_single]
      by_cases hxy : x = y ∧ (i : ℤ) = k + 1
      · obtain ⟨rfl, hik⟩ := hxy
        have h1 : (i : ℤ) - 1 ∈ f.levels := by
          rw [hik, add_sub_cancel_right]
          exact k.2
        have h2 : (k : ℤ) + 1 ∈ f.levels := by
          rw [← hik]
          exact i.2
        have e1 : (⟨(i : ℤ) - 1, h1⟩ : f.levels) = k :=
          Subtype.ext (show (i : ℤ) - 1 = k by omega)
        have e2 : (⟨(k : ℤ) + 1, h2⟩ : f.levels) = i := Subtype.ext hik.symm
        rw [dif_pos h1, dif_pos h2, e1, e2]
        simp
      · refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
        · by_cases h1 : (i : ℤ) - 1 ∈ f.levels
          · have hne : ((x, ⟨(i : ℤ) - 1, h1⟩) : G × f.levels) ≠ (y, k) := fun e => by
              have e1 : x = y := congrArg Prod.fst e
              have e2 : (i : ℤ) - 1 = k := congrArg (fun z : G × f.levels => (z.2 : ℤ)) e
              exact hxy ⟨e1, by omega⟩
            rw [dif_pos h1, Finsupp.smul_apply, Finsupp.single_apply, if_neg hne, smul_zero]
          · rw [dif_neg h1, smul_zero, Finsupp.zero_apply]
        · by_cases h2 : (k : ℤ) + 1 ∈ f.levels
          · have hne : ((x, i) : G × f.levels) ≠ (y, ⟨(k : ℤ) + 1, h2⟩) := fun e => by
              have e1 : x = y := congrArg Prod.fst e
              have e2 : (i : ℤ) = k + 1 := congrArg (fun z : G × f.levels => (z.2 : ℤ)) e
              exact hxy ⟨e1, e2⟩
            rw [dif_pos h2, Finsupp.single_apply, if_neg hne]
          · rw [dif_neg h2]
  have hd : ∀ (x : G) (i : f.levels) (r : R) (y : G) (k : f.levels),
      levelDifferential c f.levels (Finsupp.single (x, i) r) (y, k) =
        r * c x y ((i : ℤ) - k) := by
    intro x i r y k
    have hs : (Function.support fun q : G × f.levels =>
        Finsupp.single q (c x q.1 ((i : ℤ) - q.2))).Finite := by
      have hi : Function.Injective (Prod.map id Subtype.val : G × f.levels → G × ℤ) :=
        Function.injective_id.prodMap Subtype.val_injective
      have hT : (⋃ y : G, (fun k : ℤ => (y, k)) ''
          {k | k ∈ f.levels ∧ c x y ((i : ℤ) - k) ≠ 0}).Finite :=
        Set.finite_iUnion fun y => (hfin x y i i.2).image _
      refine (hT.preimage hi.injOn).subset fun q hq => ?_
      rw [Set.mem_preimage, Set.mem_iUnion]
      exact ⟨q.1, q.2, ⟨q.2.2, fun h => hq (Finsupp.single_eq_zero.2 h)⟩, rfl⟩
    simp only [levelDifferential, Finsupp.linearCombination_single]
    rw [Finsupp.smul_apply, smul_eq_mul]
    refine congrArg (fun z => r * z) ?_
    refine (AddMonoidHom.map_finsum (Finsupp.applyAddHom (M := R) (y, k)) hs).trans
      ((finsum_eq_single _ (y, k) fun q hq => ?_).trans ?_)
    · exact Finsupp.single_apply.trans (if_neg hq)
    · exact Finsupp.single_eq_same
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G f.levels (levelDifferential c f.levels v) =
    levelDifferential c f.levels (lowerLevel R G f.levels v)
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [hu]
    by_cases hi : (i : ℤ) - 1 ∈ f.levels
    · have hsi : lowerLevel R G f.levels (Finsupp.single (x, i) r) =
          Finsupp.single (x, (⟨(i : ℤ) - 1, hi⟩ : f.levels)) r := by
        simp [lowerLevel, hi]
      rw [hsi, hd]
      by_cases hk : (k : ℤ) + 1 ∈ f.levels
      · rw [dif_pos hk, hd]
        exact congrArg (fun n => r * c x y n)
          (show (i : ℤ) - ((k : ℤ) + 1) = (i : ℤ) - 1 - k by omega)
      · rw [dif_neg hk]
        have hlt : (i : ℤ) - 1 - k < 0 := by
          by_contra h
          exact hk (hconv i i.2 k k.2 (by omega)).1
        exact (mul_eq_zero_of_right r (hneg x y _ hlt)).symm
    · have hsi : lowerLevel R G f.levels (Finsupp.single (x, i) r) = 0 := by
        simp [lowerLevel, hi]
      rw [hsi, map_zero, Finsupp.zero_apply]
      by_cases hk : (k : ℤ) + 1 ∈ f.levels
      · rw [dif_pos hk, hd]
        have hlt : (i : ℤ) - ((k : ℤ) + 1) < 0 := by
          by_contra h
          exact hi (hconv i i.2 k k.2 (by omega)).2
        exact mul_eq_zero_of_right r (hneg x y _ hlt)
      · rw [dif_neg hk]

/-- Counts that vanish for negative multiplicities make `U` commute with the differential of every
flavour: a generator with infinitely many counts has differential zero at all levels. -/
theorem commute_lowerLevel_of_neg {R G : Type*} [CommRing R] [Finite G] {c : G → G → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (f : Flavour) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  classical
  by_cases hL : ∀ i ∈ f.levels, ∀ n : ℤ, 0 ≤ n → i - n ∈ f.levels
  · let c' : G → G → ℤ → R := fun x y n =>
      if {p : G × ℤ | c x p.1 p.2 ≠ 0}.Finite then c x y n else 0
    have hc : levelDifferential c f.levels = levelDifferential c' f.levels := by
      refine Finsupp.lhom_ext fun ⟨x, i⟩ r => ?_
      simp only [levelDifferential, Finsupp.linearCombination_single]
      congr 1
      by_cases hx : {p : G × ℤ | c x p.1 p.2 ≠ 0}.Finite
      · simp only [c', if_pos hx]
      · rw [finsum_of_infinite_support fun hfin => hx
          ((hfin.image fun p => (p.1, (i : ℤ) - p.2)).subset fun p hp => ?_)]
        · simp only [c', if_neg hx, Finsupp.single_zero, finsum_zero]
        · have hn : 0 ≤ p.2 := not_lt.1 fun h => hp (hneg x p.1 p.2 h)
          refine ⟨(p.1, ⟨i - p.2, hL i i.2 p.2 hn⟩), ?_, Prod.ext rfl (sub_sub_cancel _ _)⟩
          rw [Function.mem_support, Ne, Finsupp.single_eq_zero, sub_sub_cancel]
          exact hp
    rw [hc]
    refine commute_lowerLevel f (fun x y i _ => ?_) fun x y n hn => ?_
    · by_cases hx : {p : G × ℤ | c x p.1 p.2 ≠ 0}.Finite
      · refine (hx.image fun p => i - p.2).subset fun k hk => ?_
        have hk' := hk.2
        simp only [c', if_pos hx] at hk'
        exact ⟨(y, i - k), hk', sub_sub_cancel _ _⟩
      · simp [c', if_neg hx]
    · simp only [c', hneg x y n hn, ite_self]
  · have hb : BddBelow f.levels →
        Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
      rintro ⟨m, hm⟩
      refine commute_lowerLevel f (fun x y i _ => ?_) hneg
      exact (Set.finite_Icc m i).subset fun k hk =>
        ⟨hm hk.1, not_lt.1 fun h => hk.2 (hneg x y _ (sub_neg.2 h))⟩
    rcases f.levels_eq with h | h | h | h
    · exact hb (by rw [h]; exact bddBelow_singleton)
    · exact hb (by rw [h]; exact bddBelow_Ici)
    · exact (hL fun i hi n hn => by rw [h] at hi ⊢; exact lt_of_le_of_lt (sub_le_self i hn) hi).elim
    · exact (hL fun i hi n hn => h ▸ trivial).elim

/-- A direct sum is that of its summands with a property, if all others are trivial. -/
theorem nonempty_directSum_subtype_equiv {R ι : Type*} [Ring R] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] (p : ι → Prop)
    (h : ∀ i, ¬ p i → Subsingleton (W i)) :
    Nonempty ((⨁ i : {i // p i}, W i) ≃ₗ[R] ⨁ i, W i) := by
  classical
  refine ⟨(LinearEquiv.ofBijective (DFinsupp.subtypeDomainLinearMap R W p) ⟨?_, ?_⟩).symm⟩
  · refine fun a b hab => DFinsupp.ext fun i => ?_
    by_cases hi : p i
    · exact DFunLike.congr_fun hab (⟨i, hi⟩ : {i // p i})
    · exact (h i hi).elim _ _
  · intro g
    induction g using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of i w =>
      refine ⟨DFinsupp.single i.1 w, DFinsupp.ext fun j => ?_⟩
      change DFinsupp.single i.1 w j.1 =
        DFinsupp.single (β := fun i : {i // p i} => W i) i w j
      rcases eq_or_ne j i with rfl | hij
      · rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
      · rw [DFinsupp.single_eq_of_ne hij, DFinsupp.single_eq_of_ne (Subtype.val_injective.ne hij)]
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add _ a b⟩

/-- The homology of a flavour is the sum over the parts of a partition of the generators that no
count joins. -/
theorem nonempty_levelHomology_equiv_directSum {R G ι : Type*} [CommRing R] [Finite G]
    {c : G → G → ℤ → R} (hneg : ∀ x y n, n < 0 → c x y n = 0) {S : ι → Set G}
    (hS : ∀ x, ∃! i, x ∈ S i) (hc : ∀ i x y n, x ∈ S i → y ∉ S i → c x y n = 0) (f : Flavour) :
    Nonempty (levelHomology c f.levels ≃ₗ[R[X]]
      ⨁ i, levelHomology (fun x y : S i => c x y) f.levels) := by
  classical
  choose t ht ht' using hS
  have : Finite {i // (S i).Nonempty} := Finite.of_surjective
    (fun x => ⟨t x, x, ht x⟩) fun ⟨s, x, hs⟩ => ⟨x, Subtype.ext (ht' x s hs).symm⟩
  have := Fintype.ofFinite {i // (S i).Nonempty}
  obtain ⟨Φ⟩ := KnotFloer.SurgeryFormula.nonempty_levelHomology_partition
    (S := fun i : {i // (S i).Nonempty} => S i) (commute_lowerLevel_of_neg hneg f)
    (fun x => ⟨⟨t x, x, ht x⟩, ht x, fun s hs => Subtype.ext (ht' x s.1 hs)⟩)
    fun s x y n hx hy => hc s x y n hx hy
  obtain ⟨Ψ⟩ := nonempty_directSum_subtype_equiv (R := R[X])
    (W := fun i => levelHomology (fun x y : S i => c x y) f.levels) (fun i => (S i).Nonempty)
    fun i hi => by
      have : IsEmpty (S i) := Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 hi)
      have : Subsingleton (Module.AEval' (lowerLevel R (S i) f.levels)) :=
        (Module.AEval'.of _).symm.toEquiv.subsingleton
      exact (Submodule.Quotient.mk_surjective _).subsingleton
  exact ⟨Φ.trans Ψ⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **All generators give the sum over the `Spin^c` structures**, for every flavour and path. -/
theorem nonempty_homology_univ_equiv_directSum (J : D.StructurePath) (f : Flavour) :
    Nonempty (D.homology J f Set.univ ≃ₗ[(ZMod 2)[X]]
      ⨁ s : Manifold.VectorFieldClass (𝓡 3) M, D.homology J f (D.spinGenerators s)) := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have : Finite D.Generator := (FloerAnalysis.finite_generators ha hb hab).to_subtype
  let c : D.Generator → D.Generator → ℤ → ZMod 2 :=
    fun x y => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      D.basepoint J (x : D.SymProduct) (y : D.SymProduct)
  have h₁ : Nonempty (D.homology J f Set.univ ≃ₗ[(ZMod 2)[X]] levelHomology c f.levels) :=
    KnotFloer.SurgeryFormula.nonempty_levelHomology_equiv (Equiv.Set.univ _) f.levels
      fun _ _ _ => rfl
  have h₂ : Nonempty (levelHomology c f.levels ≃ₗ[(ZMod 2)[X]]
      ⨁ s : Manifold.VectorFieldClass (𝓡 3) M, D.homology J f (D.spinGenerators s)) :=
    nonempty_levelHomology_equiv_directSum (fun _ _ _ hn => if_pos hn)
      (FloerAnalysis.SpinClass.existsUnique_mem_spinGenerators D) (fun _ _ _ n hx hy =>
        FloerAnalysis.SpinClass.levelCount_eq_zero_of_notMem_spinGenerators D hx hy J n) f
  exact ⟨h₁.some.trans h₂.some⟩

end Checks
