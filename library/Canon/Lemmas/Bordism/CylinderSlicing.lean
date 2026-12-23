/-
Slicings of a cylinder: the critical points of index one are as many as those of index zero and
two together.
-/
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Bordism.MorseStateSum
import Canon.Lemmas.Bordism.SlicingConnected
import Canon.Lemmas.Bordism.StateSumFunctor
import Canon.Lemmas.Frobenius.Diagonal

/-!
# Slicings of a cylinder

Let `s` be a slicing of a Morse function adapted to a two-dimensional bordism.  The operator of
the slicing for a commutative Frobenius algebra with `Δ 1 = c • 1 ⊗ 1` sends the tensor
`1 ⊗ ⋯ ⊗ 1` to a multiple of `1 ⊗ ⋯ ⊗ 1`: a cap contributes the factor `ε 1`, a slab in which a
circle splits in two contributes the factor `c`, and the other slabs contribute nothing.  On a
cylinder the operator is the identity, so for the algebra `ℚ` with `ε 1 = 2` and
`Δ 1 = ½ • 1 ⊗ 1` the caps are as many as the splittings.  As the two ends of a cylinder have
the same number of circles, the critical points of index one are as many as those of index zero
and two together.

## Main results

* `BordismB.morseOperator.cospan_tprod_one`: the operator of a slab on the tensor `1 ⊗ ⋯ ⊗ 1`.
* `BordismB.AdaptedMorseFunction.Slicing.morseOperator_tprod_one`: the operator of a slicing on
  the tensor `1 ⊗ ⋯ ⊗ 1`.
* `BordismB.AdaptedMorseFunction.Slicing.exists_morseIndex_slab`: the four kinds of slabs, with
  the index of the critical point and the numbers of circles of the two levels.
* `BordismB.AdaptedMorseFunction.Slicing.sum_closedCount_eq_sum_splitCount`: in a slicing of a
  cylinder, the caps are as many as the splittings.
* `BordismB.AdaptedMorseFunction.Slicing.card_index_zero_add_card_index_two`: in a slicing of a
  cylinder, the slabs with a critical point of index zero or two are as many as the slabs with a
  critical point of index one.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function PiTensorProduct

noncomputable section

namespace BordismB

namespace morseOperator

variable (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
  {P : Type*} {m m' : ℕ}

/-- If `Δ 1 = c • 1 ⊗ 1`, the copairing placed at two tensor factors is `c • 1`. -/
theorem copairAt_eq_smul_one {c : k}
    (hc : Coalgebra.comul (R := k) (1 : C) = c • ((1 : C) ⊗ₜ[k] (1 : C))) (b' b : Fin m') :
    copairAt k C b' b = c • 1 := by
  unfold copairAt
  rw [hc, map_smul, Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, mul_one]

open Classical in
/-- **The operator of a slab on the unit tensor.**  If `Δ 1 = c • 1 ⊗ 1`, the operator of a slab
multiplies the tensor `1 ⊗ ⋯ ⊗ 1` by `ε 1` for each component with an incoming and no outgoing
circle, and by `c` for each outgoing circle which is not the first of its component. -/
theorem cospan_tprod_one (inc : Fin m → P) (out : Fin m' → P) {c : k}
    (hc : Coalgebra.comul (R := k) (1 : C) = c • ((1 : C) ⊗ₜ[k] (1 : C))) :
    cospan k C inc out (tprod k fun _ => 1) =
      (Coalgebra.counit (R := k) (1 : C) ^
          ((Finset.univ.image inc).filter fun K => K ∉ Set.range out).card *
        c ^ ((Finset.univ : Finset (Fin m' × Fin m')).filter
          fun r => IsFirst out r.1 ∧ r.1 < r.2 ∧ out r.1 = out r.2).card) •
        tprod k fun _ => 1 := by
  have hfib : ∀ K, fiberProd C inc (fun _ => 1) K = 1 := fun K => Finset.prod_const_one
  rw [cospan, PiTensorProduct.lift.tprod]
  change cospanFun k C inc out (fun _ => 1) = _
  unfold cospanFun
  simp only [hfib, ite_self, copairAt_eq_smul_one k C hc, Finset.prod_const, smul_pow, one_pow,
    mul_smul_comm, smul_smul, mul_one]

open Classical in
/-- The number of outgoing circles that are not the first of their component, plus the number
of the components with an outgoing circle, is the number of outgoing circles. -/
theorem card_filter_isFirst_add_ncard_range (out : Fin m' → P) :
    ((Finset.univ : Finset (Fin m' × Fin m')).filter
        fun r => IsFirst out r.1 ∧ r.1 < r.2 ∧ out r.1 = out r.2).card +
      (Set.range out).ncard = m' := by
  have h1 : ((Finset.univ : Finset (Fin m' × Fin m')).filter
      fun r => IsFirst out r.1 ∧ r.1 < r.2 ∧ out r.1 = out r.2).card =
      (Finset.univ.filter fun b : Fin m' => ¬ IsFirst out b).card := by
    refine Finset.card_bij (fun r _ => r.2) ?_ ?_ ?_
    · intro r hr
      obtain ⟨-, hlt, he⟩ := (Finset.mem_filter.1 hr).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hf => hf r.1 hlt he⟩
    · intro r hr r' hr' h
      obtain ⟨hf, -, he⟩ := (Finset.mem_filter.1 hr).2
      obtain ⟨hf', -, he'⟩ := (Finset.mem_filter.1 hr').2
      have h2 : r.2 = r'.2 := h
      exact Prod.ext (hf.eq_of_eq hf' (by rw [he, he', h2])) h2
    · intro b hb
      have hb' : ¬ IsFirst out b := (Finset.mem_filter.1 hb).2
      obtain ⟨b₀, he, hf⟩ := exists_isFirst out b
      have hne : b₀ ≠ b := fun h => hb' (h ▸ hf)
      have hlt : b₀ < b := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact h
        · exact absurd he.symm (hf b h)
      exact ⟨(b₀, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, hlt, he⟩, rfl⟩
  have h2 : (Set.range out).ncard = (Finset.univ.filter fun b : Fin m' => IsFirst out b).card := by
    have himg : Set.range out = out '' {b | IsFirst out b} := by
      ext K
      constructor
      · rintro ⟨b, rfl⟩
        obtain ⟨b₀, he, hf⟩ := exists_isFirst out b
        exact ⟨b₀, hf, he⟩
      · rintro ⟨b, -, rfl⟩
        exact ⟨b, rfl⟩
    have hinj : Set.InjOn out {b | IsFirst out b} := fun b hb b' hb' h =>
      IsFirst.eq_of_eq hb hb' h
    rw [himg, hinj.ncard_image, Set.ncard_eq_toFinset_card']
    congr 1
    ext b
    simp
  rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]

end morseOperator

namespace AdaptedMorseFunction.Slicing

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-- The number of the components of the `i`-th slab that contain a circle of its lower level and
no circle of its upper level. -/
def closedCount (i : Fin s.slabs) : ℕ :=
  (range (s.incoming i) \ range (s.outgoing i)).ncard

/-- The number of the circles of the upper level of the `i`-th slab, minus the number of the
components of the slab that contain one of them. -/
def splitCount (i : Fin s.slabs) : ℕ :=
  s.count i.succ - (range (s.outgoing i)).ncard

section Weight

variable (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]

/-- **The operator of a slab on the unit tensor.**  If `Δ 1 = c • 1 ⊗ 1`, the operator of a slab
multiplies the tensor `1 ⊗ ⋯ ⊗ 1` by `ε 1` for each component with an incoming and no outgoing
circle, and by `c` for each outgoing circle beyond the first of its component. -/
theorem cospan_incoming_outgoing_tprod_one (i : Fin s.slabs) {c : k}
    (hc : Coalgebra.comul (R := k) (1 : C) = c • ((1 : C) ⊗ₜ[k] (1 : C))) :
    morseOperator.cospan k C (s.incoming i) (s.outgoing i) (tprod k fun _ => 1) =
      (Coalgebra.counit (R := k) (1 : C) ^ s.closedCount i * c ^ s.splitCount i) •
        tprod k fun _ => 1 := by
  classical
  rw [morseOperator.cospan_tprod_one k C _ _ hc]
  congr 3
  · unfold closedCount
    rw [← Set.ncard_coe_finset]
    congr 1
    ext K
    simp
  · unfold splitCount
    have h := morseOperator.card_filter_isFirst_add_ncard_range (s.outgoing i)
    omega

/-- **The operator of the first slabs on the unit tensor.**  If `Δ 1 = c • 1 ⊗ 1`, the operator
of the slabs below a level multiplies the tensor `1 ⊗ ⋯ ⊗ 1` by the product of the factors of
these slabs. -/
theorem partialOperator_tprod_one {c : k}
    (hc : Coalgebra.comul (R := k) (1 : C) = c • ((1 : C) ⊗ₜ[k] (1 : C)))
    (j : Fin (s.slabs + 1)) :
    s.partialOperator k C j (tprod k fun _ => 1) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin s.slabs => i.castSucc < j),
        (Coalgebra.counit (R := k) (1 : C) ^ s.closedCount i * c ^ s.splitCount i)) •
        tprod k fun _ => 1 := by
  induction j using Fin.induction with
  | zero =>
    rw [s.partialOperator_zero]
    simp
  | succ i ih =>
    have hfilter : Finset.univ.filter (fun i' : Fin s.slabs => i'.castSucc < i.succ) =
        insert i (Finset.univ.filter (fun i' : Fin s.slabs => i'.castSucc < i.castSucc)) := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (fun i' : Fin s.slabs => i'.castSucc < i.castSucc) := by
      simp
    rw [s.partialOperator_succ, LinearMap.comp_apply, ih, map_smul,
      s.cospan_incoming_outgoing_tprod_one k C i hc, hfilter, Finset.prod_insert hnot, smul_smul,
      mul_comm]

/-- **The operator of a Morse decomposition on the unit tensor.**  For a commutative Frobenius
algebra with `Δ 1 = c • 1 ⊗ 1`, the operator of a slicing multiplies the tensor `1 ⊗ ⋯ ⊗ 1` by
`ε 1` for each component of a slab with an incoming and no outgoing circle, and by `c` for each
outgoing circle of a slab beyond the first of its component. -/
theorem morseOperator_tprod_one [FrobeniusAlgebra k C] {c : k}
    (hc : Coalgebra.comul (R := k) (1 : C) = c • ((1 : C) ⊗ₜ[k] (1 : C))) :
    morseOperator s k C (tprod k fun _ => 1) =
      (∏ i, (Coalgebra.counit (R := k) (1 : C) ^ s.closedCount i * c ^ s.splitCount i)) •
        tprod k fun _ => 1 := by
  have hre : ∀ {ι ι' : Type} (e : ι ≃ ι'),
      reindex k (fun _ : ι => C) e (tprod k fun _ => 1) = tprod k fun _ => 1 :=
    fun e => reindex_tprod e _
  have hre' : ∀ {ι ι' : Type} (e : ι ≃ ι'),
      (reindex k (fun _ : ι => C) e).symm (tprod k fun _ => 1) = tprod k fun _ => 1 :=
    fun e => (LinearEquiv.symm_apply_eq _).2 (hre e).symm
  have hfilter : Finset.univ.filter (fun i : Fin s.slabs => i.castSucc < Fin.last s.slabs) =
      Finset.univ := Finset.filter_true_of_mem fun i _ => Fin.castSucc_lt_last i
  unfold morseOperator
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hre', s.partialOperator_tprod_one k C hc, map_smul, hre, hfilter]

end Weight

end AdaptedMorseFunction.Slicing

namespace AdaptedMorseFunction.Slicing

variable {M N M' N' : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

section Pattern

variable {s} {i : Fin s.slabs} {x : W.carrier} {E : BordismB M' N'}

/-- **The components of an elementary slab with a circle of the upper level.**  If a slab is a
union of cylinders except for the component of `x`, which has the form of `E`, the components
that contain a circle of the upper level are the components other than that of `x`, and that of
`x` if `E` has an outgoing circle. -/
theorem range_outgoing_of_isElementaryBetween
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) :
    range (s.outgoing i) =
      ({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
          {connectedComponentIn (s.slab i) x}) ∪
        {K | K = connectedComponentIn (s.slab i) x ∧ Nonempty N'.carrier} := by
  have hcirc : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
  ext K
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨z, hz⟩ := s.nonempty_circle i.succ d
    have hzs : z ∈ s.slab i := connectedComponentIn_subset _ _
      (s.outgoing_eq_connectedComponentIn i d hz ▸ s.circle_subset_outgoing i d hz)
    by_cases hK : s.outgoing i d = connectedComponentIn (s.slab i) x
    · refine Or.inr ⟨hK, ?_⟩
      by_contra hN
      have : IsEmpty N'.carrier := not_nonempty_iff.1 hN
      exact outgoing_ne h.2.1 d hK
    · exact Or.inl ⟨⟨z, hzs, s.outgoing_eq_connectedComponentIn i d hz⟩, hK⟩
  · rintro (⟨⟨y, hy, rfl⟩, hK⟩ | ⟨rfl, hN⟩)
    · have hyx : y ∉ connectedComponentIn (s.slab i) x := fun hyx =>
        hK (connectedComponentIn_eq hyx).symm
      obtain ⟨d, hd⟩ := exists_outgoing_eq (h.2.2 y hy hyx)
      exact ⟨d, hd⟩
    · have := hN
      obtain ⟨d, hd⟩ := exists_outgoing_eq h.2.1
      exact ⟨d, hd⟩

/-- **The components of an elementary slab with a circle of the lower level.**  If a slab is a
union of cylinders except for the component of `x`, which has the form of `E`, the components
that contain a circle of the lower level are the components other than that of `x`, and that of
`x` if `E` has an incoming circle. -/
theorem range_incoming_of_isElementaryBetween
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) :
    range (s.incoming i) =
      ({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
          {connectedComponentIn (s.slab i) x}) ∪
        {K | K = connectedComponentIn (s.slab i) x ∧ Nonempty M'.carrier} := by
  have hcirc : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
  ext K
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨z, hz⟩ := s.nonempty_circle i.castSucc d
    have hzs : z ∈ s.slab i := connectedComponentIn_subset _ _
      (s.incoming_eq_connectedComponentIn i d hz ▸ s.circle_subset_incoming i d hz)
    by_cases hK : s.incoming i d = connectedComponentIn (s.slab i) x
    · refine Or.inr ⟨hK, ?_⟩
      by_contra hN
      have : IsEmpty M'.carrier := not_nonempty_iff.1 hN
      exact incoming_ne h.2.1 d hK
    · exact Or.inl ⟨⟨z, hzs, s.incoming_eq_connectedComponentIn i d hz⟩, hK⟩
  · rintro (⟨⟨y, hy, rfl⟩, hK⟩ | ⟨rfl, hN⟩)
    · have hyx : y ∉ connectedComponentIn (s.slab i) x := fun hyx =>
        hK (connectedComponentIn_eq hyx).symm
      obtain ⟨d, hd⟩ := exists_incoming_eq (h.2.2 y hy hyx)
      exact ⟨d, hd⟩
    · have := hN
      obtain ⟨d, hd⟩ := exists_incoming_eq h.2.1
      exact ⟨d, hd⟩

/-- In an elementary slab whose exceptional component has an outgoing circle, every component
with a circle of the lower level has a circle of the upper level. -/
theorem closedCount_eq_zero_of_isElementaryBetween [Nonempty N'.carrier]
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) :
    s.closedCount i = 0 := by
  unfold closedCount
  rw [range_incoming_of_isElementaryBetween h, range_outgoing_of_isElementaryBetween h]
  have : (({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
        {connectedComponentIn (s.slab i) x}) ∪
      {K | K = connectedComponentIn (s.slab i) x ∧ Nonempty M'.carrier}) \
      (({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
        {connectedComponentIn (s.slab i) x}) ∪
      {K | K = connectedComponentIn (s.slab i) x ∧ Nonempty N'.carrier}) = ∅ := by
    ext K
    simp only [mem_sdiff, mem_union, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hK | ⟨hK, -⟩, hnot⟩
    · exact hnot (Or.inl hK)
    · exact hnot (Or.inr ⟨hK, inferInstance⟩)
  rw [this, ncard_empty]

/-- In an elementary slab whose exceptional component has an incoming and no outgoing circle,
this component is the only one with a circle of the lower level and no circle of the upper
level. -/
theorem closedCount_eq_one_of_isElementaryBetween [Nonempty M'.carrier] [IsEmpty N'.carrier]
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) :
    s.closedCount i = 1 := by
  unfold closedCount
  rw [range_incoming_of_isElementaryBetween h, range_outgoing_of_isElementaryBetween h]
  have : (({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
        {connectedComponentIn (s.slab i) x}) ∪
      {K | K = connectedComponentIn (s.slab i) x ∧ Nonempty M'.carrier}) \
      (({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
        {connectedComponentIn (s.slab i) x}) ∪
      {K | K = connectedComponentIn (s.slab i) x ∧ Nonempty N'.carrier}) =
      {connectedComponentIn (s.slab i) x} := by
    ext K
    simp only [mem_sdiff, mem_union, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hK | ⟨hK, -⟩, hnot⟩
      · exact absurd (Or.inl hK) hnot
      · exact hK
    · rintro rfl
      exact ⟨Or.inr ⟨rfl, inferInstance⟩, fun h' => h'.elim (fun h'' => h''.2 rfl)
        fun h'' => not_isEmpty_iff.2 h''.2 inferInstance⟩
  rw [this, ncard_singleton]

/-- The number of circles of the upper level of an elementary slab is the number of outgoing
circles of its exceptional component plus the number of its other components. -/
theorem count_succ_eq_of_isElementaryBetween
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) :
    s.count i.succ = Nat.card (ConnectedComponents N'.carrier) +
      ({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
        {connectedComponentIn (s.slab i) x}).ncard := by
  rw [s.count_eq_ncard]
  exact h.ncard_right (s.range_circle _ ▸ finite_range _)

/-- In an elementary slab whose exceptional component has an outgoing circle, the circles of the
upper level beyond one for each component are the outgoing circles of the exceptional component
beyond the first. -/
theorem splitCount_add_one_of_isElementaryBetween [Nonempty N'.carrier]
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) :
    s.splitCount i + 1 = Nat.card (ConnectedComponents N'.carrier) := by
  have hcount := count_succ_eq_of_isElementaryBetween h
  have hrange := range_outgoing_of_isElementaryBetween h
  have hfin : ({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
      {connectedComponentIn (s.slab i) x}).Finite :=
    (finite_range (s.outgoing i)).subset (hrange ▸ subset_union_left)
  have hset : {K : Set W.carrier | K = connectedComponentIn (s.slab i) x ∧ Nonempty N'.carrier} =
      {connectedComponentIn (s.slab i) x} := by
    ext K
    exact ⟨fun h' => h'.1, fun h' => ⟨h', inferInstance⟩⟩
  have hncard : (range (s.outgoing i)).ncard =
      ({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
        {connectedComponentIn (s.slab i) x}).ncard + 1 := by
    rw [hrange, hset, union_singleton, ncard_insert_of_notMem (fun h' => h'.2 rfl) hfin]
  have hle := morseOperator.card_filter_isFirst_add_ncard_range (s.outgoing i)
  unfold splitCount
  omega

/-- In an elementary slab whose exceptional component has no outgoing circle, every component
with a circle of the upper level has exactly one. -/
theorem splitCount_eq_zero_of_isElementaryBetween [IsEmpty N'.carrier]
    (h : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) :
    s.splitCount i = 0 := by
  have hcount := count_succ_eq_of_isElementaryBetween h
  have hrange := range_outgoing_of_isElementaryBetween h
  have hset : {K : Set W.carrier | K = connectedComponentIn (s.slab i) x ∧ Nonempty N'.carrier} =
      ∅ := by
    ext K
    exact ⟨fun h' => not_isEmpty_iff.2 h'.2 inferInstance, fun h' => h'.elim⟩
  have hcard : Nat.card (ConnectedComponents N'.carrier) = 0 := by
    have : IsEmpty (ConnectedComponents N'.carrier) :=
      ⟨fun c => by obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c; exact isEmptyElim y⟩
    exact Nat.card_of_isEmpty
  have hncard : (range (s.outgoing i)).ncard =
      ({K | ∃ y ∈ s.slab i, K = connectedComponentIn (s.slab i) y} \
        {connectedComponentIn (s.slab i) x}).ncard := by
    rw [hrange, hset, union_empty]
  unfold splitCount
  omega

end Pattern

end AdaptedMorseFunction.Slicing

namespace AdaptedMorseFunction.Slicing

section Count

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-- The differences of the numbers of circles of consecutive levels of a slicing add up to the
difference of the numbers of circles of the two ends. -/
theorem sum_count_succ_sub_count :
    ∑ i : Fin s.slabs, ((s.count i.succ : ℤ) - s.count i.castSucc) = (q : ℤ) - p := by
  have key : ∀ (n : ℕ) (c : Fin (n + 1) → ℤ),
      ∑ i : Fin n, (c i.succ - c i.castSucc) = c (Fin.last n) - c 0 := by
    intro n
    induction n with
    | zero =>
      intro c
      simp
    | succ n ih =>
      intro c
      have h := ih fun j => c j.castSucc
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.succ_last]
      rw [h, Fin.castSucc_zero]
      exact sub_add_sub_cancel' _ _ _
  have h := key s.slabs fun j => (s.count j : ℤ)
  rw [s.count_last, s.count_zero] at h
  exact h

/-- **The critical point of a slab.**  Let `f` be a Morse function adapted to a two-dimensional
bordism, with a critical point, and let `s` be a slicing of `f`.  Each slab has a number `k`,
the index of its critical point, such that the slab is of one of four kinds: `k = 0`, the upper
level has one circle more, no component is closed off and no circle splits; `k = 2`, the upper
level has one circle less and one component is closed off; `k = 1`, the upper level has one
circle less; `k = 1`, the upper level has one circle more and one circle splits. -/
theorem exists_morseIndex_slab
    (hc : ∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) (i : Fin s.slabs) :
    ∃ k : ℕ,
      (∀ j : ℕ, (∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j) ↔ j = k) ∧
      ((k = 0 ∧ s.count i.succ = s.count i.castSucc + 1 ∧ s.closedCount i = 0 ∧
          s.splitCount i = 0) ∨
        (k = 2 ∧ s.count i.succ + 1 = s.count i.castSucc ∧ s.closedCount i = 1 ∧
          s.splitCount i = 0) ∨
        (k = 1 ∧ s.count i.succ + 1 = s.count i.castSucc ∧ s.closedCount i = 0 ∧
          s.splitCount i = 0) ∨
        (k = 1 ∧ s.count i.succ = s.count i.castSucc + 1 ∧ s.closedCount i = 0 ∧
          s.splitCount i = 1)) := by
  obtain ⟨x, hx, h⟩ := s.exists_isElementaryBetween hc i
  have hxc : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x :=
    hx.2.1
  have hxs : x ∈ s.slab i := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ <;> exact h.1
  have hxI : f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) :=
    ⟨lt_of_le_of_ne hxs.1 (s.regular x hxc _).symm, lt_of_le_of_ne hxs.2 (s.regular x hxc _)⟩
  refine ⟨Manifold.morseIndexB (𝓡∂ 2) f.toFun x, fun j => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x', hx', hx'I, rfl⟩
    rw [s.eq_of_isCriticalPoint_of_mem_slab i hx' hxc (Ioo_subset_Icc_self hx'I) hxs]
  · rintro rfl
    exact ⟨x, hxc, hxI, rfl⟩
  · have hcount := s.count_succ_of_isElementaryBetween i x
    have hcirc : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
    have hsum : Nonempty (BordismB.circle.sum BordismB.circle).carrier := ⟨Sum.inl (1 : Circle)⟩
    have hempty : IsEmpty (ClosedOrientedManifold.empty 1).carrier := inferInstance
    rcases h with ⟨h0, h⟩ | ⟨h2, h⟩ | ⟨h1, h | h⟩
    · refine Or.inl ⟨h0, hcount.1 h, closedCount_eq_zero_of_isElementaryBetween h, ?_⟩
      have h' := splitCount_add_one_of_isElementaryBetween h
      rw [card_connectedComponents_circle] at h'
      omega
    · exact Or.inr (Or.inl ⟨h2, hcount.2.1 h, closedCount_eq_one_of_isElementaryBetween h,
        splitCount_eq_zero_of_isElementaryBetween h⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨h1, hcount.2.2.1 h,
        closedCount_eq_zero_of_isElementaryBetween h, ?_⟩))
      have h' := splitCount_add_one_of_isElementaryBetween h
      rw [card_connectedComponents_circle] at h'
      omega
    · refine Or.inr (Or.inr (Or.inr ⟨h1, hcount.2.2.2 h,
        closedCount_eq_zero_of_isElementaryBetween h, ?_⟩))
      have h' := splitCount_add_one_of_isElementaryBetween h
      rw [card_connectedComponents_circle_sum_circle] at h'
      omega

end Count

section Cylinder

variable {M : ClosedOrientedManifold 1} {f : AdaptedMorseFunction (cylinder M)} {p q : ℕ}
  {oin : Fin p ≃ ConnectedComponents M.carrier} {oout : Fin q ≃ ConnectedComponents M.carrier}
  (s : f.Slicing oin oout)

/-- **Caps and splittings on a cylinder.**  In a slicing of a cylinder, the components of slabs
that are closed off by a cap are as many as the circles that split off in a slab: the operator of
the slicing for the Frobenius algebra `ℚ` with `ε 1 = 2` and `Δ 1 = ½ • 1 ⊗ 1` is the
identity. -/
theorem sum_closedCount_eq_sum_splitCount :
    ∑ i, s.closedCount i = ∑ i, s.splitCount i := by
  classical
  let u : Unit → ℚˣ := fun _ => Units.mk0 2 two_ne_zero
  let inst : Coalgebra ℚ (Unit → ℚ) := Frobenius.Diagonal.coalgebra u
  have hfrob : FrobeniusAlgebra ℚ (Unit → ℚ) := Frobenius.Diagonal.frobeniusAlgebra u
  have hone : (Pi.single () (1 : ℚ) : Unit → ℚ) = 1 := by
    ext
    simp
  have hcounit : @CoalgebraStruct.counit ℚ (Unit → ℚ) _ _ _ inst.toCoalgebraStruct 1 = 2 := by
    change Frobenius.Diagonal.counit u 1 = 2
    rw [Frobenius.Diagonal.counit_apply]
    simp [u]
  have hcomul : @CoalgebraStruct.comul ℚ (Unit → ℚ) _ _ _ inst.toCoalgebraStruct 1 =
      (2⁻¹ : ℚ) • ((1 : Unit → ℚ) ⊗ₜ[ℚ] (1 : Unit → ℚ)) := by
    change Frobenius.Diagonal.comul u 1 = _
    rw [Frobenius.Diagonal.comul_apply]
    simp [u, hone]
  have hre : ∀ {ι ι' : Type} (e : ι ≃ ι'),
      reindex ℚ (fun _ : ι => (Unit → ℚ)) e (tprod ℚ fun _ => 1) = tprod ℚ fun _ => 1 :=
    fun e => reindex_tprod e _
  have hre' : ∀ {ι ι' : Type} (e : ι ≃ ι'),
      (reindex ℚ (fun _ : ι => (Unit → ℚ)) e).symm (tprod ℚ fun _ => 1) = tprod ℚ fun _ => 1 :=
    fun e => (LinearEquiv.symm_apply_eq _).2 (hre e).symm
  have h1 := s.morseOperator_tprod_one ℚ (Unit → ℚ) hcomul
  rw [morseOperator_eq_stateSumMap genusData ℚ (Unit → ℚ) s, stateSumMap_cylinder] at h1
  simp only [LinearMap.comp_apply, LinearMap.id_coe, id, LinearEquiv.coe_coe] at h1
  rw [hre, hre', hcounit] at h1
  have h2 := congrArg (fun t => PiTensorProduct.lift
    (MultilinearMap.mkPiAlgebra ℚ (Fin q) (Unit → ℚ)) t ()) h1
  simp only [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply,
    Finset.prod_const_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h2
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    inv_pow] at h2
  have h3 : (2 : ℚ) ^ (∑ i, s.splitCount i) = 2 ^ (∑ i, s.closedCount i) := by
    have hne : (2 : ℚ) ^ (∑ i, s.splitCount i) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp at h2
    exact h2
  exact (pow_right_injective₀ (by norm_num) (by norm_num) h3).symm

/-- **The critical points of a Morse function on a cylinder.**  In a slicing of a Morse function
adapted to a cylinder, the slabs with a critical point of index `0` and those with a critical
point of index `2` are together as many as the slabs with a critical point of index `1`. -/
theorem card_index_zero_add_card_index_two :
    Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 0} +
      Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 2} =
    Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 1} := by
  classical
  by_cases hc : ∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x
  · have hpq : (q : ℤ) - p = 0 := by
      rw [Fin.equiv_iff_eq.1 ⟨oin.trans oout.symm⟩, sub_self]
    have htel := s.sum_count_succ_sub_count
    have hsum : (∑ i, (s.closedCount i : ℤ)) = ∑ i, (s.splitCount i : ℤ) := by
      exact_mod_cast s.sum_closedCount_eq_sum_splitCount
    choose k hk hcase using fun i => s.exists_morseIndex_slab hc i
    have hcard : ∀ j : ℕ, Nat.card {i : Fin s.slabs //
        ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j} =
        ∑ i : Fin s.slabs, if k i = j then 1 else 0 := by
      intro j
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hj : k i = j
      · rw [if_pos hj, if_pos ((hk i j).2 hj.symm)]
      · rw [if_neg hj, if_neg fun h => hj ((hk i j).1 h).symm]
    have hslab : ∀ i, ((if k i = 0 then 1 else 0 : ℤ) + (if k i = 2 then 1 else 0) -
        (if k i = 1 then 1 else 0)) =
        ((s.count i.succ : ℤ) - s.count i.castSucc) +
          2 * ((s.closedCount i : ℤ) - s.splitCount i) := by
      intro i
      rcases hcase i with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3⟩ <;>
      · rw [h0, h2, h3]
        norm_num
        omega
    have hfinal : (∑ i, (if k i = 0 then 1 else 0 : ℤ)) + ∑ i, (if k i = 2 then 1 else 0 : ℤ) -
        ∑ i, (if k i = 1 then 1 else 0 : ℤ) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun i _ => hslab i, Finset.sum_add_distrib, htel, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hsum, hpq]
      ring
    have hcast : (((∑ i : Fin s.slabs, if k i = 0 then 1 else 0 : ℕ) : ℤ) +
        ((∑ i : Fin s.slabs, if k i = 2 then 1 else 0 : ℕ) : ℤ)) =
        ((∑ i : Fin s.slabs, if k i = 1 then 1 else 0 : ℕ) : ℤ) := by
      push_cast
      exact sub_eq_zero.1 hfinal
    rw [hcard 0, hcard 2, hcard 1]
    exact_mod_cast hcast
  · have hno : ∀ j : ℕ, Nat.card {i : Fin s.slabs //
        ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j} = 0 := by
      intro j
      have : IsEmpty {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j} :=
        ⟨fun ⟨_, x, hx, _, _⟩ => hc ⟨x, f.nondegenerate x hx⟩⟩
      exact Nat.card_of_isEmpty
    rw [hno 0, hno 2, hno 1]

end Cylinder

end AdaptedMorseFunction.Slicing

end BordismB
