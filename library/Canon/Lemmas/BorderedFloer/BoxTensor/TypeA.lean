/-
The box tensor product as a functor of the A-infinity module.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.Matched

/-!
# The box tensor product in the type A factor

The differential of `M ⊠ N` squares to zero when one factor is bounded, and over a bounded type D
structure homotopy equivalent A∞ modules have homotopy equivalent box tensor products.

## Main results

* `BorderedFloer.boxDifferential_comp_self`: the differential squares to zero.
* `BorderedFloer.isChainHomotopyEquivalent_boxDifferential_left`: invariance in the module.
-/

open Finset FurtherNotions

namespace BorderedFloer

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I}

/-- When one factor is bounded, the sums of the box tensor product are finite. -/
theorem isPathFinite_op {M : AInfinityModule D} {N : TypeDStructure D}
    (hb : M.IsBounded ∨ N.IsBounded) :
    IsPathFinite N.δ M.op ∧ IsPathFinite N.δ (diffTerms D.d M.op) := by
  rcases hb with ⟨n, hn⟩ | h
  · exact isPathFinite_of_vanishing N.δ hn
  · exact isPathFinite_of_isBounded h M.balanced.add

/-- The differential on the generators squares to zero. -/
theorem boxMatrix_mul_self {M : AInfinityModule D} {N : TypeDStructure D}
    (hb : M.IsBounded ∨ N.IsBounded) : rowMul (boxMatrix M N) (boxMatrix M N) = 0 := by
  obtain ⟨hop, hdiff⟩ := isPathFinite_op hb
  obtain ⟨hsplit, hprod⟩ := pathTotal_splitSum hop hop
  obtain ⟨halg, halg0⟩ := pathTotal_algebraTerms N.relation M.balanced.add hdiff
  have hzero := pathTotal_add hsplit halg
  rw [halg0, add_zero, funext M.relation] at hzero
  rw [boxMatrix, ← matchedBlock_blockProduct
    (isMatched_pathTotal N.idem_mul_δ_mul_idem M.balanced)]
  ext a b
  simp only [matchedBlock, Finsupp.ofSupportFinite_coe, Matrix.of_apply, ← hprod, ← hzero]
  rw [pathTotal_eq_sum (n := 0) fun k _ => pathSum_eq_zero N.δ k fun _ _ => rfl]
  rfl

/-- **The box tensor product is a chain complex** when one factor is bounded. -/
theorem boxDifferential_comp_self {M : AInfinityModule D} {N : TypeDStructure D}
    (hb : M.IsBounded ∨ N.IsBounded) : boxDifferential M N ∘ₗ boxDifferential M N = 0 := by
  rw [boxDifferential_eq_linearCombination (isPathFinite_op hb).1, ← linearCombination_rowMul,
    boxMatrix_mul_self hb, Finsupp.linearCombination_zero]

/-- The map induced between box tensor products by a family of maps of modules, on the
generators. -/
noncomputable def boxMapLeft (N : TypeDStructure D) (M M' : AInfinityModule D)
    (f : List A → M.Gen → M'.Gen →₀ ZMod 2) :
    {a : M.Gen × N.Gen // M.idem a.1 = N.idem a.2} →
      {a : M'.Gen × N.Gen // M'.idem a.1 = N.idem a.2} →₀ ZMod 2 :=
  matchedBlock M.idem M'.idem N.idem N.idem (pathTotal N.δ f)

/-- Over a bounded type D structure a composite induces the product. -/
theorem boxMapLeft_composite {N : TypeDStructure D} (hN : N.IsBounded)
    {M M' M'' : AInfinityModule D} {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hf : IsBalanced D M.idem M'.idem f) {g : List A → M'.Gen → M''.Gen →₀ ZMod 2}
    (hg : IsBalanced D M'.idem M''.idem g) :
    IsPathFinite N.δ (splitSum f g) ∧
      boxMapLeft N M M'' (splitSum f g) = rowMul (boxMapLeft N M M' f) (boxMapLeft N M' M'' g) := by
  obtain ⟨hfin, hprod⟩ := pathTotal_splitSum (isPathFinite_of_isBounded hN hf.add).1
    (isPathFinite_of_isBounded hN hg.add).1
  refine ⟨hfin, ?_⟩
  rw [boxMapLeft, boxMapLeft, boxMapLeft, ← matchedBlock_blockProduct
    (isMatched_pathTotal N.idem_mul_δ_mul_idem hf)]
  ext a b
  simp only [matchedBlock, Finsupp.ofSupportFinite_coe, Matrix.of_apply, hprod]

/-- Over a bounded type D structure the boundary of a family induces the boundary. -/
theorem boxMapLeft_boundary {N : TypeDStructure D} (hN : N.IsBounded) {M M' : AInfinityModule D}
    {h : List A → M.Gen → M'.Gen →₀ ZMod 2} (hh : IsBalanced D M.idem M'.idem h) :
    IsPathFinite N.δ (AInfinityModule.boundary M M' h) ∧
      boxMapLeft N M M' (AInfinityModule.boundary M M' h) =
        rowMul (boxMapLeft N M M' h) (boxMatrix M' N) +
          rowMul (boxMatrix M N) (boxMapLeft N M M' h) := by
  obtain ⟨h₁, e₁⟩ := boxMapLeft_composite hN hh M'.balanced
  obtain ⟨h₂, e₂⟩ := boxMapLeft_composite hN M.balanced hh
  obtain ⟨h₃, e₃⟩ := pathTotal_algebraTerms N.relation hh.add
    (isPathFinite_of_isBounded hN hh.add).2
  refine ⟨(h₁.add h₂).add h₃, ?_⟩
  simp only [boxMapLeft, boxMatrix] at e₁ e₂ ⊢
  rw [← e₁, ← e₂, show AInfinityModule.boundary M M' h =
    fun l => splitSum h M'.op l + splitSum M.op h l + algebraTerms D h l from rfl,
    pathTotal_add (h₁.add h₂) h₃, e₃, add_zero, pathTotal_add h₁ h₂]
  ext a b
  rfl

/-- The identity morphism induces the identity. -/
theorem boxMapLeft_identity (M : AInfinityModule D) (N : TypeDStructure D) :
    IsPathFinite N.δ M.identity ∧ boxMapLeft N M M M.identity = rowOne := by
  classical
  have hzero : ∀ k, 1 ≤ k → pathSum N.δ k M.identity = 0 := fun k hk =>
    pathSum_eq_zero _ k fun l hl => by
      cases l with
      | nil => simp at hl; omega
      | cons a t => rfl
  refine ⟨⟨1, hzero⟩, ?_⟩
  ext ⟨⟨x, y⟩, ha⟩ ⟨⟨x', y'⟩, hb⟩
  rw [boxMapLeft, matchedBlock, Finsupp.ofSupportFinite_coe, pathTotal_eq_sum hzero,
    Finset.sum_range_one, pathSum_zero, rowOne_apply]
  by_cases hy : y = y' <;> by_cases hx : x = x' <;>
    simp [hy, hx, AInfinityModule.identity]

/-- Over a bounded type D structure a morphism induces a chain map. -/
theorem boxMapLeft_isMorphism {N : TypeDStructure D} (hN : N.IsBounded) {M M' : AInfinityModule D}
    {f : List A → M.Gen → M'.Gen →₀ ZMod 2} (hf : AInfinityModule.IsMorphism M M' f) :
    rowMul (boxMatrix M N) (boxMapLeft N M M' f) =
      rowMul (boxMapLeft N M M' f) (boxMatrix M' N) := by
  have h := (boxMapLeft_boundary hN hf.balanced).2
  rw [funext hf.boundary_eq_zero] at h
  refine eq_of_add_eq_zero_two ?_
  rw [add_comm, ← h]
  ext a b
  rw [boxMapLeft, matchedBlock, Finsupp.ofSupportFinite_coe,
    pathTotal_eq_sum (n := 0) fun k _ => pathSum_eq_zero N.δ k fun _ _ => rfl]
  rfl

/-- Over a bounded type D structure morphisms with composite homotopic to the identity induce
maps with product homotopic to one. -/
theorem boxMapLeft_homotopic {N : TypeDStructure D} (hN : N.IsBounded) {M M' : AInfinityModule D}
    {f : List A → M.Gen → M'.Gen →₀ ZMod 2} (hf : AInfinityModule.IsMorphism M M' f)
    {g : List A → M'.Gen → M.Gen →₀ ZMod 2} (hg : AInfinityModule.IsMorphism M' M g)
    (h : AInfinityModule.IsHomotopic M M (AInfinityModule.composite f g) M.identity) :
    ∃ K, rowMul (boxMapLeft N M M' f) (boxMapLeft N M' M g) =
      rowOne + (rowMul K (boxMatrix M N) + rowMul (boxMatrix M N) K) := by
  obtain ⟨k, hk, -, heq⟩ := h
  obtain ⟨hfin, hbd⟩ := boxMapLeft_boundary hN hk
  obtain ⟨hid, hone⟩ := boxMapLeft_identity M N
  refine ⟨boxMapLeft N M M k, ?_⟩
  rw [← (boxMapLeft_composite hN hf.balanced hg.balanced).2, ← hone, ← hbd]
  have e : splitSum f g = fun l => M.identity l + AInfinityModule.boundary M M k l :=
    funext fun l => (sub_eq_iff_eq_add.1 (heq l)).trans (add_comm ..)
  simp only [boxMapLeft, e, pathTotal_add hid hfin]
  ext a b
  rfl

/-- **Invariance in the module.** Over a bounded type D structure homotopy equivalent modules
have homotopy equivalent box tensor products. -/
theorem isChainHomotopyEquivalent_boxDifferential_left {N : TypeDStructure D} (hN : N.IsBounded)
    {M M' : AInfinityModule D} (h : M.IsHomotopyEquivalent M') :
    IsChainHomotopyEquivalent (boxDifferential M N) (boxDifferential M' N) := by
  obtain ⟨f, g, hf, hg, hfg, hgf⟩ := h
  obtain ⟨K, hK⟩ := boxMapLeft_homotopic hN hf hg hfg
  obtain ⟨K', hK'⟩ := boxMapLeft_homotopic hN hg hf hgf
  rw [boxDifferential_eq_linearCombination (isPathFinite_op (.inr hN)).1,
    boxDifferential_eq_linearCombination (isPathFinite_op (.inr hN)).1]
  exact isChainHomotopyEquivalent_linearCombination (boxMapLeft_isMorphism hN hf)
    (boxMapLeft_isMorphism hN hg) hK hK'

end BorderedFloer
