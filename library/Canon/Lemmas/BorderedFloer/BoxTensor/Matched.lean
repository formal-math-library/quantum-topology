/-
The generators of a box tensor product: pairs in matching idempotents.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.PathSum

/-!
# Matched pairs

The box tensor product is spanned by the pairs of generators in the same idempotent.  A family
of maps that is balanced over the ground ring carries matched pairs to matched pairs, so that
products of path totals restrict to products of maps between the spans of the matched pairs.

## Main results

* `BorderedFloer.isMatched_pathTotal`: the totals of balanced families respect matched pairs.
* `BorderedFloer.matchedBlock_blockProduct`: restriction to matched pairs is multiplicative.
* `BorderedFloer.boxDifferential_eq_linearCombination`: the differential of the box tensor product.
-/

open Finset FurtherNotions

namespace BorderedFloer

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {H H' H'' G G' G'' : Type*}

/-- A block matrix has entries only between two pairs that are both matched or both unmatched. -/
def IsMatched (p : G → I) (q : G' → I) (r : H → I) (r' : H' → I)
    (S : Matrix H H' (G → G' →₀ ZMod 2)) : Prop :=
  ∀ x y x' y', S y y' x x' ≠ 0 → (p x = r y ↔ q x' = r' y')

/-- A block matrix, restricted to the matched pairs. -/
noncomputable def matchedBlock [Finite H'] (p : G → I) (q : G' → I) (r : H → I) (r' : H' → I)
    (S : Matrix H H' (G → G' →₀ ZMod 2)) (a : {a : G × H // p a.1 = r a.2}) :
    {b : G' × H' // q b.1 = r' b.2} →₀ ZMod 2 :=
  Finsupp.ofSupportFinite (fun b => S a.1.2 b.1.2 a.1.1 b.1.1) <|
    ((Set.finite_iUnion fun y' => (S a.1.2 y' a.1.1).hasFiniteSupport.prod
      (Set.finite_singleton y')).preimage Subtype.val_injective.injOn).subset fun b hb =>
        Set.mem_iUnion.2 ⟨b.1.2, hb, rfl⟩

omit [Fintype I] in
/-- Restriction to the matched pairs turns a product of blocks into a product. -/
theorem matchedBlock_blockProduct [Fintype H'] [Finite H''] {p : G → I} {q : G' → I} {u : G'' → I}
    {r : H → I} {r' : H' → I} {r'' : H'' → I} {S : Matrix H H' (G → G' →₀ ZMod 2)}
    (hS : IsMatched p q r r' S) (T : Matrix H' H'' (G' → G'' →₀ ZMod 2)) :
    matchedBlock p u r r'' (Matrix.of fun y y'' => ∑ z, rowMul (S y z) (T z y'')) =
      rowMul (matchedBlock p q r r' S) (matchedBlock q u r' r'' T) := by
  classical
  ext ⟨⟨x, y⟩, hxy⟩ ⟨⟨x'', y''⟩, h''⟩
  set t : Finset G' := univ.biUnion fun z => (S y z x).support with ht
  have hsum : ∀ z, rowMul (S y z) (T z y'') x x'' = ∑ x' ∈ t, S y z x x' * T z y'' x' x'' := by
    intro z
    rw [rowMul_apply]
    exact Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun z => (S y z x).support) (mem_univ z))
      (fun x' c => c * T z y'' x' x'') fun _ _ => zero_mul _
  rw [rowMul_apply, Finsupp.sum_of_support_subset _
    (s := (t ×ˢ univ).subtype fun b : G' × H' => q b.1 = r' b.2) _ _ fun _ _ => zero_mul _]
  · refine Eq.trans ?_ (Finset.sum_subtype_eq_sum_filter (s := t ×ˢ univ)
      (p := fun b : G' × H' => q b.1 = r' b.2)
      fun b => S y b.2 x b.1 * T b.2 y'' b.1 x'').symm
    rw [Finset.sum_filter_of_ne, Finset.sum_product_right]
    · simp only [matchedBlock, Finsupp.ofSupportFinite_coe, Matrix.of_apply, Finset.sum_apply,
        Finsupp.finsetSum_apply, hsum]
    · intro b _ hb
      exact (hS x y b.1 b.2 (left_ne_zero_of_mul hb)).1 hxy
  · intro b hb
    rw [Finset.mem_subtype, Finset.mem_product]
    have hb' : S y b.1.2 x b.1.1 ≠ 0 :=
      (Finsupp.mem_support_iff (f := matchedBlock p q r r' S ⟨(x, y), hxy⟩)).1 hb
    exact ⟨Finset.mem_biUnion.2 ⟨b.1.2, mem_univ _, Finsupp.mem_support_iff.2 hb'⟩, mem_univ _⟩

/-- The totals of a balanced family respect matched pairs. -/
theorem isMatched_pathTotal [Fintype H] [DecidableEq H] {r : H → I} {δ : Matrix H H A}
    (hδ : ∀ y z, D.ι (r y) * δ y z * D.ι (r z) = δ y z) {p : G → I} {q : G' → I}
    {f : List A → G → G' →₀ ZMod 2} (hf : IsBalanced D p q f) :
    IsMatched p q r r (pathTotal δ f) := by
  intro x y x' y' hne
  by_contra hiff
  refine hne (finsum_induction (fun X : G → G' →₀ ZMod 2 => X x x' = 0) rfl
    (fun a b ha hb => ?_) fun k => ?_)
  · rw [Pi.add_apply, Finsupp.add_apply, ha, hb, add_zero]
  rw [pathSum_eq_sum, Finset.sum_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs with hw
  · by_contra h
    obtain ⟨hw0, hw1⟩ := hw
    cases k with
    | zero =>
      refine hiff ?_
      rw [List.ofFn_zero] at h
      rw [hf.nil x x' h, ← hw0, ← hw1]
      rfl
    | succ k =>
      have hp : p x = r y := by
        by_contra hp
        refine h ?_
        rw [List.ofFn_succ, ← hδ (w (Fin.castSucc 0)), Fin.castSucc_zero, hw0, mul_assoc,
          hf.head, if_neg hp]
      have hq : q x' = r y' := by
        by_contra hq
        refine h ?_
        rw [List.ofFn_succ', List.concat_eq_append, ← hδ (w (Fin.last k).castSucc),
          Fin.succ_last, hw1, hf.tail, if_neg hq]
      exact hiff (iff_of_true hp hq)
  · rfl

/-- A product gives the composite of the linear maps. -/
theorem linearCombination_rowMul {α β γ : Type*} (f : α → β →₀ ZMod 2) (g : β → γ →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2) (rowMul f g) =
      Finsupp.linearCombination (ZMod 2) g ∘ₗ Finsupp.linearCombination (ZMod 2) f :=
  LinearMap.ext fun v => (Finsupp.linearCombination_linearCombination (R := ZMod 2) g f v).symm

/-- A sum gives the sum of the linear maps. -/
theorem linearCombination_add_family {α β : Type*} (f g : α → β →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2) (f + g) =
      Finsupp.linearCombination (ZMod 2) f + Finsupp.linearCombination (ZMod 2) g :=
  Finsupp.lhom_ext fun a c => by simp

/-- The identity gives the identity. -/
theorem linearCombination_rowOne {α : Type*} :
    Finsupp.linearCombination (ZMod 2) (rowOne : α → α →₀ ZMod 2) = LinearMap.id :=
  Finsupp.lhom_ext fun a c => by simp [rowOne]

/-- Over the field with two elements two vectors with sum zero are equal. -/
theorem eq_of_add_eq_zero_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {X Y : V}
    (h : X + Y = 0) : X = Y := by
  rw [← sub_eq_zero, ZModModule.sub_eq_add, h]

/-- Maps on generators forming a homotopy equivalence give one of differential vector spaces. -/
theorem isChainHomotopyEquivalent_linearCombination {α β : Type*} {d : α → α →₀ ZMod 2}
    {d' : β → β →₀ ZMod 2} {F : α → β →₀ ZMod 2} {G : β → α →₀ ZMod 2} {h : α → α →₀ ZMod 2}
    {h' : β → β →₀ ZMod 2} (hF : rowMul d F = rowMul F d') (hG : rowMul d' G = rowMul G d)
    (hFG : rowMul F G = rowOne + (rowMul h d + rowMul d h))
    (hGF : rowMul G F = rowOne + (rowMul h' d' + rowMul d' h')) :
    IsChainHomotopyEquivalent (Finsupp.linearCombination (ZMod 2) d)
      (Finsupp.linearCombination (ZMod 2) d') := by
  refine ⟨Finsupp.linearCombination _ F, Finsupp.linearCombination _ G,
    Finsupp.linearCombination _ h, Finsupp.linearCombination _ h', ?_, ?_, ?_, ?_⟩
  · rw [← linearCombination_rowMul, ← linearCombination_rowMul, hF]
  · rw [← linearCombination_rowMul, ← linearCombination_rowMul, hG]
  · rw [← linearCombination_rowMul, hFG]
    simp only [linearCombination_add_family, linearCombination_rowOne, linearCombination_rowMul,
      add_assoc]
  · rw [← linearCombination_rowMul, hGF]
    simp only [linearCombination_add_family, linearCombination_rowOne, linearCombination_rowMul,
      add_assoc]

/-- The differential of `M ⊠ N` on the generators. -/
noncomputable def boxMatrix (M : AInfinityModule D) (N : TypeDStructure D) :
    {a : M.Gen × N.Gen // M.idem a.1 = N.idem a.2} →
      {a : M.Gen × N.Gen // M.idem a.1 = N.idem a.2} →₀ ZMod 2 :=
  matchedBlock M.idem M.idem N.idem N.idem (pathTotal N.δ M.op)

/-- A vector is the sum of its terms. -/
theorem finsum_single {α : Type*} (v : α →₀ ZMod 2) : ∑ᶠ a, Finsupp.single a (v a) = v := by
  rw [finsum_eq_sum_of_support_subset (s := v.support)]
  · exact v.sum_single
  · intro a ha
    simpa using ha

/-- Where the sums are finite, the differential of the box tensor product is given by its values
on the generators. -/
theorem boxDifferential_eq_linearCombination {M : AInfinityModule D} {N : TypeDStructure D}
    (h : IsPathFinite N.δ M.op) :
    boxDifferential M N = Finsupp.linearCombination (ZMod 2) (boxMatrix M N) := by
  obtain ⟨n, hn⟩ := h
  refine congr_arg (Finsupp.linearCombination (ZMod 2)) (funext fun a =>
    (finsum_congr fun b => congr_arg (Finsupp.single b) ?_).trans (finsum_single _))
  have hterm : ∀ k, boxTerm M N k a.1 b.1 = pathSum N.δ k M.op a.1.2 b.1.2 a.1.1 b.1.1 := by
    intro k
    rw [boxTerm, pathSum_eq_sum, Finset.sum_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
  simp only [boxMatrix, matchedBlock, Finsupp.ofSupportFinite_coe, pathTotal_eq_sum hn,
    Finset.sum_apply, Finsupp.finsetSum_apply, hterm]
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  simp only [Function.mem_support, ne_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hle
  exact hk (by rw [hn k (by omega)]; rfl)

/-- Homotopy equivalence of differential vector spaces is symmetric. -/
theorem IsChainHomotopyEquivalent.symm {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {dV : V →ₗ[ZMod 2] V} {dW : W →ₗ[ZMod 2] W}
    (h : IsChainHomotopyEquivalent dV dW) : IsChainHomotopyEquivalent dW dV := by
  obtain ⟨f, g, h, k, hf, hg, hgf, hfg⟩ := h
  exact ⟨g, f, k, h, hg, hf, hfg, hgf⟩

/-- Homotopy equivalence of differential vector spaces is transitive. -/
theorem IsChainHomotopyEquivalent.trans {U V W : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {dU : U →ₗ[ZMod 2] U} {dV : V →ₗ[ZMod 2] V} {dW : W →ₗ[ZMod 2] W}
    (h₁ : IsChainHomotopyEquivalent dU dV) (h₂ : IsChainHomotopyEquivalent dV dW) :
    IsChainHomotopyEquivalent dU dW := by
  obtain ⟨f, g, h, k, hf, hg, hgf, hfg⟩ := h₁
  obtain ⟨f', g', h', k', hf', hg', hgf', hfg'⟩ := h₂
  refine ⟨f' ∘ₗ f, g ∘ₗ g', h + g ∘ₗ h' ∘ₗ f, k' + f' ∘ₗ k ∘ₗ g', ?_, ?_, ?_, ?_⟩ <;>
    refine LinearMap.ext fun x => ?_ <;>
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add]
  · exact (LinearMap.congr_fun hf' (f x)).trans (congr_arg f' (LinearMap.congr_fun hf x))
  · exact (LinearMap.congr_fun hg (g' x)).trans (congr_arg g (LinearMap.congr_fun hg' x))
  · have e₁ := congr_arg g (LinearMap.congr_fun hgf' (f x))
    have e₂ := LinearMap.congr_fun hgf x
    have e₃ := LinearMap.congr_fun hg (h' (f x))
    have e₄ := LinearMap.congr_fun hf x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add]
      at e₁ e₂ e₃ e₄
    rw [e₁, e₂, ← e₃, e₄]
    abel
  · have e₁ := congr_arg f' (LinearMap.congr_fun hfg (g' x))
    have e₂ := LinearMap.congr_fun hfg' x
    have e₃ := LinearMap.congr_fun hf' (k (g' x))
    have e₄ := LinearMap.congr_fun hg' x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add]
      at e₁ e₂ e₃ e₄
    rw [e₁, e₂, ← e₃, e₄]
    abel

end BorderedFloer
