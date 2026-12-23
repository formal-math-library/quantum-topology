import Canon.AlgebraicTopology.HQFT.Basic.Sanity
import Canon.AlgebraicTopology.HQFT.Lattice.Theory
import Canon.Lemmas.ComplementaryLemmas.HQFT.GroupRing

noncomputable section

universe u v w

open scoped Manifold TensorProduct
open Set Topology Topology.CWComplex

namespace LatticeTheorySanity

open HQFT ComplementaryLemmas

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}

section Edges

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {C : Set Y} [CWComplex C]
  {D : Set Z} [CWComplex D]

/-- The traversal of an oriented edge through the characteristic map of its edge. -/
theorem path_eq (ε : OrientedEdge C) (t : unitInterval) :
    (ε.path t : Y) = map 1 ε.1 (fun _ => 2 * (bif ε.2 then (t : ℝ) else 1 - t) - 1) := by
  obtain ⟨e, b⟩ := ε
  cases b <;> rfl

/-- At the time `1/2` an oriented edge is in its open edge. -/
theorem path_half_mem_openCell (ε : OrientedEdge C) :
    (ε.path ⟨1 / 2, by norm_num, by norm_num⟩ : Y) ∈ openCell 1 ε.1 := by
  refine ⟨_, mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun _ => ?_), (path_eq ε _).symm⟩
  rw [Real.norm_eq_abs, abs_lt]
  cases ε.2 <;> simp only [cond_true, cond_false] <;> constructor <;> norm_num

/-- An oriented edge that meets an open edge is that edge, up to its direction. -/
theorem fst_eq_of_mem_openCell (ε : OrientedEdge C) {t : unitInterval} {e : cell C 1}
    (h : (ε.path t : Y) ∈ openCell 1 e) : ε.1 = e := by
  have hv : ∀ v : vertices C, (v : Y) ∉ openCell 1 e := by
    rintro ⟨_, hv⟩ he
    obtain ⟨u, hu⟩ := mem_iUnion.1 hv
    rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at hu
    have hu' : (map 0 u ![] : Y) ∈ openCell 0 u := ⟨![], by simp, rfl⟩
    exact (RelCWComplex.disjoint_openCell_of_ne (C := C) (D := ∅) (n := 1) (m := 0)
      (i := e) (j := u) (by simp)).ne_of_mem he hu' hu
  have h0 : (0 : ℝ) < t := by
    refine lt_of_le_of_ne t.2.1 fun h0 => hv ε.src ?_
    rw [← ε.path.source, show (0 : unitInterval) = t from Subtype.ext h0]
    exact h
  have h1 : (t : ℝ) < 1 := by
    refine lt_of_le_of_ne t.2.2 fun h1 => hv ε.tgt ?_
    rw [← ε.path.target, show (1 : unitInterval) = t from Subtype.ext h1.symm]
    exact h
  have ht : (ε.path t : Y) ∈ openCell 1 ε.1 := by
    refine ⟨_, mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun _ => ?_), (path_eq ε _).symm⟩
    rw [Real.norm_eq_abs, abs_lt]
    cases ε.2 <;> simp only [cond_true, cond_false] <;> constructor <;> linarith
  have := RelCWComplex.eq_of_not_disjoint_openCell (C := C) (n := 1) (j := ε.1) (m := 1) (i := e)
    (Set.not_disjoint_iff.2 ⟨_, ht, h⟩)
  simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using this

/-- An oriented edge is the image of one edge only. -/
theorem fst_eq_of_isEdgeImage {j : Y → Z} (hj : Function.Injective j) {ε : OrientedEdge D}
    {ε₀ ε₁ : OrientedEdge C} (h₀ : IsEdgeImage j ε ε₀) (h₁ : IsEdgeImage j ε ε₁) :
    ε₀.1 = ε₁.1 := by
  obtain ⟨σ, -, s0, s1, h₀⟩ := h₀
  obtain ⟨σ', -, -, -, h₁⟩ := h₁
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1
    (continuous_subtype_val.comp σ.continuous)
    (show (1 / 2 : ℝ) ∈ Icc ((σ 0 : unitInterval) : ℝ) (σ 1) by
      rw [s0, s1]; constructor <;> norm_num)
  have h : (ε₁.path (σ' t) : Y) ∈ openCell 1 ε₀.1 := by
    rw [← hj ((h₀ t).symm.trans (h₁ t)), show σ t = ⟨1 / 2, by norm_num, by norm_num⟩ from
      Subtype.ext ht]
    exact path_half_mem_openCell ε₀
  exact (fst_eq_of_mem_openCell ε₁ h).symm

end Edges

variable {X : Type v} [TopologicalSpace X] {x : X} {M N P : XManifold.{u} X x 1}
  [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)]
  {D : M.DisjointUnion N P} {tM : M.Trivialization} {tN : N.Trivialization}
  {tP : P.Trivialization}

omit [CWComplex (univ : Set M.M)] [CWComplex (univ : Set N.M)] [CWComplex (univ : Set P.M)] in
/-- The two parts of a disjoint union do not meet. -/
theorem i_ne_j (D : M.DisjointUnion N P) (y : M.M) (z : N.M) : D.i y ≠ D.j z := fun h =>
  Set.disjoint_left.1 D.isCompl_range.disjoint ⟨y, rfl⟩ ⟨z, h.symm⟩

/-- The edges of a disjoint union are sorted in one way only. -/
theorem edgeEquiv_eq {bM : cell (univ : Set M.M) 1 → Bool} {bN : cell (univ : Set N.M) 1 → Bool}
    {bP : cell (univ : Set P.M) 1 → Bool}
    {e e' : cell (univ : Set P.M) 1 ≃ cell (univ : Set M.M) 1 ⊕ cell (univ : Set N.M) 1}
    (hM : ∀ a b, e a = .inl b → IsEdgeImage D.i (a, bP a) (b, bM b))
    (hN : ∀ a b, e a = .inr b → IsEdgeImage D.j (a, bP a) (b, bN b))
    (hM' : ∀ a b, e' a = .inl b → IsEdgeImage D.i (a, bP a) (b, bM b))
    (hN' : ∀ a b, e' a = .inr b → IsEdgeImage D.j (a, bP a) (b, bN b)) : e = e' :=
  Equiv.ext fun a => by
    rcases ha : e a with b | b <;> rcases ha' : e' a with b' | b'
    · exact congrArg Sum.inl (fst_eq_of_isEdgeImage D.injective_i (hM a b ha) (hM' a b' ha'))
    · obtain ⟨σ, -, -, -, h⟩ := hM a b ha
      obtain ⟨σ', -, -, -, h'⟩ := hN' a b' ha'
      exact (i_ne_j D _ _ ((h 0).symm.trans (h' 0))).elim
    · obtain ⟨σ, -, -, -, h⟩ := hN a b ha
      obtain ⟨σ', -, -, -, h'⟩ := hM' a b' ha'
      exact (i_ne_j D _ _ ((h' 0).symm.trans (h 0))).elim
    · exact congrArg Sum.inr (fst_eq_of_isEdgeImage D.injective_j (hN a b ha) (hN' a b' ha'))

/-- The choice in the splitting of `A(M ⊔ N)` is harmless: the splitting is computed by any
bijection of the edges that matches them with their images. -/
theorem latticeSplit_tprod (hD : XManifold.Trivialization.IsDisjointUnion D tM tN tP)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (e : cell (univ : Set P.M) 1 ≃ cell (univ : Set M.M) 1 ⊕ cell (univ : Set N.M) 1)
    (hM : ∀ a b, e a = .inl b → IsEdgeImage D.i (a, tP.positive a) (b, tM.positive b))
    (hN : ∀ a b, e a = .inr b → IsEdgeImage D.j (a, tP.positive a) (b, tN.positive b))
    (v : ∀ a, 𝒜 (φ (tP.system (a, tP.positive a))))
    (vM : ∀ b, 𝒜 (φ (tM.system (b, tM.positive b))))
    (vN : ∀ b, 𝒜 (φ (tN.system (b, tN.positive b))))
    (hvM : ∀ b, (vM b : L) = v (e.symm (.inl b))) (hvN : ∀ b, (vN b : L) = v (e.symm (.inr b))) :
    latticeSplit hD 𝒜 φ (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K vM ⊗ₜ PiTensorProduct.tprod K vN := by
  obtain rfl : e = hD.choose := edgeEquiv_eq hM hN (fun a b h => (hD.choose_spec.1 a b h).1)
    fun a b h => (hD.choose_spec.2 a b h).1
  refine (splitTensor_tprod _ _ _ _).trans (congrArg₂ _ ?_ ?_)
  · exact congrArg _ (funext fun b => Subtype.ext (hvM b).symm)
  · exact congrArg _ (funext fun b => Subtype.ext (hvN b).symm)

variable [DecidableEq π] {h : IsBiangularAlgebra 𝒜}

/-- The product of two states is computed in the algebra: if the states of `a ∈ Â(M)` and
`b ∈ Â(N)` are tensors of elements of `L`, the state of `a ⊗ b ∈ Â(M ⊔ N)` is the tensor of all of
these elements. -/
theorem stateMap_tensorIso_symm (H : LatticeHQFT.{u} h X x)
    (hD : XManifold.Trivialization.IsDisjointUnion D tM tN tP)
    (v : ∀ e, 𝒜 (H.fundamentalGroupEquiv (tP.system (e, tP.positive e))))
    (vM : ∀ b, 𝒜 (H.fundamentalGroupEquiv (tM.system (b, tM.positive b))))
    (vN : ∀ b, 𝒜 (H.fundamentalGroupEquiv (tN.system (b, tN.positive b))))
    (hvM : ∀ a b, IsEdgeImage D.i (a, tP.positive a) (b, tM.positive b) → (vM b : L) = v a)
    (hvN : ∀ a b, IsEdgeImage D.j (a, tP.positive a) (b, tN.positive b) → (vN b : L) = v a)
    (a : H.space M) (b : H.space N) (ha : H.stateMap M tM a = PiTensorProduct.tprod K vM)
    (hb : H.stateMap N tN b = PiTensorProduct.tprod K vN) :
    H.stateMap P tP ((H.tensorIso D).symm (a ⊗ₜ b)) = PiTensorProduct.tprod K v := by
  have hs := LinearMap.congr_fun (H.stateMap_tensor hD) ((H.tensorIso D).symm (a ⊗ₜ b))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul, ha, hb] at hs
  refine (latticeSplit hD 𝒜 H.fundamentalGroupEquiv.toMonoidHom).injective (hs.trans ?_)
  obtain ⟨e, hM, hN⟩ := hD
  exact (latticeSplit_tprod ⟨e, hM, hN⟩ H.fundamentalGroupEquiv.toMonoidHom e
    (fun a b h => (hM a b h).1) (fun a b h => (hN a b h).1) v vM vN
    (fun b => hvM _ b (hM _ b (e.apply_symm_apply _)).1)
    (fun b => hvN _ b (hN _ b (e.apply_symm_apply _)).1)).symm

section GroupRing

variable {R : Type w} [CommRing R]

/-- The lattice theory of the group ring `R[π]` over a `K(π, 1)`: `Â(M) = R` is the line in `A(M)`
spanned by the tensor of the holonomies of the edges, and every `τ(W)` is the identity of `R`. -/
def groupRingLatticeHQFT (hX : IsEilenbergMacLaneOne π X) (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π) :
    LatticeHQFT.{0} (GroupRing.isBiangularAlgebra (π := π) R) X x where
  toHQFT := BasicSanity.scalarHQFT X x 1 R 1
  isEilenbergMacLaneOne := hX
  fundamentalGroupEquiv := φ
  stateMap M _ t := LinearMap.toSpanSingleton R _
    (PiTensorProduct.tprod R fun e => GroupRing.of R (φ (t.system (e, t.positive e))))
  stateMap_injective M _ t :=
    have : Finite (cell (univ : Set M.M) 1) := .of_equiv _ t.edge
    (GroupRing.bijective_toSpanSingleton R fun e => φ (t.system (e, t.positive e))).injective
  range_stateMap W _ _ _ t₀ t₁ m P g hg _ :=
    have : Finite (cell (univ : Set W.xBase₁.M) 1) := .of_equiv _ t₁.edge
    (LinearMap.range_eq_top.2 (GroupRing.bijective_toSpanSingleton R
      fun e => φ (t₁.system (e, t₁.positive e))).surjective).trans
        (GroupRing.range_amplitude R t₀ t₁ φ.toMonoidHom hg).symm
  stateMap_τ W _ _ _ t₀ t₁ m P g hg :=
    (GroupRing.amplitude_comp_toSpanSingleton R t₀ t₁ φ.toMonoidHom hg).symm
  stateMap_empty M _ t hM v := congrArg₂ (fun (r : R) w => r • w) (one_smul Rˣ (v : R)).symm
    (congrArg (PiTensorProduct.tprod R) (funext fun e => hM.elim (map 1 e 0)))
  stateMap_tensor {_ _ _ _ _ _ D _ _ _} hD := by
    refine (latticeSplit_comp_toSpanSingleton (K := R) hD φ.toMonoidHom
      fun α => GroupRing.of R α).trans (congrArg (_ ∘ₗ ·) (LinearMap.ext_ring ?_))
    exact congrArg (TensorProduct.lid R R).symm ((congrArg (· • (1 : R)) inv_one).trans
      (one_smul Rˣ (1 : R))).symm

end GroupRing

end LatticeTheorySanity

end
