/-
The unipotent radical of the Borel subgroup of a base.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Criterion
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.UnipotentPart
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RhoPositive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.UnipotentFiltration

/-!
# The unipotent radical of the Borel subgroup of a base

For a root decomposition and a base the positive root lines generate the unipotent radical of the
Borel subgroup: they raise the level `μ ↦ ⟨μ, 2ρ̌⟩` of weights, so the subgroup has unipotent
points; the Borel subgroup normalises it; and a torus vector that acts nilpotently is zero, so a
subgroup of the Borel subgroup with unipotent points has its Lie algebra among these lines.

## Main results

* `HopfAlgebra.conjugate_mem_generatedIdeal`: normalised generated subgroups are normal.
* `HopfAlgebra.RootDecomposition.mem_rootSpan_iff_forall_radicalIdeal`: the Lie algebra of the
  radical.
* `HopfAlgebra.RootDecomposition.isUnipotentRadical`: the radical.
-/

noncomputable section

open Coalgebra RootPairing Set WithConv TensorProduct

universe u v

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

omit [CharZero k] in
/-- If the rational points of a reduced subgroup keep a subspace of the Lie algebra, then its
points in every algebra normalise the subgroup that the subspace generates. -/
theorem conjugate_mem_generatedIdeal {J : Ideal H} [IsReduced (H ⧸ J)]
    {s : Submodule k (PointDerivation k H)}
    (hs : ∀ g : H →ₐ[k] k, (∀ a ∈ J, g a = 0) → ∀ ξ ∈ s, PointDerivation.adjoint g ξ ∈ s)
    (R : Type u) [CommRing R] [Algebra k R] (g h : (WithConv (H →ₐ[k] R))ˣ)
    (hg : ∀ a ∈ J, g.val.ofConv a = 0) (hh : ∀ a ∈ generatedIdeal s, h.val.ofConv a = 0)
    {a : H} (ha : a ∈ generatedIdeal s) : (g * h * g⁻¹).val.ofConv a = 0 := by
  classical
  let N := (generatedIdeal s).restrictScalars k
  let B := Module.Basis.ofVectorSpace k (H ⧸ N)
  let z : (H ⧸ N) ⊗[k] H := N.mkQ.rTensor H (conjugationCoaction k H a)
  let c := TensorProduct.equivFinsuppOfBasisLeft B z
  have hcoord : ∀ i, c i ∈ J := fun i ↦ by
    refine RightComodule.mem_of_forall_algHom_apply_eq_zero (k := k) fun p hp ↦ ?_
    have key : ∀ x : (H ⧸ N) ⊗[k] H, p (TensorProduct.equivFinsuppOfBasisLeft B x i) =
        B.repr (TensorProduct.rid k _ (p.toLinearMap.lTensor _ x)) i := fun x ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul q b =>
        rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
        simp [Finsupp.mapRange_apply, mul_comm]
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    rw [key, RightComodule.rid_lTensor_rTensor, rid_lTensor_conjugationCoaction,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2
        (pointConjugation_mem_generatedIdeal s p (hs p hp) ha), map_zero, Finsupp.zero_apply]
  let E : H ⊗[k] H →ₐ[k] R :=
    Algebra.TensorProduct.lift h.val.ofConv g.val.ofConv fun _ _ ↦ Commute.all _ _
  have hfact : ∀ x : H ⊗[k] H, E x = LinearMap.mul' k R (TensorProduct.map
      (N.liftQ h.val.ofConv.toLinearMap fun b hb ↦ hh b hb) g.val.ofConv.toLinearMap
      (N.mkQ.rTensor H x)) := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b d => simp [E]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hzero : E (conjugationCoaction k H a) = 0 := by
    rw [hfact]
    change LinearMap.mul' k R (TensorProduct.map _ _ z) = 0
    rw [← (TensorProduct.equivFinsuppOfBasisLeft B).symm_apply_apply z,
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, hg _ (hcoord i),
      mul_zero]
  have hconj := congrArg (fun x : Points k H R ↦ x.val.ofConv a)
    (comp_conjugationAlgHom (k := k) (H := H) E)
  have hL : Points.ofAlgHom k H (E.comp Algebra.TensorProduct.includeLeft) = h :=
    Points.val_injective (by rw [Points.val_ofAlgHom]; exact AlgHom.ext fun b ↦ by simp [E])
  have hR : Points.ofAlgHom k H (E.comp Algebra.TensorProduct.includeRight) = g :=
    Points.val_injective (by rw [Points.val_ofAlgHom]; exact AlgHom.ext fun b ↦ by simp [E])
  simp only [hL, hR, Points.val_ofAlgHom, conjugationAlgHom_eq_conjugationCoaction] at hconj
  rw [← hconj]
  exact hzero

namespace RootDecomposition

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
  (F : RootDecomposition φ R) (b : R.Base)

/-- The ideal of the subgroup of the positive root lines. -/
abbrev radicalIdeal : Ideal H :=
  generatedIdeal (F.rootSpan {i | b.IsPos i})

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Free ℤ X] in
/-- The level of a weight: its pairing with the sum of the positive coroots. -/
def level (μ : X) : ℤ :=
  R.toLinearMap μ (∑ᶠ (i) (_ : b.IsPos i), R.coroot i)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The positive root vectors raise the level. -/
theorem lieAction_mem_weightLevel {u : PointDerivation k H}
    (hu : u ∈ F.rootSpan {i | b.IsPos i}) (M : FDComod k H) (n : ℤ) {v : M}
    (hv : v ∈ FDComod.weightLevel φ (level b) M n) :
    M.lieAction u v ∈ FDComod.weightLevel φ (level b) M (n + 1) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine FDComod.lieAction_mem_weightLevel φ (level b) M (α := R.root i) (fun μ ↦ ?_)
      (fun l ↦ F.lie_torus l i) hv
    have h : level b (R.root i) = 2 * b.height i := b.toLinearMap_root_sum_posCoroot i
    have hpos : 0 < b.height i := hi
    simp only [level] at h ⊢
    rw [map_add, LinearMap.add_apply, h]
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ hx

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A linear form on the subgroup of the positive root lines raises the level, up to its value at
`1`. -/
theorem act_sub_smul_mem_weightLevel (ψ : H →ₗ[k] k) (hψ : ∀ a ∈ F.radicalIdeal b, ψ a = 0)
    (M : FDComod k H) (n : ℤ) {v : M} (hv : v ∈ FDComod.weightLevel φ (level b) M n) :
    FDComod.act ψ M v - ψ 1 • v ∈ FDComod.weightLevel φ (level b) M (n + 1) :=
  FDComod.act_sub_smul_mem_of_generatedIdeal
    (FDComod.weightLevel_antitone φ (level b) M (by omega))
    (fun _ hξ _ hw ↦ F.lieAction_mem_weightLevel b hξ M n hw) ψ hψ hv

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The points of the subgroup of the positive root lines are unipotent. -/
theorem isUnipotentPoint_of_radicalIdeal (g : H →ₐ[k] k)
    (hg : ∀ a ∈ F.radicalIdeal b, g a = 0) : IsUnipotentPoint k g :=
  isUnipotentPoint_of_forall_isNilpotent g fun M ↦
    FDComod.isNilpotent_of_forall_weightLevel φ (level b) M fun n v hv ↦ by
      have h := F.act_sub_smul_mem_weightLevel b g.toLinearMap hg M n hv
      rw [AlgHom.toLinearMap_apply, map_one, one_smul] at h
      exact h

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A vector of the Borel subalgebra that acts nilpotently on every representation is a
combination of positive root vectors. -/
theorem mem_rootSpan_of_isNilpotent {η : PointDerivation k H} (hη : η ∈ F.borelSubalgebra b)
    (hnil : ∀ M : FDComod k H, IsNilpotent (M.lieAction η)) :
    η ∈ F.rootSpan {i | b.IsPos i} := by
  have hη' : η ∈ LinearMap.range (torusLieHom φ) ⊔ F.rootSpan {i | b.IsPos i} := hη
  obtain ⟨_, ⟨l, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hη'
  rw [torusLieHom_apply, torusLie_eq_zero_of_isNilpotent (level b)
    (fun M n v hv ↦ F.lieAction_mem_weightLevel b hu M n hv) hnil, zero_add]
  exact hu

omit [IsAlgClosed k] in
/-- The Lie algebra of the subgroup of the positive root lines. -/
theorem mem_rootSpan_iff_forall_radicalIdeal {η : PointDerivation k H} :
    η ∈ F.rootSpan {i | b.IsPos i} ↔
      ∀ a ∈ F.radicalIdeal b, PointDerivation.toForm k H η a = 0 := by
  refine ⟨fun h a ha ↦ toForm_eq_zero_of_mem_generatedIdeal _ ha h, fun h ↦
    F.mem_rootSpan_of_isNilpotent b ((F.mem_borelSubalgebra_iff_forall_borelIdeal b).2 fun a ha ↦
      h a (generatedIdeal_anti le_sup_right ha)) fun M ↦
      FDComod.isNilpotent_of_forall_weightLevel φ (level b) M fun n v hv ↦ ?_⟩
  have h' := F.act_sub_smul_mem_weightLevel b (PointDerivation.toForm k H η) h M n hv
  rwa [PointDerivation.toForm_one, zero_smul, sub_zero] at h'

omit [IsAlgClosed k] in
/-- The Borel subgroup normalises the subgroup of the positive root lines. -/
theorem adjoint_mem_rootSpan {g : H →ₐ[k] k} (hg : ∀ a ∈ F.borelIdeal b, g a = 0)
    {ξ : PointDerivation k H} (hξ : ξ ∈ F.rootSpan {i | b.IsPos i}) :
    PointDerivation.adjoint g ξ ∈ F.rootSpan {i | b.IsPos i} := by
  have hset : {i | b.IsPos i} = {i | ((1 : ℕ) : ℤ) ≤ b.height i} := by
    ext i; simp only [Set.mem_ofPred_eq, Base.isPos_iff]; omega
  refine adjoint_mem_of_generatedIdeal (fun x hx y hy ↦ ?_) g hg hξ
  have := F.lie_mem_heightSpan_one b hx (y := y) (Submodule.mem_sup_right hy)
  rwa [hset]

/-- The positive root lines generate the unipotent radical of the Borel subgroup. -/
theorem isUnipotentRadical :
    IsLeast {I : Ideal H | F.borelIdeal b ≤ I ∧
      IsOppositeBorelPair.IsSmoothConnected k I ∧
      (∀ (S : Type u) [CommRing S] [Algebra k S] (g h : (WithConv (H →ₐ[k] S))ˣ),
        (∀ a ∈ F.borelIdeal b, g.val.ofConv a = 0) → (∀ a ∈ I, h.val.ofConv a = 0) →
          ∀ a ∈ I, (g * h * g⁻¹).val.ofConv a = 0) ∧
      ∀ h : H →ₐ[k] k, (∀ a ∈ I, h a = 0) → IsUnipotentPoint k h}
      (F.radicalIdeal b) := by
  have hFT : ∀ J : Ideal H, Algebra.FiniteType k (H ⧸ J) := fun J ↦
    .of_surjective (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ_surjective k J)
  refine ⟨⟨generatedIdeal_anti le_sup_right, isSmoothConnected_generatedIdeal _, ?_,
    F.isUnipotentPoint_of_radicalIdeal b⟩, ?_⟩
  · intro S _ _ g h hg hh a ha
    have hB := isSmoothConnected_generatedIdeal (F.borelSubalgebra b).toSubmodule
    have := hB.1
    have := hFT (F.borelIdeal b)
    have := hB.2.1
    have : IsReduced (H ⧸ F.borelIdeal b) := HopfPoint.isReduced_of_formallySmooth (K := k)
    exact conjugate_mem_generatedIdeal (fun p hp _ hξ ↦ F.adjoint_mem_rootSpan b hp hξ)
      S g h hg hh ha
  · rintro I ⟨hle, hsm, -, huni⟩
    have := hsm.1
    have := hFT I
    have := hsm.2.1
    have : IsReduced (H ⧸ I) := HopfPoint.isReduced_of_formallySmooth (K := k)
    have : Subsingleton (H ⧸ (⊤ : Ideal H)) := Ideal.Quotient.subsingleton_iff.2 rfl
    refine generatedIdeal_le_of_idealLie_le hsm fun η hη ↦ F.mem_rootSpan_of_isNilpotent b
      ((F.mem_borelSubalgebra_iff_forall_borelIdeal b).2 fun a ha ↦ hη a (hle ha)) fun M ↦ ?_
    obtain ⟨n, W, hW0, hWn, -, -, hW⟩ :=
      M.toRightComodule.exists_invariantFiltration (I := I) (J := ⊤) huni
        (fun a ha ↦ hsm.1.counit_eq_zero ha)
        (fun g h hg hh a ha ↦ by
          change (toConv (g * h).ofConv.toLinearMap).ofConv a = 0
          rw [AlgHom.toLinearMap_convMul]
          exact convMul_apply_eq_zero_of_mem (J := I) hg hh ha)
        fun g h hg _ ↦ absurd (hg 1 Submodule.mem_top) (by simp)
    have hstep : ∀ i, ∀ v ∈ W (i + 1), M.lieAction η v ∈ W i := fun i v hv ↦ by
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      intro l hl
      have h := hη _ (hW i v hv l ((Submodule.mem_dualAnnihilator l).1 hl))
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one,
        smul_zero, sub_zero] at h
      rw [FDComod.lieAction_apply, FDComod.apply_act]
      exact h
    have key : ∀ j i, ∀ v ∈ W (i + j), ((M.lieAction η) ^ j) v ∈ W i := by
      intro j
      induction j with
      | zero => intro i v hv; simpa using hv
      | succ j ih =>
        intro i v hv
        rw [pow_succ, Module.End.mul_apply]
        exact ih i _ (hstep _ v hv)
    exact ⟨n, LinearMap.ext fun v ↦ by
      simpa [hW0] using key n 0 v (by rw [zero_add, hWn]; exact Submodule.mem_top)⟩

end RootDecomposition

end HopfAlgebra
