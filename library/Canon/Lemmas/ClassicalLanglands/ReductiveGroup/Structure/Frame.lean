/-
Triangular frames from root decompositions.
-/
import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Generators

/-!
# Triangular frames from root decompositions

A root decomposition determines the weight spaces of the torus in the Lie algebra: the Lie
algebra of the torus, lines for the roots and nothing else. For a base, non-zero vectors in the
lines of the simple roots extend to a triangular frame, and with the torus they generate the
positive root lines. In particular a pinning has a frame.

## Main results

* `HopfAlgebra.RootDecomposition.exists_triangularFrame`: the frame and its Borel subalgebra.
* `HopfAlgebra.Pinning.exists_triangularFrame`: the frame of a pinning.
-/

noncomputable section

open RootPairing Set

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

namespace RootDecomposition

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {ι : Type v} {Y : Type u} [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

/-- A root vector is a weight vector of its root. -/
theorem rootVec_mem_weightSpace (i : ι) :
    F.rootVec i ∈ FDComod.weightSpace φ (adjointComodule k H) (R.root i) :=
  mem_weightSpace_adjointComodule_iff.2 fun l => F.lie_torus l i

/-- A vector of the torus has weight zero. -/
theorem torusLieHom_mem_weightSpace (l : X →+ k) :
    torusLieHom φ l ∈ FDComod.weightSpace φ (adjointComodule k H) 0 :=
  mem_weightSpace_adjointComodule_iff.2 fun m => by
    rw [torusLieHom_apply, lie_torusLie_torusLie, map_zero, zero_smul]

include F in
/-- A weight space is spanned by the generators of that weight. -/
theorem weightSpace_le (μ : X) : FDComod.weightSpace φ (adjointComodule k H) μ ≤
    Submodule.span k ({x | μ = 0 ∧ x ∈ LinearMap.range (torusLieHom φ)} ∪
      F.rootVec '' {i | R.root i = μ}) := by
  classical
  intro x hx
  change PointDerivation k H at x
  let p : PointDerivation k H →ₗ[k] PointDerivation k H :=
    FDComod.act (FDComod.weightFunctional φ μ) (adjointComodule k H)
  have hp : p x = x := by
    exact (FDComod.act_weightFunctional_eq φ _ hx μ).trans (if_pos rfl)
  rw [← hp]
  have htop : x ∈ LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (range F.rootVec) :=
    F.span_eq_top ▸ Submodule.mem_top
  have key : LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (range F.rootVec) ≤
      (Submodule.span k ({x | μ = 0 ∧ x ∈ LinearMap.range (torusLieHom φ)} ∪
        F.rootVec '' {i | R.root i = μ})).comap p := by
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨l, rfl⟩
      have hl := FDComod.act_weightFunctional_eq φ _ (torusLieHom_mem_weightSpace (φ := φ) l) μ
      by_cases h : (0 : X) = μ
      · rw [Submodule.mem_comap, show p (torusLieHom φ l) = torusLieHom φ l from
          hl.trans (if_pos h)]
        exact Submodule.subset_span (.inl ⟨h.symm, l, rfl⟩)
      · rw [Submodule.mem_comap, show p (torusLieHom φ l) = 0 from hl.trans (if_neg h)]
        exact zero_mem _
    · rintro _ ⟨i, rfl⟩
      have hi := FDComod.act_weightFunctional_eq φ _ (F.rootVec_mem_weightSpace i) μ
      by_cases h : R.root i = μ
      · rw [SetLike.mem_coe, Submodule.mem_comap, show p (F.rootVec i) = F.rootVec i from
          hi.trans (if_pos h)]
        exact Submodule.subset_span (.inr ⟨i, h, rfl⟩)
      · rw [SetLike.mem_coe, Submodule.mem_comap, show p (F.rootVec i) = 0 from
          hi.trans (if_neg h)]
        exact zero_mem _
  exact key htop

include F in
/-- The weight space zero is the Lie algebra of the torus. -/
theorem weightSpace_zero :
    FDComod.weightSpace φ (adjointComodule k H) 0 = LinearMap.range (torusLieHom φ) := by
  refine le_antisymm ((F.weightSpace_le 0).trans (Submodule.span_le.2 ?_)) ?_
  · rintro x (⟨-, hx⟩ | ⟨i, hi, rfl⟩)
    exacts [hx, absurd hi (R.ne_zero i)]
  · rintro _ ⟨l, rfl⟩
    exact torusLieHom_mem_weightSpace l

include F in
/-- The weight space of a root is the line of its vector. -/
theorem weightSpace_root (i : ι) :
    FDComod.weightSpace φ (adjointComodule k H) (R.root i) = Submodule.span k {F.rootVec i} := by
  refine le_antisymm ((F.weightSpace_le _).trans (Submodule.span_le.2 ?_))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (F.rootVec_mem_weightSpace i))
  rintro x (⟨h0, -⟩ | ⟨j, hj, rfl⟩)
  · exact absurd h0 (R.ne_zero i)
  · exact Submodule.subset_span (congrArg F.rootVec (R.root.injective hj))

include F in
/-- The other weight spaces are zero. -/
theorem weightSpace_eq_bot {μ : X} (h0 : μ ≠ 0) (hμ : μ ∉ range R.root) :
    FDComod.weightSpace φ (adjointComodule k H) μ = ⊥ := by
  refine eq_bot_iff.2 ((F.weightSpace_le μ).trans (Submodule.span_le.2 ?_))
  rintro x (⟨h, -⟩ | ⟨j, hj, rfl⟩)
  exacts [absurd h h0, absurd ⟨j, hj⟩ hμ]

/-- Brackets add weights. -/
theorem lie_mem_weightSpace {μ ν : X} {x y : PointDerivation k H}
    (hx : x ∈ FDComod.weightSpace φ (adjointComodule k H) μ)
    (hy : y ∈ FDComod.weightSpace φ (adjointComodule k H) ν) :
    ⁅x, y⁆ ∈ FDComod.weightSpace φ (adjointComodule k H) (μ + ν) :=
  mem_weightSpace_adjointComodule_iff.2 fun l => by
    rw [leibniz_lie, mem_weightSpace_adjointComodule_iff.1 hx l,
      mem_weightSpace_adjointComodule_iff.1 hy l, smul_lie, lie_smul, map_add, add_smul]

variable [Finite ι] [R.IsReduced]

/-- Non-zero vectors in the lines of the simple roots extend to a triangular frame, and generate
with the torus the torus and the lines of the positive roots. -/
theorem exists_triangularFrame (b : R.Base) (v : b.support → PointDerivation k H)
    (hv : ∀ i : b.support, ∀ l : X →+ k, ⁅torusLie φ l, v i⁆ = l (R.root i) • v i)
    (hv0 : ∀ i, v i ≠ 0) :
    ∃ T : TriangularFrame φ b, T.e = v ∧
      (LieSubalgebra.lieSpan k (PointDerivation k H)
        (range (torusLie φ) ∪ range T.e)).toSubmodule =
        LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (F.rootVec '' {i | b.IsPos i}) := by
  classical
  let wt : X → Submodule k (PointDerivation k H) := FDComod.weightSpace φ (adjointComodule k H)
  have hvmem : ∀ i : b.support, v i ∈ wt (R.root i) := fun i =>
    mem_weightSpace_adjointComodule_iff.2 (hv i)
  have hex : ∀ i : b.support, ∃ c : k, c • F.rootVec i = v i := fun i =>
    Submodule.mem_span_singleton.1 ((F.weightSpace_root i).le (hvmem i))
  choose c hc using hex
  have hc0 : ∀ i, c i ≠ 0 := fun i h => hv0 i (by rw [← hc i, h, zero_smul])
  let w : b.support → PointDerivation k H := fun i =>
    (c i)⁻¹ • F.rootVec (R.reflectionPerm i i)
  have hneg : ∀ i, R.root (R.reflectionPerm i i) = -R.root i := fun i => by
    rw [root_reflectionPerm, reflection_apply_self]
  have hwmem : ∀ i : b.support, w i ∈ wt (-R.root i) := fun i =>
    (wt (-R.root i)).smul_mem _ (hneg i ▸ F.rootVec_mem_weightSpace _)
  have hwline : ∀ i : b.support, wt (-R.root i) ≤ Submodule.span k {w i} := fun i => by
    rw [← hneg]
    refine (F.weightSpace_root _).le.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    refine Submodule.mem_span_singleton.2 ⟨c i, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (hc0 i), one_smul]
  have hsupp : ∀ μ, μ ≠ 0 → μ ∉ range R.root → wt μ = ⊥ := fun μ => F.weightSpace_eq_bot
  have hvw : ∀ i j, ⁅v i, w j⁆ = if i = j then torusLie φ (corootMap k R i) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, ← hc i, smul_lie, lie_smul, smul_smul, mul_inv_cancel₀ (hc0 i), one_smul,
        F.lie_neg]
    · have h : ⁅v i, w j⁆ ∈ wt (R.root i - R.root j) := by
        rw [sub_eq_add_neg]
        exact lie_mem_weightSpace (hvmem i) (hwmem j)
      rw [hsupp _ (sub_ne_zero.2 fun h' => hij (Subtype.ext (R.root.injective h')))
        (b.sub_notMem_range_root i.2 j.2), Submodule.mem_bot] at h
      rw [if_neg hij, h]
  let ρ : Base.WeightRep k b (PointDerivation k H) :=
    { wt := wt
      e := fun i => LieAlgebra.ad k _ (v i)
      f := fun i => LieAlgebra.ad k _ (w i)
      iSupIndep_wt := FDComod.iSupIndep_weightSpace φ (adjointComodule k H)
      iSup_wt := FDComod.iSup_weightSpace φ (adjointComodule k H)
      e_mem := fun i μ x hx => by
        rw [LieAlgebra.ad_apply, add_comm]
        exact lie_mem_weightSpace (hvmem i) hx
      f_mem := fun i μ x hx => by
        rw [LieAlgebra.ad_apply, sub_eq_neg_add]
        exact lie_mem_weightSpace (hwmem i) hx
      comm := fun i j μ x hx => by
        simp only [LieAlgebra.ad_apply]
        rw [← lie_lie, hvw]
        split_ifs
        · rw [mem_weightSpace_adjointComodule_iff.1 hx, corootMap_apply]
        · rw [zero_lie] }
  have hline : ∀ j, ∀ x ∈ ρ.wt (R.root j), x ≠ 0 →
      ρ.wt (R.root j) ≤ Submodule.span k {x} := fun j x hx hx0 => by
    show wt (R.root j) ≤ _
    obtain ⟨a, ha⟩ : ∃ a : k, a • F.rootVec j = x :=
      Submodule.mem_span_singleton.1 ((F.weightSpace_root j).le hx)
    refine (F.weightSpace_root j).le.trans ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.mem_span_singleton.2 ⟨a⁻¹, ?_⟩))
    rw [← ha, smul_smul, inv_mul_cancel₀ fun h => hx0 (by rw [← ha, h, zero_smul]), one_smul]
  have hsimple : ∀ i : b.support, ρ.wt (R.root i) ≤ Submodule.span k {v i} := fun i =>
    hline i _ (hvmem i) (hv0 i)
  have h0 : (ρ.wt 0 : Set (PointDerivation k H)) = range (torusLie φ) := by
    show (wt 0 : Set (PointDerivation k H)) = _
    rw [show wt 0 = _ from F.weightSpace_zero]
    rfl
  have htop := ρ.lieSpan_eq_top (v := v) (w := w) (fun _ _ => rfl) (fun _ _ => rfl) hline hsimple
    hwline hsupp
  rw [h0] at htop
  refine ⟨{ e := v, f := w, surjective := F.surjective, lie_torus_e := fun l i => hv i l,
            lie_torus_f := fun l i => ?_, lie_e_f := hvw, lieSpan_eq_top := htop }, rfl, ?_⟩
  · rw [mem_weightSpace_adjointComodule_iff.1 (hwmem i) l, map_neg]
  · have h := ρ.lieSpan_eq_wt_zero_sup_pos (v := v) (fun _ _ => rfl) hline hsimple hvmem
      (fun _ _ _ hx _ hy => lie_mem_weightSpace hx hy) hsupp
    rw [h0] at h
    rw [h]
    refine congrArg₂ (· ⊔ ·) F.weightSpace_zero ?_
    rw [Submodule.span_eq_iSup_of_singleton_spans]
    exact le_antisymm
      (iSup₂_le fun j hj => (F.weightSpace_root j).le.trans
        (le_iSup₂_of_le (F.rootVec j) ⟨j, hj, rfl⟩ le_rfl))
      (iSup₂_le fun x ⟨j, hj, hx⟩ => hx ▸ (F.weightSpace_root j).ge.trans
        (le_iSup₂_of_le j hj le_rfl))

end RootDecomposition

namespace Pinning

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} [R.IsReduced]

/-- A pinning has a triangular frame with its vectors. -/
theorem exists_triangularFrame (P : Pinning k H X) {b : R.Base}
    (F : RootDecomposition P.torus R) (hb : P.HasBasedRootDatum R b) :
    ∃ T : TriangularFrame P.torus b, (T.e = fun i : b.support => P.rootVector (R.root i)) ∧
      (LieSubalgebra.lieSpan k (PointDerivation k H)
        (range (torusLie P.torus) ∪ range T.e)).toSubmodule =
        LinearMap.range (torusLieHom P.torus) ⊔ Submodule.span k (F.rootVec '' {i | b.IsPos i}) :=
  F.exists_triangularFrame b _
    (fun _ l => (P.toBorelTorus.mem_weightSpace_iff_forall_lie).1 (P.rootVector_mem _) l)
    fun i => (P.rootVector_ne_zero_iff _).2 (hb.image_support ▸ mem_image_of_mem R.root i.2)

end Pinning

end HopfAlgebra
