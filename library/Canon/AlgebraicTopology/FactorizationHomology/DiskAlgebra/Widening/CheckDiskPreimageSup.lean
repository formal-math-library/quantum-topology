import Canon.AlgebraicTopology.FactorizationHomology.DiskAlgebra

noncomputable section

namespace DiskPreimageSup

open CategoryTheory TopologicalSpace Topology

variable {n k : ℕ} [NeZero k] {M : TopMfld n} {N : TopMfldBd k}

/-- If the disk opens `W`, `U`, `V` of `N` satisfy `W = U ⊔ V` with `U`, `V` disjoint, then for
any continuous `f : M → N` the preimage `f⁻¹W` is the union of the disjoint opens `f⁻¹U`, `f⁻¹V`. -/
theorem diskPreimage_obj_eq_sup (f : C(M, N)) (U V W : N.IsDiskOpen.FullSubcategory)
    (hW : W.obj = U.obj ⊔ V.obj) (hUV : Disjoint U.obj V.obj) :
    (TopMfld.diskPreimage f).obj W =
        (TopMfld.diskPreimage f).obj U ⊔ (TopMfld.diskPreimage f).obj V ∧
      Disjoint ((TopMfld.diskPreimage f).obj U) ((TopMfld.diskPreimage f).obj V) := by
  refine ⟨?_, ?_⟩
  · ext x
    change f x ∈ W.obj ↔ f x ∈ U.obj ∨ f x ∈ V.obj
    rw [hW]
    rfl
  · rw [disjoint_iff]
    ext x
    change f x ∈ U.obj ∧ f x ∈ V.obj ↔ x ∈ (⊥ : Opens M)
    have h := disjoint_iff.1 hUV
    constructor
    · rintro ⟨hu, hv⟩
      have : f x ∈ (U.obj ⊓ V.obj : Opens N) := ⟨hu, hv⟩
      rw [h] at this
      exact this.elim
    · intro hx
      exact hx.elim

/-- The union of two disjoint disk opens of `N` is a disk open. -/
theorem isDiskOpen_sup {U V : Opens N} (hU : N.IsDiskOpen U) (hV : N.IsDiskOpen V)
    (hUV : Disjoint U V) : N.IsDiskOpen (U ⊔ V) := by
  obtain ⟨a, b, ⟨e⟩⟩ := hU
  obtain ⟨a', b', ⟨e'⟩⟩ := hV
  have hinj : Function.Injective (Sum.elim (Subtype.val : U → N) (Subtype.val : V → N)) :=
    Subtype.val_injective.sumElim Subtype.val_injective fun x y h ↦ by
      have hx : (x : N) ∈ (U ⊓ V : Opens N) := ⟨x.2, h ▸ y.2⟩
      rw [disjoint_iff.1 hUV] at hx
      exact hx.elim
  have hemb : IsOpenEmbedding (Sum.elim (Subtype.val : U → N) (Subtype.val : V → N)) :=
    U.2.isOpenEmbedding_subtypeVal.sumElim V.2.isOpenEmbedding_subtypeVal hinj
  have hrange : Set.range (Sum.elim (Subtype.val : U → N) (Subtype.val : V → N)) =
      ((U ⊔ V : Opens N) : Set N) := by
    simp [Set.Sum.elim_range]
  let eUV : (U ⊔ V : Opens N) ≃ₜ U ⊕ V :=
    (hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm
  let fin (p q : ℕ) : Fin p ⊕ Fin q ≃ₜ Fin (p + q) :=
    { toEquiv := finSumFinEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact ⟨a + a', b + b', ⟨eUV.trans <| (e.sumCongr e').trans <|
    (Homeomorph.sumSumSumComm _ _ _ _).trans <| Homeomorph.sumCongr
      (Homeomorph.sumProdDistrib.symm.trans ((fin a a').prodCongr (Homeomorph.refl _)))
      (Homeomorph.sumProdDistrib.symm.trans ((fin b b').prodCongr (Homeomorph.refl _)))⟩⟩

/-- For a continuous `f : M → N` and disjoint disk opens `U`, `V` of `N`, the union `U ⊔ V` is a
disk open, and `f⁻¹(U ⊔ V) = f⁻¹U ⊔ f⁻¹V` with `f⁻¹U`, `f⁻¹V` disjoint. -/
theorem diskPreimage_obj_sup (f : C(M, N)) (U V : N.IsDiskOpen.FullSubcategory)
    (hUV : Disjoint U.obj V.obj) :
    ∃ hW : N.IsDiskOpen (U.obj ⊔ V.obj),
      (TopMfld.diskPreimage f).obj ⟨U.obj ⊔ V.obj, hW⟩ =
          (TopMfld.diskPreimage f).obj U ⊔ (TopMfld.diskPreimage f).obj V ∧
        Disjoint ((TopMfld.diskPreimage f).obj U) ((TopMfld.diskPreimage f).obj V) :=
  ⟨isDiskOpen_sup U.property V.property hUV,
    diskPreimage_obj_eq_sup f U V ⟨_, isDiskOpen_sup U.property V.property hUV⟩ rfl hUV⟩

end DiskPreimageSup
