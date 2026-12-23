/-
The two-handle formula for gl_N foam homology from its inputs.
-/
import Canon.Lasagna.Cable.Proofs.HandleMapsExist
import Canon.Lasagna.CabledHomology.Proofs.Summands
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DottedAnnuli
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.ModelCut
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Invariant
import Canon.Models.FurtherNotions.FoamAlgebra.NeckCutting
import Canon.Models.FurtherNotions.ParallelBraids
import Canon.FurtherNotions.BraidMap
import Canon.FurtherNotions.CableClass

/-!
# The two-handle formula for `gl_N` from its inputs

Foam homology over `ℂ` cuts necks, so turned products of parallels act as the identity and the
general two-handle formula gives both descriptions of the skein lasagna module of a 2-handlebody by
colimits of cables.  The inputs are the algebra and the symmetric-group factorisation.

## Main results

* `Lasagna.skeinModule_classPiece_cabledHomology_of`: the summands.
* `Lasagna.skeinModule_equiv_cabledHomology_of`: the whole module.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology FurtherNotions

noncomputable section

namespace Lasagna

/-- An injective linear map of a direct sum that carries the summands into independent submodules
carries into each of these the summand alone. -/
theorem mem_iff_mem_range_lof {R ι Z : Type*} [CommRing R] [DecidableEq ι] [AddCommGroup Z]
    [Module R Z] {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    {φ : (⨁ i, X i) →ₗ[R] Z} (hφ : Function.Injective φ) {G : ι → Submodule R Z}
    (hG : iSupIndep G) (h : ∀ i x, φ (DirectSum.lof R ι X i x) ∈ G i) {i : ι} {y : ⨁ i, X i} :
    φ y ∈ G i ↔ y ∈ LinearMap.range (DirectSum.lof R ι X i) := by
  classical
  refine ⟨fun hy => ⟨y i, ?_⟩, ?_⟩
  · refine (sub_eq_zero.1 (hφ ((Submodule.disjoint_def.1 (hG i) _ ?_ ?_).trans
      (map_zero φ).symm))).symm
    · exact map_sub φ y _ ▸ (G i).sub_mem hy (h i _)
    · rw [← DirectSum.sum_support_of (y - DirectSum.lof R ι X i (y i)), map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      obtain rfl | hj := eq_or_ne j i
      · rw [DirectSum.sub_apply, DirectSum.lof_apply, sub_self, map_zero, map_zero]
        exact Submodule.zero_mem _
      · exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (h j _))
  · rintro ⟨x, rfl⟩
    exact h i x

/-- The classes of fillings split the skein lasagna module with empty boundary link of every
oriented 4-manifold. -/
theorem iSupIndep_and_iSup_classPiece {N : ℕ} (A : Theory.{0} ℂ N) {V : Type} [TopologicalSpace V]
    [T2Space V] [ChartedSpace (EuclideanHalfSpace 4) V] [IsManifold (𝓡∂ 4) ∞ V]
    (o : Manifold.Orientation (𝓡∂ 4) V) :
    iSupIndep (SkeinModule.classPiece o A) ∧ ⨆ α, SkeinModule.classPiece o A α = ⊤ :=
  ⟨SkeinModule.iSupIndep_classPiece, eq_top_iff.2 <| SkeinModule.span_range_mk.symm.trans_le
    (Submodule.span_le.2 <| Set.range_subset_iff.2 fun F =>
      have ⟨x, hx⟩ := F.filling.exists_hasClass
      Submodule.mem_iSup_of_mem x (Submodule.subset_span ⟨F, hx, rfl⟩))⟩

/-- The braid cobordisms and dotted annuli of all cables exist, so an algebra whose braids act
through the symmetric groups has the maps of the colimit of the cables. -/
theorem cableCobordisms {N m : ℕ} (hN : 0 < N)
    (K : {A : Theory.{0} ℂ N // FoamCat.IsFoamKhRAlgebra A})
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (h : K.1.FactorsThroughSymmetricGroups T k) :
    (∀ σ : ∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i)),
          ∃ b : CableBraid k, ∀ i, b.perm i = σ i) ∧
      (∃! ρ, IsParallelAction K T k ρ ∧ ∀ b : CableBraid k, IsBraidMap K T b (ρ b.perm)) ∧
      ∀ i, ∃ E x, K.1.IsDot x ∧ Diagram.IsDottedAnnulus T (k := k) i E := by
  refine ⟨fun σ => (exists_cableBraid_perm σ).imp fun _ h i => congrFun h i, ?_, fun i => ?_⟩
  · obtain ⟨ρ, hρ⟩ := h
    have h1 : IsParallelAction K T k ρ := fun σ => ⟨exists_keepsSides_perm σ, fun b _ hb =>
      ⟨exists_diagram_isBraid T b, hb ▸ hρ b⟩⟩
    exact ⟨ρ, ⟨h1, fun b => ⟨exists_diagram_isBraid T b, hρ b⟩⟩,
      fun _ h2 => (existsUnique_isParallelAction ⟨ρ, hρ⟩).unique h2.1 h1⟩
  · obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k i
    obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isFoamKhRAlgebra hN K.2
    exact ⟨E, x, hx, hE⟩

/-- The colimit of the cables is the cabled homology of the algebra, and a class of a cable has
corresponding classes in them. -/
theorem exists_cableColimit_equiv_mk {N m : ℕ}
    (K : {A : Theory.{0} ℂ N // FoamCat.IsFoamKhRAlgebra A})
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    {α : Fin m → ℤ} (h : ∀ c : Multiplicity α, K.1.FactorsThroughSymmetricGroups T c.1) :
    ∃ e : (⨁ p, cableColimit K T ∅ α p) ≃ₗ[ℂ] CabledHomology K.1 T α, ∀ k hJ hk d v,
      e (cableColimit.mk K T k hJ hk d v) =
        CabledHomology.mk k (fun i => hk i (Finset.notMem_empty i)) d v := by
  obtain ⟨f, hf, -⟩ := exists_colimit_equiv K.1 T h
  exact ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap (cableColimit.part K.1 T ∅ α))
    (isInternal_part K.1 T ∅ α)).trans f, fun k hJ hk d v =>
      (congrArg f (DirectSum.coeLinearMap_lof _ _ _)).trans (hf ⟨k, hJ, hk⟩ _ d v)⟩

/-- **The summands of `gl_N` as colimits of cables, from the inputs.** -/
theorem skeinModule_classPiece_cabledHomology_of {N : ℕ} (hN : 2 ≤ N)
    (algebra : ∃ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A)
    (factors : ∀ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A → ∀ {m : ℕ}
      {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) k,
      A.FactorsThroughSymmetricGroups T k) :
    (∃ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ (K : {A : Theory.{0} ℂ N // FoamCat.IsFoamKhRAlgebra A}) {m : ℕ}
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L),
      (∀ k, (∃! ρ, IsParallelAction K T k ρ) ∧
        ∀ i, ∃ E x, K.1.IsDot x ∧ Diagram.IsDottedAnnulus T (k := k) i E) ∧
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin m → ℂ × ℂ → W), IsHandleMaps o T g η) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W),
      IsHandleMaps o T g η →
      (iSupIndep (SkeinModule.classPiece o K.1) ∧ ⨆ α, SkeinModule.classPiece o K.1 α = ⊤) ∧
      ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
        IsHandleCoordinates o g η T κ ∧
        ∀ α : Fin m → ℤ, ∃ e : (⨁ p, cableColimit K T ∅ α p) ≃ₗ[ℂ]
            SkeinModule.classPiece o K.1 (κ.symm α),
          ∀ p y, (e y).1 ∈ SkeinModule.gradedPiece K.1 o (OrientedFramedLink.empty (𝓡∂ 4) W) p ↔
            y ∈ LinearMap.range (DirectSum.lof ℂ (ℤ × ℤ) (fun q => cableColimit K T ∅ α q) p) := by
  refine ⟨algebra, fun K {m} L T => ⟨fun k => ⟨existsUnique_isParallelAction (factors K.1 K.2 T k),
    (cableCobordisms (by omega) K (factors K.1 K.2 T k)).2.2⟩, exists_isHandleMaps T, ?_⟩⟩
  intro W _ _ _ _ o g η h
  have hc := FurtherNotions.FoamAlgebra.isNeckCutting (by omega) K.2
  obtain ⟨κ, hκ, Ψ, hr, hg, -⟩ := h.exists_isHandleCoordinates_equiv hc
    (TwistModel.twistInvariant_of_modelCut hc (TwistModel.modelCut K.1 hc))
  refine ⟨iSupIndep_and_iSup_classPiece K.1 o, κ, hκ, fun α => ?_⟩
  obtain ⟨e, he, -⟩ := exists_equiv_classPiece Ψ κ hr hg α
  obtain ⟨f, hf⟩ := exists_cableColimit_equiv (T := T) (α := α) K
    fun c => factors K.1 K.2 T c.1
  exact ⟨f.trans e, fun _ _ => mem_iff_mem_range_lof
    (φ := (SkeinModule.classPiece o K.1 (κ.symm α)).subtype ∘ₗ (f.trans e).toLinearMap)
    (Subtype.val_injective.comp (f.trans e).injective) SkeinModule.iSupIndep_gradedPiece
    fun p x => ((he p).le (Submodule.mem_map_of_mem (hf p x))).2⟩

/-- **The whole `gl_N` module as colimits of cables, from the inputs.** -/
theorem skeinModule_equiv_cabledHomology_of {N : ℕ} (hN : 2 ≤ N)
    (algebra : ∃ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A)
    (factors : ∀ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A → ∀ {m : ℕ}
      {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) k,
      A.FactorsThroughSymmetricGroups T k) :
    (∃ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ K : {A : Theory.{0} ℂ N // FoamCat.IsFoamKhRAlgebra A},
    (∀ (V : Type) [TopologicalSpace V] [T2Space V] [CompactSpace V]
      [ChartedSpace (EuclideanHalfSpace 4) V] [IsManifold (𝓡∂ 4) ∞ V]
      (o : Manifold.Orientation (𝓡∂ 4) V),
      iSupIndep (SkeinModule.classPiece o K.1) ∧ ⨆ α, SkeinModule.classPiece o K.1 α = ⊤) ∧
    ∀ {m : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L),
      (∀ k, (∀ σ : ∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i)),
          ∃ b : CableBraid k, ∀ i, b.perm i = σ i) ∧
        (∃! ρ, IsParallelAction K T k ρ ∧ ∀ b : CableBraid k, IsBraidMap K T b (ρ b.perm)) ∧
        ∀ i, ∃ (E : Diagram (fun b : Option Unit => b.elim (β := OrientedFramedLink (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) roundUnknot fun _ => cable T k)
            (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)))
          (x : K.1.space roundUnknot (0, (N : ℤ) - 1)), K.1.IsDot x ∧ E.IsDottedAnnulus T i) ∧
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin m → ℂ × ℂ → W), IsHandleMaps o T g η) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W),
      IsHandleMaps o T g η →
      ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
        IsHandleCoordinates o g η T κ ∧
        (∀ k, ∃ F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k),
          IsCoreFilling g η T F) ∧
        ∃ Ψ : (⨁ α : Fin m → ℤ, ⨁ p, cableColimit K T ∅ α p) ≃ₗ[ℂ]
            SkeinModule K.1 o (OrientedFramedLink.empty (𝓡∂ 4) W),
          (∀ α, LinearMap.range (Ψ.toLinearMap.comp (DirectSum.lof ℂ (Fin m → ℤ)
              (fun β => ⨁ p, cableColimit K T ∅ β p) α)) =
            SkeinModule.classPiece o K.1 (κ.symm α)) ∧
          ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (α : Fin m → ℤ)
            (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : K.1.space (cable T k) d)
            (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k)),
            IsCoreFilling g η T F →
              Ψ (DirectSum.lof ℂ (Fin m → ℤ) (fun β => ⨁ p, cableColimit K T ∅ β p) α
                  (cableColimit.mk K T k (by simp) (fun i _ => hk i) d v)) =
                SkeinModule.mk ⟨1, fun _ => cable T k, F, fun _ => d, fun _ => v⟩ := by
  classical
  refine ⟨algebra, fun K => ⟨fun V _ _ _ _ _ o => iSupIndep_and_iSup_classPiece K.1 o,
    fun {m} L T => ⟨fun k => cableCobordisms (by omega) K (factors K.1 K.2 T k),
      exists_isHandleMaps T, ?_⟩⟩⟩
  intro W _ _ _ _ o g η h
  have hc := FurtherNotions.FoamAlgebra.isNeckCutting (by omega) K.2
  obtain ⟨κ, hκ, Ψ, hr, -, hm⟩ := h.exists_isHandleCoordinates_equiv hc
    (TwistModel.twistInvariant_of_modelCut hc (TwistModel.modelCut K.1 hc))
  choose ε hε using fun α => exists_cableColimit_equiv_mk (T := T) (α := α) K
    fun c => factors K.1 K.2 T c.1
  let e := DFinsupp.mapRange.linearEquiv ε
  have he : ∀ α x, e (DirectSum.lof ℂ _ _ α x) = DirectSum.lof ℂ _ _ α (ε α x) :=
    fun α x => DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  refine ⟨κ, hκ, fun k => (hκ.2.1 k).imp fun _ hF => hF.1, e.trans Ψ, fun α => ?_,
    fun k α hk d v F hF => ?_⟩
  · rw [← hr α]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, (congrArg Ψ (he α y)).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(ε α).symm y, ?_⟩
      exact (congrArg Ψ (he α _)).trans (by rw [LinearEquiv.apply_symm_apply]; rfl)
  · refine (congrArg Ψ ((he α _).trans (congrArg _ (hε α k _ _ d v)))).trans (hm k α hk d v F hF)

end Lasagna

end
