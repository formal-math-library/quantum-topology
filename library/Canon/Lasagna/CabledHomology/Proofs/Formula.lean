/-
The two-handle formula from uniqueness of values.
-/
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.Evaluation
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.Sum
import Canon.Lasagna.HandleCoordinates
import Canon.Lasagna.HomologyClass
import Canon.Lemmas.Lasagna.Decomposition.HasClass
import Canon.Lemmas.Lasagna.Decomposition.Homogeneous
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Isotopic
import Canon.Lemmas.Lasagna.TwoHandle.Inverse
import Canon.Lemmas.Lasagna.TwoHandle.Positions

/-!
# The two-handle formula

In a handle chart whose flat cores have the class of the fillings by parallel cores, putting a
class of a cable at the centre of its cores is a map from the cabled homology, and the value of a
standard position is its inverse, once values do not depend on the positions of the cocores and
transversely isotopic standard fillings have equal values.

## Main results

* `Lasagna.HandleChart.exists_twoHandleEquiv`: the isomorphism, with classes and bidegrees.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set AlgebraicTopology

noncomputable section

namespace Lasagna

/-- A family of submodules below an independent one which has the same supremum in a member is
that member there. -/
theorem eq_of_le_iSupIndep {ι α : Type*} [CompleteLattice α] [IsModularLattice α] {p q : ι → α}
    (hp : iSupIndep p) (hle : ∀ i, q i ≤ p i) {i : ι} (hsup : p i ≤ ⨆ j, q j) : q i = p i := by
  refine le_antisymm (hle i) ?_
  have h : (⨆ j, q j) = q i ⊔ ⨆ (j) (_ : j ≠ i), q j := iSup_split_single q i
  calc p i ≤ p i ⊓ (q i ⊔ ⨆ (j) (_ : j ≠ i), q j) := le_inf le_rfl (h ▸ hsup)
    _ = q i ⊔ (p i ⊓ ⨆ (j) (_ : j ≠ i), q j) := by
        rw [inf_comm, sup_inf_assoc_of_le _ (hle i), inf_comm]
    _ ≤ q i ⊔ ⊥ := sup_le_sup_left
        ((hp i).mono_right (iSup_mono fun j => iSup_mono fun _ => hle j)).le_bot _
    _ = q i := sup_bot_eq _

namespace HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- **The two-handle formula**: the cabled homologies make up the skein lasagna module, each the
part of its class, with the bidegrees and with labelled cores for the classes of the cables. -/
theorem exists_twoHandleEquiv (h : IsHandleMaps o T g η)
    (hswitch : ∀ (n : ℕ) (Ls : Fin n → SphereLink)
      (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (d : Fin n → ℤ × ℤ)
      (v : ∀ j, A.space (Ls j) (d j))
      (P P' : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w)
      (hP' : ∀ j w, 1 ≤ ‖w‖ → P' j w = w),
      (H.shift P hP).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      (H.shift P' hP').IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      ∀ x, (H.shift P hP).HasValue A F d v x ↔ (H.shift P' hP').HasValue A F d v x)
    (hU : ∀ (n : ℕ) (Ls : Fin n → SphereLink)
      (F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
      (k k' : (Fin m → ℕ) × (Fin m → ℕ)) (r r' : ℝ) (D : Diagram Ls (cable T k))
      (D' : Diagram Ls (cable T k')), H.TransverseIsotopic F F' → H.IsStandard r D F →
      H.IsStandard r' D' F' → ∀ (d : Fin n → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)),
        cabledValue A D d v = cabledValue A D' d v)
    (hkill : ∀ (α : Fin m → ℤ)
      (Φ : CableSum A T α →ₗ[R] SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)),
      (∀ (q : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T q.1) d) (r : ℝ)
        (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T q.1),
        H.IsCores r C →
          Φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
              (q, d) v) =
            SkeinModule.mk ⟨1, fun _ => cable T q.1, C, fun _ => d, fun _ => v⟩) →
      annulusRelators A T α ∪ lowDotRelators A T α ⊆ LinearMap.ker Φ)
    (hH : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ)
      (C F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      H.IsCores r C → IsCoreFilling g η T F → ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
        (SkeinModule.mk ⟨1, fun _ => cable T k, C, fun _ => d, fun _ => v⟩ : SkeinModule A o _) =
          SkeinModule.mk ⟨1, fun _ => cable T k, F, fun _ => d, fun _ => v⟩)
    {κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)}
    (hκ : IsHandleCoordinates o g η T κ) :
    ∃ Ψ : (⨁ α : Fin m → ℤ, CabledHomology A T α) ≃ₗ[R]
        SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W),
      (∀ α, LinearMap.range (Ψ.toLinearMap.comp
          (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) =
        SkeinModule.classPiece o A (κ.symm α)) ∧
      (∀ α p, (CabledHomology.gradedPiece A T α p).map (Ψ.toLinearMap.comp
          (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) =
        SkeinModule.classPiece o A (κ.symm α) ⊓
          SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
      ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (α : Fin m → ℤ)
        (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : A.space (cable T k) d)
        (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k)),
        IsCoreFilling g η T F →
          Ψ (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α
              (CabledHomology.mk k hk d v)) =
            SkeinModule.mk ⟨1, fun _ => cable T k, F, fun _ => d, fun _ => v⟩ := by
  classical
  choose Φ hΦ hΦbr using fun α => H.exists_coreSum h A α
  have hrel : ∀ α, Submodule.span R (cabledRelators A T α) ≤ LinearMap.ker (Φ α) := fun α =>
    Submodule.span_le.2 (union_subset (hΦbr α) (hkill α (Φ α) (hΦ α)))
  let Ψ₀ : (⨁ α : Fin m → ℤ, CabledHomology A T α) →ₗ[R]
      SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W) :=
    DirectSum.toModule R (Fin m → ℤ) _ fun α => (Submodule.span R (cabledRelators A T α)).liftQ
      (Φ α) (hrel α)
  have hΨ₀ : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (α : Fin m → ℤ)
      (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : A.space (cable T k) d) (r : ℝ)
      (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      H.IsCores r C → Ψ₀ (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α
          (CabledHomology.mk k hk d v)) =
        SkeinModule.mk ⟨1, fun _ => cable T k, C, fun _ => d, fun _ => v⟩ :=
    fun k α hk d v r C hC => (DirectSum.toModule_lof (M := fun β => CabledHomology A T β) R α
      (CabledHomology.mk k hk d v)).trans (hΦ α ⟨k, hk⟩ d v r C hC)
  have hcores : ∀ k : (Fin m → ℕ) × (Fin m → ℕ), ∃ C : Filling o
      (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k), H.IsCores (1 / 2) C :=
    fun k => H.exists_isCores h k ⟨by norm_num, by norm_num⟩
  choose C hC using hcores
  -- the value of a standard position
  obtain ⟨Υ, hΥ⟩ := exists_skeinModule_value H A h
    (fun ι _ Ls F => H.exists_isIsotopyTo_isStandard h F)
    fun n Ls G G' k k' r r' D D' ψ hψ hG hG' d v =>
      cabledValue_eq_of_isIsotopyTo h (fun F => hswitch n Ls F d v)
        (fun F F' k k' r r' D D' a b c => hU n Ls F F' k k' r r' D D' a b c d v) hψ hG hG'
  have hgen : ∀ k α (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) d v,
      Υ (Ψ₀ (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α
          (CabledHomology.mk k hk d v))) =
        DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α
          (CabledHomology.mk k hk d v) := by
    intro k α hk d v
    obtain rfl : α = fun i => (k.1 i : ℤ) - k.2 i := funext fun i => (hk i).symm
    obtain ⟨D, hD, hval⟩ := (hC k).exists_isStandard (A := A) h (r := 3 / 4)
      ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [hΨ₀ k _ hk d v _ _ (hC k), hΥ _ _ _ _ _ D _ _ hD, cabledValue_eq, hval, cableClass_of]
  have hleft : Υ.comp Ψ₀ = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun α => Submodule.linearMap_qext _ ?_
    refine DirectSum.linearMap_ext R fun q => LinearMap.ext fun v => ?_
    obtain ⟨⟨k, hk⟩, d⟩ := q
    exact hgen k α hk d v
  let π : (LabelledFilling A o (OrientedFramedLink.empty (𝓡∂ 4) W) →₀ R) →ₗ[R]
      SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W) := Submodule.mkQ _
  let πC : ∀ α, CableSum A T α →ₗ[R] CabledHomology A T α := fun α => Submodule.mkQ _
  have hπC : ∀ α, Function.Surjective (πC α) := fun α => Submodule.mkQ_surjective _
  have hright : ∀ x, Ψ₀ (Υ x) = x := fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, π y = x := Submodule.mkQ_surjective _ x
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single F r =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
      congr 1
      obtain ⟨n, Ls, F, d, v⟩ := F
      obtain ⟨k, r', ψ, G, D, hψ, hG⟩ := H.exists_isIsotopyTo_isStandard h F
      show Ψ₀ (Υ (SkeinModule.mk ⟨n, Ls, F, d, v⟩)) = SkeinModule.mk ⟨n, Ls, F, d, v⟩
      obtain ⟨C', hC'⟩ := H.exists_isCores h k hG.1
      rw [hψ.mk_eq d v, hΥ n Ls G k r' D d v hG, cabledValue_eq, cableClass_of,
        hΨ₀ k _ _ _ _ _ _ hC', ← hG.mk_eq h hC' d v]
  let Ψ : (⨁ α : Fin m → ℤ, CabledHomology A T α) ≃ₗ[R]
      SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W) := LinearEquiv.ofLinearMap Ψ₀ Υ (LinearMap.ext hright) hleft
  -- classes and bidegrees of labelled cores
  have hcls : ∀ k α, (∀ i, (k.1 i : ℤ) - k.2 i = α i) → ∀ d (v : A.space (cable T k) d),
      (SkeinModule.mk ⟨1, fun _ => cable T k, C k, fun _ => d, fun _ => v⟩ : SkeinModule A o _) ∈
        SkeinModule.classPiece o A (κ.symm α) ⊓
          SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W)
            (d + (0, (1 - (N : ℤ)) * ∑ i, ((k.1 i : ℤ) + k.2 i))) := by
    intro k α hk d v
    refine ⟨?_, Submodule.subset_span ⟨_, (hC k).degree_eq d v, rfl⟩⟩
    obtain ⟨F, hF, x, hx⟩ := hκ.2.1 k
    rw [SetLike.mem_coe, hH k _ _ F (hC k) hF d v]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have hxα : x = κ.symm α := κ.injective (by
      rw [hκ.2.2 k F x hF hx, LinearEquiv.apply_symm_apply]
      exact funext hk)
    exact hxα ▸ hx
  -- the classes are independent
  choose cls hclsF using fun F : LabelledFilling A o (OrientedFramedLink.empty (𝓡∂ 4) W) =>
    F.filling.exists_hasClass
  have hindep : iSupIndep fun α => SkeinModule.classPiece o A (κ.symm α) := by
    have he : SkeinModule.classPiece o A = fun x => Submodule.span R
        ((fun F => SkeinModule.mk F) '' {F | cls F = x}) := funext fun x => by
      refine congrArg (fun S => Submodule.span R (SkeinModule.mk '' S)) (Set.ext fun F => ?_)
      exact ⟨fun hF => (hclsF F).unique hF, fun hF => hF ▸ hclsF F⟩
    have hi : iSupIndep (SkeinModule.classPiece o A) := by
      rw [he]
      exact Finsupp.iSupIndep_span_mkQ_fiber (relatorSpan A o) cls
        (filter_mem_relators_of_class cls hclsF)
    exact hi.comp κ.symm.injective
  have hgr : iSupIndep
      (SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W)) :=
    Finsupp.iSupIndep_span_mkQ_fiber (relatorSpan A o) LabelledFilling.degree
      filter_mem_relators_of_degree
  let lofΨ : ∀ α, CabledHomology A T α →ₗ[R] SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W) :=
    fun α => Ψ.toLinearMap.comp (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)
  have hmk : ∀ k α (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) d v,
      lofΨ α (CabledHomology.mk k hk d v) =
        SkeinModule.mk ⟨1, fun _ => cable T k, C k, fun _ => d, fun _ => v⟩ :=
    fun k α hk d v => hΨ₀ k α hk d v _ _ (hC k)
  have hrange : ∀ α, LinearMap.range (lofΨ α) ≤ SkeinModule.classPiece o A (κ.symm α) := by
    intro α
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hπC α x
    induction y using DirectSum.induction_on with
    | zero => simp
    | of q v =>
      obtain ⟨⟨k, hk⟩, d⟩ := q
      exact hmk k α hk d v ▸ (hcls k α hk d v).1
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  have hrange' : ∀ α, LinearMap.range (lofΨ α) = SkeinModule.classPiece o A (κ.symm α) := by
    intro α
    refine eq_of_le_iSupIndep hindep hrange (le_top.trans (le_of_eq ?_))
    rw [eq_comm, eq_top_iff]
    intro x _
    obtain ⟨z, rfl⟩ := Ψ.surjective x
    induction z using DirectSum.induction_on with
    | zero => simp
    | of β y => exact Submodule.mem_iSup_of_mem β ⟨y, rfl⟩
    | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  refine ⟨Ψ, hrange', fun α p => ?_, fun k α hk d v F hF =>
    (hmk k α hk d v).trans (hH k _ _ F (hC k) hF d v)⟩
  have hsup : ⨆ p, CabledHomology.gradedPiece A T α p = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, rfl⟩ := hπC α x
    induction y using DirectSum.induction_on with
    | zero => simp
    | of q v =>
      obtain ⟨⟨k, hk⟩, d⟩ := q
      exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨k, hk, d, v, rfl, rfl⟩)
    | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  refine eq_of_le_iSupIndep
    (p := fun p => SkeinModule.classPiece o A (κ.symm α) ⊓
      SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p)
    (q := fun p => (CabledHomology.gradedPiece A T α p).map (lofΨ α))
    (hgr.mono fun p => inf_le_right) (fun p => ?_) ?_
  · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, d, v, hp, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hmk k α hk d v, ← hp]
    exact hcls k α hk d v
  · rw [← Submodule.map_iSup, hsup, Submodule.map_top, hrange']
    exact inf_le_left

end HandleChart

end Lasagna

end
