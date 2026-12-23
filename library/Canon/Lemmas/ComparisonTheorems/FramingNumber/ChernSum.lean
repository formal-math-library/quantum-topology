/-
The top Chern class of the sum of a complex vector bundle and a complex line bundle.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexThom
import Canon.Lemmas.ComparisonTheorems.FramingNumber.TautologicalLine
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.FurtherNotions.IntegralChernClass
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The top Chern class of a sum

The Thom class of the sum of a complex vector bundle `V` and a complex line bundle `V'` is the
product of the two Thom classes, pulled back along the projections.  So the top Chern class of the
sum is the cup product of the top Chern classes.

## Main results

* `ComparisonTheorems.FramingNumber.isThomClass_sum`: the Thom class.
* `ComparisonTheorems.FramingNumber.IsTopChernClass.sum`: the top Chern class.
-/

open AlgebraicTopology Bundle Module Set

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The nonzero vectors of a complex vector bundle are open. -/
theorem isOpen_nonzeroVectors {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℂ F] (V : B → Type) [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
    [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℂ F V] : IsOpen (nonzeroVectors F V) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  let e := trivializationAt F V x.proj
  have hb : x.proj ∈ e.baseSet := mem_baseSet_trivializationAt F V x.proj
  refine Filter.mem_of_superset ((e.continuousOn_toFun.isOpen_inter_preimage e.open_source
    (isOpen_compl_singleton.preimage continuous_snd)).mem_nhds
      ⟨e.mem_source.2 hb, (mem_nonzeroVectors_iff e hb).1 hx⟩) fun y hy => ?_
  exact (mem_nonzeroVectors_iff e (e.mem_source.1 hy.1)).2 hy.2

/-- The Chern class `c_n` of a bundle of rank `n` is the top one. -/
theorem IsChernClass.isTopChernClass {B : Type} [TopologicalSpace B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V] {n : ℕ}
    {c : singularCohomologyB ℤ B ℤ (2 * n)} (hc : IsChernClass F V n c) (hF : finrank ℂ F = n) :
    IsTopChernClass F V n c := by
  obtain ⟨k, hk, hc⟩ | ⟨h, -⟩ := hc
  · obtain rfl : k = 0 := by omega
    exact hc
  · omega

/-- A class that one linear identification of `ℂ^n` with each fibre restricts to the class of the
complex orientation is a Thom class. -/
theorem isThomClass_of_exists {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
    [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] {n : ℕ}
    {u : relativeCohomology ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * n)}
    (h : ∀ b, ∃ φ : (Fin n → ℂ) ≃L[ℂ] V b, relativeCohomology.map ℤ ℤ (2 * n) (fibreFrame F V b φ)
      (mapsTo_fibreFrame F V b φ) u = relativeCohomology.complexGenerator n) :
    IsThomClass F V n u := by
  intro b φ
  obtain ⟨φ₀, h₀⟩ := h b
  let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := φ.trans φ₀.symm
  have hL : MapsTo (L : C(Fin n → ℂ, Fin n → ℂ)) {0}ᶜ {0}ᶜ :=
    fun z hz h => hz (L.map_eq_zero_iff.1 h)
  have hφ : fibreFrame F V b φ =
      (fibreFrame F V b φ₀).comp (L : C(Fin n → ℂ, Fin n → ℂ)) :=
    ContinuousMap.ext fun z => congrArg (TotalSpace.mk b) (φ₀.apply_symm_apply (φ z)).symm
  have k : MapsTo ((fibreFrame F V b φ₀).comp (L : C(Fin n → ℂ, Fin n → ℂ))) {0}ᶜ
    (nonzeroVectors F V) := fun z hz => mapsTo_fibreFrame F V b φ₀ (hL hz)
  refine (LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ (2 * n) _ k hφ) u).trans ?_
  rw [← relativeCohomology.map_map ℤ ℤ (2 * n) (fibreFrame F V b φ₀) _
    (mapsTo_fibreFrame F V b φ₀) hL u k, h₀]
  exact map_automorphism L hL _

/-- The linear identification of `ℂ^(m+1)` with `ℂ^m × ℂ` that splits off the last coordinate. -/
def splitLastEquiv (m : ℕ) : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin m → ℂ) × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := complexSplitLast m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun z => Fin.snoc_init_self (α := fun _ => ℂ) z
      right_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => ℂ) p.2 p.1)
        (Fin.snoc_last (α := fun _ => ℂ) p.2 p.1) }

section Projections

variable {B : Type} (F : Type) (V : B → Type) [∀ b, AddCommGroup (V b)]
  [TopologicalSpace (TotalSpace F V)] (F' : Type) (V' : B → Type) [∀ b, AddCommGroup (V' b)]
  [TopologicalSpace (TotalSpace F' V')]

/-- The projection of a sum of two bundles to the first. -/
def sumFst : C(TotalSpace (F × F') (V ×ᵇ V'), TotalSpace F V) :=
  ⟨fun x => ⟨x.proj, x.snd.1⟩,
    continuous_fst.comp (FiberBundle.Prod.isInducing_diag F V F' V').continuous⟩

/-- The projection of a sum of two bundles to the second. -/
def sumSnd : C(TotalSpace (F × F') (V ×ᵇ V'), TotalSpace F' V') :=
  ⟨fun x => ⟨x.proj, x.snd.2⟩,
    continuous_snd.comp (FiberBundle.Prod.isInducing_diag F V F' V').continuous⟩

/-- The vectors of a sum whose first component is not zero. -/
abbrev fstNonzero : Set (TotalSpace (F × F') (V ×ᵇ V')) := sumFst F V F' V' ⁻¹' nonzeroVectors F V

/-- The vectors of a sum whose second component is not zero. -/
abbrev sndNonzero : Set (TotalSpace (F × F') (V ×ᵇ V')) := sumSnd F V F' V' ⁻¹' nonzeroVectors F' V'

/-- A nonzero vector of a sum has a component other than zero. -/
theorem mapsTo_id_sum : MapsTo (ContinuousMap.id (TotalSpace (F × F') (V ×ᵇ V')))
    (nonzeroVectors (F × F') (V ×ᵇ V')) (fstNonzero F V F' V' ∪ sndNonzero F V F' V') := by
  intro x hx
  by_contra h
  rw [mem_union, not_or] at h
  exact hx (Prod.ext (not_not.1 h.1) (not_not.1 h.2))

end Projections

section Sum

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] {F' : Type} [NormedAddCommGroup F']
  [NormedSpace ℂ F'] {V' : B → Type} [∀ b, AddCommGroup (V' b)] [∀ b, Module ℂ (V' b)]
  [∀ b, TopologicalSpace (V' b)] [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V']

/-- The map `ℂ^m × ℂ → V ⊕ V'` given by linear identifications with the fibres over `b`. -/
def sumFrame {m : ℕ} (b : B) (φ : (Fin m → ℂ) ≃L[ℂ] V b) (φ' : ℂ ≃L[ℂ] V' b) :
    C((Fin m → ℂ) × ℂ, TotalSpace (F × F') (V ×ᵇ V')) :=
  ⟨fun z => ⟨b, (φ z.1, φ' z.2)⟩, (FiberBundle.continuous_totalSpaceMk (F × F') (V ×ᵇ V') b).comp
    ((φ.continuous.comp continuous_fst).prodMk (φ'.continuous.comp continuous_snd))⟩

variable [VectorBundle ℂ F V] [VectorBundle ℂ F' V']

variable (F V F' V') in
/-- The vectors with first component other than zero are open, and so are those with second
component other than zero. -/
theorem isOpen_components :
    IsOpen (Subtype.val ⁻¹' fstNonzero F V F' V' :
      Set ↥(fstNonzero F V F' V' ∪ sndNonzero F V F' V')) ∧
    IsOpen (Subtype.val ⁻¹' sndNonzero F V F' V' :
      Set ↥(fstNonzero F V F' V' ∪ sndNonzero F V F' V')) :=
  ⟨((isOpen_nonzeroVectors F V).preimage (sumFst F V F' V').continuous).preimage
      continuous_subtype_val,
    ((isOpen_nonzeroVectors F' V').preimage (sumSnd F V F' V').continuous).preimage
      continuous_subtype_val⟩

/-- The product of a class of `V` and a class of `V'` relative to the nonzero vectors. -/
def sumClass {m : ℕ} (u : relativeCohomology ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * m))
    (u' : relativeCohomology ℤ (TotalSpace F' V') ℤ (nonzeroVectors F' V') 2) :
    relativeCohomology ℤ (TotalSpace (F × F') (V ×ᵇ V')) ℤ
      (fstNonzero F V F' V' ∪ sndNonzero F V F' V') (2 * m + 2) :=
  triadCupProduct (LinearMap.mul ℤ ℤ) (isOpen_components F V F' V').1
    (isOpen_components F V F' V').2
    (relativeCohomology.map ℤ ℤ (2 * m) (sumFst F V F' V') (mapsTo_preimage _ _) u)
    (relativeCohomology.map ℤ ℤ 2 (sumSnd F V F' V') (mapsTo_preimage _ _) u')

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']

/-- **The Thom class of the sum with a line bundle** is the product of the Thom classes. -/
theorem isThomClass_sum {m : ℕ} (hF : finrank ℂ F = m) (hF' : finrank ℂ F' = 1)
    {u : relativeCohomology ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * m)}
    (hu : IsThomClass F V m u)
    {u' : relativeCohomology ℤ (TotalSpace F' V') ℤ (nonzeroVectors F' V') 2}
    (hu' : IsThomClass F' V' 1 u') :
    IsThomClass (F × F') (V ×ᵇ V') (m + 1)
      (relativeCohomology.map ℤ ℤ (2 * m + 2) (ContinuousMap.id _) (mapsTo_id_sum F V F' V')
        (sumClass u u')) := by
  refine isThomClass_of_exists fun b => ?_
  have φ₁ : (Fin m → ℂ) ≃L[ℂ] V b :=
    (ContinuousLinearEquiv.ofFinrankEq ((finrank_fin_fun ℂ).trans hF.symm)).trans
      ((trivializationAt F V b).continuousLinearEquivAt ℂ b
        (mem_baseSet_trivializationAt F V b)).symm
  have φ₂ : ℂ ≃L[ℂ] V' b :=
    (ContinuousLinearEquiv.ofFinrankEq ((finrank_self ℂ).trans hF'.symm)).trans
      ((trivializationAt F' V' b).continuousLinearEquivAt ℂ b
        (mem_baseSet_trivializationAt F' V' b)).symm
  refine ⟨(splitLastEquiv m).trans (φ₁.prodCongr φ₂), ?_⟩
  have hS : MapsTo (sumFrame b φ₁ φ₂) (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin m → ℂ)))
    (fstNonzero F V F' V') := fun z hz h => hz (φ₁.map_eq_zero_iff.1 h)
  have hT : MapsTo (sumFrame b φ₁ φ₂) (Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) (sndNonzero F V F' V') :=
    fun z hz h => hz (φ₂.map_eq_zero_iff.1 h)
  let p₁ : C((Fin m → ℂ) × ℂ, Fin m → ℂ) := ⟨Prod.fst, continuous_fst⟩
  let p₂ : C((Fin m → ℂ) × ℂ, ℂ) := ⟨Prod.snd, continuous_snd⟩
  have h₁ : relativeCohomology.map ℤ ℤ (2 * m) (sumFrame b φ₁ φ₂) hS
      (relativeCohomology.map ℤ ℤ (2 * m) (sumFst F V F' V') (mapsTo_preimage _ _) u) =
      relativeCohomology.map ℤ ℤ (2 * m) p₁ (mapsTo_preimage _ _)
        (relativeCohomology.complexGenerator m) := by
    have k : MapsTo ((fibreFrame F V b φ₁).comp p₁) (Prod.fst ⁻¹' {0}ᶜ) (nonzeroVectors F V) :=
      fun z hz => mapsTo_fibreFrame F V b φ₁ hz
    exact (relativeCohomology.map_map ℤ ℤ _ (sumFst F V F' V') _ _ hS u k).trans
      ((relativeCohomology.map_map ℤ ℤ _ (fibreFrame F V b φ₁) p₁ (mapsTo_fibreFrame F V b φ₁)
        (mapsTo_preimage _ _) u k).symm.trans (congrArg _ (hu b φ₁)))
  have h₂ : relativeCohomology.map ℤ ℤ 2 (sumFrame b φ₁ φ₂) hT
      (relativeCohomology.map ℤ ℤ 2 (sumSnd F V F' V') (mapsTo_preimage _ _) u') =
      relativeCohomology.map ℤ ℤ 2 p₂ (mapsTo_preimage _ _)
        relativeCohomology.complexLineGenerator := by
    have h := (map_linearFrame_iff 1 u' b φ₂).1 fun φ => (hu' b φ).trans (one_smul ℤ _).symm
    rw [one_smul, ← OpenCochains.complexLineGenerator_eq] at h
    have k : MapsTo ((linearFrame F' V' b φ₂).comp p₂) (Prod.snd ⁻¹' {0}ᶜ) (nonzeroVectors F' V') :=
      fun z hz => mapsTo_linearFrame F' V' b φ₂ hz
    exact (relativeCohomology.map_map ℤ ℤ _ (sumSnd F V F' V') _ _ hT u' k).trans
      ((relativeCohomology.map_map ℤ ℤ _ (linearFrame F' V' b φ₂) p₂ (mapsTo_linearFrame F' V' b φ₂)
        (mapsTo_preimage _ _) u' k).symm.trans (congrArg _ h))
  have h₃ := map_triadCupProduct (LinearMap.mul ℤ ℤ) (isOpen_components F V F' V').1
    (isOpen_components F V F' V').2 (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
    (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton) (sumFrame b φ₁ φ₂) hS hT
    (relativeCohomology.map ℤ ℤ (2 * m) (sumFst F V F' V') (mapsTo_preimage _ _) u)
    (relativeCohomology.map ℤ ℤ 2 (sumSnd F V F' V') (mapsTo_preimage _ _) u')
  rw [h₁, h₂] at h₃
  rw [relativeCohomology.complexGenerator, relativeCohomology.crossProduct_apply, ← h₃]
  have k : MapsTo ((sumFrame b φ₁ φ₂).comp (complexSplitLast m)) {0}ᶜ
      (fstNonzero F V F' V' ∪ sndNonzero F V F' V') :=
    (hS.union_union hT).comp (mapsTo_complexSplitLast m)
  exact (relativeCohomology.map_map ℤ ℤ (2 * m + 2) (ContinuousMap.id _)
    (fibreFrame (F × F') (V ×ᵇ V') b ((splitLastEquiv m).trans (φ₁.prodCongr φ₂))) _ _
      (sumClass u u') k).trans (relativeCohomology.map_map ℤ ℤ (2 * m + 2) (sumFrame b φ₁ φ₂)
        (complexSplitLast m) (hS.union_union hT) (mapsTo_complexSplitLast m) (sumClass u u') k).symm

/-- **The top Chern class of the sum with a line bundle** is the product of the top classes. -/
theorem IsTopChernClass.sum {m : ℕ} {c : singularCohomologyB ℤ B ℤ (2 * m)}
    {c₁ : singularCohomologyB ℤ B ℤ 2} {c' : singularCohomologyB ℤ B ℤ (2 * m + 2)}
    (hc : IsTopChernClass F V m c) (hc₁ : IsTopChernClass F' V' 1 c₁)
    (hc' : IsTopChernClass (F × F') (V ×ᵇ V') (m + 1) c') :
    c' = cupProductB (LinearMap.mul ℤ ℤ) c c₁ := by
  obtain ⟨hF, u, hu, hc⟩ := hc
  obtain ⟨hF', u', hu', hc₁⟩ := hc₁
  obtain ⟨-, w, hw, hc'⟩ := hc'
  obtain rfl := (hw _).1 (isThomClass_sum hF hF' ((hu u).2 rfl) ((hu' u').2 rfl))
  refine ((hc' _).1 ?_).symm
  have e : ∀ x, singularCohomologyB.map ℤ ℤ (2 * m) (sumFst F V F' V')
      (singularCohomologyB.map ℤ ℤ (2 * m) (projection F V) x) =
      singularCohomologyB.map ℤ ℤ (2 * m) (projection (F × F') (V ×ᵇ V')) x := fun x =>
    singularCohomologyB.map_map (2 * m) (projection F V) (sumFst F V F' V') x
  have e' : ∀ x, singularCohomologyB.map ℤ ℤ 2 (sumSnd F V F' V')
      (singularCohomologyB.map ℤ ℤ 2 (projection F' V') x) =
      singularCohomologyB.map ℤ ℤ 2 (projection (F × F') (V ×ᵇ V')) x := fun x =>
    singularCohomologyB.map_map 2 (projection F' V') (sumSnd F V F' V') x
  have k := forget_triadCupProduct (LinearMap.mul ℤ ℤ) (isOpen_components F V F' V').1
    (isOpen_components F V F' V').2
    (relativeCohomology.map ℤ ℤ (2 * m) (sumFst F V F' V') (mapsTo_preimage _ _) u)
    (relativeCohomology.map ℤ ℤ 2 (sumSnd F V F' V') (mapsTo_preimage _ _) u')
  rw [relativeCohomology.forget_map, relativeCohomology.forget_map, ← (hc c).2 rfl,
    ← (hc₁ c₁).2 rfl, e, e', ← singularCohomologyB.map_cupProductB] at k
  exact k.symm.trans
    (relativeCohomology.forget_map_id ℤ ℤ (2 * m + 2) (mapsTo_id_sum F V F' V') _).symm

end Sum

end ComparisonTheorems.FramingNumber
