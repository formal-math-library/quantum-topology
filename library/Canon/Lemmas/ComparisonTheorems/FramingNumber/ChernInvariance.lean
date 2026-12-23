/-
The Chern classes are unique and natural.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.BundleMap
import Canon.Lemmas.ComparisonTheorems.FramingNumber.QuotientSection
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.Lemmas.RelativeCohomology.Collapse
import Canon.FurtherNotions.IntegralChernClass

/-!
# Uniqueness and naturality of the Chern classes

A map of complex vector bundles that is an isomorphism on every fibre pulls Thom classes back to
Thom classes, and it induces such a map of the canonical bundles over the nonzero vectors.  So it
pulls the Chern classes of the second bundle back to those of the first.  An isomorphism of bundles
also carries the existence of Chern classes over.

## Main results

* `ComparisonTheorems.FramingNumber.IsChernClass.unique`: a bundle has at most one Chern class `c_i`.
* `ComparisonTheorems.FramingNumber.IsChernClass.eq_map`: naturality.
* `ComparisonTheorems.FramingNumber.IsChernClass.map`: the classes of isomorphic bundles.
-/

open AlgebraicTopology Bundle Module Topology
open Bundle.canonicalQuotient

noncomputable section

namespace ComparisonTheorems.FramingNumber

section Unique

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

/-- A bundle has at most one top Chern class. -/
theorem IsTopChernClass.unique {n : ℕ} {c c' : singularCohomologyB ℤ B ℤ (2 * n)}
    (h : IsTopChernClass F V n c) (h' : IsTopChernClass F V n c') : c = c' := by
  obtain ⟨-, u, hu, hc⟩ := h
  obtain ⟨-, u', hu', hc'⟩ := h'
  obtain rfl : u' = u := (hu u').1 ((hu' u').2 rfl)
  exact (hc' c).1 ((hc c).2 rfl)

end Unique

/-- A bundle has at most one Chern class `c_i`, for a given difference of the rank and `i`. -/
theorem IsChernClassOfCorank.unique : ∀ (k : ℕ) {B : Type} [TopologicalSpace B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V] {i : ℕ}
    {c c' : singularCohomologyB ℤ B ℤ (2 * i)},
    IsChernClassOfCorank k F V i c → IsChernClassOfCorank k F V i c' → c = c'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, h' => IsTopChernClass.unique h h'
  | k + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, h₀, h⟩, ⟨_, h₀', h'⟩ => by
    obtain rfl := IsChernClassOfCorank.unique k h₀ h₀'
    exact (h' _).1 ((h _).2 rfl)

/-- A complex vector bundle has at most one Chern class `c_i`. -/
theorem IsChernClass.unique {B : Type} [TopologicalSpace B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V] {i : ℕ}
    {c c' : singularCohomologyB ℤ B ℤ (2 * i)} (h : IsChernClass F V i c)
    (h' : IsChernClass F V i c') : c = c' := by
  rcases h with ⟨k, hk, h⟩ | ⟨hi, rfl⟩ <;> rcases h' with ⟨k', hk', h'⟩ | ⟨hi', rfl⟩
  · obtain rfl : k = k' := by omega
    exact IsChernClassOfCorank.unique k h h'
  · omega
  · omega
  · rfl

/-- The pull-back along a homeomorphism is bijective. -/
theorem bijective_map_of_isHomeomorph (n : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (hf : IsHomeomorph f) :
    Function.Bijective (singularCohomologyB.map ℤ ℤ n f) := by
  let e := hf.homeomorph
  refine Function.bijective_iff_has_inverse.2
    ⟨singularCohomologyB.map ℤ ℤ n (e.symm : C(Y, X)), fun x => ?_, fun x => ?_⟩
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have h : f.comp (e.symm : C(Y, X)) = ContinuousMap.id Y :=
      ContinuousMap.ext e.apply_symm_apply
    rw [h, singularCohomologyB.map_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have h : (e.symm : C(Y, X)).comp f = ContinuousMap.id X :=
      ContinuousMap.ext e.symm_apply_apply
    rw [h, singularCohomologyB.map_id, LinearMap.id_apply]

section Representatives

open Filter

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V]

/-- Near every point the vectors of the canonical bundle have continuous representatives. -/
theorem exists_representatives (x : TotalSpace (ModelFiber F) (Fiber F V)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ s : ∀ z : TotalSpace (ModelFiber F) (Fiber F V), V z.proj.1.proj,
      ContinuousOn (fun z => (⟨z.proj.1.proj, s z⟩ : TotalSpace F V)) U ∧
        ∀ z ∈ U, mkQ z.proj (s z) = z.snd := by
  let e := trivializationAt F V x.proj.1.proj
  let P := trivializationAt (ModelFiber F) (Fiber F V) x.proj
  obtain ⟨Ψ, hfun, hU⟩ : ∃ Ψ : F ≃L[ℂ] ℂ × ModelFiber F, (∀ z, P z = chartFun e Ψ z) ∧
      P.source = TotalSpace.proj ⁻¹' chartBase e Ψ := ⟨_, fun _ => rfl, rfl⟩
  have hp : ContinuousOn (fun z : TotalSpace (ModelFiber F) (Fiber F V) => chartVec e z.proj)
      P.source := (continuousOn_chartVec e).comp (FiberBundle.continuous_proj _ _).continuousOn
    fun z hz => (hU.le hz).1
  refine ⟨P.source, P.open_source, FiberBundle.mem_trivializationAt_proj_source, fun z =>
    e.symm z.proj.1.proj (lift Ψ (chartVec e z.proj) (P z).2), ?_, fun z hz => ?_⟩
  · refine e.continuousOn_symm.comp (((FiberBundle.continuous_proj F V).comp
      (continuous_subtype_val.comp (FiberBundle.continuous_proj _ _))).continuousOn.prodMk
        (Ψ.symm.continuous.comp_continuousOn (continuousOn_const.prodMk
          ((((continuous_fst.comp Ψ.continuous).comp_continuousOn hp).inv₀
            fun z hz => (hU.le hz).2).smul (continuous_snd.comp_continuousOn P.continuousOn)))))
      fun z hz => ⟨(hU.le hz).1, Set.mem_univ _⟩
  · have h : mkQ z.proj (e.symmₗ ℂ z.proj.1.proj
        (lift Ψ (chartVec e z.proj) (chartFun e Ψ z).2)) = z.snd :=
      TotalSpace.mk_inj.1 (chartInv_chartFun e Ψ (hU.le hz))
    rw [e.coe_symmₗ (hU.le hz).1, ← hfun] at h
    exact h

end Representatives

namespace BundleMap

section Nonzero

variable {𝕜 : Type} [Semiring 𝕜] {B : Type} {F : Type} {V : B → Type} [∀ b, AddCommGroup (V b)]
  [∀ b, Module 𝕜 (V b)] [TopologicalSpace (TotalSpace F V)] {B' : Type} {F' : Type} {V' : B' → Type}
  [∀ b, AddCommGroup (V' b)] [∀ b, Module 𝕜 (V' b)] [TopologicalSpace (TotalSpace F' V')]
  (Φ : BundleMap 𝕜 F V F' V')

/-- A vector is nonzero exactly when its image is. -/
theorem mem_nonzeroVectors_total (x : TotalSpace F V) :
    x ∈ nonzeroVectors F V ↔ total Φ x ∈ nonzeroVectors F' V' :=
  not_congr (Φ.fiberEquiv x.proj).map_eq_zero_iff.symm

/-- Nonzero vectors go to nonzero vectors. -/
theorem mapsTo_total : Set.MapsTo (total Φ) (nonzeroVectors F V) (nonzeroVectors F' V') :=
  fun x => (mem_nonzeroVectors_total Φ x).1

/-- The pull-back of classes relative to the nonzero vectors. -/
abbrev pull (n : ℕ) : relativeCohomology ℤ (TotalSpace F' V') ℤ (nonzeroVectors F' V') n →ₗ[ℤ]
    relativeCohomology ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) n :=
  relativeCohomology.map ℤ ℤ n (total Φ) (mapsTo_total Φ)

/-- The pull-back along a homeomorphism of the total spaces is bijective. -/
theorem bijective_pull (h : IsHomeomorph (total Φ)) (n : ℕ) : Function.Bijective (pull Φ n) := by
  let e : TotalSpace F V ≃ₜ TotalSpace F' V' := h.homeomorph
  let g : C(TotalSpace F' V', TotalSpace F V) := e.symm
  have hg : Set.MapsTo g (nonzeroVectors F' V') (nonzeroVectors F V) := fun x hx => by
    refine (mem_nonzeroVectors_total Φ _).2 ?_
    change e (e.symm x) ∈ _
    rwa [e.apply_symm_apply]
  exact relativeCohomology.bijective_map_of_inverse ℤ ℤ n (total Φ) g (mapsTo_total Φ) hg
    (ContinuousMap.ext e.symm_apply_apply) (ContinuousMap.ext e.apply_symm_apply)

/-- The map of the nonzero vectors. -/
def nonzero : C(nonzeroVectors F V, nonzeroVectors F' V') :=
  ⟨(mapsTo_total Φ).restrict, (total Φ).continuous.restrict (mapsTo_total Φ)⟩

/-- A homeomorphism of the total spaces is one of the nonzero vectors. -/
theorem isHomeomorph_nonzero (h : IsHomeomorph (total Φ)) : IsHomeomorph (nonzero Φ) :=
  (h.homeomorph.subtype (mem_nonzeroVectors_total Φ)).isHomeomorph

end Nonzero

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V]
  {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {V' : B' → Type} [∀ b, AddCommGroup (V' b)] [∀ b, Module ℂ (V' b)]
  [∀ b, TopologicalSpace (V' b)] [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V']

section Projections

variable (Φ : BundleMap ℂ F V F' V')

omit [NormedSpace ℂ F'] in
/-- The projections of the two bundles commute with the pull-backs. -/
theorem map_proj_map_base (n : ℕ) (x : singularCohomologyB ℤ B' ℤ n) :
    singularCohomologyB.map ℤ ℤ n ⟨π F V, FiberBundle.continuous_proj F V⟩
        (singularCohomologyB.map ℤ ℤ n (base Φ) x) =
      singularCohomologyB.map ℤ ℤ n (total Φ)
        (singularCohomologyB.map ℤ ℤ n ⟨π F' V', FiberBundle.continuous_proj F' V'⟩ x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp]
  rfl

omit [NormedSpace ℂ F'] in
/-- The projections of the nonzero vectors commute with the pull-backs. -/
theorem map_nonzeroProjection_map_base (n : ℕ) (x : singularCohomologyB ℤ B' ℤ n) :
    singularCohomologyB.map ℤ ℤ n (nonzeroProjection F V)
        (singularCohomologyB.map ℤ ℤ n (base Φ) x) =
      singularCohomologyB.map ℤ ℤ n (nonzero Φ)
        (singularCohomologyB.map ℤ ℤ n (nonzeroProjection F' V') x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp]
  rfl

end Projections

variable [FiniteDimensional ℂ F] [VectorBundle ℂ F' V'] (Φ : BundleMap ℂ F V F' V')

/-- The restriction of a class of the second bundle to a fibre of the first. -/
theorem map_fibreFrame_pull {n : ℕ} (b : B) (φ : (Fin n → ℂ) ≃L[ℂ] V b)
    (u : relativeCohomology ℤ (TotalSpace F' V') ℤ (nonzeroVectors F' V') (2 * n)) :
    relativeCohomology.map ℤ ℤ (2 * n) (fibreFrame F V b φ) (mapsTo_fibreFrame F V b φ)
        (pull Φ (2 * n) u) =
      relativeCohomology.map ℤ ℤ (2 * n) (fibreFrame F' V' (Φ.baseMap b) (φ.trans (fiberL Φ b)))
        (mapsTo_fibreFrame F' V' (Φ.baseMap b) (φ.trans (fiberL Φ b))) u := by
  have h : (total Φ).comp (fibreFrame F V b φ) =
      fibreFrame F' V' (Φ.baseMap b) (φ.trans (fiberL Φ b)) :=
    ContinuousMap.ext fun z => congrArg (TotalSpace.mk (Φ.baseMap b)) (fiberL_apply Φ b (φ z)).symm
  rw [← LinearMap.comp_apply, ← relativeCohomology.map_comp ℤ ℤ (2 * n) _ _ (mapsTo_total Φ)
    (mapsTo_fibreFrame F V b φ) ((mapsTo_total Φ).comp (mapsTo_fibreFrame F V b φ)),
    relativeCohomology.map_congr ℤ ℤ (2 * n) _ (mapsTo_fibreFrame F' V' _ _) h]

/-- A map of bundles pulls Thom classes back to Thom classes. -/
theorem isThomClass_pull {n : ℕ}
    {u : relativeCohomology ℤ (TotalSpace F' V') ℤ (nonzeroVectors F' V') (2 * n)}
    (h : IsThomClass F' V' n u) : IsThomClass F V n (pull Φ (2 * n) u) := fun b φ => by
  rw [map_fibreFrame_pull]
  exact h _ _

/-- Over a surjective map of the bases only Thom classes are pulled back to Thom classes. -/
theorem isThomClass_of_pull (hb : Function.Surjective Φ.baseMap) {n : ℕ}
    {u : relativeCohomology ℤ (TotalSpace F' V') ℤ (nonzeroVectors F' V') (2 * n)}
    (h : IsThomClass F V n (pull Φ (2 * n) u)) : IsThomClass F' V' n u := by
  intro b' φ'
  obtain ⟨b, rfl⟩ := hb b'
  have h1 := h b (φ'.trans (fiberL Φ b).symm)
  rw [map_fibreFrame_pull] at h1
  have e : (φ'.trans (fiberL Φ b).symm).trans (fiberL Φ b) = φ' :=
    ContinuousLinearEquiv.ext (funext fun z => (fiberL Φ b).apply_symm_apply _)
  rwa [e] at h1

/-- **Naturality of the top Chern class.** -/
theorem eq_map_of_isTopChernClass {n : ℕ} {c : singularCohomologyB ℤ B ℤ (2 * n)}
    {c' : singularCohomologyB ℤ B' ℤ (2 * n)} (hc : IsTopChernClass F V n c)
    (hc' : IsTopChernClass F' V' n c') : c = singularCohomologyB.map ℤ ℤ (2 * n) (base Φ) c' := by
  obtain ⟨-, u, hu, hc⟩ := hc
  obtain ⟨-, u', hu', hc'⟩ := hc'
  obtain rfl : pull Φ (2 * n) u' = u := (hu _).1 (isThomClass_pull Φ ((hu' u').2 rfl))
  refine ((hc _).1 ?_).symm
  rw [map_proj_map_base, (hc' c').2 rfl, relativeCohomology.forget_map]

/-- Over a homeomorphism of the bases, the top Chern classes correspond. -/
theorem isTopChernClass (h : IsHomeomorph Φ.baseMap)
    (hF : finrank ℂ F = finrank ℂ F') {n : ℕ} {c : singularCohomologyB ℤ B' ℤ (2 * n)}
    (hc : IsTopChernClass F' V' n c) :
    IsTopChernClass F V n (singularCohomologyB.map ℤ ℤ (2 * n) (base Φ) c) := by
  have ht := isHomeomorph_total Φ h
  obtain ⟨hn, u, hu, hc⟩ := hc
  refine ⟨hF.trans hn, pull Φ (2 * n) u, fun v => ?_, fun x => ?_⟩
  · obtain ⟨v, rfl⟩ := (bijective_pull Φ ht (2 * n)).2 v
    rw [(bijective_pull Φ ht (2 * n)).1.eq_iff, ← hu]
    exact ⟨isThomClass_of_pull Φ h.surjective, isThomClass_pull Φ⟩
  · obtain ⟨x, rfl⟩ := (bijective_map_of_isHomeomorph (2 * n) (base Φ) h).2 x
    rw [(bijective_map_of_isHomeomorph (2 * n) (base Φ) h).1.eq_iff, ← hc, map_proj_map_base,
      relativeCohomology.forget_map, (bijective_map_of_isHomeomorph (2 * n) (total Φ) ht).1.eq_iff]

/-- The map of the canonical bundles over the nonzero vectors: the fibres are the quotients by the
lines of corresponding vectors. -/
def quotient [FiniteDimensional ℂ F'] :
    BundleMap ℂ (ModelFiber F) (Fiber F V) (ModelFiber F') (Fiber F' V') where
  baseMap := nonzero Φ
  fiberEquiv v := Submodule.Quotient.equiv (ℂ ∙ v.1.snd) (ℂ ∙ (nonzero Φ v).1.snd)
    (Φ.fiberEquiv v.1.proj) (by
      rw [Submodule.map_span, Set.image_singleton]
      rfl)
  continuous_toFun := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨U, hU, hx, s, hs, hmk⟩ := exists_representatives x
    have h := continuous_mkQ (Y := U) (g := fun z => Φ.baseMap z.1.proj.1.proj)
      (v := fun z => Φ.fiberEquiv _ z.1.proj.1.snd)
      ((total Φ).continuous.comp (continuous_subtype_val.comp
        ((FiberBundle.continuous_proj _ _).comp continuous_subtype_val)))
      (fun z => (Φ.fiberEquiv _).map_ne_zero_iff.2 z.1.proj.2)
      (w := fun z => Φ.fiberEquiv _ (s z.1))
      ((total Φ).continuous.comp (continuousOn_iff_continuous_domRestrict.1 hs))
    refine (continuousOn_iff_continuous_domRestrict.2 (h.congr fun z => ?_)).continuousAt
      (hU.mem_nhds hx)
    refine congrArg (TotalSpace.mk (nonzero Φ z.1.proj)) ?_
    rw [← hmk z.1 z.2]
    rfl

end BundleMap

/-- Naturality of the Chern classes, for given differences of the rank and `i`. -/
theorem IsChernClassOfCorank.eq_map (k : ℕ) : ∀ {B : Type} [TopologicalSpace B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
    {B' : Type} [TopologicalSpace B'] {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F'] {V' : B' → Type}
    [∀ b, AddCommGroup (V' b)] [∀ b, Module ℂ (V' b)] [∀ b, TopologicalSpace (V' b)]
    [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
    (Φ : BundleMap ℂ F V F' V') {i : ℕ} {c : singularCohomologyB ℤ B ℤ (2 * i)}
    {c' : singularCohomologyB ℤ B' ℤ (2 * i)},
    IsChernClassOfCorank k F V i c → IsChernClassOfCorank k F' V' i c' →
      c = singularCohomologyB.map ℤ ℤ (2 * i) (BundleMap.base Φ) c' := by
  induction k with
  | zero =>
    intros
    rename_i Φ i c c' h h'
    exact BundleMap.eq_map_of_isTopChernClass Φ h h'
  | succ k ih =>
    intros
    rename_i Φ i c c' h h'
    obtain ⟨⟨c₀, h₀, h⟩, c₀', h₀', h'⟩ := And.intro h h'
    have e := ih (BundleMap.quotient Φ) h₀ h₀'
    refine ((h _).1 ?_).symm
    rw [BundleMap.map_nonzeroProjection_map_base, (h' c').2 rfl]
    exact e.symm

/-- The Chern classes of isomorphic bundles correspond, for a given difference of the rank and
`i`. -/
theorem IsChernClassOfCorank.map (k : ℕ) : ∀ {B : Type} [TopologicalSpace B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
    {B' : Type} [TopologicalSpace B'] {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F'] {V' : B' → Type}
    [∀ b, AddCommGroup (V' b)] [∀ b, Module ℂ (V' b)] [∀ b, TopologicalSpace (V' b)]
    [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
    (Φ : BundleMap ℂ F V F' V') {i : ℕ} {c : singularCohomologyB ℤ B' ℤ (2 * i)},
    IsHomeomorph Φ.baseMap → finrank ℂ F = finrank ℂ F' → IsChernClassOfCorank k F' V' i c →
      IsChernClassOfCorank k F V i (singularCohomologyB.map ℤ ℤ (2 * i) (BundleMap.base Φ) c) := by
  induction k with
  | zero =>
    intros
    rename_i Φ i c hΦ h hc
    exact BundleMap.isTopChernClass Φ hΦ h hc
  | succ k ih =>
    intros
    rename_i Φ i c hΦ h hc
    obtain ⟨c₀, h₀, hc⟩ := hc
    have hn := BundleMap.isHomeomorph_nonzero Φ (BundleMap.isHomeomorph_total Φ hΦ)
    have h₁ := ih (BundleMap.quotient Φ) hn
      (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, h]) h₀
    refine ⟨_, h₁, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (bijective_map_of_isHomeomorph (2 * i) (BundleMap.base Φ) hΦ).2 x
    rw [(bijective_map_of_isHomeomorph (2 * i) (BundleMap.base Φ) hΦ).1.eq_iff, ← hc,
      BundleMap.map_nonzeroProjection_map_base]
    exact (bijective_map_of_isHomeomorph (2 * i) (BundleMap.nonzero Φ) hn).1.eq_iff

section Final

variable {B : Type} [TopologicalSpace B] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  {B' : Type} [TopologicalSpace B'] {F' : Type}
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F'] {V' : B' → Type}
  [∀ b, AddCommGroup (V' b)] [∀ b, Module ℂ (V' b)] [∀ b, TopologicalSpace (V' b)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  (Φ : BundleMap ℂ F V F' V')

/-- **Naturality of the Chern classes**: a map of bundles of the same rank that is an isomorphism on
the fibres pulls the Chern classes of the second back to those of the first. -/
theorem IsChernClass.eq_map (hF : finrank ℂ F = finrank ℂ F') {i : ℕ}
    {c : singularCohomologyB ℤ B ℤ (2 * i)} {c' : singularCohomologyB ℤ B' ℤ (2 * i)}
    (h : IsChernClass F V i c) (h' : IsChernClass F' V' i c') :
    c = singularCohomologyB.map ℤ ℤ (2 * i) (BundleMap.base Φ) c' := by
  rcases h with ⟨k, hk, h⟩ | ⟨hi, rfl⟩ <;> rcases h' with ⟨k', hk', h'⟩ | ⟨hi', rfl⟩
  · obtain rfl : k = k' := by omega
    exact IsChernClassOfCorank.eq_map k Φ h h'
  · omega
  · omega
  · rw [map_zero]

/-- **The Chern classes of isomorphic bundles correspond.** -/
theorem IsChernClass.map (hΦ : IsHomeomorph Φ.baseMap) (hF : finrank ℂ F = finrank ℂ F') {i : ℕ}
    {c : singularCohomologyB ℤ B' ℤ (2 * i)} (hc : IsChernClass F' V' i c) :
    IsChernClass F V i (singularCohomologyB.map ℤ ℤ (2 * i) (BundleMap.base Φ) c) := by
  rcases hc with ⟨k, hk, hc⟩ | ⟨hi, rfl⟩
  · exact Or.inl ⟨k, hF.trans hk, IsChernClassOfCorank.map k Φ hΦ hF hc⟩
  · exact Or.inr ⟨hF.trans_lt hi, map_zero _⟩

end Final

end ComparisonTheorems.FramingNumber
