import Canon.Lemmas.FreeFermion.BundleEmbedding
import Canon.Lemmas.KTheory.RealBundleClasses

/-!
# Real bundles over a space with the trivial involution

Over a space with the trivial involution a Real bundle is near each point the product with `ℂⁿ` and
complex conjugation. So its fixed vectors form a real vector bundle, which determines it up to
isomorphism.

## Main definitions

* `ComplementaryLemmas.FixedVectors.RealForm`: a family of real vector spaces as the fixed vectors.
* `ComplementaryLemmas.FixedVectors.fixedBundle`: the bundle of the fixed vectors.

## Main results

* `ComplementaryLemmas.FixedVectors.exists_fixed_frame`: local frames of fixed sections.
* `ComplementaryLemmas.FixedVectors.RealForm.isomorphic` and
  `ComplementaryLemmas.FixedVectors.RealForm.nonempty_iso`: Real bundles are isomorphic if and only if
  their fixed vectors are.
-/

open Bundle KTheory Matrix Topology

noncomputable section

namespace ComplementaryLemmas.FixedVectors

/-- A conjugate-linear involution of `ℂᵏ` has a basis of fixed vectors. -/
theorem exists_fixed_basis {k : ℕ} (σ : (Fin k → ℂ) →ₛₗ[starRingEnd ℂ] (Fin k → ℂ))
    (hσ : ∀ v, σ (σ v) = v) :
    ∃ b : Module.Basis (Fin k) ℂ (Fin k → ℂ), ∀ i, σ (b i) = b i := by
  have h : ⊤ ≤ Submodule.span ℂ {v | σ v = v} := fun v _ => by
    have h₁ : v + σ v ∈ Submodule.span ℂ {v | σ v = v} := Submodule.subset_span <| by
      rw [Set.mem_ofPred, map_add, hσ, add_comm]
    have h₂ : Complex.I • (σ v - v) ∈ Submodule.span ℂ {v | σ v = v} := Submodule.subset_span <| by
      rw [Set.mem_ofPred, LinearMap.map_smulₛₗ, map_sub, hσ, Complex.conj_I, neg_smul, ← smul_neg,
        neg_sub]
    have hv : v = (1 / 2 : ℂ) • (v + σ v) + (Complex.I / 2) • (Complex.I • (σ v - v)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination (v i - σ v i) / 2 * Complex.I_mul_I
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)
  let b := Module.Basis.ofSpan h
  have := Module.Finite.finite_basis b
  refine ⟨b.reindex (Finite.equivFinOfCardEq ((Module.finrank_eq_nat_card_basis b).symm.trans
    (Module.finrank_fin_fun ℂ))), fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset h ⟨_, rfl⟩

variable {X : Type} [TopologicalSpace X]

/-- The conjugation of a fibre over a space with the trivial involution. -/
def fibreConj (ξ : RealBundle (RealSpace.trivial X)) (x : (RealSpace.trivial X).carrier) :
    ξ.bundle.E x →ₛₗ[starRingEnd ℂ] ξ.bundle.E x :=
  ξ.conjMap rfl

theorem fibreConj_fibreConj (ξ : RealBundle (RealSpace.trivial X)) (x) (v : ξ.bundle.E x) :
    fibreConj ξ x (fibreConj ξ x v) = v :=
  ξ.conjMap_conjMap _ _ v

theorem continuous_fibreConj (ξ : RealBundle (RealSpace.trivial X)) :
    Continuous fun p : TotalSpace ℂ ξ.bundle.E =>
      (⟨p.proj, fibreConj ξ p.proj p.snd⟩ : TotalSpace ℂ ξ.bundle.E) :=
  ξ.continuous_conjMap

/-- Near each point a Real bundle over a space with the trivial involution is the product with `ℂᵏ`
and complex conjugation. -/
theorem exists_fixed_frame (ξ : RealBundle (RealSpace.trivial X))
    (x : (RealSpace.trivial X).carrier) :
    ∃ (k : ℕ) (V : Set (RealSpace.trivial X).carrier) (s : Fin k → ∀ y, ξ.bundle.E y)
      (g : ∀ y, ξ.bundle.E y →ₗ[ℂ] (Fin k → ℂ)), IsOpen V ∧ x ∈ V ∧
      (∀ i y, fibreConj ξ y (s i y) = s i y) ∧
      (∀ y ∈ V, ∀ v, ∑ i, g y v i • s i y = v) ∧
      (∀ y ∈ V, ∀ c : Fin k → ℂ, g y (∑ i, c i • s i y) = c) ∧
      ContinuousOn (fun p : TotalSpace ℂ ξ.bundle.E => g p.proj p.snd) (TotalSpace.proj ⁻¹' V) ∧
      ContinuousOn (fun q : (RealSpace.trivial X).carrier × (Fin k → ℂ) =>
        (⟨q.1, ∑ i, q.2 i • s i q.1⟩ : TotalSpace ℂ ξ.bundle.E)) (V ×ˢ Set.univ) := by
  obtain ⟨k, U, f, g, hU, hx, hfg, hgf, hf, hg, hf'⟩ := FreeFermion.exists_frame ξ.bundle x
  let τ := fibreConj ξ
  have hτ y v : τ y (τ y v) = v := fibreConj_fibreConj ξ y v
  let σ : (Fin k → ℂ) →ₛₗ[starRingEnd ℂ] (Fin k → ℂ) :=
    { toFun := fun w => g x (τ x (f x w))
      map_add' := fun v w => by rw [map_add, map_add, map_add]
      map_smul' := fun c w => by rw [map_smul, LinearMap.map_smulₛₗ, map_smul] }
  obtain ⟨b, hb⟩ := exists_fixed_basis σ fun v => by
    change g x (τ x (f x (g x (τ x (f x v))))) = v
    rw [hfg x hx, hτ, hgf x hx]
  let s (i : Fin k) y : ξ.bundle.E y := (1 / 2 : ℂ) • (f y (b i) + τ y (f y (b i)))
  have hs i y : τ y (s i y) = s i y := by
    rw [LinearMap.map_smulₛₗ, map_add, hτ, add_comm, map_div₀, map_one, map_ofNat]
  let M y : Matrix (Fin k) (Fin k) ℂ := .of fun i j => g y (s j y) i
  have hM y (c : Fin k → ℂ) : g y (∑ i, c i • s i y) = M y *ᵥ c := by
    ext i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      M, of_apply, mul_comm]
  have hg' (j : Fin k) {y} (hy : y ∈ U) :
      g y (s j y) = (1 / 2 : ℂ) • (b j + g y (τ y (f y (b j)))) := by
    rw [map_smul, map_add, hgf y hy]
  have hMc : ContinuousOn M U := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have h : ContinuousOn (fun y => g y (τ y (f y (b j)))) U :=
      hg.comp ((continuous_fibreConj ξ).comp_continuousOn (hf (b j))) fun _ hy => hy
    exact (continuous_apply i).comp_continuousOn
      (((continuousOn_const.add h).const_smul (1 / 2 : ℂ)).congr fun y hy => hg' j hy)
  have hMx : (M x).det ≠ 0 := by
    have h : M x = (Pi.basisFun ℂ (Fin k)).toMatrix b := by
      ext i j
      have hj : g x (τ x (f x (b j))) = b j := hb j
      rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      change g x (s j x) i = b j i
      rw [hg' j hx, hj, ← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [h, ← Module.Basis.det_apply]
    exact ((Pi.basisFun ℂ (Fin k)).isUnit_det b).ne_zero
  have hu {y} (hy : y ∈ U ∩ (fun y => (M y).det) ⁻¹' {0}ᶜ) : IsUnit (M y).det := .mk0 _ hy.2
  refine ⟨k, U ∩ (fun y => (M y).det) ⁻¹' {0}ᶜ, s, fun y => (M y)⁻¹.mulVecLin ∘ₗ g y,
    ((Continuous.matrix_det continuous_id).comp_continuousOn hMc).isOpen_inter_preimage hU
      isOpen_compl_singleton,
    ⟨hx, hMx⟩, hs, fun y hy v => ?_, fun y hy c => ?_, ?_, ?_⟩
  · rw [← hfg y hy.1 (∑ i, _), hM]
    change f y (M y *ᵥ ((M y)⁻¹ *ᵥ g y v)) = v
    rw [mulVec_mulVec, mul_nonsing_inv _ (hu hy), one_mulVec, hfg y hy.1]
  · change (M y)⁻¹ *ᵥ g y (∑ i, c i • s i y) = c
    rw [hM, mulVec_mulVec, nonsing_inv_mul _ (hu hy), one_mulVec]
  · have hM' := hMc.mono (Set.inter_subset_left (t := (fun y => (M y).det) ⁻¹' {0}ᶜ))
    have hi : ContinuousOn (fun y => (M y)⁻¹) (U ∩ (fun y => (M y).det) ⁻¹' {0}ᶜ) := by
      simp only [inv_def, Ring.inverse_eq_inv']
      exact (((Continuous.matrix_det continuous_id).comp_continuousOn hM').inv₀ fun _ hy =>
        hy.2).smul ((Continuous.matrix_adjugate continuous_id).comp_continuousOn hM')
    exact (Continuous.matrix_mulVec continuous_fst continuous_snd).comp_continuousOn
      ((hi.comp ξ.bundle.continuous_proj.continuousOn fun _ hp => hp).prodMk
        (hg.mono fun _ hp => hp.1))
  · refine ContinuousOn.congr (f := fun q => ⟨q.1, f q.1 (M q.1 *ᵥ q.2)⟩) ?_ fun q hq => ?_
    · exact hf'.comp (continuousOn_fst.prodMk
        ((Continuous.matrix_mulVec continuous_fst continuous_snd).comp_continuousOn
          ((hMc.comp continuousOn_fst fun _ hq => hq.1.1).prodMk continuousOn_snd)))
        fun q hq => ⟨hq.1.1, trivial⟩
    · exact congrArg (TotalSpace.mk q.1) (by rw [← hM, hfg _ hq.1.1])

/-- Continuity into the total space is continuity of the coordinates in local frames. -/
theorem continuous_of_coords {B : Type} {Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {α : ComplexVectorBundle B} {q : Z → B} (hq : Continuous q) {v : ∀ z, α.E (q z)}
    (h : ∀ (k : ℕ) (U : Set B) (g : ∀ y, α.E y →ₗ[ℂ] (Fin k → ℂ)),
      ContinuousOn (fun p : TotalSpace ℂ α.E => g p.proj p.snd) (TotalSpace.proj ⁻¹' U) →
        ContinuousOn (fun z => g (q z) (v z)) (q ⁻¹' U)) :
    Continuous fun z => (⟨q z, v z⟩ : TotalSpace ℂ α.E) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨k, U, f, g, hU, hx, hfg, -, -, hg, hf⟩ := FreeFermion.exists_frame α (q z)
  have hn : q ⁻¹' U ∈ 𝓝 z := (hU.preimage hq).mem_nhds hx
  have hc : ContinuousOn (fun z => (⟨q z, f (q z) (g (q z) (v z))⟩ : TotalSpace ℂ α.E)) (q ⁻¹' U) :=
    hf.comp (hq.continuousOn.prodMk (h k U g hg)) fun z hz => ⟨hz, trivial⟩
  refine (hc.continuousAt hn).congr (Filter.mem_of_superset hn fun y hy => ?_)
  exact congrArg (TotalSpace.mk (q y)) (hfg _ hy _)

/-- Sums in the fibres are continuous. -/
theorem continuous_add_fibre {B : Type} {Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {α : ComplexVectorBundle B} {q : Z → B} {v w : ∀ z, α.E (q z)}
    (hv : Continuous fun z => (⟨q z, v z⟩ : TotalSpace ℂ α.E))
    (hw : Continuous fun z => (⟨q z, w z⟩ : TotalSpace ℂ α.E)) :
    Continuous fun z => (⟨q z, v z + w z⟩ : TotalSpace ℂ α.E) :=
  continuous_of_coords (α.continuous_proj.comp hv) fun k U g hg => by
    simp only [map_add]
    exact (hg.comp hv.continuousOn fun _ hz => hz).add (hg.comp hw.continuousOn fun _ hz => hz)

/-- Multiples in the fibres are continuous. -/
theorem continuous_smul_fibre {B : Type} {Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {α : ComplexVectorBundle B} {q : Z → B} {v : ∀ z, α.E (q z)} (c : ℂ)
    (hv : Continuous fun z => (⟨q z, v z⟩ : TotalSpace ℂ α.E)) :
    Continuous fun z => (⟨q z, c • v z⟩ : TotalSpace ℂ α.E) :=
  continuous_of_coords (α.continuous_proj.comp hv) fun k U g hg => by
    simp only [map_smul]
    exact (hg.comp hv.continuousOn fun _ hz => hz).const_smul c

/-- `ξ` is the complexification of the family `E` of real vector spaces: `E` consists of the fixed
vectors of `ξ`. -/
structure RealForm (ξ : RealBundle (RealSpace.trivial X)) (F : Type)
    (E : (RealSpace.trivial X).carrier → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] where
  /-- The inclusion of the real vectors. -/
  incl (x : (RealSpace.trivial X).carrier) : E x →ₗ[ℝ] ξ.bundle.E x
  injective (x) : Function.Injective (incl x)
  /-- The real vectors are the fixed ones. -/
  mem_range_iff (x) (v : ξ.bundle.E x) :
    v ∈ LinearMap.range (incl x) ↔ fibreConj ξ x v = v
  isInducing : IsInducing fun p : TotalSpace F E =>
    (⟨p.proj, incl p.proj p.snd⟩ : TotalSpace ℂ ξ.bundle.E)

namespace RealForm

variable {ξ ξ' : RealBundle (RealSpace.trivial X)} {F F' : Type}
  {E E' : (RealSpace.trivial X).carrier → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] (R : RealForm ξ F E) (R' : RealForm ξ' F' E')

theorem fibreConj_incl (x) (a : E x) : fibreConj ξ x (R.incl x a) = R.incl x a :=
  (R.mem_range_iff x _).1 ⟨a, rfl⟩

/-- The real part of a vector. -/
def re (x : (RealSpace.trivial X).carrier) (v : ξ.bundle.E x) : E x :=
  (LinearEquiv.ofInjective (R.incl x) (R.injective x)).symm
    ⟨(1 / 2 : ℂ) • (v + fibreConj ξ x v), (R.mem_range_iff x _).2 <| by
      rw [LinearMap.map_smulₛₗ, map_add, fibreConj_fibreConj, add_comm, map_div₀, map_one,
        map_ofNat]⟩

theorem incl_re (x) (v : ξ.bundle.E x) :
    R.incl x (R.re x v) = (1 / 2 : ℂ) • (v + fibreConj ξ x v) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (R.incl x) (R.injective x)).apply_symm_apply _)

theorem re_incl (x) (a : E x) : R.re x (R.incl x a) = a :=
  R.injective x <| by
    rw [incl_re, fibreConj_incl, ← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero,
      one_smul]

theorem continuous_re :
    Continuous fun p : TotalSpace ℂ ξ.bundle.E => (⟨p.proj, R.re p.proj p.snd⟩ : TotalSpace F E) :=
  R.isInducing.continuous_iff.2 <| by
    have h := continuous_smul_fibre (1 / 2) (continuous_add_fibre (α := ξ.bundle)
      (v := fun p : TotalSpace ℂ ξ.bundle.E => p.snd) continuous_id (continuous_fibreConj ξ))
    exact h.congr fun p => congrArg (TotalSpace.mk p.proj) (R.incl_re _ _).symm

theorem incl_smul (x) (r : ℝ) (a : E x) : R.incl x (r • a) = (r : ℂ) • R.incl x a :=
  map_smul _ _ _

theorem re_parts (x) (a b : E x) : R.re x (R.incl x a + Complex.I • R.incl x b) = a :=
  R.injective x <| by
    rw [incl_re, map_add, LinearMap.map_smulₛₗ, fibreConj_incl, fibreConj_incl, Complex.conj_I]
    module

theorem re_neg_I_smul (x) (a b : E x) :
    R.re x (-Complex.I • (R.incl x a + Complex.I • R.incl x b)) = b := by
  have h : -Complex.I • (R.incl x a + Complex.I • R.incl x b) =
      R.incl x b + Complex.I • R.incl x (-a) := by
    rw [map_neg]
    match_scalars
    · ring
    · linear_combination -Complex.I_mul_I
  rw [h, re_parts]

theorem exists_parts (x) (v : ξ.bundle.E x) : ∃ a b, R.incl x a + Complex.I • R.incl x b = v := by
  refine ⟨R.re x v, R.re x (-Complex.I • v), ?_⟩
  rw [incl_re, incl_re, LinearMap.map_smulₛₗ, map_neg, Complex.conj_I]
  match_scalars
  · linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I
  · linear_combination (1 / 2 : ℂ) * Complex.I_mul_I

theorem smul_parts (x) (c : ℂ) (a b : E x) : c • (R.incl x a + Complex.I • R.incl x b) =
    R.incl x (c.re • a - c.im • b) + Complex.I • R.incl x (c.re • b + c.im • a) := by
  rw [map_sub, map_add, incl_smul, incl_smul, incl_smul, incl_smul]
  match_scalars
  · linear_combination -Complex.re_add_im c
  · linear_combination c.im * Complex.I_mul_I - Complex.I * Complex.re_add_im c

theorem fibreConj_parts (x) (a b : E x) :
    fibreConj ξ x (R.incl x a + Complex.I • R.incl x b) =
      R.incl x a + Complex.I • R.incl x (-b) := by
  rw [map_add, LinearMap.map_smulₛₗ, fibreConj_incl, fibreConj_incl, Complex.conj_I, map_neg,
    neg_smul, smul_neg]

/-- The complex linear extension of a map of the real vectors. -/
def extend {x : (RealSpace.trivial X).carrier} (h : E x →ₗ[ℝ] E' x) :
    ξ.bundle.E x →ₗ[ℂ] ξ'.bundle.E x :=
  have hp (a b : E x) : R'.incl x (h (R.re x (R.incl x a + Complex.I • R.incl x b))) +
      Complex.I • R'.incl x (h (R.re x (-Complex.I • (R.incl x a + Complex.I • R.incl x b)))) =
      R'.incl x (h a) + Complex.I • R'.incl x (h b) := by
    rw [re_parts, re_neg_I_smul]
  { toFun := fun v =>
      R'.incl x (h (R.re x v)) + Complex.I • R'.incl x (h (R.re x (-Complex.I • v)))
    map_add' := fun v w => by
      obtain ⟨a, b, rfl⟩ := R.exists_parts x v
      obtain ⟨a', b', rfl⟩ := R.exists_parts x w
      have hs : R.incl x a + Complex.I • R.incl x b + (R.incl x a' + Complex.I • R.incl x b') =
          R.incl x (a + a') + Complex.I • R.incl x (b + b') := by
        rw [map_add, map_add]
        module
      rw [hs, hp, hp, hp, map_add, map_add, map_add, map_add]
      module
    map_smul' := fun c v => by
      obtain ⟨a, b, rfl⟩ := R.exists_parts x v
      rw [smul_parts, hp, hp, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
        RingHom.id_apply, smul_parts] }

theorem extend_parts {x} (h : E x →ₗ[ℝ] E' x) (a b : E x) :
    R.extend R' h (R.incl x a + Complex.I • R.incl x b) =
      R'.incl x (h a) + Complex.I • R'.incl x (h b) := by
  change R'.incl x (h (R.re x _)) + Complex.I • R'.incl x (h (R.re x _)) = _
  rw [re_parts, re_neg_I_smul]

theorem continuous_extend {h : ∀ x, E x →ₗ[ℝ] E' x}
    (hh : Continuous fun p : TotalSpace F E => (⟨p.proj, h p.proj p.snd⟩ : TotalSpace F' E')) :
    Continuous fun p : TotalSpace ℂ ξ.bundle.E =>
      (⟨p.proj, R.extend R' (h p.proj) p.snd⟩ : TotalSpace ℂ ξ'.bundle.E) := by
  have hr := R'.isInducing.continuous.comp (hh.comp R.continuous_re)
  exact continuous_add_fibre hr (continuous_smul_fibre Complex.I
    (hr.comp (continuous_smul_fibre (-Complex.I) (α := ξ.bundle)
      (v := fun p : TotalSpace ℂ ξ.bundle.E => p.snd) continuous_id)))

include R R' in
/-- Real bundles with isomorphic real vectors are isomorphic. -/
theorem isomorphic (h : VectorBundleIso ℝ F E F' E') : ξ.Isomorphic ξ' := by
  refine ⟨fun x => .ofLinearMap (R.extend R' (h.fiberEquiv x).toLinearMap)
      (R'.extend R (h.fiberEquiv x).symm.toLinearMap) (LinearMap.ext fun v => ?_)
      (LinearMap.ext fun v => ?_),
    R.continuous_extend R' (h := fun x => (h.fiberEquiv x).toLinearMap) h.continuous_toFun,
    R'.continuous_extend R (h := fun x => (h.fiberEquiv x).symm.toLinearMap) h.continuous_invFun,
    fun {x y} e v => ?_⟩
  · obtain ⟨a, b, rfl⟩ := R'.exists_parts x v
    simp [extend_parts]
  · obtain ⟨a, b, rfl⟩ := R.exists_parts x v
    simp [extend_parts]
  · have e' : y = x := e
    subst e'
    obtain ⟨a, b, rfl⟩ := R.exists_parts y v
    change R.extend R' _ (fibreConj ξ y _) = fibreConj ξ' y (R.extend R' _ _)
    rw [fibreConj_parts, extend_parts, extend_parts, fibreConj_parts, map_neg]

theorem incl_re_of_fixed {x} {v : ξ.bundle.E x} (h : fibreConj ξ x v = v) :
    R.incl x (R.re x v) = v := by
  rw [incl_re, h, ← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

include R R' in
/-- Isomorphic Real bundles have isomorphic real vectors. -/
theorem nonempty_iso (h : ξ.Isomorphic ξ') : Nonempty (VectorBundleIso ℝ F E F' E') := by
  obtain ⟨k, k₁, k₂, k₃⟩ := h
  have hk (x) (a : E x) : R'.incl x (R'.re x (k x (R.incl x a))) = k x (R.incl x a) :=
    R'.incl_re_of_fixed ((k₃ (x := x) rfl _).symm.trans (congrArg (k x) (R.fibreConj_incl x a)))
  have hk' (x) (a : E' x) :
      R.incl x (R.re x ((k x).symm (R'.incl x a))) = (k x).symm (R'.incl x a) :=
    R.incl_re_of_fixed <| (k x).injective <| (k₃ (x := x) rfl _).trans <| by
      rw [(k x).apply_symm_apply]
      exact R'.fibreConj_incl x a
  exact ⟨{
    fiberEquiv := fun x =>
      { toFun := fun a => R'.re x (k x (R.incl x a))
        map_add' := fun a b => R'.injective x <| by
          rw [hk, map_add (R'.incl x), hk, hk, map_add, map_add]
        map_smul' := fun r a => R'.injective x <| by
          rw [hk, incl_smul, RingHom.id_apply, incl_smul, hk, map_smul]
        invFun := fun a => R.re x ((k x).symm (R'.incl x a))
        left_inv := fun a => by
          beta_reduce
          rw [hk, (k x).symm_apply_apply, re_incl]
        right_inv := fun a => by
          beta_reduce
          rw [hk', (k x).apply_symm_apply, re_incl] }
    continuous_toFun := R'.isInducing.continuous_iff.2 <|
      (k₁.comp R.isInducing.continuous).congr fun p => congrArg (TotalSpace.mk _) (hk _ _).symm
    continuous_invFun := R.isInducing.continuous_iff.2 <|
      (k₂.comp R'.isInducing.continuous).congr fun p => congrArg (TotalSpace.mk _) (hk' _ _).symm }⟩

/-- The real vectors of a sum. -/
def prod : RealForm (ξ.whitneySum ξ') (F × F') (E ×ᵇ E') where
  incl x := (R.incl x).prodMap (R'.incl x)
  injective x := (R.injective x).prodMap (R'.injective x)
  mem_range_iff x v := Iff.trans
    ⟨fun ⟨a, ha⟩ => ⟨⟨a.1, congrArg Prod.fst ha⟩, ⟨a.2, congrArg Prod.snd ha⟩⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨(a, b), Prod.ext ha hb⟩⟩
    ((and_congr (R.mem_range_iff x v.1) (R'.mem_range_iff x v.2)).trans
      ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩)
  isInducing := (RealBundle.sum_isInducing ξ.bundle ξ'.bundle).of_comp_iff.1 <|
    (R.isInducing.prodMap R'.isInducing).comp (FiberBundle.Prod.isInducing_diag F E F' E')

end RealForm

/-- The real vector bundle of the fixed vectors of a Real bundle. -/
def fixedBundle (ξ : RealBundle (RealSpace.trivial X)) :
    RealVectorBundle (RealSpace.trivial X).carrier :=
  let E (x : (RealSpace.trivial X).carrier) : Submodule ℝ (ξ.bundle.E x) :=
    { carrier := {v | fibreConj ξ x v = v}
      add_mem' := fun {v w} hv hw =>
        (map_add (fibreConj ξ x) v w).trans (congrArg₂ (· + ·) hv hw)
      zero_mem' := map_zero _
      smul_mem' := fun c v hv => (LinearMap.map_smulₛₗ (fibreConj ξ x) (c : ℂ) v).trans
        (congrArg₂ (· • ·) (Complex.conj_ofReal c) hv) }
  letI : TopologicalSpace (TotalSpace ℝ fun x => E x) := .induced
    (fun p => (⟨p.proj, p.snd⟩ : TotalSpace ℂ ξ.bundle.E)) inferInstance
  have hi : IsInducing fun p : TotalSpace ℝ fun x => E x =>
    (⟨p.proj, p.snd⟩ : TotalSpace ℂ ξ.bundle.E) := .induced _
  { E := fun x => E x
    continuous_proj := ξ.bundle.continuous_proj.comp hi.continuous
    locallyTrivial := fun x => by
      obtain ⟨k, V, s, g, hV, hx, hs, hsg, hgs, hg, hc⟩ := exists_fixed_frame ξ x
      refine ⟨Fin k → ℝ, inferInstance, inferInstance, inferInstance, V,
        fun y =>
          { toFun := fun v i => (g y v i).re
            map_add' := fun v w => funext fun i =>
              congrArg Complex.re (congrFun (map_add (g y) v.1 w.1) i)
            map_smul' := fun r v => funext fun i =>
              (congrArg Complex.re (congrFun (map_smul (g y) (r : ℂ) v.1) i)).trans
                (Complex.re_ofReal_mul r _) },
        fun y =>
          { toFun := fun c => ⟨∑ i, (c i : ℂ) • s i y, by
              refine (map_sum (fibreConj ξ y) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
              rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, hs]⟩
            map_add' := fun v w => Subtype.ext <| by
              simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun r v => Subtype.ext <| by
              simp [Finset.smul_sum, mul_smul] },
        hV, hx, fun y hy v => ?_, fun y hy w => ?_, ?_, ?_⟩
      · have hv : (fun i => starRingEnd ℂ (g y v.1 i)) = g y v.1 := by
          rw [← hgs y hy fun i => starRingEnd ℂ (g y v.1 i)]
          refine congrArg (g y) (Eq.trans ?_ v.2)
          conv_rhs => rw [← hsg y hy v.1, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smulₛₗ, hs]
        refine Subtype.ext ?_
        change ∑ i, ((g y v.1 i).re : ℂ) • s i y = v.1
        exact (Finset.sum_congr rfl fun i _ => congrArg (· • s i y)
          (Complex.conj_eq_iff_re.1 (congrFun hv i))).trans (hsg y hy v.1)
      · exact funext fun i => (congrArg Complex.re (congrFun (hgs y hy _) i)).trans
          (Complex.ofReal_re _)
      · refine (ξ.bundle.continuous_proj.comp hi.continuous).continuousOn.prodMk
          (continuousOn_pi.2 fun i => ?_)
        exact (Complex.continuous_re.comp (continuous_apply i)).comp_continuousOn
          (hg.comp hi.continuous.continuousOn fun _ hp => hp)
      · refine hi.continuousOn_iff.2 (hc.comp (continuous_fst.prodMk (continuous_pi fun i =>
          Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd))).continuousOn
            fun q hq => ⟨hq.1, trivial⟩) }

/-- The fixed vectors are the real vectors. -/
def fixedForm (ξ : RealBundle (RealSpace.trivial X)) : RealForm ξ ℝ (fixedBundle ξ).E where
  incl _ := Submodule.subtype _
  injective _ := Subtype.val_injective
  mem_range_iff _ v := ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun h => ⟨⟨v, h⟩, rfl⟩⟩
  isInducing := .induced _

end ComplementaryLemmas.FixedVectors
