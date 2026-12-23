import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.Filtered
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Quasi-isomorphisms of modules with differentials

A map between modules with differentials is a quasi-isomorphism if it is bijective on homology; its
cone is then exact. Such maps stay quasi-isomorphisms after the tensor product with a graded flat
module, up to terms of high degree, if the differentials are changed by terms of higher degree.
-/

open TensorProduct

namespace ComplementaryLemmas.KoszulDuality

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- A map between modules with differentials that is injective and surjective on homology. -/
structure IsQuasiIso (d : M →ₗ[R] M) (d' : M' →ₗ[R] M') (f : M →ₗ[R] M') : Prop where
  /-- A cycle is a boundary if its image is one. -/
  injective (x : M) : d x = 0 → f x ∈ LinearMap.range d' → x ∈ LinearMap.range d
  /-- Every cycle is the image of one, up to boundaries. -/
  surjective (y : M') : d' y = 0 → ∃ x, d x = 0 ∧ y - f x ∈ LinearMap.range d'

/-- The differential of the cone of a map. -/
def coneD (d : M →ₗ[R] M) (d' : M' →ₗ[R] M') (f : M →ₗ[R] M') : M × M' →ₗ[R] M × M' :=
  (-d ∘ₗ LinearMap.fst R M M').prod (f ∘ₗ LinearMap.fst R M M' + d' ∘ₗ LinearMap.snd R M M')

variable {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'} {f : M →ₗ[R] M'}

@[simp]
theorem coneD_apply (x : M) (y : M') : coneD d d' f (x, y) = (-d x, f x + d' y) :=
  rfl

/-- The differential of the cone has square zero. -/
theorem coneD_comp_coneD (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (hf : f ∘ₗ d = d' ∘ₗ f) :
    coneD d d' f ∘ₗ coneD d d' f = 0 := by
  refine LinearMap.ext fun ⟨x, y⟩ => ?_
  have h₁ : d (d x) = 0 := LinearMap.congr_fun hd x
  have h₂ : d' (d' y) = 0 := LinearMap.congr_fun hd' y
  have h₃ : f (d x) = d' (f x) := LinearMap.congr_fun hf x
  simp [h₁, h₂, h₃]

/-- **A map is a quasi-isomorphism exactly when its cone is exact.** -/
theorem isQuasiIso_iff_exact (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (hf : f ∘ₗ d = d' ∘ₗ f) :
    IsQuasiIso d d' f ↔ Function.Exact (coneD d d' f) (coneD d d' f) := by
  have h₂ (x : M) : d (d x) = 0 := LinearMap.congr_fun hd x
  have h₂' (y : M') : d' (d' y) = 0 := LinearMap.congr_fun hd' y
  have h₃ (x : M) : f (d x) = d' (f x) := LinearMap.congr_fun hf x
  refine ⟨fun h => LinearMap.exact_of_comp_of_mem_range (coneD_comp_coneD hd hd' hf) ?_,
    fun h => ⟨fun x hx ⟨y, hy⟩ => ?_, fun y hy => ?_⟩⟩
  · rintro ⟨x, y⟩ hxy
    rw [coneD_apply, Prod.mk_eq_zero, neg_eq_zero] at hxy
    obtain ⟨u, rfl⟩ := h.injective x hxy.1 ⟨-y, by
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hxy.2).symm⟩
    obtain ⟨x, hx, v, hv⟩ := h.surjective (y + f u) (by rw [map_add, ← h₃, add_comm, hxy.2])
    refine ⟨(x - u, v), Prod.ext ?_ ?_⟩
    · simp [hx]
    · simp [hv]
  · obtain ⟨⟨u, v⟩, huv⟩ := (h (x, -y)).1 (by simp [hx, hy])
    exact ⟨-u, by simpa using congrArg Prod.fst huv⟩
  · obtain ⟨⟨u, v⟩, huv⟩ := (h (0, y)).1 (by simp [hy])
    refine ⟨u, by simpa using congrArg Prod.fst huv, v, ?_⟩
    rw [eq_sub_iff_add_eq, add_comm]
    exact congrArg Prod.snd huv

/-- A map is a quasi-isomorphism if all cycles of its cone are boundaries. -/
theorem isQuasiIso_of_forall (h : ∀ x y, d x = 0 → f x + d' y = 0 →
    ∃ u v, x + d u = 0 ∧ y - (f u + d' v) = 0) : IsQuasiIso d d' f where
  injective x hx hfx := by
    obtain ⟨y, hy⟩ := hfx
    obtain ⟨u, -, hu, -⟩ := h x (-y) hx (by rw [map_neg, hy, add_neg_cancel])
    exact ⟨-u, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hu).symm⟩
  surjective y hy := by
    obtain ⟨u, v, hu, hv⟩ := h 0 y (map_zero d) (by rw [map_zero, hy, add_zero])
    exact ⟨u, by rwa [zero_add] at hu, v, by rw [eq_sub_iff_add_eq', ← sub_eq_zero.1 hv]⟩

/-- A unit multiple of a linear map has the same range. -/
theorem mem_range_smul_iff {r : R} (hr : IsUnit r) {x : M} :
    x ∈ LinearMap.range (r • d) ↔ x ∈ LinearMap.range d := by
  refine ⟨fun hx => LinearMap.range_smul_le_range d r hx, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨a, ha⟩ := hr.exists_right_inv
  exact ⟨a • y, by rw [LinearMap.smul_apply, map_smul, smul_smul, ha, one_smul, hy]⟩

/-- A quasi-isomorphism stays one if both differentials are multiplied by a unit. -/
theorem IsQuasiIso.smul (h : IsQuasiIso d d' f) {r : R} (hr : IsUnit r) :
    IsQuasiIso (r • d) (r • d') f where
  injective x hx hfx := (mem_range_smul_iff hr).2
    (h.injective x (hr.smul_eq_zero.1 hx) ((mem_range_smul_iff hr).1 hfx))
  surjective y hy := (h.surjective y (hr.smul_eq_zero.1 hy)).imp fun _ hx =>
    ⟨hr.smul_eq_zero.2 hx.1, (mem_range_smul_iff hr).2 hx.2⟩

/-- A quasi-isomorphism stays one after restriction of scalars. -/
theorem IsQuasiIso.restrictScalars (k : Type*) [CommRing k] [Algebra k R] [Module k M]
    [IsScalarTower k R M] [Module k M'] [IsScalarTower k R M'] (h : IsQuasiIso d d' f) :
    IsQuasiIso (d.restrictScalars k) (d'.restrictScalars k) (f.restrictScalars k) :=
  ⟨h.injective, h.surjective⟩

variable {S : Type*} [AddCommGroup S] [Module R S] {𝒮 : ℕ → Submodule R S}

/-- Maps of the second factor preserve bounds for the degree. -/
theorem lTensor_mem_degreesGE (g : M →ₗ[R] M') {p : ℕ} {x : S ⊗[R] M} (hx : x ∈ degreesGE M 𝒮 p) :
    g.lTensor S x ∈ degreesGE M' 𝒮 p :=
  map_mem_of_tmul (fun _ hq _ hs c => tmul_mem_degreesGE hq hs (g c)) hx

/-- **Quasi-isomorphisms up to terms of high degree.** A map that is a quasi-isomorphism in each
degree of a graded flat module is one on the tensor products, up to terms of high degree. -/
theorem exists_mem_degreesGE_of_isQuasiIso [Module.Flat R S] (hS : DirectSum.IsInternal 𝒮)
    {δ : ℕ → M →ₗ[R] M} {δ' : ℕ → M' →ₗ[R] M'} (hδ : ∀ p, δ p ∘ₗ δ p = 0)
    (hδ' : ∀ p, δ' p ∘ₗ δ' p = 0) (hf : ∀ p, f ∘ₗ δ p = δ' p ∘ₗ f)
    (h : ∀ p, IsQuasiIso (δ p) (δ' p) f) {D : S ⊗[R] M →ₗ[R] S ⊗[R] M}
    {D' : S ⊗[R] M' →ₗ[R] S ⊗[R] M'} (hD : D ∘ₗ D = 0) (hD' : D' ∘ₗ D' = 0)
    (hfD : f.lTensor S ∘ₗ D = D' ∘ₗ f.lTensor S)
    (hDδ : ∀ p, ∀ s ∈ 𝒮 p, ∀ u, D (s ⊗ₜ u) - s ⊗ₜ δ p u ∈ degreesGE M 𝒮 (p + 1))
    (hDδ' : ∀ p, ∀ s ∈ 𝒮 p, ∀ v, D' (s ⊗ₜ v) - s ⊗ₜ δ' p v ∈ degreesGE M' 𝒮 (p + 1))
    {x : S ⊗[R] M} {y : S ⊗[R] M'} (hx : D x = 0) (hxy : f.lTensor S x + D' y = 0) (m : ℕ) :
    ∃ u v, x + D u ∈ degreesGE M 𝒮 m ∧ y - (f.lTensor S u + D' v) ∈ degreesGE M' 𝒮 m := by
  let e := TensorProduct.prodRight R R S M M'
  have he (z : S ⊗[R] (M × M')) : e z =
      ((LinearMap.fst R M M').lTensor S z, (LinearMap.snd R M M').lTensor S z) := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, Prod.mk_zero_zero]
    | tmul s c => rfl
    | add z w hz hw => rw [map_add, map_add, map_add, hz, hw, Prod.mk_add_mk]
  have he' {x : S ⊗[R] M} {y : S ⊗[R] M'} {p : ℕ} (hx : x ∈ degreesGE M 𝒮 p)
      (hy : y ∈ degreesGE M' 𝒮 p) : e.symm (x, y) ∈ degreesGE (M × M') 𝒮 p := by
    have h₁ : e.symm (x, y) =
        (LinearMap.inl R M M').lTensor S x + (LinearMap.inr R M M').lTensor S y := rfl
    exact h₁ ▸ add_mem (lTensor_mem_degreesGE _ hx) (lTensor_mem_degreesGE _ hy)
  let 𝒟 : S ⊗[R] (M × M') →ₗ[R] S ⊗[R] (M × M') :=
    e.symm.toLinearMap ∘ₗ coneD D D' (f.lTensor S) ∘ₗ e.toLinearMap
  have h𝒟 (z : S ⊗[R] (M × M')) : e (𝒟 z) = coneD D D' (f.lTensor S) (e z) :=
    e.apply_symm_apply _
  have h₁ : 𝒟 ∘ₗ 𝒟 = 0 := LinearMap.ext fun z => e.injective (by
    rw [LinearMap.comp_apply, h𝒟, h𝒟, ← LinearMap.comp_apply, coneD_comp_coneD hD hD' hfD]
    simp)
  have h₂ (p : ℕ) (s : S) (hs : s ∈ 𝒮 p) (c : M × M') :
      𝒟 (s ⊗ₜ c) - s ⊗ₜ coneD (δ p) (δ' p) f c ∈ degreesGE (M × M') 𝒮 (p + 1) := by
    obtain ⟨u, v⟩ := c
    have h₃ : 𝒟 (s ⊗ₜ (u, v)) - s ⊗ₜ coneD (δ p) (δ' p) f (u, v) =
        e.symm (-(D (s ⊗ₜ u) - s ⊗ₜ δ p u), D' (s ⊗ₜ v) - s ⊗ₜ δ' p v) := by
      refine e.injective ?_
      rw [map_sub, h𝒟, e.apply_symm_apply]
      exact Prod.ext (by simp [e, tmul_neg, neg_add_eq_sub]) (by simp [e, tmul_add])
    exact h₃ ▸ he' (neg_mem (hDδ p s hs u)) (hDδ' p s hs v)
  obtain ⟨z, hz⟩ := exists_sub_mem_degreesGE hS (fun p => (isQuasiIso_iff_exact (hδ p) (hδ' p)
    (hf p)).1 (h p)) h₁ h₂ (x := e.symm (x, y)) (e.injective (by
      rw [h𝒟, e.apply_symm_apply, coneD_apply, hx, hxy, map_zero, neg_zero, Prod.mk_zero_zero])) m
  have h₄ := lTensor_mem_degreesGE (LinearMap.fst R M M') hz
  have h₅ := lTensor_mem_degreesGE (LinearMap.snd R M M') hz
  have h₆ := he (e.symm (x, y) - 𝒟 z)
  rw [map_sub, h𝒟, e.apply_symm_apply] at h₆
  have h₇ : x + D (e z).1 = _ := (sub_neg_eq_add _ _).symm.trans (congrArg Prod.fst h₆)
  have h₈ : y - (f.lTensor S (e z).1 + D' (e z).2) = _ := congrArg Prod.snd h₆
  exact ⟨(e z).1, (e z).2, h₇ ▸ h₄, h₈ ▸ h₅⟩

end ComplementaryLemmas.KoszulDuality
