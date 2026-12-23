import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.RealPlaces

/-!
# Algebras over a totally real field at the real places

Let `A` be an algebra over a totally real number field `F` and `gᵥ : A → Nᵥ` homomorphisms to real
algebras, one for each real place `v`, that are `v` on `F`. They define a homomorphism from
`A ⊗ ℝ = A ⊗_F (F ⊗ ℝ)` to `∏ᵥ Nᵥ`. It is injective if every `gᵥ` carries a basis of `A` to linearly
independent elements, and its image is described place by place.
-/

open TensorProduct Module

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

/-- An injective homomorphism of monoids that identifies a submonoid with another one. -/
def submonoidEquivOfInjective {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    (hφ : Function.Injective φ) (S : Submonoid M) (T : Submonoid N) (h : ∀ x, φ x ∈ T ↔ x ∈ S)
    (hT : ∀ y ∈ T, ∃ x, φ x = y) : S ≃* T :=
  MulEquiv.ofBijective ((φ.comp S.subtype).codRestrict T fun x => (h x).2 x.2)
    ⟨fun _ _ hxy => Subtype.ext (hφ (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx⟩ := hT y y.2
      exact ⟨⟨x, (h x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩

variable {F A : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Ring A]
  [Algebra F A] {N : (F →+* ℝ) → Type*} [∀ v, Ring (N v)] [∀ v, Algebra ℝ (N v)]
  (g : ∀ v, A →+* N v) (hg : ∀ v c, g v (algebraMap F A c) = algebraMap ℝ _ (v c))

/-- The homomorphism `A ⊗_F (F ⊗ ℝ) → ∏ᵥ Nᵥ` of homomorphisms `gᵥ : A → Nᵥ` that are `v` on `F`. -/
def placesHom : A ⊗[F] (F ⊗[ℚ] ℝ) →+* ∀ v, N v :=
  RingHom.pi fun v =>
    letI : Algebra F (N v) := Algebra.compHom _ v
    (Algebra.TensorProduct.lift (R := F) (S := F) ({ g v with commutes' := hg v } : A →ₐ[F] N v)
      ({ (algebraMap ℝ (N v)).comp ((Pi.evalRingHom (fun _ => ℝ) v).comp
          (realPlaces F ℝ).toRingEquiv.toRingHom) with
        commutes' := fun c => by
          change algebraMap ℝ (N v) (realPlaces F ℝ (c ⊗ₜ 1) v) = algebraMap ℝ (N v) (v c)
          simp } : F ⊗[ℚ] ℝ →ₐ[F] N v)
      fun a y => (Algebra.commutes (realPlaces F ℝ y v) (g v a)).symm).toRingHom

/-- `placesHom` on a pure tensor. -/
@[simp]
theorem placesHom_tmul (a : A) (y : F ⊗[ℚ] ℝ) (v : F →+* ℝ) :
    placesHom g hg (a ⊗ₜ y) v = realPlaces F ℝ y v • g v a := by
  rw [Algebra.smul_def, Algebra.commutes]
  rfl

/-- If every `gᵥ` carries a basis of `A` to linearly independent elements, then `placesHom` is
injective. -/
theorem injective_placesHom {m : Type*} (β : Basis m F A)
    (hβ : ∀ v, LinearIndependent ℝ fun i => g v (β i)) : Function.Injective (placesHom g hg) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left β x
  suffices h : c = 0 by rw [h, Finsupp.sum_zero_index]
  ext i
  refine (realPlaces F ℝ).injective (funext fun v => ?_)
  have h1 : c.sum (fun i t => realPlaces F ℝ t v • g v (β i)) = 0 := by
    have h2 := congrFun hx v
    rw [map_finsuppSum, Finsupp.sum, Finset.sum_apply] at h2
    simpa [Finsupp.sum] using h2
  have h2 := linearIndependent_iff.1 (hβ v)
    (c.mapRange (fun t => realPlaces F ℝ t v) (by simp)) (by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      exact h1)
  simpa using DFunLike.congr_fun h2 i

/-- Elements of `∏ᵥ Nᵥ` with components in the real span of `gᵥ(A')` come from `A' ⊗_F (F ⊗ ℝ)`. -/
theorem exists_placesHom_eq {A' : Type*} [AddCommGroup A'] [Module F A'] (j : A' →ₗ[F] A)
    (y : ∀ v, N v) (hy : ∀ v, y v ∈ Submodule.span ℝ (Set.range fun a => g v (j a))) :
    ∃ x ∈ LinearMap.range (j.rTensor (F ⊗[ℚ] ℝ)), placesHom g hg x = y := by
  classical
  let S : AddSubgroup (∀ v, N v) := (LinearMap.range (j.rTensor (F ⊗[ℚ] ℝ))).toAddSubgroup.map
    (placesHom g hg).toAddMonoidHom
  have hS : ∀ v, ∀ n ∈ Submodule.span ℝ (Set.range fun a => g v (j a)), ∀ t : ℝ,
      Pi.single v (t • n) ∈ S := by
    intro v n hn
    induction hn using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      refine fun t => ⟨_, ⟨a ⊗ₜ (realPlaces F ℝ).symm (Pi.single v t), rfl⟩, funext fun w => ?_⟩
      change placesHom g hg (j a ⊗ₜ (realPlaces F ℝ).symm (Pi.single v t)) w =
        Pi.single v (t • g v (j a)) w
      rw [placesHom_tmul, AlgEquiv.apply_symm_apply]
      rcases eq_or_ne w v with rfl | h
      · rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_smul]
    | zero => intro t; rw [smul_zero, Pi.single_zero]; exact zero_mem _
    | add x y _ _ hx hy => intro t; rw [smul_add, Pi.single_add]; exact add_mem (hx t) (hy t)
    | smul s x _ hx => intro t; rw [smul_smul]; exact hx _
  have h : y ∈ S := by
    rw [← Finset.univ_sum_single y]
    exact sum_mem fun v _ => one_smul ℝ (y v) ▸ hS v _ (hy v) 1
  exact h

/-- For a subspace `A'` of `A`: the elements of `A' ⊗_F (F ⊗ ℝ)` are those whose components lie in
the real span of `gᵥ(A')`. -/
theorem mem_range_rTensor_iff (hinj : Function.Injective (placesHom g hg)) {A' : Type*}
    [AddCommGroup A'] [Module F A'] (j : A' →ₗ[F] A) (x : A ⊗[F] (F ⊗[ℚ] ℝ)) :
    x ∈ LinearMap.range (j.rTensor (F ⊗[ℚ] ℝ)) ↔
      ∀ v, placesHom g hg x v ∈ Submodule.span ℝ (Set.range fun a => g v (j a)) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, rfl⟩ v
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul a t =>
      rw [LinearMap.rTensor_tmul, placesHom_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  · obtain ⟨x', hx', h'⟩ := exists_placesHom_eq g hg j _ h
    exact hinj h' ▸ hx'

end ComplementaryLemmas.ShimuraClassical
