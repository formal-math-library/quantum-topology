/-
Resolutions of outer products and of modules over a tensor product with a split factor.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.LowFinite
import Canon.Lemmas.FloerLinks.Homology.GradedExact
import Canon.Lemmas.FloerLinks.Webster.SimpleOuter
import Canon.Lemmas.GradedModule.OuterProjective
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# Resolutions over a tensor product

An outer product of a module with resolutions of a slope and one of bounded projective dimension
has resolutions of that slope. Over `A ⊗ B`, `B` split, the finite-dimensional modules killed by a
set of `A` then have them as soon as those over `A` have and the finite-dimensional modules over
`B` have bounded projective dimension.

## Main results

* `FloerLinks.Webster.OneRed.isResolvable_outer`
* `FloerLinks.Webster.OneRed.exists_forall_isResolvable_killed`
-/

universe u v

open CategoryTheory Limits GradedModuleCatB

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster.OneRed

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- A finitely generated projective object is a projective module. -/
theorem isFGProjective_of_projective {b : ℤ} (hb : ∀ i < -b, 𝒜 i = ⊥) {m : ℤ}
    {X : GradedModuleCatB 𝒜} [Projective X] (hX : IsLowFinite 𝒜 m X) :
    isFGProjective 𝒜 X := by
  obtain ⟨F, π, hF, -, hπ⟩ := exists_cover_isLowFinite hb X hX
  have : Epi π := ⟨fun g h hgh => hom_ext_apply fun y => by
    obtain ⟨x, rfl⟩ := hπ y
    exact congrArg (fun f : F ⟶ _ => f.1 x) hgh⟩
  have := hF.2
  exact ⟨hX.1, Module.Projective.of_split (Projective.factorThru (𝟙 X) π).1 π.1
    (congrArg Subtype.val (Projective.factorThru_comp (𝟙 X) π))⟩

/-- A finitely generated projective module is resolvable where it vanishes. -/
theorem isResolvable_of_isFGProjective {D n : ℤ} {X : GradedModuleCatB 𝒜}
    (hX : isFGProjective 𝒜 X) (hlow : IsLowFinite 𝒜 n X) :
    FloerLinks.IsResolvable (IsLowFinite 𝒜) D n X := by
  refine ⟨fun n' Y => IsZero Y ∨ isFGProjective 𝒜 Y ∧ IsLowFinite 𝒜 n' Y,
    Or.inr ⟨hX, hlow⟩, fun n' Y hY => ⟨Y, 𝟙 Y, ?_, ?_, inferInstance,
      Or.inl (isZero_kernel_of_mono _)⟩⟩
  · exact hY.elim (fun h => h.projective) fun h => projective_of_isFGProjective h.1
  · exact hY.elim (fun h => isLowFinite_of_isZero n' Y h) fun h => h.2

/-- The outer product lowers bounds by one less than their sum. -/
theorem deg_outer_eq_bot {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ} {m n : ℤ}
    (hM : ∀ j ≤ m, M.deg j = ⊥) (hN : ∀ j ≤ n, N.deg j = ⊥) {j : ℤ} (hj : j ≤ m + n + 1) :
    (outer M N).deg j = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ ht =>
    outer_deg_induction (motive := fun t => t = 0) rfl (fun p q x y hpq hx hy => by
      rcases le_or_gt p m with hp | hp
      · rw [hM p hp, AddSubgroup.mem_bot] at hx
        rw [hx, map_zero, AddMonoidHom.zero_apply]
      · rw [hN q (by omega), AddSubgroup.mem_bot] at hy
        rw [hy, map_zero]) (fun s t hs ht => by rw [hs, ht, add_zero]) ht

/-- The outer product of finitely generated modules that vanish up to `m` and `n` is one that
vanishes up to `m + n + 1`. -/
theorem isLowFinite_outer {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ} {m n : ℤ}
    (hM : IsLowFinite 𝒜 m M) (hN : IsLowFinite ℬ n N) :
    IsLowFinite (Submodule.tensorGrading 𝒜 ℬ) (m + n + 1) (outer M N) :=
  have := hM.1
  have := hN.1
  ⟨finite_outer M N, fun _ hj => deg_outer_eq_bot hM.2 hN.2 hj⟩

/-- The outer product with a fixed right factor. -/
def outerRight (N : GradedModuleCatB ℬ) :
    GradedModuleCatB 𝒜 ⥤ GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ) where
  obj M := outer M N
  map f := outerMap f (𝟙 N)
  map_id M := outerMap_id M N
  map_comp f g := (congrArg (outerMap (f ≫ g)) (Category.id_comp (𝟙 N)).symm).trans
    (outerMap_comp f g (𝟙 N) (𝟙 N))

/-- The outer product with a fixed left factor. -/
def outerLeft (M : GradedModuleCatB 𝒜) :
    GradedModuleCatB ℬ ⥤ GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ) where
  obj N := outer M N
  map g := outerMap (𝟙 M) g
  map_id N := outerMap_id M N
  map_comp f g := (congrArg (outerMap · (f ≫ g)) (Category.id_comp (𝟙 M)).symm).trans
    (outerMap_comp (𝟙 M) (𝟙 M) f g)

instance (N : GradedModuleCatB ℬ) : (outerRight (𝒜 := 𝒜) N).Additive where
  map_add := outerMap_add_left _ _ _

instance (M : GradedModuleCatB 𝒜) : (outerLeft (ℬ := ℬ) M).Additive where
  map_add := outerMap_add_right _ _ _

/-- Over a field the outer product with a fixed right factor is exact. -/
theorem preservesFinite_outerRight (N : GradedModuleCatB ℬ) :
    PreservesFiniteLimits (outerRight (𝒜 := 𝒜) N) ∧
      PreservesFiniteColimits (outerRight (𝒜 := 𝒜) N) :=
  preservesFinite_gradedModule _ fun f g hf hex hg =>
    ⟨Module.Flat.rTensor_preserves_injective_linearMap (M := Base N) (Base.map f) hf,
      fun y hy => (rTensor_exact (Base N) (f := Base.map f) (g := Base.map g)
        (fun y => hex y) hg y).1 hy,
      LinearMap.rTensor_surjective (Base N) (g := Base.map g) hg⟩

/-- Over a field the outer product with a fixed left factor is exact. -/
theorem preservesFinite_outerLeft (M : GradedModuleCatB 𝒜) :
    PreservesFiniteLimits (outerLeft (ℬ := ℬ) M) ∧
      PreservesFiniteColimits (outerLeft (ℬ := ℬ) M) :=
  preservesFinite_gradedModule _ fun f g hf hex hg =>
    ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := Base M) (Base.map f) hf,
      fun y hy => (lTensor_exact (Base M) (f := Base.map f) (g := Base.map g)
        (fun y => hex y) hg y).1 hy,
      LinearMap.lTensor_surjective (Base M) (g := Base.map g) hg⟩

/-- **Outer products.** The outer product of a resolvable module and a finitely generated one of
finite projective dimension is resolvable. -/
theorem isResolvable_outer [IsNoetherianRing B] {bA bB : ℤ} (hbA : ∀ i < -bA, 𝒜 i = ⊥)
    (hbB0 : 0 ≤ bB) (hbB : ∀ i < -bB, ℬ i = ⊥) {D : ℤ} (hD : 0 ≤ D) (d : ℕ) {m l : ℤ}
    {X : GradedModuleCatB 𝒜} {Y : GradedModuleCatB ℬ}
    (hX : FloerLinks.IsResolvable (IsLowFinite 𝒜) D m X) (hY : IsLowFinite ℬ l Y)
    (hpd : HasProjectiveDimensionLT (ModuleCat.of B Y) (d + 1)) :
    FloerLinks.IsResolvable (IsLowFinite (Submodule.tensorGrading 𝒜 ℬ)) D
      (m + l + 1 - d * (D + bB)) (outer X Y) := by
  have hY' := isResolvable_of_hasProjectiveDimensionLT hbB0 hbB hD d hY hpd
  have := (preservesFinite_outerRight (𝒜 := 𝒜) Y).1
  have := (preservesFinite_outerRight (𝒜 := 𝒜) Y).2
  rw [show m + l + 1 - d * (D + bB) = m - (d * (D + bB) - l - 1) by ring]
  refine IsResolvable.map isLowFinite_biprod isLowFinite_of_isZero (outerRight Y)
    (fun n P hP hlow => ?_) hX
  have hP' := isFGProjective_of_projective hbA hlow
  have := (preservesFinite_outerLeft (ℬ := ℬ) P).1
  have := (preservesFinite_outerLeft (ℬ := ℬ) P).2
  rw [show n - (d * (D + bB) - l - 1) = l - d * (D + bB) - (-n - 1) by ring]
  refine IsResolvable.map isLowFinite_biprod isLowFinite_of_isZero (outerLeft P)
    (fun n' Q hQ hQlow => ?_) hY'
  rw [show n' - (-n - 1) = n + n' + 1 by ring]
  exact isResolvable_of_isFGProjective
    (isFGProjective_outer hP' (isFGProjective_of_projective hbB hQlow))
    (isLowFinite_outer hlow hQlow)

/-- **A split factor.** The finite-dimensional modules over `A ⊗ B` killed by the `a ⊗ 1`,
`a ∈ S`, are resolvable, with one loss, when those over `A` killed by `S` are and those over the
split factor `B` have bounded projective dimension. -/
theorem exists_forall_isResolvable_killed [IsNoetherianRing B] {bA bB : ℤ}
    (hbA : ∀ i < -bA, 𝒜 i = ⊥) (hbB0 : 0 ≤ bB) (hbB : ∀ i < -bB, ℬ i = ⊥)
    (hsplit : IsSplit k ℬ) (S : Set A) {D : ℤ} (hD : 0 ≤ D) (d : ℕ)
    (hB : ∀ Y : GradedModuleCatB ℬ, isFiniteDimensional k ℬ Y →
      HasProjectiveDimensionLT (ModuleCat.of B Y) (d + 1))
    {c : ℤ} (hA : ∀ (m : ℤ) (X : GradedModuleCatB 𝒜), isFiniteDimensional k 𝒜 X →
      (∀ a ∈ S, ∀ x : X, a • x = 0) → (∀ j ≤ m, X.deg j = ⊥) →
        FloerLinks.IsResolvable (IsLowFinite 𝒜) D (m - c) X) :
    ∀ (m : ℤ) (W : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)),
      isFiniteDimensional k (Submodule.tensorGrading 𝒜 ℬ) W →
        (∀ a ∈ S, ∀ x : W, (a ⊗ₜ[k] (1 : B)) • x = 0) → (∀ j ≤ m, W.deg j = ⊥) →
          FloerLinks.IsResolvable (IsLowFinite (Submodule.tensorGrading 𝒜 ℬ)) D
            (m - (c + bB + d * (D + bB))) W := by
  intro m W hWfd hkill hlow
  induction hr : Module.finrank k (Base W) using Nat.strong_induction_on generalizing W with
  | _ r ih =>
    subst hr
    have : Module.Finite k (Base W) := hWfd
    by_cases hW : ∃ x : W, x ≠ 0
    swap
    · refine isResolvable_of_isZero isLowFinite_of_isZero _ ?_
      push Not at hW
      exact (IsZero.iff_id_eq_zero W).2 (hom_ext_apply fun x => hW x)
    obtain ⟨X, Y, e, y, ψ, hXfd, hYfd, ⟨hy, hy0, hytop⟩, -, hXlow, -, hinj, ⟨z, hz⟩⟩ :=
      exists_outer_injective hsplit W hW
    have hXkill : ∀ a ∈ S, ∀ x : X, a • x = 0 := fun a ha x => by
      have h : ψ.1 (outerMk X Y (a • x) y) = 0 := by
        rw [show outerMk X Y (a • x) y = (a ⊗ₜ[k] (1 : B)) • outerMk X Y x y by
          rw [outerMk_smul, one_smul], map_smul, hkill a ha]
      have h0 : outerMk X Y (a • x) y = 0 := hinj (h.trans (map_zero _).symm)
      obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (Base Y), f y ≠ 0 := by
        by_contra h
        push Not at h
        exact hy0 ((Module.forall_dual_apply_eq_zero_iff k (show Base Y from y)).1 h)
      have h1 := congrArg ((TensorProduct.rid k (Base X)).toLinearMap ∘ₗ f.lTensor (Base X))
        (show (show Base X from a • x) ⊗ₜ[k] (show Base Y from y) = 0 from h0)
      rw [map_zero, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul] at h1
      exact (smul_eq_zero.1 h1).resolve_left hf
    have hYlow : ∀ j ≤ e - bB - 1, Y.deg j = ⊥ := fun j hj =>
      (AddSubgroup.eq_bot_iff_forall _).2 fun w hw => by
        obtain ⟨b, hb, rfl⟩ := exists_mem_smul_eq_of_span_eq_top hy hytop hw
        rw [hbB (j - e) (by omega), Submodule.mem_bot] at hb
        rw [hb, zero_smul]
    have hX := hA (m - e) X hXfd hXkill fun j hj => hXlow j (hlow _ (by omega))
    have hYfin : Module.Finite B Y :=
      Module.Finite.of_restrictScalars_finite k B (Base Y)
    have hXY := isResolvable_outer hbA hbB0 hbB hD d (l := e - bB - 1) hX ⟨hYfin, hYlow⟩
      (hB Y hYfd)
    rw [show m - e - c + (e - bB - 1) + 1 - d * (D + bB) = m - (c + bB + d * (D + bB)) by ring]
      at hXY
    let π : W ⟶ cokernelObj ψ := cokernelπ ψ
    have hπ : Function.Surjective π.1 := Submodule.mkQ_surjective _
    have hfin' : Module.Finite k (Base (cokernelObj ψ)) :=
      Module.Finite.of_surjective (Base.map π) hπ
    have hlt : Module.finrank k (Base (cokernelObj ψ)) < Module.finrank k (Base W) := by
      have h := (Base.map π).finrank_range_add_finrank_ker
      have hker : 0 < Module.finrank k (LinearMap.ker (Base.map π)) := by
        refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨ψ.1 z, ?_⟩, ?_⟩
        · exact (cokernelπ_apply_eq_zero_iff ψ _).2 ⟨z, rfl⟩
        · exact fun h0 => hz (congrArg Subtype.val h0)
      rw [LinearMap.range_eq_top.2 (show Function.Surjective (Base.map π) from hπ), finrank_top]
        at h
      omega
    have hcok := ih _ hlt (cokernelObj ψ) hfin' (fun a ha x => by
      obtain ⟨w, rfl⟩ := hπ x
      rw [← map_smul, hkill a ha, map_zero]) (fun j hj => (AddSubgroup.eq_bot_iff_forall _).2
        fun x hx => by
          obtain ⟨w, hw, rfl⟩ := hx
          rw [hlow j hj] at hw
          rw [(AddSubgroup.mem_bot).1 hw]
          exact map_zero _) rfl
    exact isResolvable_of_shortExact isLowFinite_biprod
      (T := ShortComplex.mk ψ π (comp_cokernelπ ψ))
      ((shortExact_gradedModule_iff _).2
        ⟨hinj, fun x hx => (cokernelπ_apply_eq_zero_iff ψ x).1 hx, hπ⟩) hXY hcok

end FloerLinks.Webster.OneRed

end
