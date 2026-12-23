import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Extension
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line
import Mathlib.LinearAlgebra.Prod

/-!
# The determinant line in short exact sequences of two-term complexes

For a termwise short exact sequence `d' → d → d''` and resolutions of the outer complexes there is
an adapted resolution of the middle one on the extension of the two free complexes. Lifts between
adapted resolutions may be chosen triangular, so their transition scalar is the product of the
outer ones up to the extension signs. This gives the multiplicativity of determinant lines.

## Main statements

* `DetCohomology.Adapted.exists_adapted`, `DetCohomology.Adapted.isQuis`.
* `DetCohomology.Adapted.transition_eq`.
* `DetCohomology.existsUnique_detLineMul`.
-/

open Matrix

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R]
  {M₀ M₁ N₀ N₁ P₀ P₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] [Module R M₀] [Module R M₁]
  [Module R N₀] [Module R N₁] [Module R P₀] [Module R P₁]
  {d' : N₀ →ₗ[R] N₁} {d : M₀ →ₗ[R] M₁} {d'' : P₀ →ₗ[R] P₁}

/-- A termwise short exact sequence of two-term complexes. -/
structure IsShortExact (α : Square d' d) (β : Square d d'') : Prop where
  injective₀ : Function.Injective α.φ₀
  injective₁ : Function.Injective α.φ₁
  surjective₀ : Function.Surjective β.φ₀
  surjective₁ : Function.Surjective β.φ₁
  exact₀ : Function.Exact α.φ₀ β.φ₀
  exact₁ : Function.Exact α.φ₁ β.φ₁

/-- Splitting a vector into its first `m` and last `n` coordinates. -/
def splitVec (R : Type u) [CommRing R] (m n : ℕ) :
    (Fin (m + n) → R) ≃ₗ[R] (Fin m → R) × (Fin n → R) where
  toFun x := (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd m i))
  invFun p := Fin.append p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Fin.append_castAdd_natAdd
  right_inv p := by ext <;> simp

/-- A triangular matrix in split coordinates. -/
theorem splitVec_submatrix_mulVec {a b a' b' : ℕ} (X : Matrix (Fin a) (Fin a') R)
    (Y : Matrix (Fin a) (Fin b') R) (Z : Matrix (Fin b) (Fin b') R) (x : Fin (a' + b') → R) :
    splitVec R _ _ ((fromBlocks X Y 0 Z).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ x) =
      (X *ᵥ (splitVec R _ _ x).1 + Y *ᵥ (splitVec R _ _ x).2, Z *ᵥ (splitVec R _ _ x).2) := by
  ext i <;> simp [splitVec, mulVec, dotProduct, Fin.sum_univ_add]

/-- A resolution datum of the middle complex adapted to data for the outer ones. -/
structure Adapted (α : Square d' d) (β : Square d d'') (a' : Approx d') (a'' : Approx d'') where
  /-- The corner of the differential. -/
  e : Matrix (Fin a'.cx.rk₁) (Fin a''.cx.rk₀) R
  /-- The lift of `a''` in degree `0`. -/
  g₀ : (Fin a''.cx.rk₀ → R) →ₗ[R] M₀
  /-- The lift of `a''` in degree `1`. -/
  g₁ : (Fin a''.cx.rk₁ → R) →ₗ[R] M₁
  proj₀ : ∀ x, β.φ₀ (g₀ x) = a''.ψ₀ x
  proj₁ : ∀ y, β.φ₁ (g₁ y) = a''.ψ₁ y
  comm' : ∀ x, d (g₀ x) = α.φ₁ (a'.ψ₁ (e *ᵥ x)) + g₁ (a''.cx.d *ᵥ x)

namespace Adapted

variable {α : Square d' d} {β : Square d d''} {a' b' : Approx d'} {a'' b'' : Approx d''}

/-- Adapted data exist over any resolution of the sub-complex. -/
theorem exists_adapted (h : IsShortExact α β) (ha' : a'.IsQuis) :
    Nonempty (Adapted α β a' a'') := by
  choose g₁ hg₁ using fun i => h.surjective₁ (a''.ψ₁ (Pi.single i 1))
  let G₁ : (Fin a''.cx.rk₁ → R) →ₗ[R] M₁ := ofColumns g₁
  have hG₁ : β.φ₁.comp G₁ = a''.ψ₁ := ext_single fun i => by simp [G₁, ofColumns_single, hg₁ i]
  have hG₁' : ∀ y, β.φ₁ (G₁ y) = a''.ψ₁ y := fun y => LinearMap.congr_fun hG₁ y
  have key : ∀ x, ∃ m y, β.φ₀ m = a''.ψ₀ x ∧
      d m = α.φ₁ (a'.ψ₁ y) + G₁ (a''.cx.d *ᵥ x) := by
    intro x
    obtain ⟨m, hm⟩ := h.surjective₀ (a''.ψ₀ x)
    obtain ⟨w, hw⟩ := (h.exact₁ (d m - G₁ (a''.cx.d *ᵥ x))).1 (by
      rw [map_sub, ← β.comm, hm, hG₁', a''.comm, sub_self])
    obtain ⟨y, k, rfl⟩ := ha'.surj₁ w
    refine ⟨m - α.φ₀ k, y, ?_, ?_⟩
    · rw [map_sub, hm, h.exact₀.apply_apply_eq_zero, sub_zero]
    · rw [map_sub, α.comm]
      rw [map_add, eq_sub_iff_add_eq] at hw
      rw [← hw]
      abel
  choose g₀ e hg₀ hd using fun i => key (Pi.single i 1)
  let G₀ : (Fin a''.cx.rk₀ → R) →ₗ[R] M₀ := ofColumns g₀
  have k₀ : β.φ₀.comp G₀ = a''.ψ₀ := ext_single fun i => by simp [G₀, ofColumns_single, hg₀ i]
  have k₁ : d.comp G₀ = (α.φ₁.comp a'.ψ₁).comp (toLin' (of fun j i => e i j)) +
      G₁.comp (toLin' a''.cx.d) := ext_single fun i => by
    simp only [G₀, LinearMap.comp_apply, ofColumns_single, LinearMap.add_apply, toLin'_apply, hd i,
      mulVec_single_one]
    rfl
  exact ⟨⟨of fun j i => e i j, G₀, G₁, fun x => LinearMap.congr_fun k₀ x, hG₁',
    fun x => LinearMap.congr_fun k₁ x⟩⟩

/-- The approximation of the middle complex. -/
noncomputable abbrev approx (A : Adapted α β a' a'') : Approx d where
  cx := TwoTerm.extension a'.cx a''.cx A.e
  ψ₀ := ((α.φ₀.comp a'.ψ₀).coprod A.g₀).comp (splitVec R _ _).toLinearMap
  ψ₁ := ((α.φ₁.comp a'.ψ₁).coprod A.g₁).comp (splitVec R _ _).toLinearMap
  comm x := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply,
      splitVec_submatrix_mulVec, map_add, α.comm, a'.comm, A.comm', add_assoc]

/-- Adapted data over resolutions give a resolution. -/
theorem isQuis (A : Adapted α β a' a'') (h : IsShortExact α β) (ha' : a'.IsQuis)
    (ha'' : a''.IsQuis) : A.approx.IsQuis := by
  refine ⟨fun x hx hψ => ?_, fun m hm => ?_, fun y m hy => ?_, fun m => ?_⟩
  · obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (splitVec R a'.cx.rk₀ a''.cx.rk₀).symm.surjective x
    have hd := congrArg (splitVec R _ _) hx
    simp only [splitVec_submatrix_mulVec, LinearEquiv.apply_symm_apply, map_zero,
      Prod.mk_eq_zero] at hd
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.coprod_apply] at hψ
    have h₂ : x₂ = 0 := by
      refine ha''.inj₀ x₂ hd.2 ?_
      have := congrArg β.φ₀ hψ
      rwa [map_add, h.exact₀.apply_apply_eq_zero, zero_add, A.proj₀, map_zero] at this
    subst h₂
    simp only [mulVec_zero, add_zero, map_zero] at hd hψ
    have h₁ : x₁ = 0 := ha'.inj₀ x₁ hd.1 (h.injective₀ (by rw [hψ, map_zero]))
    rw [h₁]
    exact map_zero _
  · obtain ⟨x₂, hx₂, hx₂'⟩ := ha''.surj₀ (β.φ₀ m) (by rw [β.comm, hm, map_zero])
    obtain ⟨z, hz⟩ := (h.exact₀ (m - A.g₀ x₂)).1 (by
      rw [map_sub, A.proj₀, hx₂', sub_self])
    have hdz : d' z = a'.ψ₁ (-(A.e *ᵥ x₂)) := h.injective₁ (by
      rw [← α.comm, hz, map_sub, hm, A.comm', hx₂, map_zero, add_zero, zero_sub, map_neg, map_neg])
    obtain ⟨w, hw⟩ := ha'.inj₁ _ _ hdz.symm
    obtain ⟨w', hw', hw''⟩ := ha'.surj₀ (z - a'.ψ₀ w) (by
      rw [map_sub, a'.comm, hw, hdz, sub_self])
    refine ⟨(splitVec R _ _).symm (w + w', x₂), ?_, ?_⟩
    · apply (splitVec R _ _).injective
      rw [splitVec_submatrix_mulVec, LinearEquiv.apply_symm_apply, map_zero, mulVec_add, hw, hw',
        add_zero, neg_add_cancel, hx₂]
      rfl
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.coprod_apply, map_add, hw'', map_sub, hz]
      abel
  · obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (splitVec R a'.cx.rk₁ a''.cx.rk₁).symm.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.coprod_apply] at hy
    obtain ⟨x₂, hx₂⟩ := ha''.inj₁ y₂ (β.φ₀ m) (by
      have := congrArg β.φ₁ hy
      rwa [map_add, h.exact₁.apply_apply_eq_zero, zero_add, A.proj₁, ← β.comm] at this)
    obtain ⟨x₂', hx₂', hψ'⟩ := ha''.surj₀ (β.φ₀ m - a''.ψ₀ x₂) (by
      have e := congrArg β.φ₁ hy
      rw [map_add, h.exact₁.apply_apply_eq_zero, zero_add, A.proj₁, ← β.comm] at e
      rw [map_sub, a''.comm, hx₂, e, sub_self])
    have hdx : a''.cx.d *ᵥ (x₂ + x₂') = y₂ := by rw [mulVec_add, hx₂, hx₂', add_zero]
    obtain ⟨z, hz⟩ := (h.exact₀ (m - A.g₀ (x₂ + x₂'))).1 (by
      rw [map_sub, A.proj₀, map_add, hψ', add_sub_cancel, sub_self])
    have hdz : a'.ψ₁ (y₁ - A.e *ᵥ (x₂ + x₂')) = d' z := h.injective₁ (by
      rw [← α.comm, hz, map_sub, map_sub, map_sub, A.comm', hdx, ← hy]
      abel)
    obtain ⟨x₁, hx₁⟩ := ha'.inj₁ _ _ hdz
    refine ⟨(splitVec R _ _).symm (x₁, x₂ + x₂'), (splitVec R _ _).injective ?_⟩
    rw [splitVec_submatrix_mulVec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hx₁,
      sub_add_cancel, hdx]
  · obtain ⟨y₂, p, hp⟩ := ha''.surj₁ (β.φ₁ m)
    obtain ⟨q, rfl⟩ := h.surjective₀ p
    obtain ⟨z, hz⟩ := (h.exact₁ (m - A.g₁ y₂ - d q)).1 (by
      rw [map_sub, map_sub, A.proj₁, ← β.comm, hp]
      abel)
    obtain ⟨y₁, k, rfl⟩ := ha'.surj₁ z
    refine ⟨(splitVec R _ _).symm (y₁, y₂), α.φ₀ k + q, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.coprod_apply, map_add, α.comm] at hz ⊢
    rw [sub_sub, eq_sub_iff_add_eq] at hz
    rw [← hz]
    abel

/-- Lifts of the outer approximations extend to a triangular lift of adapted ones. -/
theorem exists_triangular_lift (A : Adapted α β a' a'') (B : Adapted α β b' b'')
    (h : IsShortExact α β) (hb' : b'.IsQuis) {f' : TwoTerm.Hom a'.cx b'.cx}
    {h' : (Fin a'.cx.rk₁ → R) →ₗ[R] N₀} (hf' : Approx.IsLift a' b' f' h')
    {f'' : TwoTerm.Hom a''.cx b''.cx} {h'' : (Fin a''.cx.rk₁ → R) →ₗ[R] P₀}
    (hf'' : Approx.IsLift a'' b'' f'' h'') :
    ∃ F H c₀ c₁, Approx.IsLift A.approx B.approx F H ∧
      TwoTerm.Hom.IsTriangular F f' f'' c₀ c₁ := by
  choose H₂ hH₂ using fun i => h.surjective₀ (h'' (Pi.single i 1))
  have key₁ : ∀ i, ∃ c k, α.φ₁ (b'.ψ₁ c) + B.g₁ (f''.f₁ *ᵥ Pi.single i 1) =
      A.g₁ (Pi.single i 1) + d (H₂ i + α.φ₀ k) := by
    intro i
    obtain ⟨z, hz⟩ := (h.exact₁ (A.g₁ (Pi.single i 1) + d (H₂ i) -
        B.g₁ (f''.f₁ *ᵥ Pi.single i 1))).1 (by
      rw [map_sub, map_add, A.proj₁, B.proj₁, ← β.comm, hH₂, hf''.2]
      abel)
    obtain ⟨c, k, rfl⟩ := hb'.surj₁ z
    refine ⟨c, -k, ?_⟩
    rw [map_add, eq_sub_iff_add_eq, ← α.comm] at hz
    rw [map_add, map_neg, map_neg, ← add_assoc, ← hz]
    abel
  choose c₁ k hc₁ using key₁
  let C₁ : Matrix (Fin b'.cx.rk₁) (Fin a''.cx.rk₁) R := of fun j i => c₁ i j
  let H : (Fin a''.cx.rk₁ → R) →ₗ[R] M₀ := ofColumns fun i => H₂ i + α.φ₀ (k i)
  have e₁ : α.φ₁.comp (b'.ψ₁.comp (toLin' C₁)) + B.g₁.comp (toLin' f''.f₁) =
      A.g₁ + d.comp H := ext_single fun i => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, toLin'_apply, mulVec_single_one, H,
      ofColumns_single]
    rw [← hc₁ i, mulVec_single_one]
    rfl
  have e₁' : ∀ y, α.φ₁ (b'.ψ₁ (C₁ *ᵥ y)) + B.g₁ (f''.f₁ *ᵥ y) = A.g₁ y + d (H y) := fun y => by
    simpa [toLin'_apply] using LinearMap.congr_fun e₁ y
  have hH : β.φ₀.comp H = h'' := ext_single fun i => by
    simp [H, ofColumns_single, hH₂ i, h.exact₀.apply_apply_eq_zero]
  have hH' : ∀ y, β.φ₀ (H y) = h'' y := fun y => LinearMap.congr_fun hH y
  have key₀ : ∀ i, ∃ c, b'.cx.d *ᵥ c = f'.f₁ *ᵥ (A.e *ᵥ Pi.single i 1) +
        C₁ *ᵥ (a''.cx.d *ᵥ Pi.single i 1) - B.e *ᵥ (f''.f₀ *ᵥ Pi.single i 1) ∧
      α.φ₀ (b'.ψ₀ c) + B.g₀ (f''.f₀ *ᵥ Pi.single i 1) = A.g₀ (Pi.single i 1) +
        α.φ₀ (h' (A.e *ᵥ Pi.single i 1)) + H (a''.cx.d *ᵥ Pi.single i 1) := by
    intro i
    set x := Pi.single (M := fun _ => R) i 1
    obtain ⟨m, hm⟩ := (h.exact₀ (A.g₀ x + α.φ₀ (h' (A.e *ᵥ x)) + H (a''.cx.d *ᵥ x) -
        B.g₀ (f''.f₀ *ᵥ x))).1 (by
      rw [map_sub, map_add, map_add, A.proj₀, B.proj₀, h.exact₀.apply_apply_eq_zero, hH', hf''.1]
      abel)
    have hdm : b'.ψ₁ (f'.f₁ *ᵥ (A.e *ᵥ x) + C₁ *ᵥ (a''.cx.d *ᵥ x) - B.e *ᵥ (f''.f₀ *ᵥ x)) =
        d' m := h.injective₁ (by
      have e := e₁' (a''.cx.d *ᵥ x)
      rw [mulVec_mulVec _ f''.f₁, ← f''.comm, ← mulVec_mulVec, eq_comm, ← eq_sub_iff_add_eq'] at e
      rw [← α.comm, hm]
      simp only [map_sub, map_add, A.comm', B.comm', α.comm, e, hf'.2]
      abel)
    obtain ⟨c, hc⟩ := hb'.inj₁ _ _ hdm
    obtain ⟨c', hc', hc''⟩ := hb'.surj₀ (m - b'.ψ₀ c) (by
      rw [map_sub, b'.comm, hc, hdm, sub_self])
    refine ⟨c + c', by rw [mulVec_add, hc, hc', add_zero], ?_⟩
    rw [map_add, hc'', add_sub_cancel, hm, sub_add_cancel]
  choose c₀ hc₀ hc₀' using key₀
  let C₀ : Matrix (Fin b'.cx.rk₀) (Fin a''.cx.rk₀) R := of fun j i => c₀ i j
  have e₀ : (toLin' b'.cx.d).comp (toLin' C₀) = (toLin' f'.f₁).comp (toLin' A.e) +
      (toLin' C₁).comp (toLin' a''.cx.d) - (toLin' B.e).comp (toLin' f''.f₀) :=
    ext_single fun i => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, toLin'_apply]
      rw [← hc₀ i, mulVec_single_one]
      rfl
  have e₀' : ∀ x, b'.cx.d *ᵥ (C₀ *ᵥ x) = f'.f₁ *ᵥ (A.e *ᵥ x) + C₁ *ᵥ (a''.cx.d *ᵥ x) -
      B.e *ᵥ (f''.f₀ *ᵥ x) := fun x => by simpa [toLin'_apply] using LinearMap.congr_fun e₀ x
  have e₂ : α.φ₀.comp (b'.ψ₀.comp (toLin' C₀)) + B.g₀.comp (toLin' f''.f₀) =
      A.g₀ + α.φ₀.comp (h'.comp (toLin' A.e)) + H.comp (toLin' a''.cx.d) :=
    ext_single fun i => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, toLin'_apply]
      rw [← hc₀' i, mulVec_single_one]
      rfl
  have e₂' : ∀ x, α.φ₀ (b'.ψ₀ (C₀ *ᵥ x)) + B.g₀ (f''.f₀ *ᵥ x) =
      A.g₀ x + α.φ₀ (h' (A.e *ᵥ x)) + H (a''.cx.d *ᵥ x) := fun x => by
    simpa [toLin'_apply] using LinearMap.congr_fun e₂ x
  let F₀ := (fromBlocks f'.f₀ C₀ 0 f''.f₀).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let F₁ := (fromBlocks f'.f₁ C₁ 0 f''.f₁).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  refine ⟨⟨F₀, F₁, ?_⟩, ((α.φ₀.comp h').coprod H).comp (splitVec R _ _).toLinearMap, C₀, C₁,
    ⟨fun x => ?_, fun y => ?_⟩, by simp [F₀, submatrix_submatrix],
    by simp [F₁, submatrix_submatrix]⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => (splitVec R _ _).injective ?_
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, splitVec_submatrix_mulVec,
      splitVec_submatrix_mulVec, splitVec_submatrix_mulVec, splitVec_submatrix_mulVec]
    simp only [mulVec_add, mulVec_mulVec _ b'.cx.d f'.f₀, f'.comm, ← mulVec_mulVec, e₀',
      mulVec_mulVec _ b''.cx.d, f''.comm]
    refine Prod.ext ?_ rfl
    abel_nf
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply, F₀,
      splitVec_submatrix_mulVec, map_add, hf'.1, add_assoc, e₂']
    abel
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coprod_apply, F₁,
      splitVec_submatrix_mulVec, map_add, hf'.2, add_assoc, e₁', α.comm]
    abel

/-- The transition scalar between adapted resolutions is the product of the outer ones, up to
the signs of the extensions. -/
theorem transition_eq (h : IsShortExact α β) {a' b' : Res d'} {a'' b'' : Res d''}
    (A : Adapted α β a'.1 a''.1) (B : Adapted α β b'.1 b''.1) :
    TwoTerm.Hom.extSign a'.1.cx a''.1.cx * TwoTerm.Hom.extSign b'.1.cx b''.1.cx *
        transition (d := d) ⟨A.approx, A.isQuis h a'.2 a''.2⟩ ⟨B.approx, B.isQuis h b'.2 b''.2⟩ =
      transition a' b' * transition a'' b'' := by
  obtain ⟨f', h', hf'⟩ := Approx.exists_lift a'.1 b'.1 b'.2
  obtain ⟨f'', h'', hf''⟩ := Approx.exists_lift a''.1 b''.1 b''.2
  obtain ⟨F, H, c₀, c₁, hF, ht⟩ := exists_triangular_lift A B h b'.2 hf' hf''
  rw [← det_eq_transition (a := ⟨A.approx, _⟩) (b := ⟨B.approx, _⟩) hF, ← det_eq_transition hf',
    ← det_eq_transition hf'']
  exact (TwoTerm.Hom.det_ext ht (Approx.isQuis_of_isLift a'.2 b'.2 hf')
    (Approx.isQuis_of_isLift a''.2 b''.2 hf'')).2

end Adapted

/-- The extension sign squares to one. -/
theorem extSign_mul_self (A B : TwoTerm R) :
    TwoTerm.Hom.extSign A B * TwoTerm.Hom.extSign A B = 1 := by
  rw [TwoTerm.Hom.extSign, ← mul_pow]
  simp

/-- Multiplicativity: a short exact sequence gives a pairing of the outer determinant lines into
the middle one, the only one with the prescribed values at adapted resolutions. -/
theorem existsUnique_detLineMul {α : Square d' d} {β : Square d d''} (h : IsShortExact α β)
    (a' : Res d') (a'' : Res d'') :
    ∃! μ : detLine d' →ₗ[R] detLine d'' →ₗ[R] detLine d,
      ∀ (b' : Res d') (b'' : Res d'') (B : Adapted α β b'.1 b''.1) (ω : detLine d')
        (η : detLine d''), (μ ω η).1 ⟨B.approx, B.isQuis h b'.2 b''.2⟩ =
          TwoTerm.Hom.extSign b'.1.cx b''.1.cx * (ω.1 b' * η.1 b'') := by
  obtain ⟨A⟩ := Adapted.exists_adapted (a'' := a''.1) h a'.2
  let r : Res d := ⟨A.approx, A.isQuis h a'.2 a''.2⟩
  let s := TwoTerm.Hom.extSign a'.1.cx a''.1.cx
  refine ⟨(s • (LinearMap.mul R R).compl₁₂ (detLineEquiv a').toLinearMap
    (detLineEquiv a'').toLinearMap).compr₂ (detLineEquiv r).symm.toLinearMap, ?_, ?_⟩
  · intro b' b'' B ω η
    have h₁ := Adapted.transition_eq h A B
    show transition r _ * (s * (ω.1 a' * η.1 a'')) = _
    rw [detLine_apply ω a' b', detLine_apply η a'' b'']
    calc transition r _ * (s * (ω.1 a' * η.1 a''))
        = TwoTerm.Hom.extSign b'.1.cx b''.1.cx * (s * TwoTerm.Hom.extSign b'.1.cx b''.1.cx *
            transition r _) * (ω.1 a' * η.1 a'') := by
          rw [show ∀ e : R, e * (s * e * transition r _) = (e * e) * (s * transition r _) from
            fun e => by ring, extSign_mul_self, one_mul]
          ring
      _ = _ := by
          rw [h₁]
          ring
  · intro μ hμ
    refine LinearMap.ext fun ω => LinearMap.ext fun η => (detLineEquiv r).injective ?_
    simp only [LinearMap.compr₂_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply, smul_eq_mul]
    exact hμ a' a'' A ω η

end DetCohomology
