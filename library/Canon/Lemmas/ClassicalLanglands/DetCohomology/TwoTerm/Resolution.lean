import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Comp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Free resolutions of a map of modules

A map `d : M₀ → M₁` of modules, read as a complex in degrees `0` and `1`, is approximated by
two-term free complexes mapping to it by quasi-isomorphisms. Between two approximations there is
a map of free complexes compatible up to homotopy; it is a quasi-isomorphism and is unique up to
homotopy, so its determinant depends only on the two approximations.

## Main statements

* `DetCohomology.TwoTerm.Hom.isQuis_of_bijective`: maps bijective on cohomology split.
* `DetCohomology.Approx.exists_lift`, `DetCohomology.Approx.exists_homotopy_of_lifts`.
* `DetCohomology.Approx.exists_unique_transition`: the transition scalar between approximations.
-/

open Matrix

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R] {M₀ M₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [Module R M₀] [Module R M₁]

/-- A linear map out of `R^n` with prescribed values on the standard basis. -/
noncomputable def ofColumns {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M] (f : Fin n → M) :
    (Fin n → R) →ₗ[R] M :=
  (Pi.basisFun R (Fin n)).constr R f

/-- The value of `ofColumns f` at a standard basis vector. -/
theorem ofColumns_single {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M] (f : Fin n → M)
    (i : Fin n) : ofColumns (R := R) f (Pi.single i 1) = f i := by
  rw [ofColumns, ← Pi.basisFun_apply R (Fin n) i, Module.Basis.constr_basis]

/-- Linear maps out of `R^n` agree when they agree on standard basis vectors. -/
theorem ext_single {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {f g : (Fin n → R) →ₗ[R] M} (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g :=
  (Pi.basisFun R (Fin n)).ext fun i => by simpa using h i

/-- A free two-term complex with a map to `d : M₀ → M₁`. -/
structure Approx (d : M₀ →ₗ[R] M₁) where
  /-- The free complex. -/
  cx : TwoTerm R
  /-- The component in degree `0`. -/
  ψ₀ : (Fin cx.rk₀ → R) →ₗ[R] M₀
  /-- The component in degree `1`. -/
  ψ₁ : (Fin cx.rk₁ → R) →ₗ[R] M₁
  comm : ∀ x, d (ψ₀ x) = ψ₁ (cx.d *ᵥ x)

namespace Approx

variable {d : M₀ →ₗ[R] M₁}

/-- The map to `d` is bijective on the cohomology in both degrees. -/
structure IsQuis (a : Approx d) : Prop where
  inj₀ : ∀ x, a.cx.d *ᵥ x = 0 → a.ψ₀ x = 0 → x = 0
  surj₀ : ∀ m, d m = 0 → ∃ x, a.cx.d *ᵥ x = 0 ∧ a.ψ₀ x = m
  inj₁ : ∀ y m, a.ψ₁ y = d m → ∃ x, a.cx.d *ᵥ x = y
  surj₁ : ∀ m, ∃ y n, m = a.ψ₁ y + d n

/-- `f` is compatible with the maps to `d` up to the homotopy `h`. -/
def IsLift (a b : Approx d) (f : TwoTerm.Hom a.cx b.cx) (h : (Fin a.cx.rk₁ → R) →ₗ[R] M₀) :
    Prop :=
  (∀ x, b.ψ₀ (f.f₀ *ᵥ x) = a.ψ₀ x + h (a.cx.d *ᵥ x)) ∧
    ∀ y, b.ψ₁ (f.f₁ *ᵥ y) = a.ψ₁ y + d (h y)

/-- Every map of a free complex to `d` lifts through a quasi-isomorphism. -/
theorem exists_lift (a b : Approx d) (hb : b.IsQuis) : ∃ f h, IsLift a b f h := by
  choose g k hgk using fun i => hb.surj₁ (a.ψ₁ (Pi.single i 1))
  let f₁ : (Fin a.cx.rk₁ → R) →ₗ[R] Fin b.cx.rk₁ → R := ofColumns g
  let h : (Fin a.cx.rk₁ → R) →ₗ[R] M₀ := ofColumns fun i => -k i
  have h₁ : b.ψ₁.comp f₁ = a.ψ₁ + d.comp h := ext_single fun i => by
    simp [f₁, h, ofColumns_single, hgk i]
  have h₁' : ∀ y, b.ψ₁ (f₁ y) = a.ψ₁ y + d (h y) := fun y => LinearMap.congr_fun h₁ y
  have key : ∀ x, ∃ w, b.cx.d *ᵥ w = f₁ (a.cx.d *ᵥ x) ∧
      b.ψ₀ w = a.ψ₀ x + h (a.cx.d *ᵥ x) := by
    intro x
    have hx : b.ψ₁ (f₁ (a.cx.d *ᵥ x)) = d (a.ψ₀ x + h (a.cx.d *ᵥ x)) := by
      rw [map_add, a.comm, h₁']
    obtain ⟨w, hw⟩ := hb.inj₁ _ _ hx
    obtain ⟨z, hz, hz'⟩ := hb.surj₀ (a.ψ₀ x + h (a.cx.d *ᵥ x) - b.ψ₀ w) (by
      rw [map_sub, b.comm, hw, ← hx, sub_self])
    exact ⟨w + z, by rw [mulVec_add, hz, add_zero, hw], by rw [map_add, hz', add_sub_cancel]⟩
  choose w hw hw' using fun i => key (Pi.single i 1)
  let f₀ : (Fin a.cx.rk₀ → R) →ₗ[R] Fin b.cx.rk₀ → R := ofColumns w
  refine ⟨⟨LinearMap.toMatrix' f₀, LinearMap.toMatrix' f₁, ?_⟩, h, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [toLin'_mul, toLin'_mul, toLin'_toMatrix', toLin'_toMatrix']
    exact ext_single fun i => by simp [f₀, ofColumns_single, toLin'_apply, hw i]
  · have h₀ : b.ψ₀.comp f₀ = a.ψ₀ + h.comp (toLin' a.cx.d) := ext_single fun i => by
      simp [f₀, ofColumns_single, toLin'_apply, hw' i]
    intro x
    simpa [LinearMap.toMatrix'_mulVec, toLin'_apply] using LinearMap.congr_fun h₀ x
  · intro y
    rw [LinearMap.toMatrix'_mulVec]
    exact h₁' y

/-- Two lifts through a quasi-isomorphism are homotopic. -/
theorem exists_homotopy_of_lifts {a b : Approx d} (hb : b.IsQuis) {f g : TwoTerm.Hom a.cx b.cx}
    {h k : (Fin a.cx.rk₁ → R) →ₗ[R] M₀} (hf : IsLift a b f h) (hg : IsLift a b g k) :
    ∃ w, TwoTerm.Hom.IsHomotopy f g w := by
  have key : ∀ y, ∃ w, b.cx.d *ᵥ w = g.f₁ *ᵥ y - f.f₁ *ᵥ y ∧ b.ψ₀ w = k y - h y := by
    intro y
    have hy : b.ψ₁ (g.f₁ *ᵥ y - f.f₁ *ᵥ y) = d (k y - h y) := by
      rw [map_sub, map_sub, hf.2, hg.2]
      abel
    obtain ⟨w, hw⟩ := hb.inj₁ _ _ hy
    obtain ⟨z, hz, hz'⟩ := hb.surj₀ (k y - h y - b.ψ₀ w) (by
      rw [map_sub, b.comm, hw, ← hy, sub_self])
    exact ⟨w + z, by rw [mulVec_add, hz, add_zero, hw], by rw [map_add, hz', add_sub_cancel]⟩
  choose w hw hw' using fun i => key (Pi.single i 1)
  let W : (Fin a.cx.rk₁ → R) →ₗ[R] Fin b.cx.rk₀ → R := ofColumns w
  have e₁ : (toLin' b.cx.d).comp W = toLin' g.f₁ - toLin' f.f₁ := ext_single fun i => by
    simp [W, ofColumns_single, toLin'_apply, hw i]
  have e₁' : ∀ y, b.cx.d *ᵥ W y = g.f₁ *ᵥ y - f.f₁ *ᵥ y := fun y => by
    simpa [toLin'_apply] using LinearMap.congr_fun e₁ y
  have e₂ : b.ψ₀.comp W = k - h := ext_single fun i => by
    simp [W, ofColumns_single, hw' i]
  have e₀ : ∀ x, g.f₀ *ᵥ x = f.f₀ *ᵥ x + W (a.cx.d *ᵥ x) := by
    intro x
    rw [← sub_eq_zero]
    refine hb.inj₀ _ ?_ ?_
    · rw [mulVec_sub, mulVec_add, e₁', mulVec_mulVec, mulVec_mulVec, g.comm, f.comm,
        mulVec_mulVec, mulVec_mulVec]
      abel
    · have e := LinearMap.congr_fun e₂ (a.cx.d *ᵥ x)
      rw [LinearMap.comp_apply, LinearMap.sub_apply] at e
      rw [map_sub, map_add, hg.1, hf.1, e]
      abel
  refine ⟨LinearMap.toMatrix' W, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    exact LinearMap.ext fun x => by simp [toLin'_apply, e₀]
  · apply Matrix.toLin'.injective
    exact LinearMap.ext fun y => by simp [toLin'_apply, e₁']

/-- A map of free complexes, as an approximation of the differential of its target. -/
abbrev ofHom {C D : TwoTerm R} (f : TwoTerm.Hom C D) : Approx (toLin' D.d) where
  cx := C
  ψ₀ := toLin' f.f₀
  ψ₁ := toLin' f.f₁
  comm x := by simp [toLin'_apply, f.comm]

end Approx

/-- A map of free complexes that is bijective on cohomology is a quasi-isomorphism: its cone
splits. -/
theorem TwoTerm.Hom.isQuis_of_bijective {C D : TwoTerm R} {f : TwoTerm.Hom C D}
    (hf : (Approx.ofHom f).IsQuis) : f.IsQuis := by
  choose v u huv using fun i : Fin D.rk₁ => hf.surj₁ (Pi.single i 1)
  let U : (Fin D.rk₁ → R) →ₗ[R] Fin D.rk₀ → R := ofColumns fun i => -u i
  let V : (Fin D.rk₁ → R) →ₗ[R] Fin C.rk₁ → R := ofColumns v
  have hsec : (toLin' f.f₁).comp V - (toLin' D.d).comp U = LinearMap.id := ext_single fun i => by
    have e := huv i
    simp only [Approx.ofHom, toLin'_apply] at e
    simp [U, V, ofColumns_single, toLin'_apply, mulVec_neg, ← e]
  have hsec' : ∀ z, f.f₁ *ᵥ V z - D.d *ᵥ U z = z := fun z => by
    simpa [toLin'_apply] using LinearMap.congr_fun hsec z
  let B := f.block (LinearMap.toMatrix' U) (LinearMap.toMatrix' V)
  have hB : ∀ a c, B *ᵥ Sum.elim a c = Sum.elim (f.f₀ *ᵥ a + U c) (C.d *ᵥ a + V c) :=
    fun a c => by
      simp [B, block, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        LinearMap.toMatrix'_mulVec]
  have hcomm : ∀ a, D.d *ᵥ (f.f₀ *ᵥ a) = f.f₁ *ᵥ (C.d *ᵥ a) := fun a => by
    rw [mulVec_mulVec, f.comm, ← mulVec_mulVec]
  have hinj : Function.Injective (toLin' B) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨a, c, rfl⟩ : ∃ a c, x = Sum.elim a c := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
    rw [toLin'_apply, hB] at hx
    have e₀ : f.f₀ *ᵥ a + U c = 0 := funext fun i => by simpa using congr_fun hx (.inl i)
    have e₁ : C.d *ᵥ a + V c = 0 := funext fun i => by simpa using congr_fun hx (.inr i)
    have hc : c = 0 := by
      rw [← hsec' c, eq_neg_of_add_eq_zero_right e₁, eq_neg_of_add_eq_zero_right e₀, mulVec_neg,
        mulVec_neg, hcomm, sub_self]
    subst hc
    rw [map_zero, add_zero] at e₀ e₁
    rw [hf.inj₀ a e₁ (by simpa [Approx.ofHom, toLin'_apply] using e₀)]
    ext i
    rcases i with i | i <;> rfl
  have hsurj : Function.Surjective (toLin' B) := by
    intro z
    obtain ⟨p, q, rfl⟩ : ∃ p q, z = Sum.elim p q := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
    let c := f.f₁ *ᵥ q - D.d *ᵥ p
    have hk : f.f₁ *ᵥ (q - V c) = D.d *ᵥ (p - U c) := by
      have e : f.f₁ *ᵥ V c - D.d *ᵥ U c = f.f₁ *ᵥ q - D.d *ᵥ p := hsec' c
      rw [mulVec_sub, mulVec_sub, sub_eq_sub_iff_sub_eq_sub]
      exact e.symm
    obtain ⟨x, hx⟩ := hf.inj₁ (q - V c) (p - U c) (by simpa [Approx.ofHom, toLin'_apply] using hk)
    simp only [Approx.ofHom] at hx
    obtain ⟨x', hx', hx''⟩ := hf.surj₀ (p - U c - f.f₀ *ᵥ x) (by
      rw [toLin'_apply, mulVec_sub, hcomm, hx, hk, sub_self])
    simp only [Approx.ofHom, toLin'_apply] at hx' hx''
    refine ⟨Sum.elim (x + x') c, ?_⟩
    rw [toLin'_apply, hB, mulVec_add, mulVec_add, hx, hx', hx'']
    congr 1 <;> abel
  let e := LinearEquiv.ofBijective (toLin' B) ⟨hinj, hsurj⟩
  refine ⟨⟨LinearMap.toMatrix' U, LinearMap.toMatrix' V, LinearMap.toMatrix' e.symm.toLinearMap,
    ?_, ?_, ?_⟩⟩
  · apply Matrix.toLin'.injective
    rw [map_sub, toLin'_mul, toLin'_mul, toLin'_toMatrix', toLin'_toMatrix', hsec, toLin'_one]
  · apply Matrix.toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix', toLin'_one]
    exact LinearMap.ext e.apply_symm_apply
  · apply Matrix.toLin'.injective
    rw [toLin'_mul, toLin'_toMatrix', toLin'_one]
    exact LinearMap.ext e.symm_apply_apply

namespace Approx

variable {d : M₀ →ₗ[R] M₁}

/-- A lift between two quasi-isomorphic approximations is bijective on cohomology. -/
theorem isQuis_of_isLift {a b : Approx d} (ha : a.IsQuis) (hb : b.IsQuis)
    {f : TwoTerm.Hom a.cx b.cx} {h : (Fin a.cx.rk₁ → R) →ₗ[R] M₀} (hf : IsLift a b f h) :
    f.IsQuis := by
  refine TwoTerm.Hom.isQuis_of_bijective ⟨fun x hx hx' => ?_, fun m hm => ?_,
    fun y m hym => ?_, fun m => ?_⟩ <;> simp only [ofHom, toLin'_apply] at *
  · refine ha.inj₀ x hx ?_
    simpa [hx, hx'] using (hf.1 x).symm
  · obtain ⟨x, hx, hx'⟩ := ha.surj₀ (b.ψ₀ m) (by rw [b.comm, hm, map_zero])
    refine ⟨x, hx, sub_eq_zero.1 (hb.inj₀ _ ?_ ?_)⟩
    · rw [mulVec_sub, mulVec_mulVec, f.comm, ← mulVec_mulVec, hx, hm, mulVec_zero, sub_zero]
    · rw [map_sub, hf.1, hx, map_zero, add_zero, hx', sub_self]
  · refine ha.inj₁ y (b.ψ₀ m - h y) ?_
    rw [map_sub, b.comm, ← hym, hf.2, add_sub_cancel_right]
  · obtain ⟨y, n, hyn⟩ := ha.surj₁ (b.ψ₁ m)
    obtain ⟨x, hx⟩ := hb.inj₁ (m - f.f₁ *ᵥ y) (n - h y) (by
      rw [map_sub, map_sub, hf.2, hyn]
      abel)
    exact ⟨y, x, by rw [hx, add_sub_cancel]⟩

/-- The transition scalar between two approximations is the determinant of every lift. -/
theorem exists_unique_transition {a b : Approx d} (ha : a.IsQuis) (hb : b.IsQuis) :
    ∃! t : R, ∀ f h, IsLift a b f h → f.det = t := by
  obtain ⟨f, h, hf⟩ := exists_lift a b hb
  refine ⟨f.det, fun g k hg => ?_, fun t ht => (ht f h hf).symm⟩
  obtain ⟨w, hw⟩ := exists_homotopy_of_lifts hb hf hg
  exact TwoTerm.Hom.det_eq_of_homotopy (isQuis_of_isLift ha hb hf) hw

/-- Lifts compose. -/
theorem IsLift.comp {a b c : Approx d} {f : TwoTerm.Hom a.cx b.cx} {g : TwoTerm.Hom b.cx c.cx}
    {h : (Fin a.cx.rk₁ → R) →ₗ[R] M₀} {k : (Fin b.cx.rk₁ → R) →ₗ[R] M₀} (hf : IsLift a b f h)
    (hg : IsLift b c g k) : IsLift a c (f.comp g) (h + k.comp (toLin' f.f₁)) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [TwoTerm.Hom.comp, ← mulVec_mulVec, hg.1, hf.1, LinearMap.add_apply, LinearMap.comp_apply,
      toLin'_apply, mulVec_mulVec, f.comm, ← mulVec_mulVec]
    abel
  · rw [TwoTerm.Hom.comp, ← mulVec_mulVec, hg.2, hf.2, LinearMap.add_apply, LinearMap.comp_apply,
      toLin'_apply, map_add]
    abel

/-- The identity is a lift of an approximation to itself. -/
theorem isLift_id (a : Approx d) : IsLift a a (TwoTerm.Hom.id a.cx) 0 :=
  ⟨fun x => by simp [TwoTerm.Hom.id], fun y => by simp [TwoTerm.Hom.id]⟩

end Approx

end DetCohomology
