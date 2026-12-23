import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Extension
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Resolution
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Determinants along a map with cokernel in degree zero

For an injective map of complexes `(M₀ → M₁) → (N₀ → N₁)` whose cokernel has cohomology only in
degree `0`, free with a basis given by classes `τ`, an approximation of the first complex extends
along the lifts of `τ` to one of the second. A change of the approximation and of the basis changes
the determinant of the extension by the product of the two changes. This is how the determinant of
cohomology changes under a twist by a divisor.

## Main statements

* `DetCohomology.Inclusion.Framing.isQuis_approx`: the extension is an approximation.
* `DetCohomology.Inclusion.Framing.exists_triangular`: two extensions differ by a triangular map.
* `DetCohomology.Inclusion.Framing.det_lift`: the determinant of any lift between two extensions.
-/

open Matrix

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R]

namespace TwoTerm

/-- The free module `R^n` as a complex in degree `0`. -/
abbrev degreeZero (R : Type u) [Zero R] (n : ℕ) : TwoTerm R := ⟨n, 0, 0⟩

/-- A matrix as a map of complexes in degree `0`. -/
abbrev degreeZeroHom {m n : ℕ} (g : Matrix (Fin n) (Fin m) R) :
    Hom (degreeZero R m) (degreeZero R n) :=
  ⟨g, 0, Subsingleton.elim _ _⟩

/-- An invertible matrix is a quasi-isomorphism in degree `0`, and its determinant is the
determinant of the matrix. -/
theorem Hom.isQuis_degreeZeroHom {n : ℕ} (g : Matrix (Fin n) (Fin n) R) (hg : IsUnit g.det) :
    (degreeZeroHom g).IsQuis ∧ (degreeZeroHom g).det = g.det := by
  classical
  let s : Splitting (degreeZeroHom g) :=
    { u := 0
      v := 0
      inv := fromBlocks g⁻¹ 0 0 0
      section_eq := Subsingleton.elim _ _
      block_mul_inv := by
        ext (i | i) (j | j)
        · simp [block, fromBlocks_multiply, ← fromBlocks_one, mul_nonsing_inv g hg]
        · exact j.elim0
        · exact i.elim0
        · exact i.elim0
      inv_mul_block := by
        ext (i | i) (j | j)
        · simp [block, fromBlocks_multiply, ← fromBlocks_one, nonsing_inv_mul g hg]
        · exact j.elim0
        · exact i.elim0
        · exact i.elim0 }
  refine ⟨⟨s⟩, ?_⟩
  rw [det_eq s, blockDet, dif_pos rfl]
  simp only [sign, zero_mul, pow_zero, one_mul]
  rw [numberedDet_self]
  change (fromBlocks g 0 0 0).det = g.det
  rw [det_fromBlocks_zero₂₁, det_isEmpty (A := (0 : Matrix (Fin 0) (Fin 0) R)), mul_one]

end TwoTerm

variable {M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]

/-- An injective map of two-term complexes whose cokernel has no cohomology in degree `1`. -/
structure Inclusion (d : M₀ →ₗ[R] M₁) (d' : N₀ →ₗ[R] N₁) where
  /-- The component in degree `0`. -/
  i₀ : M₀ →ₗ[R] N₀
  /-- The component in degree `1`. -/
  i₁ : M₁ →ₗ[R] N₁
  comm : ∀ m, d' (i₀ m) = i₁ (d m)
  injective₀ : Function.Injective i₀
  injective₁ : Function.Injective i₁
  surjective₁ : ∀ m, ∃ m₁ n, m = i₁ m₁ + d' n

namespace Inclusion

variable {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁}

/-- Lifts `τ` of a basis of the cohomology of the cokernel in degree `0`, with their images under
the differential written through an approximation of the first complex. -/
structure Framing (I : Inclusion d d') (a : Approx d) (n : ℕ) where
  /-- The lifts of the basis. -/
  τ : Fin n → N₀
  /-- Their images under the differential. -/
  e : Matrix (Fin a.cx.rk₁) (Fin n) R
  eq : ∀ j, d' (τ j) = I.i₁ (a.ψ₁ (e *ᵥ Pi.single j 1))
  span : ∀ (x : N₀) (m : M₁), d' x = I.i₁ m → ∃ (c : Fin n → R) (z : M₀), x = ofColumns τ c + I.i₀ z
  indep : ∀ (c : Fin n → R) (z : M₀), ofColumns τ c = I.i₀ z → c = 0

namespace Framing

variable {I : Inclusion d d'} {a b : Approx d} {n : ℕ} (F : Framing I a n)

/-- The differential of any combination of the lifts. -/
theorem d'_ofColumns (c : Fin n → R) : d' (ofColumns F.τ c) = I.i₁ (a.ψ₁ (F.e *ᵥ c)) := by
  have h : d' ∘ₗ ofColumns F.τ = I.i₁ ∘ₗ a.ψ₁ ∘ₗ toLin' F.e :=
    ext_single fun j => by simp [ofColumns_single, toLin'_apply, F.eq j]
  simpa [toLin'_apply] using LinearMap.congr_fun h c

/-- The extension of the approximation along the lifts. -/
noncomputable abbrev approx : Approx d' where
  cx := TwoTerm.extension a.cx (TwoTerm.degreeZero R n) F.e
  ψ₀ := (I.i₀ ∘ₗ a.ψ₀) ∘ₗ LinearMap.funLeft R R (finSumFinEquiv ∘ Sum.inl) +
    ofColumns F.τ ∘ₗ LinearMap.funLeft R R (finSumFinEquiv ∘ Sum.inr)
  ψ₁ := (I.i₁ ∘ₗ a.ψ₁) ∘ₗ LinearMap.funLeft R R (finSumFinEquiv ∘ Sum.inl)
  comm x := by
    have h : ((TwoTerm.extension a.cx (TwoTerm.degreeZero R n) F.e).d *ᵥ x) ∘
        (finSumFinEquiv ∘ Sum.inl) =
        a.cx.d *ᵥ (x ∘ (finSumFinEquiv ∘ Sum.inl)) + F.e *ᵥ (x ∘ (finSumFinEquiv ∘ Sum.inr)) := by
      rw [submatrix_mulVec_equiv, fromBlocks_mulVec]
      ext i
      simp [Function.comp_def]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, I.comm, a.comm,
      F.d'_ofColumns]
    simp only [LinearMap.funLeft, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h, map_add, map_add]

/-- The extension takes a pair to the combination of the two parts. -/
theorem approx_ψ₀ (u : Fin a.cx.rk₀ → R) (c : Fin n → R) :
    F.approx.ψ₀ (Sum.elim u c ∘ finSumFinEquiv.symm) = I.i₀ (a.ψ₀ u) + ofColumns F.τ c := by
  simp [LinearMap.funLeft, Function.comp_def, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right]

/-- The differential of the extension on a pair. -/
theorem approx_d (u : Fin a.cx.rk₀ → R) (c : Fin n → R) :
    F.approx.cx.d *ᵥ (Sum.elim u c ∘ finSumFinEquiv.symm) =
      Sum.elim (a.cx.d *ᵥ u + F.e *ᵥ c) 0 ∘ finSumFinEquiv.symm := by
  change (fromBlocks a.cx.d F.e 0 (0 : Matrix (Fin 0) (Fin n) R)).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm *ᵥ _ = _
  rw [submatrix_mulVec_equiv, fromBlocks_mulVec]
  ext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i
  · simp [Function.comp_def]
  · exact i.elim0

/-- Every vector of the extension in degree `0` is a pair. -/
theorem exists_pair₀ (x : Fin F.approx.cx.rk₀ → R) :
    ∃ u c, x = Sum.elim u c ∘ finSumFinEquiv.symm := by
  refine ⟨x ∘ (finSumFinEquiv ∘ Sum.inl), x ∘ (finSumFinEquiv ∘ Sum.inr), funext fun i => ?_⟩
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i <;> simp [Function.comp_apply]

/-- Every vector of the extension in degree `1` comes from the approximation. -/
theorem exists_pair₁ (y : Fin F.approx.cx.rk₁ → R) :
    ∃ w, y = Sum.elim w (0 : Fin 0 → R) ∘ finSumFinEquiv.symm := by
  refine ⟨y ∘ (finSumFinEquiv ∘ Sum.inl), funext fun i => ?_⟩
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i
  · simp [Function.comp_apply]
  · exact i.elim0

/-- The extension takes a vector of degree `1` through the inclusion. -/
theorem approx_ψ₁ (w : Fin a.cx.rk₁ → R) :
    F.approx.ψ₁ (Sum.elim w (0 : Fin 0 → R) ∘ finSumFinEquiv.symm) = I.i₁ (a.ψ₁ w) := by
  simp [LinearMap.funLeft, Function.comp_def, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right]

/-- The extension of a quasi-isomorphism is one. -/
theorem isQuis_approx (ha : a.IsQuis) : F.approx.IsQuis := by
  constructor
  · intro x hx hx'
    obtain ⟨u, c, rfl⟩ := F.exists_pair₀ x
    rw [F.approx_d] at hx
    rw [F.approx_ψ₀, add_comm, add_eq_zero_iff_eq_neg, ← map_neg] at hx'
    obtain rfl := F.indep c _ hx'
    rw [map_zero] at hx'
    have hu : a.ψ₀ u = 0 := neg_eq_zero.1 (I.injective₀ (by rw [← hx', map_zero]))
    have hdu : a.cx.d *ᵥ u = 0 := funext fun i => by
      simpa using congr_fun hx (finSumFinEquiv (Sum.inl i))
    rw [ha.inj₀ u hdu hu]
    ext i
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i <;> simp [Function.comp_apply]
  · intro m hm
    obtain ⟨c, z, rfl⟩ := F.span m 0 (by rw [hm, map_zero])
    rw [map_add, F.d'_ofColumns, I.comm, ← map_add, ← map_zero I.i₁] at hm
    have hm' := I.injective₁ hm
    obtain ⟨u, hu⟩ := ha.inj₁ (-(F.e *ᵥ c)) z (by
      rw [map_neg]; exact neg_eq_of_add_eq_zero_right hm')
    obtain ⟨w, hw, hw'⟩ := ha.surj₀ (z - a.ψ₀ u) (by
      rw [map_sub, a.comm, hu, map_neg, sub_neg_eq_add, add_comm, hm'])
    refine ⟨Sum.elim (u + w) c ∘ finSumFinEquiv.symm, ?_, ?_⟩
    · rw [F.approx_d, mulVec_add, hu, hw]
      ext i
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i <;> simp [Function.comp_apply]
    · rw [F.approx_ψ₀, map_add a.ψ₀, hw', add_sub_cancel, add_comm]
  · intro y m hym
    obtain ⟨w, rfl⟩ := F.exists_pair₁ y
    rw [F.approx_ψ₁] at hym
    obtain ⟨c, z, rfl⟩ := F.span m _ hym.symm
    rw [map_add, F.d'_ofColumns, I.comm, ← map_add] at hym
    obtain ⟨u, hu⟩ := ha.inj₁ (w - F.e *ᵥ c) z (by
      rw [map_sub, I.injective₁ hym, add_sub_cancel_left])
    exact ⟨Sum.elim u c ∘ finSumFinEquiv.symm, by rw [F.approx_d, hu, sub_add_cancel]⟩
  · intro m
    obtain ⟨m₁, k, rfl⟩ := I.surjective₁ m
    obtain ⟨y, l, rfl⟩ := ha.surj₁ m₁
    exact ⟨Sum.elim y (0 : Fin 0 → R) ∘ finSumFinEquiv.symm, I.i₀ l + k, by
      rw [F.approx_ψ₁, map_add, map_add, I.comm, add_assoc]⟩

/-- Two extensions whose bases differ by `g` are connected by a map that is triangular, with a
lift between the approximations and `g` on the diagonal, and compatible with both. -/
theorem exists_triangular (G : Framing I b n) (hb : b.IsQuis) {f : TwoTerm.Hom a.cx b.cx}
    {h : (Fin a.cx.rk₁ → R) →ₗ[R] M₀} (hf : Approx.IsLift a b f h) {g : Matrix (Fin n) (Fin n) R}
    (hg : ∀ j, ∃ z, F.τ j = ofColumns G.τ (g *ᵥ Pi.single j 1) + I.i₀ z) :
    ∃ (T : TwoTerm.Hom F.approx.cx G.approx.cx) (k : (Fin F.approx.cx.rk₁ → R) →ₗ[R] N₀)
      (g₀ : Matrix (Fin b.cx.rk₀) (Fin n) R),
      T.IsTriangular f (TwoTerm.degreeZeroHom g) g₀ 0 ∧ Approx.IsLift F.approx G.approx T k := by
  choose z hz using hg
  have key : ∀ j, ∃ x, b.cx.d *ᵥ x =
      f.f₁ *ᵥ (F.e *ᵥ Pi.single j 1) - G.e *ᵥ (g *ᵥ Pi.single j 1) ∧
        b.ψ₀ x = z j + h (F.e *ᵥ Pi.single j 1) := by
    intro j
    have hj : b.ψ₁ (f.f₁ *ᵥ (F.e *ᵥ Pi.single j 1) - G.e *ᵥ (g *ᵥ Pi.single j 1)) =
        d (z j + h (F.e *ᵥ Pi.single j 1)) := by
      apply I.injective₁
      rw [map_sub, map_sub, hf.2, map_add, map_add, map_add, ← G.d'_ofColumns, ← F.eq j, hz j,
        map_add, I.comm]
      abel
    obtain ⟨x, hx⟩ := hb.inj₁ _ _ hj
    obtain ⟨w, hw, hw'⟩ := hb.surj₀ (z j + h (F.e *ᵥ Pi.single j 1) - b.ψ₀ x) (by
      rw [map_sub, b.comm, hx, ← hj, sub_self])
    exact ⟨x + w, by rw [mulVec_add, hw, add_zero, hx], by rw [map_add, hw', add_sub_cancel]⟩
  choose x hx hx' using key
  let g₀ : Matrix (Fin b.cx.rk₀) (Fin n) R := Matrix.of fun i j => x j i
  have hg₀ : ∀ j, g₀ *ᵥ Pi.single j 1 = x j := fun j => funext fun i => by simp [g₀]
  have hde : ∀ c, b.cx.d *ᵥ (g₀ *ᵥ c) + G.e *ᵥ (g *ᵥ c) = f.f₁ *ᵥ (F.e *ᵥ c) := by
    intro c
    have e : toLin' b.cx.d ∘ₗ toLin' g₀ + toLin' G.e ∘ₗ toLin' g = toLin' f.f₁ ∘ₗ toLin' F.e :=
      ext_single fun j => by simp only [LinearMap.add_apply, LinearMap.comp_apply, toLin'_apply,
        hg₀, hx, sub_add_cancel]
    simpa [toLin'_apply] using LinearMap.congr_fun e c
  have hψ : ∀ c, I.i₀ (b.ψ₀ (g₀ *ᵥ c)) + ofColumns G.τ (g *ᵥ c) =
      ofColumns F.τ c + I.i₀ (h (F.e *ᵥ c)) := by
    intro c
    have e : I.i₀ ∘ₗ b.ψ₀ ∘ₗ toLin' g₀ + ofColumns G.τ ∘ₗ toLin' g =
        ofColumns F.τ + I.i₀ ∘ₗ h ∘ₗ toLin' F.e :=
      ext_single fun j => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, toLin'_apply, hg₀, hx', map_add,
          ofColumns_single]
        rw [hz j]
        abel
    simpa [toLin'_apply] using LinearMap.congr_fun e c
  let T₀ : Matrix (Fin G.approx.cx.rk₀) (Fin F.approx.cx.rk₀) R :=
    (fromBlocks f.f₀ g₀ 0 g).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let T₁ : Matrix (Fin G.approx.cx.rk₁) (Fin F.approx.cx.rk₁) R :=
    (fromBlocks f.f₁ 0 0 (0 : Matrix (Fin 0) (Fin 0) R)).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm
  have h₀ : ∀ u c, T₀ *ᵥ (Sum.elim u c ∘ finSumFinEquiv.symm) =
      Sum.elim (f.f₀ *ᵥ u + g₀ *ᵥ c) (g *ᵥ c) ∘ finSumFinEquiv.symm := fun u c => by
    rw [submatrix_mulVec_equiv, fromBlocks_mulVec]
    simp [Function.comp_def]
  have h₁ : ∀ w, T₁ *ᵥ (Sum.elim w (0 : Fin 0 → R) ∘ finSumFinEquiv.symm) =
      Sum.elim (f.f₁ *ᵥ w) (0 : Fin 0 → R) ∘ finSumFinEquiv.symm := fun w => by
    rw [submatrix_mulVec_equiv, fromBlocks_mulVec]
    simp [Function.comp_def]
  have hcomm : G.approx.cx.d * T₀ = T₁ * F.approx.cx.d := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    obtain ⟨u, c, rfl⟩ := F.exists_pair₀ x
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, h₀, G.approx_d, F.approx_d,
      h₁, mulVec_add, add_assoc, hde, mulVec_add f.f₁, mulVec_mulVec u f.f₁, ← f.comm,
      ← mulVec_mulVec]
  refine ⟨⟨T₀, T₁, hcomm⟩,
    (I.i₀ ∘ₗ h) ∘ₗ LinearMap.funLeft R R (finSumFinEquiv ∘ Sum.inl), g₀, ?_, ?_, ?_⟩
  · exact ⟨by simp [T₀], by simp [T₁]⟩
  · intro x
    obtain ⟨u, c, rfl⟩ := F.exists_pair₀ x
    rw [h₀, G.approx_ψ₀, F.approx_d, F.approx_ψ₀, map_add b.ψ₀, hf.1, map_add, map_add]
    simp only [LinearMap.comp_apply, LinearMap.funLeft, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_def, Equiv.symm_apply_apply, Sum.elim_inl, map_add]
    rw [add_assoc, hψ]
    abel
  · intro y
    obtain ⟨w, rfl⟩ := F.exists_pair₁ y
    rw [h₁, G.approx_ψ₁, F.approx_ψ₁, hf.2, map_add, ← I.comm]
    simp [LinearMap.funLeft, Function.comp_def]

/-- A lift between two extensions has, up to the signs of the extensions, the determinant of a
lift between the approximations times the determinant of the change of basis. -/
theorem det_lift (G : Framing I b n) (ha : a.IsQuis) (hb : b.IsQuis) {f : TwoTerm.Hom a.cx b.cx}
    {h : (Fin a.cx.rk₁ → R) →ₗ[R] M₀} (hf : Approx.IsLift a b f h) {g : Matrix (Fin n) (Fin n) R}
    (hg : ∀ j, ∃ z, F.τ j = ofColumns G.τ (g *ᵥ Pi.single j 1) + I.i₀ z) (hu : IsUnit g.det)
    {T : TwoTerm.Hom F.approx.cx G.approx.cx} {k : (Fin F.approx.cx.rk₁ → R) →ₗ[R] N₀}
    (hT : Approx.IsLift F.approx G.approx T k) :
    TwoTerm.Hom.extSign a.cx (TwoTerm.degreeZero R n) *
      TwoTerm.Hom.extSign b.cx (TwoTerm.degreeZero R n) * T.det = f.det * g.det := by
  obtain ⟨T', k', g₀, htri, hT'⟩ := F.exists_triangular G hb hf hg
  obtain ⟨hg', hdet⟩ := TwoTerm.Hom.isQuis_degreeZeroHom g hu
  obtain ⟨-, h'⟩ := TwoTerm.Hom.det_ext htri (Approx.isQuis_of_isLift ha hb hf) hg'
  obtain ⟨w, hw⟩ := Approx.exists_homotopy_of_lifts (G.isQuis_approx hb) hT' hT
  rw [TwoTerm.Hom.det_eq_of_homotopy
    (Approx.isQuis_of_isLift (F.isQuis_approx ha) (G.isQuis_approx hb) hT') hw, h', hdet]

end Framing

end Inclusion

end DetCohomology
