import Canon.AlgebraicGeometry.Curve.Pfaffian
import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic.Sanity
import Canon.Lemmas.AlgebraicGeometry.Pfaffian.MaximalIsotropic
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Tests for `ω`-orthogonal bundles and Lagrangian triples

The multiplication of a ring and the hyperbolic pairing on `R × R` are symmetric perfect pairings.
Twice the multiplication of `ℤ` is injective but not surjective onto the dual, the standard
symplectic pairing on `R × R` is perfect but not symmetric unless `2 = 0`, and the zero pairing is
not perfect on a nonzero module. Over a field a bilinear form on a finite-dimensional space is a
symmetric perfect pairing if and only if it is symmetric and nondegenerate.

On the affine line the structure sheaf with the pairing `x ⊗ y ↦ x y dX` is an `ω`-orthogonal
bundle. Where an `ω`-orthogonal bundle is free on a section `q`, the differential `(q, q)` generates
`ω`, so the pairing `x ⊗ y ↦ X x y dX` is excluded. On `Spec R` over itself, where `ω = 0`, every
`ω`-orthogonal bundle is zero.

In a space of even dimension over an algebraically closed field the two subspaces of a Lagrangian
triple are any two maximal isotropic ones; in the hyperbolic plane these are the two axes. The
symplectic plane belongs to no Lagrangian triple.
-/

namespace PfaffianSanity

universe u

open Module CategoryTheory Opposite MonoidalCategory Polynomial AlgebraicGeometry

variable (R : Type*) [CommRing R]

/-- The multiplication `R × R → R` is a symmetric perfect pairing. -/
theorem isSymmetricPerfectPairing_mul :
    (LinearMap.mul R R).IsSymmetricPerfectPairing where
  symm := mul_comm
  bijective := by
    refine ⟨fun a b h => by simpa using LinearMap.congr_fun h 1, fun f => ⟨f 1, ?_⟩⟩
    ext
    simp

/-- The hyperbolic pairing `((a, b), (c, d)) ↦ a d + b c` on `R × R`. -/
def hyperbolic : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => x.1 * y.2 + x.2 * y.1)
    (fun x x' y => by simp; ring) (fun c x y => by simp; ring)
    (fun x y y' => by simp; ring) (fun c x y => by simp; ring)

/-- The symplectic pairing `((a, b), (c, d)) ↦ a d - b c` on `R × R`. -/
def symplectic : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun x x' y => by simp; ring) (fun c x y => by simp; ring)
    (fun x y y' => by simp; ring) (fun c x y => by simp; ring)

/-- The hyperbolic plane is a symmetric perfect pairing, over every ring. -/
theorem isSymmetricPerfectPairing_hyperbolic :
    (hyperbolic R).IsSymmetricPerfectPairing where
  symm x y := by simp [hyperbolic]; ring
  bijective := by
    refine ⟨fun x y h => ?_, fun f => ⟨(f (0, 1), f (1, 0)), ?_⟩⟩
    · have h₁ := LinearMap.congr_fun h (1, 0)
      have h₂ := LinearMap.congr_fun h (0, 1)
      simp [hyperbolic] at h₁ h₂
      exact Prod.ext h₂ h₁
    · ext <;> simp [hyperbolic]

/-- A perfect alternating pairing is not symmetric where `2 ≠ 0`. -/
theorem not_isSymmetricPerfectPairing_symplectic :
    ¬ (symplectic ℤ).IsSymmetricPerfectPairing := fun h => by
  have := h.symm (1, 0) (0, 1)
  simp [symplectic] at this

/-- Twice the multiplication of `ℤ` is symmetric and injective but not perfect. -/
theorem not_isSymmetricPerfectPairing_two_mul :
    ¬ ((2 : ℤ) • LinearMap.mul ℤ ℤ).IsSymmetricPerfectPairing := fun h => by
  obtain ⟨a, ha⟩ := h.bijective.2 LinearMap.id
  have := LinearMap.congr_fun ha 1
  simp at this
  omega

/-- The zero pairing on a nonzero module is not perfect. -/
theorem not_isSymmetricPerfectPairing_zero {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Nontrivial M] :
    ¬ (0 : M →ₗ[R] M →ₗ[R] N).IsSymmetricPerfectPairing := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact hx (h.bijective.1 rfl)

/-- Over a field, on a finite-dimensional space, a symmetric perfect pairing with scalar values is
the same as a nondegenerate symmetric bilinear form. -/
theorem isSymmetricPerfectPairing_iff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (B : LinearMap.BilinForm k V) :
    B.IsSymmetricPerfectPairing ↔ B.IsSymm ∧ B.Nondegenerate := by
  refine ⟨fun h => ⟨⟨h.symm⟩, ?_⟩, fun h => ⟨h.1.eq, ?_⟩⟩
  · exact (LinearMap.BilinForm.IsSymm.isRefl ⟨h.symm⟩).nondegenerate_iff_separatingLeft.2
      (LinearMap.separatingLeft_iff_ker_eq_bot.2 (LinearMap.ker_eq_bot.2 h.bijective.1))
  · exact (B.toDual h.2).bijective

/-- The product of a ring with values in a free module of rank one is a symmetric perfect
pairing. -/
theorem isSymmetricPerfectPairing_compr₂_mul {A N : Type*} [CommRing A] [AddCommGroup N]
    [Module A N] (e : A ≃ₗ[A] N) :
    ((LinearMap.mul A A).compr₂ e.toLinearMap).IsSymmetricPerfectPairing where
  symm x y := congrArg e (mul_comm x y)
  bijective := by
    refine ⟨fun x y h => ?_, fun φ => ⟨e.symm (φ 1), ?_⟩⟩
    · simpa using LinearMap.congr_fun h 1
    · ext
      simp

/-- If a free module of rank one on `q` carries a perfect pairing `B` with values in `N`, then
`B q q` generates `N`. -/
theorem span_self_eq_top {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {B : M →ₗ[A] M →ₗ[A] N} (hB : B.IsSymmetricPerfectPairing)
    (e : A ≃ₗ[A] M) : Submodule.span A {B (e 1) (e 1)} = ⊤ := by
  refine eq_top_iff.2 fun n _ => ?_
  obtain ⟨x, hx⟩ := hB.bijective.2 ((LinearMap.toSpanSingleton A N n).comp e.symm.toLinearMap)
  refine Submodule.mem_span_singleton.2 ⟨e.symm x, ?_⟩
  have h : e.symm x • e 1 = x := by rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  rw [← LinearMap.smul_apply, ← map_smul, h, LinearMap.congr_fun hx (e 1)]
  simp

section Bundle

open RT.Witnesses.AlgebraicGeometry.Curve.ThetaCharacteristic

variable (k : Type u) [Field k]

/-- The pairing `O ⊗ O → ω`, `x ⊗ y ↦ x y dX`, on the affine line. -/
noncomputable def affineLinePairing :
    Scheme.Modules.toCommPresheaf (SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf) ⊗
        Scheme.Modules.toCommPresheaf
          (SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf) ⟶
      (Scheme.relativeDifferentials (affineLine k)).toCommPresheaf :=
  (MonoidalCategory.leftUnitor (C := PresheafOfModules.{u}
    ((Spec (CommRingCat.of k[X])).presheaf ⋙ forget₂ _ _))
      (SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf).val).hom ≫
    (relativeDifferentialsIsoUnit k).inv.val

/-- The sections of `ω` over an open subset of the affine line are the multiples of `dX`. -/
noncomputable def sectionsEquiv (U : (Spec (CommRingCat.of k[X])).Opens) :
    sec k U ≃ₗ[sec k U] (Scheme.relativeDifferentials (affineLine k)).toCommPresheaf.obj (op U) :=
  ((SheafOfModules.evaluation _ (op U)).mapIso (relativeDifferentialsIsoUnit k).symm).toLinearEquiv

/-- The pairing of two functions is their product times `dX`. -/
theorem sectionPairing_affineLinePairing (U : (Spec (CommRingCat.of k[X])).Opens)
    (x y : sec k U) :
    Scheme.Modules.sectionPairing (affineLinePairing k) U x y = sectionsEquiv k U (x * y) :=
  rfl

/-- The structure sheaf of the affine line with the pairing `x ⊗ y ↦ x y dX` is an
`ω`-orthogonal bundle of rank one. -/
noncomputable def affineLineBundle [Invertible (2 : CommRingCat.of k)] :
    Scheme.OmegaOrthogonalBundle (affineLine k) where
  bundle := SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf
  quasicoherent := inferInstanceAs
    (tilde (ModuleCat.of (CommRingCat.of k[X]) (CommRingCat.of k[X]))).IsQuasicoherent
  finite U _ := inferInstanceAs (Module.Finite (sec k U) (sec k U))
  projective U _ := inferInstanceAs (Module.Projective (sec k U) (sec k U))
  pairing := affineLinePairing k
  symm U := (isSymmetricPerfectPairing_compr₂_mul (sectionsEquiv k U)).symm
  perfect U _ := isSymmetricPerfectPairing_compr₂_mul (sectionsEquiv k U)

/-- Where an `ω`-orthogonal bundle is free on a section `q`, the differential `(q, q)` generates
`ω`. -/
theorem span_sectionPairing_eq_top {X : Scheme.{u}} {R : CommRingCat.{u}} [Invertible (2 : R)]
    {f : X ⟶ Spec R} (Q : Scheme.OmegaOrthogonalBundle f) {U : X.Opens} (hU : IsAffineOpen U)
    (e : (X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U) ≃ₗ[
      (X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U)] Q.bundle.toCommPresheaf.obj (op U)) :
    Submodule.span ((X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U))
      {Scheme.Modules.sectionPairing Q.pairing U (e 1) (e 1)} = ⊤ :=
  span_self_eq_top (Q.perfect U hU) e

/-- Over a base `Spec R` in place of a curve the differentials vanish, and with them every
`ω`-orthogonal bundle. -/
theorem subsingleton_sections_id {R : CommRingCat.{u}} [Invertible (2 : R)]
    (Q : Scheme.OmegaOrthogonalBundle (𝟙 (Spec R))) {U : (Spec R).Opens} (hU : IsAffineOpen U) :
    Subsingleton (Q.bundle.toCommPresheaf.obj (op U)) := by
  have : Subsingleton
      ((Scheme.relativeDifferentials (𝟙 (Spec R))).toCommPresheaf.obj (op U)) :=
    subsingleton_of_forall_eq 0 fun s : Γ(Scheme.relativeDifferentials (𝟙 (Spec R)), U) =>
      congrArg (fun φ => Scheme.Modules.Hom.app φ U s)
        ((Scheme.isZero_relativeDifferentials_id R).eq_of_src (𝟙 _) 0)
  refine ⟨fun x y => (Q.perfect U hU).bijective.1 ?_⟩
  ext z
  exact Subsingleton.elim _ _

end Bundle

/-- The subspaces of the hyperbolic plane that are their own orthogonal are its two axes. -/
theorem orthogonal_hyperbolic_eq_self_iff {k : Type*} [Field k] [Invertible (2 : k)]
    (L : Submodule k (k × k)) :
    LinearMap.BilinForm.orthogonal (hyperbolic k) L = L ↔
      L = Submodule.prod ⊤ ⊥ ∨ L = Submodule.prod ⊥ ⊤ := by
  have hB (x y : k × k) : hyperbolic k x y = x.1 * y.2 + x.2 * y.1 := rfl
  constructor
  · intro h
    have hL {v w : k × k} (hv : v ∈ L) (hw : w ∈ L) : v.1 * w.2 + v.2 * w.1 = 0 := by
      rw [← h] at hw
      exact hw v hv
    by_cases h₁ : ∃ v ∈ L, v.1 ≠ 0
    · obtain ⟨v, hv, hv₁⟩ := h₁
      have hv₂ : v.2 = 0 := by
        have := hL hv hv
        have : 2 * (v.1 * v.2) = 0 := by linear_combination this
        simpa [hv₁, Invertible.ne_zero] using this
      have hle : L ≤ Submodule.prod ⊤ ⊥ := fun w hw => by
        have := hL hv hw
        exact ⟨trivial, by simpa [hv₂, hv₁] using this⟩
      refine .inl (le_antisymm hle fun w hw => ?_)
      have hw₂ : w.2 = 0 := hw.2
      have : (w.1 * v.1⁻¹) • v = w := Prod.ext (by simp [hv₁]) (by simp [hv₂, hw₂])
      exact this ▸ L.smul_mem _ hv
    · push Not at h₁
      refine .inr (le_antisymm (fun w hw => ⟨h₁ w hw, trivial⟩) fun w hw => ?_)
      rw [← h]
      intro v hv
      have hw₁ : w.1 = 0 := hw.1
      exact (hB v w).trans (by rw [h₁ v hv, hw₁, zero_mul, mul_zero, add_zero])
  · rintro (rfl | rfl) <;> ext w
    · refine ⟨fun h => ⟨trivial, ?_⟩, fun h v hv => ?_⟩
      · simpa [hB] using h (1, 0) ⟨trivial, rfl⟩
      · have h₂ : w.2 = 0 := h.2
        have h₃ : v.2 = 0 := hv.2
        exact (hB v w).trans (by rw [h₂, h₃, zero_mul, mul_zero, add_zero])
    · refine ⟨fun h => ⟨?_, trivial⟩, fun h v hv => ?_⟩
      · simpa [hB] using h (0, 1) ⟨rfl, trivial⟩
      · have h₂ : w.1 = 0 := h.1
        have h₃ : v.1 = 0 := hv.1
        exact (hB v w).trans (by rw [h₂, h₃, zero_mul, mul_zero, add_zero])

/-- The symplectic plane belongs to no Lagrangian triple, although each of its lines is its own
orthogonal. -/
theorem not_exists_lagrangianTriple_symplectic [Invertible (2 : ℚ)] :
    ¬ ∃ T : LinearMap.BilinForm.LagrangianTriple ℚ (ℚ × ℚ), T.form = symplectic ℚ := by
  rintro ⟨T, hT⟩
  have h := T.isSymm.eq (1, 0) (0, 1)
  simp [hT, symplectic] at h
  norm_num at h

/-- **The source's Lagrangian triples.** Over an algebraically closed field, in a space of even
finite dimension with a nondegenerate symmetric form, two subspaces make up a Lagrangian triple
exactly when both are maximal isotropic. -/
theorem exists_lagrangianTriple_iff {k V : Type*} [Field k] [IsAlgClosed k] [Invertible (2 : k)]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (hV : Even (finrank k V))
    {B : LinearMap.BilinForm k V} (hB : B.IsSymm) (hB' : B.Nondegenerate) (L M : Submodule k V) :
    (∃ T : LinearMap.BilinForm.LagrangianTriple k V, T.form = B ∧ T.plus = L ∧ T.minus = M) ↔
      Maximal (fun N => N ≤ B.orthogonal N) L ∧ Maximal (fun N => N ≤ B.orthogonal N) M := by
  rw [← FurtherNotions.Pfaffian.orthogonal_eq_self_iff_maximal hV hB hB',
    ← FurtherNotions.Pfaffian.orthogonal_eq_self_iff_maximal hV hB hB']
  constructor
  · rintro ⟨T, rfl, rfl, rfl⟩
    exact ⟨T.orthogonal_plus, T.orthogonal_minus⟩
  · exact fun h => ⟨⟨B, hB, hB', L, M, h.1, h.2⟩, rfl, rfl, rfl⟩

end PfaffianSanity
