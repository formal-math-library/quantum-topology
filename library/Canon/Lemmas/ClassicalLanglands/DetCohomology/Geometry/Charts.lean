import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Coordinate
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Kernel

/-!
# The sections on two charts as lattices

For a quasi-coherent module on `X × S`, an affine `V ⊆ S`, and an affine `U ⊆ X` with a function
`t` invertible exactly on `U'`, the restriction from `U × V` to `U' × V` is a chart for the
automorphism multiplication by `t`, once the sections on `U × V` are projective over the
polynomials in `t`.

## Main statements

* `AlgebraicGeometry.DetCohomology.shiftEquiv`: multiplication by an invertible function.
* `AlgebraicGeometry.DetCohomology.isChart_resBox`.
* `AlgebraicGeometry.DetCohomology.pairDiff_eq_coprod`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Polynomial
open ClassicalLanglands.DetCohomology.Lattice

namespace ClassicalLanglands.DetCohomology.Lattice

variable {R M₀ M : Type*} [CommRing R] [AddCommGroup M₀] [Module R[X] M₀] [Module R M₀]
  [AddCommGroup M] [Module R M] {t : M ≃ₗ[R] M} {ι : M₀ →ₗ[R] M}

/-- The negative of a chart is a chart. -/
theorem IsChart.neg (h : IsChart t ι) : IsChart t (-ι) where
  map_X p := by simp [h.map_X]
  injective := fun x y e => h.injective (neg_injective e)
  exists_pow_mem m := by
    obtain ⟨n, p, hp⟩ := h.exists_pow_mem m
    exact ⟨n, -p, by simp [hp]⟩

end ClassicalLanglands.DetCohomology.Lattice

namespace AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E : (Total f S).Modules} {U U' : X.Opens} {V : S.left.Opens}

theorem coordFun_one (U : X.Opens) (V : S.left.Opens) :
    coordFun (f := f) (1 : Γ(X, U)) V = 1 :=
  map_one _

theorem coordFun_mul (a b : Γ(X, U)) :
    coordFun (f := f) (a * b) V = coordFun (f := f) a V * coordFun (f := f) b V :=
  map_mul _ _ _

/-- Restriction of a coordinate. -/
theorem map_coordFun (h : U' ≤ U) (t : Γ(X, U)) :
    (Total f S).presheaf.map (homOfLE (box_mono (f := f) (V' := V) h le_rfl)).op
        (coordFun (f := f) t V) = coordFun (X.presheaf.map (homOfLE h).op t) V := by
  simp only [coordFun, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.map_appLE]

/-- The locus where a coordinate is invertible. -/
theorem basicOpen_coordFun (t : Γ(X, U)) :
    (Total f S).basicOpen (coordFun (f := f) t V) = box f S (X.basicOpen t) V := by
  rw [coordFun, Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res,
    ← Scheme.preimage_basicOpen]
  ext x
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨X.basicOpen_le t h.1, h.2⟩, h.1⟩⟩

variable (E V) in
/-- Multiplication by a function with inverse, on sections over `U × V`. -/
def shiftEquiv (a b : Γ(X, U)) (h : a * b = 1) :
    Γ(E, box f S U V) ≃ₗ[Γ(S.left, V)] Γ(E, box f S U V) where
  toFun m := coordFun (f := f) a V • m
  invFun m := coordFun (f := f) b V • m
  map_add' := smul_add _
  map_smul' r m := smul_comm _ ((pullback.snd f S.hom).appLE V (box f S U V)
    (box_le_preimage U V) r) m
  left_inv m := by
    dsimp only
    rw [← mul_smul, ← coordFun_mul, mul_comm, h, coordFun_one, one_smul]
  right_inv m := by
    dsimp only
    rw [← mul_smul, ← coordFun_mul, h, coordFun_one, one_smul]

theorem shiftEquiv_symm (a b : Γ(X, U)) (h : a * b = 1) :
    (shiftEquiv E V a b h).symm = shiftEquiv E V b a ((mul_comm b a).trans h) :=
  rfl

theorem shiftEquiv_zpow_apply (a b : Γ(X, U)) (h : a * b = 1) (n : ℕ)
    (m : Γ(E, box f S U V)) :
    (shiftEquiv E V a b h ^ (n : ℤ)) m = coordFun (f := f) a V ^ n • m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, zpow_add, zpow_one, LinearEquiv.mul_apply, ih, pow_succ',
      mul_smul]
    rfl

/-- Restriction to the locus where the coordinate is invertible is a chart. -/
theorem isChart_resBox [E.IsQuasicoherent] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hU' : U' ≤ U) (t : Γ(X, U)) (ht : X.basicOpen t = U') {a b : Γ(X, U')}
    (ha : X.presheaf.map (homOfLE hU').op t = a) (h : a * b = 1)
    (hP : letI := polyModule (E := E) t V
      Module.Projective (Polynomial Γ(S.left, V)) Γ(E, box f S U V)) :
    letI := polyModule (E := E) t V
    IsChart (shiftEquiv E V a b h) (resBox (E := E) (f := f) (V := V) hU') := by
  let := polyModule (E := E) t V
  have hres : ∀ m : Γ(E, box f S U V),
      resBox (V := V) hU' (coordFun (f := f) t V • m) = coordFun (f := f) a V • resBox (V := V) hU' m := fun m =>
    (E.map_smul (homOfLE (box_mono hU' le_rfl)) (coordFun (f := f) t V) m).trans
      (congrArg (· • resBox (V := V) hU' m) ((map_coordFun hU' t).trans (by rw [ha])))
  have hbo : (Total f S).basicOpen (coordFun (f := f) t V) = box f S U' V := by
    rw [basicOpen_coordFun, ht]
  have hloc := Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := E)
    (isAffineOpen_box (f := f) hU hV)
  have hX : ∀ m : Γ(E, box f S U V), (Polynomial.X : Polynomial Γ(S.left, V)) • m =
      coordFun (f := f) t V • m := fun m => by
    change chartHom (f := f) t V Polynomial.X • m = _
    rw [chartHom_X]
  refine ⟨fun m => (congrArg (resBox hU') (hX m)).trans (hres m), ?_, fun y => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro m hm
    have hm' : E.res ((Total f S).basicOpen_le (coordFun (f := f) t V)) m = 0 := by
      refine Scheme.Modules.res_injective_of_le (M := E) hbo.ge hbo.le ?_
      rw [Scheme.Modules.res_res]
      exact hm.trans (map_zero (E.presheaf.map (homOfLE hbo.ge).op).hom).symm
    obtain ⟨n, hn⟩ := hloc.exists_torsion _ _ hm'
    have hn' : (Polynomial.X : Polynomial Γ(S.left, V)) ^ n • m = 0 := by
      change chartHom (f := f) t V (Polynomial.X ^ n) • m = 0
      rwa [map_pow, chartHom_X]
    obtain ⟨s, hs⟩ := Module.projective_def'.1 hP
    have hinj : Function.Injective s := Function.LeftInverse.injective
      (g := Finsupp.linearCombination (Polynomial Γ(S.left, V)) id)
      fun x => LinearMap.congr_fun hs x
    refine hinj ?_
    have e := congrArg s hn'
    rw [map_smul, map_zero] at e
    rw [map_zero]
    ext q : 1
    have e' := congrArg (fun v => v q) e
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at e'
    exact (Polynomial.monic_X_pow n).isRegular.left.mul_left_eq_zero_iff.1 e'
  · obtain ⟨n, x, hx⟩ := hloc.exists_lift (coordFun (f := f) t V) (E.res hbo.le y)
    refine ⟨n, x, ?_⟩
    rw [shiftEquiv_zpow_apply]
    refine Scheme.Modules.res_injective_of_le (M := E) hbo.le hbo.ge ?_
    change E.res hbo.le (E.res (box_mono hU' le_rfl) x) = _
    rw [Scheme.Modules.res_res, Scheme.Modules.res_smul]
    refine hx.trans (congrArg (· • E.res hbo.le y) ?_)
    rw [map_pow, ← ha, ← map_coordFun hU', ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

variable (E V) in
/-- The complex of two opens as the sum of two charts. -/
theorem pairDiff_eq_coprod (U₀ U₁ : X.Opens) :
    pairDiff E V U₀ U₁ =
      (-(resBox (inf_le_left : U₀ ⊓ U₁ ≤ U₀))).coprod (resBox (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) := by
  refine LinearMap.ext fun p => ?_
  simp [pairDiff, sub_eq_neg_add]

end AlgebraicGeometry.DetCohomology
