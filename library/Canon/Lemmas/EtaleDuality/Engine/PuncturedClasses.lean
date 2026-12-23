import Canon.Lemmas.Supplements.EtaleCohomology.KummerTower
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars

/-!
# Classes of roots of unity on punctured lines

Let `Ω` be a field over an algebraically closed field `k`, and `B` a strictly local algebra over
`Ω`. We describe the torsion classes of a resolution of units on the punctured line over `B`, as the
base change of the punctured line over `Ω`: they vanish in degrees at least two, and in degree one
they are the multiples of a class that comes from `Ω`.

## Main results

* `EtaleDuality.isTorsionBoundary_punctured`: degrees at least two.
* `EtaleDuality.exists_kummerClass`: degree one.
-/

universe u

open LaurentPolynomial TensorProduct Algebra.TensorProduct StatementNotions
  StatementNotions.EtaleCohomology Supplements.EtaleCohomology

noncomputable section

namespace EtaleDuality

section

variable {k Ω B M : Type u} [CommRing k] [CommRing Ω] [Algebra k Ω] (J : FlasqueComplex.{u, u} k)
  [CommRing B] [Algebra Ω B] [Algebra k B] [IsScalarTower k Ω B] [CommRing M] [Algebra k M]

omit [CommRing Ω] [Algebra k Ω] [Algebra Ω B] [IsScalarTower k Ω B] in
variable (B) in
/-- Torsion cocycles that are differentials have images of the same kind. -/
theorem nsmul_d_map_eq_zero {n N : ℕ} {v : J.obj n M} (hv : N • J.d n M v = 0) :
    N • J.d n (B ⊗[k] M) (J.map n includeRight v) = 0 := by
  rw [J.d_map, ← map_nsmul, hv, map_zero]

variable (Ω B M) in
/-- The values of a complex on a base change in two steps. -/
def baseChangeEquiv (n : ℕ) : (J.restrictScalars Ω).obj n (B ⊗[Ω] (Ω ⊗[k] M)) ≃+
    J.obj n (B ⊗[k] M) :=
  (J.restrictScalarsEquiv Ω _ n).trans ((J.X n).mapIso (CommAlgCat.isoMk
    ((cancelBaseChange k Ω B B M).restrictScalars k))).addCommGroupIsoToAddEquiv

/-- The differentials on a base change in two steps. -/
theorem baseChangeEquiv_d (n : ℕ) (x : (J.restrictScalars Ω).obj n (B ⊗[Ω] (Ω ⊗[k] M))) :
    baseChangeEquiv Ω B M J (n + 1) ((J.restrictScalars Ω).d n _ x) =
      J.d n _ (baseChangeEquiv Ω B M J n x) :=
  (congrArg _ (FlasqueComplex.restrictScalarsEquiv_d x)).trans
    (J.d_map (n := n) ((cancelBaseChange k Ω B B M).restrictScalars k).toAlgHom _).symm

variable (M) in
/-- The class of an element of `M` on the base change to `Ω`. -/
def baseClass (n : ℕ) (v : J.obj n M) : (J.restrictScalars Ω).obj n (Ω ⊗[k] M) :=
  (J.restrictScalarsEquiv Ω _ n).symm (J.map n includeRight v)

/-- The base change in two steps of the class of an element of `M`. -/
theorem baseChangeEquiv_map_baseClass (n : ℕ) (v : J.obj n M) :
    baseChangeEquiv Ω B M J n ((J.restrictScalars Ω).map n includeRight (baseClass M J n v)) =
      J.map n includeRight v := by
  have h₁ : ((cancelBaseChange k Ω B B M).restrictScalars k).toAlgHom.comp
      (((includeRight : Ω ⊗[k] M →ₐ[Ω] B ⊗[Ω] (Ω ⊗[k] M)).restrictScalars k).comp includeRight) =
        (includeRight : M →ₐ[k] B ⊗[k] M) := by
    ext m
    exact (cancelBaseChange_tmul k Ω B B M 1 1 m).trans (by rw [one_smul]; rfl)
  have h₂ := FlasqueComplex.restrictScalarsEquiv_map (J := J) (R := Ω)
    (includeRight : Ω ⊗[k] M →ₐ[Ω] B ⊗[Ω] (Ω ⊗[k] M)) (baseClass M J n v)
  rw [baseClass, AddEquiv.apply_symm_apply] at h₂
  rw [← h₁, J.map_comp, J.map_comp, ← h₂]
  rfl

end

section

variable {k Ω : Type u} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
  (J : UnitsResolution.{u, u} k) {N : ℕ} (hN : (N : k) ≠ 0)

section

variable (B : Type u) [CommRing B] [IsLocalRing B] [HasEtaleSections B] [Algebra Ω B]

include hN in
/-- Torsion classes of degree at least two on the punctured line over `B` vanish. -/
theorem isTorsionBoundary_punctured {n : ℕ}
    {x : (J.restrictScalars Ω).obj (n + 2) (B ⊗[Ω] (Ω ⊗[k] k[T;T⁻¹]))} (hNx : N • x = 0)
    (hx : (J.restrictScalars Ω).d (n + 2) _ x = 0) :
    (J.restrictScalars Ω).IsTorsionBoundary N (n + 2) x := by
  let : Algebra k B := Algebra.compHom B (algebraMap k Ω)
  have : IsScalarTower k Ω B := .of_algebraMap_eq' rfl
  let e (n : ℕ) := baseChangeEquiv Ω B k[T;T⁻¹] J.toFlasqueComplex n
  obtain ⟨y, hy, h⟩ := isTorsionBoundary_laurent (J := J) hN (C := B) (n := n) (x := e _ x)
    ((map_nsmul (e _) N x).symm.trans ((congrArg _ hNx).trans (map_zero _)))
    ((baseChangeEquiv_d J.toFlasqueComplex _ x).symm.trans ((congrArg _ hx).trans (map_zero _)))
  obtain ⟨y, rfl⟩ := (e (n + 1)).surjective y
  exact ⟨y, (e _).injective ((map_nsmul (e _) N y).trans (hy.trans (map_zero _).symm)),
    (e _).injective ((baseChangeEquiv_d J.toFlasqueComplex _ y).trans h)⟩

end

include hN in
variable (Ω) in
/-- There is a class on the punctured line over `Ω` that generates the torsion classes of degree one
on the punctured lines over all strictly local algebras `B`. -/
theorem exists_kummerClass : ∃ v : (J.restrictScalars Ω).obj 0 (Ω ⊗[k] k[T;T⁻¹]),
    N • (J.restrictScalars Ω).d 0 _ v = 0 ∧ ∀ (B : Type u) [CommRing B] [IsLocalRing B]
      [HasEtaleSections B] [Algebra Ω B]
      (x : (J.restrictScalars Ω).obj 1 (B ⊗[Ω] (Ω ⊗[k] k[T;T⁻¹]))), N • x = 0 →
        (J.restrictScalars Ω).d 1 _ x = 0 →
          ∃ (m : ℤ) (y : (J.restrictScalars Ω).obj 0 (B ⊗[Ω] (Ω ⊗[k] k[T;T⁻¹]))), N • y = 0 ∧
            (J.restrictScalars Ω).d 0 _ (y + m • (J.restrictScalars Ω).map 0 includeRight v) =
              x := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  obtain ⟨v, hv⟩ := J.exists_nsmul_eq hN0 (J.ε k[T;T⁻¹] (.ofMul (coordinate k)))
  refine ⟨baseClass k[T;T⁻¹] J.toFlasqueComplex 0 v, ?_, fun B _ _ _ _ x hNx hx ↦ ?_⟩
  · let e (n : ℕ) := J.restrictScalarsEquiv Ω (Ω ⊗[k] k[T;T⁻¹]) n
    have h₁ : N • J.d 0 _ (J.map 0 (includeRight : k[T;T⁻¹] →ₐ[k] Ω ⊗[k] k[T;T⁻¹]) v) = 0 := by
      rw [J.d_map, ← map_nsmul, ← map_nsmul, hv, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, map_zero]
    exact (e 1).injective ((map_nsmul (e 1) N _).trans ((congrArg (N • ·)
      ((FlasqueComplex.restrictScalarsEquiv_d _).trans (congrArg (J.d 0 _)
        ((e 0).apply_symm_apply _)))).trans (h₁.trans (map_zero _).symm)))
  · let : Algebra k B := Algebra.compHom B (algebraMap k Ω)
    have : IsScalarTower k Ω B := .of_algebraMap_eq' rfl
    let e (n : ℕ) := baseChangeEquiv Ω B k[T;T⁻¹] J.toFlasqueComplex n
    obtain ⟨m, y, hy, h⟩ := exists_d_add_zsmul_eq_laurent (J := J) hN (C := B) hv (x := e _ x)
      ((map_nsmul (e _) N x).symm.trans ((congrArg _ hNx).trans (map_zero _)))
      ((baseChangeEquiv_d J.toFlasqueComplex _ x).symm.trans ((congrArg _ hx).trans (map_zero _)))
    obtain ⟨y, rfl⟩ := (e 0).surjective y
    refine ⟨m, y, (e _).injective ((map_nsmul (e _) N y).trans (hy.trans (map_zero _).symm)),
      (e _).injective ((baseChangeEquiv_d J.toFlasqueComplex _ _).trans (Eq.trans ?_ h))⟩
    refine congrArg (J.d 0 _) ((map_add (e 0) _ _).trans (congrArg (_ + ·)
      ((map_zsmul (e 0) _ _).trans (congrArg (m • ·) ?_))))
    exact baseChangeEquiv_map_baseClass J.toFlasqueComplex 0 v

include hN in
/-- The torsion classes of degree one on the punctured line over `B` are multiples of one class. -/
theorem exists_kummerClass_punctured (B : Type u) [CommRing B] [IsLocalRing B] [HasEtaleSections B]
    [Algebra Ω B] : ∃ v : (J.restrictScalars Ω).obj 0 (B ⊗[Ω] (Ω ⊗[k] k[T;T⁻¹])),
      N • (J.restrictScalars Ω).d 0 _ v = 0 ∧
        ∀ x : (J.restrictScalars Ω).obj 1 (B ⊗[Ω] (Ω ⊗[k] k[T;T⁻¹])), N • x = 0 →
          (J.restrictScalars Ω).d 1 _ x = 0 →
            ∃ (m : ℤ) (y : (J.restrictScalars Ω).obj 0 (B ⊗[Ω] (Ω ⊗[k] k[T;T⁻¹]))), N • y = 0 ∧
              (J.restrictScalars Ω).d 0 _ (y + m • v) = x := by
  obtain ⟨v, hv, h⟩ := exists_kummerClass Ω J hN
  have h₁ := nsmul_d_map_eq_zero B (J.restrictScalars Ω).toFlasqueComplex hv
  refine ⟨(J.restrictScalars Ω).map 0 includeRight v, ?_, fun x hx hx' ↦ ?_⟩
  · exact h₁
  · exact h B x hx hx'

end

end EtaleDuality
