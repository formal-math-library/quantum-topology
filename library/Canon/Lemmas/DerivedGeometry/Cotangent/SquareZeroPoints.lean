import Canon.Lemmas.DerivedGeometry.Cotangent.PairPresheaves
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Square-zero extensions as presheaves of points

Restricting the presheaf of points of an algebra `A` and an `A`-module `M` along the functor
`R ↦ (R, Ω_R)` of differentials gives the presheaf of points of the trivial square-zero
extension `A ⊕ M`; restricting along the pairs with zero module gives the points of `A`.  The two
natural maps between the functors become the projection and the zero section.

## Main definitions and results

* `DerivedGeometry.PolynomialModuleCat.differentialsPointsIso`,
  `DerivedGeometry.PolynomialModuleCat.zeroModulePointsIso`.
* `DerivedGeometry.PolynomialModuleCat.exists_map_points`: natural maps of presheaves of points
  of pairs are semilinear maps over maps of algebras.
-/

universe u

open CategoryTheory Opposite MvPolynomial
open TrivSqZeroExt (fstHom inlAlgHom)

namespace DerivedGeometry.PolynomialModuleCat

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {M : Type u} [AddCommGroup M] [Module A M]

/-- The algebra part of the points of a pair. -/
noncomputable def zeroModulePointsIso :
    (zeroModule k).op ⋙ points A M ≅ PolynomialAlgebraCat.points A :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun := fun (x : (R.unop.Ring →ₐ[k] A) × (Fin 0 → M)) => x.1
      invFun := fun φ => (φ, fun i => i.elim0)
      left_inv := fun _ => Prod.ext rfl (funext fun i => i.elim0)
      right_inv := fun _ => rfl }) fun _ => rfl

section squareZero

variable [Module k M] [IsScalarTower k A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]

/-- The point of the square-zero extension with a given value in `A` and given values in `M` of
the variables. -/
noncomputable def squareZeroPoint {n : ℕ} (φ : MvPolynomial (Fin n) k →ₐ[k] A) (μ : Fin n → M) :
    MvPolynomial (Fin n) k →ₐ[k] TrivSqZeroExt A M :=
  aeval fun i => TrivSqZeroExt.inl (φ (X i)) + TrivSqZeroExt.inr (μ i)

theorem fst_squareZeroPoint {n : ℕ} (φ : MvPolynomial (Fin n) k →ₐ[k] A) (μ : Fin n → M)
    (p : MvPolynomial (Fin n) k) : (squareZeroPoint φ μ p).fst = φ p := by
  have h : (fstHom k A M).comp (squareZeroPoint φ μ) = φ :=
    MvPolynomial.algHom_ext fun i => by simp [squareZeroPoint]
  exact DFunLike.congr_fun h p

/-- The derivation part of a point of the square-zero extension is given by the partial
derivatives. -/
theorem snd_squareZeroPoint {n : ℕ} (φ : MvPolynomial (Fin n) k →ₐ[k] A) (μ : Fin n → M)
    (p : MvPolynomial (Fin n) k) :
    (squareZeroPoint φ μ p).snd = ∑ l, φ (pderiv l p) • μ l := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [squareZeroPoint, TrivSqZeroExt.algebraMap_eq_inl', ← algebraMap_eq]
  | add p q hp hq => simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, add_smul,
      Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : squareZeroPoint φ μ (X i) = TrivSqZeroExt.inl (φ (X i)) + TrivSqZeroExt.inr (μ i) := aeval_X _ i
    rw [map_mul, TrivSqZeroExt.snd_mul, hp, fst_squareZeroPoint, hX]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      op_smul_eq_smul, pderiv_mul, map_add, map_mul, add_smul, Finset.sum_add_distrib]
    rw [Finset.smul_sum, add_comm (φ p • μ i)]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]
    · rw [Finset.sum_eq_single i (fun l _ hl => by simp [pderiv_X, Pi.single_eq_of_ne hl.symm])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp

/-- The points of a pair restricted along the differentials are the points of the trivial
square-zero extension. -/
noncomputable def differentialsPointsIso :
    (differentials k).op ⋙ points A M ≅ PolynomialAlgebraCat.points (TrivSqZeroExt A M) :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun := fun (x : (R.unop.Ring →ₐ[k] A) × (Fin R.unop.arity → M)) =>
        squareZeroPoint x.1 x.2
      invFun := fun (ψ : R.unop.Ring →ₐ[k] TrivSqZeroExt A M) =>
        ((fstHom k A M).comp ψ, fun i => (ψ (X i)).snd)
      left_inv := fun x => Prod.ext (AlgHom.ext fun p => fst_squareZeroPoint x.1 x.2 p)
        (funext fun (i : Fin R.unop.arity) =>
          (congrArg TrivSqZeroExt.snd (aeval_X _ i)).trans (by simp))
      right_inv := fun (ψ : R.unop.Ring →ₐ[k] TrivSqZeroExt A M) => MvPolynomial.algHom_ext fun i =>
        (aeval_X _ i).trans (TrivSqZeroExt.inl_fst_add_inr_snd_eq _) }) fun {R S} f => by
    apply ConcreteCategory.hom_ext
    intro (x : (R.unop.Ring →ₐ[k] A) × (Fin R.unop.arity → M))
    refine MvPolynomial.algHom_ext fun i => TrivSqZeroExt.ext ?_ ?_
    · exact (fst_squareZeroPoint (x.1.comp f.unop) _ (X i)).trans
        (fst_squareZeroPoint x.1 x.2 ((show S.unop.Ring →ₐ[k] R.unop.Ring from f.unop) (X i))).symm
    · refine Eq.trans ?_ (snd_squareZeroPoint x.1 x.2 ((show S.unop.Ring →ₐ[k] R.unop.Ring from f.unop) (X i))).symm
      change (squareZeroPoint (x.1.comp f.unop)
        (fun i => ∑ j, x.1 (jacobian f.unop i j) • x.2 j) (X i)).snd = _
      simp [squareZeroPoint, jacobian]

/-- The projection of the square-zero extension comes from the map to the differentials. -/
theorem differentialsPointsIso_fst (R : PolynomialAlgebraCat k)
    (x : (points A M).obj (op ((differentials k).obj R))) :
    (fstHom k A M).comp (differentialsPointsIso.hom.app (op R) x) =
      zeroModulePointsIso.hom.app (op R) ((points A M).map ((toDifferentials k).app R).op x) := by
  refine AlgHom.ext fun p => ?_
  exact fst_squareZeroPoint x.1 x.2 p

/-- The zero section of the square-zero extension comes from the map from the differentials. -/
theorem differentialsPointsIso_inl (R : PolynomialAlgebraCat k)
    (x : (points A M).obj (op ((zeroModule k).obj R))) :
    differentialsPointsIso.hom.app (op R) ((points A M).map ((ofDifferentials k).app R).op x) =
      ((inlAlgHom k A M).comp (zeroModulePointsIso.hom.app (op R) x) :
        R.Ring →ₐ[k] TrivSqZeroExt A M) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  refine (aeval_X _ i).trans ?_
  refine TrivSqZeroExt.ext ?_ ?_
  · exact (TrivSqZeroExt.fst_add _ _).trans (by
      rw [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rfl)
  · refine (TrivSqZeroExt.snd_add _ _).trans ?_
    rw [TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    rfl

end squareZero

section maps

variable {B : Type u} [CommRing B] [Algebra k B] {N : Type u} [AddCommGroup N] [Module B N]

/-- The point of a pair picked out by the linear combination with given coefficients. -/
theorem points_map_vec {P : PolynomialModuleCat k} (v : Fin P.rank → P.algebra.Ring)
    (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M)) :
    (points A M).map (vec v).op x =
      ((aeval fun i : Fin 0 => i.elim0 : (⟨0⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] A),
        fun _ : Fin 1 => ∑ j, x.1 (v j) • x.2 j) :=
  Prod.ext (algHom_ext_zero _ _) rfl

/-- A natural map between the presheaves of points of two pairs comes from a map of algebras and
a semilinear map of modules. -/
theorem exists_map_points (α : points (k := k) A M ⟶ points B N) :
    ∃ (f : A →ₐ[k] B) (g : M →ₛₗ[f.toRingHom] N),
      ∀ (P : PolynomialModuleCat k) (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M)),
        α.app (op P) x = (f.comp x.1, fun i => g (x.2 i)) := by
  obtain ⟨f, hf⟩ := PolynomialAlgebraCat.exists_map_points
    (zeroModulePointsIso.inv ≫ Functor.whiskerLeft (zeroModule k).op α ≫ zeroModulePointsIso.hom)
  let app (P : PolynomialModuleCat k) (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M)) :
      (P.algebra.Ring →ₐ[k] B) × (Fin P.rank → N) := α.app (op P) x
  have nat {P Q : PolynomialModuleCat k} (u : P ⟶ Q)
      (x : (Q.algebra.Ring →ₐ[k] A) × (Fin Q.rank → M)) :
      app P ((points A M).map u.op x) = (points B N).map u.op (app Q x) :=
    ConcreteCategory.congr_hom (α.naturality u.op) x
  let g₀ (m : M) : N :=
    (app ⟨⟨0⟩, 1⟩ (aeval fun i : Fin 0 => i.elim0, fun _ : Fin 1 => m)).2 0
  have h₁ (P : PolynomialModuleCat k) (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M)) :
      (app P x).1 = f.comp x.1 := by
    have h := congrArg Prod.fst (nat (ofZero P) x)
    have h' := hf P.algebra x.1
    have e : (fun i : Fin 0 => (i.elim0 : M)) =
        fun i : Fin 0 => ∑ j, x.1 ((0 : Matrix (Fin 0) (Fin P.rank) _) i j) • x.2 j :=
      funext fun i => i.elim0
    change (app ⟨P.algebra, 0⟩ (x.1, fun i : Fin 0 => i.elim0)).1 = _ at h'
    rw [e] at h'
    refine Eq.trans ?_ h'
    exact ((AlgHom.comp_id _).symm).trans h.symm
  have h₂ (P : PolynomialModuleCat k) (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M))
      (v : Fin P.rank → P.algebra.Ring) :
      g₀ (∑ j, x.1 (v j) • x.2 j) = ∑ j, f (x.1 (v j)) • (app P x).2 j := by
    have h := congrFun (congrArg Prod.snd (nat (vec v) x)) 0
    have e : (points A M).map (vec v).op x = _ := points_map_vec v x
    rw [e] at h
    refine Eq.trans h ?_
    change (∑ j, (app P x).1 (v j) • (app P x).2 j) = _
    rw [h₁]
    rfl
  have h₃ (P : PolynomialModuleCat k) (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M))
      (i : Fin P.rank) : (app P x).2 i = g₀ (x.2 i) := by
    classical
    have h := h₂ P x (Pi.single i 1)
    simp only [Pi.single_apply, apply_ite x.1, apply_ite f, map_one, map_zero, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact h.symm
  refine ⟨f, ⟨⟨g₀, fun a b => ?_⟩, fun r a => ?_⟩, fun P x =>
    Prod.ext (h₁ P x) (funext fun i => h₃ P x i)⟩
  · have h := h₂ ⟨⟨0⟩, 2⟩ (aeval fun i : Fin 0 => i.elim0, ![a, b]) ![1, 1]
    simp only [Fin.sum_univ_two, h₃] at h
    simpa using h
  · have h := h₂ ⟨⟨1⟩, 1⟩ (aeval fun _ : Fin 1 => r, fun _ => a) fun _ => X 0
    simp only [Fin.sum_univ_one, h₃] at h
    simpa using h

end maps

end DerivedGeometry.PolynomialModuleCat
