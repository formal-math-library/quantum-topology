/-
Covectors of restrictions to general points of a curve.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.RestrictedFiltration
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PointCoordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.ConstantCovectors
import Canon.Lemmas.Unicity.Density

/-!
# Covectors of general restrictions

Let a module over the operators on the product of a smooth affine scheme and a smooth affine curve
have covectors that vanish along the curve.  Then each of its covectors is one of the restriction to
some point of the curve: one at which the parameter is regular on the graded module.

## Main results

* `DifferentialFrame.map_withCoefficients_coeff_smul`: semilinear maps of modules on which an
  algebra acts.
* `DerivedGeometry.CoordinateSystem.IsCharacteristic.exists_restriction`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct MvPolynomial

namespace DifferentialFrame

attribute [local instance] TensorProduct.Algebra.module

variable {k R B A D E M N : Type*} [Field k] [CommRing R] [CommRing B] [CommRing A] [Ring D]
  [Ring E] [Algebra k R] [Algebra k B] [Algebra k A] [Algebra k D] [Algebra k E]
  [AddCommGroup M] [Module k M] [Module A M] [Module D M] [IsScalarTower k A M]
  [IsScalarTower k D M] [SMulCommClass A D M] [AddCommGroup N] [Module k N] [Module A N]
  [Module E N] [IsScalarTower k A N] [IsScalarTower k E N] [SMulCommClass A E N] {n m : ℕ}
  {Φ : DifferentialFrame R D n} (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)
  {Ψ : DifferentialFrame B E m} (hΨ : ∀ a, Ψ.coeff (algebraMap k B a) = algebraMap k E a)

theorem withCoefficients_coeff_tmul_smul (a : A) (r : R) (x : M) :
    (Φ.withCoefficients hΦ A).coeff (a ⊗ₜ r) • x = a • Φ.coeff r • x :=
  TensorProduct.Algebra.smul_def (R := k) a (Φ.coeff r) x

theorem withCoefficients_op_smul (i : Fin n) (x : M) :
    (Φ.withCoefficients hΦ A).op i • x = Φ.op i • x :=
  (TensorProduct.Algebra.smul_def (R := k) (1 : A) (Φ.op i) x).trans (one_smul A _)

/-- **Semilinear maps** of modules that commute with an algebra are semilinear with coefficients in
this algebra. -/
theorem map_withCoefficients_coeff_smul {π : M →+ N} (hπ : ∀ (a : A) x, π (a • x) = a • π x)
    {ε : R →ₐ[k] B} (hε : ∀ r x, π (Φ.coeff r • x) = Ψ.coeff (ε r) • π x) (r : A ⊗[k] R) (x : M) :
    π ((Φ.withCoefficients hΦ A).coeff r • x) = (Ψ.withCoefficients hΨ A).coeff
      (Algebra.TensorProduct.map (AlgHom.id k A) ε r) • π x := by
  induction r with
  | zero => simp
  | add y z hy hz => simp only [map_add, add_smul, hy, hz]
  | tmul a r =>
    rw [withCoefficients_coeff_tmul_smul, hπ, hε, Algebra.TensorProduct.map_tmul,
      withCoefficients_coeff_tmul_smul, AlgHom.id_apply]

end DifferentialFrame

namespace DerivedGeometry.CoordinateSystem

section Restriction

variable {k A B R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] {f : A →ₐ[k] R} {g : B →ₐ[k] R}
  {M : ModuleCat.{u} (differentialOperators k R)} {e : B →ₐ[k] k}

/-- A smooth curve with a coordinate has points at which the coordinate does not have given
values. -/
private theorem exists_coord_notMem [IsAlgClosed k] [IsDomain B] [Algebra.FiniteType k B]
    (t : CoordinateSystem k B (Fin 1)) (F : Finset k) : ∃ e : B →ₐ[k] k, e (t.coord 0) ∉ F := by
  have h : ∏ x ∈ F, (t.coord 0 - algebraMap k B x) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ h => by
    have h1 := congrArg (t.deriv 0) h
    rw [map_sub, deriv_coord, if_pos rfl, Derivation.map_algebraMap, sub_zero, map_zero] at h1
    exact one_ne_zero h1
  obtain ⟨e, he⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) h
  refine ⟨e, fun h1 => he ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero h1 (by simp)

/-- Near a point of a curve the elements with restriction zero are multiples of a parameter. -/
theorem mem_closure_mulOperator_smul_iff {u v : B} (hu : e u = 0) (hv : e v = 1)
    (hv' : ∀ b, e b = 0 → v * b ∈ Ideal.span {u}) {x : M} :
    x ∈ AddSubgroup.closure {y | ∃ b z, e b = 0 ∧ mulOperator (k := k) (g b) • z = y} ↔
      ∃ z, mulOperator (k := k) (g u) • z = mulOperator (k := k) (g v) • x := by
  refine ⟨fun hx => ?_, fun ⟨z, hz⟩ => ?_⟩
  · induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨b, z, hb, rfl⟩ := hy
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (hv' b hb)
      exact ⟨mulOperator (k := k) (g w) • z, by simp only [← mul_smul, ← map_mul, hw]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨z + w, by rw [smul_add, smul_add, hz, hw]⟩
    | neg x _ hx =>
      obtain ⟨z, hz⟩ := hx
      exact ⟨-z, by rw [smul_neg, smul_neg, hz]⟩
  · have h : x = mulOperator (k := k) (g (1 - v)) • x + mulOperator (k := k) (g u) • z := by
      rw [hz, ← add_smul, ← map_add, ← map_add, sub_add_cancel, map_one, map_one, one_smul]
    rw [h]
    exact add_mem (AddSubgroup.subset_closure ⟨_, _, by rw [map_sub, map_one, hv, sub_self], rfl⟩)
      (AddSubgroup.subset_closure ⟨_, _, hu, rfl⟩)

variable (hfg : Function.Bijective (Algebra.TensorProduct.productMap f g))

include hfg

/-- The restriction of functions to a point of the curve. -/
private theorem exists_algHom_point (e : B →ₐ[k] k) : ∃ ε : R →ₐ[k] A, (∀ x, ε (f x) = x) ∧
    ∀ b, ε (g b) = algebraMap k A (e b) := by
  let E := AlgEquiv.ofBijective _ hfg
  have hE (x : A) (b : B) : E.symm (f x * g b) = x ⊗ₜ b := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  refine ⟨(Algebra.TensorProduct.productMap (AlgHom.id k A) ((Algebra.ofId k A).comp e)).comp
    E.symm.toAlgHom, fun x => ?_, fun b => ?_⟩
  · have h := hE x 1
    rw [map_one, mul_one] at h
    simp [h]
  · have h := hE 1 b
    rw [map_one, one_mul] at h
    simp [h, Algebra.ofId_apply]

/-- Restrictions to a point of the curve are semilinear. -/
private theorem map_mulOperator_smul {M' : ModuleCat.{u} (differentialOperators k A)} {π : M →+ M'}
    (hker : ∀ b x, e b = 0 → π (mulOperator (k := k) (g b) • x) = 0)
    (hπf : ∀ r x, π (mulOperator (k := k) (f r) • x) = mulOperator (k := k) r • π x)
    {ε : R →ₐ[k] A} (hε : ∀ x, ε (f x) = x) (hε' : ∀ b, ε (g b) = algebraMap k A (e b))
    (r : R) (x : M) : π (mulOperator (k := k) r • x) = mulOperator (k := k) (ε r) • π x := by
  obtain ⟨z, rfl⟩ := hfg.2 r
  induction z with
  | zero => simp
  | add y z hy hz => simp only [map_add, add_smul, hy, hz]
  | tmul y b =>
    have h1 := hker (b - algebraMap k B (e b)) x (by simp)
    rw [map_sub, map_sub, sub_smul, map_sub, sub_eq_zero, AlgHom.commutes, ← f.commutes, hπf] at h1
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, mul_smul, hπf, h1, map_mul,
      map_mul, hε, hε', mul_smul]

end Restriction

variable {k A B R K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [Algebra k A]
  [CommRing B] [IsDomain B] [Algebra k B] [Algebra.Smooth k B] [CommRing R]
  [Algebra k R] [Algebra.Smooth k R] [CommRing K] [IsNoetherianRing K] [Algebra k K] {n : ℕ}
  {a : CoordinateSystem k A (Fin n)} {t : CoordinateSystem k B (Fin 1)}
  {c : CoordinateSystem k R (Fin (n + 1))} {f : A →ₐ[k] R} {g : B →ₐ[k] R}
  (hfg : Function.Bijective (Algebra.TensorProduct.productMap f g))
  (hf : ∀ l : Fin n, c.coord l.castSucc = f (a.coord l))
  (hg : c.coord (Fin.last n) = g (t.coord 0)) {M : ModuleCat.{u} (differentialOperators k R)}
  {α : K →ₐ[k] End M}

include hfg hf hg

attribute [local instance] TensorProduct.Algebra.module in
open scoped ModuleCat in
/-- **Each covector is one of a restriction** to a point of the curve. -/
theorem IsCharacteristic.exists_restriction
    (hα : ∀ (L : Type u) [Field L] (q : K ⊗[k] R →+* L) (η : Fin (n + 1) → L),
      c.IsCharacteristic α q η → η (Fin.last n) = 0)
    {L : Type u} [Field L] {q : K ⊗[k] R →+* L} {η : Fin (n + 1) → L}
    (h : c.IsCharacteristic α q η) : ∃ e : B →ₐ[k] k,
      ∀ {M' : ModuleCat.{u} (differentialOperators k A)} {α' : K →ₐ[k] End M'} {π : M →+ M'},
        Function.Surjective π →
        (∀ x, π x = 0 ↔ x ∈ AddSubgroup.closure
          {y | ∃ b z, e b = 0 ∧ mulOperator (k := k) (g b) • z = y}) →
        (∀ r x, π (mulOperator (k := k) (f r) • x) = mulOperator (k := k) r • π x) →
        (∀ (i : Fin n) x, π (c.derivOperator i.castSucc • x) = a.derivOperator i • π x) →
        (∀ s x, π ((α s).hom x) = (α' s).hom (π x)) →
          a.IsCharacteristic α' (q.comp (Algebra.TensorProduct.map (AlgHom.id k K) f).toRingHom)
            fun i => η i.castSucc := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  have : IsNoetherianRing (K ⊗[k] R) := Algebra.FiniteType.isNoetherianRing K _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let _ : Algebra ℚ (K ⊗[k] R) := ((algebraMap k (K ⊗[k] R)).comp (algebraMap ℚ k)).toAlgebra
  let Φ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap K
  have hX (P) (hP : P ∈ Φ.characteristicPrimes M) : X (Fin.last n) ∈ P.asIdeal :=
    DifferentialFrame.X_mem_of_isCharacteristic (fun L _ q η => hα L q η) hP
  obtain ⟨N, G, hG, hN⟩ := h
  -- a point at which the parameter is regular
  obtain ⟨F, hF⟩ := hG.exists_finset_isSMulRegular (k := k) (1 ⊗ₜ g (t.coord 0))
  obtain ⟨e, he⟩ := exists_coord_notMem t F
  let u : B := t.coord 0 - algebraMap k B (e (t.coord 0))
  have hu : 1 ⊗ₜ g (t.coord 0) - algebraMap k (K ⊗[k] R) (e (t.coord 0)) = 1 ⊗ₜ g u := by
    rw [map_sub, AlgHom.commutes, tmul_sub, ← Algebra.TensorProduct.includeRight.commutes]
    rfl
  replace hF := hu ▸ hF _ he
  obtain ⟨v, hv, hv'⟩ := (t.translate fun _ => e (t.coord 0)).exists_mul_mem_span e fun i => by
    rw [Subsingleton.elim i 0]
    simp [translate]
  rw [Set.range_unique] at hv'
  refine ⟨e, fun {M' α' π} _ hker hπf hπd hπα => ?_⟩
  let _ := ModuleCat.actionModule α'
  have := ModuleCat.isScalarTower_actionModule α'
  have := ModuleCat.smulCommClass_actionModule α'
  let Ψ := a.differentialFrame.withCoefficients a.differentialFrame_coeff_algebraMap K
  obtain ⟨ε₀, hε, hε'⟩ := exists_algHom_point hfg e
  let ε := Algebra.TensorProduct.map (AlgHom.id k K) ε₀
  let σ := Algebra.TensorProduct.map (AlgHom.id k K) f
  let _ : Algebra (K ⊗[k] R) (K ⊗[k] A) := ε.toRingHom.toAlgebra
  have hσ (z : K ⊗[k] A) : ε (σ z) = z := by
    induction z with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz]
    | tmul s x => simp [ε, σ, hε]
  have hπε := map_mulOperator_smul hfg (fun b x hb =>
    (hker _).2 (AddSubgroup.subset_closure ⟨b, x, hb, rfl⟩)) hπf hε hε'
  have hcoeff (r : K ⊗[k] R) (x : M) : π (Φ.coeff r • x) =
      Ψ.coeff (algebraMap (K ⊗[k] R) (K ⊗[k] A) r) • π x :=
    DifferentialFrame.map_withCoefficients_coeff_smul (Φ := c.differentialFrame)
      (Ψ := a.differentialFrame) _ _ hπα hπε r x
  have hop (i : Fin n) (x : M) : Ψ.op i • π x = π (Φ.op i.castSucc • x) := by
    rw [DifferentialFrame.withCoefficients_op_smul, DifferentialFrame.withCoefficients_op_smul]
    exact (hπd i x).symm
  let q₁ := (q.comp σ.toRingHom).comp ε.toRingHom
  have hq₁ (b : B) : q₁ (1 ⊗ₜ g b) = q (1 ⊗ₜ algebraMap k R (e b)) := by
    simp [q₁, ε, σ, hε']
  have h1 := DifferentialFrame.comap_rename_mem_characteristicPrimes_of_isSMulRegular (Φ := Φ)
    (Ψ := Ψ) (e := Fin.castSucc) hcoeff hop (i := Fin.last n) (fun j hj => by
      by_contra h
      exact hj ⟨j.castPred h, Fin.castSucc_castPred j h⟩) hX
    hG (σ := σ.toRingHom) hσ (u := 1 ⊗ₜ g u) (v := 1 ⊗ₜ g v) (by
      refine (DifferentialFrame.derRight_tmul _ _ _ _).trans (congrArg (1 ⊗ₜ ·) ?_)
      change c.deriv (Fin.last n) (g u) = 1
      rw [map_sub, ← hg, AlgHom.commutes, map_sub, deriv_coord, if_pos rfl,
        Derivation.map_algebraMap, sub_zero]) hF (fun x hx => by
      obtain ⟨z, hz⟩ := (mem_closure_mulOperator_smul_iff (u := u) (by simp [u]) hv hv').1
        ((hker _).1 hx)
      refine ⟨z, ?_⟩
      rw [DifferentialFrame.withCoefficients_coeff_tmul_smul, one_smul,
        DifferentialFrame.withCoefficients_coeff_tmul_smul, one_smul]
      exact hz.symm)
    (P := PrimeSpectrum.comap (eval₂Hom q₁ η) ⊥)
    (annihilator_le_of_parameter hfg hf hg hG (fun P hP => hX P ⟨N, G, hG, hP⟩) hN fun x r => by
      simp [q₁, ε, σ, hε])
    (by
      change eval₂Hom q₁ η (C (1 ⊗ₜ g u)) = 0
      rw [eval₂Hom_C, hq₁]
      simp [u])
    (by
      change eval₂Hom q₁ η (C (1 - 1 ⊗ₜ g v)) = 0
      rw [eval₂Hom_C, map_sub, hq₁, hv]
      simp [← Algebra.TensorProduct.one_def])
  have h2 : (eval₂Hom q₁ η).comp ((rename (R := K ⊗[k] R) Fin.castSucc).toRingHom.comp
      (MvPolynomial.map σ.toRingHom)) = eval₂Hom (q.comp σ.toRingHom) fun i => η i.castSucc :=
    ringHom_ext (fun z => by simpa [q₁] using congrArg (q ∘ σ) (hσ z)) fun i => by simp
  rw [← PrimeSpectrum.comap_comp_apply, h2] at h1
  exact h1

end DerivedGeometry.CoordinateSystem

end
