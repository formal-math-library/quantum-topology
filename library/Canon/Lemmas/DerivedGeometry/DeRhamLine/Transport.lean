import Canon.Lemmas.DerivedGeometry.DeRhamLine.Taylor
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The transition maps of the crystal of a module over the Weyl algebra

For commutative `k[X]`-algebras `A`, `A'` and a `k`-algebra map `f : A → A'` that moves the
coordinate by a nilpotent, a `k[X]`-module with an operator `d`, `[d, X] = 1`, gives an
`f`-semilinear map `A ⊗ M → A' ⊗ M`. These maps compose strictly and are natural in `M`.
-/

noncomputable section

open Polynomial TensorProduct

namespace DerivedGeometry.DeRhamLine

universe u v w z

variable {k : Type u} [CommRing k]
variable {A : Type v} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
variable {A' : Type w} [CommRing A'] [Algebra k A'] [Algebra k[X] A'] [IsScalarTower k k[X] A']
variable {M : Type z} [AddCommGroup M] [Module k M] [Module k[X] M] [IsScalarTower k k[X] M]

variable (k A) in
/-- The point of the line carried by a `k[X]`-algebra. -/
def coord : A := algebraMap k[X] A X

/-- The structure map of a `k[X]`-algebra is evaluation at its point. -/
theorem algebraMap_eq_aeval (p : k[X]) : algebraMap k[X] A p = aeval (coord k A) p := by
  rw [coord, ← IsScalarTower.coe_toAlgHom' k k[X] A, aeval_algHom_apply, aeval_X_left_apply]

/-- The section `m ↦ 1 ⊗ m`, linear over `k`. -/
def unitSection (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
    [Algebra k[X] A] [IsScalarTower k k[X] A] (M : Type z) [AddCommGroup M] [Module k M]
    [Module k[X] M] [IsScalarTower k k[X] M] : M →ₗ[k] A ⊗[k[X]] M :=
  (TensorProduct.mk k[X] A M 1).restrictScalars k

omit [Algebra k A] [IsScalarTower k k[X] A] [Module k M] [IsScalarTower k k[X] M] in
/-- `1 ⊗ X m = x • (1 ⊗ m)`. -/
theorem tmul_X_smul (m : M) :
    (1 : A) ⊗ₜ[k[X]] ((X : k[X]) • m) = coord k A • ((1 : A) ⊗ₜ[k[X]] m) := by
  rw [tmul_smul, ← algebraMap_smul A (X : k[X])]
  rfl

variable {Q : Type*} [AddCommGroup Q] [Module k Q] [Module A' Q] [IsScalarTower k A' Q]

/-- The semilinear map `c ⊗ m ↦ f c • ψ m` out of `A ⊗ M`. -/
def extendSection (f : A →ₐ[k] A') (ψ : M →ₗ[k] Q)
    (hψ : ∀ m, ψ ((X : k[X]) • m) = f (coord k A) • ψ m) : A ⊗[k[X]] M →ₗ[k] Q where
  toFun := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun c => AddMonoidHom.mk' (fun m => f c • ψ m) fun m m' => by
      rw [map_add, smul_add]) fun c c' => by
      ext m
      change f (c + c') • ψ m = f c • ψ m + f c' • ψ m
      rw [map_add, add_smul])
    fun r c m => by
      change f (r • c) • ψ m = f c • ψ (r • m)
      rw [map_smul_of_map_X_smul ψ _ hψ, smul_smul, Algebra.smul_def, algebraMap_eq_aeval,
        map_mul, ← aeval_algHom_apply, mul_comm]
  map_add' := map_add _
  map_smul' := fun t x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [RingHom.id_apply] at hx hy ⊢
      rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul c m =>
      rw [smul_tmul']
      change f (t • c) • ψ m = t • (f c • ψ m)
      rw [map_smul, smul_assoc]

omit [Algebra k[X] A'] [IsScalarTower k k[X] A'] in
/-- An extended section on an element `c ⊗ m`. -/
@[simp]
theorem extendSection_tmul (f : A →ₐ[k] A') (ψ : M →ₗ[k] Q)
    (hψ : ∀ m, ψ ((X : k[X]) • m) = f (coord k A) • ψ m) (c : A) (m : M) :
    extendSection f ψ hψ (c ⊗ₜ m) = f c • ψ m := rfl

omit [Algebra k[X] A'] [IsScalarTower k k[X] A'] in
/-- An extended section is semilinear over `f`. -/
theorem extendSection_smul (f : A →ₐ[k] A') (ψ : M →ₗ[k] Q)
    (hψ : ∀ m, ψ ((X : k[X]) • m) = f (coord k A) • ψ m) (c : A) (x : A ⊗[k[X]] M) :
    extendSection f ψ hψ (c • x) = f c • extendSection f ψ hψ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul a m => rw [smul_tmul', smul_eq_mul, extendSection_tmul, extendSection_tmul, map_mul,
      mul_smul]

omit [Algebra k A'] [Algebra k[X] A'] [IsScalarTower k k[X] A'] [Module k M] [IsScalarTower k k[X] M]
  [IsScalarTower k A' Q] in
/-- A semilinear map out of `A ⊗ M` is determined by its values on the `1 ⊗ m`. -/
theorem ext_section {f : A → A'} {g g' : A ⊗[k[X]] M →ₗ[k] Q}
    (hg : ∀ (c : A) x, g (c • x) = f c • g x) (hg' : ∀ (c : A) x, g' (c • x) = f c • g' x)
    (h : ∀ m, g (1 ⊗ₜ m) = g' (1 ⊗ₜ m)) : g = g' := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c m => rw [← mul_one c, ← smul_eq_mul, ← smul_tmul', hg, hg', h]

variable [Algebra ℚ A'] {d : Module.End k M}

/-- The transition map `c ⊗ m ↦ ∑ f c · (f x - x')^i/i! ⊗ d^i m`. -/
def transport (hd : ∀ m, d ((X : k[X]) • m) = (X : k[X]) • d m + m) (f : A →ₐ[k] A')
    (hf : IsNilpotent (f (coord k A) - coord k A')) : A ⊗[k[X]] M →ₗ[k] A' ⊗[k[X]] M :=
  extendSection f (taylor d (f (coord k A) - coord k A') (unitSection k A' M)) fun m => by
    rw [taylor_X_smul hd hf (unitSection k A' M) (coord k A') tmul_X_smul, add_sub_cancel]

variable (hd : ∀ m, d ((X : k[X]) • m) = (X : k[X]) • d m + m)

/-- The transition map on an element `c ⊗ m`. -/
theorem transport_tmul (f : A →ₐ[k] A') (hf : IsNilpotent (f (coord k A) - coord k A')) (c : A)
    (m : M) : transport hd f hf (c ⊗ₜ m) =
      f c • taylor d (f (coord k A) - coord k A') (unitSection k A' M) m := rfl

/-- The transition map is semilinear over `f`. -/
theorem transport_smul (f : A →ₐ[k] A') (hf : IsNilpotent (f (coord k A) - coord k A')) (c : A)
    (x : A ⊗[k[X]] M) : transport hd f hf (c • x) = f c • transport hd f hf x :=
  extendSection_smul _ _ _ c x

/-- The transition map restricted to the `1 ⊗ m` is the transport of the unit section. -/
theorem transport_comp_unitSection (f : A →ₐ[k] A')
    (hf : IsNilpotent (f (coord k A) - coord k A')) :
    transport hd f hf ∘ₗ unitSection k A M =
      taylor d (f (coord k A) - coord k A') (unitSection k A' M) := by
  ext m
  change transport hd f hf (1 ⊗ₜ m) = _
  rw [transport_tmul, map_one, one_smul]

/-- A map that fixes the coordinate acts by `f ⊗ id`. -/
theorem transport_tmul_of_eq (f : A →ₐ[k] A') (h : f (coord k A) = coord k A') (c : A) (m : M) :
    transport hd f (by rw [h, sub_self]; exact IsNilpotent.zero) (c ⊗ₜ m) = f c ⊗ₜ m := by
  have h0 : f (coord k A) - coord k A' = 0 := sub_eq_zero.2 h
  rw [transport_tmul, h0, taylor_zero]
  change f c • ((1 : A') ⊗ₜ[k[X]] m) = _
  rw [smul_tmul', smul_eq_mul, mul_one]

variable {A'' : Type*} [CommRing A''] [Algebra ℚ A''] [Algebra k A''] [Algebra k[X] A'']
  [IsScalarTower k k[X] A'']

omit [Algebra ℚ A'] [Algebra ℚ A''] [IsScalarTower k k[X] A] [IsScalarTower k k[X] A']
  [IsScalarTower k k[X] A''] in
/-- Nilpotent displacements compose. -/
theorem isNilpotent_comp {f : A →ₐ[k] A'} (hf : IsNilpotent (f (coord k A) - coord k A'))
    {g : A' →ₐ[k] A''} (hg : IsNilpotent (g (coord k A') - coord k A'')) :
    IsNilpotent ((g.comp f) (coord k A) - coord k A'') := by
  rw [AlgHom.comp_apply, show g (f (coord k A)) - coord k A'' =
    g (f (coord k A) - coord k A') + (g (coord k A') - coord k A'') by rw [map_sub]; abel]
  exact (Commute.all _ _).isNilpotent_add (hf.map g) hg

/-- The transition maps compose strictly. -/
theorem transport_comp (f : A →ₐ[k] A') (hf : IsNilpotent (f (coord k A) - coord k A'))
    (g : A' →ₐ[k] A'') (hg : IsNilpotent (g (coord k A') - coord k A'')) :
    transport hd g hg ∘ₗ transport hd f hf = transport hd (g.comp f) (isNilpotent_comp hf hg) := by
  refine ext_section (f := g.comp f) (fun c x => ?_) (fun c x => transport_smul hd _ _ c x)
    fun m => ?_
  · rw [LinearMap.comp_apply, transport_smul, transport_smul]
    rfl
  · rw [LinearMap.comp_apply, transport_tmul hd (g.comp f), map_one, one_smul, transport_tmul,
      map_one, one_smul, ← LinearMap.comp_apply,
      map_taylor g.toRingHom _ (transport_smul hd g hg) d hf,
      transport_comp_unitSection, taylor_taylor d hg (hf.map g.toRingHom)]
    congr 2
    simp only [AlgHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, map_sub]
    abel

variable {N : Type*} [AddCommGroup N] [Module k N] [Module k[X] N] [IsScalarTower k k[X] N]
  {d' : Module.End k N}

/-- The transition maps are natural in maps of modules commuting with the operators. -/
theorem lTensor_transport (hd' : ∀ m, d' ((X : k[X]) • m) = (X : k[X]) • d' m + m)
    (φ : M →ₗ[k[X]] N) (hφ : ∀ m, φ (d m) = d' (φ m)) (f : A →ₐ[k] A')
    (hf : IsNilpotent (f (coord k A) - coord k A')) (x : A ⊗[k[X]] M) :
    φ.lTensor A' (transport hd f hf x) = transport hd' f hf (φ.lTensor A x) := by
  have hpow : ∀ i m, φ ((d ^ i) m) = (d' ^ i) (φ m) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro m; simp [pow_succ, ih, hφ]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul c m =>
    obtain ⟨n, hn⟩ := id hf
    rw [LinearMap.lTensor_tmul, transport_tmul, transport_tmul, taylor_apply d hn,
      taylor_apply d' hn, Finset.smul_sum, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change φ.lTensor A' (f c • dividedPow _ i • ((1 : A') ⊗ₜ[k[X]] (d ^ i) m)) =
      f c • dividedPow _ i • ((1 : A') ⊗ₜ[k[X]] (d' ^ i) (φ m))
    rw [smul_tmul', smul_tmul', LinearMap.lTensor_tmul, hpow, ← smul_tmul', ← smul_tmul']

end DerivedGeometry.DeRhamLine

end
