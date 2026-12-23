/-
The degree zero part of the centre of an affine Kac-Moody algebra acts through the centre of U(g).
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.Constants
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.Energy
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The degree zero part of the centre

The centre of the category of smooth modules over an affine algebra `ĝ_κ` has degrees by the
operator `L₀ = -t ∂ₜ`.  An element of degree zero acts on the vectors that `t g[[t]]` kills by an
element of the centre of `U(g)`, the same for all smooth modules; an element of negative degree
kills them.

## Main definitions

* `ComplementaryLemmas.KacMoodyModules.HasDegree`: the elements of the centre of a given degree.

## Main results

* `ComplementaryLemmas.KacMoodyModules.exists_center_smul`: an element of degree zero acts by an element of
  the centre of `U(g)`.
* `ComplementaryLemmas.KacMoodyModules.HasDegree.app_eq_zero`: an element of negative degree acts by zero.
* `ComplementaryLemmas.KacMoodyModules.exists_center_algHom`: the algebra map to the centre of `U(g)`.
-/

universe u v w

open scoped ModuleCat
open CategoryTheory LieAlgebra FormalAffineKacMoody LieModule.Cohomology ComplementaryLemmas.Sugawara

noncomputable section

namespace ComplementaryLemmas.KacMoodyModules

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}

/-- The action of an element of the centre on a smooth module. -/
def centerAction (z : CompletedCenter k g κ hκ hκs) {M : Type (max u v)} [AddCommGroup M]
    [Module (Enveloping k g κ hκ hκs) M] (hM : IsSmooth k g κ hκ hκs M) :
    M →ₗ[Enveloping k g κ hκ hκs] M :=
  (z.app ⟨ModuleCat.of _ M, hM⟩).hom.hom

/-- The action of the centre commutes with homomorphisms. -/
theorem map_centerAction (z : CompletedCenter k g κ hκ hκs) {M N : Type (max u v)} [AddCommGroup M]
    [Module (Enveloping k g κ hκ hκs) M] [AddCommGroup N] [Module (Enveloping k g κ hκ hκs) N]
    (hM : IsSmooth k g κ hκ hκs M) (hN : IsSmooth k g κ hκ hκs N)
    (F : M →ₗ[Enveloping k g κ hκ hκs] N) (m : M) :
    F (centerAction z hM m) = centerAction z hN (F m) :=
  (LinearMap.congr_fun (congrArg (fun φ ↦ φ.hom.hom) (CatCenter.naturality z
    (X := ⟨ModuleCat.of _ M, hM⟩) (Y := ⟨ModuleCat.of _ N, hN⟩) ⟨ModuleCat.ofHom F⟩)) m).symm

/-- An element `z` of the centre has degree `n` if `[L₀, z] = n z` wherever `L₀` acts. -/
def HasDegree (n : ℤ) (z : CompletedCenter k g κ hκ hκs) : Prop :=
  ∀ (M : SmoothModule k g κ hκ hκs) (D : M.obj →+ M.obj),
    (∀ (a : Enveloping k g κ hκ hκs) m, D (a • m) = energy κ hκ hκs a • m + a • D m) →
      ∀ m, D ((z.app M).hom m) = (z.app M).hom (D m) + n • (z.app M).hom m

variable {z : CompletedCenter k g κ hκ hκs} {n : ℤ}

/-- An element of degree `n` on a smooth module with an operator `L₀` that kills a vector. -/
theorem HasDegree.map_centerAction (hz : HasDegree n z) {M : Type (max u v)} [AddCommGroup M]
    [Module (Enveloping k g κ hκ hκs) M] (hM : IsSmooth k g κ hκ hκs M) {D : M →+ M}
    (hD : ∀ (a : Enveloping k g κ hκ hκs) m, D (a • m) = energy κ hκ hκs a • m + a • D m)
    {m : M} (hm : D m = 0) : D (centerAction z hM m) = n • centerAction z hM m := by
  have h : D (centerAction z hM m) = centerAction z hM (D m) + n • centerAction z hM m :=
    hz ⟨ModuleCat.of _ M, hM⟩ D hD m
  rw [h, hm, map_zero, zero_add]

/-- An element of degree zero maps the generator of the universal module to a vector of `U(g)`. -/
theorem exists_centerAction_eq (hz : HasDegree 0 z) :
    ∃ c, centerAction z (isSmooth_induced (UniversalEnvelopingAlgebra k g))
      (toInduced κ hκ hκs _ 1) = toInduced κ hκ hκs _ c := by
  obtain ⟨D, hD, h0, -⟩ := exists_energy_induced κ hκ hκs (UniversalEnvelopingAlgebra k g)
  have h := hz.map_centerAction (isSmooth_induced (UniversalEnvelopingAlgebra k g)) hD
    ((h0 _).2 ⟨1, rfl⟩)
  rw [zero_smul] at h
  obtain ⟨c, hc⟩ := (h0 _).1 h
  exact ⟨c, hc.symm⟩

/-- If an element of the centre maps the generator of the universal module to the vector of
`c ∈ U(g)`, then it acts by `c` on every vector of a smooth module that `t g[[t]]` kills. -/
theorem centerAction_eq {c : UniversalEnvelopingAlgebra k g}
    (hc : centerAction z (isSmooth_induced (UniversalEnvelopingAlgebra k g))
      (toInduced κ hκ hκs _ 1) = toInduced κ hκ hκs _ c)
    {M : Type (max u v)} [AddCommGroup M] [Module (Enveloping k g κ hκ hκs) M]
    (hM : IsSmooth k g κ hκ hκs M) {m : M}
    (hm : ∀ u ∈ FormalLoopAlgebra.congruence k g 1, loop k g κ hκ hκs u • m = 0) :
    centerAction z hM m = constantLoops κ hκ hκs c • m := by
  obtain ⟨F, rfl⟩ := exists_linearMap_toInduced_one hm
  rw [← map_centerAction z (isSmooth_induced (UniversalEnvelopingAlgebra k g)) hM F, hc, ← map_smul,
    constantLoops_smul_toInduced, smul_eq_mul, mul_one]

/-- The element `c` is central. -/
theorem mem_center_of_centerAction_eq {c : UniversalEnvelopingAlgebra k g}
    (hc : centerAction z (isSmooth_induced (UniversalEnvelopingAlgebra k g))
      (toInduced κ hκ hκs _ 1) = toInduced κ hκ hκs _ c) :
    c ∈ Subalgebra.center k (UniversalEnvelopingAlgebra k g) := by
  refine Subalgebra.mem_center_iff.2 fun a ↦
    toInduced_injective κ hκ hκs (UniversalEnvelopingAlgebra k g) ?_
  have h := centerAction_eq hc (isSmooth_induced (UniversalEnvelopingAlgebra k g))
    (m := toInduced κ hκ hκs _ a) fun u hu ↦ loop_smul_toInduced_eq_zero hu a
  have ha : toInduced κ hκ hκs (UniversalEnvelopingAlgebra k g) a =
      constantLoops κ hκ hκs a • toInduced κ hκ hκs _ 1 := by
    rw [constantLoops_smul_toInduced, smul_eq_mul, mul_one]
  rw [constantLoops_smul_toInduced, ha, map_smul, hc, constantLoops_smul_toInduced] at h
  exact h

/-- **The degree zero part of the centre**: an element of degree zero acts by one element of the
centre of `U(g)` on the vectors of smooth modules that `t g[[t]]` kills. -/
theorem exists_center_smul (hz : HasDegree 0 z) :
    ∃! c : Subalgebra.center k (UniversalEnvelopingAlgebra k g),
      ∀ (M : SmoothModule k g κ hκ hκs) (m : M.obj),
        (∀ u ∈ FormalLoopAlgebra.congruence k g 1, loop k g κ hκ hκs u • m = 0) →
          (z.app M).hom m = constantLoops κ hκ hκs c • m := by
  obtain ⟨c, hc⟩ := exists_centerAction_eq hz
  refine ⟨⟨c, mem_center_of_centerAction_eq hc⟩, fun M m ↦ centerAction_eq hc M.property,
    fun c' h ↦ Subtype.ext (toInduced_injective κ hκ hκs (UniversalEnvelopingAlgebra k g) ?_)⟩
  have h' : centerAction z (isSmooth_induced (UniversalEnvelopingAlgebra k g))
      (toInduced κ hκ hκs _ 1) = constantLoops κ hκ hκs c' • toInduced κ hκ hκs _ 1 :=
    h ⟨ModuleCat.of _ _, isSmooth_induced _⟩ (toInduced κ hκ hκs _ 1) fun u hu ↦
      loop_smul_toInduced_eq_zero hu 1
  rw [hc, constantLoops_smul_toInduced, smul_eq_mul, mul_one] at h'
  exact h'.symm

/-- **The negative part of the centre** kills the vectors that `t g[[t]]` kills. -/
theorem HasDegree.app_eq_zero (hz : HasDegree n z) (hn : n < 0) (M : SmoothModule k g κ hκ hκs)
    {m : M.obj} (hm : ∀ u ∈ FormalLoopAlgebra.congruence k g 1, loop k g κ hκ hκs u • m = 0) :
    (z.app M).hom m = 0 := by
  obtain ⟨D, hD, h0, h⟩ := exists_energy_induced κ hκ hκs (UniversalEnvelopingAlgebra k g)
  have h1 := h _ n hn (hz.map_centerAction (isSmooth_induced (UniversalEnvelopingAlgebra k g)) hD
    ((h0 _).2 ⟨1, rfl⟩))
  refine (centerAction_eq (c := 0) (h1.trans (map_zero _).symm) M.property hm).trans ?_
  rw [map_zero, zero_smul]

/-- Two maps with given commutators with an operator `D`, and their sum. -/
theorem commutator_add {M : Type*} [AddCommGroup M] {D : M →+ M} {φ ψ : M → M} {n : ℤ}
    (hφ : ∀ m, D (φ m) = φ (D m) + n • φ m) (hψ : ∀ m, D (ψ m) = ψ (D m) + n • ψ m) (m : M) :
    D (φ m + ψ m) = φ (D m) + ψ (D m) + n • (φ m + ψ m) := by
  rw [map_add, hφ, hψ, smul_add, add_add_add_comm]

/-- Two maps with given commutators with an operator `D`, and their composite. -/
theorem commutator_comp {M : Type*} [AddCommGroup M] {D φ : M →+ M} {ψ : M → M} {n n' : ℤ}
    (hφ : ∀ m, D (φ m) = φ (D m) + n • φ m) (hψ : ∀ m, D (ψ m) = ψ (D m) + n' • ψ m) (m : M) :
    D (φ (ψ m)) = φ (ψ (D m)) + (n + n') • φ (ψ m) := by
  rw [hφ, hψ, map_add, map_zsmul, add_smul, add_assoc, add_comm (n • _)]

/-- An element that a derivation kills commutes with the corresponding operator `D`. -/
theorem commutator_smul {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] {D : M →+ M}
    {δ : A → A} {a : A} (hD : ∀ m, D (a • m) = δ a • m + a • D m) (h : δ a = 0) (m : M) :
    D (a • m) = a • D m + (0 : ℤ) • a • m := by
  rw [hD, h, zero_smul, zero_smul, zero_add, add_zero]

/-- The scalars have degree zero. -/
theorem hasDegree_algebraMap (c : k) :
    HasDegree 0 (algebraMap k (CompletedCenter k g κ hκ hκs) c) := fun _ _ hD ↦
  commutator_smul (A := Enveloping k g κ hκ hκs) (hD (algebraMap k _ c))
    (derivation_algebraMap (A := Enveloping k g κ hκ hκs) energy_mul c)

/-- The zero element has every degree. -/
theorem hasDegree_zero (n : ℤ) : HasDegree n (0 : CompletedCenter k g κ hκ hκs) := fun _ D _ _ ↦
  (map_zero D).trans ((zero_add _).trans (smul_zero n)).symm

/-- The elements of one degree are closed under addition. -/
theorem HasDegree.add {z' : CompletedCenter k g κ hκ hκs} (hz : HasDegree n z)
    (hz' : HasDegree n z') : HasDegree n (z + z') := fun M D hD ↦
  commutator_add (hz M D hD) (hz' M D hD)

/-- The degrees add up in a product. -/
theorem HasDegree.mul {n' : ℤ} {z' : CompletedCenter k g κ hκ hκs} (hz : HasDegree n z)
    (hz' : HasDegree n' z') : HasDegree (n + n') (z * z') := fun M D hD ↦
  commutator_comp (φ := (z.app M).hom.hom.toAddMonoidHom) (hz M D hD) (hz' M D hD)

/-- The elements of one degree are closed under scalars. -/
theorem HasDegree.smul (c : k) (hz : HasDegree n z) : HasDegree n (c • z) := by
  rw [Algebra.smul_def, ← zero_add n]
  exact (hasDegree_algebraMap c).mul hz

/-- **The map from the degree zero part of the centre to the centre of `U(g)`.**  The elements of a
subalgebra of elements of degree zero act on the vectors of smooth modules that `t g[[t]]` kills
through one homomorphism to the centre of `U(g)`. -/
theorem exists_center_algHom {S : Subalgebra k (CompletedCenter k g κ hκ hκs)}
    (hS : ∀ z ∈ S, HasDegree 0 z) :
    ∃! φ : S →ₐ[k] Subalgebra.center k (UniversalEnvelopingAlgebra k g),
      ∀ (z : S) (M : SmoothModule k g κ hκ hκs) (m : M.obj),
        (∀ u ∈ FormalLoopAlgebra.congruence k g 1, loop k g κ hκ hκs u • m = 0) →
          ((z : CompletedCenter k g κ hκ hκs).app M).hom m = constantLoops κ hκ hκs (φ z) • m := by
  choose φ hφ huniq using fun z : S ↦ exists_center_smul (hS z z.2)
  let Φ : S →ₐ[k] Subalgebra.center k (UniversalEnvelopingAlgebra k g) :=
    { toFun := φ
      map_one' := (huniq 1 1 fun M m _ ↦
        ((congrArg (· • m) (map_one (constantLoops κ hκ hκs))).trans (one_smul _ m)).symm).symm
      map_mul' z z' := (huniq (z * z') (φ z * φ z') fun M m hm ↦
        (congrArg (z.1.app M).hom (hφ z' M m hm)).trans <|
          (hφ z M _ fun u ↦ loop_smul_constantLoops_smul hm (φ z')).trans <|
            (mul_smul _ _ m).symm.trans (congrArg (· • m) (map_mul _ _ _).symm)).symm
      map_zero' := (huniq 0 0 fun M m _ ↦
        ((congrArg (· • m) (map_zero (constantLoops κ hκ hκs))).trans (zero_smul _ m)).symm).symm
      map_add' z z' := (huniq (z + z') (φ z + φ z') fun M m hm ↦
        (congrArg₂ (· + ·) (hφ z M m hm) (hφ z' M m hm)).trans <|
          (add_smul _ _ m).symm.trans (congrArg (· • m) (map_add _ _ _).symm)).symm
      commutes' c := (huniq (algebraMap k S c) (algebraMap k _ c) fun M m _ ↦
        congrArg (· • m) ((constantLoops κ hκ hκs).commutes c).symm).symm }
  exact ⟨Φ, hφ, fun ψ hψ ↦ AlgHom.ext fun z ↦ huniq z (ψ z) (hψ z)⟩

end ComplementaryLemmas.KacMoodyModules
