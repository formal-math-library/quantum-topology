import Canon.AlgebraicTopology.OrthogonalSpace.EquivariantHomotopySet
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The characters of a torus

The characters of `(S¹)ⁿ` are the monomials `z ↦ z₁^k₁ ⋯ zₙ^kₙ`. So the characters of a torus are a
lattice, and the torus is the group of homomorphisms from this lattice to the circle.

## Main definitions and results

* `ComplementaryLemmas.TorusCharacters.IsTorus`, `ComplementaryLemmas.TorusCharacters.characters`: the tori among
  the compact Lie groups, and their lattices of characters.
* `ComplementaryLemmas.TorusCharacters.isLattice_dual`: the characters of a torus are a lattice.
* `ComplementaryLemmas.TorusCharacters.bijective_evalHom`: a torus is the dual of its group of characters.
-/

universe u

open CategoryTheory Opposite Real

noncomputable section

namespace ComplementaryLemmas.TorusCharacters

/-- Every continuous endomorphism of the circle is a power map. -/
theorem exists_zpow (φ : Circle →ₜ* Circle) : ∃ k : ℤ, ∀ z, φ z = z ^ k := by
  let ψ : C(ℝ, Circle) := ⟨fun t => φ (Circle.exp t), φ.continuous.comp Circle.exp.continuous⟩
  have hψ : ∀ s t, ψ (s + t) = ψ s * ψ t := fun s t => by
    change φ (Circle.exp (s + t)) = φ (Circle.exp s) * φ (Circle.exp t)
    rw [Circle.exp_add, map_mul]
  obtain ⟨F, ⟨hF0, hF⟩, huniq⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ψ 0 0
    (by change Circle.exp 0 = φ (Circle.exp 0); rw [Circle.exp_zero, map_one])
  have hFe : ∀ t, Circle.exp (F t) = ψ t := fun t => congrFun hF t
  have hadd : ∀ s t, F (s + t) = F s + F t := by
    intro s t
    let H : C(ℝ, ℝ) := ⟨fun t => F (s + t) - F s, by fun_prop⟩
    have hH : H = F := huniq H ⟨by simp [H], funext fun r => by
      change Circle.exp (F (s + r) - F s) = ψ r
      rw [Circle.exp_sub, hFe, hFe, hψ, mul_div_cancel_left]⟩
    have := congrArg (fun K : C(ℝ, ℝ) => K t) hH
    simp only [H, ContinuousMap.coe_mk] at this
    linarith
  let Fa : ℝ →+ ℝ := { toFun := F, map_zero' := hF0, map_add' := hadd }
  have hlin : ∀ t, F t = t * F 1 := fun t => by
    simpa [Fa, smul_eq_mul] using map_real_smul Fa F.continuous t 1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, F 1 * (2 * π) = n * (2 * π) := Circle.exp_eq_one.1 (by
    rw [mul_comm, ← hlin, hFe]
    change φ (Circle.exp (2 * π)) = 1
    rw [Circle.exp_two_pi, map_one])
  have hc : F 1 = n := mul_right_cancel₀ (by positivity) hn
  refine ⟨n, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  change ψ t = _
  rw [← hFe, hlin, hc, mul_comm, Circle.exp_intCast_mul]

variable {n : ℕ}

/-- The inclusion of the circle as the `i`-th factor of `(S¹)ⁿ`. -/
def factor (i : Fin n) : Circle →ₜ* (Fin n → Circle) where
  toMonoidHom := MonoidHom.mulSingle (fun _ : Fin n => Circle) i
  continuous_toFun := continuous_mulSingle (A := fun _ : Fin n => Circle) i

theorem factor_apply (i : Fin n) (z : Circle) :
    factor i z = Pi.mulSingle (M := fun _ : Fin n => Circle) i z :=
  rfl

/-- The monomial `z ↦ z₁^k₁ ⋯ zₙ^kₙ`, a character of `(S¹)ⁿ`. -/
def monomial (k : Fin n → ℤ) : PontryaginDual (Fin n → Circle) :=
  (⟨⟨⟨fun z => ∏ i, z i ^ k i, by simp⟩, fun z w => by
    simp [mul_zpow, Finset.prod_mul_distrib]⟩, by fun_prop⟩ : (Fin n → Circle) →ₜ* Circle)

theorem monomial_apply (k : Fin n → ℤ) (z : Fin n → Circle) :
    monomial k z = ∏ i, z i ^ k i :=
  rfl

theorem monomial_factor (k : Fin n → ℤ) (i : Fin n) (z : Circle) :
    monomial k (factor i z) = z ^ k i := by
  rw [monomial_apply, factor_apply, Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, one_zpow]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem monomial_single (i : Fin n) (z : Fin n → Circle) :
    monomial (Pi.single i 1) z = z i := by
  rw [monomial_apply, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, zpow_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zpow_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- Every character of `(S¹)ⁿ` is a monomial. -/
theorem monomial_surjective : Function.Surjective (monomial (n := n)) := fun χ => by
  choose k hk using fun i => exists_zpow ((χ : (Fin n → Circle) →ₜ* Circle).comp (factor i))
  refine ⟨k, PontryaginDual.ext fun z => ?_⟩
  have hz : ∏ i, factor i (z i) = z := Finset.univ_prod_mulSingle z
  rw [monomial_apply, ← congrArg χ hz, map_prod]
  exact Finset.prod_congr rfl fun i _ => (hk i (z i)).symm

theorem monomial_injective : Function.Injective (monomial (n := n)) := fun k l h => by
  funext i
  by_contra hne
  have h0 : k i - l i ≠ 0 := sub_ne_zero.2 hne
  have h1 := congrArg
    (fun χ : PontryaginDual (Fin n → Circle) => χ (factor i (Circle.exp (π / ↑(k i - l i))))) h
  simp only [monomial_factor] at h1
  have h2 : Circle.exp (π / ↑(k i - l i)) ^ (k i - l i) = 1 := by
    rw [zpow_sub, h1, mul_inv_cancel]
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 h0)] at h2
  exact Circle.exp_pi_ne_one h2

/-- The characters of `(S¹)ⁿ` are `ℤⁿ`. -/
def monomialEquiv : (Fin n → ℤ) ≃+ Additive (PontryaginDual (Fin n → Circle)) :=
  AddEquiv.mk' ((Equiv.ofBijective _ ⟨monomial_injective, monomial_surjective⟩).trans
    Additive.ofMul) fun k l => congrArg Additive.ofMul (PontryaginDual.ext fun z => by
      change monomial (k + l) z = monomial k z * monomial l z
      simp only [monomial_apply, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])

variable {T : Type u} [Group T] [TopologicalSpace T] (e : T ≃ₜ* (Fin n → Circle))

/-- The characters of a torus and of `(S¹)ⁿ`. -/
def dualEquiv : Additive (PontryaginDual (Fin n → Circle)) ≃+ Additive (PontryaginDual T) :=
  MulEquiv.toAdditive
    { toFun := PontryaginDual.map (e : T →ₜ* (Fin n → Circle))
      invFun := PontryaginDual.map (e.symm : (Fin n → Circle) →ₜ* T)
      left_inv := fun χ => PontryaginDual.ext fun z => congrArg χ (e.apply_symm_apply z)
      right_inv := fun χ => PontryaginDual.ext fun t => congrArg χ (e.symm_apply_apply t)
      map_mul' := fun _ _ => rfl }

include e in
/-- The characters of a torus are a lattice. -/
theorem isLattice_dual : AddCommGroup.IsLattice (Additive (PontryaginDual T)) :=
  ⟨n, ⟨(monomialEquiv.trans (dualEquiv e)).symm⟩⟩

/-- The homomorphism from the characters of a group to the circle given by an element. -/
def evalHom (t : T) : Additive (PontryaginDual T) →+ Additive Circle :=
  MonoidHom.toAdditive
    { toFun := fun χ => χ t
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

include e in
/-- A torus is the group of homomorphisms from its group of characters to the circle. -/
theorem bijective_evalHom : Function.Bijective (evalHom (T := T)) := by
  have h1 (t : T) (i : Fin n) :
      evalHom t (dualEquiv e (monomialEquiv (Pi.single i 1))) = Additive.ofMul (e t i) :=
    congrArg Additive.ofMul (monomial_single i (e t))
  refine ⟨fun s t h => e.injective (funext fun i => Additive.ofMul.injective ?_), fun φ => ?_⟩
  · rw [← h1, ← h1, h]
  · let t : T := e.symm fun i => (φ (dualEquiv e (monomialEquiv (Pi.single i 1)))).toMul
    have key : (evalHom t).comp (monomialEquiv.trans (dualEquiv e)).toAddMonoidHom =
        φ.comp (monomialEquiv.trans (dualEquiv e)).toAddMonoidHom :=
      AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int
        ((h1 t i).trans (congrArg (fun z => Additive.ofMul (z i)) (e.apply_symm_apply _)))
    refine ⟨t, AddMonoidHom.ext fun χ => ?_⟩
    obtain ⟨k, rfl⟩ := (monomialEquiv.trans (dualEquiv e)).surjective χ
    exact DFunLike.congr_fun key k

/-- The *tori*: the compact Lie groups isomorphic to `(S¹)ⁿ` for some `n`. -/
def IsTorus : ObjectProperty CompactLieGroupCat :=
  fun T => ∃ n : ℕ, Nonempty (T.carrier ≃ₜ* (Fin n → Circle))

/-- The lattice of characters `X*(T) = Hom(T, S¹)` of a torus `T`, contravariant in `T`. -/
def characters : IsTorus.FullSubcategory ⥤ AbLattice.{0}ᵒᵖ where
  obj T := op ⟨AddCommGrpCat.of (Additive (PontryaginDual T.obj.carrier)),
    T.property.elim fun _ e => isLattice_dual e.some⟩
  map f := (ObjectProperty.homMk (AddCommGrpCat.ofHom
    (MonoidHom.toAdditive (PontryaginDual.map f.hom).toMonoidHom))).op

end ComplementaryLemmas.TorusCharacters

end
