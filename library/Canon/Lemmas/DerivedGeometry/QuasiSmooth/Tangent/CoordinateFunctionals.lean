import Canon.DerivedGeometry.SingularityFunctional
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Coordinates
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# Points of the singularities of a derived fibre

Let `A` be the derived fibre over `0` of `φ : Spec R → 𝔸^m` with `R` smooth, and let `ev` be a
point of `H₀(A)` with values in `K`. A point of the singularities of `A` over `ev` is determined
by its values `lam` at the classes of the coordinates, and `lam` occurs exactly if it annihilates
the image of the tangent map of `φ` at the point: `∑ lam_l δ(φ_l) = 0` for every derivation `δ` at
the point with values in `K`.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.3.

## Main results

* `DerivedGeometry.DG.exists_singularityFunctionals_apply_eq_iff`: functionals and relations of
  generating classes.
* `DerivedGeometry.DerivedFibrePresentation.exists_coordinateFunctionals`.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry

/-- For a finitely generated projective module of differentials, numbers that annihilate the
values at a point of all derivations annihilate those of all derivations at the point. -/
theorem sum_mul_eq_zero_of_derivation {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [Module.Finite R Ω[R⁄k]] [Module.Projective R Ω[R⁄k]] {K : Type u} [CommRing K] (x : R →+* K)
    {m : ℕ} (φ : Fin m → R) (lam : Fin m → K)
    (h : ∀ D : Derivation k R R, ∑ l, lam l * x (D (φ l)) = 0) (δ : R →+ K)
    (hδ : ∀ a b, δ (a * b) = x a * δ b + x b * δ a) (hδk : ∀ c, δ (algebraMap k R c) = 0) :
    ∑ l, lam l * δ (φ l) = 0 := by
  let _ : Algebra R K := x.toAlgebra
  let _ : Algebra k K := (x.comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let δ' : Derivation k R K := Derivation.mk'
    { toFun := δ
      map_add' := map_add δ
      map_smul' := fun c a => by
        rw [Algebra.smul_def, hδ, hδk, mul_zero, add_zero]
        rfl } fun a b => hδ a b
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R Ω[R⁄k]
  let D : Fin n → Derivation k R R := fun j =>
    ((LinearMap.proj j).comp g).compDer (KaehlerDifferential.D k R)
  let v : Fin n → K := fun j => δ'.liftKaehlerDifferential (f (Pi.single j 1))
  have hD : ∀ a, δ a = ∑ j, x (D j a) * v j := fun a => by
    have e : δ'.liftKaehlerDifferential (f (g (KaehlerDifferential.D k R a))) = δ a :=
      (congrArg δ'.liftKaehlerDifferential (LinearMap.congr_fun hfg _)).trans
        (δ'.liftKaehlerDifferential_comp_D a)
    rw [← e]
    conv_lhs => rw [pi_eq_sum_univ' (g (KaehlerDifferential.D k R a)), map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, Algebra.smul_def]
    rfl
  calc ∑ l, lam l * δ (φ l) = ∑ j, ∑ l, lam l * x (D j (φ l)) * v j := by
        simp only [hD, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, h, zero_mul]

namespace DG

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} [Fact (IsSemifree A)] {K : Type u}
  [CommRing K] {ev : CommDGAlgCat.zeroHomology A →+* K} {ι : Type*} [Fintype ι]
  {c : ι → DegreeTwoClass A}

/-- The value of a functional on a combination of classes. -/
theorem singularityFunctionals_apply_linearCombination (Λ : singularityFunctionals ev)
    (a : ι → CommDGAlgCat.zeroHomology A) :
    Λ.1 (Fintype.linearCombination (CommDGAlgCat.zeroHomology A) c a) =
      ∑ i, ev (a i) * Λ.1 (c i) := by
  rw [Fintype.linearCombination_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => Λ.2 _ _

variable (hc : Function.Surjective (Fintype.linearCombination (CommDGAlgCat.zeroHomology A) c))
include hc

/-- A functional is determined by its values on generating classes. -/
theorem singularityFunctionals_ext_of_surjective {Λ Λ' : singularityFunctionals ev}
    (h : ∀ i, Λ.1 (c i) = Λ'.1 (c i)) : Λ = Λ' :=
  Subtype.ext <| AddMonoidHom.ext fun ξ => by
    obtain ⟨a, rfl⟩ := hc ξ
    simp only [singularityFunctionals_apply_linearCombination, h]

/-- **Functionals and relations.** Values on generating classes are those of a functional exactly
if they satisfy the relations between the classes. -/
theorem exists_singularityFunctionals_apply_eq_iff {s : Set (ι → CommDGAlgCat.zeroHomology A)}
    (hs : LinearMap.ker (Fintype.linearCombination (CommDGAlgCat.zeroHomology A) c) =
      Submodule.span (CommDGAlgCat.zeroHomology A) s) (lam : ι → K) :
    (∃ Λ : singularityFunctionals ev, ∀ i, Λ.1 (c i) = lam i) ↔
      ∀ a ∈ s, ∑ i, ev (a i) * lam i = 0 := by
  refine ⟨fun ⟨Λ, hΛ⟩ a ha => ?_, fun h => ?_⟩
  · have : Fintype.linearCombination (CommDGAlgCat.zeroHomology A) c a = 0 :=
      LinearMap.mem_ker.1 (hs ▸ Submodule.subset_span ha)
    simp only [← hΛ, ← singularityFunctionals_apply_linearCombination, this, map_zero]
  let _ : Algebra (CommDGAlgCat.zeroHomology A) K := ev.toAlgebra
  let S := Fintype.linearCombination (CommDGAlgCat.zeroHomology A) c
  let L := Fintype.linearCombination (CommDGAlgCat.zeroHomology A) lam
  have hker : LinearMap.ker S ≤ LinearMap.ker L :=
    hs ▸ Submodule.span_le.2 fun a ha => LinearMap.mem_ker.2
      ((Fintype.linearCombination_apply _ _ _).trans (h a ha))
  let Λ : DegreeTwoClass A →ₗ[CommDGAlgCat.zeroHomology A] K :=
    ((LinearMap.ker S).liftQ L hker).comp (S.quotKerEquivOfSurjective hc).symm.toLinearMap
  refine ⟨⟨Λ.toAddMonoidHom, fun r ξ => map_smul Λ r ξ⟩, fun i => ?_⟩
  classical
  have hi : (S.quotKerEquivOfSurjective hc).symm (c i) =
      Submodule.Quotient.mk (Pi.single i 1) := by
    rw [LinearEquiv.symm_apply_eq]
    exact (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _) |>.symm
  exact (congrArg ((LinearMap.ker S).liftQ L hker) hi).trans
    ((Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _))

end DG

namespace DerivedFibrePresentation

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {R : Type u} [CommRing R]
  [Algebra k R] [Algebra.Smooth k R] {m : ℕ} {φ : Fin m → R}
  {A : {A : CommDGAlgCat.{u} k // IsSemifree A}} {θ : R →ₐ[k] A.1.zeroHomology}

/-- **Points of the singularities of a derived fibre.** Over a point `ev` a point of the
singularities is the same as numbers annihilating the values `δ(φ_l)` of all derivations `δ` at
the point: the cokernel of the tangent map of `φ`, dualised. -/
theorem exists_coordinateFunctionals (P : DerivedFibrePresentation φ A θ) :
    ∃ c : Fin m → DG.DegreeTwoClass A.1, (∀ i, P.IsCoordinateClass i (c i)) ∧
      ∀ (K : Type u) [CommRing K] (ev : A.1.zeroHomology →+* K),
        Function.Injective (fun (Λ : DG.singularityFunctionals ev) i => Λ.1 (c i)) ∧
          ∀ lam : Fin m → K, (∃ Λ : DG.singularityFunctionals ev, ∀ i, Λ.1 (c i) = lam i) ↔
            ∀ δ : R →+ K, (∀ a b, δ (a * b) = ev (θ a) * δ b + ev (θ b) * δ a) →
              (∀ r, δ (algebraMap k R r) = 0) → ∑ l, lam l * δ (φ l) = 0 := by
  obtain ⟨c, hc, hsurj, hker⟩ := P.exists_coordinateClasses
  have : Module.Projective R Ω[R⁄k] := Algebra.FormallySmooth.projective_kaehlerDifferential
  refine ⟨c, hc, fun K _ ev => ⟨fun Λ Λ' h =>
    DG.singularityFunctionals_ext_of_surjective hsurj (congrFun h), fun lam => ?_⟩⟩
  rw [DG.exists_singularityFunctionals_apply_eq_iff hsurj hker, Set.forall_mem_range]
  refine ⟨fun h δ hδ hδk => sum_mul_eq_zero_of_derivation (ev.comp θ.toRingHom) φ lam
    (fun D => ?_) δ hδ hδk, fun h D => ?_⟩
  · exact (Finset.sum_congr rfl fun l _ => mul_comm _ _).trans (h D)
  · refine (Finset.sum_congr rfl fun l _ => mul_comm _ _).trans
      (h ((ev.comp θ.toRingHom).toAddMonoidHom.comp (D : R →ₗ[k] R).toAddMonoidHom)
        (fun a b => ?_) fun r => ?_)
    · show ev (θ (D (a * b))) = ev (θ a) * ev (θ (D b)) + ev (θ b) * ev (θ (D a))
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    · show ev (θ (D (algebraMap k R r))) = 0
      rw [Derivation.map_algebraMap, map_zero, map_zero]

end DerivedFibrePresentation

end DerivedGeometry

end
