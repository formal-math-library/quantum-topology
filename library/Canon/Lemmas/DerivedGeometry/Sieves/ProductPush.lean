import Canon.Lemmas.DerivedGeometry.FlatDescent.ProductFactors
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesBaseChange
import Mathlib.RingTheory.RingHom.Surjective

/-!
# Cobase change of the factors of a product

If maps out of a ring exhibit it as a finite product, each of them is smooth, being a localisation
at an idempotent, and base changes of a module to all of them exhibit it as the product.  If cell
extensions of a semifree algebra exhibit its homology as a finite product, so do their cobase
changes along any map: on `H₀` the idempotents are carried along, and the cobase changes are flat.

## Main results

* `RingHom.smooth_of_bijective_pi`: the factors are smooth.
* `DerivedGeometry.CellExtension.bijective_homologyModuleMap_push`: the cobase changes.
-/

universe u

open CategoryTheory CommDGAlgCat TensorProduct

noncomputable section

namespace RingHom

variable {ι : Type*} {R : Type u} [CommRing R] {S : ι → Type u} [∀ i, CommRing (S i)]
  (φ : ∀ i, R →+* S i) (hφ : Function.Bijective fun r i => φ i r)

include hφ

/-- The idempotents of the factors of a finite product sum to one. -/
theorem exists_idempotents_of_bijective_pi [Fintype ι] :
    ∃ e : ι → R, (∀ i, φ i (e i) = 1) ∧ (∀ i j, j ≠ i → φ j (e i) = 0) ∧
      (∀ i, IsIdempotentElem (e i)) ∧ ∑ i, e i = 1 := by
  classical
  choose e he he' using exists_apply_eq_one φ hφ
  refine ⟨e, he, he', fun i => hφ.1 (funext fun j => ?_), hφ.1 (funext fun j => ?_)⟩
  · dsimp only
    rw [map_mul]
    obtain rfl | hj := eq_or_ne j i
    · rw [he, one_mul]
    · rw [he' i j hj, zero_mul]
  · dsimp only
    rw [map_sum, map_one, Finset.sum_eq_single j (fun i _ hi => he' i j hi.symm)
      (fun h => absurd (Finset.mem_univ j) h), he]

/-- The factors of a product of rings are smooth over it. -/
theorem smooth_of_bijective_pi (i : ι) : (φ i).Smooth := by
  obtain ⟨e, he, he'⟩ := exists_apply_eq_one φ hφ i
  let := (φ i).toAlgebra
  have hker : RingHom.ker (algebraMap R (S i)) = Ideal.span {1 - e} := by
    refine le_antisymm (fun x hx => Ideal.mem_span_singleton.2 ⟨x, ?_⟩) ?_
    · refine hφ.1 (funext fun j => ?_)
      dsimp only
      rw [map_mul, map_sub, map_one]
      obtain rfl | hj := eq_or_ne j i
      · rw [he, sub_self, zero_mul]
        exact hx
      · rw [he' j hj, sub_zero, one_mul]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_one]
      exact sub_eq_zero.2 he.symm
  have hidem : IsIdempotentElem e := hφ.1 (funext fun j => by
    dsimp only
    rw [map_mul]
    obtain rfl | hj := eq_or_ne j i
    · rw [he, one_mul]
    · rw [he' j hj, zero_mul])
  have : IsLocalization.Away e (S i) :=
    IsLocalization.away_of_isIdempotentElem hidem hker (surjective_of_bijective_pi φ hφ i)
  exact RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away e)

end RingHom

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {n : ℕ} {X Z : (semifreeAlgebras k).Obj}
  (E : Fin n → CellExtension X.1) (ψ : X.1 ⟶ Z.1)

/-- Cobase changes of the factors of a product on `H₀` are the factors of one. -/
theorem bijective_mapZeroHomology_push
    (h : Function.Bijective fun r i => mapZeroHomology (E i).incl r) :
    Function.Bijective fun r i => mapZeroHomology ((E i).push ψ).incl r := by
  classical
  obtain ⟨ε, hε, hε', hidem, hsum⟩ := RingHom.exists_idempotents_of_bijective_pi
    (fun i => (mapZeroHomology (E i).incl).toRingHom) h
  obtain ⟨GX⟩ := FreeGenerators.nonempty_of_isSemifree X.2
  obtain ⟨GZ⟩ := FreeGenerators.nonempty_of_isSemifree Z.2
  choose GE _ using fun i => exists_true_iff_nonempty.2
    (FreeGenerators.nonempty_of_isSemifree (isSemifree_total (E i) X.2))
  choose GP _ using fun i => exists_true_iff_nonempty.2
    (FreeGenerators.nonempty_of_isSemifree (isSemifree_total ((E i).push ψ) Z.2))
  let φ := mapZeroHomology ψ
  let φ' := fun i => mapZeroHomology ((E i).push ψ).incl
  have hcomm : ∀ i s, φ' i (φ s) = mapZeroHomology ((E i).pushHom ψ)
      (mapZeroHomology (E i).incl s) := fun i s =>
    (mapZeroHomology_pushHom ψ GX GZ (GE i) (GP i) s).symm
  have hφ' : ∀ i, φ' i (φ (ε i)) = 1 := fun i => by
    rw [hcomm, show mapZeroHomology (E i).incl (ε i) = 1 from hε i, map_one]
  have hφ'₀ : ∀ i j, j ≠ i → φ' j (φ (ε i)) = 0 := fun i j hj => by
    rw [hcomm, show mapZeroHomology (E j).incl (ε i) = 0 from hε' i j hj, map_zero]
  have hsurj : ∀ i, Function.Surjective (φ' i) := fun i =>
    mapZeroHomology_push_of_stableUnderBaseChange (P := fun f => Function.Surjective f) ψ
      RingHom.surjective_isStableUnderBaseChange RingHom.surjective_respectsIso GX GZ (GE i) (GP i)
      (RingHom.surjective_of_bijective_pi (fun i => (mapZeroHomology (E i).incl).toRingHom) h i)
  have hker : ∀ i a, φ' i a = 0 → φ (ε i) * a = 0 := by
    intro i a ha
    let I : Ideal Z.1.zeroHomology := Ideal.span {1 - φ (ε i)}
    let χ₁ : Z.1.zeroHomology →ₐ[k] Z.1.zeroHomology ⧸ I := Ideal.Quotient.mkₐ k I
    have hs : Function.Surjective (mapZeroHomology (E i).incl) :=
      RingHom.surjective_of_bijective_pi (fun i => (mapZeroHomology (E i).incl).toRingHom) h i
    let χ₂ := (Ideal.Quotient.liftₐ (RingHom.ker (mapZeroHomology (E i).incl)) (χ₁.comp φ)
      fun x hx => by
        have hx' : ε i * x = 0 := h.1 (funext fun j => by
          show mapZeroHomology (E j).incl (ε i * x) = mapZeroHomology (E j).incl 0
          rw [map_mul, map_zero]
          obtain rfl | hj := eq_or_ne j i
          · rw [RingHom.mem_ker.1 hx, mul_zero]
          · rw [show mapZeroHomology (E j).incl (ε i) = 0 from hε' i j hj, zero_mul])
        refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨φ x, ?_⟩)
        rw [sub_mul, one_mul, ← map_mul, hx', map_zero, sub_zero]
        rfl).comp
      (Ideal.quotientKerAlgEquivOfSurjective hs).symm.toAlgHom
    obtain ⟨Ψ, hΨ, -⟩ := exists_zeroHomology_push_desc ψ GX GZ (GE i) χ₁ χ₂ fun s => by
      have hq : (Ideal.quotientKerAlgEquivOfSurjective hs).symm (mapZeroHomology (E i).incl s) =
          Ideal.Quotient.mk _ s := (AlgEquiv.symm_apply_eq _).2 rfl
      simp only [χ₂, AlgHom.comp_apply]
      erw [hq]
      rfl
    have hmem : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.1
      ((hΨ a).symm.trans ((congrArg Ψ ha).trans (map_zero Ψ)))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hmem
    rw [← mul_assoc, mul_sub, mul_one, ((hidem i).map φ).eq, sub_self, zero_mul]
  refine ⟨fun a b hab => sub_eq_zero.1 ?_, fun t => ?_⟩
  · rw [← one_mul (a - b), ← map_one φ, ← hsum, map_sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ =>
      hker i _ (by rw [map_sub]; exact sub_eq_zero.2 (congrFun hab i))
  · choose a ha using fun i => hsurj i (t i)
    refine ⟨∑ i, φ (ε i) * a i, funext fun j => ?_⟩
    show φ' j _ = t j
    rw [map_sum, Finset.sum_eq_single j (fun i _ hi => by rw [map_mul, hφ'₀ i j hi.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), map_mul, hφ', one_mul, ha]

omit [Algebra ℚ k] in
/-- A family of maps exhibits a product on either form of `H₀` at once. -/
theorem bijective_mapZeroHomology_iff {A : CommDGAlgCat.{u} k} {B : Fin n → CommDGAlgCat.{u} k}
    (f : ∀ i, A ⟶ B i) :
    (Function.Bijective fun r i => mapZeroHomology (f i) r) ↔
      Function.Bijective fun r i => homologyZeroMap (f i) r := by
  have hsq : (fun r i => homologyZeroMap (f i) r) ∘ zeroClassEquiv A =
      Pi.map (fun i => zeroClassEquiv (B i)) ∘ fun r i => mapZeroHomology (f i) r :=
    funext fun r => funext fun i => by
      show homologyZeroMap (f i) (zeroClassEquiv A r) =
        zeroClassEquiv (B i) (mapZeroHomology (f i) r)
      rw [mapZeroHomology_eq_zeroHomologyMap]
      exact (zeroClassEquiv_zeroHomologyMap (f i) r).symm
  have hpi : Function.Bijective (Pi.map fun i => zeroClassEquiv (B i)) :=
    Function.Bijective.piMap fun i => (zeroClassEquiv (B i)).bijective
  rw [← Function.Bijective.of_comp_iff' hpi, ← hsq,
    Function.Bijective.of_comp_iff _ (zeroClassEquiv A).bijective]

/-- **Cobase changes of the factors of a product are the factors of one**: they are jointly
bijective on homology. -/
theorem bijective_homologyModuleMap_push (hflat : ∀ i, IsFlatMap (E i).incl)
    (h : Function.Bijective fun r i => homologyZeroMap (E i).incl r) (m : ℤ) :
    Function.Bijective fun c i => homologyModuleMap ((E i).push ψ).incl m c := by
  have h' := (bijective_mapZeroHomology_iff fun i => (E i).incl).2 h
  have hflat' : ∀ i, IsFlatMap ((E i).push ψ).incl := fun i =>
    ((E i).isFlatMap_and_smooth_push ψ X.2 Z.2 (hflat i)
      (RingHom.smooth_of_bijective_pi (fun i => (mapZeroHomology (E i).incl).toRingHom) h' i)).1
  exact LinearMap.bijective_pi_of_isSemilinearBaseChange
    ((bijective_mapZeroHomology_iff fun i => ((E i).push ψ).incl).1
      (bijective_mapZeroHomology_push E ψ h'))
    (g := fun i => homologyModuleMap ((E i).push ψ).incl m) fun i => (hflat' i).2 m

end DerivedGeometry.CellExtension

end
