import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesHomology
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# One cover in place of finitely many

Finitely many flat maps out of a semifree algebra `R` factor through one map to a semifree algebra
with the product of their homologies.  This map is faithfully flat when the spectra of the targets
cover that of `H₀ R`.

## Main results

* `RingHom.flat_of_bijective_pi_of_comp`,
  `LinearMap.isSemilinearBaseChange_of_bijective_pi_of_comp`: flatness and base change are tested
  on the factors of a product.
* `DerivedGeometry.exists_product_cover`: the cover.
-/

universe u v

open TensorProduct

namespace RingHom

variable {ι : Type*} [Fintype ι] {R S : Type u} [CommRing R] [CommRing S] {T : ι → Type u}
  [∀ i, CommRing (T i)] {ψ : R →+* S} {ρ : ∀ i, S →+* T i} {φ : ∀ i, R →+* T i}

/-- A map into a finite product of rings is flat when its components are. -/
theorem flat_of_bijective_pi_of_comp (hρ : Function.Bijective fun s i => ρ i s)
    (hc : ∀ i r, ρ i (ψ r) = φ i r) (h : ∀ i, (φ i).Flat) : ψ.Flat := by
  classical
  let := ψ.toAlgebra
  let := fun i => (φ i).toAlgebra
  show Module.Flat R S
  have : ∀ i, Module.Flat R (T i) := h
  let e : S →ₗ[R] ∀ i, T i :=
    { toFun := fun s i => ρ i s
      map_add' := fun s t => funext fun i => map_add (ρ i) s t
      map_smul' := fun r s => funext fun i => by
        show ρ i (ψ r * s) = φ i r * ρ i s
        rw [map_mul, hc] }
  exact Module.Flat.of_linearEquiv ((LinearEquiv.ofBijective e hρ).trans
    (DirectSum.linearEquivFunOnFintype R ι T).symm)

end RingHom

namespace LinearMap

variable {ι : Type*} [Fintype ι] {R S : Type u} [CommRing R] [CommRing S] {T : ι → Type u}
  [∀ i, CommRing (T i)] {ψ : R →+* S} {ρ : ∀ i, S →+* T i} {φ : ∀ i, R →+* T i}
  {M : Type v} [AddCommGroup M] [Module R M] {N : Type v} [AddCommGroup N] [Module S N]
  {P : ι → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module (T i) (P i)]

/-- A semilinear map into a finite product of modules over a finite product of rings is a base
change when its components are. -/
theorem isSemilinearBaseChange_of_bijective_pi_of_comp
    (hρ : Function.Bijective fun s i => ρ i s) (hc : ∀ i r, ρ i (ψ r) = φ i r)
    (g : M →ₛₗ[ψ] N) (q : ∀ i, N →ₛₗ[ρ i] P i) (hq : Function.Bijective fun y i => q i y)
    (f : ∀ i, M →ₛₗ[φ i] P i) (hf : ∀ i, (f i).IsSemilinearBaseChange)
    (hfg : ∀ i m, q i (g m) = f i m) : g.IsSemilinearBaseChange := by
  classical
  let := ψ.toAlgebra
  let := fun i => (φ i).toAlgebra
  choose e h₁ h₂ hadd hmul using fun i => RingHom.exists_pi_single (φ := ρ) hρ i
  let a : ∀ i, S →ₗ[R] T i := fun i =>
    { toFun := ρ i
      map_add' := map_add (ρ i)
      map_smul' := fun r s => by
        show ρ i (ψ r * s) = φ i r * ρ i s
        rw [map_mul, hc] }
  let b : ∀ i, T i →ₗ[R] S := fun i =>
    { toFun := e i
      map_add' := hadd i
      map_smul' := fun r t => by
        show e i (φ i r * t) = ψ r * e i t
        rw [← hc i r, hmul] }
  have hsum : ∑ i, (b i).comp (a i) = LinearMap.id := LinearMap.ext fun s => hρ.1 (funext fun j => by
    show ρ j ((∑ i, (b i).comp (a i)) s) = ρ j s
    rw [LinearMap.sum_apply, map_sum]
    refine (Finset.sum_eq_single j (fun i _ hi => ?_)
      (fun h => absurd (Finset.mem_univ j) h)).trans (h₁ j _)
    exact h₂ i (a i s) j hi.symm)
  have hlift : ∀ (i : ι) (x : S ⊗[R] M),
      q i (g.tensorLift x) = (f i).tensorLift ((a i).rTensor M x) := fun i x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      show q i (s • g m) = ρ i s • f i m
      rw [map_smulₛₗ, hfg]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine (isSemilinearBaseChange_iff g).2 ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
    fun y => ?_⟩
  · have hx' : ∀ i, (a i).rTensor M x = 0 := fun i =>
      ((isSemilinearBaseChange_iff (f i)).1 (hf i)).1 (by rw [← hlift, hx, map_zero, map_zero])
    calc x = (∑ i, (b i).comp (a i)).rTensor M x := by rw [hsum, LinearMap.rTensor_id_apply]
      _ = 0 := by
        rw [← LinearMap.coe_rTensorHom M, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [LinearMap.coe_rTensorHom, LinearMap.rTensor_comp_apply, hx', map_zero]
  · choose z hz using fun i => ((isSemilinearBaseChange_iff (f i)).1 (hf i)).2 (q i y)
    refine ⟨∑ i, (b i).rTensor M (z i), hq.1 (funext fun j => ?_)⟩
    show q j _ = q j y
    rw [map_sum, map_sum, Finset.sum_eq_single j (fun i _ hi => ?_)
      (fun h => absurd (Finset.mem_univ j) h), hlift, ← LinearMap.rTensor_comp_apply, ← hz j]
    · rw [show (a j).comp (b j) = LinearMap.id from LinearMap.ext fun t => h₁ j t,
        LinearMap.rTensor_id_apply]
    · rw [hlift, ← LinearMap.rTensor_comp_apply,
        show (a j).comp (b i) = 0 from LinearMap.ext fun t => h₂ i t j hi.symm,
        LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero]

end LinearMap

open CategoryTheory Simplicial CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
set_option synthInstance.maxHeartbeats 100000 in
/-- A map to an algebra with the homology of a finite product is faithfully flat when the
composites with the projections are flat and their spectra cover. -/
theorem isFaithfullyFlatMap_of_bijective_pi {ι : Type} [Fintype ι] {R S : CommDGAlgCat.{u} k}
    {T : ι → CommDGAlgCat.{u} k} (ψ : R ⟶ S) (pr : ∀ i, S ⟶ T i)
    (hpr : ∀ m : ℤ, Function.Bijective fun c i => homologyModuleMap (pr i) m c)
    (hflat : ∀ i, IsFlatMap (ψ ≫ pr i))
    (hcov : ∀ p : PrimeSpectrum R.homologyZero,
      ∃ i, p ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap (ψ ≫ pr i)))) :
    IsFaithfullyFlatMap ψ := by
  have hρ : Function.Bijective fun s i => homologyZeroMap (pr i) s :=
    bijective_pi_homologyZeroMap hpr
  have hc : ∀ i r, homologyZeroMap (pr i) (homologyZeroMap ψ r) = homologyZeroMap (ψ ≫ pr i) r :=
    fun i r => (RingHom.congr_fun (homologyZeroMap_comp ψ (pr i)) r).symm
  have hflat₀ : (homologyZeroMap ψ).Flat :=
    @RingHom.flat_of_bijective_pi_of_comp ι _ R.homologyZero S.homologyZero inferInstance
      inferInstance (fun i => ↥((T i).homologyZero)) (fun i => inferInstance) (homologyZeroMap ψ)
      (fun i => homologyZeroMap (pr i)) (fun i => homologyZeroMap (ψ ≫ pr i)) hρ hc
      fun i => (hflat i).1
  refine ⟨RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨hflat₀, fun p => ?_⟩, fun m => ?_⟩
  · obtain ⟨i, x, hx⟩ := hcov p
    refine ⟨PrimeSpectrum.comap (homologyZeroMap (pr i)) x, ?_⟩
    rw [← hx, homologyZeroMap_comp ψ (pr i)]
    rfl
  · exact @LinearMap.isSemilinearBaseChange_of_bijective_pi_of_comp ι _ R.homologyZero
      S.homologyZero inferInstance inferInstance (fun i => ↥((T i).homologyZero))
      (fun i => inferInstance) (homologyZeroMap ψ) (fun i => homologyZeroMap (pr i))
      (fun i => homologyZeroMap (ψ ≫ pr i)) (R.homologyModule m) _ _ (S.homologyModule m) _ _
      (fun i => ↥((T i).homologyModule m)) _ _ hρ hc (homologyModuleMap ψ m)
      (fun i => homologyModuleMap (pr i) m) (hpr m) (fun i => homologyModuleMap (ψ ≫ pr i) m)
      (fun i => (hflat i).2 m) fun i c => (homologyModuleMap_comp_apply ψ (pr i) m c).symm

/-- **Finitely many flat maps that cover give one faithfully flat map**, to an algebra with the
product of their homologies. -/
theorem exists_product_cover {R : (semifreeAlgebras k).Obj} {n : ℕ}
    (T : Fin n → (semifreeAlgebras k).Obj) (φ : ∀ i, R.1 ⟶ (T i).1)
    (hflat : ∀ i, CommDGAlgCat.IsFlatMap (φ i))
    (hcov : ∀ p : PrimeSpectrum R.1.homologyZero,
        ∃ i, p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.homologyZeroMap (φ i)))) :
    ∃ (S : (semifreeAlgebras k).Obj) (ψ : R.1 ⟶ S.1) (pr : ∀ i, S.1 ⟶ (T i).1),
      (∀ i, ψ ≫ pr i = φ i) ∧ CommDGAlgCat.IsFaithfullyFlatMap ψ ∧
      ∀ m : ℤ, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (pr i) m c := by
  have hneg : ∀ Z : (semifreeAlgebras k).Obj, ∀ j : ℤ, j < 0 → ∀ a ∈ Z.1.obj.deg j, a = 0 :=
    fun Z j hj a ha => (Submodule.eq_bot_iff _).1 (Z.2.deg_eq_bot j hj) a ha
  obtain ⟨E, q, hq, hdeg, hker⟩ := CellExtension.exists_factorization (finiteLift φ) (hneg R)
    fun j hj x hx => funext fun i => hneg (T i) j hj (x i) ((mem_finiteDeg _).1 hx i)
  have hqb := (isHomologyBijective_of_surjective q
    (CommDGAlgCat.surjective_of_forall_mem q hdeg)
    (CommDGAlgCat.exists_kernel_primitive q hker)).bijective_homologyModuleMap
  have hpr : ∀ i, E.incl ≫ q ≫ finiteProj _ i = φ i := fun i => by
    rw [← Category.assoc, hq, finiteLift_finiteProj]
  have hbij : ∀ m : ℤ, Function.Bijective fun c i =>
      homologyModuleMap (q ≫ finiteProj (fun i => (T i).1) i) m c := fun m => by
    refine Eq.mp (congrArg Function.Bijective (funext fun c => funext fun i => ?_))
      ((bijective_homologyModuleMap_finiteProj (S := fun i => (T i).1) m).comp (hqb m))
    exact (homologyModuleMap_comp_apply q _ m c).symm
  refine ⟨E.semifreeTotal, E.incl, fun i => q ≫ finiteProj _ i, hpr,
    isFaithfullyFlatMap_of_bijective_pi E.incl _ hbij (fun i => by rw [hpr]; exact hflat i)
      (fun p => ?_), hbij⟩
  obtain ⟨i, hi⟩ := hcov p
  exact ⟨i, by rw [hpr]; exact hi⟩

end DerivedGeometry

end
