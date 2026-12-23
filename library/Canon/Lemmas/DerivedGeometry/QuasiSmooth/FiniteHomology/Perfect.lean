import Canon.Lemmas.DerivedGeometry.EtaleLift.QuotientHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FiniteHomology.Koszul
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FiniteHomology.Powers
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Homology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Presentation

/-!
# The homology of an algebra with perfect differentials of amplitude `[0, 1]`

A semifree algebra over a Noetherian `ℚ`-algebra whose `H₀` is of finite type and whose
differentials are perfect of Tor amplitude `[0, 1]` has finitely generated homology over `H₀`:
near each prime it is given by finitely many equations, and finitely many such pieces cover.

* `DerivedGeometry.Localisation.exists_finite_generators`: generators up to a power of `a`;
* `DerivedGeometry.finite_homologyModule_of_isPerfectOfTorAmplitude`.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

namespace Localisation

omit [Algebra ℚ k] in
set_option synthInstance.maxHeartbeats 100000 in
/-- A cycle times a cycle of degree zero that is homologous to another one, in classes. -/
theorem smul_toHomologyModule_eq {B : CommDGAlgCat.{u} k} {q : ℤ} (c : B.zeroCycles)
    (x x' : homogeneousCycles B q) (h : x.1 * c.1 - x'.1 ∈ homogeneousBoundaries B q) :
    zeroCycleClass B c • toHomologyModule B q x = toHomologyModule B q x' :=
  (toHomologyModule_mul q x c).symm.trans (sub_eq_zero.1
    ((map_sub (toHomologyModule B q) _ _).symm.trans ((toHomologyModule_eq_zero_iff _).2 h)))

omit [Algebra ℚ k] in
set_option synthInstance.maxHeartbeats 100000 in
/-- A cycle of degree zero times another that is homologous to a third, in classes. -/
theorem zeroCycleClass_mul_eq {B : CommDGAlgCat.{u} k} (c d e : B.zeroCycles)
    (h : c.1 * d.1 - e.1 ∈ homogeneousBoundaries B 0) :
    zeroCycleClass B c * zeroCycleClass B d = zeroCycleClass B e :=
  (map_mul (zeroCycleClass B) c d).symm.trans (sub_eq_zero.1
    ((map_sub (zeroCycleClass B) (c * d) e).symm.trans ((zeroCycleClass_eq_zero_iff _).2 h)))

set_option synthInstance.maxHeartbeats 100000 in
omit [Algebra ℚ k] in
/-- A class killed by a map is killed by a power of the class of `a`, if its cycles are. -/
theorem exists_pow_smul_eq_zero_of_cycles {B : CommDGAlgCat.{u} k} (f : A ⟶ B) (a : A.zeroCycles)
    (q : ℤ)
    (hbd : ∀ {z : A.obj.carrier}, z ∈ homogeneousCycles A q →
      f.hom.toAlgHom z ∈ homogeneousBoundaries B q →
        ∃ N : ℕ, z * (a ^ N).1 ∈ homogeneousBoundaries A q)
    (x : A.homologyModule q) (hx : homologyModuleMap f q x = 0) :
    ∃ N : ℕ, zeroCycleClass A a ^ N • x = 0 := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := toHomologyModule_surjective q x
  rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff] at hx
  obtain ⟨N, hN⟩ := hbd hz hx
  refine ⟨N, ?_⟩
  rw [← map_pow]
  exact (toHomologyModule_mul q ⟨z, hz⟩ (a ^ N)).symm.trans
    ((toHomologyModule_eq_zero_iff _).2 hN)

set_option synthInstance.maxHeartbeats 100000 in
omit [Algebra ℚ k] in
set_option maxHeartbeats 400000 in
/-- Along a map that is bijective on homology up to powers of the class of `a`, finitely many
classes of the source generate degree `q` up to those powers, once the target is finitely
generated there. -/
theorem exists_finite_generators_of_map {B : CommDGAlgCat.{u} k} (f : A ⟶ B) (a : A.zeroCycles)
    (q : ℤ)
    (hcyc : ∀ {q : ℤ} {x : B.obj.carrier}, x ∈ homogeneousCycles B q →
      ∃ (N : ℕ) (z : A.obj.carrier), z ∈ homogeneousCycles A q ∧
        x * f.hom.toAlgHom (a.1 ^ N) - f.hom.toAlgHom z ∈ homogeneousBoundaries B q)
    (hbd : ∀ {z : A.obj.carrier}, z ∈ homogeneousCycles A q →
      f.hom.toAlgHom z ∈ homogeneousBoundaries B q →
        ∃ N : ℕ, z * (a ^ N).1 ∈ homogeneousBoundaries A q)
    [Module.Finite B.homologyZero (B.homologyModule q)] :
    ∃ t : Finset (A.homologyModule q), ∀ h : A.homologyModule q, ∃ N : ℕ,
      zeroCycleClass A a ^ N • h ∈
        Submodule.span A.homologyZero (t : Set (A.homologyModule q)) := by
  classical
  let μ := homologyModuleMap f q
  let ψ := homologyZeroMap f
  let g := zeroCycleClass A a
  have hpow : ∀ N, g ^ N = zeroCycleClass A (a ^ N) := fun N => (map_pow _ a N).symm
  have hψ : ∀ N, ψ g ^ N = zeroCycleClass B (zeroCyclesMap f (a ^ N)) := fun N =>
    (map_pow ψ g N).symm.trans
      ((congrArg ψ (hpow N)).trans (homologyZeroMap_zeroCycleClass f (a ^ N)))
  have hlift : ∀ y, ∃ (N : ℕ) (h : A.homologyModule q), ψ g ^ N • y = μ h := fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := toHomologyModule_surjective q y
    obtain ⟨N, z, hz, e⟩ := hcyc hx
    refine ⟨N, toHomologyModule A q ⟨z, hz⟩, ?_⟩
    rw [hψ, homologyModuleMap_toHomologyModule]
    exact smul_toHomologyModule_eq (zeroCyclesMap f (a ^ N)) ⟨x, hx⟩ _ e
  have hscalar : ∀ c, ∃ (N : ℕ) (d : A.homologyZero), ψ g ^ N * c = ψ d := fun c => by
    obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
    obtain ⟨N, z, hz, e⟩ := hcyc (show c.1 ∈ homogeneousCycles B 0 from c.2)
    refine ⟨N, zeroCycleClass A ⟨z, hz⟩, ?_⟩
    refine Eq.trans ?_ (homologyZeroMap_zeroCycleClass f ⟨z, hz⟩).symm
    rw [hψ, mul_comm]
    exact zeroCycleClass_mul_eq c (zeroCyclesMap f (a ^ N)) (zeroCyclesMap f ⟨z, hz⟩) e
  exact Submodule.exists_finset_pow_smul_mem_span μ g hlift hscalar
    (exists_pow_smul_eq_zero_of_cycles f a q hbd)

set_option synthInstance.maxHeartbeats 100000 in
/-- If the homology of the localisation at `a` is finitely generated in degree `q`, finitely many
classes of the algebra generate that degree up to powers of the class of `a`. -/
theorem exists_finite_generators (a : A.zeroCycles) (q : ℤ)
    (h : Module.Finite (algebra a).homologyZero ((algebra a).homologyModule q)) :
    ∃ t : Finset (A.homologyModule q), ∀ h : A.homologyModule q, ∃ N : ℕ,
      zeroCycleClass A a ^ N • h ∈ Submodule.span A.homologyZero (t : Set (A.homologyModule q)) :=
  exists_finite_generators_of_map (incl a) a q (exists_cycle_eq a)
    (exists_pow_mul_mem_boundaries a)

end Localisation

variable [IsNoetherianRing k] (G : FreeGenerators A)

include G in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Finite homology.** A semifree algebra over a Noetherian `ℚ`-algebra with `H₀` generated by
finitely many classes and differentials perfect of Tor amplitude `[0, 1]` has finitely generated
homology over `H₀` in every degree. -/
theorem finite_homologyModule_of_isPerfectOfTorAmplitude
    [hft : Algebra.FiniteType k A.zeroHomology]
    (hA : DGModule.IsPerfectOfTorAmplitude (DG.differentials A) 0 1) (q : ℤ) :
    Module.Finite A.homologyZero (A.homologyModule q) := by
  classical
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  choose x hx using fun i =>
    Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) (π (MvPolynomial.X i))
  have hsurj : Function.Surjective (Presentation.classMap x) := by
    rw [show Presentation.classMap x = π from MvPolynomial.algHom_ext fun i => by
      simp [Presentation.classMap, ← hx]
      rfl]
    exact hπ
  let θ : A.zeroHomology →+* A.homologyZero :=
    Ideal.Quotient.lift A.zeroBoundaries (zeroCycleClass A)
      fun c hc => (zeroCycleClass_eq_zero_iff c).2 hc
  let T : Set A.homologyZero := {g | ∃ t : Finset (A.homologyModule q),
    ∀ h, ∃ N : ℕ, g ^ N • h ∈ Submodule.span A.homologyZero (t : Set (A.homologyModule q))}
  have hT : Ideal.span T = ⊤ := by
    by_contra hne
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨a, ha, M, f, φ, -, hφ⟩ :=
      Localisation.exists_koszul_map_near G x hA hsurj (p.comap θ)
    have := Koszul.finite_homologyModule_of_hasAcyclicLinearFibre f
      (Localisation.generators a G) φ hφ q
    exact ha (hle (Ideal.subset_span (Localisation.exists_finite_generators a q this)))
  exact Module.Finite.of_pow_smul_mem_span hT fun g hg => hg

end DerivedGeometry

end
