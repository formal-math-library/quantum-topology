/-
The twisted cellular chain complex of a contractible covering.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.CoveringCokernel
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.Algebra.Module.Projective

/-!
# Coverings with contractible total space

Let `p : E → X` be a covering of a finite CW complex with a commutative group `G` and `E`
contractible.  The cellular chain complex of `E` is then a complex of free `ℤ[G]`-modules with
homology `ℤ` in degree `0`, on which `G` acts trivially, and none above.  So for `g` in `G` the
multiplication by `g - 1` is null-homotopic, and after extension of scalars along a homomorphism
`ψ : ℤ[G] → Λ` with `ψ(g) - 1` invertible every cycle is a boundary.

## Main results

* `Topology.CWComplex.exists_contraction`: a null-homotopy of a chain endomorphism of a complex
  of projective modules.
* `Topology.CWComplex.exists_d_eq_of_contractibleSpace`: the covering complex is exact in
  positive degrees.
* `Topology.CWComplex.subsingleton_homology_extendScalars_of_contractibleSpace`: the extended
  complex has no homology.
-/

open CategoryTheory AlgebraicTopology Set

universe u v w

namespace Topology.CWComplex

/-- On a complex of projective modules, exact in positive degrees, a chain endomorphism that
carries degree `0` into the boundaries is null-homotopic. -/
theorem exists_contraction {S : Type w} [Ring S] {C : ChainComplex (ModuleCat.{v} S) ℕ}
    [∀ n, Module.Projective S (C.X n)]
    (hex : ∀ n, ∀ z : C.X (n + 1), (C.d (n + 1) n).hom z = 0 →
      ∃ w, (C.d (n + 2) (n + 1)).hom w = z)
    (A : ∀ n, C.X n →ₗ[S] C.X n)
    (hA : ∀ n y, (C.d (n + 1) n).hom (A (n + 1) y) = A n ((C.d (n + 1) n).hom y))
    (ha : ∀ y : C.X 0, ∃ w, (C.d 1 0).hom w = A 0 y) :
    ∃ s : ∀ n, C.X n →ₗ[S] C.X (n + 1),
      (∀ y, (C.d 1 0).hom (s 0 y) = A 0 y) ∧
      ∀ n y, (C.d (n + 2) (n + 1)).hom (s (n + 1) y) + s n ((C.d (n + 1) n).hom y) =
        A (n + 1) y := by
  classical
  -- the first map
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : C.X 0 →ₗ[S] C.X 1, ∀ y, (C.d 1 0).hom (s₀ y) = A 0 y := by
    obtain ⟨f, hf⟩ := Module.projective_lifting_property (C.d 1 0).hom.rangeRestrict
      ((A 0).codRestrict (LinearMap.range (C.d 1 0).hom) fun y => ha y)
      (C.d 1 0).hom.surjective_rangeRestrict
    exact ⟨f, fun y => congrArg Subtype.val (LinearMap.congr_fun hf y)⟩
  have hdd : ∀ n y, (C.d (n + 1) n).hom ((C.d (n + 2) (n + 1)).hom y) = 0 := fun n y => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.d_comp_d]
    rfl
  -- the following maps, each given by the previous one
  have step : ∀ n (s : C.X n →ₗ[S] C.X (n + 1)),
      (∀ y : C.X (n + 1), (C.d (n + 1) n).hom (s ((C.d (n + 1) n).hom y)) =
        A n ((C.d (n + 1) n).hom y)) →
      ∃ s' : C.X (n + 1) →ₗ[S] C.X (n + 2),
        ∀ y, (C.d (n + 2) (n + 1)).hom (s' y) + s ((C.d (n + 1) n).hom y) = A (n + 1) y := by
    intro n s hs
    obtain ⟨f, hf⟩ := Module.projective_lifting_property
      (C.d (n + 2) (n + 1)).hom.rangeRestrict
      ((A (n + 1) - s.comp (C.d (n + 1) n).hom).codRestrict
        (LinearMap.range (C.d (n + 2) (n + 1)).hom) fun y => hex n _ (by
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hs, hA, sub_self]))
      (C.d (n + 2) (n + 1)).hom.surjective_rangeRestrict
    refine ⟨f, fun y => ?_⟩
    have h : (C.d (n + 2) (n + 1)).hom (f y) = A (n + 1) y - s ((C.d (n + 1) n).hom y) :=
      congrArg Subtype.val (LinearMap.congr_fun hf y)
    rw [h, sub_add_cancel]
  let next : ∀ n, (C.X n →ₗ[S] C.X (n + 1)) → (C.X (n + 1) →ₗ[S] C.X (n + 2)) := fun n s =>
    if h : ∃ s', ∀ y,
      (C.d (n + 2) (n + 1)).hom (s' y) + s ((C.d (n + 1) n).hom y) = A (n + 1) y
    then h.choose else 0
  let s : ∀ n, C.X n →ₗ[S] C.X (n + 1) := fun n =>
    Nat.rec (motive := fun n => C.X n →ₗ[S] C.X (n + 1)) s₀ next n
  refine ⟨s, hs₀, fun n => ?_⟩
  have hn : ∀ y : C.X (n + 1), (C.d (n + 1) n).hom (s n ((C.d (n + 1) n).hom y)) =
      A n ((C.d (n + 1) n).hom y) := by
    induction n with
    | zero => exact fun y => hs₀ _
    | succ k ih =>
      intro y
      have h := step k (s k) ih
      have e : s (k + 1) = h.choose := dif_pos h
      have h' := h.choose_spec ((C.d (k + 2) (k + 1)).hom y)
      rw [hdd, map_zero, add_zero, ← e] at h'
      exact h'
  have h := step n (s n) hn
  have e : s (n + 1) = h.choose := dif_pos h
  rw [e]
  exact h.choose_spec

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [Finite (univ : Set X)] {p : C(E, X)} {G : Type u} [CommGroup G]
  [MulAction G E]

/-- **The covering complex of a contractible covering is exact in positive degrees.** -/
theorem exists_d_eq_of_contractibleSpace [ContractibleSpace E] (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (n : ℕ) (z : (coveringCellularChainComplex hp).X (n + 1))
    (hz : ((coveringCellularChainComplex hp).d (n + 1) n).hom z = 0) :
    ∃ w, ((coveringCellularChainComplex hp).d (n + 2) (n + 1)).hom w = z := by
  have := hp.toContinuousConstSMul
  have hd : ∀ m x, ((coveringCellularChainComplex hp).d (m + 1) m).hom x =
      ((RelCWComplex.cellularChainComplexB ℤ p (univ : Set X)).d (m + 1) m).hom x := fun m x => by
    rw [RelCWComplex.cellularChainComplex_dB]
    exact RelCWComplex.equivariantCellularComplex_d_hom_apply ℤ (univ : Set X) G
      (fun g _ => hp.map_smul g) m x
  let z' : (RelCWComplex.cellularChainComplexB ℤ p (univ : Set X)).X (n + 1) := z
  have hc : IsCycle ℤ (RelCWComplex.cellularChainComplexB ℤ p (univ : Set X)) (n + 1) z' :=
    (isCycle_succ_iff (K := RelCWComplex.cellularChainComplexB ℤ p (univ : Set X)) ℤ n z').2
      ((hd n z).symm.trans hz)
  obtain ⟨e, -⟩ := RelCWComplex.exists_linearEquiv_isCellularRepresentative ℤ hp f (n + 1)
  have : Subsingleton ((singularChainComplexB ℤ E).homology (n + 1)) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{u} ℤ))
      n.succ_ne_zero E
  have h0 : cycleClass ℤ (RelCWComplex.cellularChainComplexB ℤ p (univ : Set X)) (n + 1) z' = 0 :=
    e.injective (Subsingleton.elim _ _)
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ℤ (n + 1) z' hc).1 h0
  exact ⟨w, (hd (n + 1) w).trans hw⟩

/-- **Extension of scalars of a contractible covering.**  If `ψ(g) - 1` is invertible for some
element `g` of the group, the complex `Λ ⊗_ψ C_*(E)` has no homology. -/
theorem subsingleton_homology_extendScalars_of_contractibleSpace [ContractibleSpace E]
    (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p) {Λ : Type v} [CommRing Λ]
    (ψ : MonoidAlgebra ℤ G →+* Λ) (g : G) (hg : IsUnit (ψ (MonoidAlgebra.of ℤ G g) - 1)) (n : ℕ) :
    Subsingleton ((ExtendScalars.complex ψ (coveringCellularChainComplex hp)).homology n) := by
  have := hp.toContinuousConstSMul
  have hproj : ∀ n, Module.Projective (MonoidAlgebra ℤ G)
      ((coveringCellularChainComplex hp).X n) := fun n => by
    obtain ⟨b, -⟩ := RelCWComplex.exists_basis_equivariantCellularComplex ℤ hp f n
    exact Module.Projective.of_basis b
  set a : MonoidAlgebra ℤ G := MonoidAlgebra.of ℤ G g - 1 with ha
  have hcomm : ∀ r : MonoidAlgebra ℤ G, a * r = r * a := fun r => mul_comm a r
  let A : ∀ n, (coveringCellularChainComplex hp).X n →ₗ[MonoidAlgebra ℤ G]
      (coveringCellularChainComplex hp).X n := fun n =>
    { toFun := fun y => a • y
      map_add' := fun x y => smul_add a x y
      map_smul' := fun r y => by rw [RingHom.id_apply, ← mul_smul, hcomm, mul_smul] }
  obtain ⟨s, hs0, hs⟩ := exists_contraction (C := coveringCellularChainComplex hp)
    (exists_d_eq_of_contractibleSpace hp f) A
    (fun n y => LinearMap.map_smul ((coveringCellularChainComplex hp).d (n + 1) n).hom a y)
    (fun y => exists_d_eq_of_sub_one_smul hp f g y)
  have hu : IsUnit (ψ a) := by rwa [ha, map_sub, map_one]
  have hsmap : ∀ i (f₁ : (coveringCellularChainComplex hp).X i →ₗ[MonoidAlgebra ℤ G]
      (coveringCellularChainComplex hp).X i), (∀ y, f₁ y = a • y) →
      ExtendScalars.map ψ f₁ = ψ a • LinearMap.id := fun i f₁ hf₁ =>
    ExtendScalars.hom_ext ψ fun m => by
      rw [ExtendScalars.map_mk, hf₁, ExtendScalars.mk_smul]
      rfl
  obtain ⟨u, hu'⟩ := hu
  -- cycles are boundaries
  have hzero : ∀ z : ExtendScalars ψ ((coveringCellularChainComplex hp).X 0),
      ∃ w, ExtendScalars.map ψ ((coveringCellularChainComplex hp).d 1 0).hom w = z := fun z => by
    have h1 := LinearMap.congr_fun ((ExtendScalars.map_comp ψ _ (s 0)).symm.trans
      (hsmap 0 (((coveringCellularChainComplex hp).d 1 0).hom.comp (s 0)) hs0)) z
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
    exact ⟨(↑u⁻¹ : Λ) • ExtendScalars.map ψ (s 0) z, by
      rw [map_smul, h1, ← hu', ← mul_smul, Units.inv_mul, one_smul]⟩
  have hsucc : ∀ k (z : ExtendScalars ψ ((coveringCellularChainComplex hp).X (k + 1))),
      ExtendScalars.map ψ ((coveringCellularChainComplex hp).d (k + 1) k).hom z = 0 →
      ∃ w, ExtendScalars.map ψ ((coveringCellularChainComplex hp).d (k + 2) (k + 1)).hom w = z :=
    fun k z hz => by
    have h1 := LinearMap.congr_fun (hsmap (k + 1)
      (((coveringCellularChainComplex hp).d (k + 2) (k + 1)).hom.comp (s (k + 1)) +
        (s k).comp ((coveringCellularChainComplex hp).d (k + 1) k).hom) fun y => hs k y) z
    rw [ExtendScalars.map_add, LinearMap.add_apply, ExtendScalars.map_comp,
      ExtendScalars.map_comp, LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero, add_zero,
      LinearMap.smul_apply, LinearMap.id_apply] at h1
    exact ⟨(↑u⁻¹ : Λ) • ExtendScalars.map ψ (s (k + 1)) z, by
      rw [map_smul, h1, ← hu', ← mul_smul, Units.inv_mul, one_smul]⟩
  set D := ExtendScalars.complex ψ (coveringCellularChainComplex hp) with hD
  have key : ∀ i (z : D.X i), (∀ j, (D.d i j).hom z = 0) → ∃ w, (D.d (i + 1) i).hom w = z
    | 0, z, _ => hzero z
    | k + 1, z, hz => hsucc k z (hz k)
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : D.homology n, x = 0 by rw [h x, h y]
  intro x
  obtain ⟨c, rfl⟩ := Torsion.homologyπ_surjective D n x
  obtain ⟨w, hw⟩ := key n _ (fun j => Torsion.d_iCycles_apply D n j c)
  exact (Torsion.homologyπ_eq_zero_iff D n c).2 ⟨w, hw⟩

end Topology.CWComplex
