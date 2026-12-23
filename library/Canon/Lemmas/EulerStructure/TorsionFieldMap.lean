/-
The torsion of an Euler structure under a homomorphism of fields.
-/
import Canon.Lemmas.CWComplex.TorsionComp
import Canon.Lemmas.EulerStructure.TorsionUnique
import Canon.Lemmas.Torsion.SemilinearMap

/-!
# Naturality of the torsion of an Euler structure in the field

A homomorphism of fields `σ : F → F'` carries a value of `τ^φ(X, e, ω)` to a value of
`τ^{σ ∘ φ}(X, e, ω)`.  The fields may lie in different universes, so the torsions for the fields
that are residue fields of a group ring can be compared with torsions in the complex numbers.

* `ExtendScalars.exists_semilinearMap`: the map `F ⊗_φ M → F' ⊗_{σ ∘ φ} M`.
* `Topology.CWComplex.IsEulerTorsion.map`, `Topology.CWComplex.IsEulerTorsion.map_iff`:
  the naturality.
-/

open CategoryTheory AlgebraicTopology

universe u v v' w

namespace ExtendScalars

/-- A homomorphism `σ : F → F'` gives semilinear maps `F ⊗_φ M → F' ⊗_{σ ∘ φ} M` sending
`1 ⊗ m` to `1 ⊗ m`, which commute with the maps induced by linear maps `M → M'`. -/
theorem exists_semilinearMap {S : Type w} [Ring S] {F : Type v} [Ring F] {F' : Type v'} [Ring F']
    (φ : S →+* F) (σ : F →+* F') (M : Type u) [AddCommGroup M] [Module S M] :
    ∃ g : ExtendScalars φ M →ₛₗ[σ] ExtendScalars (σ.comp φ) M,
      ∀ m, g (mk φ m) = mk (σ.comp φ) m := by
  let _ : Module F (ExtendScalars (σ.comp φ) M) := Module.compHom _ σ
  have hf : ∀ (s : S) (m : M),
      mk (σ.comp φ) (s • m) = φ s • (mk (σ.comp φ) m : ExtendScalars (σ.comp φ) M) :=
    fun s m => mk_smul (σ.comp φ) s m
  exact ⟨{ toFun := lift φ (mk (σ.comp φ)) hf
           map_add' := (lift φ (mk (σ.comp φ)) hf).map_add
           map_smul' := (lift φ (mk (σ.comp φ)) hf).map_smul }, lift_mk φ _ hf⟩

end ExtendScalars

namespace Topology.CWComplex.IsEulerTorsion

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F] {F' : Type v'} [Field F']
  {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
  {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}

/-- **The torsion is natural in the field**: a homomorphism of fields `σ` carries a value of
`τ^φ(X, e, ω)` to a value of `τ^{σ ∘ φ}(X, e, ω)`. -/
theorem map (h : IsEulerTorsion φ e ω t) (σ : F →+* F') :
    IsEulerTorsion (σ.comp φ) e ω (σ t) := by
  obtain ⟨E, _, _, p, hp, f, N, ord, ε, cR, k, hR, hS, m, t₀, hfam, ⟨c, hc, rfl⟩, hcR, hrep, hω,
    hm, rfl⟩ := h
  have := hp.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨d, hd⟩ := RelCWComplex.exists_basis_extendScalars_of_commRing hp.1.toMultiplicative
    (σ.comp φ) f ε ord
  choose g hg using fun n => ExtendScalars.exists_semilinearMap φ σ
    ((coveringCellularChainComplex hp.1.toMultiplicative).X n)
  have hcomm : ∀ i x,
      g i (((twistedCellularChainComplex hp.1.toMultiplicative φ).d (i + 1) i).hom x) =
      ((twistedCellularChainComplex hp.1.toMultiplicative (σ.comp φ)).d (i + 1) i).hom
        (g (i + 1) x) := by
    intro i x
    show g i (ExtendScalars.map φ ((coveringCellularChainComplex hp.1.toMultiplicative).d
      (i + 1) i).hom x) = ExtendScalars.map (σ.comp φ)
        ((coveringCellularChainComplex hp.1.toMultiplicative).d (i + 1) i).hom (g (i + 1) x)
    induction x using ExtendScalars.induction_on φ with
    | h0 => simp
    | hmk a y => simp [map_smulₛₗ, hg]
    | hadd x y hx hy => simp [hx, hy]
  have hbasis : ∀ i j, g i (c i j) = d i j := fun i j =>
    ((congrArg (g i) (hc i j)).trans (hg i _)).trans (hd i j).symm
  have htor := Torsion.acyclicTorsion_semilinear c d g hbasis hcomm m fun i hi => by
    by_contra hne
    exact (not_le.2 hi) (Finset.mem_Iic.1 (hm i hne))
  refine ⟨E, inferInstance, inferInstance, p, hp, f, N, ord, ε, cR, k, hR, hS, m,
    σ (Torsion.acyclicTorsion _ c), hfam, ⟨d, hd, htor.symm⟩, hcR, hrep, hω, hm, ?_⟩
  rw [map_mul]
  congr 1
  cases SignType.sign (Torsion.signRefinedTorsion m _ cR hR) <;> simp

/-- For a connected complex, `t` is the value of `τ^φ(X, e, ω)` exactly when `σ t` is the value
of `τ^{σ ∘ φ}(X, e, ω)`. -/
theorem map_iff [ConnectedSpace X] (σ : F →+* F') :
    IsEulerTorsion (σ.comp φ) e ω (σ t) ↔ IsEulerTorsion φ e ω t := by
  refine ⟨fun h => ?_, fun h => h.map σ⟩
  obtain ⟨t', ht', -⟩ := existsUnique φ e ω
  rwa [σ.injective (h.unique (ht'.map σ))]

end Topology.CWComplex.IsEulerTorsion
