import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Admissible
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lattice
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.MatrixModel

/-!
# Trivialised torsors as lattices

For an affine group with a normalised integral and a comatrix that generates its functions,
isomorphism classes of torsors on `Spec S` trivialised on `Spec K` are admissible lattices in
`Kⁿ`, naturally in `S → K`.

## Main definitions

* `HopfAlgebra.MatrixModel.classLattice`: the lattice of a trivialised torsor.

## Main results

* `HopfAlgebra.IsTorsorOrder.latticeOf_adjoin`: the lattice of the image of an order is the image
  of its lattice.
* `HopfAlgebra.MatrixModel.existsUnique_classLattice_eq`: every admissible lattice occurs once.
* `HopfAlgebra.MatrixModel.classLattice_pullback`: naturality.
-/

noncomputable section

universe u

open TensorProduct Matrix RightComodule

namespace HopfAlgebra

section Map

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {K : Type*} [CommRing K]
  [Algebra k K] {S : Type*} [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K]
  {n : ℕ} {c : Fin n → Fin n → H}
  {K' : Type*} [CommRing K'] [Algebra k K'] {S' : Type*} [CommRing S'] [Algebra k S']
  [Algebra S' K'] [IsScalarTower k S' K'] (ψ : K →ₐ[k] K')
  (hψ : ∀ s : S, ψ (algebraMap S K s) ∈ (algebraMap S' K').range)
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (hc : FDComod.IsComatrix (k := k) c)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
include hψ hμ hc hgen

/-- **The lattice of the image of a torsor order is the image of its lattice.** -/
theorem IsTorsorOrder.latticeOf_adjoin {T : Subalgebra S (K ⊗[k] H)} (hT : IsTorsorOrder T) :
    latticeOf k c (Algebra.adjoin S'
      (Algebra.TensorProduct.map ψ (AlgHom.id k H) '' (T : Set (K ⊗[k] H)))) =
      mapLattice S' ψ (latticeOf k c T) := by
  have hTc := hT.coordAlgebra_latticeOf hμ hc hgen
  have hadm : IsAdmissible k c (latticeOf k c T) := fun x hx ↦ hT.mem_range x (hTc ▸ hx)
  obtain ⟨m, v, φ, hv, hφ, hres⟩ := (hT.isFrameLattice hμ hc).1
  have hΛ' : IsAdmissible k c (mapLattice S' ψ (latticeOf k c T)) :=
    IsAdmissible.map hv hφ hres hμ hc hψ hadm
  set F := Algebra.TensorProduct.map ψ (AlgHom.id k H) with hF
  have hv' : ∀ a, ψ ∘ v a ∈ mapLattice S' ψ (latticeOf k c T) := fun a ↦
    comp_mem_mapLattice ψ (hv a)
  have hφ' : ∀ a, ψ ∘ φ a ∈ dualFrame S' (mapLattice S' ψ (latticeOf k c T)) := fun a ↦
    comp_mem_dualFrame hψ (hφ a)
  have hgens : Set.range (frameCoords k c (fun a ↦ ψ ∘ v a) fun a ↦ ψ ∘ φ a) =
      F '' Set.range (frameCoords k c v φ) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun p ↦ frameCoords_comp (ψ := ψ) p)
  have hsrc : (T : Set (K ⊗[k] H)) = Algebra.adjoin S (Set.range (frameCoords k c v φ)) := by
    rw [← coordAlgebra_eq_adjoin hv hφ hres, hTc]
  have heq : Algebra.adjoin S' (F '' (T : Set (K ⊗[k] H))) =
      coordAlgebra k c (mapLattice S' ψ (latticeOf k c T)) := by
    rw [coordAlgebra_eq_adjoin hv' hφ' (sum_vecMulVec_comp (ψ := ψ) hres), hgens, hsrc]
    refine le_antisymm (Algebra.adjoin_le ?_)
      (Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin))
    rintro _ ⟨t, ht, rfl⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap s =>
      obtain ⟨s', hs'⟩ := hψ s
      rw [Algebra.TensorProduct.algebraMap_apply, hF, Algebra.TensorProduct.map_tmul, map_one,
        ← hs', ← Algebra.TensorProduct.algebraMap_apply]
      exact Subalgebra.algebraMap_mem _ s'
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  rw [heq, latticeOf_coordAlgebra hc
    (isFrameLattice_mapLattice hψ (hT.isFrameLattice hμ hc).1) hΛ']

end Map

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

namespace MatrixModel

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.TrivialisedTorsor

variable {k H} [Algebra.FinitePresentation k H] (M : MatrixModel k H)
  {S : Type u} [CommRing S] [Algebra k S] {K : Type u} [CommRing K] [Algebra k K] [Algebra S K]
  [IsScalarTower k S K] [FaithfulSMul S K]

/-- The lattice of a class of trivialised torsors. -/
def classLattice (cls : Class ((Spec (.of H)).asOver (Spec (.of k)))
    (algHomEquivSpec (IsScalarTower.toAlgHom k S K))) : Submodule S (Fin M.n → K) :=
  latticeOf k M.c (Class.orderEquiv M.isIntegral cls).1

/-- The lattice of a class is a lattice. -/
theorem isFrameLattice_classLattice (cls : Class ((Spec (.of H)).asOver (Spec (.of k)))
    (algHomEquivSpec (IsScalarTower.toAlgHom k S K))) : IsFrameLattice (M.classLattice cls) :=
  ((Class.orderEquiv M.isIntegral cls).2.isFrameLattice M.isIntegral M.isComatrix).1

/-- The lattice of a class is admissible. -/
theorem isAdmissible_classLattice (cls : Class ((Spec (.of H)).asOver (Spec (.of k)))
    (algHomEquivSpec (IsScalarTower.toAlgHom k S K))) :
    IsAdmissible k M.c (M.classLattice cls) := fun x hx ↦ by
  have hT := (Class.orderEquiv M.isIntegral cls).2
  exact hT.mem_range x
    ((hT.coordAlgebra_latticeOf M.isIntegral M.isComatrix M.adjoin_eq_top) ▸ hx)

/-- **Every admissible lattice is the lattice of exactly one class.** -/
theorem existsUnique_classLattice_eq {Λ : Submodule S (Fin M.n → K)} (hΛ : IsFrameLattice Λ)
    (hadm : IsAdmissible k M.c Λ) :
    ∃! cls : Class ((Spec (.of H)).asOver (Spec (.of k)))
      (algHomEquivSpec (IsScalarTower.toAlgHom k S K)), M.classLattice cls = Λ := by
  let e := Class.orderEquiv (S := S) (K := K) M.isIntegral
  refine ⟨e.symm ⟨_, isTorsorOrder_coordAlgebra M.isComatrix M.adjoin_eq_top hΛ hadm⟩, ?_,
    fun cls h ↦ ?_⟩
  · simp only [classLattice, e, Equiv.apply_symm_apply]
    exact latticeOf_coordAlgebra M.isComatrix hΛ hadm
  · rw [Equiv.eq_symm_apply]
    refine Subtype.ext ?_
    have := (e cls).2.coordAlgebra_latticeOf M.isIntegral M.isComatrix M.adjoin_eq_top
    exact this.symm.trans (congrArg (coordAlgebra k M.c) h)

variable {S' K' : Type u} [CommRing S'] [Algebra k S'] [CommRing K'] [Algebra k K'] [Algebra S' K']
  [IsScalarTower k S' K'] [FaithfulSMul S' K'] (φ : S →ₐ[k] S') (ψ : K →ₐ[k] K')
  (w : algHomEquivSpec ψ ≫ algHomEquivSpec (IsScalarTower.toAlgHom k S K) =
    algHomEquivSpec (IsScalarTower.toAlgHom k S' K') ≫ algHomEquivSpec φ)

/-- **Naturality**: the lattice of an inverse image is the image of the lattice. -/
theorem classLattice_pullback (cls : Class ((Spec (.of H)).asOver (Spec (.of k)))
    (algHomEquivSpec (IsScalarTower.toAlgHom k S K))) :
    M.classLattice (cls.pullback (algHomEquivSpec φ) (algHomEquivSpec ψ) w) =
      mapLattice S' ψ (M.classLattice cls) := by
  rw [classLattice, Class.orderEquiv_pullback]
  refine (Class.orderEquiv M.isIntegral cls).2.latticeOf_adjoin ψ (fun s ↦ ⟨φ s, ?_⟩)
    M.isIntegral M.isComatrix M.adjoin_eq_top
  rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp] at w
  exact (DFunLike.congr_fun (algHomEquivSpec.injective w) s).symm

end MatrixModel

end HopfAlgebra
