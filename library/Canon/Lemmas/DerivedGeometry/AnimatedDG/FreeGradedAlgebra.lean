import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.Cells.FreeExtension

/-!
# Semifree algebras are free graded commutative algebras

Over a ring that contains the rational numbers a commutative dg algebra is semifree exactly when it
is free as a graded commutative algebra, that is when it has homogeneous elements of nonnegative
degrees whose images under a morphism of graded algebras can be prescribed.

* `DerivedGeometry.isSemifree_iff_exists_existsUnique`: semifree algebras by the universal property.
-/

universe u

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A commutative dg algebra is semifree exactly when it is free as a graded commutative
algebra**: it has homogeneous elements `x i` of nonnegative degrees such that elements `y i` of the
same degrees in any graded commutative algebra are their images under exactly one morphism of
graded algebras.  No differential plays a part. -/
theorem isSemifree_iff_exists_existsUnique (R : CommDGAlgCat.{u} k) : IsSemifree R ↔
    ∃ (ι : Type u) (x : ι → R.obj.carrier) (n : ι → ℕ), (∀ i, x i ∈ R.obj.deg (n i : ℤ)) ∧
      ∀ (S : CommDGAlgCat.{u} k) (y : ι → S.obj.carrier), (∀ i, y i ∈ S.obj.deg (n i : ℤ)) →
        ∃! f : R.obj.carrier →ₐ[k] S.obj.carrier,
          (∀ m, ∀ r ∈ R.obj.deg m, f r ∈ S.obj.deg m) ∧ ∀ i, f (x i) = y i := by
  refine ⟨fun h => ?_, fun ⟨ι, x, n, hx, h⟩ => ?_⟩
  · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree h
    refine ⟨G.Index, G.gen, G.degree, G.gen_mem, fun S y hy =>
      ⟨AlgHom.ofLinearMap (G.extend y) (G.extend_one y) (G.extend_mul hy),
        ⟨fun _ _ hr => G.extend_mem_deg hy hr, G.extend_gen hy⟩, fun f hf => AlgHom.ext fun r => ?_⟩⟩
    induction r using G.induction_on with
    | hone => rw [map_one, map_one]
    | hzero => rw [map_zero, map_zero]
    | hadd r r' e e' => rw [map_add, map_add, e, e']
    | hsmul c r e => rw [map_smul, map_smul, e]
    | hgen i r e => rw [map_mul, map_mul, e, hf.2 i]; exact congrArg (· * _) (G.extend_gen hy i).symm
  · classical
    let := linearOrderOfSTO (WellOrderingRel (α := ι))
    let F := freeExtension (groundAlgebra k) n
    let G : FreeGenerators F :=
      { Index := ι
        order := this
        gen := FreeExtension.gen _ n
        degree := n
        gen_mem := FreeExtension.gen_mem
        basis := (Finsupp.basisSingleOne : Module.Basis (FreeExtension.Exponent n) k _)
        basis_eq := fun e => (congrFun Finsupp.coe_basisSingleOne e).trans
          ((FreeExtension.monomial_coe e (1 : (groundAlgebra k).obj.carrier)).symm.trans
            (FreeExtension.orderedMonomial_gen e.1).symm) }
    let g : F.obj.carrier →ₐ[k] R.obj.carrier :=
      AlgHom.ofLinearMap (G.extend x) (G.extend_one x) (G.extend_mul hx)
    obtain ⟨f, ⟨hf, hfx⟩, -⟩ := h F G.gen G.gen_mem
    have hgx (i : ι) : g (G.gen i) = x i := G.extend_gen hx i
    have hgf : g.comp f = .id k _ := (h R x hx).unique
      ⟨fun m r hr => G.extend_mem_deg hx (hf m r hr), fun i => (congrArg g (hfx i)).trans (hgx i)⟩
      ⟨fun _ _ hr => hr, fun _ => rfl⟩
    have hfg : f.comp g = .id k _ := AlgHom.ext fun r => by
      induction r using G.induction_on with
      | hone => rw [map_one, map_one]
      | hzero => rw [map_zero, map_zero]
      | hadd r r' e e' => rw [map_add, map_add, e, e']
      | hsmul c r e => rw [map_smul, map_smul, e]
      | hgen i r e => rw [map_mul, map_mul, e, AlgHom.comp_apply, hgx, hfx]; rfl
    refine ⟨ι, this, x, n, hx, fun i hi => mul_self_eq_zero_of_odd hi (hx i),
      G.basis.map (AlgEquiv.ofAlgHom g f hgf hfg).toLinearEquiv, fun e => ?_⟩
    exact (congrArg g (G.basis_eq e)).trans (G.extend_orderedMonomial hx e.1)

end DerivedGeometry
