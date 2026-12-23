/-
The lattice of a coset of loops.
-/
import Canon.ClassicalLanglands.LoopQuotient
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Disc
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.PointLattice

/-!
# Cosets of loops as lattices

For a group with a generating matrix of coefficients, `g L⁺G ↦ g R⟦t⟧ⁿ` embeds the cosets of
loops into admissible lattices, naturally in the algebra `R`.

## Main definitions

* `AlgebraicGeometry.cosetLattice`: the lattice of a coset.

## Main results

* `AlgebraicGeometry.cosetLattice_injective`, `AlgebraicGeometry.cosetLattice_map`: it is
  injective and natural.
-/

noncomputable section

universe u

open WithConv PowerSeries HopfAlgebra

namespace HopfAlgebra

variable {k H K : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K] [Algebra k K]
  {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
include hc hgen

/-- The inverse point is a left inverse. -/
theorem inversePoint_mul (g : H →ₐ[k] K) : toConv (inversePoint g) * toConv g = 1 := by
  apply WithConv.ofConv_injective
  refine AlgHom.ext_of_adjoin_eq_top hgen ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have h := congrFun (congrFun ((pointMatrix_mul hc (inversePoint g) g).trans
    (pointMatrix_inv_mul hc g)) i) j
  exact h.trans (congrFun (congrFun (map_comatrix_convOne hc (R := K)).symm i) j)

/-- The inverse of a point is composition with the antipode. -/
theorem ofConv_val_inv (g : Points k H K) : (g⁻¹).1.ofConv = inversePoint g.1.ofConv := by
  rw [Units.inv_eq_of_mul_eq_one_left (inversePoint_mul hc hgen g.1.ofConv)]

end HopfAlgebra

namespace AlgebraicGeometry

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  {R : Type u} [CommRing R] [Algebra k R]
include hc hgen

/-- Loops give one lattice exactly when they lie in one coset of the arcs. -/
theorem pointLattice_eq_iff_leftRel (g g' : LoopGroup k H R) :
    pointLattice R⟦X⟧ c g.1.ofConv = pointLattice R⟦X⟧ c g'.1.ofConv ↔
      QuotientGroup.leftRel (ArcGroup.toLoopGroup k H R).range g g' := by
  rw [QuotientGroup.leftRel_apply, pointLattice_eq_iff hc hgen, ← ofConv_val_inv hc hgen,
    toConv_ofConv, toConv_ofConv, ← Units.val_mul]
  let i : R⟦X⟧ →ₐ[k] LaurentSeries R := IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective R⟦X⟧ (LaurentSeries R)
  constructor
  · intro h
    let a : H →ₐ[k] R⟦X⟧ := (AlgEquiv.ofInjective i hi).symm.toAlgHom.comp
      ((g⁻¹ * g').1.ofConv.codRestrict i.range h)
    have ha : i.comp a = (g⁻¹ * g').1.ofConv := AlgHom.ext fun x ↦
      congrArg Subtype.val ((AlgEquiv.ofInjective i hi).apply_symm_apply _)
    refine ⟨⟨toConv a, toConv (inversePoint a), ?_, inversePoint_mul hc hgen a⟩, ?_⟩
    · apply WithConv.ofConv_injective
      refine AlgHom.ext_of_adjoin_eq_top hgen ?_
      rintro _ ⟨⟨p, q⟩, rfl⟩
      have h := congrFun (congrFun ((pointMatrix_mul hc a (inversePoint a)).trans
        (pointMatrix_mul_inv hc a)) p) q
      exact h.trans (congrFun (congrFun (map_comatrix_convOne hc (R := R⟦X⟧)).symm p) q)
    · exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x ↦ DFunLike.congr_fun ha x))
  · rintro ⟨a, ha⟩ x
    rw [← ha]
    exact ⟨_, rfl⟩

/-- The lattice `g R⟦t⟧ⁿ` of a coset `g L⁺G` of loops. -/
def cosetLattice : AffineGrassmannian k H R → Submodule R⟦X⟧ (Fin n → LaurentSeries R) :=
  Quotient.lift (fun g : LoopGroup k H R ↦ pointLattice R⟦X⟧ c g.1.ofConv)
    fun g g' h ↦ (pointLattice_eq_iff_leftRel hc hgen g g').mpr h

/-- The lattice of the coset of a loop. -/
theorem cosetLattice_ofLoop (g : LoopGroup k H R) :
    cosetLattice hc hgen (AffineGrassmannian.ofLoop k H R g) =
      pointLattice R⟦X⟧ c g.1.ofConv :=
  rfl

/-- **A coset is determined by its lattice.** -/
theorem cosetLattice_injective :
    Function.Injective (cosetLattice (R := R) hc hgen) := fun a b ↦
  Quotient.inductionOn₂' a b fun g g' h ↦
    Quotient.sound' ((pointLattice_eq_iff_leftRel hc hgen g g').mp h)

/-- The lattice of a coset is a lattice. -/
theorem isFrameLattice_cosetLattice (a : AffineGrassmannian k H R) :
    IsFrameLattice (cosetLattice hc hgen a) :=
  Quotient.inductionOn' a fun _ ↦ isFrameLattice_pointLattice hc _

/-- The lattice of a coset is admissible. -/
theorem isAdmissible_cosetLattice (a : AffineGrassmannian k H R) :
    IsAdmissible k c (cosetLattice hc hgen a) :=
  Quotient.inductionOn' a fun _ ↦ isAdmissible_pointLattice hc _

/-- Every lattice of a point is that of a coset. -/
theorem exists_cosetLattice_eq (g : H →ₐ[k] LaurentSeries R) :
    ∃ a : AffineGrassmannian k H R, cosetLattice hc hgen a = pointLattice R⟦X⟧ c g :=
  ⟨AffineGrassmannian.ofLoop k H R ⟨toConv g, toConv (inversePoint g), by
    apply WithConv.ofConv_injective
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    have h := congrFun (congrFun ((pointMatrix_mul hc g (inversePoint g)).trans
      (pointMatrix_mul_inv hc g)) p) q
    exact h.trans (congrFun (congrFun (map_comatrix_convOne hc (R := LaurentSeries R)).symm p) q),
    inversePoint_mul hc hgen g⟩, rfl⟩

end AlgebraicGeometry

open CategoryTheory in
/-- **Naturality** of the lattice of a coset. -/
theorem AlgebraicGeometry.cosetLattice_map {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (a : AffineGrassmannian k H R) :
    cosetLattice hc hgen ((loopCosetFunctor k H).map φ a) =
      mapLattice (R' : Type u)⟦X⟧ (LaurentSeries.mapCoeffAlgHom φ.hom)
        (cosetLattice hc hgen a) :=
  Quotient.inductionOn' a fun g ↦
    (mapLattice_pointLattice (ψ := LaurentSeries.mapCoeffAlgHom φ.hom) (hc := hc)
      (fun s ↦ LaurentSeries.mapCoeffAlgHom_mem_range φ.hom s) g.1.ofConv).symm

end
