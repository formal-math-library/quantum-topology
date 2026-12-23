import Canon.AlgebraicTopology.CellularHomology.Basic
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.ZMod.QuotientRing

universe u

namespace RelativeHomologyDoubling

open CategoryTheory Limits

/-- In each degree `n`, the relative chains of a chain map `i : K ⟶ L` form the quotient module
`L_n / i(K_n)`. This holds for every chain map and every commutative ring `R`.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).
Catalogue: ht-def-relative-homology-2. -/
noncomputable def relativeChainsXIso {R : Type u} [CommRing R]
    {K L : ChainComplex (ModuleCat.{u} R) ℤ} (i : K ⟶ L) (n : ℤ) :
    (ChainComplex.relativeChains i).X n ≅
      ModuleCat.of R (L.X n ⧸ LinearMap.range (i.f n).hom) :=
  PreservesCokernel.iso (HomologicalComplex.eval _ _ n) i ≪≫
    ModuleCat.cokernelIsoRangeQuotient (i.f n)

/-- Under the degreewise identification above, the projection `L ⟶ C_*(L, K)` is, in degree
`n`, the quotient map `L_n → L_n / i(K_n)`. So the relative chains are the quotient of the
print, degree by degree, and not some other module of the same size.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).
Catalogue: ht-def-relative-homology-2. -/
theorem relativeChainsXIso_π {R : Type u} [CommRing R]
    {K L : ChainComplex (ModuleCat.{u} R) ℤ} (i : K ⟶ L) (n : ℤ) :
    (cokernel.π i).f n ≫ (relativeChainsXIso i n).hom =
      ModuleCat.ofHom (LinearMap.range (i.f n).hom).mkQ :=
  (PreservesCokernel.π_iso_hom_assoc (HomologicalComplex.eval _ _ n) i
    (ModuleCat.cokernelIsoRangeQuotient (i.f n)).hom).trans
      (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (i.f n))

/-- The complex `ℤ[n]`: the group `ℤ` in degree `n` and zero elsewhere. For `n ≥ 1` it is the
reduced cellular chain complex of `Sⁿ` (one base vertex, one `n`-cell); for `n = 0` it is the
cellular chain complex of a point.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).

Catalogue: ht-def-relative-homology-2. -/
noncomputable def lineChains (n : ℤ) : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) n).obj (ModuleCat.of ℤ ℤ)

/-- The doubling map `ℤ[n] ⟶ ℤ[n]`, multiplication by `2` in degree `n`:
for `n ≥ 1`, the chain map induced on `ℤ[n]` by a map `Sⁿ → Sⁿ` of degree `2`.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).

Catalogue: ht-def-relative-homology-2. -/
noncomputable def doubling (n : ℤ) : lineChains n ⟶ lineChains n :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) n).map
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ 2))

/-- The doubling map is a monomorphism of chain complexes: it is injective in every degree,
as the inclusion of the chains of a subcomplex is.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).

Catalogue: ht-def-relative-homology-2. -/
theorem mono_doubling (n : ℤ) : Mono (doubling n) := by
  refine HomologicalComplex.mono_of_mono_f _ fun k ↦ ?_
  by_cases hk : k = n
  · subst hk
    rw [doubling, HomologicalComplex.single_map_f_self]
    have : Mono (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ 2)) := by
      rw [ModuleCat.mono_iff_injective]
      intro a b h
      simpa using h
    exact @mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom _)) _
      (@mono_comp _ _ _ _ _ _ this _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_inv _)))
  · exact ⟨fun _ _ _ ↦ (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) n
      (ModuleCat.of ℤ ℤ) k hk).eq_of_tgt _ _⟩

/-- The quotient `ℤ / 2ℤ`, taken as the quotient of `ℤ` by the image of multiplication by `2`,
is `ℤ/2` as an abelian group.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).

Catalogue: ht-def-relative-homology-2. -/
noncomputable def quotientDoublingEquiv :
    (ℤ ⧸ LinearMap.range (LinearMap.toSpanSingleton ℤ ℤ 2)) ≃ₗ[ℤ] ZMod 2 :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.span_singleton_eq_range ℤ ℤ 2).symm).trans
    (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv

/-- The relative homology of the doubling map in degree `n` is `ℤ/2`:
`H_n(ℤ[n] / 2ℤ[n]) ≅ ℤ/2`. For `n = 1` this is `H̃₁` of the cofibre of `z ↦ z²` on the circle,
the real projective plane, whose first homology is `ℤ/2`.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).
Catalogue: ht-def-relative-homology-2. -/
noncomputable def relativeHomologyDoublingIso (n : ℤ) :
    (ChainComplex.relativeChains (doubling n)).homology n ≅ ModuleCat.of ℤ (ZMod 2) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (PreservesCokernel.iso (HomologicalComplex.single _ _ n) _).symm ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ _ _ ≪≫
    ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ 2)) ≪≫
    quotientDoublingEquiv.toModuleIso

/-- The relative homology of the doubling map in degree `n` is not zero. This fails for the
readings `H(L, K) := 0`, `H(L, K) := H(ker i)` (here `ker i = 0`), and
`H(L, K) := if i = 0 then H(L) else 0`.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).
Catalogue: ht-def-relative-homology-2. -/
theorem not_isZero_relativeHomology_doubling (n : ℤ) :
    ¬ IsZero ((ChainComplex.relativeChains (doubling n)).homology n) := fun h ↦ by
  have := h.of_iso (relativeHomologyDoublingIso n).symm
  rw [ModuleCat.isZero_iff_subsingleton] at this
  exact not_subsingleton (ZMod 2) this

/-- The absolute homology of `ℤ[n]` in degree `n` is `ℤ`.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).

Catalogue: ht-def-relative-homology-2. -/
noncomputable def homologyLineChainsIso (n : ℤ) :
    (lineChains n).homology n ≅ ModuleCat.of ℤ ℤ :=
  HomologicalComplex.singleObjHomologySelfIso _ _ _

/-- The relative homology of the doubling map in degree `n` (the finite group `ℤ/2`) is not
isomorphic to the absolute homology of `ℤ[n]` there (the infinite group `ℤ`). Since source and
target of the doubling map are both `ℤ[n]`, this fails for the readings `H(L, K) := H(L)` and
`H(L, K) := H(K)`.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).
Catalogue: ht-def-relative-homology-2. -/
theorem isEmpty_relativeHomology_doubling_iso (n : ℤ) :
    IsEmpty ((ChainComplex.relativeChains (doubling n)).homology n ≅
      (lineChains n).homology n) := by
  refine ⟨fun e ↦ ?_⟩
  have f : ZMod 2 ≃ ℤ :=
    (((relativeHomologyDoublingIso n).symm ≪≫ e ≪≫
      homologyLineChainsIso n).toLinearEquiv).toEquiv
  have : Finite ℤ := Finite.of_equiv _ f
  exact not_finite ℤ

/-- Multiplication by `2` on `ℚ`, an isomorphism of `ℚ`-modules.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).

Catalogue: ht-def-relative-homology-2. -/
noncomputable def ratDoublingIso : ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ ℚ :=
  (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).toModuleIso

/-- The doubling map on `ℚ[n]`, the complex `ℚ` in degree `n` and zero elsewhere, over the
ring `ℚ` in place of `ℤ`.
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).

Catalogue: ht-def-relative-homology-2. -/
noncomputable def ratDoubling (n : ℤ) :
    (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) n).obj
        (ModuleCat.of ℚ ℚ) ⟶
      (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) n).obj
        (ModuleCat.of ℚ ℚ) :=
  (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) n).map ratDoublingIso.hom

/-- Over `ℚ` the doubling map is invertible, so its relative homology vanishes in every degree,
while over `ℤ` it is `ℤ/2` in degree `n`: the value of the standing definition depends on the
ring `R`, which it leaves free (the print works over `ℤ`).
See more: May, A Concise Course in Algebraic Topology, §3, prose (pp. 100-101; pdf p. 108-109).
Catalogue: ht-def-relative-homology-2. -/
theorem isZero_relativeHomology_ratDoubling (n k : ℤ) :
    IsZero ((ChainComplex.relativeChains (ratDoubling n)).homology k) := by
  have : IsIso (ratDoubling n) := by
    unfold ratDoubling
    infer_instance
  exact (HomologicalComplex.homologyFunctor _ _ k).map_isZero (isZero_cokernel_of_epi _)

end RelativeHomologyDoubling
