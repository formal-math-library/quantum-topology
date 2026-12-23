import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The formal disc `Spec k⟦T⟧`

The coordinate vanishes to order one at the closed point, whose residue degree over a subfield
`k₀` of `k` is `[k : k₀]`; the other point has codimension zero.
-/

noncomputable section

open CategoryTheory Opposite Order

universe u

namespace AlgebraicGeometry.PowerSeriesSpec

open PowerSeries

variable (k : Type u) [Field k]

/-- The spectrum of `k⟦T⟧`. -/
abbrev disc : Scheme.{u} := Spec (.of k⟦X⟧)

local instance : Nonempty (⊤ : (disc k).Opens) := ⟨⟨IsLocalRing.closedPoint k⟦X⟧, trivial⟩⟩

/-- Its structure morphism over a subfield `k₀` of `k`. -/
def discToBase (k₀ : Type u) [Field k₀] [Algebra k₀ k] : disc k ⟶ Spec (.of k₀) :=
  Spec.map (CommRingCat.ofHom (algebraMap k₀ k⟦X⟧))

/-- The closed point. -/
def closedPt : disc k := IsLocalRing.closedPoint k⟦X⟧

/-- `T` as a function on the disc. -/
def coord : Γ(disc k, ⊤) := (Scheme.ΓSpecIso (.of k⟦X⟧)).inv X

theorem coord_ne_zero : coord k ≠ 0 := fun h => X_ne_zero (R := k) <| by
  simpa [coord] using congrArg (Scheme.ΓSpecIso (.of k⟦X⟧)).hom h

theorem ord_coord : Scheme.ord ((disc k).germToFunctionField ⊤ (coord k)) (closedPt k) = 1 := by
  have hc : coheight (closedPt k) = 1 := by
    rw [← idealHeight_eq_coheight]
    have : (closedPt k).asIdeal.IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
    exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _
      (IsDiscreteValuationRing.not_isField k⟦X⟧)
  let S := (disc k).presheaf.stalk (closedPt k)
  have : (closedPt k).asIdeal.IsPrime := (closedPt k).isPrime
  let : Algebra k⟦X⟧ S := StructureSheaf.stalkAlgebra _ (closedPt k)
  have : IsLocalization.AtPrime S (closedPt k).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ (closedPt k)
  have hne : (closedPt k).asIdeal ≠ ⊥ :=
    IsDiscreteValuationRing.not_a_field k⟦X⟧
  have : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (CommRingCat.of k⟦X⟧) hne S
  have hirr : Irreducible (algebraMap k⟦X⟧ S X) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal (closedPt k).asIdeal S]
    change Ideal.map _ (IsLocalRing.maximalIdeal k⟦X⟧) = _
    rw [maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton]
  have : Ring.KrullDimLE 1 S := krullDimLE_of_coheight_le hc.le
  have h1 : (disc k).germToFunctionField ⊤ (coord k) =
      algebraMap S (disc k).functionField (algebraMap k⟦X⟧ S X) := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (disc k) (U := ⊤) (x := closedPt k) trivial]
    rfl
  rw [Scheme.ord_eq_iff hc ((map_ne_zero_iff _ (Scheme.germToFunctionField_injective _ _)).2
    (coord_ne_zero k)), Scheme.ordHom, h1, Ring.ordFrac_irreducible hirr]
  rfl

/-- The residue degree of the closed point over a subfield is the degree of the extension. -/
theorem residueDegree_closedPt (k₀ : Type u) [Field k₀] [Algebra k₀ k] :
    (discToBase k k₀).residueDegree (closedPt k) = Module.finrank k₀ k := by
  let f := discToBase k k₀
  let a := (Scheme.ΓSpecIso (.of k₀)).inv ≫ (Spec (.of k₀)).Γevaluation (f (closedPt k))
  let b := (Scheme.ΓSpecIso (.of k⟦X⟧)).inv ≫ (disc k).Γevaluation (closedPt k)
  have : (closedPt k).asIdeal.IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
  have hb : Function.Surjective b := by
    change Function.Surjective ((Scheme.ΓSpecIso (.of k⟦X⟧)).inv ≫
      (disc k).presheaf.germ ⊤ (closedPt k) trivial ≫ (disc k).residue (closedPt k))
    rw [← Scheme.Spec.algebraMap_residueFieldIso_inv]
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp]
    exact ((Scheme.Spec.residueFieldIso _ _).commRingCatIsoToRingEquiv.symm.surjective).comp
      (closedPt k).asIdeal.algebraMap_residueField_surjective
  have hx : b X = 0 := by
    change ((Scheme.ΓSpecIso (.of k⟦X⟧)).inv ≫
      (disc k).presheaf.germ ⊤ (closedPt k) trivial ≫ (disc k).residue (closedPt k)) X = 0
    rw [← Scheme.Spec.algebraMap_residueFieldIso_inv]
    change (Scheme.Spec.residueFieldIso _ _).inv (algebraMap k⟦X⟧ _ X) = 0
    have : (closedPt k).asIdeal.IsPrime := (closedPt k).isPrime
    have h0 := (Ideal.algebraMap_residueField_eq_zero (I := (closedPt k).asIdeal)).2
      (show X ∈ IsLocalRing.maximalIdeal k⟦X⟧ by
        rw [maximalIdeal_eq_span_X]; exact Ideal.mem_span_singleton_self _)
    erw [h0, map_zero]
  let φ : k →+* (disc k).residueField (closedPt k) := b.hom.comp C
  have hφ : Function.Bijective φ := by
    refine ⟨φ.injective, fun y => ?_⟩
    obtain ⟨p, rfl⟩ := hb y
    refine ⟨constantCoeff p, ?_⟩
    change b (C (constantCoeff p)) = b p
    conv_rhs => rw [sub_const_eq_X_mul_shift p |> sub_eq_iff_eq_add.1]
    rw [map_add, map_mul, hx, zero_mul, zero_add]
  have ha : Function.Bijective a := by
    have : (f (closedPt k)).asIdeal.IsMaximal := by
      rcases Ideal.eq_bot_or_top (f (closedPt k)).asIdeal with h | h
      · rw [h]; exact Ideal.bot_isMaximal
      · exact absurd h (f (closedPt k)).isPrime.ne_top
    change Function.Bijective ((Scheme.ΓSpecIso (.of k₀)).inv ≫
      (Spec (.of k₀)).presheaf.germ ⊤ (f (closedPt k)) trivial ≫
        (Spec (.of k₀)).residue (f (closedPt k)))
    rw [← Scheme.Spec.algebraMap_residueFieldIso_inv]
    refine ⟨RingHom.injective _, ?_⟩
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp]
    exact ((Scheme.Spec.residueFieldIso _ _).commRingCatIsoToRingEquiv.symm.surjective).comp
      (f (closedPt k)).asIdeal.algebraMap_residueField_surjective
  let := (f.residueFieldMap (closedPt k)).hom.toAlgebra
  refine (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective _ ha)
    (RingEquiv.ofBijective φ hφ) ?_).symm
  ext c
  change f.residueFieldMap (closedPt k) ((Spec (.of k₀)).Γevaluation (f (closedPt k))
    ((Scheme.ΓSpecIso (.of k₀)).inv c)) = b (C (algebraMap k₀ k c))
  rw [Scheme.Γevaluation_naturality_apply, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  exact congrArg ((disc k).Γevaluation (closedPt k)) ((congrArg (fun g ↦ g.hom c)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k₀ k⟦X⟧)))).symm)

/-- The points other than the closed one have codimension `0`. -/
theorem coheight_ne_one {x : disc k} (hx : x ≠ closedPt k) : coheight x ≠ 1 := by
  rw [← idealHeight_eq_coheight]
  have h0 : x.asIdeal = ⊥ := by
    by_contra h
    exact hx (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (x.isPrime.isMaximal h)))
  rw [h0, Ideal.height_eq_zero_iff_eq_bot.2 rfl]
  exact zero_ne_one

end AlgebraicGeometry.PowerSeriesSpec

end
