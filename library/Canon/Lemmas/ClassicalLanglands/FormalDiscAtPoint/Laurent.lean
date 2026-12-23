import Canon.ClassicalLanglands.FormalDiscAtPoint
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.KrullDimension.PID

/-!
# The expansion of rational functions at a rational point

At a rational point of an integral curve whose local ring is a discrete valuation ring there is a
uniformiser, the expansion of germs in its powers extends to an embedding of the function field in
the Laurent series, and the order of the expansion of a rational function is its order of
vanishing.  The punctured disc goes to the generic point.

## Main results

* `AlgebraicGeometry.exists_isUniformizerAt`: uniformisers exist.
* `AlgebraicGeometry.IsUniformizerAt.order_laurentExpansion`: orders.
* `AlgebraicGeometry.IsUniformizerAt.exists_puncturedDisc_lift`: the punctured disc lies in every
  non-empty open, and regular functions there are pulled back to their expansions.
-/

noncomputable section

universe u

open CategoryTheory IsLocalRing
open scoped nonZeroDivisors PowerSeries

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

variable (x) in
/-- A rational point with a discrete valuation ring as local ring has a uniformiser. -/
theorem exists_isUniformizerAt [IsDomain (X.left.presheaf.stalk (ratPointImage x))]
    [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))] :
    ∃ t, IsUniformizerAt x t := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible
    (X.left.presheaf.stalk (ratPointImage x))
  exact ⟨ϖ, hϖ.maximalIdeal_eq.symm, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩

namespace IsUniformizerAt

variable {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  [IsIntegral X.left] [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]

include ht

/-- A uniformiser is irreducible. -/
theorem irreducible : Irreducible t :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer t).2 ht.span_eq.symm

/-- The expansion of germs as Laurent series. -/
def laurentExpansionStalk : X.left.presheaf.stalk (ratPointImage x) →+* LaurentSeries k :=
  (HahnSeries.ofPowerSeries ℤ k).comp ht.expansion

omit [IsIntegral X.left] [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))] in
/-- The uniformiser expands to the variable. -/
theorem laurentExpansionStalk_self :
    ht.laurentExpansionStalk t = HahnSeries.single (1 : ℤ) 1 := by
  rw [laurentExpansionStalk, RingHom.comp_apply, ht.expansion_self, HahnSeries.ofPowerSeries_X]

omit [IsIntegral X.left] [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))] in
/-- The order of the expansion of `u tⁿ` is `n`. -/
theorem order_laurentExpansionStalk
    (u : (X.left.presheaf.stalk (ratPointImage x))ˣ) (n : ℕ) :
    ht.laurentExpansionStalk (u * t ^ n) ≠ 0 ∧
      (ht.laurentExpansionStalk (u * t ^ n)).order = n := by
  have hu : IsUnit (ht.expansion u) := u.isUnit.map ht.expansion
  have hc : (ht.laurentExpansionStalk u).coeff 0 ≠ 0 := by
    rw [laurentExpansionStalk, RingHom.comp_apply, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
    exact (PowerSeries.isUnit_iff_constantCoeff.1 hu).ne_zero
  have hu0 : ht.laurentExpansionStalk u ≠ 0 := fun h => hc (by rw [h, HahnSeries.coeff_zero])
  have hord : (ht.laurentExpansionStalk u).order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_
    refine le_of_not_gt fun h => HahnSeries.coeff_order_eq_zero.not.2 hu0 ?_
    refine (PowerSeries.coeff_coe _ _).trans (if_pos ?_)
    exact h
  have hs : HahnSeries.single (n : ℤ) (1 : k) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  rw [map_mul, map_pow, laurentExpansionStalk_self, HahnSeries.single_pow, one_pow,
    nsmul_one]
  exact ⟨mul_ne_zero hu0 hs, by
    rw [HahnSeries.order_mul hu0 hs, hord, HahnSeries.order_single one_ne_zero, zero_add]⟩

/-- Non-zero germs have non-zero expansions. -/
theorem laurentExpansionStalk_injective :
    Function.Injective ht.laurentExpansionStalk := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra h
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h ht.irreducible
  exact (ht.order_laurentExpansionStalk u n).1 hf

/-- The expansion of rational functions as Laurent series. -/
def laurentExpansion : X.left.functionField →+* LaurentSeries k :=
  IsFractionRing.lift ht.laurentExpansionStalk_injective

/-- The expansion of a rational function extends that of germs. -/
theorem laurentExpansion_algebraMap (a : X.left.presheaf.stalk (ratPointImage x)) :
    ht.laurentExpansion (algebraMap _ _ a) = ht.laurentExpansionStalk a :=
  IsFractionRing.lift_algebraMap _ a

/-- The order of the expansion is the order of vanishing. -/
theorem order_laurentExpansion [IsLocallyNoetherian X.left] {f : X.left.functionField}
    (hf : f ≠ 0) : (ht.laurentExpansion f).order = Scheme.ord f (ratPointImage x) := by
  have hz : Order.coheight (ratPointImage x) = 1 := by
    have h := ringKrullDim_stalk_eq_coheight (ratPointImage x)
    rw [IsPrincipalIdealRing.ringKrullDim_eq_one _
      (IsDiscreteValuationRing.not_isField _)] at h
    exact_mod_cast h.symm
  have hstalk : ∀ a : X.left.presheaf.stalk (ratPointImage x), a ≠ 0 →
      (ht.laurentExpansionStalk a).order =
        Scheme.ord (algebraMap _ X.left.functionField a) (ratPointImage x) := by
    intro a ha
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha ht.irreducible
    rw [(ht.order_laurentExpansionStalk u n).2]
    refine ((Scheme.ord_eq_iff hz
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha)).2 ?_).symm
    change Ring.ordFrac (X.left.presheaf.stalk (ratPointImage x)) (algebraMap _ _ _) = _
    rw [map_mul, map_pow, map_mul, map_pow, Ring.ordFrac_of_isUnit u.isUnit,
      Ring.ordFrac_irreducible ht.irreducible, one_mul, ← WithZero.exp_nsmul, nsmul_one]
    rfl
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (X.left.presheaf.stalk (ratPointImage x)) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hf
  have hbK : algebraMap _ X.left.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb0
  have hbE : ht.laurentExpansion (algebraMap _ _ b) ≠ 0 := (map_ne_zero _).2 hbK
  have hmul := HahnSeries.order_mul ((map_ne_zero ht.laurentExpansion).2 hf) hbE
  have hord := Scheme.ord_mul (x := ratPointImage x) hf hbK
  rw [← map_mul, div_mul_cancel₀ _ hbK, laurentExpansion_algebraMap, laurentExpansion_algebraMap,
    hstalk a ha0, hstalk b hb0] at hmul
  rw [div_mul_cancel₀ _ hbK] at hord
  omega

omit [IsIntegral X.left] [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))] in
/-- The disc lies in every open neighbourhood of the point. -/
theorem exists_disc_lift {V : X.left.Opens} (hV : ratPointImage x ∈ V) :
    ∃ d : discOver k k ⟶ Over.mk (V.ι ≫ X.hom),
      d ≫ (Over.homMk V.ι : Over.mk (V.ι ≫ X.hom) ⟶ X) = discMap ht := by
  have h : Set.range (discMap ht).left ⊆ Set.range V.ι := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hq : (discMap ht).left q ∈ Set.range (X.left.fromSpecStalk (ratPointImage x)) :=
      ⟨Spec.map (CommRingCat.ofHom ht.expansion) q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hq
    exact hq.mem_open V.isOpen hV
  refine ⟨Over.homMk (IsOpenImmersion.lift V.ι (discMap ht).left h) ?_,
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  change _ ≫ _ ≫ _ = _
  rw [IsOpenImmersion.lift_fac_assoc]
  exact Over.w (discMap ht)

/-- The punctured disc lies in every non-empty open subset, and regular functions there are
pulled back to the expansions of their rational functions. -/
theorem exists_puncturedDisc_lift (W : X.left.Opens) [Nonempty W] :
    ∃ q : puncturedDiscOver k k ⟶ Over.mk (W.ι ≫ X.hom),
      q ≫ (Over.homMk W.ι : Over.mk (W.ι ≫ X.hom) ⟶ X) = puncturedDiscInclusion k k ≫ discMap ht ∧
        ∀ b : Γ(X.left, W), (Scheme.ΓSpecIso _).hom (q.left.appTop (W.topIso.inv b)) =
          ht.laurentExpansion (X.left.germToFunctionField W b) := by
  have hη : genericPoint X.left ∈ W :=
    (genericPoint_spec X.left).mem_open_set_iff W.isOpen |>.2 (by
      obtain ⟨⟨y, hy⟩⟩ := (inferInstance : Nonempty W)
      exact ⟨y, trivial, hy⟩)
  let σ := CommRingCat.ofHom ht.laurentExpansion
  let φ : Spec (CommRingCat.of (LaurentSeries k)) ⟶ W.toScheme :=
    Spec.map σ ≫ W.fromSpecStalkOfMem (genericPoint X.left) hη
  have hgen : ratPointImage x ∈ closure ({genericPoint X.left} : Set X.left) := by
    rw [genericPoint_spec X.left]
    trivial
  have hφ : φ ≫ W.ι = (puncturedDiscInclusion k k ≫ discMap ht).left := by
    rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      (show genericPoint X.left ⤳ ratPointImage x from specializes_iff_mem_closure.2 hgen),
      ← Spec.map_comp_assoc]
    change _ = Spec.map _ ≫ Spec.map _ ≫ _
    rw [← Spec.map_comp_assoc]
    congr 2
    ext a : 2
    exact ht.laurentExpansion_algebraMap a
  refine ⟨Over.homMk φ ?_, Over.OverMorphism.ext hφ, fun b => ?_⟩
  · change φ ≫ _ ≫ _ = _
    rw [reassoc_of% hφ]
    exact Over.w (puncturedDiscInclusion k k ≫ discMap ht)
  · have h1 := congrArg Scheme.Hom.appTop
      (Scheme.Opens.fromSpecStalkOfMem_toSpecΓ W (genericPoint X.left) hη)
    rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, Category.assoc] at h1
    have h2 : W.topIso.inv ≫ φ.appTop ≫ (Scheme.ΓSpecIso _).hom =
        X.left.presheaf.germ W (genericPoint X.left) hη ≫ σ := by
      rw [← cancel_epi (Scheme.ΓSpecIso Γ(X.left, W)).hom]
      simp only [φ, Scheme.Hom.comp_appTop, Category.assoc]
      rw [reassoc_of% h1, Scheme.ΓSpecIso_naturality]
      exact Scheme.ΓSpecIso_naturality_assoc _ σ
    exact congrArg (fun ψ : Γ(X.left, W) ⟶ CommRingCat.of (LaurentSeries k) => ψ b) h2

end IsUniformizerAt

end AlgebraicGeometry
