import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLinePoints
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.AdjoinRoot

/-!
# The complement of a monic hypersurface in a projective line

The zero set of a monic polynomial in the affine line over an affine scheme, together with infinity,
is a closed subscheme of the projective line that is finite over the base.

## Main results

* `EtaleDuality.exists_isFinite_of_monic`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace EtaleDuality

/-- The image of a disjoint union is the union of the images. -/
theorem range_coprodDesc {U V X : Scheme.{u}} (f : U ⟶ X) (g : V ⟶ X) :
    Set.range (coprod.desc f g) = Set.range f ∪ Set.range g := by
  refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x | x, rfl⟩ := (coprodMk U V).surjective x
    · exact .inl ⟨x, by rw [coprodMk_inl, ← Scheme.Hom.comp_apply, coprod.inl_desc]⟩
    · exact .inr ⟨x, by rw [coprodMk_inr, ← Scheme.Hom.comp_apply, coprod.inr_desc]⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, by rw [← Scheme.Hom.comp_apply, coprod.inl_desc]⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, by rw [← Scheme.Hom.comp_apply, coprod.inr_desc]⟩

/-- Two closed subschemes that do not meet form a closed subscheme. -/
theorem isClosedImmersion_coprodDesc {U V X : Scheme.{u}} (f : U ⟶ X) (g : V ⟶ X)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : Disjoint (Set.range f) (Set.range g)) :
    IsClosedImmersion (coprod.desc f g) := by
  refine (IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨inferInstance, ⟨fun {W} a b hab ↦ ?_⟩⟩
  have hc := isCompl_range_inl_inr U V
  have key (x : W) : a x ∈ Set.range (coprod.inl : U ⟶ U ⨿ V) ↔
      b x ∈ Set.range (coprod.inl : U ⟶ U ⨿ V) := by
    have hx : coprod.desc f g (a x) = coprod.desc f g (b x) := by
      rw [← Scheme.Hom.comp_apply, hab, Scheme.Hom.comp_apply]
    obtain ⟨y | y, hy⟩ := (coprodMk U V).surjective (a x) <;>
      obtain ⟨z | z, hz⟩ := (coprodMk U V).surjective (b x) <;>
      simp only [coprodMk_inl, coprodMk_inr] at hy hz <;>
      simp only [← hy, ← hz, ← Scheme.Hom.comp_apply, coprod.inl_desc, coprod.inr_desc] at hx ⊢
    · simp
    · exact (Set.disjoint_iff_forall_ne.1 h ⟨y, rfl⟩ ⟨z, rfl⟩ hx).elim
    · exact (Set.disjoint_iff_forall_ne.1 h ⟨z, rfl⟩ ⟨y, rfl⟩ hx.symm).elim
    · simp
  have lift {U' W' : Scheme.{u}} (j : U' ⟶ U ⨿ V) [IsOpenImmersion j]
      [Mono (j ≫ coprod.desc f g)] (w : W' ⟶ W) (ha : Set.range (w ≫ a) ⊆ Set.range j)
      (hb : Set.range (w ≫ b) ⊆ Set.range j) : w ≫ a = w ≫ b := by
    rw [← IsOpenImmersion.lift_fac j _ ha, ← IsOpenImmersion.lift_fac j _ hb]
    congr 1
    rw [← cancel_mono (j ≫ coprod.desc f g), IsOpenImmersion.lift_fac_assoc,
      IsOpenImmersion.lift_fac_assoc, Category.assoc, hab, Category.assoc]
  have : Mono (coprod.inl ≫ coprod.desc f g) := by rw [coprod.inl_desc]; infer_instance
  have : Mono (coprod.inr ≫ coprod.desc f g) := by rw [coprod.inr_desc]; infer_instance
  refine hom_ext_of_range_union (u := (a ⁻¹ᵁ (coprod.inl : U ⟶ U ⨿ V).opensRange).ι)
    (v := (a ⁻¹ᵁ (coprod.inr : V ⟶ U ⨿ V).opensRange).ι) ?_ (lift coprod.inl _ ?_ ?_)
    (lift coprod.inr _ ?_ ?_)
  · rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact Set.eq_univ_of_forall fun x ↦ hc.sup_eq_top.ge (Set.mem_univ (a x))
  · rintro _ ⟨x, rfl⟩
    exact x.2
  · rintro _ ⟨x, rfl⟩
    exact (key _).1 x.2
  · rintro _ ⟨x, rfl⟩
    exact x.2
  · rintro _ ⟨x, rfl⟩
    rw [← hc.compl_eq]
    exact fun hx ↦ Set.disjoint_left.1 hc.disjoint ((key x.1).2 hx) x.2

variable {A : Type u} [CommRing A] {P : Scheme.{u}} {f : P ⟶ Spec (.of A)} (L : ProjectiveLine f)

/-- The first affine line in a projective line over an affine scheme, as the spectrum of the ring of
polynomials. -/
def polynomialChart : Spec (.of A[X]) ⟶ P :=
  Spec.map (MvPolynomial.uniqueAlgEquiv A PUnit.{u + 1}).toRingEquiv.toCommRingCatIso.hom ≫
    (AffineSpace.SpecIso PUnit.{u + 1} (.of A)).inv ≫ L.z

instance : IsOpenImmersion (polynomialChart L) := by
  rw [polynomialChart]
  infer_instance

/-- The affine line lies over the base. -/
theorem polynomialChart_comp : polynomialChart L ≫ f = Spec.map (CommRingCat.ofHom C) := by
  rw [polynomialChart, Category.assoc, Category.assoc, L.z_comp, AffineSpace.SpecIso_inv_over,
    ← Spec.map_comp]
  exact congrArg _ (CommRingCat.hom_ext (RingHom.ext
    (MvPolynomial.uniqueAlgEquiv A PUnit.{u + 1}).commutes))

/-- The affine line is the complement of infinity. -/
theorem range_polynomialChart : Set.range (polynomialChart L) = Set.range L.z := by
  rw [polynomialChart, ← Category.assoc, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (Scheme.Hom.surjective _).range_comp _

/-- The zero set of a monic polynomial in the affine line over an affine scheme, together with
infinity, is a closed subscheme of the projective line that is finite over the base. -/
theorem exists_isFinite_of_monic {h : A[X]} (hh : h.Monic) :
    ∃ (T : Scheme.{u}) (i : T ⟶ P), IsClosedImmersion i ∧ IsFinite (i ≫ f) ∧
      IsCompl (Set.range i) (polynomialChart L '' {x | h ∉ x.asIdeal}) := by
  have := L.isProper
  have := L.isClosedImmersion_infty
  have := hh.finite_adjoinRoot
  let k : Spec (.of (AdjoinRoot h)) ⟶ Spec (.of A[X]) :=
    Spec.map (CommRingCat.ofHom (AdjoinRoot.mk h))
  have : IsClosedImmersion k := .spec_of_surjective _ AdjoinRoot.mk_surjective
  have hk : Set.range k = {x | h ∈ x.asIdeal} := by
    refine (range_comap_of_surjective _ _ AdjoinRoot.mk_surjective).trans ?_
    rw [show RingHom.ker (AdjoinRoot.mk h) = Ideal.span {h} from Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_span]
    ext x
    exact Set.singleton_subset_iff
  have : IsFinite ((k ≫ polynomialChart L) ≫ f) := by
    rw [Category.assoc, polynomialChart_comp, ← Spec.map_comp, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 ‹_›
  have : IsFinite (k ≫ polynomialChart L) := .of_comp _ f
  have : IsClosedImmersion (k ≫ polynomialChart L) :=
    (IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨this, inferInstance⟩
  have hr : Set.range (k ≫ polynomialChart L) = polynomialChart L '' {x | h ∈ x.asIdeal} := by
    rw [← hk, ← Set.range_comp]
    rfl
  have hd : Disjoint (Set.range (k ≫ polynomialChart L)) (Set.range L.infty) := by
    rw [hr]
    exact (L.isCompl_range.disjoint.mono_right
      ((Set.image_subset_range _ _).trans_eq (range_polynomialChart L))).symm
  refine ⟨_, _, isClosedImmersion_coprodDesc _ _ hd, ?_, ?_⟩
  · have : IsFinite (L.infty ≫ f) := by
      rw [L.infty_comp]
      infer_instance
    rw [coprod.desc_comp]
    infer_instance
  · have hz := range_polynomialChart L ▸ L.isCompl_range
    rw [range_coprodDesc, hr]
    constructor
    · exact .union_left ((Set.disjoint_image_iff (polynomialChart L).isOpenEmbedding.injective).2
        disjoint_compl_right) (hz.disjoint.mono_right (Set.image_subset_range _ _))
    · refine codisjoint_iff_le_sup.2 fun x _ ↦ ?_
      obtain hx | ⟨y, rfl⟩ := hz.codisjoint.top_le (Set.mem_univ x)
      · exact .inl (.inr hx)
      · by_cases hy : h ∈ y.asIdeal
        · exact .inl (.inl ⟨y, hy, rfl⟩)
        · exact .inr ⟨y, hy, rfl⟩

end EtaleDuality
