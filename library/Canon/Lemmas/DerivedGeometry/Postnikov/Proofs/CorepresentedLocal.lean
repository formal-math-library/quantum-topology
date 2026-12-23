import Canon.Lemmas.DerivedGeometry.AffineSheaves.SpecPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedMaps
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Affine prestacks are local along Postnikov towers and squares

When dg algebras model animated algebras, the dg points of an affine prestack are corepresented by
a semifree algebra `R`: they are the arrows out of `R`.  So restriction of maps into the affine
prestack along the cone of a Postnikov tower and along the square of a square-zero extension is an
equivalence, as it is one for the mapping spaces out of `R`.

## Main results

* `InfinityCat.LeftLocalization.exists_iso_altSlice`: the arrows out of a point are the slice
  under it.
* `DerivedGeometry.Prestack.isLocalAlong_spec_of_dg`: locality of affine prestacks from dg
  algebras.
* `DerivedGeometry.Prestack.isLocalAlong_postnikovCone_spec`,
  `DerivedGeometry.Prestack.isLocalAlong_squareCone_spec`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}}

/-- The arrows out of a point are the slice under it, over their ends. -/
theorem exists_iso_altSlice (s : S _⦋0⦌) :
    ∃ e : slice s ≅ altSlice (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S),
      e.hom ≫ altSlice.forget _ = sliceEnd s := by
  let p : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  have ht₀ : SSet.ι₀ ≫ toCylinder _ ≫ sliceEval s = fst _ _ ≫ p := by
    rw [reassoc_of% (ι_toCylinder (slice s)).1, endIncl_zero_sliceEval, SSet.comp_const,
      SSet.comp_const]
  have ht₁ : SSet.ι₁ ≫ toCylinder _ ≫ sliceEval s = snd _ _ ≫ sliceEnd s := by
    rw [reassoc_of% (ι_toCylinder (slice s)).2, endIncl_one_sliceEval]
  let t : slice s ⟶ altSlice p := altSlice.lift (toCylinder _ ≫ sliceEval s) (sliceEnd s) ht₀ ht₁
  obtain ⟨G, v, h₀, h₁, hid⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  have hv : v = altSlice.forget p := by
    rw [← altSlice.lift_forget' G v h₀ h₁, hid, Category.id_comp]
  have hF : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (altSlice p)) ≫
      ofCylinder _ ≫ G = SSet.const s := by
    show endIncl 0 _ ≫ _ ≫ _ = _
    rw [reassoc_of% (endIncl_ofCylinder (altSlice p)).1, h₀, lift_fst_assoc, SSet.comp_const]
  let f : altSlice p ⟶ slice s := sliceLift (ofCylinder _ ≫ G) hF
  have hf : f ≫ sliceEnd s = altSlice.forget p := by
    have e : endIncl 1 (altSlice p) ≫ (Δ[1] ◁ f) ≫ sliceEval s = f ≫ sliceEnd s := by
      rw [← endIncl_one_sliceEval, endIncl, endIncl, lift_whiskerLeft_assoc, Category.id_comp,
        comp_lift_assoc, SSet.comp_const, Category.comp_id]
    rw [← e, whiskerLeft_sliceLift_sliceEval, reassoc_of% (endIncl_ofCylinder (altSlice p)).2, h₁,
      lift_snd_assoc, Category.id_comp, hv]
  have hcyl : ∀ (Z : SSet.{u}), toCylinder Z ≫ ofCylinder Z = 𝟙 _ := fun Z => by
    refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_ <;> simp [toCylinder, ofCylinder]
  refine ⟨⟨t, f, ?_, ?_⟩, altSlice.lift_forget' _ _ ht₀ ht₁⟩
  · have e := congrArg (t ≫ ·) hid
    simp only [t, altSlice.comp_lift, Category.comp_id] at e
    obtain ⟨eG, -⟩ := altSlice.eq_of_lift_eq e
    refine slice_hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_sliceLift_sliceEval,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% (whiskerLeft_ofCylinder t),
      eG, reassoc_of% (ofCylinder_toCylinder (slice s))]
  · have ht : ((Δ[0] : SSet.{u}) ◁ f) ▷ Δ[1] ≫ toCylinder (slice s) =
        toCylinder (altSlice p) ≫ (Δ[1] ◁ f) := by
      ext d y <;> rfl
    rw [← hid]
    simp only [t, altSlice.comp_lift]
    congr 1
    · rw [reassoc_of% ht, whiskerLeft_sliceLift_sliceEval, reassoc_of% (hcyl (altSlice p))]
    · rw [hv]
      exact hf

end InfinityCat.LeftLocalization

namespace DerivedGeometry.Prestack

open InfinityCat InfinityCat.LeftLocalization

variable {k : Type u} [CommRing k]

/-- Restriction corresponds on dg points to restriction of maps to the points. -/
theorem precomp_mapOverIsoOfIsPullback {W' X T S B B' : SSet.{u}} {t : W' ⟶ X} {g' : W' ⟶ S}
    {g : X ⟶ T} {r : S ⟶ T} (sq : IsPullback t g' g r) (j : B ⟶ B') (q : B' ⟶ S) :
    mapOver.precomp j rfl g' ≫ (mapOverIsoOfIsPullback sq (j ≫ q)).hom =
      (mapOverIsoOfIsPullback sq q).hom ≫
        mapOver.precomp j (Category.assoc _ _ _).symm g := by
  apply mapOver.hom_ext
  simp only [mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc,
    reassoc_of% (mapOver.whiskerLeft_precomp_ev j (rfl : j ≫ q = j ≫ q) g')]

/-- **Locality of an affine prestack from dg algebras.** If restriction along a map is a weak
equivalence of maps into the arrows out of every semifree algebra, an affine prestack is local
along it. -/
theorem isLocalAlong_spec_of_dg (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) [SSet.Quasicategory (DGAlgebra k)]
    {K K' : SSet.{u + 1}} (j : K ⟶ K') (d : K' ⟶ DGAlgebra k)
    (h : ∀ R : (semifreeAlgebras k).Obj,
      HigherCat.IsWeakEquivalence (mapOver.precomp j rfl (sliceEnd (algebraVertex R)) :
        mapOver d (sliceEnd (algebraVertex R)) ⟶
          mapOver (j ≫ d) (sliceEnd (algebraVertex R))))
    (f : K ⟶ animatedAlgebras k) (hf : j ≫ d ≫ toAnimated k = f) :
    SSet.IsLocalAlong (Over.homMk j hf : Over.mk f ⟶ Over.mk (d ≫ toAnimated k)) (Spec A).1 := by
  obtain rfl : (j ≫ d) ≫ toAnimated k = f := (Category.assoc _ _ _).trans hf
  have := animatedAlgebras.quasicategory k
  obtain ⟨y, hy₀⟩ := exists_dgPoint_isStronglyInitial hT A
  have hy : IsStronglyInitial y := isStronglyInitial_dgPoint_of_point hT (Spec A) hy₀
  have sq := isPullback_dgPoints (Spec A)
  have hP : SSet.leftFibrations (dgPoints.algebra (Spec A)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq (Spec A).2
  obtain ⟨R, hR⟩ : ∃ R, algebraVertex R = (dgPoints.algebra (Spec A)).app _ y :=
    ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
  -- the dg points are the slice under the algebra of the initial one
  let p₀ : (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k := SSet.const (algebraVertex R)
  let v := altSlice.coconeVertexOf (p := p₀) (SSet.const (algebraVertex R)) (algebraVertex R)
    (SSet.comp_const _ _) (SSet.comp_const _ _)
  have hv : IsStronglyInitial v := HomInitial.isStronglyInitial_identity _
  have hv₁ : (altSlice.forget p₀).app _ v = algebraVertex R := SSet.yonedaEquiv_const _
  obtain ⟨φ, hφ, hφv⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hP
    (altSlice.forget p₀) hv y (hv₁.trans hR).symm
  have hQ : SSet.leftFibrations (altSlice.forget p₀) := altSlice.leftFibrations_forget _
  obtain ⟨ψ, hψ, hψy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hQ
    (dgPoints.algebra (Spec A)) hy v (hv₁.trans hR)
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hQ hv
    (φ ≫ ψ) (𝟙 _) (by rw [Category.assoc, hψ, hφ, Category.id_comp])
    ((congrArg (ψ.app _) hφv).trans hψy)
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hP hy
    (𝟙 _) (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ, Category.id_comp])
    ((congrArg (φ.app _) hψy).trans hφv).symm
  obtain ⟨e, he⟩ := exists_iso_altSlice (algebraVertex R)
  have hslice : ∀ {B : SSet.{u + 1}} (q : B ⟶ DGAlgebra k),
      HigherCat.IsWeakEquivalence (mapOver.postcomp q e.hom he) := fun {B} q => by
    refine HigherCat.isWeakEquivalence_of_homotopyInverse _
      (mapOver.postcomp q e.inv ((Iso.inv_comp_eq e).2 he.symm)) ?_ ?_
    · rw [mapOver.postcomp_comp]
      exact congrArg HigherCat.HomotopyClass.mk (mapOver.postcomp_id q _ _ e.hom_inv_id)
    · rw [mapOver.postcomp_comp]
      exact congrArg HigherCat.HomotopyClass.mk (mapOver.postcomp_id q _ _ e.inv_hom_id)
  have hpts : ∀ {B : SSet.{u + 1}} (q : B ⟶ DGAlgebra k),
      HigherCat.IsWeakEquivalence (mapOver.postcomp q φ hφ) := fun {B} q =>
    mapOver.isWeakEquivalence_postcomp q φ hφ ψ hψ Φ hΦ₀ hΦ₁
      (hΦ.trans (by rw [Category.assoc, hψ, hφ])) Ψ hΨ₀ hΨ₁ (hΨ.trans (by rw [Category.id_comp]))
  have h₁ : HigherCat.IsWeakEquivalence (mapOver.precomp j rfl (altSlice.forget p₀) :
      mapOver d _ ⟶ mapOver (j ≫ d) _) := by
    refine HigherCat.IsWeakEquivalence.of_comp_left (hslice d) ?_
    rw [mapOver.postcomp_precomp]
    exact (h R).comp (hslice _)
  have h₂ : HigherCat.IsWeakEquivalence (mapOver.precomp j rfl (dgPoints.algebra (Spec A)) :
      mapOver d _ ⟶ mapOver (j ≫ d) _) := by
    refine HigherCat.IsWeakEquivalence.of_comp_left (hpts d) ?_
    rw [mapOver.postcomp_precomp]
    exact h₁.comp (hpts _)
  refine (SSet.isLocalAlong_iff_isEquivalence_precomp _ _).2
    ((@SSet.isEquivalence_iff_isWeakEquivalence _ _ ((Spec A).2.kanComplex_mapOver _)
      ((Spec A).2.kanComplex_mapOver _) _).2 ?_)
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sq d).hom) ?_
  refine Eq.mpr ?_ (h₂.comp
    (HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sq (j ≫ d)).hom))
  exact congrArg HigherCat.IsWeakEquivalence (precomp_mapOverIsoOfIsPullback sq j d).symm

variable [Algebra ℚ k]

/-- Affine prestacks are local along the cones of Postnikov towers. -/
theorem isLocalAlong_postnikovCone_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) {B : CommDGAlgCat.{u} k}
    (hB : ∀ i < 0, B.obj.deg i = ⊥) :
    SSet.IsLocalAlong (coneInclusion (postnikovCone hB)) (Spec A).1 := by
  have := quasicategory_dgAlgebra k
  exact isLocalAlong_spec_of_dg hT A (nerveMap (shapeIncl.{u} ℕᵒᵖ))
    (CoherentNerve.liftedDiagram.{u, u + 1} (resolvedFunctor (coneFunctor (postnikovCone hB))))
    (fun R => isWeakEquivalence_precomp_postnikovCone hB R _ rfl) _ rfl

/-- Affine prestacks are local along the squares of square-zero extensions. -/
theorem isLocalAlong_squareCone_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) {B : CommDGAlgCat.{u} k}
    (hB : ∀ i < 0, B.obj.deg i = ⊥) (S : SquareZeroIdeals B) :
    SSet.IsLocalAlong (coneInclusion S.squareCone) (Spec A).1 := by
  have := quasicategory_dgAlgebra k
  exact isLocalAlong_spec_of_dg hT A (nerveMap (shapeIncl.{u} WalkingCospan))
    (CoherentNerve.liftedDiagram.{u, u + 1} (resolvedFunctor (coneFunctor S.squareCone)))
    (fun R => isWeakEquivalence_precomp_squareCone hB S R _ rfl) _ rfl

end DerivedGeometry.Prestack

end
