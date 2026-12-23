import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellBaseChange
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IdealTower
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# The points over a joint point with given reduction

For an algebra `B` over `R₁` and a point `π` of `k[x₁, …, xₙ]` in `R₁`, the points over the joint
point `B ⊗ k[x₁, …, xₙ]` with given reduction are, up to weak equivalence, the pairs of such points
over `B` and over the polynomials. The spaces of points are Kan complexes and, over the
polynomials, nonempty.

## Main results

* `ReducedPoints.kanComplex_pointSpace`
* `ReducedPoints.isWeakEquivalence_pointSpace_joint`
* `ReducedPoints.nonempty_pointSpace_polynomial`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum MonoidalCategory
  CartesianMonoidalCategory TensorProduct DerivedGeometry CommDGAlgCat

namespace ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A surjection of algebras is surjective on classes of resolutions. -/
theorem exists_resolutionLift_sub_mem {B C : CommAlgCat.{u} k} (f : B ⟶ C)
    (hf : Function.Surjective f.hom) (z : zeroCycles (resolutionObj k C).1) :
    ∃ w, zeroCyclesMap (resolutionLift k f) w - z ∈ zeroBoundaries (resolutionObj k C).1 := by
  obtain ⟨b, hb⟩ := hf (resolutionPoint C z)
  obtain ⟨w, rfl⟩ := resolutionPoint_surjective B b
  refine ⟨w, mem_zeroBoundaries_of_resolutionPoint_eq_zero C _ ?_⟩
  rw [map_sub, sub_eq_zero]
  exact (AlgHom.congr_fun (resolutionPoint_comp f) w).trans hb

variable {Z : (semifreeAlgebras k).Obj} {A : Type u} [CommRing A] [Algebra k A]
  (ρ : ((tensorForms Z.1).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A) {R₁ : CommAlgCat.{u} k}
  (i : R₁ →ₐ[k] A)

omit [Algebra ℚ k] in
/-- The classes of maps kill boundaries. -/
theorem mapsClass_eq_zero {Q S : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ}
    (φ : (mapsUnderForms Q S : SSet.{u}).obj d) (θ : d ⟶ op ⦋0⦌) {z : zeroCycles Q}
    (hz : z ∈ zeroBoundaries Q) : mapsClass φ θ z = 0 := by
  obtain ⟨y, hy, e⟩ := hz
  exact (Ideal.Quotient.eq_zero_iff_mem
    (I := zeroBoundaries ((tensorForms S).obj (op ⦋0⦌)))).2
    ⟨_, (mapsUnderFormsEquiv Q S d φ ≫ (tensorForms S).map θ).hom.map_mem hy,
      ((mapsUnderFormsEquiv Q S d φ ≫ (tensorForms S).map θ).hom.map_d y).symm.trans
        (congrArg _ e)⟩

/-- Classes on the resolution that kill boundaries are classes on the algebra. -/
theorem exists_eq_comp_resolutionPoint {B : CommAlgCat.{u} k}
    (g : zeroCycles (resolutionObj k B).1 →ₐ[k] A)
    (hg : ∀ z ∈ zeroBoundaries (resolutionObj k B).1, g z = 0) :
    ∃ h : B →ₐ[k] A, h.comp (resolutionPoint B) = g := by
  refine ⟨(Ideal.Quotient.liftₐ _ g hg).comp (zeroHomologyEquiv B).symm.toAlgHom,
    AlgHom.ext fun z => ?_⟩
  show Ideal.Quotient.liftₐ _ g hg ((zeroHomologyEquiv B).symm (resolutionPoint B z)) = g z
  exact congrArg (Ideal.Quotient.liftₐ _ g hg)
    ((zeroHomologyEquiv B).symm_apply_apply (Ideal.Quotient.mk _ z))

/-- The spaces of points with given reduction are Kan complexes. -/
theorem kanComplex_pointSpace (B : (Over R₁)ᵒᵖ) : SSet.KanComplex ((pointSpace ρ i).obj B) := by
  have := kanComplex_mapsUnderForms (S := Z.1) (resolutionObj k B.unop.left).2
  exact (isComponentwise_pointComponents ρ (pointClass i B.unop)).kanComplex

variable {n : ℕ} (π : CommAlgCat.of k (MvPolynomial (Fin n) k) ⟶ R₁)

/-- The polynomial algebra over `R₁`. -/
noncomputable abbrev polynomialOver : Over R₁ := Over.mk π

/-- The joint point of an algebra over `R₁` and the polynomials. -/
noncomputable abbrev jointOver (B : Over R₁) : Over R₁ :=
  Over.mk (CommAlgCat.ofHom (jointPoint B.hom.hom π.hom) :
    CommAlgCat.of k (B.left ⊗[k] MvPolynomial (Fin n) k) ⟶ R₁)

/-- The inclusion of an algebra in its joint point. -/
noncomputable def toJointLeft (B : Over R₁) : B ⟶ jointOver π B :=
  Over.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)
    (CommAlgCat.hom_ext (AlgHom.ext fun b => by simp))

/-- The inclusion of the polynomials in a joint point. -/
noncomputable def toJointRight (B : Over R₁) : polynomialOver π ⟶ jointOver π B :=
  Over.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
    (CommAlgCat.hom_ext (AlgHom.ext fun p => by simp))

/-- A map out of the resolution of a joint point has the joint class if and only if its
restrictions have the two classes. -/
theorem preimage_prod_pointComponents (B : Over R₁) :
    ((pointComponents ρ _ (pointClass i B)).prod
        (pointComponents ρ _ (pointClass i (polynomialOver π)))).preimage
      (lift (mapsPrecomp Z.1 (resolutionLift k (toJointLeft π B).left))
        (mapsPrecomp Z.1 (resolutionLift k (toJointRight π B).left))) =
      pointComponents ρ _ (pointClass i (jointOver π B)) := by
  refine Subfunctor.ext (funext fun d => Set.ext fun φ => ⟨fun h θ => ?_, fun h => ?_⟩)
  · let g : zeroCycles (resolutionObj k (jointOver π B).left).1 →ₐ[k] A :=
      ρ.comp (mapsClass φ θ)
    have hl : g.comp (zeroCyclesMap (resolutionLift k (toJointLeft π B).left)) =
        pointClass i B := by
      refine Eq.trans ?_ (h.1 θ)
      show _ = ρ.comp ((toZeroHomology _).comp (zeroCyclesMap
        (mapsUnderFormsEquiv _ Z.1 d ((mapsPrecomp Z.1 _).app d φ) ≫ (tensorForms Z.1).map θ)))
      rw [mapsUnderFormsEquiv_mapsPrecomp, Category.assoc]
      rfl
    have hr : g.comp (zeroCyclesMap (resolutionLift k (toJointRight π B).left)) =
        pointClass i (polynomialOver π) := by
      refine Eq.trans ?_ (h.2 θ)
      show _ = ρ.comp ((toZeroHomology _).comp (zeroCyclesMap
        (mapsUnderFormsEquiv _ Z.1 d ((mapsPrecomp Z.1 _).app d φ) ≫ (tensorForms Z.1).map θ)))
      rw [mapsUnderFormsEquiv_mapsPrecomp, Category.assoc]
      rfl
    obtain ⟨h', hh'⟩ := exists_eq_comp_resolutionPoint g
      fun z hz => (congrArg ρ (mapsClass_eq_zero φ θ hz)).trans (map_zero ρ)
    have hh : h' = i.comp (jointPoint B.hom.hom π.hom) := by
      refine Algebra.TensorProduct.ext' fun b p => ?_
      obtain ⟨w, rfl⟩ := resolutionPoint_surjective B.left b
      obtain ⟨v, rfl⟩ := resolutionPoint_surjective (polynomialOver π).left p
      have el : h' (resolutionPoint B.left w ⊗ₜ 1) = i (B.hom.hom (resolutionPoint B.left w)) := by
        refine Eq.trans ?_ (AlgHom.congr_fun hl w)
        rw [← hh']
        exact congrArg h' (AlgHom.congr_fun (resolutionPoint_comp (toJointLeft π B).left) w).symm
      have er : h' (1 ⊗ₜ resolutionPoint (polynomialOver π).left v) =
          i (π.hom (resolutionPoint (polynomialOver π).left v)) := by
        refine Eq.trans ?_ (AlgHom.congr_fun hr v)
        rw [← hh']
        exact congrArg h' (AlgHom.congr_fun (resolutionPoint_comp (toJointRight π B).left) v).symm
      rw [show resolutionPoint B.left w ⊗ₜ[k] resolutionPoint (polynomialOver π).left v =
          (resolutionPoint B.left w ⊗ₜ 1) * (1 ⊗ₜ resolutionPoint (polynomialOver π).left v) by simp,
        map_mul, map_mul, el, er]
      simp
    show g = _
    rw [← hh', hh]
    rfl
  · refine ⟨?_, ?_⟩
    · have h' := mem_pointComponents_sPrecomp ρ (X := resolutionObj k B.left)
        (Y := resolutionObj k (jointOver π B).left) (resolutionLift k (toJointLeft π B).left)
        _ φ h
      rw [sPrecomp_homOfMap, pointClass_comp] at h'
      exact h'
    · have h' := mem_pointComponents_sPrecomp ρ (X := resolutionObj k (polynomialOver π).left)
        (Y := resolutionObj k (jointOver π B).left) (resolutionLift k (toJointRight π B).left)
        _ φ h
      rw [sPrecomp_homOfMap, pointClass_comp] at h'
      exact h'

/-- Restriction to the algebra and to the polynomials is a homotopy equivalence on all maps out
of the resolution of a joint point. -/
theorem isHomotopyEquivalence_lift_resolutionLift (B : Over R₁) :
    InfinityCat.IsHomotopyEquivalence
      (lift (mapsPrecomp Z.1 (resolutionLift k (toJointLeft π B).left))
        (mapsPrecomp Z.1 (resolutionLift k (toJointRight π B).left))) := by
  let P := (polynomialOver π).left
  let D := (jointOver π B).left
  let QB := resolutionObj k B.left
  let QP := resolutionObj k P
  let QD := resolutionObj k D
  let T := polynomialDGAlgebra k n
  have hs := fun C : CommAlgCat.{u} k =>
    surjective_resolutionProj (ofAlgebra k C) (ofAlgebra_eq_zero_of_neg C)
  have hk := fun C : CommAlgCat.{u} k => resolutionProj_exists_primitive (ofAlgebra k C)
  obtain ⟨r, hr⟩ := exists_map_over (X := T) (Y := QP) (hs P) (hk P) (𝟙 _)
  let l' := resolutionLift k (toJointLeft π B).left
  let r' := resolutionLift k (toJointRight π B).left
  have hR : InfinityCat.IsHomotopyEquivalence (mapsPrecomp Z.1 r) :=
    isHomotopyEquivalence_mapsPrecomp_of_over T.2 QP.2 Z.2 Function.surjective_id
      (fun a ha _ => ⟨0, map_zero _, (map_zero _).trans ha.symm⟩) (hs P) (hk P) hr
  have hJ := isHomotopyEquivalence_lift_joint (Q := QB) (Z := QD) (hs B.left) (hk B.left)
    (hs D) (hk D) l' (r ≫ r')
    (fun a => congrArg (fun g : QB.1 ⟶ ofAlgebra k D => g.hom.toAlgHom a)
      (resolutionMap_proj (ofAlgebraMap (toJointLeft π B).left.hom)))
    (fun p => by
      refine (congrArg (fun g : QP.1 ⟶ ofAlgebra k D => g.hom.toAlgHom (r.hom.toAlgHom p))
        (resolutionMap_proj (ofAlgebraMap (toJointRight π B).left.hom))).trans ?_
      exact congrArg (fun q : MvPolynomial (Fin n) k => (1 : B.left) ⊗ₜ[k] q)
        (congrArg (fun g : T.1 ⟶ ofAlgebra k P => g.hom.toAlgHom p) hr)) Z
  have : SSet.KanComplex (mapsUnderForms QD.1 Z.1 : SSet.{u}) := kanComplex_mapsUnderForms Z.1 QD.2
  have : SSet.KanComplex (mapsUnderForms QB.1 Z.1 : SSet.{u}) := kanComplex_mapsUnderForms Z.1 QB.2
  have : SSet.KanComplex (mapsUnderForms QP.1 Z.1 : SSet.{u}) := kanComplex_mapsUnderForms Z.1 QP.2
  have := HigherCat.kanComplex_tensor (mapsUnderForms QB.1 Z.1 : SSet.{u})
    (mapsUnderForms QP.1 Z.1 : SSet.{u})
  refine InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence
    ((HigherCat.IsWeakEquivalence.tensor_left (mapsUnderForms QB.1 Z.1 : SSet.{u})
      hR.isWeakEquivalence).of_comp_right ?_)
  have e : lift (mapsPrecomp Z.1 l') (mapsPrecomp Z.1 r') ≫
      ((mapsUnderForms QB.1 Z.1 : SSet.{u}) ◁ mapsPrecomp Z.1 r) =
      lift (CoherentNerve.sPrecomp (homOfMap l') Z)
        (CoherentNerve.sPrecomp (homOfMap (X := T) (r ≫ r')) Z) := by
    rw [sPrecomp_homOfMap]
    exact (lift_whiskerLeft _ _ _).trans (congrArg (CartesianMonoidalCategory.lift _)
      ((mapsPrecomp_comp Z.1 r r').symm.trans
        (sPrecomp_homOfMap (X := T) (Y := QD) (r ≫ r') Z).symm))
  rw [e]
  exact hJ.isWeakEquivalence

/-- **Points over a joint point are pairs of points.** -/
theorem isWeakEquivalence_pointSpace_joint (B : Over R₁) :
    HigherCat.IsWeakEquivalence
      (lift ((pointSpace ρ i).map (toJointLeft π B).op)
        ((pointSpace ρ i).map (toJointRight π B).op)) := by
  let C := (pointComponents ρ _ (pointClass i B)).prod
    (pointComponents ρ _ (pointClass i (polynomialOver π)))
  have hC : C.IsComponentwise := fun d σ θ h =>
    ⟨isComponentwise_pointComponents ρ _ σ.1 θ h.1, isComponentwise_pointComponents ρ _ σ.2 θ h.2⟩
  let l : (pointSpace ρ i).obj (op (jointOver π B)) ⟶ (C : SSet.{u}) :=
    lift ((pointSpace ρ i).map (toJointLeft π B).op)
      ((pointSpace ρ i).map (toJointRight π B).op) ≫ (SSet.Subcomplex.prodIso _ _).inv
  have hl : HigherCat.IsWeakEquivalence l :=
    isWeakEquivalence_lift_of_preimage_eq (isHomotopyEquivalence_lift_resolutionLift π B) hC
      (preimage_prod_pointComponents ρ i π B) l (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> ext d φ
        · exact congrArg (fun g => g.app d φ.1) (sPrecomp_homOfMap (Z := Z)
            (X := resolutionObj k B.left) (Y := resolutionObj k (jointOver π B).left)
            (resolutionLift k (toJointLeft π B).left))
        · exact congrArg (fun g => g.app d φ.1) (sPrecomp_homOfMap (Z := Z)
            (X := resolutionObj k (polynomialOver π).left)
            (Y := resolutionObj k (jointOver π B).left)
            (resolutionLift k (toJointRight π B).left)))
  let j := SSet.Subcomplex.prodIso (pointComponents ρ _ (pointClass i B))
    (pointComponents ρ (resolutionObj k (polynomialOver π).left).1
      (pointClass i (polynomialOver π)))
  have e : l ≫ j.hom = lift ((pointSpace ρ i).map (toJointLeft π B).op)
      ((pointSpace ρ i).map (toJointRight π B).op) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) j.inv_hom_id).trans (Category.comp_id _))
  exact e ▸ hl.comp (@HigherCat.isWeakEquivalence_of_isIso _ _ j.hom (Iso.isIso_hom j))

/-- There is a point over the polynomials with given reduction. -/
theorem nonempty_pointSpace_polynomial (hρ : Function.Surjective ρ) :
    Nonempty (((pointSpace ρ i).obj (op (polynomialOver π))).obj (op ⦋0⦌)) := by
  let P := (polynomialOver π).left
  let T := polynomialDGAlgebra k n
  obtain ⟨f, hf⟩ := exists_map_over (X := resolutionObj k P) (Y := T) (A := T.1) (q' := 𝟙 _)
    Function.surjective_id (fun a ha _ => ⟨0, map_zero _, (map_zero _).trans ha.symm⟩)
    (DerivedGeometry.resolutionProj (ofAlgebra k P))
  choose c hc using fun j => hρ (i (π.hom (MvPolynomial.X j)))
  choose z hz using fun j => Ideal.Quotient.mk_surjective (I := zeroBoundaries _) (c j)
  let a : T.1 ⟶ (tensorForms Z.1).obj (op ⦋0⦌) := ofZeroCyclesHom (MvPolynomial.aeval z)
  refine ⟨⟨(mapsUnderFormsEquiv _ Z.1 _).symm (f ≫ a), fun θ => ?_⟩⟩
  rw [Equiv.apply_symm_apply, show θ = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
    (tensorForms Z.1).map_id, Category.comp_id]
  have key : (ρ.comp (toZeroHomology _)).comp (MvPolynomial.aeval z) = i.comp π.hom := by
    refine MvPolynomial.algHom_ext fun j => ?_
    show ρ (toZeroHomology _ (MvPolynomial.aeval z (MvPolynomial.X j))) = _
    rw [MvPolynomial.aeval_X]
    exact (congrArg ρ (hz j)).trans (hc j)
  refine AlgHom.ext fun w => Eq.trans ?_ (AlgHom.congr_fun key (resolutionPoint P w))
  show ρ (toZeroHomology _ (zeroCyclesMap (f ≫ a) w)) =
    ρ (toZeroHomology _ (MvPolynomial.aeval z (resolutionPoint P w)))
  refine congrArg (fun x => ρ (toZeroHomology _ x)) (Subtype.ext ?_)
  exact congrArg a.hom.toAlgHom
    (congrArg (fun g : (resolutionObj k P).1 ⟶ T.1 => g.hom.toAlgHom w.1) hf)

end ReducedPoints
