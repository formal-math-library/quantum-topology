import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.IndProper.CoverSheaves
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentCovers
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus
import Canon.Lemmas.InfinityCat.Filtered.FibresOfPullback
import Canon.Lemmas.InfinityCat.MarkedDescent.FibrewiseDescends
import Canon.Lemmas.InfinityCat.NerveEdges
import Mathlib.RingTheory.Idempotents

/-!
# D-modules see points only locally on clopen parts

Let `G : Z ⟶ X` be a morphism of prestacks in groupoids that is fully faithful on the morphisms
into non-zero reduced algebras and such that every point of `X` over a reduced algebra is, on the
parts of a finite decomposition of the spectrum into clopens, isomorphic to a point of `Z`.  Then
D-modules on `X` are those on `Z`.  The example is the scheme coproduct of a family, as of the
components of a Picard scheme, against the coproduct of prestacks: a point over a disconnected
algebra lies in different components on different parts.

The proof descends coCartesian sections of modules to the dg points in the image, using the
idempotents of `H₀` lifted from the reduced quotient, and then discards the zero algebras, over
which the summands overlap.

## Main results

* `DerivedGeometry.ClassicalPrestack.descends_dgPointsMap_deRhamMap_of_clopen`
* `DerivedGeometry.ClassicalPrestack.isEquivalence_dmodPullback_of_clopen`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  Limits
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}

/-- A natural isomorphism of two families of algebras gives, along a compatible map to a category
over algebras, natural maps onto the reduced algebras, with nilpotent kernel. -/
theorem exists_natural_reduction {B Y S : SSet.{u + 1}} {P : B ⟶ nerve (CommAlgCat.{u} k)}
    {T : B ⟶ Y} {q : Y ⟶ nerve (CommAlgCat.{u} k)}
    {θ : ∀ b : B _⦋0⦌, nerveEquiv (P.app _ b) ≅ nerveEquiv (q.app _ (T.app _ b))}
    (hθ : NaturalOnEdges θ) (al : S ⟶ B) {C : Type (u + 1)} [Category.{u} C] (π : S ⟶ nerve C)
    (F : C ⥤ CommAlgCat.{u} k)
    (hG : π ≫ nerveMap F = (al ≫ T ≫ q) ≫ nerveMap (CommAlgCat.nilradicalReduction k)) :
    ∃ τ : ∀ x : S _⦋0⦌, pointRing P al x ⟶ F.obj (nerveEquiv (π.app _ x)),
      (∀ x, Function.Surjective (τ x).hom ∧ (∀ r, (τ x).hom r = 0 → IsNilpotent r) ∧
        IsReduced (F.obj (nerveEquiv (π.app _ x)))) ∧
      ∀ {x y : S _⦋0⦌} (ε : SSet.Edge x y),
        pointMap P al ε ≫ τ y = τ x ≫ F.map (nerve.homEquiv (ε.map π)) := by
  have hobj : ∀ x : S _⦋0⦌, F.obj (nerveEquiv (π.app _ x)) =
      (CommAlgCat.nilradicalReduction k).obj (nerveEquiv (q.app _ (T.app _ (al.app _ x)))) :=
    fun x => congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) x)
  refine ⟨fun x => (θ (al.app _ x)).hom ≫
    (CommAlgCat.toReduction k).app _ ≫ eqToHom (hobj x).symm, fun x => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ((CommAlgCat.algEquivOfIso (eqToIso (hobj x).symm)).surjective.comp
      (Ideal.Quotient.mk_surjective.comp (CommAlgCat.algEquivOfIso (θ (al.app _ x))).surjective))
  · intro r hr
    have h₁ : ((CommAlgCat.toReduction k).app _).hom ((θ (al.app _ x)).hom.hom r) = 0 :=
      (CommAlgCat.algEquivOfIso (eqToIso (hobj x).symm)).injective
        (hr.trans (map_zero _).symm)
    exact (IsNilpotent.map_iff (CommAlgCat.algEquivOfIso (θ (al.app _ x))).injective).1
      (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 h₁))
  · exact (hobj x).symm ▸ ReducedPoints.isReduced_quotient_nilradical
  · intro x y ε
    have hθ' : pointMap P al ε ≫ (θ (al.app _ y)).hom =
        (θ (al.app _ x)).hom ≫ nerve.homEquiv (ε.map (al ≫ T ≫ q)) := hθ (ε.map al)
    have h₁ : F.map (nerve.homEquiv (ε.map π)) = eqToHom (hobj x) ≫
        (CommAlgCat.nilradicalReduction k).map (nerve.homEquiv (ε.map (al ≫ T ≫ q))) ≫
          eqToHom (hobj y).symm := by
      have a₁ : nerve.homEquiv (ε.map (π ≫ nerveMap F)) = F.map (nerve.homEquiv (ε.map π)) :=
        InfinityCat.homEquiv_map_nerveMap F (ε.map π)
      have a₂ : nerve.homEquiv
            (ε.map ((al ≫ T ≫ q) ≫ nerveMap (CommAlgCat.nilradicalReduction k))) =
          (CommAlgCat.nilradicalReduction k).map (nerve.homEquiv (ε.map (al ≫ T ≫ q))) :=
        InfinityCat.homEquiv_map_nerveMap (CommAlgCat.nilradicalReduction k) (ε.map (al ≫ T ≫ q))
      refine a₁.symm.trans ((homEquiv_map_eq hG ε).trans ?_)
      exact congrArg (fun w => eqToHom (hobj x) ≫ w ≫ eqToHom (hobj y).symm) a₂
    have hn := (CommAlgCat.toReduction k).naturality (nerve.homEquiv (ε.map (al ≫ T ≫ q)))
    rw [Functor.id_map] at hn
    rw [h₁]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hθ').trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm

variable [Algebra ℚ k] (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hff : ∀ z z' : Z.obj, IsReduced (Z.p.obj z') → Nontrivial (Z.p.obj z') →
    Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))

include hff in
omit [Algebra ℚ k] in
/-- A morphism that is fully faithful into non-zero reduced algebras, seen into the points it
reaches, is an equivalence of the points over every such algebra. -/
theorem isEquivalence_inducedFunctor_restrictPointsLift (R : CommAlgCat.{u} k) [IsReduced R]
    [Nontrivial R] {hG : ∀ z, (fun b : X.obj => ∃ z', Nonempty (G.obj z' ⟶ b)) (G.obj z)}
    {hP : ∀ {a b : X.obj}, (a ⟶ b) → (∃ z', Nonempty (G.obj z' ⟶ a)) →
      ∃ z', Nonempty (G.obj z' ⟶ b)} :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (restrictPointsLift
      (P := fun b : X.obj => ∃ z', Nonempty (G.obj z' ⟶ b)) (hP := hP) G hG) R)).IsEquivalence := by
  let P : ObjectProperty X.obj := fun b => ∃ z', Nonempty (G.obj z' ⟶ b)
  let L := restrictPointsLift (P := P) (hP := hP) G hG
  have hbij : ∀ (z z' : Z.p.Fiber R), Function.Bijective
      (G.map : (z.1 ⟶ z'.1) → (G.obj z.1 ⟶ G.obj z'.1)) := fun z z' =>
    hff _ _ (z'.2.symm ▸ inferInstance) (z'.2.symm ▸ inferInstance)
  refine { faithful := ⟨fun {z z'} f g h => ?_⟩, full := ⟨fun {z z'} φ => ?_⟩
           essSurj := ⟨fun b => ?_⟩ }
  · exact Functor.Fiber.hom_ext ((hbij z z').1 (congrArg (fun w => w.1.hom) h))
  · obtain ⟨χ, hχ⟩ := (hbij z z').2 φ.1.hom
    have hφ : (restrictPoints X P hP).p.IsHomLift (𝟙 R) φ.1 := φ.2
    have hL : L.map χ = φ.1 := P.hom_ext hχ
    have : Z.p.IsHomLift (𝟙 R) χ := by
      rw [← L.isHomLift_iff, hL]
      exact hφ
    exact ⟨⟨χ, this⟩, Functor.Fiber.hom_ext hL⟩
  · obtain ⟨z, ⟨ψ⟩⟩ := b.1.property
    have hb : X.p.obj b.1.obj = R := b.2
    let f : Z.p.obj z ⟶ R := eqToHom (G.w_obj z).symm ≫ X.p.map ψ ≫ eqToHom hb
    obtain ⟨z', χ, hχ⟩ := Z.exists_lift z f
    have hz' : Z.p.obj z' = R := IsHomLift.codomain_eq Z.p f χ
    have hχ' : Z.p.map χ = f ≫ eqToHom hz'.symm := by
      simpa using IsHomLift.fac' Z.p f χ
    have hG' := Functor.congr_hom G.w χ
    simp only [Functor.comp_map] at hG'
    let w : X.p.obj (G.obj z') ⟶ X.p.obj b.1.obj :=
      eqToHom (((G.w_obj z').trans hz').trans hb.symm)
    obtain ⟨θ, ⟨hθ, -⟩, -⟩ := X.existsUnique_factor (G.map χ) ψ w (by
      simp [w, hG', hχ', f])
    have hlift : X.p.IsHomLift (𝟙 R) θ :=
      IsHomLift.of_fac' X.p (𝟙 R) θ ((G.w_obj z').trans hz') hb (by simp [hθ, w])
    have hlift' : (restrictPoints X P hP).p.IsHomLift (𝟙 R)
        (P.homMk θ : L.obj z' ⟶ b.1) :=
      IsHomLift.of_fac' (restrictPoints X P hP).p (𝟙 R) _ ((G.w_obj z').trans hz') hb
        (IsHomLift.fac' X.p (𝟙 R) θ)
    have := (restrictPoints X P hP).isStronglyCocartesian_of_isHomLift (𝟙 R)
      (P.homMk θ : L.obj z' ⟶ b.1)
    have hiso : IsIso (P.homMk θ : L.obj z' ⟶ b.1) :=
      Functor.IsStronglyCocartesian.isIso_of_base_isIso (restrictPoints X P hP).p (𝟙 R) _
    let m : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq L R)).obj ⟨z', hz'⟩ ⟶ b :=
      ⟨P.homMk θ, hlift'⟩
    let θ' : L.obj z' ⟶ b.1 := P.homMk θ
    have hinv := @IsHomLift.lift_id_inv_isIso _ _ _ _ (restrictPoints X P hP).p R _ _ θ' hiso hlift'
    exact ⟨⟨z', hz'⟩, ⟨{ hom := m
                         inv := ⟨@inv _ _ _ _ θ' hiso, hinv⟩
                         hom_inv_id := Functor.Fiber.hom_ext (@IsIso.hom_inv_id _ _ _ _ θ' hiso)
                         inv_hom_id := Functor.Fiber.hom_ext
                           (@IsIso.inv_hom_id _ _ _ _ θ' hiso) }⟩⟩

variable (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ (n : ℕ) (e : Fin n → X.p.obj a),
    CompleteOrthogonalIdempotents e ∧ ∀ (i : Fin n) (b : X.obj) (φ : a ⟶ b),
      IsReduced (X.p.obj b) → (X.p.map φ).hom (e i) = 1 → ∃ z, Nonempty (G.obj z ⟶ b))

include hff hcov in
/-- **Sections descend along a morphism that covers the points on clopen parts.** -/
theorem descends_dgPointsMap_deRhamMap_of_clopen :
    Descends (moduleFamilyProj k) (Prestack.dgPoints.algebra (deRham X) ≫
      lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))) (Prestack.dgPointsMap (deRhamMap G)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have halg : ∀ W : ClassicalPrestack k, leftFibrations (Prestack.dgPoints.algebra (deRham W)) :=
    fun W => MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints (deRham W)) (deRham W).2
  -- the points that are reached
  let P : ObjectProperty X.obj := fun b => ∃ z, Nonempty (G.obj z ⟶ b)
  have hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b := fun φ ⟨z, ⟨ψ⟩⟩ => ⟨z, ⟨ψ ≫ φ⟩⟩
  let X' := restrictPoints X P hP
  let i := restrictPointsι X P hP
  let L := restrictPointsLift (P := P) (hP := hP) G fun z => ⟨z, ⟨𝟙 _⟩⟩
  let dG := Prestack.dgPointsMap (deRhamMap G)
  let di := Prestack.dgPointsMap (deRhamMap i)
  let dL := Prestack.dgPointsMap (deRhamMap L)
  let v := lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1))
  -- descent to the reached points, by idempotents lifted from the reduced quotient
  have hdi : Descends (moduleFamilyProj k) (Prestack.dgPoints.algebra (deRham X) ≫ v) di := by
    obtain ⟨τ, hτ, hτn⟩ := exists_natural_reduction naturalOnEdges_toAnimatedPiZeroIso
      (Prestack.dgPoints.algebra (deRham X)) (classicalPoints X) X.p
      ((isPullback_classicalPoints X).w.trans (by
        simp only [ClosedSupport.dgReducedPiZero, animatedAlgebras.reducedPiZero, Category.assoc]))
    let W : Set ((Prestack.dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) :=
      {x | P (classicalPointAt x)}
    have hW := descends_fullSubcomplex_of_forall_idempotents (halg X) W
      (fun e ha => hP (classicalHom e) ha) fun x => by
        obtain ⟨n, e, he, heP⟩ := hcov _ (hτ x).2.2
        obtain ⟨r, hr, hre⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
          (τ x).hom.toRingHom (fun a ha => (hτ x).2.1 a ha) he fun j => (hτ x).1 (e j)
        refine ⟨n, r, hr, fun j y ε hy => heP j _ (classicalHom ε) (hτ y).2.2 ?_⟩
        have hn := congrArg (fun g => g.hom (r j)) (hτn ε)
        rw [← congrFun hre j]
        exact hn.symm.trans ((congrArg (τ y).hom hy).trans (map_one _))
    have : Mono di := mono_dgPointsMap_restrictPointsι P hP
    have hrange : Subcomplex.range di = InfinityCat.fullSubcomplex _ W :=
      range_dgPointsMap_restrictPointsι P hP
    rw [show di = (Subcomplex.toRange di ≫ (Subcomplex.eqToIso hrange).hom) ≫
      (InfinityCat.fullSubcomplex _ W).ι from rfl]
    exact hW.comp (MarkedPair.descends_of_isIso hq.1 _)
  -- away from zero algebras the reached points are those of `Z`
  have hdL : Descends (moduleFamilyProj k) (Prestack.dgPoints.algebra (deRham X') ≫ v) dL := by
    let B : Set ((DGAlgebra k) _⦋0⦌) := nontrivialObjects (𝟙 (DGAlgebra k))
    let j := (InfinityCat.fullSubcomplex (DGAlgebra k) B).ι
    obtain ⟨fZ, hfZ, sqZ⟩ := exists_isPullback_fullSubcomplex_preimage
      (Prestack.dgPoints.algebra (deRham Z)) B
    obtain ⟨fX, hfX, sqX⟩ := exists_isPullback_fullSubcomplex_preimage
      (Prestack.dgPoints.algebra (deRham X')) B
    have hdZ : Descends (moduleFamilyProj k) (Prestack.dgPoints.algebra (deRham Z) ≫ v)
        (InfinityCat.fullSubcomplex _
          {x | (Prestack.dgPoints.algebra (deRham Z)).app _ x ∈ B}).ι :=
      descends_nontrivialObjects (halg Z)
    have hdX : Descends (moduleFamilyProj k) (Prestack.dgPoints.algebra (deRham X') ≫ v)
        (InfinityCat.fullSubcomplex _
          {x | (Prestack.dgPoints.algebra (deRham X')).app _ x ∈ B}).ι :=
      descends_nontrivialObjects (halg X')
    let φ := sqX.lift ((InfinityCat.fullSubcomplex _ _).ι ≫ dL) fZ (by
      rw [Category.assoc, Prestack.dgPointsMap_algebra]
      exact sqZ.w)
    have hφ : φ ≫ fX = fZ := sqX.lift_snd _ _ _
    have hφι : φ ≫ (InfinityCat.fullSubcomplex _ _).ι =
        (InfinityCat.fullSubcomplex _ _).ι ≫ dL := sqX.lift_fst _ _ _
    have hfib : ∀ b : (InfinityCat.fullSubcomplex (DGAlgebra k) B : SSet.{u + 1}) _⦋0⦌,
        HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap φ hφ (SSet.const (X := Δ[0]) b)) := by
      intro b
      refine SSet.isWeakEquivalence_pullbackFibreMap_of_isPullback (pointsMap_pointsProjection L)
        (sqZ.paste_horiz (isPullback_classicalPoints Z))
        (sqX.paste_horiz (isPullback_classicalPoints X')) hφ ?_ b ?_
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hφι).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (dgPointsMap_classicalPoints L)).trans
            (Category.assoc _ _ _).symm)))
      let R : CommAlgCat.{u} k := nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _ b.1)
      let A : CommAlgCat.{u} k := nerveEquiv ((animatedAlgebras.piZero k).app _
        ((toAnimated k).app _ b.1))
      have : Nontrivial A := by
        have : Nontrivial ↑(nerveEquiv ((dgAlgebraPiZero k).app (op ⦋0⦌) b.1)) :=
          (vertex_mem_fullSubcomplex_iff (P := B) b.1).1 b.2
        exact (CommAlgCat.algEquivOfIso (toAnimatedPiZeroIso b.1)).toEquiv.symm.nontrivial
      have hR : R = (CommAlgCat.nilradicalReduction k).obj A := rfl
      have : IsReduced R := hR.symm ▸ ReducedPoints.isReduced_quotient_nilradical
      have : Nontrivial R := hR.symm ▸ Ideal.Quotient.nontrivial_iff.2 (fun h => by
        have := (Ideal.eq_top_iff_one _).1 h
        exact not_isNilpotent_one (mem_nilradical.1 this))
      have := isEquivalence_inducedFunctor_restrictPointsLift G hff R (hG := fun z => ⟨z, ⟨𝟙 _⟩⟩)
        (hP := hP)
      exact isWeakEquivalence_fibre_pointsMap L R
        (congrArg SSet.const (nerveEquiv.symm_apply_apply _).symm)
    have hZX := MarkedPair.descends_of_isWeakEquivalence_fibres hq.1
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqZ (halg Z))
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqX (halg X'))
      φ hφ hfib (j ≫ v)
    rw [← Category.assoc, hfX, Category.assoc] at hZX
    have h := hdX.comp hZX
    rw [hφι] at h
    refine MarkedPair.Descends.of_comp_right ?_ h
    rw [← Category.assoc, Prestack.dgPointsMap_algebra]
    exact hdZ
  rw [show Prestack.dgPointsMap (deRhamMap G) = dL ≫ di from
    (Prestack.dgPointsMap_comp (deRhamMap L) (deRhamMap i))]
  refine hdi.comp ?_
  rw [← Category.assoc, Prestack.dgPointsMap_algebra]
  exact hdL

include hff hcov in
/-- **D-modules see points only locally on clopen parts.** -/
theorem isEquivalence_dmodPullback_of_clopen :
    InfinityCat.IsEquivalence (dmodPullback G) := by
  have hb : ∀ W : Prestack k,
      MarkedPair.baseAt (Prestack.dgPoints.algebra W ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
        Prestack.dgPoints.algebra W ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := fun W => by
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
      comp_const]
  have hb' : MarkedPair.baseAt (Prestack.dgPoints.algebra (deRham Z) ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1) = Prestack.dgPointsMap (deRhamMap G) ≫
        Prestack.dgPoints.algebra (deRham X) ≫
          lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [hb (deRham Z), ← Category.assoc (Prestack.dgPointsMap _), Prestack.dgPointsMap_algebra]
  exact (MarkedPair.Descends.iff_isEquivalence (isCoCartesianFamily_moduleFamilyProj k).1.1
    (hb (deRham X)) hb' (Prestack.whiskerLeft_underlyingPullback_family (deRhamMap G))).2
    (descends_dgPointsMap_deRhamMap_of_clopen G hff hcov)

end DerivedGeometry.ClassicalPrestack

end
